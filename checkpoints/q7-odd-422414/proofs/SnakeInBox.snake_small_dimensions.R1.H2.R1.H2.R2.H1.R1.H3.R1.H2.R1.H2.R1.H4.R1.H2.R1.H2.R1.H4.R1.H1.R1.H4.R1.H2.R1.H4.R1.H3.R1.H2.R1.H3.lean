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
private def s2573637 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1523770) (lf 90119) (lf 90119)) (lf 53330676293649) (lf 120410416455883) (lf 1974385)) (node (lf 1171471) (lf 129205167022219) (lf 8855446076609906966728) (lf 8389501021)) (node (lf 12013756563) (lf 133052988022930) (lf 66526963769369) (lf 3359023)) (node (lf 102814874558611) (lf 106115557138589) (lf 1585320401323098192) (lf 3506553))) (node (node (node (lf 10134560903) (lf 128655343566906) (lf 10134560903) (lf 10134560903)) (lf 8265006124671624773784) (lf 6241787981) (lf 7718330451)) (node (lf 96217938927759) (lf 15906349229) (lf 133605361377491) (lf 2040049)) (node (lf 47830836371475) (lf 16443154581) (lf 9150593986187843240088) (lf 3195205)) (node (lf 33537051025421) (lf 869298094524989600) (lf 16242229475) (lf 123154966773776))) (node (node (node (lf 92919001325703) (lf 138552290541646) (lf 92919001325703) (lf 92919001325703)) (lf 95668787273862) (lf 1504246261309063182) (lf 136905641320629)) (node (lf 82209907429036952849072140) (lf 35737416622097) (lf 14832836821) (lf 3482023)) (node (lf 31337759301641) (lf 4094124059) (lf 990912328639266970) (lf 3342675)) (node (lf 1302559) (lf 127008023060679) (lf 13282196222757367775272) (lf 136349643374616))) (node (node (node (lf 13624254603) (lf 136354877866086) (lf 13624254603) (lf 13624254603)) (lf 15637881001) (lf 62128917192777) (lf 16712016089)) (node (lf 7674638256168252850316) (lf 132503030849681) (lf 118211661586583) (lf 3522841)) (node (lf 7969822190145161576596) (lf 68723570860061) (lf 123709890977949) (lf 3424615)) (node (lf 53328528793629) (lf 15638012103) (lf 129207784521898) (lf 105563719991326)))) (node (node (node (node (lf 1204363) (lf 1785946) (lf 1204363) (lf 1204363)) (lf 123705863954589) (lf 120410282221707) (lf 1657386792527724592)) (node (lf 43433863553039) (lf 4094009387) (lf 1728595) (lf 16980549853)) (node (lf 29139004497941) (lf 4094074901) (lf 119311441764505) (lf 3522863)) (node (lf 120409073885339) (lf 1581121) (lf 12986944727638820388896) (lf 3244411))) (node (node (node (lf 11208351879) (lf 113262583201856) (lf 11208351879) (lf 11208351879)) (lf 1417385) (lf 14027432139) (lf 133605898215603)) (node (lf 113810124955787) (lf 1360113478899417126) (lf 981902380739747986) (lf 1974465)) (node (lf 118207768879251) (lf 35737953443865) (lf 51133398278219) (lf 3342661)) (node (lf 103914386186389) (lf 1745097) (lf 1612345848116297766) (lf 138548129792016))) (node (node (node (lf 900812294115631238) (lf 123159932829786) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825541159) (lf 114363102478534) (lf 1117027414004367540)) (node (lf 114908697059469) (lf 62126769446957) (lf 14832803989) (lf 3211529)) (node (lf 84628054252200188107210760) (lf 103916399583387) (lf 68725987057755) (lf 3539287)) (node (lf 1288046537603203086) (lf 118211393151111) (lf 1117024664621465800) (lf 102265050841116))) (node (node (node (lf 11476885643) (lf 136355548954736) (lf 11476885643) (lf 11476885643)) (lf 25841543503883) (lf 114912858316945) (lf 1024059)) (node (lf 1812111379) (lf 132503030800529) (lf 118211594469526) (lf 3473695)) (node (lf 1269787) (lf 68723839311917) (lf 121510733389981) (lf 3375473)) (node (lf 35736342749201) (lf 14027399305) (lf 62129722712109) (lf 126454441230366)))) (node (node (node (node (lf 2617319431) (lf 1966192) (lf 2617319431) (lf 2617319431)) (lf 106113677910161) (lf 129207314768011) (lf 132507057660081)) (node (lf 43432789794823) (lf 7315365933) (lf 50033618214931) (lf 16980353213)) (node (lf 99516339658901) (lf 12685058227) (lf 136903762043081) (lf 3375425)) (node (lf 120407194820747) (lf 1441187618913386528) (lf 15101272273) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 128655746220096) (lf 13356032135) (lf 13356032135)) (lf 1368103) (lf 14832771277) (lf 133605831098546)) (node (lf 113811198697607) (lf 96218744414351) (lf 5704933397) (lf 3187075)) (node (lf 118208171532435) (lf 106115288703129) (lf 6107521051) (lf 3342667)) (node (lf 103914386137229) (lf 47834058006599) (lf 127558852821158) (lf 105563317338136))) (node (node (node (lf 5033271307) (lf 136354072559706) (lf 5033271307) (lf 5033271307)) (lf 7046766601) (lf 113813011087502) (lf 66527500640313)) (node (lf 97316510998665) (lf 106114751783085) (lf 48934106488855) (lf 3457297)) (node (lf 101715094462601) (lf 103366643761306) (lf 68725987057749) (lf 3440993)) (node (lf 87971601793174) (lf 1035941177416278150) (lf 7315742819) (lf 123155772080156))) (node (node (lf 42333143965709) (lf 10994736881380184383498) (lf 132506252353743) (lf 876635)) (node (lf 82814444134824463330082835) (lf 8855301943827497287824) (lf 66526963769431) (lf 3227941)) (node (lf 50029859659795) (lf 106115557187757) (lf 139103322218701) (lf 3506545)) (node (lf 35736342732825) (lf 8560262142083443769480) (lf 13429788191944845393964) (lf 138549069316126)))) (node (node (node (node (lf 2617434119) (lf 105565599039546) (lf 2617434119) (lf 2617434119)) (lf 106113677893777) (lf 1679437) (lf 7852679267)) (node (lf 113809185431691) (lf 15906218155) (lf 118211795902611) (lf 2072825)) (node (lf 1237015) (lf 12416622741) (lf 136903762026649) (lf 3506497)) (node (lf 6862900449933387776138) (lf 12953559201) (lf 1859683) (lf 102264245534736))) (node (node (node (lf 40133852274697) (lf 123159127523406) (lf 40133852274697) (lf 40133852274697)) (lf 96218610196615) (lf 14832738445) (lf 68727597867061)) (node (lf 7600842263877932630150) (lf 96218677297294) (lf 14564368595) (lf 3293443)) (node (lf 963853893275631750) (lf 1116994424494424216) (lf 120410684874907) (lf 3457359)) (node (lf 8117288054694580748428) (lf 12027736550504451858438) (lf 1908841) (lf 123155503644696))) (node (node (node (lf 2885902347) (lf 131956428636256) (lf 2885902347) (lf 2885902347)) (lf 15637749927) (lf 62128917192783) (lf 1693419987324829752)) (node (lf 114910844690577) (lf 97318524493969) (lf 1540279456911376406) (lf 3178773)) (node (lf 119309428007061) (lf 35738222026805) (lf 68725987057693) (lf 3539297)) (node (lf 1318945) (lf 7047159881) (lf 129207851638955) (lf 138548935098396))) (node (node (lf 112710479126669) (lf 129205167038635) (lf 132505178579089) (lf 2072701)) (node (lf 14161191059) (lf 133603213615283) (lf 53332287332377) (lf 3162407)) (node (lf 87421711769747) (lf 139100906021045) (lf 139103053652125) (lf 3252619)) (node (lf 53330676293661) (lf 58829979639883) (lf 139104127639757) (lf 119858445107246))))) (node (node (node (node (node (lf 141838208024582) (lf 1572928) (lf 141838208024582) (lf 141838208024582)) (lf 88521357631641) (lf 129206509478091) (lf 62129454063665)) (node (lf 17043571204107) (lf 837765199746654346) (lf 8855446076609906966672) (lf 8389500989)) (node (lf 14161240211) (lf 1482805) (lf 66526426767385) (lf 3440943)) (node (lf 120407060603027) (lf 106115557073053) (lf 1585320401323098144) (lf 3539321))) (node (node (node (lf 11208302727) (lf 131953878499386) (lf 11208302727) (lf 11208302727)) (lf 8265006124671624773776) (lf 7315529805) (lf 134706483716307)) (node (lf 113810124972175) (lf 15906218125) (lf 120410953375891) (lf 2040033)) (node (lf 47830836371463) (lf 1515577) (lf 9150593986187843141784) (lf 3227973)) (node (lf 51129237069837) (lf 696397) (lf 16242262243) (lf 128652524994576))) (node (node (node (lf 110512261111943) (lf 123159664394326) (lf 110512261111943) (lf 110512261111943)) (lf 126455515512999) (lf 1504246261309030414) (lf 139104664576213)) (node (lf 82209907429036952849072136) (lf 62126769446959) (lf 16443449557) (lf 3514795)) (node (lf 48929945346057) (lf 3959775259) (lf 120410617757850) (lf 3391829)) (node (lf 1288047087694594070) (lf 118210990497927) (lf 132506789404873) (lf 138548666662936))) (node (node (node (lf 10403045515) (lf 138553901154406) (lf 10403045515) (lf 10403045515)) (lf 15637749897) (lf 62128917192721) (lf 1024115)) (node (lf 7674638256168252850312) (lf 106114751766673) (lf 118761685926086) (lf 3244315)) (node (lf 7969822186296669536392) (lf 35738221977629) (lf 139103053766869) (lf 3539303)) (node (lf 18144022437905) (lf 13490512009) (lf 1941613) (lf 113260301500446)))) (node (node (node (node (lf 9799024774) (lf 1835104) (lf 9799024774) (lf 9799024774)) (lf 88521357598865) (lf 129207314800843) (lf 1657386792259289136)) (node (lf 25840603750411) (lf 7315234859) (lf 50033618231379) (lf 16980549821)) (node (lf 46731190542357) (lf 7852171285) (lf 123709622509769) (lf 3391797)) (node (lf 102815008776339) (lf 35738222010417) (lf 15101305049) (lf 3416479))) (node (node (node (lf 13355835527) (lf 119859653066816) (lf 13355835527) (lf 13355835527)) (lf 1482921) (lf 14832738507) (lf 134156727894226)) (node (lf 113811198697611) (lf 1360113478899417102) (lf 1089988771796639890) (lf 1843393)) (node (lf 87421443301511) (lf 66524816023593) (lf 6241869907) (lf 3162439)) (node (lf 121506572230805) (lf 1745101) (lf 128108608643271) (lf 86871619387416))) (node (node (node (lf 1138699) (lf 126458467762266) (lf 1138699) (lf 1138699)) (lf 2751782921) (lf 936862535504150670) (lf 1135043461982617780)) (node (lf 97316511015049) (lf 35737416572945) (lf 16443416725) (lf 3293449)) (node (lf 84122774184073) (lf 102816351084699) (lf 53332555816989) (lf 3318163)) (node (lf 88521357615255) (lf 127007486173319) (lf 1117020816129196200) (lf 105563585773596))) (node (node (node (lf 13624369291) (lf 138554572243056) (lf 13624369291) (lf 13624369291)) (lf 58827026571307) (lf 123709085573321) (lf 942187)) (node (lf 5570207763) (lf 132504104607889) (lf 1777753) (lf 3490079)) (node (lf 17044376608779) (lf 68723839311901) (lf 139103053766813) (lf 3441009)) (node (lf 53328528793617) (lf 15638143177) (lf 68727060930637) (lf 128653464518686)))) (node (node (node (node (lf 1543626759) (lf 1982578) (lf 1543626759) (lf 1543626759)) (lf 123705863954577) (lf 981897982156300426) (lf 16174948529)) (node (lf 43433863667727) (lf 11879686315) (lf 12470512453668838203410) (lf 139104664395965)) (node (lf 117108525703317) (lf 12148170901) (lf 119311441666201) (lf 3408193)) (node (lf 120409073901723) (lf 1441187618644951072) (lf 15101272225) (lf 86871082516496))) (node (node (node (lf 7305658333200028598407) (lf 131954281152576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628003282983) (lf 15906513101) (lf 2007157)) (node (lf 113811198828687) (lf 96768768688294) (lf 6241853525) (lf 3195139)) (node (lf 118208171532423) (lf 106115288604825) (lf 121510733439179) (lf 3391821)) (node (lf 121506572181645) (lf 56630687948871) (lf 1044962122311188646) (lf 113259898847256))) (node (node (node (lf 1812062219) (lf 138553095848026) (lf 1812062219) (lf 1812062219)) (lf 11879653543) (lf 1712209) (lf 1693419988130267224)) (node (lf 114908697043081) (lf 97318524526737) (lf 1540279456911474758) (lf 3490065)) (node (lf 119309428007063) (lf 846779546229620890) (lf 53332555767837) (lf 3473761)) (node (lf 87971601793166) (lf 1035945575462789254) (lf 7315742795) (lf 128653330300956))) (node (node (lf 9887797121271134789642) (lf 102816082665643) (lf 123709085573265) (lf 876603)) (node (lf 10134659219) (lf 8855301943827363070096) (lf 53332287348761) (lf 3260709)) (node (lf 50029859659787) (lf 106115557187741) (lf 123709890863261) (lf 3539313)) (node (lf 53328528777241) (lf 1663051) (lf 139104396091627) (lf 1425454)))) (node (node (node (node (lf 4764917767) (lf 119859250413626) (lf 4764917767) (lf 4764917767)) (lf 123705863938193) (lf 5436448843) (lf 7852679251)) (node (lf 87420906365063) (lf 12685025453) (lf 133605361361107) (lf 2072817)) (node (lf 17044108140563) (lf 16443187381) (lf 123709622395033) (lf 3522881)) (node (lf 8043492070650799079562) (lf 12953526449) (lf 194621209395299) (lf 105562780467216))) (node (node (node (lf 9740205152083120300038) (lf 126457662455886) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 127005338443943) (lf 15906480269) (lf 13724936103172250681396)) (node (lf 7600842271574581174410) (lf 1450033) (lf 14832804051) (lf 3326211)) (node (lf 963857191877664902) (lf 1116998273120665752) (lf 120960977617098) (lf 3490127)) (node (lf 8117414157133615939732) (lf 118211393167559) (lf 66528037642343) (lf 126454038577176))) (node (node (node (lf 5033385995) (lf 136354475212896) (lf 5033385995) (lf 5033385995)) (lf 12416589993) (lf 53331750412305) (lf 13872496542763149099064)) (node (lf 6493974569610265067656) (lf 132503030849705) (lf 1540278906820018198) (lf 3277077)) (node (lf 119307817394313) (lf 35738222026797) (lf 123709890978005) (lf 3228003)) (node (lf 18144022470681) (lf 5973286921) (lf 129758144512202) (lf 95668115193886))) (node (node (lf 112711552966797) (lf 102816082649227) (lf 132506252353737) (lf 8389566573)) (node (lf 10403111059) (lf 133602810945683) (lf 66526426865689) (lf 3326247)) (node (lf 87421711769739) (lf 103916399599773) (lf 8265136760400524181660) (lf 3375481)) (node (lf 35736342700049) (lf 50033081278475) (lf 139104127639725) (lf 123156980039726))))) (node (node (node (node (node (lf 1138823) (lf 1687630) (lf 1138823) (lf 1138823)) (lf 88521357631633) (lf 113813212455051) (lf 1657386792527921232)) (node (lf 25840603766799) (lf 1053937981860438154) (lf 8855446076609906933904) (lf 8389369917)) (node (lf 14161436819) (lf 4094107701) (lf 123709622509781) (lf 3457327)) (node (lf 102814874558603) (lf 9298023808194401697964) (lf 1585320401323032608) (lf 3187075))) (node (node (node (lf 13355786375) (lf 136351925076026) (lf 13355786375) (lf 13355786375)) (lf 8265006124671490523280) (lf 7315628109) (lf 134706483716275)) (node (lf 113811198713999) (lf 8707709976289488486540) (lf 133605092909203) (lf 2040001)) (node (lf 10256777027746147745798) (lf 35737953542169) (lf 9150593986187708924056) (lf 3260741)) (node (lf 121506840682651) (lf 178126521466952) (lf 1892455) (lf 131951059927056))) (node (node (node (lf 92919001391241) (lf 128657222615126) (lf 92919001391241) (lf 92919001391241)) (lf 126455112851590) (lf 1504245711217672206) (lf 139104664576181)) (node (lf 79724190736521) (lf 62125695688721) (lf 14564368533) (lf 3547567)) (node (lf 84626873552489231146975240) (lf 103916399648939) (lf 1810525) (lf 3359063)) (node (lf 1288047087694594062) (lf 127007083520135) (lf 132506789404841) (lf 86871887822876))) (node (node (node (lf 11476787339) (lf 136355146301546) (lf 11476787339) (lf 11476787339)) (lf 8560118009301034123400) (lf 123709085573325) (lf 1024107)) (node (lf 7674638256168252833928) (lf 132503030833297) (lf 118761685926038) (lf 3359007)) (node (lf 7969822190145161576584) (lf 68723839311925) (lf 121510733455517) (lf 3342697)) (node (lf 35736342749209) (lf 14564335817) (lf 68727060930667) (lf 119857371365406)))) (node (node (node (node (lf 1105927) (lf 1884262) (lf 1105927) (lf 1105927)) (lf 106113677910169) (lf 120410416439435) (lf 16175177937)) (node (lf 43432789794827) (lf 4094042157) (lf 47834460741651) (lf 16980484317)) (node (lf 10182981059645553156114) (lf 93091568025198314593337364) (lf 136904298930391) (lf 3277117)) (node (lf 120407194820755) (lf 1441187618913452080) (lf 15101305041) (lf 3383707))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (lf 1482925) (lf 15906480331) (lf 134156727894194)) (node (lf 96217938911367) (lf 1360113478899384334) (lf 1089990970819895442) (lf 1135043461647171776)) (node (lf 118208171548823) (lf 66524816023577) (lf 6241869899) (lf 3342663)) (node (lf 103914386186381) (lf 14228750536) (lf 127008828350631) (lf 95667712540696))) (node (node (node (lf 1812045835) (lf 128657491050586) (lf 1812045835) (lf 1812045835)) (lf 3288670217) (lf 114363102478478) (lf 2039929)) (node (lf 114908697059465) (lf 62126769446953) (lf 9003002018649834406036) (lf 3293453)) (node (lf 101715094462613) (lf 103366643826858) (lf 68725718605901) (lf 3375457)) (node (lf 87421577519247) (lf 127008023044231) (lf 1117024664621220008) (lf 113260167282716))) (node (node (node (lf 13624500363) (lf 138555109113976) (lf 13624500363) (lf 13624500363)) (lf 58827831894059) (lf 132505178595529) (lf 942171)) (node (lf 1812127763) (lf 8855301943827497320616) (lf 53332287348821) (lf 3522847)) (node (lf 32437673631771) (lf 95509714816837451367415836) (lf 139103322218709) (lf 3457393)) (node (lf 53330676293663) (lf 14564270217) (lf 68727060930605) (lf 131951999451166)))) (node (node (node (node (lf 2617368583) (lf 2031736) (lf 2617368583) (lf 2617368583)) (lf 88521223381137) (lf 1053955576194228362) (lf 1085497268139327664)) (node (lf 87420906365067) (lf 12684992683) (lf 120410953392339) (lf 139104127525053)) (node (lf 117110136316053) (lf 16443154611) (lf 136903762043033) (lf 3440961)) (node (lf 120409073868947) (lf 11806208974138999439392) (lf 15101206689) (lf 95667175669776))) (node (node (node (lf 13745036271623) (lf 136352327729216) (lf 13745036271623) (lf 13745036271623)) (lf 56628003266567) (lf 14027432077) (lf 68727597867123)) (node (lf 6420178585566483398790) (lf 96768768688270) (lf 7852499029) (lf 3227907)) (node (lf 711652314142883974) (lf 1116998273120764072) (lf 121510733439131) (lf 3359055)) (node (lf 121508719730837) (lf 47834057990151) (lf 127558852591782) (lf 117657945423896))) (node (node (node (lf 2885804043) (lf 126458870415456) (lf 2885804043) (lf 2885804043)) (lf 12416524455) (lf 53331750412365) (lf 1693419988130267192)) (node (lf 114910844559501) (lf 132503030849709) (lf 12617969311018801217558) (lf 3522833)) (node (lf 101715094446217) (lf 102816283967642) (lf 68725987057741) (lf 3490145)) (node (lf 87971601760398) (lf 4899528713) (lf 7315742763) (lf 131951865233436))) (node (node (lf 86321394720907) (lf 129204361732267) (lf 132505178595473) (lf 745531)) (node (lf 10403094675) (lf 1466419) (lf 66526426882073) (lf 3309861)) (node (lf 50031738740763) (lf 139101174472891) (lf 139103322218653) (lf 3277173)) (node (lf 35736342732817) (lf 50033081294923) (lf 132507057873101) (lf 102266258800686)))) (node (node (node (node (lf 4765048839) (lf 123157785346106) (lf 4765048839) (lf 4765048839)) (lf 106113677861009) (lf 6241755211) (lf 7852679219)) (node (lf 96216999387271) (lf 15906250925) (lf 120410819158163) (lf 2072801)) (node (lf 17044108140551) (lf 12685058197) (lf 136903761928345) (lf 3547567)) (node (lf 8043618171440365453450) (lf 12953526433) (lf 133606435250403) (lf 113259361976336))) (node (node (node (lf 9740205152083657170950) (lf 131955220676686) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 127004935774343) (lf 1695823) (lf 13724936101522781667380)) (node (lf 7600842271574581174406) (lf 35737416622125) (lf 16443416787) (lf 3350935)) (node (lf 963857191810515078) (lf 1531963) (lf 120960977617050) (lf 3539279)) (node (lf 8117414157133615939724) (lf 127007486189767) (lf 66528037642313) (lf 128653061865496))) (node (node (node (lf 5033517067) (lf 138553498501216) (lf 5033517067) (lf 5033517067)) (lf 11879653513) (lf 62127843434513) (lf 16712114393)) (node (lf 7674566190327676371080) (lf 106114751783057) (lf 119311441748167) (lf 3211543)) (node (lf 6789122479188201341064) (lf 35738222026781) (lf 123709890977997) (lf 3342691)) (node (lf 18144022470673) (lf 14027399367) (lf 129758144512170) (lf 1294366))) (node (node (lf 918828891648401546) (lf 129205167055019) (lf 123709085524113) (lf 8389566557)) (node (lf 12013723795) (lf 133603213598867) (lf 66526963769417) (lf 3162411)) (node (lf 102815008792731) (lf 139100906021037) (lf 9298167940976408625308) (lf 3424633)) (node (lf 53328528744465) (lf 58829174300683) (lf 1080994218401956012) (lf 126455514972206))))) (node (node (node (node (node (lf 1204359) (lf 1753174) (lf 1204359) (lf 1204359)) (lf 106113677910173) (lf 129207314784459) (lf 1657386792527921200)) (node (lf 43432789811215) (lf 1053944578930204810) (lf 8855446076609772716176) (lf 16980549869)) (node (lf 15944596496403) (lf 7852204085) (lf 136903762043093) (lf 3506479)) (node (lf 120407060603019) (lf 9298023808193998979228) (lf 1585320401054597152) (lf 3219847))) (node (node (node (lf 10134610055) (lf 138550948364346) (lf 10134610055) (lf 10134610055)) (lf 160532187676712) (lf 100344827939109294114947084) (lf 134706483585203)) (node (lf 96217938911371) (lf 1433647) (lf 133605361344659) (lf 1974497)) (node (lf 87421443301523) (lf 66524816023605) (lf 1794139) (lf 3293509)) (node (lf 86322065875085) (lf 1679561) (lf 1612345848116297798) (lf 136349106503696))) (node (node (node (lf 110511187435657) (lf 136353804124246) (lf 110511187435657) (lf 110511187435657)) (lf 126455515504774) (lf 113813078204559) (lf 134706483601589)) (node (lf 97316511015053) (lf 35737416605713) (lf 16443482325) (lf 3383707)) (node (lf 84628054252200188107210772) (lf 103916399648923) (lf 53332555817045) (lf 3424599)) (node (lf 1288047087694561294) (lf 127008023109831) (lf 136904835915945) (lf 1277980))) (node (node (node (lf 13624270987) (lf 138554169589866) (lf 13624270987) (lf 13624270987)) (lf 1400875) (lf 132505178595533) (lf 1024091)) (node (lf 1204243) (lf 106114751733905) (lf 118761685827734) (lf 3440927)) (node (lf 7969822190145161560200) (lf 35738221912093) (lf 139103053766861) (lf 3244397)) (node (lf 53328528793625) (lf 15638077641) (lf 62129722712141) (lf 123155906297886)))) (node (node (node (node (lf 1006706695) (lf 1917034) (lf 1006706695) (lf 1006706695)) (lf 123705863954585) (lf 129206509461643) (lf 16175177905)) (node (lf 25840603750407) (lf 7315267629) (lf 63228026216531) (lf 16980484285)) (node (lf 86321931657363) (lf 12416622771) (lf 123709622509721) (lf 3350935)) (node (lf 102815008776331) (lf 1441187618913452064) (lf 15101304993) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 126456722931776) (lf 13355901063) (lf 13355901063)) (lf 12081004712) (lf 13758980237) (lf 134156727763122)) (node (lf 113810124955783) (lf 1360112928808026126) (lf 7852433491) (lf 3162371)) (node (lf 118207768879239) (lf 66524279021593) (lf 6241869851) (lf 3162443)) (node (lf 121506572230797) (lf 1630279) (lf 127558852821190) (lf 1245208))) (node (node (node (lf 2885787659) (lf 131956025983066) (lf 2885787659) (lf 2885787659)) (lf 7046897705) (lf 114363102445710) (lf 66528306077785)) (node (lf 114910844559503) (lf 62126769446929) (lf 1761367) (lf 3326221)) (node (lf 119307280507029) (lf 103366643826842) (lf 68725718605853) (lf 3408225)) (node (lf 720663361889681550) (lf 963883583378350214) (lf 1925227) (lf 119857237147676))) (node (node (lf 42332338626571) (lf 58827026554891) (lf 114912858284177) (lf 942139)) (node (lf 5570224147) (lf 8855301943827497320592) (lf 53332287348809) (lf 3178789)) (node (lf 50029859676187) (lf 106115557187765) (lf 123709890928797) (lf 3482023)) (node (lf 18143888220177) (lf 15638012041) (lf 68726792233005) (lf 136350046027806)))) (node (node (node (node (lf 4764852231) (lf 2064508) (lf 4764852231) (lf 4764852231)) (lf 106113677893785) (lf 1053962173263995018) (lf 1990771)) (node (lf 96216999387275) (lf 11611234445) (lf 133605092925651) (lf 1139544861982818492)) (node (lf 954862087519248530) (lf 12685090997) (lf 123709622493337) (lf 3473729)) (node (lf 120409073868939) (lf 12953559225) (lf 1013430876934635680) (lf 1179664))) (node (node (node (lf 22541666230281) (lf 138551351017536) (lf 22541666230281) (lf 22541666230281)) (lf 1324114368224616454) (lf 15906611405) (lf 68727597867093)) (node (lf 7600770206283894702214) (lf 96768768655502) (lf 102762974726248130400632852) (lf 3285391)) (node (lf 963857191877664914) (lf 1116998273120764056) (lf 121510733373595) (lf 3440975)) (node (lf 6936696433977169445004) (lf 12027736546106405347334) (lf 127008761233574) (lf 119856968712216))) (node (node (node (lf 5033287691) (lf 128657893703776) (lf 5033287691) (lf 5033287691)) (lf 11342766217) (lf 53331750412361) (lf 1693419988130136120)) (node (lf 114910844559497) (lf 106114751783081) (lf 1540279456911474710) (lf 3391763)) (node (lf 119307280490633) (lf 1548349) (lf 53332555702301) (lf 3514795)) (node (lf 87421510402190) (lf 7047094345) (lf 130307900137643) (lf 136349911810076))) (node (node (lf 95118293082253) (lf 102815948431499) (lf 123709085556881) (lf 13946297028757492023354)) (node (lf 12013707411) (lf 32439150206995) (lf 66526963769429) (lf 3326245)) (node (lf 85232590957988797898440714) (lf 103916399665309) (lf 139103053717661) (lf 3309941)) (node (lf 53328528777233) (lf 50032947060747) (lf 132507057873069) (lf 105564793733166)))) (node (node (node (node (lf 9597689991) (lf 126456320278586) (lf 9597689991) (lf 9597689991)) (lf 123705863905425) (lf 5167996941) (lf 64329148555347)) (node (lf 113809185431687) (lf 12684992653) (lf 133604958691475) (lf 2072769)) (node (lf 47830836387863) (lf 16443220149) (lf 9150593986187843240136) (lf 3178821)) (node (lf 1286173) (lf 12953460897) (lf 15705358563) (lf 119856431841296))) (node (node (node (lf 84122371432583) (lf 136353267253326) (lf 84122371432583) (lf 84122371432583)) (lf 127005338427527) (lf 1504246261309063238) (lf 139104933028083)) (node (lf 1187857) (lf 35737416622121) (lf 14295916693) (lf 3449251)) (node (lf 1253401) (lf 4094124075) (lf 120960977551514) (lf 3162451)) (node (lf 8117414157133615890572) (lf 113812943986823) (lf 66528037642281) (lf 131951596797976))) (node (node (node (lf 10403029131) (lf 131956831289446) (lf 10403029131) (lf 10403029131)) (lf 15637815465) (lf 62128917192781) (lf 16712114361)) (node (lf 7674638247921714299016) (lf 132504104607919) (lf 119311441748119) (lf 3424537)) (node (lf 7969714099905612644488) (lf 68723839311931) (lf 139103322218715) (lf 3359079)) (node (lf 35736342749213) (lf 14564270279) (lf 129758144315562) (lf 102265185058846))) (node (node (lf 918828892453707914) (lf 129204361715851) (lf 132505178546321) (lf 8389566525)) (node (lf 14161207443) (lf 102266662445202) (lf 53332287234073) (lf 3326251)) (node (lf 120407194837147) (lf 139100906021021) (lf 1843297) (lf 3449251)) (node (lf 53330676293657) (lf 12175328519691929477130) (lf 1135039063399170220) (lf 131953073193006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fee3d082c50ff5 0x1fde16282cf0fed 0x1fdc3ca82c30f35 0x1fde22c843e8f2b) (w 0xeb2437c69b1021 0x113c201887187ca 0xf74226487388a2 0x4bc005487588a2)) (q (w 0xeec27184e7094a 0x21de2078403075a 0xaaa43cc7950c15 0x169c406487b810a) (w 0x182c3b486c70ebe 0x21f634f886f0f2a 0x1b9243fc78d0ebd 0x220e38888818f1a))) (q (q (w 0x204440a85bb1019 0x1134229846910fa 0x4a4005806504fe 0xf1c1d7869b0d32) (w 0x13942cc85df0792 0xeb420185db0c46 0x13ac34386430776 0x221628087ba90fb)) (q (w 0xe42443c78d0e21 0x19405a48899106 0x2236234844c9117 0xe4c38dc6c50e35) (w 0x205428087ae911f 0x2152449c80b1123 0x1c6242ac861110a 0x218637583930d86)))) (q (q (q (w 0x1a7434c887d1125 0x22163bf877c90fb 0x1dfc3b548958e2a 0x224a44bc60b0efa) (w 0x138c31185db10ee 0x1a7434c84eb10fa 0x149243ec6430d0e 0x112431184e307ca)) (q (w 0x1a1c34e86990bb6 0x16742d748938c86 0x9c252800a9133 0xfac22784e309ce) (w 0x1a74405489b87ce 0x100c03285de913b 0x4a409783ad0016 0x138c274851310e6))) (q (q (w 0x228628983ac913f 0x188c2ed840310ee 0x21de3218687113e 0x1dec44fc78d0e01) (w 0x1eb42dd86530556 0x16ec3fe47ad8f76 0x1c043be82ab0cb6 0x1c4438a86c70d7e)) (q (w 0x1eb40ff832d0726 0x27c4088795102a 0x18cc43980810162 0x1df43bf87508f5b) (w 0x195c3fec5870f77 0x22960f685869147 0x1e4c2dd82cf0c15 0x1d443b588a50fd2))))) (q (q (q (q (w 0x16ec196865a914f 0x194a32dc7e90f56 0x5d440f48a98b76 0x5a41a788a91096) (w 0x1d3436386e50386 0x1df432d81ed114a 0x204440a88a70d7e 0x4cc1f8845308de)) (q (w 0x1eb427381190042 0x18cc25286270016 0x1a2c34f869b0d32 0x16bc205889d10fa) (w 0x190c20183ad1136 0x99c43b8893081e 0x2a32dc6870bba 0x21cc07e87ad804e))) (q (q (w 0x196c27184e90c62 0x21dc449840f0c86 0x226e440874c8cb7 0x182c05282c30fb5) (w 0x1d443b588a7114a 0x16ec454877d0d7e 0x204445488148ed7 0x71c37286c70ef6)) (q (w 0x4c440687dd03da 0x46404080270016 0x188c27184e910e6 0x2274207865b0b3a) (w 0x1a6431988771126 0x196e43e86430d36 0x1dea3edc8a91019 0x16ec45485a710fe)))) (q (q (q (w 0x2044406881510ef 0x1e4a449c69b0d32 0x224a453c7ed08c6 0x166431983c7075e) (w 0xeb420186870bb6 0x21dc40848938776 0x21f4449865a9157 0xa4120465b8c86)) (q (w 0xf9c117844f04ea 0xef42db85af04b2 0x196e32d880690fb 0x96411782750481) (w 0x224e1de85b70b5e 0x1eb2443c8870e01 0x102c29d48ad80ca 0x22c612c85cc915f))) (q (q (w 0x113a32dc65b101d 0x10a443848b3804e 0x1da245bc44f116b 0x11bc1d648b98f1a) (w 0xeb245ec4691177 0x1eec32b4405880a 0x114443a83d2917f 0x176c032859d1183)) (q (w 0x230e002840f0bbe 0x205427888ab1019 0x100c2ed85991016 0xebc1e583bf075a) (w 0x1a7434d86990c66 0x133c461800b0c86 0x1b1437648c58d0e 0x231e34c88148ddb)))))) (q (q (q (q (q (w 0x114422784031175 0x1de43b348bb813e 0x89c2f886f10ecf 0x17c43b387228de3) (w 0x1d5c36945f1874a 0xae2391c7710da7 0x225c454476784fa 0x225e2dd82cf08c6)) (q (w 0x13c434d86331022 0x188c2ed48c9901a 0x1a24343840b0a76 0x232e44f87688c47) (w 0x1e5c34e88c91015 0x2c46288bb118e 0x1a1c32d84cf1186 0x173245dc643101e))) (q (q (w 0x16dc2ee825910fa 0x231445d859d0b5e 0x203c322869b0d32 0xe4a43ec6870cb6) (w 0x152c3ea48bb8586 0x224c1d648c3909e 0x190c2ce85db0806 0x224e00386870c8a)) (q (w 0xf7c28f48c5901a 0xaac0b1808110e6 0x3d407d80450586 0x9f41a7822f0fe6) (w 0x1e5c3d782fd04f2 0x1b1c38086751002 0x18cc44b88a90ef6 0x190c345869d0d32)))) (q (q (q (w 0x1914311880904ce 0x1a6c278832d1022 0x21ce19188c5099e 0x2326382876f0dd1) (w 0x21ce34c88731029 0x1124229876b1021 0x22aa3b5c69b08a2 0x16642ec876b075e)) (q (w 0xd3c081818b0c62 0x1a2c34d863305fa 0x22ae33a88088ed7 0x134c05283af089d) (w 0x114c161852b0fea 0x7b445283930b06 0x22ac40d87990fbe 0x113c1d784d28feb))) (q (q (w 0x161c2c184530a56 0x75407d81d28a57 0x28c29581d9119b 0x1f3a295c81b0f32) (w 0x764102838f06ba 0x19d43cf80a3119a 0x204444b87f50a56 0x1d1438a87510ed6)) (q (w 0x1dec3be86c70d7e 0x21cc46384f10cae 0x224c311869b0c66 0x14ae34e880b118a) (w 0x1dae051846f089d 0x21dc44b83af0f32 0x207c412882309e2 0x1a7434d8699103a))))) (q (q (q (q (w 0x19d43b5879e8feb 0x203443b8897075e 0x2044319881509e2 0x1a6431987f51016) (w 0x17742cc869d0d36 0x1dae345834d0d0e 0xaaa3fac6751091 0x7143fc83430586)) (q (w 0x7b42278081014a 0x19d43cf87e508de 0x203444b8877075e 0x1dec36386e50e02) (w 0x204440a84f10fb6 0x1a7434d86990fea 0x160c29781c48687 0x113c37287510102))) (q (q (w 0xebc36386bf08de 0x21dc3bd877d0f32 0x13c40f68653112e 0x206c41187df0b76) (w 0xd0c40e881f104a 0x100c1a683ad0ed6 0x177c2cc859d0c4a 0x18cc43e852b0bba)) (q (w 0x1a2c34e869b0d32 0x188c343865b0c86 0x4ac0ea4343901e 0x1a7c1a188028a57) (w 0x118c0fe85868687 0x196e09784e68c47 0x1afe33886731035 0x1142363c18d0a79)))) (q (q (q (w 0x16ec43c46e5916e 0x7b40f487a08e03 0x161c328860a8ed7 0x1c443a687690726) (w 0x1df611f85b48ca3 0x7523ccc2fd0015 0xd7c1c647db8426 0xc6e18d864a8feb)) (q (w 0x1fe61ee83e509cd 0x7123afc8b90ebd 0xc3c17f481d9192 0x1adc3798226903f) (w 0x20b42af88368de7 0x18fc31748239056 0xe4444181c690e7 0x1adc39283a490ef))) (q (q (w 0x1c96198822e8d6f 0x21e60e8812d100d 0x201243ec0a70015 0x1fca449c7f30166) (w 0x1d5c3aa487d90fa 0x161445bc719112f 0x1ce63b78738918b 0x161239dc7570e75)) (q (w 0x61400548cf9136 0x199c41348d18302 0x5ec005481b9036 0x1ca246ac17911a7) (w 0x235e37b83a50d7a 0x15b446cc46b0759 0xf1c22448db8ae2 0x23662ae88d891bb))))))) (q (q (q (q (q (q (w 0x15c62b8856d0759 0x14fa392c3330e49 0x228246fc5670802 0x128427148a18a12) (w 0x238e253800a91c3 0x1c5c15686c10e09 0x119623283ac8e0b 0x4f2472c8950cad)) (q (w 0x1dfc3a348e781f6 0x1364474c6e70e8f 0x1d163c6874491d7 0x1b1438448ed8ef6) (w 0x1c262b383ac8d8b 0x202c40384f11029 0x23c63a2874c91df 0x8ba361c6c30dd5))) (q (q (w 0xb5c11746eb84b2 0x63c05481d291e7 0x23de34e881691eb 0x2a47cc2d1045d) (w 0xe9247ac80511ea 0x1af437b48fb8e3e 0x103429f46bd844e 0x29e05381d28def)) (q (w 0x62c47ec12703a1 0x23e616b88f891ff 0x24061a780690699 0x240e0c7818b0015) (w 0x75a482c8b70721 0x9f42ef49078326 0x242e05981d69213 0x1772486c1010015)))) (q (q (q (w 0x1c141c8490f8b3a 0x1e363c687349223 0x245622189138e9a 0x205c408847b0ae1) (w 0x246639c86e8922f 0x246e11d85c50b69 0xc7426481b5022d 0x112403380b4923b)) (q (w 0x23ac0e3491f889e 0x208433a884c9243 0x103429d46bf8d7e 0xd7c1ae87d89247) (w 0x249e43081c6924b 0x3d426481ab022d 0xc4e189811681eb 0x24a615688c9038d))) (q (q (w 0x1266284849909c9 0x11441f28429090d 0x1b043b6492b889e 0xfc2497c60b125b) (w 0xa842ef43f18b86 0x10cc2ff4931852a 0xea41d584869267 0x24de1e5844e926b)) (q (w 0xcde19d822b066d 0xce6114822d0671 0xd341a881010601 0x105e21484168677) (w 0x24e6114822d0669 0x14f42a1842b0829 0x24f61e484509277 0x113a49fc17903a1))))) (q (q (q (q (w 0xa54142494188a6 0x1aba4a1c34f06aa 0xc37789458f0a 0x9ac1378947844e) (w 0x131626281169293 0xe424a5c3ed0091 0xa443c2ab110e 0x4e2357c6b10d5e)) (q (w 0x1ac60eb80050012 0xa1a4a6c02f089d 0xa1e15c82b70526 0x14f24a7c4bb0af9) (w 0x11b41d649518326 0x255607d800a92a7 0x11424abc0af03a9 0x19c2f049598816))) (q (q (w 0x16ec32c495b80ca 0x257e2f985dc92bb 0x1c5a39ac8b90e69 0x9f415a46c18d82) (w 0x1b06360876c9173 0x1c223b6c40b1011 0x258629d87098ac6 0x258e0ca84a30a85)) (q (w 0x14f24b2c0ff03a1 0xa6c15a4967832a 0x94c15a4295852a 0x25ae18882fe92d3) (w 0x2a308c6110bf9 0x25be095896d824e 0x1cfa465c8cb0555 0x1e14397473f8f0a)))) (q (q (q (w 0x23662ad88d88e5f 0xb0c3ff82c10f49 0xeec27347ff854e 0x12842a149718a16) (w 0x25d62f2860892e7 0x11423b0c77f0ec1 0xeec1d64977878e 0x25ee2ae83ac92f3)) (q (w 0x13a21b0c3610f95 0xeb24bec02d0062 0xeec224497f8982 0x260e11682f29303) (w 0x2616282850b0759 0x7424c3c3c909d1 0xc4418045938b26 0x25ea4c4c35506a2))) (q (q (w 0x8a4177498b8ab6 0x163c0e942ef85e2 0xbc4035844c85e3 0x1196235846485e3) (w 0xe9400189450e3d 0x41c01c803508d7 0x7bc0a381490216 0x41e18f864a8073)) (q (w 0x2540e941ef8d26 0x251623e83ac8e3f 0x74a46bc8d7044d 0xe1a4c6c0950426) (w 0x160a349c693063e 0x118c2c34905920a 0x1d5e3ab8770931f 0x14fa4c8c4a109c9)))))) (q (q (q (q (q (w 0x196a4c9c567080e 0x131c315465b9142 0x265e24d853d132b 0x266603180290015) (w 0x13924cdc40b0891 0x1e5a4cec4e907be 0x26863f9899f810a 0x14f24d1c8e909ad)) (q (w 0x70a4d2c5430856 0xcbc0a449a7823e 0xf742da4037806e 0x1ac20a432f87ce) (w 0xe3a4d4c53d0a76 0x189c32449ab86d6 0x23941c74649862a 0x26b60c9834e91cb))) (q (q (w 0x64c2a185d906a9 0x11044898580935f 0x23c42c349b188b2 0x205a4dac4d91367) (w 0x1a9434c880306be 0x1244245846a936f 0x146c28b83ac88d7 0x124644d85868917)) (q (w 0x21c22d89b9838a 0x26f60b681c29377 0x16ec28087fd0cb1 0x26fe10288cc8ffb) (w 0x27061d684950825 0x18ba4e1c3c709d1 0x25a415c49c58686 0x1aac34e838692d3)))) (q (q (q (w 0x113c014891e938f 0x1ac031844c9393 0x27360f688029397 0x100c4e7c5f90bb5) (w 0x274e10581d493a3 0x74a3aac7570ea9 0x964120475782fe 0x10fa4eac5af0b6e)) (q (w 0x27662c389d79226 0x18124edc4910385 0x23ac0e149dd88b2 0x277e22b858691d7) (w 0x58a4f0c2990505 0x1ca41d24115822a 0x278e0ec81d08e53 0x1164302875f0b4d))) (q (q (w 0xa043cc49e58b76 0xbfc004828293cf 0x27a6207800a8507 0x27ae3ac871b1355) (w 0x27b6271802f09c9 0x27be226802b0891 0x261c1e4802708a1 0x18143aa858093e3)) (q (w 0x1fdc39a860493e7 0xf4427149f588b2 0x27bc1e949f793da 0x116430449f98892) (w 0x27f6183863c93f7 0x18f4393874b0eed 0x16ec2d3463d874a 0x1d443a384d693ff))))) (q (q (q (q (w 0x16c401883ce9403 0x16da502c5af1407 0x22c42db4a078796 0x100c4fc48b18b5e) (w 0x14ea504c3ad08ca 0xe92505c4070aba 0x101c29d47278e4e 0x18c418a864a941b)) (q (w 0xa3c2f84a0f8c56 0x28463dd8652851f 0x284e22089130b09 0x150a50ac9150b0d) (w 0x44c2664a17832e 0x27ae4f58582899b 0x17742ed806d0825 0xba4172822e9433))) (q (q (w 0xba62ad88ae85cb 0x5f450dc373069d 0x287e07e800a943b 0x712510c3c709c5) (w 0xebc2214a23810e 0xc4e07b8312944b 0x12620f7c4c703dd 0x2a417844998252)) (q (w 0x1ae635c800285e3 0xa35dc6bb0005 0x1ad400146b38d66 0x3c636b80f08007) (w 0x89a35ac6ef044d 0x1c2c18642278dea 0xe9639083a4861b 0x12da213c733084d)))) (q (q (q (w 0x1e2433b44b78e86 0x3c63c580f08cef 0x109a186c78b0619 0x1e2c25b44278f16) (w 0x1b5e3bf86de896f 0x1b52368c76f0da1 0x1c7437046d58e3a 0x1b863c2872a8dbf)) (q (w 0x1bf2377c7850df1 0x1e1c35946f58f0a 0xe963c383a48d67 0xa37cc7790eb5) (w 0x1d2c36540038ef2 0x1b363a586cc8d97 0x1c9a35cc74b0d71 0x1c3c36746fd8e96))) (q (q (w 0x1bee38786fa8d9f 0x1aea37fc70f0dfd 0x12f432446bb8e1e 0x184621986108c93) (w 0xe42385c1eb1375 0x1b04304470f8e36 0x1c8620089f88e3b 0x18c2393c4bb1329)) (q (w 0x712395c62d097a 0x1d0e22287339232 0x1af23a5c17d069d 0xebc458436986d2) (w 0x1dbe196838e8eb7 0x12a23bcc92d0c11 0x1aec3ae477f820a 0x1e1e03282848f0b)))))))) (q (q (q (q (q (q (q (w 0x19623c4c71d0721 0x11023c5c393112a 0x21c22e87338e66 0x26561e6800a912b) (w 0x17844ddc2990bfd 0x2a513c5db13f3 0x752514c09b012a 0x27bc0054a2b8136)) (q (w 0x28be1c0822e945b 0x235a518c2e70536 0x8ba46bc5ed0bd6 0x5a429f4a33862e) (w 0x102c5134a3587e6 0x28de01584e8944f 0xee251cc1f91209 0x15e41d64017802e))) (q (q (w 0x125c2664a3b8aee 0x5e400544cd8c86 0x138c07f84ac947b 0x5c21f4a3f89ce) (w 0x167450740178882 0x290e2ce85da9483 0xfcc1d3875b0fed 0x10f42ce85db1432)) (q (w 0x27f64fe86588eb7 0x291632184970c55 0x16d24fec9fd0ca5 0x19143164a478782) (w 0x15c00986ba9493 0x1d04009c443087e 0x134c26c80ef0926 0x292e216841481df)))) (q (q (q (w 0x176a526c0ff0015 0x13a2527c5f5080e 0xffa528c3cd025e 0x294e221843f00ae) (w 0x18143058425051d 0x1af43b2428f8b76 0x29560c389728ecb 0x295e0cb84110a7d)) (q (w 0x110252cc315045d 0x75c29f808107e6 0xc5417f4a5b8326 0x16dc1f085b094bb) (w 0xd541be828494bf 0x298e1ba835094c3 0xd3a500ca010b05 0xd7451c4a658312))) (q (q (w 0x290c2158a189473 0xf342734a678b3a 0x29ae46781c294d3 0xa04536c18506a1) (w 0x4bc094800a94df 0x14fc08184aa94e3 0x29d6018824094e7 0x29de1b8827906a1)) (q (w 0x28fe1d483c1147d 0x5940b380f3022d 0xde41be822e81e7 0x29ee0138a4c94f3) (w 0x15a62b485650759 0x26ea4b6c09512d9 0x26ee2ed85e1086e 0x294c53ec72f11f5))))) (q (q (q (q (w 0x16c453a85ae94ff 0x2a06082830094eb 0x75c27380811449 0x2a162fa85da9507) (w 0x141e28885070759 0x2a1e2a884ed0b01 0x28162d783df1409 0x146628e85190759)) (q (w 0x1476260843110e1 0x71a438ca730a75 0xe3a0a1c0c30286 0x60c29e4a7386be) (w 0x2a2e1af83909513 0x1cc24e7c407139d 0x129c3184a8d8d76 0x10dc216853a951f))) (q (q (w 0x2a4e08c84e89523 0xeb21c1c383145d 0x8ac17f4a2f8862 0x2a3654683fe952b) (w 0x1dfe315877f0c59 0x22ba54bc3c70b5d 0x10044384a998972 0x2a7620183ac9537)) (q (w 0x22ce1e488b309cd 0x2a7e04f80990015 0x12f626384bd115d 0x74a54dc3ab1535) (w 0x58a469c9bf11a6 0x26fe1e9802f004a 0x14fa550c7550c11 0x6c1db4aa38ad2)))) (q (q (q (w 0x2a621dbc4d709a6 0x192434b4a998982 0x2a162018a848c93 0x15ea3ddc7bb0b05) (w 0xb3435e4aa58752 0x65c0054aa78592 0x19041174aa9832a 0x2ab6215897e9557)) (q (w 0x1132557c5b90b69 0x6542a14ab1881e 0x100c4464ab3894e 0x119e2338952911b) (w 0x1d624a9c46d1301 0xeac28f488f911e 0xfac28f4ab5874e 0x2ae6319862e956f))) (q (q (w 0x1dda55dc2fd06a9 0x1d542c347778dfa 0x161a55fc605157b 0xebc4a04ac189e2) (w 0x2b0e1e584509283 0xf1c27380ff1441 0x16bc1f588b0958b 0x28465088586958f)) (q (w 0x182a564c4330759 0x118c4c78acb8eaa 0x2b3e1df844e959b 0xd3a568c5bb0c15) (w 0xeec2714ad38f32 0x2a844c74ad58942 0xb8c1174ad788c6 0x272c4aa4ad985ce)))))) (q (q (q (q (q (w 0xfac12f85cc95b7 0x12fe25f811695bb 0x17fa56fc59d1161 0x1a1e343864b045a) (w 0x202a526c02d1499 0x102c5614ae18d46 0x1ebc29587dc9587 0x14ae0ec81f103be)) (q (w 0x29a4571cad11019 0x1a6c40a88ef1022 0x156427588170d32 0x201422d85850b0e) (w 0x1c6444b8717125a 0x23bc4c74ae59016 0x20341e5892b14d2 0x1e5c40588150b76))) (q (q (w 0x205c34c860b0c02 0x24b423185850ab2 0x202c38c88970e2e 0x2412495c79715ca) (w 0x114c22783c911de 0x1a8440b85590b0a 0x2b9449588110d36 0x83c105880b0f2e)) (q (w 0x24ae1c88719112e 0x113c1e488ef0b05 0x205c2ac858508a6 0x1a9c34d86a11016) (w 0x2b9e205880e95cb 0x2ba633386651012 0x187c575c62b1025 0x169c31984890b32)))) (q (q (q (w 0x23bc2dd88a909a6 0x2ba440b8699102a 0xf2c1e4880d100e 0x1d144f7844f075e) (w 0x1c54442871110fe 0x1c6444b8ae51022 0x1ad437a82708b4f 0xd74182836700aa)) (q (w 0xe4c15482ad0baa 0x16d43f982310722 0x16ec40683cb0efa 0x182c30485b90b7e) (w 0x17442cd40558a56 0xc1c35e875d0c32 0x22a430285a90cb2 0x8c411f880d0b76))) (q (q (w 0xb2416687f3056e 0x221402a82bb0586 0x1c6c362887f125a 0x1d643a687530ea2) (w 0x1fca02ac52b0b0e 0xc1e15d82c3056e 0x14ae2dd85b51019 0x1d4c496860b0b72)) (q (w 0x202c40a88ef0b0e 0x1ebc4b688d28ba3 0x7fc3cb87c70fba 0x76410081f903da) (w 0xfec23584d68c0b 0xfcc2a1880907ea 0x110c22083b1076a 0x161c3a6878d0e8a))))) (q (q (q (q (w 0x204c4d7863087eb 0x105433486631002 0x199c4048543134a 0x1164408869b102e) (w 0x201c3d784f307ea 0x3fc09880fd024e 0x28c04a88050016 0x181408c8081039a)) (q (w 0xfd64558800839b 0x205a1fdc18f0322 0x1a6c20ac7c70ab2 0x11643cb8811040a) (w 0x1284409446b88b6 0x135c33588070c33 0x11ac2c3874d0e8a 0x74c40788050232))) (q (q (w 0x19c208840d03ae 0x151429e853f0912 0x1a441a8461f87f6 0x25cc29e875d80da) (w 0x1d742a148ab8942 0x201c26b84890a7a 0x205c40988011156 0x1d76332866b0ce6)) (q (w 0x2004348828106a1 0x204c331866f102e 0x122426b88070942 0x203c20885430a7e) (w 0xfec0eb81190eba 0x187c2c1874d0e8a 0x22ae1a888008ebb 0x26be19f896d86ae)))) (q (q (q (w 0x1e5c16082ab0722 0x20404a887d00ca 0x1d6438d86c50eba 0x2c1fd861f0b06) (w 0x205c1bf87c68c3f 0xad23aec5490a96 0xaec16187f310fa 0x2bb6338880e95cb)) (q (w 0xd441ab875d1209 0x203c400828115ca 0x1a6c40886710cea 0x187c4048667102e) (w 0x204a30fc00b07f6 0x1524482475d9486 0x2bbe34c89b7102e 0x2bc6196888f0b0d))) (q (q (w 0x234a579c3fb0015 0x24fa469c1d50256 0x25404d800b0c0a 0x1f1c3ee87af11a6) (w 0x7e40f681ff0f2e 0x28f2100c1d90402 0x177c407460580c6 0x25b2469c5e30bca)) (q (w 0x187a49fc3911516 0x8042bf84cf11de 0x234c38e893e92db 0x1a8434c8811102e) (w 0x1c7610082c112da 0x14a42a2853d1011 0x110426b85810912 0x1dc43c68745112e))))))) (q (q (q (q (q (q (w 0xb1446986090ed2 0x1aa440b88ef1022 0x1c74401869f0d4a 0x14a6267857f08b6) (w 0x2024407856114ad 0x19a433386651002 0x14a4405869d102e 0x2a40338065100a)) (q (w 0x464093887d0016 0x204302887903a2 0xfcc469496d8406 0x24b439c86090882) (w 0x20040c98808947b 0xaaa57ac6690cce 0x1c3c39e4af784ce 0x163c3e38a5b06d6))) (q (q (w 0x20240e881d90412 0x19a43338af51002 0x205c40887ff08ba 0x1aac34e86a71006) (w 0x24fa387c7970fe6 0x296e38d86c515ee 0x204457bc6a91005 0x204257cc2c50582)) (q (w 0x2bee35286a90ba2 0x15142a4853f1011 0x11042c283f315fb 0x200c52d873d0eb2) (w 0x202c0e881d915f6 0x174257fc4cf15ea 0x1a7c40888030402 0x2bfc40b86990d36)))) (q (q (q (w 0x1c3c405845b15f2 0xac40287f30f2e 0x2bc056809b0052 0x2bfe2678081004e) (w 0x24fa38ec45b0e39 0x25b438b87c703ea 0x204409c845d147a 0x1a74353870f102e)) (q (w 0x194031871d1016 0x10f405c800900ce 0xa9c57f84cf0102 0x150a387caf9017e) (w 0x203c409840b094e 0x199c33286631012 0x205c49fcaf50e3b 0x2014054800b0d3a))) (q (q (w 0x2a4b6caff0e1e 0x1c3c40280a90e3a 0x99c4d74b0195fe 0x227c38d82ab0722) (w 0x118c4c786510eb2 0x1a6c40a88ef1022 0x20458088170d32 0x202c1008af9099e)) (q (w 0x19d4400496d92da 0x6340c583f4935f 0x2a4005896d1603 0x1c3e57f870f100a) (w 0x1a6c4b6c667102d 0x15644f54b039022 0x8143d787c7065a 0x8040e681d10416))))) (q (q (q (q (w 0x202c4778817102a 0x133c353869b0d42 0x99c45549eb95fe 0xaac1ab835d1157) (w 0x1d6438d86c50722 0x1ebc3e384f30b0e 0x11640e8820b040a 0x20441618201039a)) (q (w 0x2540058b0113d6 0x204051880515fe 0x204a0e6c70f0f2e 0x198c3198b058c5e) (w 0x2c263c18b078cae 0x1fd415583571155 0x2c2438d86c5071a 0x3f43d784f5065a))) (q (q (w 0x20540e8812701fe 0x1a743518213102e 0x204416181cd1016 0x2540058b0113d6) (w 0x2bfc040870f0f2e 0xdac2ac8904839b 0x204c13e8aba871b 0x2bd4400870f901e)) (q (w 0x1fd633486650cc6 0xcac1488051128d 0xe4406083b5064e 0x1b5422184410726) (w 0x19443ac878d0e36 0xb3c100858715ae 0x2054408880b08c6 0x205c34c869b0d3a)))) (q (q (q (w 0x23ba028c0e70fea 0x22ae34c83b58d3a 0x14445587f5102d 0x2bfc43e84cf0102) (w 0x1fcc05087971126 0x2acc4044051839a 0x2fc3fa80b8839b 0x200c34f881715fe)) (q (w 0x27ae004843d00a2 0x2874584c6691001 0x2bfc30281d101fa 0x1e5c108869f102e) (w 0x1816028880313d6 0x204c1f981cd1001 0x198c4d886690cce 0x20430287c70ab2))) (q (q (w 0x1a94477869f102e 0x202c3548811099e 0x73602888030d56 0x2be408c89e315ad) (w 0x18c3cb852911a6 0x2c04a806700ca 0x2bfc04081cd10fa 0x1a94477869f102e)) (q (w 0x202c3548811099e 0x73602888030d56 0x2014054893f0015 0x1a7c40b8aff039a) (w 0x2002028c0511006 0x7361ab835f069e 0x1c05f893f0171 0x1f1a05cc009054e)))))) (q (q (q (q (q (w 0x7640fb81d102f2 0x181619688148a53 0x1c6c40889ab0d42 0x160c48287590586) (w 0x1f1c401836b0ab2 0x82c10282110f5e 0x24fc57a81d0927f 0x116448a858093c7)) (q (w 0x13a44088559075e 0x5e408186a90f8e 0x76410081d11006 0x1e5c051880513c6) (w 0x201c09880810172 0xc1411340b980a2 0x182435c82910656 0x17400e83910726))) (q (q (w 0x110c220871b125a 0x1d643a982ab055a 0x19442c3889f0f1a 0x76161880508b2) (w 0xc140278011128d 0xe4c06080c30656 0x1c6c36a828b0722 0x227c3ac82ab055a)) (q (w 0xb0c3288ad7131e 0x74051879708c6 0x205440888030402 0x205c34c869b0d3e) (w 0x7607380810172 0x2e6352820d1121 0x128c145c66d1011 0x1394448c4a51026)))) (q (q (q (w 0x201c09884eb122b 0x245200ec01d00a2 0x2bd448ac1310b26 0x74405869d102e) (w 0x205a00ec051100e 0x27ae34e89e395ea 0x2014469845d0c11 0x139a50ec0a900ce)) (q (w 0x164e013802b0b26 0x7ec43cc8790f5d 0x28743b98a5b03b2 0x2c4c6879700ca) (w 0x204416189eb0b26 0x1a743538803102e 0x14440380810d56 0x2bf42c24593803a))) (q (q (w 0x26361008a5b0eb2 0x2a0c50ec12d0f5d 0x187c3c684eb0a02 0x1a6c40a88110ca2) (w 0x8044c688170d32 0x19c02888070102 0x201422d8af900c6 0x1e5c2c9880b0152)) (q (w 0x296e00e800b012a 0x205428080b910f1 0x76443c40b98d4a 0x1d4c05c8ad70c46) (w 0x205c40888d3147a 0x296c401869f0d52 0x1e5c4028af908b6 0x2a4033806500c6))))) (q (q (q (q (w 0x144040800b012a 0x7600e85931016 0x149430583eb0a55 0x1aa410688151022) (w 0x1c041dc40b98d4a 0x1ad440a88110dc2 0xc1412486990d36 0xaac15688170512)) (q (w 0x200c4c683910726 0x11041ea83f30172 0x1e3449680c30886 0x1d4c38d86c50daa) (w 0x7642c387590e9a 0x34153808103a2 0x139c25c84eb0052 0x144403802709d2))) (q (q (w 0x2bc402845b0056 0x1e5c57c85931016 0x18ea05cc01d0136 0xdac25b80f10c3a) (w 0x154c085832d0282 0x1bf43ba803d00e6 0x1bcc35786cb0d9a 0x107c1ea86b5044e)) (q (w 0xa241828249009e 0x30406184430882 0xe441c982ab055a 0x1c6c36286d50f1a) (w 0x161c3ac874d0e9e 0x13e57c845b0402 0x3c6401869f13c5 0x139c2758169009e)))) (q (q (q (w 0x201c01384e90912 0x201404d87970056 0x202c00e800d015e 0x2e404080510b26) (w 0x13ac1d78a14803b 0xd52057c4e509d2 0x1a6440b40b984fa 0x2ba0a0c8150217)) (q (w 0x20422d85291122 0x4c405087971126 0x743f980ad10fa 0x21f2057c051100e) (w 0x14440380ad122a 0x743f980af1016 0x1c443c68442883f 0x13a40fa8a8b075e))) (q (q (w 0x62c08187c71002 0xb3c22e841f02f2 0x1a9c40188171022 0x2bc40586ab0d3a) (w 0x2b43cb887d0262 0x743f988930142 0x760408051100e 0x20343a985bb125d)) (q (w 0x13a427583cd0b0e 0x24b4571405193da 0x161c0198753047e 0x76427584dd02b6) (w 0x96c25f8162815f 0xadc14982f30456 0x139c01880250572 0x7644088051015e))))))))) (q (q (q (q (q (q (q (q (w 0x139a057c01d03aa 0x1944275878d144a 0x2bc3f98089009e 0x2bcc00680510912) (w 0x202c4018225059e 0x1a7434f88151022 0x7640b486990d36 0x2c0405f801d03aa)) (q (w 0xb3c581404f93c6 0x15244628a8a80a3 0x20542808af0815f 0x14405788170d32) (w 0x200c40488010f5e 0x5fc0be82031016 0x7640278209040e 0x2022027c01d03aa))) (q (q (w 0xd7433a87c702fe 0x203a028c8010722 0x19b433888130eb6 0x64c404878d1022) (w 0x182c2dd880d00a2 0x1d4c2f1871b125a 0x161c56b87590e9a 0x2054408880b1006)) (q (w 0x1a6c34e869f1156 0x7540ec89e30d32 0x2a028c04f003a 0xad415b8069005a) (w 0x2be15d8af90fe6 0x205447785011439 0x16742f0415b8afe 0xe94364803a8407)))) (q (q (q (w 0xf5c25782510842 0x195c0a485870b06 0x1b5c44b84d70cb2 0x1c5438c8745110a) (w 0x205419683930e22 0xee40384f303fe 0x24142ac87570f8d 0x2bbc4db88171012)) (q (w 0x7fc279803b0d32 0x46400e89eb1016 0x4cc403800d0396 0xfec005812b0f5e) (w 0xdac40b425181f6 0xec2a58699120a 0xe960f8880709e6 0xe9420fc9eb1015))) (q (q (w 0x5f40c987c71012 0x3408c82511002 0x2c09587af0266 0x278a128c0fb07f6) (w 0x94407843a58d32 0xfee227880484a3 0x152c2a788f71015 0x12be35288028843)) (q (w 0x384010805f0015 0x278a02fc0fb01c6 0x12fe40884b78d36 0x25b226ec01d060e) (w 0xb426e88030d3e 0x2c0c789ae8a53 0xe820c7c0fb0a52 0x137440186a50672))))) (q (q (q (q (w 0x36c21a807f053e 0x2c095802d0042 0x63c40487570322 0x3ec12882bb00be) (w 0x17e3cb801d0396 0xe3c19683a51029 0x82c3d781d90e36 0x8143e3880106ba)) (q (w 0x17c0ea82111006 0x5020c7c797003a 0x161c2c285010ab2 0x11ac2d388048283) (w 0x14041968583071e 0x50422983a5102a 0x634579820b0f5e 0xd740ec87db1016))) (q (q (w 0x200c10287c71002 0x7402f81d50422 0x64c0c787590f2e 0x139c25c86e484a3) (w 0x24fa19cc9870792 0x1a8440b88150a02 0xc1c3f988110d36 0x200c0ec801d056e)) (q (w 0xaec10587af0422 0xad413e8aec89bb 0x12dc40882c30fe6 0x200c0028007033a) (w 0x202410282bb0422 0x7402f81d504a2 0x140440a419d8f2e 0x1d642c183a5874a)))) (q (q (q (w 0x674579818b031e 0x76412888090842 0x82c3d787db1016 0x17c0ea82050f8e) (w 0x201a0c7c797003a 0x28e427584f309ca 0x40c40488010842 0x1f6c405818d0316)) (q (w 0x82c3d782111006 0x17c0ea82050f8e 0x62e0c78797003a 0x202c10583a50f5d) (w 0x7402f81d50fb6 0xcb4463419d8f2e 0x9463338393102e 0x6742c187590e36))) (q (q (w 0x1f1c10587af0842 0x844401818f040a 0x7643cb87db1016 0x67600e805f03aa) (w 0x204428086a11029 0x201423584591472 0x225c0a084530b4e 0x20041ae83910e32)) (q (w 0x1ebc0ce88090326 0x63c10287c70416 0x844401818b15e6 0x7643cb87db1016) (w 0x17e00e805f03aa 0x2014350833911dd 0x15fc231845b1022 0xce402788048283)))))) (q (q (q (q (q (w 0x278a027c05f003a 0x740a0804f1156 0x2c0457981cb00be 0x5060be89ae809f) (w 0x118c02a80511009 0x1a6c40a8811059e 0x278c02f801d0d32 0x2bcc0e581410f8e)) (q (w 0x263a027c04f1602 0xb3c25f4051911e 0x1f1c112835d1256 0x20240c9817f1002) (w 0x72c5808af3009e 0x15fc02f80bf003a 0x28e4400404f8712 0x2bc3ab81930f8e))) (q (q (w 0x7402f88cd03aa 0x154128880880ab 0x2bc2c187590e36 0x4cc40384f300be) (w 0x2334579812b0f5e 0x15600e804f03aa 0x2054408832d00a1 0x152440b86990d36)) (q (w 0x201c279805f015e 0x2bcc09587af0266 0x7402781d5119a 0x225c4c7405180aa) (w 0xe4434d87191022 0x20042ac835d102e 0x20243ab81930f8e 0x1ebc279805500a2)))) (q (q (q (w 0x2bcc099812b100e 0x13c0ea88cd015e 0x235a027c05f003a 0x3c2028c5bd0b7e) (w 0x202a027c41f009e 0x7f402ac8030d56 0x7dc02a40af83f6 0x4ac46a87c703ea)) (q (w 0x7640ea80af0f5e 0x13e00e805f009e 0xe6407e834f1611 0x75c0e9869f102e) (w 0x25d202ac01d009e 0x9ec40787f315f2 0x2c2402fc3510502 0x24b41cc80550016))) (q (q (w 0x204423185890ea6 0x156410887970d52 0x1a7c40b82070f8e 0x76435281d702b6) (w 0x202c00e804f03a6 0x2be457d40558d56 0xb401782b70fe6 0x1e5c23180550266)) (q (w 0x8441cf880b1022 0x7640eb86ab0d52 0x15600e804f03a6 0x2b5c34c8683102d) (w 0xbc01683910ba2 0x15440182cf0afe 0x263c3ac871b08c6 0x1ebc27981d303b2))))) (q (q (q (q (w 0x75c09988070256 0x109a057c01d009e 0x15341fb806f0bde 0x1abc35b86f30926) (w 0x43436c86db0e7e 0xc2c25880eb0c6a 0x51c26b865707aa 0x1d1444280370292)) (q (w 0x1d343a787510dbe 0x13cc2c389b50eb2 0x114c22d83fa806f 0x205c40a832d006e) (w 0x2bc408869b0d42 0x46405f8225033e 0x15440181d303b2 0x4cc403802f001a))) (q (q (w 0x13c0eb812b0f5e 0xe5201bc57f003a 0x205438d836b065a 0x1a6c3508759102e) (w 0x116423588110b06 0x764229844f100a 0x13cc01780551006 0x201c26e812b0f5e)) (q (w 0x1f1c0eb802d0266 0x74c01b8797040a 0xe42037c01d009e 0x15440180af86d6) (w 0x8143e3802d09ba 0x1d6438d80370f2e 0x1ebc279806f0b0e 0x201c0e981d90256)))) (q (q (q (w 0x7402781d70266 0x205c34c803a80df 0xdc3cb84dd00de 0x15440181d30232) (w 0x1ebc099802d001a 0x7402781d70256 0x18dc31c8050801b 0x24b432b86590c12)) (q (w 0x117438a8717110a 0xcb41678805072a 0x113c3e3836b09ea 0x205c40a88110f2e) (w 0x1a9c10985950412 0x34405869d0d46 0x4ac01788070f5e 0x74c0ec81d70266))) (q (q (w 0x154401801d009e 0x3fc07e8b06801b 0x75c403813909ea 0xe5438a8885001a) (w 0x1ebc3518815065a 0x1a9c40882cf041e 0xdac0ec82130f2e 0x154401869d102e)) (q (w 0x13c0e982090f8e 0x17ac3044037803a 0x200414083548077 0xd417a86bb05ee) (w 0x1440848145061a 0x1ca4304860b0c9e 0xec01c850309f6 0x1c4c08c8975101e))))))) (q (q (q (q (q (q (w 0x1c5c49687150dae 0x1a8c40a832d072a 0x2044167820f0f5e 0x76410987970d4e) (w 0x200c34e881706d6 0x74c10487c700aa 0xdc098800b0096 0x3400e804f03ae)) (q (w 0xe63388808806b 0x2ac4206803b901e 0xd422e8805089a 0x1e5c01b81310016) (w 0x1a9c10985951022 0x7402781d303ae 0x103401c4035801a 0xe63638808806f))) (q (q (w 0xd440585450a92 0x7402781d701fe 0x1d343a284d880a3 0x464037c0510b06) (w 0x201c27981d303b2 0x1ebc01a880b0262 0x7402781d7024e 0x15142a5803881d7)) (q (w 0x1d3410285830f8e 0x136423187450f2e 0x205c34d8811136a 0x1ebc40384f301d6) (w 0x2c09380ff0262 0x7640eb8119006e 0x202c006804f03a6 0x113422783af006a)))) (q (q (q (w 0x19b44094037803a 0x202407e80ff138a 0x2ac4005844d0816 0x75c0068037101e) (w 0x205a01cc01d009e 0x201c279803900de 0x2c09381310f5e 0xebc01b880f1562)) (q (w 0x7640eb8119089e 0x3400e804f03a6 0x73201bc0351016 0xe602a8803009e) (w 0x74c0ec871d0c3d 0x154401801d009e 0x1be01a880b001a 0x4c43d784f3100d))) (q (q (w 0x9ec58440eb824e 0xe441618ae50fe6 0x7642c287590e36 0xd4405800d0016) (w 0x13c0e980551006 0x1bdc40440f1803a 0x202c02785450a92 0x3c44084109806a)) (q (w 0x202c075815b0d42 0x13c00e81d7006a 0x81402f879681e3 0xdac1af87c71002) (w 0x1d4c49680f106ae 0x3ac00581090b0a 0x1bc0ad86a11022 0x13c0e981d903ae))))) (q (q (q (q (w 0x3402a8803003a 0xdc22980351016 0x168c247876c80bf 0x114431785af1026) (w 0xebc2dc8633101a 0x135c32c86570ffa 0x1d14442832d136a 0x1d343a887af100e)) (q (w 0x49c07f80fd0262 0x56c408861f0b0e 0x205c34c869b102a 0x46401b845300be) (w 0x13c0e981d903ae 0x3402a8803003a 0x204a01bc0351016 0x195c319862f0c36))) (q (q (w 0x1d443a2888509ae 0xcb422c85870e9a 0x1a6434d88151022 0x200c0e981d90232) (w 0x3fc01b880500aa 0xd440580eb01fa 0x4c440381270f5e 0x17e00e804f03ae)) (q (w 0x241416187f50fe5 0x3f401c80551006 0x3ac02f881700a2 0x13c0e981d903ae) (w 0x1be01a880b003a 0x2052084c665101d 0x1bc40886a10ede 0xe42c187590e36)))) (q (q (q (w 0x1ebc02f881700a2 0x75c09380fd01d6 0x7402781d303b2 0xd440580551006) (w 0x1460ad861e8073 0x740e981d903ae 0x13c01c80351016 0x17e00680551006)) (q (w 0xe44037c6c112e9 0x1e5c20882cf101e 0x1f1c40482050a7e 0x3c42a285590a92) (w 0x76401c861f0016 0x200c00e804f03a6 0x204422c800d00aa 0xdc402805f0d42))) (q (q (w 0x17c08580351016 0x75c34c805080bf 0x7402781d303b2 0x202c00680551006) (w 0x2632028c039006a 0x116c3f98af90112 0xd443cb806d04f6 0xd7c3e38801040a)) (q (w 0xd5c028881706d6 0x201401c800b00be 0x3401a880b006e 0x13c0e980551006) (w 0x2ac226400d803a 0xdec1bb822e803b 0xde1b2838e806b 0xafc35a4039864e)))))) (q (q (q (q (q (w 0x25e4273404f857a 0x15613e87f280a3 0x1ae202fc3c90cb5 0xeb2075c17102e6) (w 0x89a078c5730ade 0x150a086c2bd057e 0xc441aa41418326 0x1a9c408414586a2)) (q (w 0x5fe0c4835082b7 0x18aa0c5c6a11021 0xada0c7c4c30972 0x9f41a8419d813a) (w 0x29605287f28397 0x2a0e6c59d031d 0x11420fec0ab0162 0x12e425442078156))) (q (q (w 0xeb421985de8413 0x84e30982b48423 0x9464b482450571 0x1f720c7c18f1025) (w 0xbde0f582f5801a 0xae2186c8f11149 0x734409435f8062 0xe661678796872b)) (q (w 0x14ea1d2c4c112f5 0x204a1eac53f0206 0x47c49042fb85f6 0xfee11d85b087ef) (w 0xd3220fc379045d 0x10b4209442185f2 0x1102213c5e10bba 0xea4291446b9226)))) (q (q (q (w 0x1ddc4fe448f8a42 0xd4407e88ac8963 0x12de0e881d3069e 0x1e2a25fc2fd069d) (w 0x22a226ec2c30b76 0x27cc3a8867b110a 0x27e227dc5bb0b02 0xeb2281ca430b3a)) (q (w 0x16740e68a0507d6 0x2c3cc8a8e8a43 0xbe4320862c8a47 0x14ae11d82b28a53) (w 0x15361a881010699 0x6e40dd829f00f9 0x16260b781c48a9f 0x237c2c9c3bd0759))) (q (q (w 0x169e031800a8b2b 0x113a2dfc1f70f89 0x14f22e8c3c9013e 0x293427345ef8e12) (w 0x9b4465461389c6 0x9c2d3426d92ea 0x186e18883868b4f 0x12ec517461d8536)) (q (w 0x18aa30fc5430a7e 0x113a311c63114ba 0xf7c1e84417882e 0x18c21e8c4e909ca) (w 0xc5431846378942 0x251a18ac4a10c56 0xbfc31846398512 0x262231dc4a1062a))))) (q (q (q (q (w 0x1bc545464184f6 0xf7430f406f859e 0x17844f085da8c9f 0x1ade1e385b68cf7) (w 0x193e228864f0899 0xeb2360c19103a5 0xf1c4ea46c78782 0x1b3620585e08d97)) (q (w 0x8ce11a8233128d 0x1b661f583e109cd 0x16da36dc2a10bfd 0x139a380c0290056) (w 0x1b642e447138782 0x1cfe01785b68e3b 0x22a23a7ca61069d 0x126c2f7475b8c66))) (q (q (w 0x10ac226476d875a 0xf4e1ef83d28edf 0x10b62ee842d0bc1 0x22604480930f25) (w 0x2243f180850f39 0x1dd622c8abe8113 0x11ae22c846b0b0d 0x1dae401876b0fb9)) (q (w 0x1576203855d0a7d 0x17723bbc5590b05 0xb0c408478b8bee 0x1fd622c84408fb7) (w 0x10b42ee86db06a1 0x20a404987e08db7 0x21f60c688fc90f3 0x223e15a89990565)))) (q (q (q (w 0x9cc448c3510a9a 0x14d425d84ac9127 0x22b6139822e895b 0x232e316872b0635) (w 0x195a466c2550669 0xc3c19a47bb8f76 0x16742db48d384aa 0x23f62ce85b091af)) (q (w 0xaca489c3170699 0x28aa12ac25b04aa 0xdf419d49158416 0x24ae25d84a89243) (w 0x9d4497c5fb0bb9 0x9cc14a8350927f 0xc3e187891292eb 0x244e22d84631079))) (q (q (w 0x25e62a4854b0fb1 0x1ede42885010f6d 0x75a4bdc4a507a1 0x64c1a8498d815a) (w 0x1f3c2ac88529333 0xecc402497992f2 0x38c21a807e935f 0x19c4b949b581b6)) (q (w 0x594262815c936f 0x106095804113c3 0x204a213c27d084d 0x9f42f049e38c62) (w 0x244b2893a93d7 0x150c082834e92cb 0xbf44094105832a 0x27e634f881693e7)))))))) (q (q (q (q (q (q (q (w 0x27f627289ed0269 0x672502c23f056d 0x11dc4a24a1d8472 0x9c01682b6928b) (w 0x28be14c822e944b 0x28e616d82d5045d 0x224e150829d1125 0xf251ec2750f15)) (q (w 0x1212008c3db0022 0x161201ec483074e 0x16ec303448388b2 0x290e1bf817e890b) (w 0xeb252dc06b0331 0x62429e447f88fe 0xfac1ef889894bb 0x2a0e2e68a7494c3))) (q (q (w 0x12a2545c22904ea 0x2a0a1e7c3cf000e 0x102c2264abf8456 0x2b8e1b8835095af) (w 0x2b9640a84f50f5d 0x1ee2576c3e70b99 0x216a27ac4f109ea 0x13d627a87c109e6)) (q (w 0x1ed642185010f69 0x211a3dcc5010f55 0x27da3dac4f50f6a 0xada3e0c4e307c2) (w 0x84a421c25f04b2 0x1822109c9cb00d2 0x1d343b485810d02 0x1a042c048478f1a)))) (q (q (q (w 0x9c437f87308d03 0x199c334805d07fe 0x1a043ac86c50556 0x17ae30485eb0bda) (w 0x1742aa8a7d07fd 0xaac3338a870b02 0x1dcc3b886c5112e 0x110422183b10bd6)) (q (w 0x201202ec459108e 0x1fa2f5c81108b2 0x11a440245ed80c2 0x11a63f980931342) (w 0x59a340c90f1025 0x24c40246ff8222 0x211e44c88128ee3 0x18421d2c50b0749))) (q (q (w 0x40c2564611853a 0x461258010895b 0x2452125c58d05e1 0x142426642f18256) (w 0xe360fc838c899b 0x2592020c22b0081 0xe9c390458d831a 0x2ec00280bc8e43)) (q (w 0x4dc003813a8177 0x4de2bb84cc817b 0x10209dc0090c81 0xa642fe4041800e) (w 0x21740f087d8899b 0x1cac325862c8aef 0x19060138a368bfb 0x66600280070331))))) (q (q (q (q (w 0x1aba48ac5450a79 0x167450143fd87fa 0x102c32748999132 0x210422d87a892cb) (w 0x1e4422d87cc9407 0x28de2c387e68f9b 0x173253ec069111d 0x1682543c5b114be)) (q (w 0x1d942e04aef8c52 0x1e8422e88388b83 0x2bc6055800a8ecb 0x2bce2ee842d0bfd) (w 0x2bd6002840f1181 0x2be62d186290a85 0x66a57dc27d1121 0x3ec1a74afd81f6))) (q (q (w 0x2c0628e853c95ff 0x1c32391c7230185 0x18d440a46f38de6 0x1c3657288068c6b) (w 0x1952572c7010015 0x128431546558b76 0x2c1e25089ec9607 0x14fa585c11d0d75)) (q (w 0x104450b4b0d8312 0x2c4617082b4961f 0x25fa589c09d0571 0x2c5627284e907be) (w 0x2c5e2cf83cd0b69 0x2c66579829d0bb9 0x245258dc2c50f25 0xb5c29549158912)))) (q (q (q (w 0x2c7e0ca888e963b 0x3ba590c3b30fc5 0xde41a740ef8766 0x1a4036897286f3) (w 0x2b16562800a9647 0x201a592c2730a99 0x1f74593c7af023e 0x269458a853c9653)) (q (w 0xfac4704b2b8942 0xf9447043e187c2 0x10343e04b2d87ba 0x18bc2d580fd0016) (w 0x131c3938b0711c2 0x25cc1f083ad155a 0x128429e89a51656 0x178457783548b57))) (q (q (w 0x1f0650b81970502 0x24ba577c2f91491 0x25f43b3492f84f2 0x742597c4a10c82) (w 0xe42598c1d3004e 0x183c58c4b338586 0x10ec2ff460f8bba 0x20e604988388877)) (q (w 0x249a59ac0931251 0x20ca59bc2c1010a 0xbb23cac7ff0f2a 0x3f427242ed84b6) (w 0x2ce61d984428fff 0xda259dc239056d 0x9f4521436586ca 0x2a3e17e8a8e86d3)))))) (q (q (q (q (q (w 0x2cf616982d9045d 0x15462aa85510e51 0x281a27ec4fd13bd 0x93c2e049df847e) (w 0xaac00a82368b83 0x210c54340158552 0x6040054a078b62 0x2d0603a81b6967f)) (q (w 0x5635a86ef0029 0x24da5a1c4a712cd 0x2840e94b45813e 0x109621285f0968f) (w 0x17c64ad827f0569 0xa1a3e0c4110f81 0x5ec38f4b498162 0x29362068a4c8e3f))) (q (q (w 0x177a5a5c40b13dd 0x101c2ef4b4d8806 0x12a25a8c5f5169f 0x120a5a9c6310e56) (w 0x1ae25aac8810e9a 0xaaa5abc08f0116 0x1a432748c99192 0x177a5acc5e112b6)) (q (w 0x11fa5adc293053a 0x199c426447988f2 0x199c415447f8cca 0x1524428484d906e) (w 0x9ec5364b5d90da 0x13c422d883e94db 0x204a5afc5830b0a 0x1b8c0bb4b618f32)))) (q (q (q (w 0x2c415b40038006 0x1b8e160879682ef 0x1fca502c0b11409 0xb2c1c94b63911e) (w 0x2d9e333880896cb 0x1fca1b6c6f306d9 0x9f458946f392ea 0x2da605882b89627)) (q (w 0x2d7c2c184f10f4d 0x1f5c3e68ac096bf 0x21b45018ac08f9b 0x1f365af87cd0ab2) (w 0x1e92501cb67102d 0x244e489879d08b2 0x204a5afc66510ad 0x23c0754b6b85f2))) (q (q (w 0x9cc16982b481d7 0x1dc63b887dc96db 0x71a302c6050f5d 0x47e08f8b6f8126) (w 0x176a5a6c5f91699 0x1acc36e4b71953a 0xd9c1134125824a 0x22ec1c8832b064e)) (q (w 0xebc55746dd8586 0x2dce3388856955f 0x292a371c6e30721 0x27ea525c06d0bae) (w 0x1d5424149fb8586 0x2b2c241475593f6 0x132c1894b7588b2 0x120c45b88ba96ef))))) (q (q (q (q (w 0x155c2a9872896f3 0x2df6334885296f7 0x1ad2085c6670215 0x19f44724b7f86ce) (w 0x1c0cd4b818d0a 0x5d44004b83800a 0x2e1603c81b882eb 0x5725bec67516f9)) (q (w 0x120c4084b87808a 0x2e2e21c80dc9713 0x3be3c6874501dd 0x11fc429867110cd) (w 0x1304264815e88ff 0x2e3617c834e90a7 0x213e4358667109d 0x1f1a435c51d0371))) (q (q (w 0x44c0b34b8f83f2 0xeb42fc8b709723 0x1506244854096e3 0x22523e5c1e10f95) (w 0x200244ac3f902de 0x1e925c9c80f0ce6 0x16223d2c7dd03d6 0x21925cac54b119e)) (q (w 0x1e42412c8250ce6 0x21425cbc1e103d6 0x1fb2428c8650ce2 0x19a44104b1b9636) (w 0x19cc33288269043 0x15de2bb87f09733 0x2e6e3f586650fe1 0x16fe5cb85bf0f25)))) (q (q (q (w 0x206a5cbc669102d 0x2e5c400481b96fa 0x1f8c0f5879c96fb 0x1f8e333879e8f3b) (w 0x1ea2425c6671095 0x7743e847e38fc6 0x7b40f387b08fa3 0x7b40ff87aa972f)) (q (w 0x1ecc280883e83ff 0x1bb436a8142973b 0x21b42ac87d68287 0x1efc0f987d48faf) (w 0x1f5617183a08f7f 0xfda410cb991041 0x26ea5cfc0930766 0x2e8629f85430c52))) (q (q (w 0x219a5d1c4531335 0x13a2410cb991042 0x2b1c27348678b5a 0x2e961d585249733) (w 0x113a5ccc3c71731 0x293446e4ba795da 0x22c45768a21147e 0x2a1c1e38a97158e)) (q (w 0xdcc10c83a09163 0x29361e384e6947f 0x14925d4c2810bc1 0x2eae27284e907be) (w 0x6ea5d6c3c70dc9 0xb1430542198432 0x2b325d7c5bb08c6 0x20741554acd858a))))))) (q (q (q (q (q (q (w 0xdcc10b83a0903b 0x1f561b887d49763 0xe02c80ed0005 0x10ea360c0950d81) (w 0xa9c3ca42a38546 0x1c7e102871e8877 0x2cda3cac0fd15fd 0x77444a4aff83d2)) (q (w 0x50e0f18142912b 0x169a59bc59d0c55 0x2ac10945a781f6 0x2e560f08b948427) (w 0x1e463cf854b0f21 0x1fa2149c2930509 0xebc4ac479f9642 0x7760ee85889643))) (q (q (w 0x26f20bfc37302fd 0x117459c41db83b6 0x1e843e887e68b13 0x71c51b45bf8b7e) (w 0x1e0c3c086ed112e 0x282c4c289f68fa3 0x9644584a0b8942 0x22c654b86b71732)) (q (w 0x263a51bc4a10a75 0x223c4db4a9783d6 0x1372447cb23056a 0x7fc3f049b7865a) (w 0x19f448241ff972e 0x2844e9467d8cfe 0x274e20583d48143 0xf5620589bb07a9)))) (q (q (q (w 0x12da4ddc2151681 0xd5c4434b4182fa 0x2e5e1aa834f04ce 0x14fc24485451401) (w 0x2af43054a018a86 0x2ac604c8ab0957b 0x1f8233dc40b0cf5 0x125c31747cb8f96)) (q (w 0x2ece10a81b69733 0x1f2c0fc81ed0f89 0x1f2e2b5853c8f8b 0x252e0b0894b02b9) (w 0x2d9204bc0971621 0x183c2f84b118656 0x119c224427f84fe 0x1ac03188c08be3))) (q (q (w 0x404081863096cb 0x2ede56783ac976b 0x2ee63f689b70f55 0x2e625ddc27b06a9) (w 0x19c2274b998c86 0x2efe204853a977b 0x14fa5e0c2b50fe5 0x14fa5e1c409032e)) (q (w 0x1c125e2c40d1396 0x259a382c8bb0586 0x2efc4d44bc78946 0x2f2624a8464977f) (w 0x28aa5e5c193096d 0x4ac4ab4a2b8266 0x28b62058a2c92af 0x23825e6c6ab1005))))) (q (q (q (q (w 0x42440b4bcf8d8e 0x2f4e13d825097a3 0x45a5eac2810015 0x2f5e0af81650632) (w 0x139a5ecc4330bb5 0x1e5a5edc02b004e 0x202a5eec805010e 0x7b441849cd939a)) (q (w 0x7b44154bdf90ae 0x27364e687dc97c3 0x1faa5f0cbe10fc9 0x7b44054be397be) (w 0x116c4678a2297cb 0x2f965f287dc919f 0x196a5f3c2011015 0x2e3c401465b8786))) (q (q (w 0x1f144054b8f9016 0x2fa617082b68f8b 0x167421b8a450af5 0xe9c5524beb94ce) (w 0x2fb619386b4954b 0x1f3e41581f90f9d 0x1f720ffc1ff1015 0x27fc3f4482b83c2)) (q (w 0xbfc40f86fe97df 0x142e28585708dff 0x1f725f8c6050725 0x2fce40187c703be) (w 0x20da5fac2671039 0x22b25fbc7d903be 0x1ffc4fe4bf985f2 0x2b4e5368ad28fff)))) (q (q (q (w 0xd3a5fdc12f14d1 0x6725fcc35117f2 0x2cfc569419d847e 0x8fc2db4a6d94da) (w 0xb0c5ba4ad3879a 0x2dd61998bb0967f 0xe3c15d83571121 0x10dc215890897fb)) (q (w 0x12ec26089f697ff 0x300634e8a0293ef 0x20c236bc6d70e29 0x2faa601c7d303f2) (w 0x2cfa5f5ca030d3a 0x202c40688110b76 0xe4a59fc805102a 0x151459f4bfd97fa))) (q (q (w 0x2ffc3f9869b171e 0x300455289f70af6 0xfd401d8a0317d6 0x2d045f2457b9006) (w 0x299c01d49f783b2 0x1fca533ca030d1a 0x29bc2098909167e 0x15e42a28a670076)) (q (w 0x15ec2ba83f506fe 0x27dc501868d0d36 0x15ec2ba83f506fe 0x298a2bcc8031406) (w 0x1a7c2bc457b84ce 0x15e650186991406 0x912346c8831665 0x71c3ee49f78052)))))) (q (q (q (q (q (w 0x29be16f87f294cf 0x136a552caab0efd 0x21c0e34aab91d2 0x13e427f8728967f) (w 0x13fe45b858689f3 0x110a5a0c099089d 0x10a42404b8f8126 0x232646481c697d7)) (q (w 0x30165b784590921 0x51a603c2490551 0x18e236bc8bb0dae 0x3b402c80190492) (w 0x71c0e282ad0556 0x18e618286ed0d8a 0x30260be820503a1 0xe4200acc070029))) (q (q (w 0x18e638d83930c72 0x46c0a380e90385 0x301e39283a081d3 0x302e0dc851d02cd) (w 0x30360af851d01c9 0x6fa0d7c1af01b9 0xa840df4c0f81aa 0x29f2151c5ff0546)) (q (w 0x55c0724a7d8012 0x5ec0dc4c118372 0x29c42744c1380ea 0x18f260ac525079a) (w 0x19f425a830b08be 0x195c2c385830b7a 0x1c6444288970cb2 0xcb445d86d70e2a)))) (q (q (q (w 0x116450a430b8586 0x12d61b58b32865b 0x266a31ec20d03a1 0x21ea33ec3e507be) (w 0x2da457846d7858a 0x105e20b845090f7 0x28560ca80ff1275 0x1b6a578c7350881)) (q (w 0x24ea2fbc5dd0bee 0x2aac0e4490b9216 0xa6c14f80e48393 0x2aae16d87f2853f) (w 0x200a60bc2b30fe5 0x1d9c3f94c198c0a 0x28e651c87f29837 0x17bc1f981690e65))) (q (q (w 0x2140e24c1d8a76 0x176c2148a18983f 0x308e2a285849843 0xeda425c84b10c5) (w 0x7944d343b78e5a 0x92403886f08e5b 0x304304830506ce 0x12d445d8391055a)) (q (w 0x1c6c36286d50ed2 0x1c60fa873d0f1a 0x2e12431c40b0a85 0x15242c149a78ae6) (w 0x21ae064886a8a93 0x19641c986030b0d 0x220444287110e9a 0xdcc1a846038dce))))) (q (q (w 0xa143c386b0970b 0xdc416888908d63 0x27dc15942d184e6 0xa412342b3856a) (w 0x113c20085929123 0x16124fbc8bd089a 0x9f45fe4c2588c6 0x309e22c858697fb)) (w 0x30a62fc84071211 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,27202970957311885690724358),(6,159),(8,1188999232510689289),(9,123624987840968476690931730),(10,747746613439932897057971732522),(11,827042477460455760500823244872),(14,936862535503962251),(26,103916399558813),(27,11806479192865420779552),(28,11806479223652350337056),(29,1917146),(30,1080987069898670224),(32,55616823422433217888854151),(39,1747432393037717551),(40,7969961830324536705174),(42,129205167022126),(46,20771479608897131179524977966769889294),(47,968387733029593223),(55,309519165923712737481087778833),(56,55663714498246034059790665755568250894),(68,927828394320977935),(75,1085463728873414795),(80,788217356233130129),(82,113809185431598),(83,788217906391629963),(87,11806479192864883736605),(92,1058448728716075162),(93,927837191354318991),(94,117658348617879),(116,708186330525489717430808944659),(117,14942272553111431372815),(119,8376917447770257617167462351634511),(120,123709890822301),(121,534854176828936409132123234440),(122,121508115734677),(130,986399381686542483),(131,1135043461982617789),(132,1917053),(133,2039899),(134,1819489987075645487),(138,65289853400927223210492040),(143,86441406191725022686732313),(146,3172948079714691530758),(155,9335146994218279608473),(157,1089973925906169995),(160,986403780672577695),(161,1072082975572320985181528924174),(162,102816485294234),(173,1843312),(186,102260688543771),(187,932341891634348167),(191,986394433816969373),(197,2039920),(199,124259378307186),(204,837756402579759239),(206,1040428282691068039),(215,547232367410423296172934414472),(228,26297162157915291007500302),(229,1058449279075868826),(230,1094503917571219669),(237,10551803339584254976022),(238,10551947454772330766350),(247,136355885326525),(254,113811198722191),(255,1008911880251703329),(256,6510092321),(257,1094503917571096746),(259,932356186829086859),(260,981904030141407378),(264,8670924592677014536362),(265,1085481321395085451),(268,66498041368780108440174737),(275,222104838832168),(281,31131758528153741401669642),(293,1013431426086068363),(296,1035924132972314758),(298,101716571013289),(310,309519165923712734181814820878),(319,1135036313881665675),(321,6862999541770848927915),(323,8633913992245169733770),(325,1785971),(327,61147003124512628533347499552801423432),(329,1053939631262097546),(330,103915594293390),(335,7674696810111240904840),(337,623994324093756131316914692244),(345,1035924683063902376),(360,106115422871725),(370,132503232192657),(372,8670983144970466771151),(374,8855301948225745174700),(375,1080969475564880016),(376,87421443252359),(378,30),(379,6509830161),(381,99517816004722),(387,747675611052908593),(389,20106885910745437444639725447406624790),(390,12654903332112488210463),(391,102816753819818),(393,116560246309013),(394,1094498968963571893),(397,1135043461982617785),(406,34155733468823776454246414),(407,127007620407462),(411,136352328261784),(412,968387729405624455),(413,1089974476467503274),(417,1139545412208287850),(431,896312544523829383),(432,7084252354570109820987),(434,1842040971433844776),(436,9335110967618539217053),(438,37478951172067865624117276),(444,1139513522210095258),(449,106115557032093),(454,4612122915974116933661),(458,1058472920589443186),(460,79172421034033),(466,1013431426891849943),(474,139104865665113),(475,1010262438977979510750339252296),(487,65894353330339971014918343),(488,8486470663288824971398),(489,1035947225669755014),(490,76171182131347190535807123),(496,1094502817254269129),(504,72846304000435343800713352),(506,1786042),(507,26599578080260235488075790),(509,1044962122311000233),(510,14352048817941902409734),(514,954876934080757899),(522,138548934877277),(523,8634058125027579117706),(527,1139514622124327080),(528,1094478076094881962),(530,37480722275694266527842348),(531,71032730812578761746538634),(534,129207784546474),(541,1080969473349263407),(562,123709286916303),(563,132505379938511),(564,941365033739477007),(565,34155733468823776722681870),(572,132505379938449),(575,16913350874),(577,12987016787981905813536),(578,13577348635934797389872),(581,123709622419609),(583,1117015867454570648),(584,1292586425275514912),(588,118211795427475),(598,133055739748507),(599,2039872),(600,7626493056676983223126425174900808),(602,96718677764131256539545629),(603,846779545021571226),(606,1103511116020621519),(607,1094478076094660755),(610,977380085656101010),(614,1080994218401956011),(622,299615645461891771489036132384),(634,1117015863091470423),(636,1837521980254421017),(637,309521583996816496009782427728),(638,12987052816778052313120),(639,1445708812606111776),(641,76171292834334579537576138),(643,136903762043084),(645,1139534415615697111),(652,136903761952921),(654,14832836817),(656,73450914551754191149842636),(657,8966135553747701547142),(660,1121529913046163637),(661,1040428282691272873),(672,990912328102002771),(676,12987070831177367224352),(678,103366643761299),(679,544755278406032920444406988938),(680,1837537373954220104),(686,1058469622188712090),(692,121510733349021),(696,139103322218696),(699,9298167906338033598497),(700,1094496220117393614),(701,1139516821147435051),(708,100949475365900790123339790),(710,8634062628074900676755),(713,1040448076048335047),(714,76473081472792229632860314),(723,10403111055),(725,1094502817254269082),(735,1008893188419747873),(736,36271648864101102483046444),(744,968388282986668167),(757,131955220553809),(758,918845935957803149),(759,1139531116342476954),(760,1085484072322023622),(763,76170997623352613229904026),(766,9298276039463032750258),(769,710614156725252678529719926816),(770,136349642924089),(775,1135036313881682090),(776,130307833077937),(777,972895730300936330),(780,120410953375858),(781,9298023808193931870364),(782,9298023808193931911324),(783,986403230916870298),(785,1094498968359354514),(794,136347831410803),(795,1094498968963571890),(796,130868618266211813188427790),(797,8966135553749580988562),(798,869282149592932502),(800,118211594018951),(804,76473708738656327737770163),(807,986402131404865678),(808,1020099166546597742856454406176),(810,13872496542763753201720),(813,968386083560824967),(827,14610379815411035881530),(829,71032730817082911062605962),(830,1058466323519627465),(832,1062978720179241074),(835,9150688574425945243852),(838,10588940040805330313248),(841,9039899997201130422428),(855,213856219643910),(856,579420622337149002119384350872),(857,216055242899462),(858,213308745809960),(859,1040455773166624934),(860,222652312666118),(861,224851335921670),(862,224853617901608),(863,15705260218),(864,986376289995858059),(865,3514655),(866,3547439),(867,1040449725651321031),(869,8523413693780991524998),(870,1058470171944542378),(871,3350797),(872,3481873),(873,3514641),(874,3547409),(875,11142342353119804121105),(876,128107534688406),(877,76171182131347188388020378),(878,1000352270272777440785355505693),(879,3547417),(880,3187015),(881,11806564761258609205280),(882,977397681265098894),(885,128105185640615),(886,3547423),(887,3186983),(888,37480722275684918531293224),(889,842268248410013742),(890,3186987),(891,990912328437547147),(892,3252579),(893,3350823),(894,222656742391880),(895,534846318626551399663375892616),(896,127008760782983),(898,34154552733070276633559054),(900,139103053766856),(901,3579064710499651502097),(902,136353804386393),(903,6899870498174423416938),(905,1040450275608436886),(909,3547457),(910,9150666052579047956630),(911,87421711687819),(912,8486488679886492393677),(913,111526358554691710335696904),(914,106115288629401),(915,133605831188693),(916,224306009833544),(917,133605831123122),(918,10551929459065653248025),(919,3187019),(921,24181431311140196295327758),(922,3023183),(924,3481935),(925,3514703),(927,1040455769877831815),(929,23879015370781403396653070),(930,3383639),(931,3449175),(933,846779546229530781),(935,76473192009122789901680778),(938,279807093454708262015361998880),(939,986376289995956366),(941,13873054991866326212696),(942,1062978720179503218),(943,3023207),(944,3449191),(946,8265069165717538734161),(947,1058448728514674830),(949,1008911880251637793),(950,9335146996416699236506),(951,995409880751382670),(952,113260301246479),(954,34156139369260888915304480),(955,12987070831177165439005),(956,1914091971287842864),(958,1044962120431952007),(959,9003105606939157643476),(962,195164521971718),(963,1053937981860438159),(964,34156139261156903793066016),(965,1085496717980573866),(966,3383631),(968,8043483056850581823504),(970,103366643605651),(972,1094477525801844870),(974,7600770206280807202849),(975,8486430102296889712670),(978,8855148803294063501345),(982,83022926962826),(986,1117015867252736089),(987,9150566928848098377817),(988,5829855740962542395422),(989,36574286124867380446691360),(991,8855139800492855271457),(992,1058472370967634059),(994,1008911880251736097),(997,1139531116342124698),(998,7140032177226189398194071995605024),(999,8043645193034236903457),(1000,933474495296642634549762899982),(1002,7121285486748886106257),(1003,9298275991627162722397),(1005,131945757810735),(1009,138553096011792),(1018,12322934001327489499150),(1019,12322934001327489499206),(1020,118211527385238),(1021,8264925050529462878257),(1022,299615645461932312132019552281),(1023,7969961829223145652376),(1037,16913219770),(1038,14508844018487257410519054),(1039,102266997989522),(1040,16913350842),(1041,8154325639884241059904),(1042,136355146842232),(1045,86867928424477),(1052,8265069139324829949967),(1057,128104850071694),(1059,1058473471284658290),(1061,138553901924454),(1062,138553096405056),(1063,138554573013104),(1064,136355147104376),(1065,8154420235271450837128),(1066,9150621011629736509529),(1072,1292568830941724704),(1073,1058466323049865370),(1075,8523418197380820164758),(1077,537329149327595157081480634511),(1079,2072688),(1080,8929215044004330766538),(1081,1139547611231568050),(1082,113813011112078),(1083,19647258394216945615552526),(1084,7600923336362504347663),(1085,7637740269920173834383),(1086,986376289995923603),(1087,3383655),(1088,3383583),(1089,2629919),(1090,3449209),(1091,19647258394225192691040270),(1092,1292568831210160160),(1093,6420237140058287759494),(1094,1058459725644046478),(1095,73450324183863695800156299),(1096,126455515504783),(1097,130304678682797),(1098,34156102417216046910119953),(1099,3514721),(1100,73450914556265487358607560),(1101,2892063),(1102,2072672),(1103,3383599),(1104,119311441690777),(1105,36574286124865180886564896),(1106,12986944725439260139551),(1107,8855148803293056737310),(1108,13872496542763753201752),(1109,16980295769),(1110,842272098110234792),(1111,1058466873409683663),(1112,74962330121229603585056975),(1113,972895730972352647),(1114,119311240405195),(1115,2892097),(1116,1058448728581857422),(1117,11806425149669892284448),(1118,116562259992721),(1119,1589837196700614712),(1120,8486466158039661658246),(1121,8855419025868775497821),(1122,1445708812874547232),(1123,2072696),(1124,14508844018487257410486286),(1125,9298276039463032791218),(1126,1116998273120764071),(1127,29319845682366284873023505),(1128,102814874558598),(1129,1116998273120755879),(1130,87421711769734),(1131,1094503917571063974),(1132,1013431426891784399),(1133,1139534415615631567),(1134,1040449725382910154),(1135,1139531116141191322),(1136,1094495120471548102),(1137,1094495120135372934),(1138,36574286084320138514333728),(1139,963857192078991494),(1140,2810143),(1141,26599578080260235488083990),(1142,3088727),(1143,136354475982937),(1144,2892119),(1145,869293696008708268),(1146,6899802946928724983886),(1147,1843324),(1148,106114953126063),(1149,213310893555784),(1150,1094503917638443174),(1151,842261101920067731),(1152,103366643826827),(1153,102815008776326),(1154,29319845722916825407553568),(1155,986391133402873998),(1156,1062978718233223343),(1157,579422134822602597914417217674),(1158,98416693690502),(1159,1094504467595583658),(1160,19647258394225192422604814),(1161,1080977169931051089),(1162,120406858768467),(1163,1013431426219999344),(1164,2744607),(1165,1085494517078286505),(1166,121508719665298),(1167,62871780463815627174445190),(1168,9335142475223274987690),(1169,990912328639307915),(1170,1134992872366907451),(1171,19647110820264355939139598),(1172,14508844000472858901004302),(1173,995415378779332754),(1174,3481969),(1175,1139539913509134509),(1176,129206173802669),(1177,1135039063399211180),(1178,1080987070167130256),(1179,1040445877024571527),(1180,136352328261805),(1181,8634062630277010899082),(1182,968387732895285383),(1183,1139539913509036205),(1184,113808983597127),(1185,8633918497494601515146),(1186,123709286916241),(1187,1918659564040838266886),(1188,32340684347767820887670790),(1189,455612715245090992391564951686),(1190,936862532081139847),(1191,9298167940976341516444),(1192,990912328639144095),(1193,1085485721589465289),(1194,85222285721734),(1195,932333094467477639),(1196,1058466322848465038),(1197,129207784038539),(1198,13872496541113814548536),(1199,1139543212648317098),(1200,1139531116342493384),(1201,986406529451647123),(1202,1058466322848104590),(1203,990912328639144083),(1204,96218677321870),(1205,103916332540050),(1206,2064475),(1207,87421443301514),(1208,1013428127551529110),(1209,1094495120404332698),(1210,842269349196808334),(1211,1040449725315760270),(1212,1135026963334570077),(1213,73450730012249808406995078),(1214,118211594215559),(1215,121510599164104),(1216,968388282987135177),(1217,8855301946026721869968),(1218,123709622509772),(1219,968389382498336903),(1220,1089973925570625682),(1221,123709890977992),(1222,788217356300238983),(1223,12987016787981636993041),(1224,1094495120471548054),(1225,1139539913039519898),(1226,1040449724778430602),(1227,1094498968963555482),(1228,986391685037899935),(1229,1058466322915647686),(1230,118211594494102),(1231,79167991570447),(1232,95667175546895),(1233,1292581477406097430),(1234,120410617782426),(1235,68009641239055374371422353),(1236,8634067138824709456076),(1237,11806479192865420607517),(1238,986391685037965471),(1239,113256610586695),(1240,34155733486843123370377230),(1241,1544788004408262688),(1242,435806883542358030672054009992),(1243,299615645461891771488432029721),(1244,29319698112917294823981070),(1245,56825306493165181198278795),(1246,10551803340134145040406),(1247,569517707961641409315949715604),(1248,64987548258139110620332170),(1249,1040449725517127830),(1250,9335146991469098057834),(1251,1013413832088191132),(1252,62871780463815627778539664),(1253,114363102093451),(1254,123158188507169),(1255,1139539913509396685),(1256,1139539913509298381),(1257,1058466873409659027),(1258,1040455772025503878),(1259,1589814654229102662),(1260,29319698112943136233275424),(1261,29319698112917294823981078),(1262,13577312604388730871887),(1263,1040455772629491847),(1264,455616342022563348727372857480),(1265,124258908258418),(1266,299615645646426784365235789894),(1267,8966176068551625236614),(1268,1058459725509836934),(1269,1058470170803527855),(1270,118761685926023),(1271,114363102478471),(1272,968389382498762887),(1273,102816350888050),(1274,34156139369260888311283782),(1275,8523382166934332252302),(1276,1581180),(1277,111225344855148633803726895),(1278,7969961829221736317074),(1279,13208413754460270772294),(1280,542278793642921171429886263318),(1281,2064602),(1282,1040445325188653191),(1283,74962256293718159898493070),(1284,71032878418060948539039944),(1285,601709891971112877298493800648),(1286,1058466873409683661),(1287,9298276039463033012434),(1288,36574286156395326617550880),(1289,29319845686895725909377038),(1290,70730241049204429214081162),(1291,986403780672577675),(1292,8707921672962785788108),(1293,869297544366366874),(1294,792729753027223687),(1295,98416425255046),(1296,1040450275608510671),(1297,10551893412126692425745),(1298,96768768532615),(1299,76171182131347190535807180),(1300,87420973490319),(1301,968361891486376071),(1302,8670956117324985417866),(1303,130304208887976),(1304,869298643810885777),(1305,103916265373864),(1306,120960976511003),(1307,1094495670428688586),(1308,132503232192558),(1309,139103053611165),(1310,1085496717980590253),(1311,7121285486749087408273),(1312,76171477315286115515269330),(1313,1139531114798727325),(1314,1139544311555875029),(1315,1044962121573015718),(1316,1139544311555596466),(1317,130305953980587),(1318,1040450275608486038),(1319,1085496717980950733),(1320,1040449725516685447),(1321,827043686533867342118183862342),(1322,8966104026352293486731),(1323,1058466873409495179),(1324,134702188298408),(1325,7490215850328657715346),(1326,990912328639144093),(1327,127008761258150),(1328,1094503917571219657),(1329,1139516821147566234),(1330,986391685037965469),(1331,1288116356994220046),(1332,1040450275608019079),(1333,29319845686869884500394006),(1334,8965964399368870273158),(1335,132504104607790),(1336,118207768879242),(1337,11806479192865622130720),(1338,1044962122310992040),(1339,1058452027854921882),(1340,139100906021032),(1341,116008611340426),(1342,96768768565387),(1343,6774587278111916776881606179225670),(1344,133055068405939),(1345,74962256293718161576280232),(1346,1085496717980852429),(1347,9150666051479267508390),(1348,990912328638898323),(1349,614090803705735664516096958635),(1350,32039854976035745423245318),(1351,1094498968963342483),(1352,130306826453197),(1353,118211594469399),(1354,102266595254418),(1355,12987016787981636984849),(1356,1058466323519676623),(1357,8929215044004330725581),(1358,1058462474557808840),(1359,113809252556943),(1360,1589832798117167152),(1361,986399382491603098),(1362,616567590146571189319584022696),(1363,1842034374364004401),(1364,120409073868934),(1365,132503030800430),(1366,121510599155912),(1367,127004733939783),(1368,1058460275534078091),(1369,1094495119531794579),(1370,1117015867454570701),(1371,9150634522432981614804),(1372,133604757094517),(1373,1094477525197996179),(1374,34155991763778153507848224),(1375,74962256293718161576337582),(1376,12987052816778589241376),(1377,8671010166567827783815),(1378,8523368657784717525126),(1379,9150666051479267909830),(1380,130306356682952),(1381,1589832797848731696),(1382,34155991763778151293124625),(1383,936862535436583047),(1384,13577348635934461657136),(1385,1040455773166362759),(1386,8966104026902922125513),(1387,1058466322915647630),(1388,106114953126033),(1389,936862532349649030),(1390,1117024664621359281),(1391,74962367014719950362837190),(1392,2039904),(1393,869297544030929050),(1394,1040455768535589002),(1395,120410416439402),(1396,13893197949),(1397,134155586912370),(1398,1117024664621293736),(1399,1139544311555645621),(1400,1661872248267030542),(1401,9298240006267967209642),(1402,8671005660219421343883),(1403,1974336),(1404,8634098664021563957402),(1405,1058449279075877039),(1406,8043492070650799120522),(1407,2398328957001978265617),(1408,986407629500326042),(1409,1099011914909573335),(1410,134154512908402),(1411,1094495120471548039),(1412,1523837),(1413,15089576277628300705802),(1414,990912328102273181),(1415,1058466323049701515),(1416,11806461178465904492561),(1417,8670811983992216232071),(1418,995413729243398294),(1419,8634121186418619629703),(1420,9298240006267967250602),(1421,8855148803289835233310),(1422,1040437628540108969),(1423,8080516174183870578843),(1424,1058466322848006215),(1425,1094495120404078731),(1426,846779546028318867),(1427,117657944973335),(1428,117658348617751),(1429,1094495120403939478),(1430,1094495120404390089),(1431,73450914497709894297575559),(1432,87971601793159),(1433,11806425149670160719904),(1434,23878056036510077672480790),(1435,1099011915513651410),(1436,12322888959833724805134),(1437,792729753027199111),(1438,98967926202513),(1439,10551893412126692392977),(1440,936862535235281035),(1441,1094495670428459155),(1442,1040445877024596103),(1443,788217906391629969),(1444,70729798237268071574225031),(1445,1058466322915647623),(1446,1139539912234213546),(1447,1062978719374221482),(1448,1085496717511073962),(1449,8966135553199758000274),(1450,10588940058399664103456),(1451,1823983689688825871),(1452,8670987648569691422859),(1453,129206173704365),(1454,9298276025712023183453),(1455,128657893859424),(1456,842271545871089778),(1457,792727003308638254),(1458,8486466158036507517062),(1459,1785981),(1460,932341341542989959),(1461,102816485367922),(1462,842269349196734606),(1463,10551893420373096783894),(1464,9335110971468507898056),(1465,128657893621851),(1466,7121285482350571135129),(1467,134702188167317),(1468,279803768724178326555694850080),(1469,1837521980522823709),(1470,2064570),(1471,14314966168712985772061),(1472,37783396393906147640672288),(1473,981871590655615111),(1474,869297543829495962),(1475,55616823422429918951276689),(1476,12987588745134581866528),(1477,66800826302568819349110920),(1478,1094478076094881946),(1479,12322785372643577421855),(1480,65289853400915678606860424),(1481,1917114),(1482,3579078221848289452046),(1483,463043377573595008880301309966),(1484,1139544310817661106),(1485,138554169868318),(1486,9150512885652569923662),(1487,255042247670909137507758366745),(1488,623995230898868868974619549850),(1489,1058466322848464977),(1490,9150593986187239162008),(1491,74962256302714915336290446),(1492,1058470170803527819),(1493,74961665925842512922214550),(1494,8523373161384681005198),(1495,111225640025575111036100625),(1496,7121285486749087408281),(1497,56825306493165181198278796),(1498,133605830647955),(1499,7822356349788487794823),(1500,39880044870635198900265773264640671774),(1501,842270998598467723),(1502,936862535571259531),(1503,8634067138824709456011),(1504,96768432914478),(1505,990912328303599755),(1506,990912328505090187),(1507,990912328974688403),(1508,8302021239699354034383),(1509,986391685037818015),(1510,1843264),(1511,73450766923757856256327884),(1512,2064618),(1513,8486344543253510054022),(1514,1058448728246075526),(1515,534854175943384603354314457224),(1516,1058470171273437386),(1517,118761685377159),(1518,113259361591311),(1519,8634085138372831223839),(1520,8043645194133748531233),(1521,8634085138376321482785),(1522,123155906043937),(1523,15032918049),(1524,1085463728604979342),(1525,8855446076609906958536),(1526,14315218372491477352488),(1527,886434587192676242981432901662),(1528,11807033183448947097632),(1529,105563720744993),(1530,51683349887643250088689678),(1531,9298023790048297885727),(1532,8965964399368870363290),(1533,1040450275608043655),(1534,96722736381154319414001696),(1535,1058467422225785007),(1536,1843418),(1537,8633941003393546592289),(1538,279803768576604364068803043350),(1539,7121289985950399856793),(1540,842260552030011537),(1541,4239479217460481894408915371786376),(1542,4482848325663525781442146834940040),(1543,544756790596415182150296567953),(1544,36558171682005433899783182154179158156),(1545,66496823753066854013345931),(1546,41210753660613565354505237749526773895),(1547,96768433111086),(1548,136352327991353),(1549,1058448727910498350),(1550,42041298039091981039660456001004625934),(1551,10551749296938616569873),(1552,8707921672962785812686),(1553,1585388571379499040),(1554,12987016787981905428497),(1555,12987016787981637378080),(1556,9335110967619747274927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573637,get4 s2573637 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573637 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257a615c23f16d1 0xfc019495f84fa 0x14d408184a8985b 0x2040e245358976) (w 0x27e64fc8802985f 0x257640a895d1019 0x1c3e338866d0e1d 0x1cc2618c66b101d)) (q (w 0xe8c2468a530026 0x1e343a280ef09a6 0x161c3a686750ce6 0xc244a340ef8766) (w 0x51c126800f051a 0x71c0a4839301d2 0x3a623d898a801f 0x51e60c8b29124d))) (q (q (w 0xe3c16382cb17d9 0x1b443a941498722 0x2ab2126c0c10b0e 0xa36226844f07be) (w 0xb1e29d8a5b0a79 0x20c2007c00f071d 0x165a165c7d303be 0xb6c29543098916)) (q (w 0x12361f2848688f7 0x221a1acc359044d 0x2d621a0c81d0682 0xcfc34646758816) (w 0xcfe1618341038a 0x1fca1a0caf10c11 0x19bc40046d18572 0x294e2058874928f)))) (q (q (q (w 0x296e2c2852d0881 0x120c578c6390eb1 0x1d9a5acc0930586 0x2fb613e82b504a6) (w 0x2d1e1788903168d 0x5740b083ed12fd 0xd340b48bf487db 0x119c05d497f972e)) (q (w 0x1a340e240bb88f2 0x2e5c4bf816906ae 0xdfc3a5468d8586 0x1ff622c87fc8e97) (w 0x6ba4bfc89b0385 0x36460741af834a 0x2fd60498444972f 0x7cc2bb887d0f85))) (q (q (w 0x303e42e87d903b2 0x253e29f894f0a85 0xa122f6c42f0bd9 0x2fd2142c0df052e) (w 0x216248ccb6f1232 0x2faa3b2c9130eca 0x9f42ee4beb87ce 0x181c1eb85c097eb)) (q (w 0x11945678a0887af 0x181e55d88128b83 0x272a504c00516c9 0x113a06cca7d01b2) (w 0x1f9a214c4510852 0x1fee42c87fb1252 0x2c7a42cc48909a5 0x8b449043498692))))) (q (q (q (q (w 0x24a6049868c9243 0x2aee1be827706a5 0x18e2567c4f10b05 0x30c44094b658126) (w 0x131626281649867 0x38406f803f0441 0x1284433859e986b 0x126c31748678c6e)) (q (w 0x2d0448f4c378c86 0x30ee3e587c49873 0x5a41de8c2f089d 0x2a617c53d1352) (w 0x21f41788c3d8d82 0xb9c19983a085e3 0x29961bf8a64987f 0x1a440328b430015))) (q (q (w 0xd3c1aa8b3103a6 0x1a7c53287c50326 0x2e4c619869d03b2 0x1f3c3388c029883) (w 0x2dce5b988488f9f 0x1d2c5f0867117c5 0x1a7c34e8b730f9e 0x250a3e7cc411726)) (q (w 0x78442b46c18d82 0x2e6c2bb86650fa6 0x7641a78bcb0312 0x1f3c3558b9308fe) (w 0x21f40208c3c96e7 0x7dc3de8b9b0f46 0x1f4c42b81f303c2 0x30f2020c47f03b2)))) (q (q (q (w 0x7dc0c987a91662 0x1f6442e8577181e 0xe5c11780410cca 0x2dcc1b7837106e6) (w 0x11fc5c981d90d56 0x2d1c36040418f9e 0x1fc43e187a90326 0x7640ef81f103ea)) (q (w 0x9c2c6800a86e3 0x7443c380b300ca 0xb640ce41d18eae 0x250c005859f072f) (w 0x2c34351806d0bfa 0x1ea42b085779686 0x2e6c0f681e910ba 0xdec1aa822f03a2))) (q (q (w 0xdc43ec818906ee 0x2e4c0ec8c33106e 0xdc602087cf08fe 0x7a42b085770f45) (w 0x8bc0e88b9b17be 0x6241bb837b06aa 0x11fc5c981d91866 0xdc433288310f9e)) (q (w 0xbc43d141d18082 0x7c40fa8b9b0f7a 0x20c40e887d303be 0x11fc0ec83710cca) (w 0x18aa0e8c0410f9e 0x9e43c541f58c7e 0xdde10e8c3e86e3 0x269a102c2051825)))))) (q (q (q (q (q (w 0x248c5df45778436 0x18ae1d3865a8b1b 0x2fd231fc0091429 0x7ac467465b9126) (w 0x1d5e0028c388d83 0xc2a3c5c1ed16b1 0x1c2460e430b8a02 0x1f0e004888e8f47)) (q (w 0xd3a2fbc27d0bed 0xb2a3e9cb9303a2 0x1f4c0c48bf70cca 0x74423f89ad1736) (w 0x1065c987cf0082 0x7120e8c50f160d 0xb2e04282c11112 0x14f23e7c515160d))) (q (q (w 0x2cea3e9c34f03de 0x4ac4c647d98162 0x21f65af885c9063 0x21b6432866510d9) (w 0x22b416c869d0449 0x133c09c802d056e 0xdd41aa83790e96 0x75c0e98bd1069e)) (q (w 0x3fc345862e8273 0xd3c61981d70272 0x1c3c404413997a2 0x8961aa827b0016) (w 0x2b411288e31275 0x9ec61981390166 0x64c01d40ad86aa 0xdf435840ad815a)))) (q (q (q (w 0xec0c989ad06aa 0x2b62678bd1015a 0x20d441184f11401 0x23bc26b40b38a4e) (w 0x2cc37187110e8a 0x83c10584890d32 0x74c0a0853f0232 0x1d3c3c3806d03ae)) (q (w 0x133c33c80410fe6 0xdd41be8357015a 0x64c1aa8bd1135a 0x49c253890a8167) (w 0x2cc13d88310016 0x2b4619819306aa 0x2f42056cb930076 0x13c43dd40b38d3e))) (q (q (w 0x50647c82928273 0x2eea0e9c69917a1 0x2c45d341d7832e 0xf2c3be8a0504be) (w 0x1a4c03283528417 0x2aec206853f0c9e 0x14e44f7420f832e 0xdd60e98814844b)) (q (w 0x200c40889291009 0x2c01486e486f3 0xe9c2c68b431352 0x18c42cf85b507be) (w 0x1a241ef83eb1866 0x2f44321887310a2 0x309c40846939866 0x1e8c22c886e8d63))))) (q (q (q (q (w 0x2a371c7f30126 0xb3c3cb819d12ce 0x1d6438d83910576 0x18c42cf8041184e) (w 0x75c1ba84f11866 0x104371886f1726 0x200c5e8869d1016 0xe5c3cb419d8166)) (q (w 0x654117870b0016 0xd341a7827302d2 0x6741ab86e303ae 0x10440584f10fba) (w 0x2e4c322869d0b3e 0xdd43178bd1015a 0x26a20cecc330c62 0x1a2421e819d074e))) (q (q (w 0x6765e88c330c5e 0xd3a1cbcacf1015 0x8fc55746e386ae 0x2c269865912ba) (w 0x1d440eb8745110a 0x202c61387f30e9a 0x1a6c34e881106f2 0x2e4c0598bd10082)) (q (w 0x122421e83750c9a 0x22ac619819d094e 0x2b43ee84cf17a2 0x1c3e26788aa86f3) (w 0x1104091812107f9 0x1b8c3c68b3f0292 0x1d643a6871b0dda 0x116c38588a502d2)))) (q (q (q (w 0x1e5c387889d010e 0x8fc04e8c2c87fb 0x24a43f981d70016 0xebc1d98119101a) (w 0x1d343a284d309ae 0x129c34d8811184e 0x203c1fe869d1016 0x2e4c24480ad0fba)) (q (w 0x193460c8c330082 0xde45e8819d0166 0x2f4434e88ef06ea 0x200c1ba864d099e) (w 0x2cc401419d8166 0x133c1da8bd086f3 0x20121dac3750c9a 0x114c61743fd833a))) (q (q (w 0x10042cf88a3075a 0x18bc29d86310c66 0x180c6198c3707fa 0xed45e8869b1022) (w 0x1b8e020837906ea 0xd3c00584530449 0x18cc345820f1146 0x2d14005420f94ca)) (q (w 0x114c2318bc50f2e 0x2a9c2de83b6844b 0xe3c1c9865906c6 0x1d4438d8745110a) (w 0x89445287590e9a 0x83c316859f0b4a 0x20443e386e30912 0x6741ba80b30082))))))) (q (q (q (q (q (q (w 0xff45a183b506f2 0x2e4c5328c330d36 0x543f940b397a2 0xd3400582670416) (w 0xd5c1c583671202 0x2814005420f8b4a 0xe443f982bb03ae 0x1c6c408820f1666)) (q (w 0x1d6c316420f8d8a 0x2214107859f101a 0x10461987590ea2 0x2e4c53287c7064e) (w 0x1a6c1ba88110c9a 0x2edc005420f97a2 0x1e5c5e28721153e 0x161c54b8453044a))) (q (q (w 0x30dc0598811041e 0x133c5e880410d36 0xff45a183b506f2 0x2f4444e8c331726) (w 0x5241b18b7e8167 0x4840b58b110d5e 0x71c0e287970246 0x21d45598081153e)) (q (w 0x14cc344862e841f 0x1d6438d86ed041e 0x202c3e38709159e 0x2e4c0208c33100a) (w 0x15141bc819d06ea 0x2f44059856b0abe 0x2b601d80ad0fba 0x1afc47284a11571)))) (q (q (q (w 0x201c020833d06ba 0x2652059cc33015a 0x2cac2748197032a 0x1e0c37681c30232) (w 0x18bc2cf86330cae 0x200401d84a10c6e 0x2b440380410166 0x10244aa40b39866)) (q (w 0xf045e785ef12c2 0x2c1c47084e50b3e 0x2f445cc84a10c6e 0x67661980ad100e) (w 0x2ce05984eb0076 0x2f0c5e38a510015 0x167c28988a10e12 0xec2508637033a))) (q (q (w 0x201c5e88c191726 0xe243268c33015a 0x2e4c4d687dc841f 0x13ac31988e506ae) (w 0x104250819d0c5e 0x2cc61980ad100e 0x147446e4041841e 0x106020803a8167)) (q (w 0x2f445c98a650f8d 0x22f42e840418082 0x89630181c2841f 0x1061bc80410075) (w 0x2f1c005869d1829 0x2e6434987090b1a 0x18dc2cf862f033a 0x201c2508873104a))))) (q (q (q (q (w 0xec6198bd1015a 0x2eb430940418082 0x1adc38083c7000a 0x2b24226419d8d96) (w 0x1f4c5c9435d90ea 0xec25088730c5e 0x2b4403804102d2 0x187a020cc3317a2)) (q (w 0x2fb2056c06300ce 0xad21bac42712b6 0x87402443799632 0x29b21dac16302c2) (w 0x97c29543b786fe 0x2db43f943fd87f6 0x9d613a82b28813 0x109e25282fd0c61))) (q (q (w 0x2de0038009016d 0x20ca2c6c7710fe5 0x20bc41a87b10ffa 0x1fba2e8c82d1052) (w 0x20422f7c7e91772 0x20e43f346039176 0x20fc5ce89b68c5f 0x18c641d883d0f66)) (q (w 0x20f2349c22313c1 0x200a35bc7ed0126 0xe4e3ac871b0726 0x1afe424866710b9) (w 0x24943e4836b104d 0x1f9433387f08d97 0x1c2e1d984d28dc7 0x1782387c87b0571)))) (q (q (q (w 0x2032390c5db145e 0x40440f474b8e16 0x1d6e34c8b7c8e9f 0x1e1e41984591051) (w 0x7123d1c41114a9 0x23c426947c99136 0x1f960f38b9e8fa7 0x1fa626989af1019)) (q (w 0x1c2e61388f10e15 0x1d7e242875f13fd 0x160c2c384570aa1 0x119c5de895288af) (w 0x1cd430545518776 0x257239ac5bb1672 0x225440747fd8e1a 0x207e40887c70f2e))) (q (q (w 0x20cc4178ad11069 0x59418c815e9047 0x209e0e587f28633 0x2022417c52b0fe5) (w 0x2fb43f9417582ea 0x1e7e3cf8bee9063 0x2a72419c2c30c11 0x25cc2bc48358776)) (q (w 0x20ee003897a9073 0xbe661982f90081 0x20f612782490b51 0xf641ed87230c15) (w 0xf6e2ce8bb487b3 0x142624b850909c9 0xf04530861314bd 0x19f41d647238b3a)))))) (q (q (q (q (q (w 0x2c43f948499532 0x1906250864090a3 0x2a32439c7990171 0x2e3220dc05b0836) (w 0xdbc210487b86de 0x1e5c0f487dc8843 0x103c10348899006 0x224e56283c7111f)) (q (w 0x22562d78661158d 0x7360e68a610759 0x127624e85691511 0x26e04d812b039d) (w 0x22ba451cbe90fe5 0x259424d81990ad2 0x21431c41998752 0x1cb43de48a58582))) (q (q (w 0xa12396c8450fd6 0xa7c1c242858526 0xa7e013894c8527 0x1ec15284370379) (w 0xa961618abc80f7 0x218a269c74509a5 0x2f4a3dec0ff01f6 0x18523f5c0050156)) (q (w 0x1fca21bc431086e 0x186c0e5409d813a 0xb0c5e048458172 0x8ac4c148ad8576) (w 0x1a3c0358350919f 0x201a46ec90f0406 0xb439f48e393da 0x1c0411f8a068e7f)))) (q (q (q (w 0x16c41308a8691cb 0xfbc13185cc9217 0x13ac27888e284c7 0x22ec45b8c2687df) (w 0x196e32d8af2916f 0x1be3f6806f0fc1 0x188c58181ef06a1 0x18f2250c4a10a7a)) (q (w 0x10842d0463d825a 0x22e416f88f906f2 0x2b2c2c242df84fa 0x196e13e865a86f3) (w 0x1b2245cc1891435 0x19d433d46b38d66 0x1b262b58b0c8cf7 0x3042471c1b302cd))) (q (q (w 0x13c426c490f842a 0x151450949238766 0x24962a1853d07e6 0xfcc3a68c230a75) (w 0x5a40e287331102 0x64001494d924a 0x244443b82cb110e 0x1d642c285590d0a)) (q (w 0xe04282c1114a 0x29a165c4230de1 0x9c3b340a782f6 0x41ff417b805a) (w 0x1b8439783b9002e 0x155c14788fb14fe 0x161c2c284fd09ee 0x1c643c6892d112e))))) (q (q (q (q (w 0x622c87110e2e 0x1d3426c89410b0d 0x5e37388810e8e 0xa3e12f82530b69) (w 0x15421dcc23f1625 0x5ec3f944238752 0x1a1646b88128aa3 0x5f60be837f096d)) (q (w 0xaaa25bc6371025 0x307c04281690af6 0x1e9c0f5885a8af7 0x2ebc3cb46378fde) (w 0x24b44088815101a 0x1e442c146e18ea6 0x157c29e46f1931e 0x1cbe238844c8e2f))) (q (q (w 0xcd20eec1dd0f8d 0x25d41174791862e 0x235e13e814517da 0x1c02087991865) (w 0x20ec40947998012 0x12fc34581069077 0xbf45da862d0e56 0x1734130816685fb)) (q (w 0x2e43f9426184c6 0x1f7c0fd806e8173 0x1eac3f087f10f26 0x1e4c0f2878e80df) (w 0x7ec0f487aa8d17 0x16c35c41e98d16 0x29043238b3680b7 0x2f145e4853a83f7)))) (q (q (q (w 0x743ab4647881a 0x262c46c824b0776 0x1fba00ec40d0c8e 0x1914409424b8f72) (w 0x18b631688128c8b 0x168a2cec59d1025 0x189440945a38c2e 0x18a631488128c4b)) (q (w 0x204a180c6170601 0xd0c40946438c86 0x125e24b88128687 0x204a24dc49b1025) (w 0x185c255449f893e 0x129e25388128957 0x204a252c4a51025 0x25cc40946278c4e))) (q (q (w 0x168630b85a08c8f 0x204a345c9971025 0x279c409478f941e 0x1eae4e288128f27) (w 0x204a3dcca411025 0x4dc40947df948a 0x1c9e3938812826f 0x204a395c72b1025)) (q (w 0x185c43848e191c2 0x1dfe3bf881290e3 0x204a47dcab31025 0x2b54409494195be) (w 0x18ee31d881292a7 0x204a18ac3151025 0x14a440945038a06 0x1db63b688128a53)))))))) (q (q (q (q (q (q (q (w 0x204a09dc6170275 0x148440945238a46 0x12b630b84ac8a43 0x204a25fc4bf1025) (w 0x17f440948cb9196 0x226644c88128bfb 0x204a4aacb071025 0x292440949739606)) (q (w 0x188e311881292eb 0x204a4bdcb231025 0x16ac4094983965e 0x263659688128b57) (w 0x204a4cacb2b1025 0x2a3c409499795de 0xf861f08812934f 0x204a4d6cb531025))) (q (q (w 0x2d0c40942038406 0x22c630b88b0935f 0x204a4e2cb371025 0x2e8440949e19416) (w 0x28165cc881293cf 0x204a3e1c7c31025 0x15e44094a07976a 0x282e51b88128af3)) (q (w 0x204a507cbf91025 0x185c19d4a13979e 0x285655288128677 0x204a0fac1f51025) (w 0x185c54d48fd91fa 0x262630b89889437 0x204a433c8671025 0x185c49047cf8f9e)))) (q (q (q (w 0xede1db88129243 0x204a41cc8391025 0x109c40947a38f46 0x237646e8812884f) (w 0x204a391c7231025 0x1084409487b90f6 0xf6e1ed88128843 0x204a0e6c1cd1025)) (q (w 0x21cc40941d183a2 0x26464c8881290e7 0x2a02284c5091025 0x66440946178c2e) (w 0x128625088128333 0x204a320c6411025 0x7ec40942fd85fa 0x204e314834c83f7))) (q (q (w 0x1822517c6191275 0x1fb63f687e7114e 0x27621ebc3d70c11 0x12d425748a788b2) (w 0x4245ff8a378fe6 0x141c40b86a11022 0x7cc2c187590e36 0x15143e385150f5e)) (q (w 0x1a64286880b09d6 0x29065fe87f28213 0x1a7c4018c1916f2 0x144c33e8811100a) (w 0x30c438d87090d36 0x15142c187590516 0x2916285880b09d6 0x202c52281e105e9))))) (q (q (q (q (w 0x198c40b450b8a16 0x1f1c084850b148b 0x142e34f8a448213 0x22841458c291861) (w 0x2012524c663102e 0x204440588490002 0x1a6c34e8c2917fa 0xa2c618866d0cd6)) (q (w 0x198c40b8815099e 0x1f1c00687dd03be 0x142c4018a490c0a 0x30c461488169493) (w 0x2924283828b0cc6 0x1c6c51b818a9493 0x1a6440b87770eb2 0x14343d7880b03e6))) (q (q (w 0x29243e384eb0a2a 0x14562fc8b4e8317 0x2fc400a88a104ce 0xb0c45d836306ce) (w 0x1a7c40888031666 0x1c6c36288170d36 0x1d6414586631862 0x1fcc3e384eb0b06)) (q (w 0x562d2818b1492 0x28de2de84611579 0x225c4028ba30b0d 0x1bf436e87190002) (w 0x200c1e682c3146e 0x1a6c34f800b1022 0x13ac618866b14ae 0x2f1c40b8815099e)))) (q (q (q (w 0x152c2ab85531012 0x4243e380150ab2 0x60c58a490fe6 0x1e5c51589030c79) (w 0x7dc3ee87af1006 0x7640f081f303f2 0x2f32000c7c70002 0x198c47b401583e2)) (q (w 0x6000880b0213 0x1fcc27589b702b5 0x20340c588151492 0x143c3d780150002) (w 0x21ba00acbcd0f8e 0x13ac45087af136e 0x30c20f8c803102a 0x2af422c880516e2))) (q (q (w 0x1a6c40882c30b76 0x205c0f883a70756 0x142c40181f90cc6 0x20342d080151016) (w 0x1fcc0c588150002 0x251c3e384eb1492 0x561d38ba48003 0x30c20c5c50b1005)) (q (w 0x309c4028a1b1092 0x151400084eb10de 0x7c63e3854b1012 0x18241b385bd0849) (w 0x2dea212c3910c16 0x20435e832d0762 0x2ff413e82b5064e 0xb0c16682c90fe6)))))) (q (q (q (q (q (w 0x201422c84250576 0x2ad434d88491022 0x19e440384eb102a 0x152c40485530afe) (w 0x2032164c69f1006 0x14ac04082cd9672 0xb0c3f9827d056a 0x1a6416443b18576)) (q (w 0x19ac49688011862 0x1d643a9871b0cde 0x7c63e3800103e2 0x1f743d782f10f2d) (w 0x7640f081f303ee 0x1f1c2a5880903e2 0x24140d0824c83e3 0x244c5ee82cf0d82))) (q (q (w 0x1a6c4248811100a 0x1e5c45287f31852 0x13ac0fc85830eb2 0x65c1dc800a8343) (w 0x16ec0e5854d101a 0x24b4482860b06ae 0x9f427585830ea6 0xec420f8afa83e7)) (q (w 0x9f449081f30576 0x205422c878b0fe6 0x1e3434d85191022 0x251c0d085830e9a) (w 0x440381f91862 0x7c434f880309d6 0x159c43841a18f8e 0x123a0f8c3ab080e)))) (q (q (q (w 0x20142bf81a10d32 0x461881f11092 0x1a7c401400185ea 0x2274000828a8343) (w 0x22843d74001948a 0xfcc23584ab03ce 0x2c34049881101f2 0x20143ee84b90376)) (q (w 0xdfc2b587f30d36 0x264c424817d0f96 0x30c40c4881706d2 0x13ac4a3828b0cc6) (w 0x5f6084880b0002 0xbd20ddc1ed095d 0x294c3b841f183ce 0x5b447789b90102))) (q (q (w 0x1c243e3898d03c2 0x2e4c5be89470ad6 0x1f742bf84531002 0x201445e879683e7) (w 0x200c3ac878b114a 0x78434f88ef0b0e 0x15ac38487c7131a 0x15142bf84530ac6)) (q (w 0x2554554864683ef 0x140c40684fb11de 0x20440fb881717a2 0x14742a2857f08a6) (w 0x200a0fbc8150862 0x1b1445282c50af6 0x1e2c0d041f98dda 0x7e43cb88bd100a))))) (q (q (q (q (w 0x16143ac869b1022 0x158c2b587c703c2 0x7cc2a287dd08a6 0xfcc35481f683c3) (w 0x198c3ee80930882 0x1d343c681e1102e 0x7cc22985450b0a 0x2ba423a81f6849b)) (q (w 0x7cc3ee824d100a 0x9360f088170cc6 0x193c0fb849b0175 0x1f741538ae90a86) (w 0x78440b866303e6 0x2ec354803c8177 0x9343cb8c1f02d2 0x1d6437687dd0afe))) (q (q (w 0xf622985450b0a 0x434076801b00b5 0x2d945b78b8f0882 0x1c6c376878d0072) (w 0xf43ac874d1006 0x20542a284530b0a 0x1f7404981e1102e 0xe60f68af68037)) (q (w 0x114c2c2801b0f91 0x6e3ee80930a8a 0xfcc4c688ef1361 0xe440881f70902) (w 0x15fc21e80930036 0x7cc21885450fba 0x6e0f088170cc6 0x1e5c01e80031005)))) (q (q (q (w 0x2ba40fb84750072 0x205c331801b100a 0x149c0f9833d03c2 0x77200dc7dd08a6) (w 0x11d451d87971342 0xb0c0d0403988da 0x20342dd8379007b 0x22f432184bb138a)) (q (w 0xe440881f90f2e 0x114c2c287590dda 0x199c40b8545054e 0x16e0f689f88073) (w 0x1e340e285310881 0x1d3440287710dda 0x16c2c280390eb2 0xfd4145803b0cce))) (q (q (w 0x114c40a801b1012 0x1a6400dc5450fba 0x202433388170073 0x1c442382cc80b7) (w 0x1f1c1f383dd0f2e 0x15d42b882c3128a 0x16c40589170ada 0x15e4403869f1006)) (q (w 0xa2c22988050ee2 0x199c40b86710076 0xe4405405b9012 0x199c40b805b11b6) (w 0x12d43e340399012 0x22f423a85651022 0xc3ac87970e36 0x1a944018be50b0a))))))) (q (q (q (q (q (q (w 0x1d6c19e8699102e 0x114c46c880b0036 0xe429385450fba 0x11e425d894c80b7) (w 0x1e2c00188110f2e 0x15143ee845317ca 0x1dc440280390a4e 0x1d6c19e857f00b6)) (q (w 0x6c40b84af0036 0x2052001c01b0d32 0x162439a8071095e 0x26344238807101a) (w 0x1e5c3318665058a 0x204440b8bd10f8e 0x158423e83e707ba 0x202c4c580e90abe))) (q (q (w 0x16c40287710006 0x1242001c4530072 0x202a00dc11f09e6 0x1d44b7403985ee) (w 0x68202dc1cf01ba 0x1c6006869d17ca 0x3405dc82b1015 0xfb2074c7c70d56)) (q (w 0xbd208fc3ab0992 0x1f1c074880303be 0x122c471859681d3 0x2b6443d8b0883bb) (w 0x59c5f2817d1006 0x205c0d781b300b6 0x1e40ee80e300e2 0x6be0ec80e901ba)))) (q (q (q (w 0x1dc402ec66500b9 0x864473829f100a 0xb7440883830fe6 0x2f9440182eb05ce) (w 0x13ac450896f100e 0x205c0ec816702ba 0x202c15d80e900e2 0x2b6402d89cc83bf)) (q (w 0x6bc0ef8111034e 0x38c03c807503ba 0x16e07481d901ba 0x2c401809b17c9) (w 0x6c40d3810f0742 0x6be074807503b2 0x20241d081ad1601 0x2f9433384b91006))) (q (q (w 0x5741f2896f075a 0x205c0ec81af02ce 0x3a403a843500e2 0x2e444a241ad81aa) (w 0x76421a81ad0916 0x16445c841ad81d2 0x8144b741b1928a 0x2e5c518880317ca)) (q (w 0x7640b3815d0a3a 0x80440141df81d2 0x77c0888ad903c3 0x6b406d81b11016) (w 0x16e07481d900b6 0x172450589410075 0xf9c5f58ab702fa 0xac013826502ca))))) (q (q (q (q (w 0xe8407483830052 0x77e0ec8be51006 0x2c033853f16cd 0x1a940da81a903be) (w 0x28a45f288030742 0x44c08788bd08f2 0x16c0678071102e 0x33e0ec80e90362)) (q (w 0x33c60585a702b9 0x16c07481d9035a 0x6b62bb848a819f 0x7640728a311765) (w 0x28fc5be41b181d2 0x2f9440181b1018e 0x25bc00580fb035a 0x59c06780e900e2))) (q (q (w 0x16c0ec815d004e 0x6e40be8838818f 0x2640338063027a 0x31c004809500ea) (w 0x7640b3815d004e 0x20e2063c05b01d2 0x2f942cb81ad8cc6 0x18c0728ad91006)) (q (w 0x4f4005807500ce 0x205c0ec8027029e 0x28a408880cf00e2 0x3a4063810f153e) (w 0x1c450141b180b6 0x6d42ae8bd0836b 0x2b644018be50916 0x7740d741df80e2)))) (q (q (q (w 0x3a40ec80e500f2 0x2df2067c0c7019e 0x1c40ef81b50312 0x59406780e90222) (w 0x31c0878a290362 0x16e07481d900b6 0x2b641c18c0d037d 0x3a40ec83310666)) (q (w 0xbb2063c15902a6 0x33e06d80dd08f2 0x2ecc43583170525 0x54c6048179039e) (w 0x404582417982b2 0x42418d81af8206 0x5e45f286a30aee 0x564074807103b2))) (q (q (w 0x6c61d5880300b6 0x6fc0dac25b1465 0x25142b9893901ca 0xeac07481d90d46) (w 0x147414d8b9683bb 0x28a406d80dd019e 0x6c40ee8be50142 0x54c07481d90756)) (q (w 0x286401805b02b2 0x2f940bc8a2903a9 0x1c40ec80a10916 0x200c02d815301d2) (w 0x1e42458be68143 0x28607488030142 0x2843928077018d 0x2a050c05b01d2)))))) (q (q (q (q (q (w 0x57c08781a70136 0x1d405081d912de 0x25142cb409b81d2 0x54e08981b3018f) (w 0x25142cb856116cd 0x7640748071102e 0x205c24e8b6682b3 0x5e61d480e900e2)) (q (w 0x1fcc40687710e69 0x289418385b5100e 0x2c017802d025e 0x354239880502f2) (w 0x9842cb84530192 0x57c0ac83a90ade 0x1a9c40a881102a6 0x200c04d8be50d46))) (q (q (w 0x76403a80770e4a 0x1d6050805b01d2 0x96c0c287ad01b5 0x3ec18b822f070a) (w 0x15bc49c81b9037e 0x3a403881d90d46 0x2f9438f896e8137 0x1d407483890136)) (q (w 0x6da04dc05b029a 0x2b641c180db0b4e 0x3a40ec83310666 0x6d407240c9829a) (w 0x1a8c4a28bb31272 0x25bc0058be501f6 0x26c0a680e903b2 0x16c03a80c91006)))) (q (q (q (w 0x4f40d681b881ab 0x25404c806700c6 0x76401380d50012 0x5340748071102e) (w 0x33a04ac05b00ea 0x23540538bb30536 0x25145f2896f0256 0x26c04a80db01ba)) (q (w 0x7640a680c91006 0x25603a805b01d2 0x3744a281d517c9 0x2540af811300ea) (w 0x26e07480a103b2 0x251419a825b01c9 0x26c5148be50d46 0xc6403a805b0712))) (q (q (w 0x2540af810f0226 0x1d607480a103b2 0x2f4204ac07116f9 0x202404a818914ee) (w 0x1c9403888170cce 0x3a403a880300b6 0x43c2bc81b880b7 0x2f940968a29132a)) (q (w 0x7641c186631006 0x1d60748071102e 0xeb4005806500f5 0x7640db8113021e) (w 0x1d455a407b81d2 0x2561c181e080eb 0x1ee40580e900f6 0x49c0b0807507d9))))) (q (q (q (q (w 0x200c5f28a290146 0x2ecc0dc83170702 0x76403d822f0222 0x131c325407581d2) (w 0x2024198866d160a 0x4041c183a1037e 0x200c08781030306 0x23540318be50016)) (q (w 0x3a403881d900ea 0x32c022803f008e 0x78203ac05b018a 0x1d640580750d4a) (w 0x18c08381af0015 0x5f44878517037e 0x1a8c078859702ae 0x33406580c500ea))) (q (q (w 0x11c074807103b2 0x203a03ac05b007e 0x22b42ef877104da 0x29f4034806b0fe6) (w 0xa8c0b080fb0016 0x114c2c8847308ee 0x1c440b81d901c2 0x200c408800d01d2)) (q (w 0x61c104407b8d56 0xc4458281030016 0x8bc0be850f063e 0x1ec06b829b0b2e) (w 0x6a401a88010f22 0x1a8c03a8045007e 0x11c07886a703b2 0xd607486ab00b6)))) (q (q (q (w 0x3c40898157018d 0x34c184407b808e 0x26e02380f100f2 0x26c0df80350371) (w 0x3a40ec80f100f6 0x3a201ac05b008e 0x202c02d8045012a 0x26ec4b7407b806a)) (q (w 0x76446a81cf0296 0x1d402d803f01d2 0x19b42bc409580f6 0x3440db8adb11ce) (w 0x5440a583a101ae 0x2545f28803007e 0x202403d81d9006a 0x16c02380e90ad2))) (q (q (w 0x23bc45f85808137 0xb8c07084e508a6 0x18d40b083230e4a 0x1c440b817d095a) (w 0x20545f2880300ea 0x202c04a87dd0376 0x6dc04d8545006a 0x2860ec807b01d2)) (q (w 0x131c58288d10e9d 0xb8c0708431075a 0x28e07481d90e4a 0x28c1da811f0a3d) (w 0x76407481b70a6a 0xeb445e876e8147 0x28405185790a12 0x6ec03a8045007e))))))))) (q (q (q (q (q (q (q (q (w 0x200c03d880b0fba 0x15a401a809517ca 0x26c02d804701d2 0x1dc39283ec808f) (w 0x3a40ec804700f2 0xd404a8be51006 0x2b641d040478136 0x3a40ec811102aa)) (q (w 0x1dc0688c0680eb 0x200c03a8047037e 0xd403d809517ca 0xd607481d900b6) (w 0xd43cb86ab0071 0xe400688888073 0xfe41a04035806a 0x7945e640398bca))) (q (q (w 0xd43d7800d0fba 0x11c0f8880a808f 0x3a023c0350f5e 0x29ca02dc8031832) (w 0x1d602388031832 0x2f745118a350881 0x343ee80470f2e 0x1cec3618561100a)) (q (w 0x1e658488f680ef 0x280a03dc65b14e9 0x202204ac5750ac2 0x26e3338ae9161a) (w 0x1c641a086830721 0x2024586807707e6 0x2fc03c804712da 0x11743ee8087087a)))) (q (q (q (w 0x343558803059e 0x1a9c408869d102e 0x21e2038b0c80ef 0x196a03bc09500ed) (w 0x26c40b40a18b3a 0x1a7404a8077100a 0x23b44ae407780f2 0x146c2908c190e96)) (q (w 0x25141d6859709d6 0x186424d8805100e 0x29742038ae90912 0x199c5e88809161a) (w 0x1dc3cb821b012a 0x1a9c35188171022 0x42403c869d0d56 0x2560b4854080ef))) (q (q (w 0x26e11482730565 0x71a051c7171875 0x3e44f140a79346 0x132c1908b77022e) (w 0x16643198972817f 0xebc40689ff1152 0x3062062c8e11426 0x22844ae80c98d3e)) (q (w 0x1a6c40880c5039a 0x1d3443f85630ace 0x15142c18751110a 0x2652062c815008e) (w 0x18ec25b8a0701fa 0x202c06487ba8197 0x141c4c288150f1e 0x18cc02384eb1142))))) (q (q (q (q (w 0x26942cf868b12e6 0x32630c853d0a8a 0x20443cb82e501bd 0x1612066c45908b6) (w 0x33e02380cd13ae 0x202c2af86a30f1d 0x20140338061019e 0x254c00583af07c6)) (q (w 0x2634064895511c2 0x26941d6854507e6 0x1864345853d0c8e 0x32c25b89f3062a) (w 0x1a743c740618b3e 0x3260c786190a1a 0x200c60c82251021 0x1f74023869f0d36))) (q (q (w 0x13ac08c81f5102a 0x5a447080c91016 0x65c291812f12a2 0x186427480cb0a7a) (w 0x205c4bf8776819f 0x1f1c0b487dd019e 0x11c52e853d12a2 0x13ac30c84e90232)) (q (w 0x32c47080c91016 0x2c5878060819f 0x269428389551426 0x32c25b89f30c32) (w 0x37c56c822081a3 0x261c0128bdd01ba 0x71408c808109d2 0x22043ee80470386)))) (q (q (q (w 0x13ac2c1874d0326 0x10c421c89550f9e 0x6240cb857d0a46 0x11c3c780d102d2) (w 0x15fc06583150c32 0x70a069c7270a8a 0x1d6458a86ed0232 0x202c06985830ace)) (q (w 0x1f744aa84eb0192 0x11c0cb81930a46 0x34e2a280cb0c32 0x13ac2d980c500c1) (w 0x16ac4aa897d005e 0x1e3c2af880b132a 0x18630c872701a2 0x184005897b0941))) (q (q (w 0x32c25b89f301a2 0x5a406940618e4e 0x3344ec406180c2 0xeb4402880b085e) (w 0x13ac0c780c9116a 0x25541e183c9004a 0x65c1d785230c82 0x282c29e80cf07e6)) (q (w 0x11c18a80cb00c2 0x116453540258c32 0x1a8440b88110ab2 0x11c2bf85250d32) (w 0x199447b40618fba 0x46409780611016 0x203c2cf83cd09d2 0xeac2008407100a)))))) (q (q (q (q (q (w 0x5a45058025074e 0x29743e389550a7a 0x276a030c61912a2 0x16744d4893708a6) (w 0x205a064c53d02d2 0x20443a6869b0eee 0x1fcc5b78c051102 0x167c205817b100a)) (q (w 0x9402381190192 0x1f1c27586411416 0x18644a887dd14ba 0x255403089851016) (w 0x1fcc3b88742819b 0xebc40289a90ece 0x18406684e9130e 0xfcc02389510fba))) (q (q (w 0x190429e81691416 0x2df2030c61912fa 0x33e40880cd8d36 0x278440589d908b2) (w 0xf0c1e688050b3e 0x11c2748987075e 0x282c1f980250c32 0x346030895509d6)) (q (w 0x102c4028c27019d 0x202c4aa84eb1416 0x1d3400382c700ee 0x4cc3ee81c31102) (w 0x34408c804700c2 0x34e30c853d02d2 0x5440286a10d61 0x34c2cf80c9126e)))) (q (q (q (w 0x202c3a689db08a6 0xb1c0e180771102 0x46409781330fba 0x2554275806101a2) (w 0x9402380070c82 0x18630c853d02d2 0x2043b882870fe5 0x101c40288670e86)) (q (w 0xf7c26183ad0802 0x13a44c88b05075e 0x63407d81010fba 0x1ac030800b135e) (w 0x282c29e83f302d2 0x167a030c619008e 0xf345ee87f31626 0x11c1d7832d0ee2))) (q (q (w 0x29ac54987dd100a 0x64c00587dd12fa 0x5a45be88fb032e 0x18643848aad1072) (w 0x202c22c8545004a 0x13ac4028061074a 0x25f458b40c9808e 0x4d2068c1970016)) (q (w 0x3445178005001a 0x67c2be80c50c7e 0xe9440584c1004a 0x144428983e109d6) (w 0x18406483a7162a 0x13ec40640c58c32 0x205c332880f039a 0x151406287c70ad6))))) (q (q (q (q (w 0x20141d2880b08b2 0x205403083a709d6 0xbd2062c0c90a22 0x2df42b587c703b6) (w 0x202c61387590dda 0x11c2758805074a 0x2c5408c85130f5e 0x186403080c9074e)) (q (w 0x31640880c51002 0x46458a856716f9 0x5a400687dd0386 0x160c3ac86ed0c32) (w 0x13ac02383a51016 0x205a064c0610a8a 0x1f1c2b586a900ea 0x228417a8047137a))) (q (q (w 0x26544d281190a0e 0x1c6c30c88010192 0x202c2c187590dda 0x15142758047074a) (w 0x16a03ac0c500c2 0x70c0e380530d52 0x141c45081190f5e 0x1c6c29b842b132a)) (q (w 0x160c3ac86df0dda 0x13ac02383a51016 0x343ee80610a8a 0x1dc44514053818a) (w 0x714320897d0f2e 0x285c0b4800b0d82 0x1f74029883911f6 0x20140628075001a)))) (q (q (q (w 0x160c3ac86ed0c32 0x13ac02383a51016 0x299a029c0610a8a 0x265400581190262) (w 0x1d643768537081a 0x11c1d2880b0b06 0x14c030854509d6 0x1f7202dc6410102)) (q (w 0x272c0e2800b031a 0x190402d864702d2 0x1bb428e828d0102 0xe9440585830eb2) (w 0x1842a284eb008e 0x29ac3ee405380a6 0x2c56d819108a6 0x202c43187bd02d2))) (q (q (w 0x254c510898b0b3e 0x15140128619008e 0x264408c895500c2 0x2e24405405b80a6) (w 0x19a440b855f0d36 0x1f1c4de88810e9a 0x6443d188010fba 0x11c07d800b161e)) (q (w 0x4644aa80610a8a 0x14c02d88051322 0x1aec27c40758c32 0x160c22a8091011a) (w 0x1ce43a6843f088a 0x2df2046c6e91102 0x20044de87c70ad6 0x2345b787f310e6))))))) (q (q (q (q (q (q (w 0xebc0308545008e 0x16c47088050232 0x4a43d780e707e6 0x104400581310fba) (w 0x25544c880750c8e 0x21cc5be408d80a6 0x202c2af89190fe6 0x2c09887dd011a)) (q (w 0x1d432383f30822 0xebc4aa8061008e 0x14c4c8811911c2 0x2f4202dc05b100a) (w 0x942cf83c10e12 0x16c030805311c2 0x14e3ad88ee804b 0x94403804701de))) (q (q (w 0x16e22c857f1002 0x1a643a688ef09a5 0x107428184930906 0x1d041ff84190746) (w 0x4c1f980570e62 0x149c02387f70886 0x15fc2e78025100e 0x309a009c4590c02)) (q (w 0x4c3c6874d00a6 0x94023805b101a 0x201c09080cf0afe 0x1e44054013804a) (w 0x25ac34b40138026 0x27143168533094e 0x28442f186330eba 0x1a7440584590eea)))) (q (q (q (w 0x20445be8699102a 0x16e42ce84d1008e 0x201c1d9880d108e 0x14e00983af004a) (w 0x29640038a3d13a9 0x126c39589c50c46 0x14c52785c3075a 0x1674342884704b2)) (q (w 0x4c1d783b3101a 0xa2a009c025100e 0xdb2029cc311092 0xa94148824f060a) (w 0x11644fd88bb1666 0x1d4c49687590e36 0x1fcc0d08057984e 0x201434d83691022))) (q (q (w 0x198c1458053102e 0x13ac4a3866f1862 0x202c000819f008e 0x101c55140538212) (w 0x251c618828b0312 0x602983a70002 0x202a029cb5d10b5 0x210c1fd405b8f9a)) (q (w 0xd8441b4061845e 0x158452e40758d96 0x135c4768658811b 0x108c20285f08123) (w 0xcbc24d83ac818b 0x256414f84290b46 0x165a064c0270b6e 0x126a067c473043e))))) (q (q (q (q (w 0xa7c23280d19862 0x4f4013802f12b2 0x25640e940d381fe 0x3fc09e8027005e) (w 0x18441a2869681ab 0x145a48a2516d2 0x133434b40db805a 0x268443b40dd86a2)) (q (w 0x3741ab88030fba 0x200421d876b0232 0x19cc31380db0fe6 0x126c23386ad0082) (w 0x14cc29c829f0852 0x9c017895908a2 0x34c06a80ff027a 0x1d4365881881bb))) (q (q (w 0x256461880dc80eb 0x3fc09e8027005e 0x13c44d984d681bb 0x374070c86510ae) (w 0x201c24481190ed6 0x34c013802f12b2 0x3fc09e829f08a6 0x189c06d40dd81aa)) (q (w 0x1fcc020887d01b7 0x1e840e380850cd6 0x38422885330fce 0x34c14f845301aa) (w 0x4f4013802f12b2 0x464244880701fe 0x21b2072c7590dda 0x19ac3f9804101b6)))) (q (q (q (w 0x1fbc3d381c7010a 0x1d1426b80e509e2 0x14cc3ac874d0dda 0x114c06a80e108a2) (w 0xbc4ac80d3053e 0x201c07f813d004e 0x1f2042c1190912 0xdcc10b81bd052e)) (q (w 0x209434f87d7170a 0x1f6002885b0b0a 0x13c406dc69f10f9 0x3842c380da81c3) (w 0x2f4403808500fa 0x114c21480d312b2 0x11442998539053e 0x3fc09e8027005e))) (q (q (w 0x17f203ec0dd01aa 0x5045d840858dfe 0x12ac34f8085170a 0x444089814d029e) (w 0x1f40ec85bf0a9e 0x8400280bd01ba 0x14cc29c842901a6 0xbc4ac859f08a2)) (q (w 0x35407f813d004e 0x1f406888bc80fb 0x9c017829f12b2 0xb406480ff027a) (w 0x1f607f813d005e 0x121c14f40859802 0xeac1d4813d010a 0x21607f807d0952)))))) (q (q (q (q (q (w 0x214064c69b1405 0xc3426b408580fa 0x114c40388ef01a7 0x122408c869f1006) (w 0x1a6405e8085019e 0x3fc03e82091256 0x3fc09e829f0fba 0x2f404280cf1016)) (q (w 0x3fc03e82091256 0x2a03ec07d1406 0x3fc45e820f1682 0x21603e849709c2) (w 0x24c42fd83531035 0x1de440840cf8bbe 0x20401a81c70dd2 0x1c9413240358fba))) (q (q (w 0x8bc01a82bb0876 0x10cc1d683e7019e 0x1fcc12384530bc6 0x19422485df0c52) (w 0x256c06280ab00c6 0x33e24b800b081e 0x356449859d13a9 0x222c20783e90421)) (q (w 0x7f206dc0b5123e 0x36c06740dd81fe 0x125c07f811901ba 0x138409780d5010a) (w 0xd2067c07d09be 0x24cc2f1869f0876 0x11242ef87f308a6 0x103c06280ab00ca)))) (q (q (q (w 0x464067822d0016 0x4bc042849701fe 0x114201ac07d09c2 0x3fc097803513d2) (w 0x8ba01ac07d09c2 0xbbc19b8265125e 0x1a641fa869f132e 0x99453c834c818b)) (q (w 0x18a434f82ef066e 0x1a6406283f50bb2 0xb401080851406 0xeb41f3846708a2) (w 0x125c27080270852 0x3fc01a81351166 0x2da2010c07d09be 0xd0c31640c58bb2))) (q (q (w 0x1a7c2e788cf05fe 0x22cc23380c502ee 0xb40428a03092e 0x137c270802708a2) (w 0x4d4010817b00fa 0x8614580ff006a 0x24b40e38b1b0fd9 0x16143ac87530dda)) (q (w 0x24cc2b585bf0ff6 0x178c11882410452 0x14fc2ef832f0a8a 0x19405685a10fe6) (w 0x102c33a888f00c6 0x266c22989590102 0x9c2f888bd0016 0x12544ac840b1336))))) (q (q (q (q (w 0x3fc08c80210c32 0x1862010c07d09c2 0xec010807d1862 0x1d3461240218042) (w 0x2044612880a806b 0x2f2422740858f2e 0x138407f87ad082e 0x125a056c02100fa)) (q (w 0x113c062c4650516 0x13840568a7b12b2 0x1d5a056c02100fa 0x1f4270801d018a) (w 0x94200ec0ad0042 0x125c2d186a31162 0x113c036846508e2 0x7444780ab040e))) (q (q (w 0x138401080ad000a 0x193a00ec00d00fa 0x19a441b4021881a 0x23c426a407d9032) (w 0x68c03940ad8b0e 0x1b4c36180c1038a 0x1c1c2ea86d680e7 0x179c39486cf00e6)) (q (w 0xf6425986090bd2 0x1acc0084073858a 0x714061801901da 0x1b540a182ad038e) (w 0x1cc3b986c50dda 0x46162898f0b0a 0x24b436b85d50c11 0x443ac87530d8a)))) (q (q (q (w 0x1b4c0604011858a 0x207436b804d0e0e 0x20400882c504de 0x288400e8a4c8023) (w 0x1360f78b048033 0x672039c23d0d09 0x3062ce8019031e 0x102c4b0867d12a5)) (q (w 0xf2437240c38c32 0x102c4f540c58162 0x196a067cc310516 0xff411740d58d32) (w 0x28413e8997125e 0xb6c15b40a18b3a 0x2ce059801881b7 0x184c1d484a90f71))) (q (q (w 0x1a9c35188951282 0x1c00286850b3a 0x9fc30940dd8d3a 0x1a14353869d112a) (w 0x38606e859d13aa 0x1a1c2ee82b1089d 0xea4281877f0826 0x9fc2e68aed074e)) (q (w 0x96435386a30d3a 0x16744ea8685108e 0x1ee206ec0e101ba 0x24254869d0d46) (w 0xeb41de83c10826 0x3742ce842d0406 0x2c207889881c3 0x8a454385cd0062)))))))) (q (q (q (q (q (q (w 0x125c353859d0bfe 0x10b41018681093e 0x167407083a901ba 0x1ec31140e58d46) (w 0x1a9c2ff82290b9a 0x3841d4842d0d02 0x1ee07286a30b3a 0x2c6415a82291505)) (q (w 0x104c22386a70bfe 0x80c340807b0012 0x3841d480dd085a 0x1ee34e86a30b3a) (w 0x2a070c3bd1539 0x1ee41e783cd094a 0x38450c83a70d46 0x1b434e80dd0b3a))) (q (q (w 0xa0a070c07b0eba 0x1a8c17d8a8b00c2 0x111c1e587930016 0xeac3958a190d4e) (w 0x1d7403680e10752 0x18603d80dd0b3a 0xeac070c6a70a05 0x1ec03085d70d3a)) (q (w 0x16741158a7481cb 0x2a542e640e785fe 0x2afc2fe40e781ce 0x2c13f828101ce) (w 0x1ee41e783cd094a 0x16741d685f50d46 0x1ec030869d01ba 0xe9c07040e781ca)))) (q (q (q (w 0x1ec03085d70d3a 0x8ac351864a81c3 0xf2c34e82b10482 0xd742ce83c70efe) (w 0x175c06e80e101ce 0x3a6072807b00c2 0x3be11585c70c95 0x16c40778a15150d)) (q (w 0x2a141e380e90efe 0x39407083ad01ce 0x1ec34e80610532 0x2c2a030c59d01ba) (w 0x8ec06d407b8236 0x70c441838e81b7 0x38643081c481bb 0x289c2058bd91695))) (q (q (w 0x39e22a858481cb 0xa2c0408907128d 0x3be2998b1481d3 0x912078c5391311) (w 0x3e63f9876717da 0x3ee31880930bdd 0x3ec2d785d91311 0x7fc273853909d6)) (q (w 0x1b6431583c31756 0x101c0778bc70752 0xa2c20588790c5e 0x3ea07fc0e91862) (w 0x1f141e684eb1142 0x270452e84e909ca 0x1a6c317887901fe 0x291434c869d0d3e))))) (q (q (q (q (w 0x101c0778bc70016 0x30c4145840b128e 0x3c44be40fb81d2 0x3ec3f9827d0ece) (w 0x101c0778bc70016 0x251c0408c310516 0x27ac11f85a081df 0x1dc2078c7670016)) (q (w 0x3c43f980e9127a 0x251c077828b12c6 0x258c0058c310102 0x3a6145894701de) (w 0x2c5e386910f29 0x251c0748a450516 0x4cc0bd858c81df 0x3bc040802f12b2))) (q (q (w 0x3a6618828b01d2 0x3be61885150515 0x2012074c0e9128d 0x21e431786b70eaa) (w 0x26640e580710fe6 0x157c2f185f30d2a 0x177c53189650a8a 0x251c140819714ae)) (q (w 0xa2c04080e90822 0x9d2074ca451862 0x78c3f040f18452 0x3ee0f487b10f36) (w 0x208207fc2d90fe5 0x2c0cb806b12c2 0x26742748101079a 0xec0208619132a)))) (q (q (q (w 0x26444e781cc8203 0x73438941078b3a 0x109c1fa4109875a 0x41e080859d020e) (w 0x2c1e6869b1281 0x1d740368699020e 0x4241d385f9085a 0x1b6080859d0fbe)) (q (w 0x225c32980530b05 0x14e3818707110a 0xaec06f82c10fc5 0x1afc42680530552) (w 0x1d7461081d9085e 0x1aa4319832102ba 0x250431688cb0bea 0x8bc2948b6b002a))) (q (q (w 0x1b43f9881b04f2 0x13ac002872315a6 0x16e43808395175a 0x8f40118231108e) (w 0x73421682670d0a 0x1864030859d14d2 0x139200ac3cd09d2 0x14e0e68109092e)) (q (w 0x25ec4ca890d096d 0x206c2138bd4820f 0x14c216810700da 0x70a029c59d002a) (w 0x2712036c1c701d6 0x291a075c1fb0c8a 0xf3434241078db2 0x1b6a00ac015005a)))))) (w 0xa04101859d00d6 0x230c3df858280d7 0x43e09484e48213 0x88c4311715))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1777779),(1,121510061916207),(6,159),(7,435608955238943130092068502454892681674762),(8,2900664380113412069922025073008657),(9,71032472413995956953145367),(10,1058472920454586482),(11,710640149700285549333606301718),(12,127008090284239),(13,240186664709775253519741476889),(14,14161666199),(16,986402128183541899),(18,14698602610),(26,15200626076827051622417),(27,11806479192865420779552),(28,309519165923762285324668370958),(29,1917146),(30,139095804616751),(32,1917106),(35,33),(38,9150580471538992431218),(39,1747432393037717551),(40,7969961830324536705174),(41,1058472920454709362),(42,129205167022126),(43,20605326087138375573040540156894117916),(45,7140032177226853706167307131871264),(46,2535581004225035443403865492676622),(47,968387733029593223),(48,1058472921126355058),(53,76171182131349937166835826),(54,122414291183444772564230166),(55,41875550120954922363425529164624166942),(56,2072609),(57,8671010155020405497970),(58,1135012671697158205),(59,1843357),(60,1843386),(61,1841989291702673418),(62,138551351525440),(66,12987588814957059997728),(67,8670960626971792859293),(68,927828394320977935),(70,1013430326775996573),(72,36573843362474465589395478),(74,990912328101421083),(75,1085463728873414795),(77,1035930730445004973),(78,79724190687278),(80,8855495628299160641650),(81,76472638710391065552306209),(82,113809185431598),(83,26599578134303431016497166),(86,240186967199498103152342990870),(87,11806479192864883736605),(89,1040453024387555530),(91,927828394523099279),(92,1058448728715903022),(93,123155905781789),(94,117658348617879),(95,1103506163989913714),(96,8671010164368804790386),(97,9335110967620418527346),(98,8006855318471955570823),(99,8302025743848803926161),(100,1974490),(101,1017933926738903154),(102,1974458),(103,1017927327789998195),(104,128657559036115),(105,240186967199498103152007438358),(106,9187559541825710022831),(108,7637740264971633303691),(109,1085494515534733454),(110,19647258430245742634549270),(112,19647110820264355939172366),(114,76171182131347190535807111),(115,12986944727638216384544),(116,14429347855),(117,9150643533480057020530),(119,139101979623539),(120,1058472368081854637),(121,534854176828936409132123234440),(122,121508115734677),(124,8671005645371652227118),(125,864778000075456545),(127,97318121644078),(128,1053969320827338866),(130,986399381686542483),(131,1040449724912812182),(132,871582331249567652529100824664),(133,2039899),(134,1819489987075645487),(135,972895731106128019),(136,8154384206473894936712),(138,65289853400927223210492040),(146,3172948079714691530758),(155,9335020892325443477618),(156,36574286124867380379582496),(157,842269347921617011),(162,102816485294234),(163,41210408780404306781052505768040062990),(164,117277610963797497126060049),(173,1843312),(186,119859249930267),(191,986394433816969373),(197,942144),(204,4766908538978287230469930816168050),(208,2072640),(228,26297162157915291007500302),(230,1058472920589369458),(232,8302021239695461113970),(233,2040042),(235,986391134678147211),(255,1008911880251703329),(257,1058472919582457970),(259,932356186829086859),(261,9150666051477992497287),(263,968390482009923719),(265,1085481321395085451),(275,222104838832168),(281,31131758528153741401669642),(293,9150296712870456139806),(296,1035924132972314758),(298,101716571013289),(305,136355549880457),(322,579418808948415062281202778248),(325,1785971),(327,127006882013353),(330,103915594293390),(338,279805884528870633537433624608),(357,37480722275687667310362664),(360,106115422871725),(367,76170997641370311213834382),(372,8670983144970466771151),(375,1080969475564880016),(380,15705006261),(382,1117016964952383602),(384,98968060182643),(389,2454453846526542553223684694417430),(391,102816753819818),(393,116560246309013),(396,7969808679346279465096),(406,34155733468823776454246414),(411,136352328261784),(412,968387729405624455),(413,846779546363838579),(415,279794096099992167325771186190),(417,1139545409791606890),(420,8080525187430506422427),(428,14905261979072161218600),(431,896312544523829383),(434,1842040971433844776),(440,1085496717980688557),(442,71032730812578761746538665),(443,869298093518168209),(454,4612122915974116933661),(457,1589876225336541216),(459,12987516700734683537440),(460,79172421034033),(475,9334894770645156020338),(476,8671010148973494280327),(488,8486470663288824971398),(489,1035947225669755014),(490,76171182131347190535807123),(491,7464223873909382567510261274902572),(493,1058472916428152946),(502,66800678634040638034854036),(503,945830146903646297),(504,72846304000435343800713352),(506,1786042),(507,26599578080260235488075790),(510,1040455770481967273),(516,842268247806033966),(522,138548934877277),(523,8634058125027579117706),(525,32039854998553744164143110),(528,869297544567799922),(531,1017931725836279922),(532,113813212414094),(534,129207784546474),(539,1085495068377850032),(541,1080969473349263407),(555,123323420671523352985853984),(562,123709286916303),(563,132505379938511),(564,941365033739477007),(573,1085494515534741673),(575,16913350874),(577,12987016787981905813536),(578,13577348635934797389872),(581,123709622419609),(582,8855446081008154804368),(587,118211795902578),(588,118211795427475),(589,120410819158130),(594,118211661160562),(595,120410684416114),(600,7626493056676983223126425174900808),(602,96718677764131256539545629),(603,1017933926738837618),(606,1103511116020621519),(607,846779544618819698),(610,3732409073848838952774638649884808),(614,1080994218401956011),(622,299615645461891771489036132384),(634,1117015863091470423),(636,1837521980254421017),(638,12987052816778052313120),(639,1445708812606111776),(644,968391028141899890),(645,1581171),(652,136903761952921),(654,14832836817),(676,12987070831177367224352),(678,103366643761299),(680,1058448726903808046),(713,1040448076048335047),(714,76473081472792229632860314),(718,129208120270962),(720,15436898419),(735,1008893188419747873),(736,581901340000755290431814746247),(744,41210936217157393979016444960349552672),(757,131955220553809),(758,111611974221965),(760,1085484072322023622),(763,76170997623352613364146330),(769,11806997106822568337440),(770,136349642924089),(771,842266599142613106),(775,1135036313881682090),(779,116010557792371),(780,120410953375858),(781,9298023808193931870364),(782,9298023808193931911324),(783,986403230916870298),(786,134705409581170),(787,134704335839346),(788,124808731189362),(789,118210990121095),(790,134155586650226),(791,8265069173412978876431),(792,41210936217151951820151936521968410656),(795,9150593953747551846433),(796,130868618266211813188427790),(800,986406525491798130),(801,139104664330354),(803,986406529451376754),(804,76473708738656327737770163),(807,986402131404865678),(808,1020099166546597742856454406176),(810,13872496542763753201720),(813,9298240006267967332527),(826,1058470171944542347),(827,14610379815411035881530),(829,8670987648569691291822),(832,1062978720179241074),(834,1058472919313989746),(837,1017933926604423282),(838,463043376060961994285355622414),(841,304924905965468774488509382595634906923144),(855,213856219643910),(858,213308745809960),(860,222652312666118),(861,224851335921670),(862,224853617901608),(866,3547439),(867,1040449725651321031),(868,1139531115805499549),(870,1058470171944542378),(872,93469629595694),(879,3547417),(880,106696854247041948676005935),(881,138553096126494),(882,977397681265098894),(885,128105185640615),(886,3547423),(887,3186983),(888,871575679870109442291643645984),(889,842268248410013742),(890,3186987),(891,990912328437547147),(892,3252579),(893,3350823),(894,222656742391880),(896,127008760782983),(898,34154552733070276633559054),(900,139103053766856),(901,279805582297415733729571758112),(902,136353804386393),(903,932341341542989970),(907,1139534415481421978),(909,3547457),(910,9150666052579047956630),(912,1058470170803470504),(914,106115288629401),(916,224306009833544),(917,124259109585010),(918,708172432527603088907829780506),(919,1085491219147604110),(921,24181431311140196295327758),(922,299615645461887276137289482254),(927,127008760848519),(930,3383639),(931,3449175),(939,7674777888649368551563),(941,2039994),(943,36574175493948582075613232),(944,3449191),(946,1080987069696835665),(949,1008911880251637793),(950,9335038901779036323954),(952,113260301246479),(954,34156139369260888915304480),(958,1044962120431952007),(962,195164521971718),(963,8855365002463449587776),(964,34156139261156903793066016),(966,3383631),(967,9298276030116244635762),(968,1116998273389240488),(972,15705006227),(974,7600770206280807202849),(975,7261672152790878712977948169396254),(978,8855148803294063501345),(981,9334998371030180708458),(986,1117015867252736089),(987,9150566928848098377817),(992,1058472370967634059),(993,8080642274973436698738),(994,1008911880251736097),(997,1139531116342124698),(998,7140032177226189398194071995605024),(1000,933474495296642634549762899982),(1001,1589819052812550214),(1002,7121285486748886106257),(1004,932341891634372743),(1005,131945757810735),(1007,1139534964968824946),(1009,138553096011792),(1010,255044967790932804961032200217),(1012,12618608887587232473170),(1013,1035941726299480203),(1018,12322934001327489499150),(1019,12322934001327489499206),(1020,118211527385238),(1022,113648177664781274600841272),(1023,7969961829223145652376),(1033,8375772172352155369586),(1038,14508844018487257410519054),(1039,72544182955744959367077919),(1040,16913350842),(1041,911198831170329078187952701488),(1043,1058449279075696686),(1047,1040428282355720238),(1048,1058448728111824942),(1049,13577312604387119996975),(1050,8670938105125499658439),(1053,8486470661086043594866),(1054,1612345298024603689),(1058,623992811276126011666770133146),(1059,1058473471284658290),(1061,138553901924454),(1063,138554573013104),(1064,113809051148334),(1065,8154420235271450837128),(1066,9150621011629736509529),(1068,1540347076943732806),(1073,1058466323049865370),(1079,2072688),(1081,71031291772857637833588850),(1082,113813011112078),(1083,19647258394216945615552526),(1084,7600923336362504347663),(1085,869297544567668850),(1087,3383655),(1088,3383583),(1090,3449209),(1091,19647258394225192691040270),(1094,1058459725644046478),(1096,126455515504783),(1099,3514721),(1100,71032952232058840738758770),(1101,2892063),(1102,2072672),(1103,3383599),(1104,119311441690777),(1107,34155733468823776722993184),(1109,16980295769),(1111,1058466873409683663),(1115,279803768576604373966018437152),(1116,986394433817034909),(1117,11806425149669892284448),(1118,116562259992721),(1120,8486466158039661658246),(1122,1445708812874547232),(1123,2072696),(1124,14508844018487257410486286),(1126,1116998273120764071),(1127,1080969475833340048),(1128,102814874558598),(1129,1116998273120755879),(1131,1058448728514576526),(1132,1013431426891784399),(1134,76473229100774268458852466),(1135,1139531116141191322),(1136,986407080079966322),(1138,9150666051479267565703),(1140,2810143),(1141,26599578080260235488083990),(1143,136354475982937),(1145,869293696008708268),(1146,6899802946928724983886),(1148,106114953126063),(1149,986399381619105906),(1150,1058473471284396146),(1151,842261101920067731),(1152,103366643826827),(1154,29319845722916825407553568),(1156,1062978718233223343),(1157,9150666051479267647654),(1160,19647258394225192422604814),(1162,120406858768467),(1165,1085494517078286505),(1166,121508719665298),(1168,1139513521673158771),(1169,103367622153040725921095702),(1170,542281211494560396289652293646),(1171,19647110820264355939139598),(1172,463043376061025054576750100511),(1174,3481969),(1175,1139539913509134509),(1178,1080987070167130256),(1179,1040445877024571527),(1181,8634062630277010899082),(1182,968387732895285383),(1183,1139539913509036205),(1184,74962256311735308865028210),(1185,8633918497494601515146),(1187,1523827),(1188,32340684347767820887670790),(1189,455612715245090992391564951686),(1191,76170591763467142023053466),(1194,986407080079450226),(1195,932333094467477639),(1196,1058466322848465038),(1198,13873068562588591915064),(1199,9335137998015013806255),(1200,1139531116342493384),(1201,986406529451647123),(1202,1058466322848104590),(1203,990912328639144083),(1204,96218677321870),(1208,1013428127551529110),(1209,1099002568590942322),(1210,1139534962686836850),(1211,1040449725315760270),(1212,1135026963334570077),(1216,968388282987135177),(1217,71032472544640484764606578),(1218,123709622509772),(1220,842266599142604915),(1221,123709890977992),(1223,12987016787981636993041),(1224,986407080079573106),(1225,1139539913039519898),(1226,986406526230118514),(1227,1139534963089514610),(1231,79167991570447),(1235,1017933924859535474),(1237,11806479192865420607517),(1238,8338910223695174844530),(1239,990912327095312498),(1240,34155733486843123370377230),(1242,435806883542358030672054009992),(1243,299615645461891771488432029721),(1244,29319698112917294823981070),(1247,569517707961641409315949715604),(1249,1040449725517127830),(1251,1013413832088191132),(1252,62871780463815627778539664),(1255,1139539913509396685),(1256,1139539913509298381),(1257,1058466873409659027),(1258,1040455772025503878),(1260,29319698112943136233275424),(1261,29319698112917294823981078),(1262,13577312604388730871887),(1263,1040455772629491847),(1266,299615645646426784365235789894),(1267,623994324019964650324212531314),(1269,1058470170803527855),(1270,118761685926023),(1271,114363102478471),(1272,968389382498762887),(1273,102816350888050),(1274,34156139369260888311283782),(1275,8523382166934332252302),(1278,7969961829221736317074),(1280,542278793642921171429886263318),(1281,2064602),(1282,1139528917520367730),(1284,1035945575932190859),(1286,1058466873409683661),(1287,6936818041063652671602),(1293,8117553798412234236019),(1294,792729753027223687),(1295,98416425255046),(1302,8670956117324985417866),(1303,70730241089747271422132338),(1308,132503232192558),(1311,7121285486749087408273),(1312,96722736381093845670412320),(1313,1139531114798727325),(1314,2064499),(1317,130305953980587),(1319,1085496717980950733),(1321,1058466322848489614),(1325,871610736541923756916582121486),(1327,127008761258150),(1329,1139516821147566234),(1330,1139531114798792861),(1333,29319845686869884500394006),(1335,132504104607790),(1336,118207768879242),(1338,1044962122310992040),(1339,1058452027854921882),(1340,139100906021032),(1342,96768768565387),(1346,1085496717980852429),(1347,9150666051479267508390),(1352,130306826453197),(1359,113809252556943),(1360,1589832798117167152),(1365,132503030800430),(1368,1058460275534078091),(1370,1117015867454570701),(1376,12987052816778589241376),(1377,8671010166567827783815),(1382,34155991763778151293124625),(1383,12987052816778924843040),(1387,1058466322915647630),(1390,1117024664621359281),(1392,2039904),(1393,869297544030929050),(1394,1040455768535589002),(1395,120410416439402),(1397,134155586912370),(1398,1117024664621293736),(1400,106690101873919229694304270),(1401,9298240006267967209642),(1402,8671005660219421343883),(1404,8634098664021563957402),(1406,8043492070650799120522),(1407,2398328957001978265617),(1410,134154512908402),(1412,1523837),(1414,990912328102273181),(1415,1058466323049701515),(1416,11806461178465904492561),(1417,8670811983992216232071),(1422,1040437628540108969),(1423,8080516174183870578843),(1424,1058466322848006215),(1426,846779546028318867),(1427,117657944973335),(1428,117658348617751),(1433,11806425149670160719904),(1434,23878056036510077672480790),(1436,12322888959833724805134),(1438,98967926202513),(1442,1040445877024596103),(1445,1058466322915647623),(1446,1139539912234213546),(1448,1085496717511073962),(1450,10588940058399664103456),(1451,1823983689688825871),(1453,129206173704365),(1456,842271545871089778),(1457,792727003308638254),(1458,130869134851607621483626527),(1459,1785981),(1460,932341341542989959),(1461,102816485367922),(1463,10551893420373096783894),(1464,9335110971468507898056),(1466,7121285482350571135129),(1469,1837521980522823709),(1470,2064570),(1472,37783396393906147640672288),(1473,981871590655615111),(1475,55616823422429918951276689),(1481,1917114),(1482,3579078221848289452046),(1492,1058470170803527819),(1512,2064618),(1515,534854175943384603354314457224),(1517,118761685377159),(1518,113259361591311),(1528,11807033183448947097632),(1529,105563720744993),(1530,1062978719843836079),(1533,1040450275608043655),(1536,1843418),(1538,279803768576604364068803043350),(1547,96768433111086),(1548,136352327991353),(1549,1058448727910498350),(1555,12987016787981637378080),(1557,1040445325121503367),(1560,1917043),(1562,37222603098597377640277616519279640711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573637 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44e01880290895 0x6a08dc28111b9 0x24fc2fb401b83ce 0x49e27987e4823f) (w 0x25dc002806904a1 0x103432780ab081a 0x13d4056412b8156 0x202c28f83191652)) (q (w 0x201c352839f11f2 0x1cb40e1806e815b 0x197c44081651652 0x1ab41c887110cba) (w 0x88c2df807500fa 0x2c9c27a88ea80df 0x1a6419a87dd0d26 0x233c17f862d00de))) (q (q (w 0x14ec50d8489015a 0x22f421885bf0092 0x114c1d78875075a 0x61c0b48807089a) (w 0x240c8813d032e 0x29f415d821312d2 0x1a415c85ad0cea 0x2ac09588c1040e)) (q (w 0x2582024c40d000a 0x1f72037c6ad01a2 0x1c444408b290386 0x146418c40ad8722) (w 0x1a6403a807d015a 0x2cf416e87c500de 0xeac49a80d901ae 0x5a422688750092)))) (q (q (q (w 0x240c8813d032e 0x29f415d81870426 0x1a415c85ad0cea 0x2ac09588c1040e) (w 0x2082024c40d000a 0x16b433a80490d3a 0x2ac46082070572 0x140cb8069081a)) (q (w 0x1034055864f0256 0x2f5c0a388028093 0x1d5c3ee843b07c6 0x1a8c2c5858f0d56) (w 0x24002813d0d4e 0x26404080490fe6 0x23644c58561008e 0x8405486f70ab6))) (q (q (w 0x1bdc4c588d91302 0x19d4618406f881a 0x14fc05980758b42 0x4203ec40d0c8e) (w 0x1e5c408880f08c6 0x280405387e68023 0x1a645eb8b2909ea 0x2042ca83d307c6)) (q (w 0x4f4403806f008e 0x2401080a9000a 0x150c25d848900fa 0x103429f856b0e12) (w 0x202c00887dc8013 0x1a7c11180090be2 0x26402487f30ad6 0x1bc02380210152))))) (q (q (q (q (w 0x10342a1853f0976 0x1f4c567400997a2 0xebc350881511de 0x151425d88070be2) (w 0x1f42a184890a7e 0x46206804700de 0x21423182c51541 0x1fcc00887971022)) (q (w 0x2403285df0bc6 0x11c037853f0a8a 0x103402480210132 0x92004c06f1016) (w 0x18c33a8af50b42 0x32c50440118012 0x240cb80110b3e 0x80c5c9401180ea))) (q (q (w 0x1034008819700d2 0x240cb89470012 0x244e9800a8013 0x8630c853c8023) (w 0x160a024c0b10671 0x1d1444b84d7122a 0x42031c7110e32 0x13cc1fb40659696)) (q (w 0x198456e40698766 0x1d65ee81c480df 0x1fca03ec7730c15 0x167453a40858416) (w 0x1ea40f587f08133 0x22844c840a990ba 0x186454888a08157 0x14c08040ad9322)))) (q (q (q (w 0x34600e84e28167 0x20ea06bc9710776 0x25c3f940d98252 0x40617087f2812f) (w 0x1fca059c1190165 0xb443f9412985aa 0x4b613987f28257 0x2042098c8e50fe5)) (q (w 0x235c3f94133916e 0x50e38d838e8283 0x1fca050c0a10fe5 0x254069414793d6) (w 0xb5404d409593b6 0x52e2298a6a8137 0x252a0a6c2d301e1 0x6941f6414f8446))) (q (q (w 0x4c40241518356 0x54e1cc83908027 0x20fa0aac7450fd1 0x166a0abc483159e) (w 0xd6c1ac41598f0a 0x1abc35c81491622 0x11542aa85848293 0x58627c845682bf)) (q (w 0x5de0af83250d7a 0x16611b8059055d 0x5a40b687cb0f8d 0x116406989db0912) (w 0x201c40a84f11022 0x2df41fa859d0196 0x251c1fa80cd0026 0x32e402880b1002)))))) (q (q (q (q (q (w 0x218a066c69b1489 0x277c00584a707b6 0x244a3859d0cf6 0x1e440183f50196) (w 0x11bc2244079808e 0xf141f840cb877a 0x2b3c0ab886881a7 0x5e6331885c82af)) (q (w 0x13f439484f708ad 0x1e45c9417b82be 0x1bf45bd80e680f3 0x39e1b182270d7a) (w 0xf5407280090015 0x182c14882ca81cb 0xc9c195838b090a 0x1dc405417d8b76))) (q (q (w 0x6162f58ac08307 0x13c43f487450e9a 0x201c40a818315ce 0x1a6c29f80210912) (w 0x1f1c5be856b0f96 0x5d4400867302da 0x5b64a3807902d2 0x1fca041c0830291)) (q (w 0x174c45340498092 0x309c42f41498eea 0x205444e84f11246 0x1b9c44087470e9a) (w 0x9440380130386 0xfd40b68079087a 0x722009c69b128e 0xcfc3f980b11642)))) (q (q (q (w 0x2c645784890022 0x2c426d80811641 0xe5a058c8af0912 0x204405885450abe) (w 0x22043a686e70e8e 0x192058c8010386 0x2b3c560854508a6 0x1e5c0cc88bc80cb)) (q (w 0x2040418ad71182 0x1d6438d86ed038a 0x200434e880b00ca 0x102c05881230242) (w 0x20540128807100a 0xfd40b680790026 0x205c34d81c1128e 0x106c22240139726))) (q (q (w 0x4a03cc1231672 0x228402840139612 0x70c0b48a0080a3 0x11c00988028107) (w 0x139c24a86c68027 0x8f411740b189ca 0x13c444d808282db 0x732041c40b00ca)) (q (w 0xd7c1284175956a 0x1a7c5be418388a2 0x22840688050830f 0x1f7c028c3ad0776) (w 0x2d4405540d193a2 0x202440f88048157 0x63e2f18696831b 0x422087c4a3021d))))) (q (q (q (q (w 0x6442a41098de2 0xa9c121419189d6 0x66611f87f28327 0x1fca0cec2390fe5) (w 0xa9c05a419f8efa 0x68e13d87f2816b 0x1fca0d2c2d70fe5 0xa9c17741a78476)) (q (w 0x6ae14a87f28353 0x27220d6c9690fe5 0xa9c53a41af854e 0x6ce48d87f28363) (w 0x1fca0dac9090fe5 0xa9c4ea413b8276 0x6e647c87f2836f 0x11a20ddc2550fe5))) (q (q (w 0x260c3f941bd854e 0x70659287f2837f 0x1fca0e4cb1f0fe5 0x2c4c3f941cb96d2) (w 0x7563e187f2839f 0x250a0edca0f0fe5 0x47c3f941dd854e 0x77e5fa87f2823f)) (q (w 0x22420f0c95f0fe5 0x11ec3f941e3854e 0x79e61587f283cb 0x1fca0ebc1d70fe5) (w 0x23cc3f941e98692 0x7b63ec87f283d7 0x1fca0f7c3750fe5 0x28743f941f18e1e)))) (q (q (q (w 0x7d61fe87f283e7 0x1fca0fbc8730fe5 0xa9c14241f98fd6 0x7f632d87f283f7) (w 0x1fca100c2df0fe5 0xee43f94203908a 0x81e1db87f2840b 0x30204dc09b0fe5)) (q (w 0x33c3f940c1854e 0x35606a87f2819f 0x1fca06dc0db0fe5 0x3143f940f181e2) (w 0x82658e87f2818b 0x1fca04cc2a70131 0x5343f941838306 0x225c0238c26829b))) (q (q (w 0x82e2dd86590f02 0x25841d7874510b1 0x19452989590e9a 0x142108c4f10816) (w 0x214400542138a12 0x23f412b81b08433 0x23320d8c59d04c6 0xf5a10dc1650632)) (q (w 0x4c3ee42218bc6 0x4e3ad800d030e 0x1c2452980cb0169 0x46004840b0022) (w 0x582065c5bb0549 0xcf4009415f82be 0x16840d081fc82c3 0x10444f341878026))))))) (q (q (q (q (q (q (w 0x7240ce81f70172 0x108411781a5182e 0x69600980550256 0x61e0c381a11006) (w 0x1e3440380e90fe9 0x27744fa87690766 0x201440a880b0b76 0x17841f9840b1022)) (q (w 0x1542d081df0bc6 0x8620d0c80d0026 0x7e4205818311f6 0x20140efc01300aa) (w 0x13ac47088068433 0x27943ba83af0766 0xecc4ec42258b76 0xfcc012880709e2))) (q (q (w 0x89422c85e3036a 0x203440888150026 0x1be42cd82191016 0x19e452186770f8a) (w 0xe2402a85cf0a4e 0x58400981a1030e 0x61e0c383890d5a 0x102c0a385a103bd)) (q (w 0x168406a41478026 0x201206ac013030e 0x249440541a1828e 0x20404e86290eca) (w 0x51c0a081f70172 0x39a0efc0130f82 0xe4441e86090522 0x1d843a687691482)))) (q (q (q (w 0x1e3427684ef0e36 0x1fdc453873d0e6e 0x39e00983b308b2 0x1e2454883571025) (w 0x6d45ad85e30bfe 0x4c15d81fd00aa 0xfcc073880c8433 0x7f42cc84590432)) (q (w 0x202c40880130576 0x1f1c00581bf100e 0x77c0e48189032a 0x7f43e080550342) (w 0x61c35286991006 0x7da073c01301aa 0x1dac0c48141013a 0x1a943e080e717e6))) (q (q (w 0x356009818701aa 0x15ac3e58a4b0c91 0x6241bf86c914ca 0x5fc00940e78026) (w 0x4ec30b893a82ff 0x4ee009814506aa 0x4a0c3cb6b0025 0x9e400941a186de)) (q (w 0x866140801283bf 0x4a02ac0550025 0x65c009422596c2 0x6560ca8012832f) (w 0x4a0c4c1890025 0xd1c009422d8696 0x8ee1b980128473 0x4a0c0c1810025))))) (q (q (q (q (w 0xd44009423f869a 0x90e1a980128483 0x4a122c34f0025 0xd54009424786fe) (w 0x93e0b08270849b 0x4a096c12d0025 0x27cc00941a38346 0x9561a2801284a3)) (q (w 0x4a12cc2770025 0xdec009426186fa 0x9b647f801284c7 0x4a138c8f50025) (w 0x23ec00942739202 0x9de53b801284eb 0x4a0dac1b50025 0x181c009427992ce))) (q (q (w 0x9f62a6801284f7 0x4a13fca630025 0x2b8c0094281897e 0xa1660d80128507) (w 0x4a143c6f30025 0xc3c009428d9486 0xa5658780128527 0x4a082c1050025)) (q (w 0x6fc00942978f82 0x7060e08012837f 0x4a14cc9970025 0x724009429f934e) (w 0xa8e4d780128393 0x4a153ca790025 0x102400941cf839e 0xab646880128553)))) (q (q (q (w 0x4a158ca3f0025 0x76c00942b38faa 0xad65ba801283b7 0x4a0eec1dd0025) (w 0x2ea400942b7961a 0xb0619d80128573 0x4a162c8270025 0x47c00940b98172)) (q (w 0x7860f08012823f 0x4a163c8310025 0x75c009412b8256 0xb26532801283af) (w 0x4a165c92f0025 0x262400941e983d2 0xb3e1b88012859b 0x4a168c68d0025))) (q (q (w 0x248400942d39252 0x7be0f7801285ab 0x4a16bc2f90025 0x46c00942d9884e) (w 0xb6e43d80128237 0x4a16ec4210025 0x7e400941f783ee 0x7f60fe801283f3)) (q (w 0x4a100c2010025 0x80c00942df9172 0xb862a880128407 0x4a171c7990025) (w 0xbf40094205840a 0x5160a2801285cb 0x15a103c2070025 0x26c009405782c2)))))) (q (q (q (q (q (w 0x23604680128137 0x4a043c0870025 0x28400940cf819e 0x5864b180128143) (w 0x4a07cc0f90025 0x50400942eb8d92 0x4e03580128283 0xa1c035c1ad045d)) (q (w 0x35461842ed828a 0x1334313869685df 0xb242b588df0f96 0x82164c189048e) (w 0x2f2010c9730d12 0xefc01986e501e6 0x9743b682230752 0x237c01080ff04b6))) (q (q (w 0x8b442881ed033a 0xb5c020800b045e 0x167c34f82c905c6 0x68c09682ef01aa) (w 0x28ba010c0d517a2 0x1d3205ec4b7045a 0x3ce56084f102aa 0x20520aac0ff03e5)) (q (w 0x22740aa876501e6 0x8bc116893b0912 0xb8c16b80410016 0x8405e8807025a) (w 0x3542cf82ef0346 0x3540e980d517a2 0x89406289548043 0x2f600484b70fbe)))) (q (q (q (w 0x1ed459489db0fb9 0x5a4111821b113a 0xa1c1548453091a 0xb40358429089e) (w 0x7c442880230062 0xb8c16b8041044a 0xa3434f80bd0d32 0x8417780d50b3e)) (q (w 0x8606a8bd10012 0x522016c2ef0049 0x203c47785bb0766 0x204440a880d100a) (w 0xb434c880b100e 0x3545e8802101aa 0x23bc3f44021808e 0x154020402d900e))) (q (q (w 0x2f602a8c3080d7 0x154062c69b17a1 0x78452240d58042 0x200a079c0210b42) (w 0x16a096c71b0722 0x6fc403812d0eb2 0x40455582a70016 0x6540f482bb14de)) (q (w 0x9340eb83570312 0xa5c0fb405b847e 0x8bc60b8b63033a 0x16c0c382511472) (w 0x8404d814701e6 0x11c01080c501aa 0x16c350802080b7 0x16e01884168043))))) (q (q (q (q (w 0x90204dc0210515 0x15401d40c586ae 0x67411740d58042 0x90400581f104c2) (w 0x7e406a827b028a 0x13fc0a940f38136 0x27440183ef0eca 0x1a3c0da80670016)) (q (w 0xd5c0a081ef0c52 0x2054079803b1022 0x9fc3e2824d04f6 0x5140108247045e) (w 0x26c06a824104c2 0x3560108a031016 0x102079c0211405 0x15406a8101845a))) (q (q (w 0x7c4428805a825b 0x16e11f827d044a 0x1f8c44089790069 0x214405281c5055a) (w 0x80442786e30102 0xd60b4869f0076 0x12434b81511651 0x8bc16585fb0c4a)) (q (w 0x91c11f818711a6 0xa1407c82c71706 0x7140e180810232 0x1eaa0a4cb4d02d2) (w 0x8fc123819b0206 0x114c32888228207 0x214401882bb089e 0x94411281f116c6)))) (q (q (q (w 0x1ba4440892d0206 0x1f72018c81503f2 0x280c2e780310292 0xd4145812d1022) (w 0x102018c02101aa 0xa2c018805b0472 0x4b40fc80d50042 0x61c11f4031808e)) (q (w 0xb1c0a682a7045e 0xd602a808117ba 0x1ccc0e2852d16a9 0x17ac4048805006a) (w 0x280c40887dd02d2 0x26c01880d50042 0xc602380210076 0x57201ac04901f1))) (q (q (w 0x12602a82e10526 0xc634c80311015 0x16e57e82e10559 0x502018c03101e5) (w 0x70c0e381690102 0x8406480308137 0x8bc13081c08043 0x8600680208063)) (q (w 0x232064c5a1019d 0x93408f89c70c2e 0x2f409d81450582 0x32606485a10042) (w 0x80c0fe86290119 0x305c0dc829b1472 0x1a7414b81f70052 0x50405c82c5028a)))))))) (q (q (q (q (q (q (q (w 0x2f42014c02100aa 0x324014808d8d3a 0x1a7401040298042 0x1f1c05788168193) (w 0x11fa057c80300ee 0x33e02a80290192 0x3c406ac0770c35 0x93434e86ab0482)) (q (w 0x1872078c021019e 0x1a7435580f100ee 0x33c120824d0042 0x183a014c0290076) (w 0x30c42d081c90192 0x33e1458029017a 0x3c612e8257182d 0x1e44201848b0229))) (q (q (w 0x2ca401185c1045e 0x60c14282010356 0x20401a80f9035a 0x5a4010809b038a) (w 0xa4064805b00aa 0x7aa01ac14703f2 0x233c1c3405b85ba 0xa6c156805b0137)) (q (w 0xa1460b81cb014a 0x213c2dd85a90462 0xd437387611096 0x20540a380cf0052) (w 0x3240fe859900aa 0x9f403b819a806b 0xa402a8021006a 0x1a9c3ee814703f2)))) (q (q (q (w 0x23401040358042 0x3744014035806a 0x12202dcb291832 0x73c011805b043e) (w 0xa6c1c388cf063a 0x3fc117402386ae 0x1c440574049829a 0x61c02480751102)) (q (w 0xaec02a8023047e 0x2c0d287dd037e 0x65c0ca81c90192 0xa40b480210312) (w 0x8e01a8055019e 0x1a9c01180c91405 0x11c010808d0042 0x1f1a010c0210d46))) (q (q (w 0x3401040239356 0xa63fe88108043 0xd60ca81970015 0x12615184a70099) (w 0xea026c0b90081 0x21409886291276 0x1540d180bd044a 0x8ba02dc04d0042)) (q (w 0x8240a280858256 0x21da052c05b0042 0x88c0ae88031652 0x2dc4e1869d0fba) (w 0x6ec07882bb01fe 0x841238031105e 0xd5c0a08081014a 0x3dc0a28617058a))))) (q (q (q (q (w 0x13402d82cd01fa 0xc60238c31148a 0x8413080a117a1 0x296018805b0482) (w 0x3fc103818d0fb9 0x19c57c81a703e2 0x20bc147802b0016 0x7d405082ed04f6)) (q (w 0x1340c380a5045e 0x2be02d80210062 0x82405780d50d59 0x1340c380a5045e) (w 0x8402d80310482 0x6ca026c0cd0063 0x8940ed80db0056 0x1ac0d1802104aa))) (q (q (w 0x24202dc031009a 0x16e460c8b290f6a 0x122448e8437029e 0x14fc4a78807027a) (w 0xec3c881d50a86 0x664112809700ce 0xa841318c170d02 0xbb41178a39102a)) (q (w 0x9ec1208145049a 0x1a9c34d805b03ca 0x84018804d0d52 0x13602a81010063) (w 0x2fcc3e386ab0175 0x79c01a828a80ab 0x16e02680310042 0xc2033c1950015)))) (q (q (q (w 0xa3c179406b806a 0xc40e4869f05aa 0x664368802b040a 0x2460358021009a) (w 0x41c0cf828f0b99 0x6e204bc2e10332 0x26e14d809b0342 0x22043a687cd02f1)) (q (w 0x233c35587dd00ea 0x25c403809b0582 0x664368802b0122 0x6240e4806b040a) (w 0x13401881690042 0x334618828b00b6 0xb74042405b808e 0xea035c0210412))) (q (q (w 0x13401881e7006a 0x1d6010805b0142 0x8402d80a10075 0x1962042c031006a) (w 0x306459487b50fa2 0x15ac07a822302ce 0x1a7434b87650076 0x8fc3128bd10142)) (q (w 0x1bc14d829d17b6 0x16d411783350b72 0xac00f88cf051e 0x1b440408815013a) (w 0x1c0cc813116c6 0x1ac0188075010a 0x8402d80a1009a 0xcd4037816480eb)))))) (q (q (q (q (q (w 0x3ec467828f0b6a 0x274013802b003e 0xab45b181990da2 0x1d40ec80550302) (w 0x16c03580210062 0x183c5b1401f809a 0xae01083db0b3a 0x7c34d81c91405)) (q (w 0x8ba02ac031009a 0x79402a812905ae 0x8400f869b0056 0x7e018804d00b6) (w 0xae00f86991489 0x7c01580a103a5 0x3400f86a10042 0xccc10e8b86803f))) (q (q (w 0x3a416188868043 0x1c2c402402b9006 0xac403880d1156 0x176c29e840b0912) (w 0x168434786911016 0x7c038826706ae 0x26c2015c8110d3a 0x18843cf84f10126)) (q (w 0x21fc0168815100a 0x202c0ab874d0e8a 0xfcc2a283d1100e 0x28c431871704f2) (w 0x185c07e8007020a 0xac00f82450602 0x30c414588110a16 0x1dcc0be402b948a)))) (q (q (q (w 0x182c2f5889c805b 0x18e42dd87730063 0x1b3440688150ee2 0xb0c2d0802b0516) (w 0x20443ee801f0316 0x1a6452280471862 0x231a015c0cd148a 0x8ca026c67902fa)) (q (w 0x1f1c076816b06ce 0xbac40e88871192 0x156366840b04ce 0x1a6440a85bb0061) (w 0x13438240319022 0x1dcc01880551222 0xc640883030c72 0x7c04089650ee1))) (q (q (w 0x1a7c0188802809b 0x19ac618828b003e 0x13401e8663102e 0x1f7440b869b1022) (w 0xa2c6188663101a 0x11c00f802b0b42 0xc418082d08057 0xa2c40685cf0b42)) (q (w 0xc600f88110586 0x1a6440582111029 0x267c56b880708e6 0xc404080e90ee2) (w 0xa2c0ca869f1006 0x7c52287dd0d36 0x42015cc310056 0x8b416940119586))))) (q (q (q (q (w 0xc6145899301de 0x2c37a804b049d 0xa245fd810f0d6a 0x23241248605064e) (w 0x46459a892710ee 0xb0c2e780310162 0x2272018c01f0516 0x1d640188807030a)) (q (w 0x440882c30c72 0x201440a869f1006 0x7c3b8869b003e 0x1a640158c310fba) (w 0x1d64032889c8063 0x7c16186390516 0x30c434f88030fba 0x644038699102a))) (q (q (w 0x21bc000802b0062 0x204008828a8003 0x7c61880310002 0x252415740018056) (w 0x25941e580668023 0x1f1a00cc00912b2 0x15641f98545056e 0x1d6439e87f50906)) (q (w 0x60008a448057 0xe3a018c0e70519 0xaf415f817706ca 0xf6388874d02be) (w 0x1ec11b826f055d 0x42025c11d0df6 0xafc02786ef046e 0x4419280368023)))) (q (q (q (w 0x12c0af87590e36 0x2dbc076811d057e 0x24c01e8881038a 0x162008c03d113e) (w 0x43402786b90dde 0x23a44914037857e 0xecc03c403d96de 0x19c4b2404b81da)) (q (w 0x103c15c404d8012 0x60238000809f 0x202ac5d90485 0x102c0b04001801a) (w 0x16e106895680b3 0x203440581270f5d 0xb64024805480cb 0x265414a8135143e))) (q (q (w 0x15600086190c8e 0x7c2ce83c1036d 0xb6409a406b8002 0x296a029c59d00a6) (w 0x22dc12587b70126 0x1be44e863108b2 0x1c4438c878d112e 0x15402985d11176)) (q (w 0x7fc34c8c19003e 0x9202ac0011022 0x225c03780718002 0x22ec38887190f1a) (w 0x7c02a80150ba2 0x20440ff86991832 0x24c07040558002 0x227431888b70496))))))) (q (q (q (q (q (q (w 0x14c037c5d10586 0x7fc34c8c19003e 0x1540b480011022 0x1d400a806e80eb) (w 0x4408805502d2 0x7c0ff86991832 0x1bb43b881c680ab 0x6dc1d784d90e92)) (q (w 0x400f859d0fba 0x4cc318406f900e 0x7fc60c85d11016 0x2dbc32c883e80eb) (w 0x1d243a286ed0ef6 0x1a142dc83af09b2 0xb2c117823d11fa 0x16743ee806f0532))) (q (q (w 0x201c59487b500ea 0x3064000801f00aa 0x14a02ac1ff0d32 0x1a6c02a4053802a) (w 0x1be275895c80ab 0x1d61618771124d 0x6a02ac69d00a9 0x20b441487b10f0e)) (q (w 0x204459480748037 0x24b4110868080eb 0x1ba41338289060a 0x24c5b788c910ee) (w 0x7c16185a50002 0x6c03a88051022 0x2ca440387dd003e 0x1a840ff800100a6)))) (q (q (q (w 0x1d400d40798c9a 0x226200dc1ff100e 0x3ac1d4822f0b8a 0x1d62ce82cf0f1e) (w 0x1bb436f800f0f65 0x1d2404580930e36 0x1d424484d7014e 0x30643da801b1006)) (q (w 0x15400f81ff00f2 0x14c59488070fba 0x1f6c493400f8002 0x201400dc01f0126) (w 0x31a03cc7dd1006 0x1584043868b039a 0x7645f980fb0312 0x1ee00080610b3a))) (q (q (w 0x306403d86a700f1 0x14c594800f0d46 0x945b3400f8002 0x1ee0008079902e) (w 0x19400f408580aa 0x201c40287dd00cb 0x8a007c00f010a 0x2204388881700ee)) (q (w 0x1e4593402396de 0x2014000801f0046 0x1f74007880300aa 0x8c35186048047) (w 0x3e023800f1006 0x8e00080b30035 0x8a02ac0250075 0x201434c8c190d36))))) (q (q (q (q (w 0x306434d801a8047 0x8c59488050d32 0x202200dc80303fe 0x202c01285eb0072) (w 0x2044161880f102e 0x8e00f80930002 0x202428083930a91 0x1ebc01288150022)) (q (w 0x3064405880f102e 0x7c00080230d42 0x7fc00788050b4a 0x5da011c01b1006) (w 0x23243a6832904d6 0x71c0088881124e 0x1dc440287af1016 0x8c5948817101e))) (q (q (w 0x7c00785a50036 0x152008c80303fe 0x8e007801b8002 0x8c4028065100d) (w 0x232008c7dd0022 0x3e0068011001e 0x4632b86550321 0x83c27384eb0211)) (q (w 0x4440a40238792 0x46000862d0c66 0x2c15580811279 0x8fc13982670bb2) (w 0x8642ef4039803e 0x1a3c011800b081e 0x742528039048e 0x204450280110f56)))) (q (q (q (w 0x42e786990186 0x18a403789fc8023 0x992011c00104a2 0x83c38e81af0352) (w 0x741dd87f90086 0x2bac5b88225045e 0x8c3ef804f0596 0x225c1a18011030e)) (q (w 0x1c6444f88851016 0xb0c5f887110e2a 0x30440885cf1006 0x1a6419b8c19003e) (w 0x113a008c001001e 0xeb200ec44d106a 0x99c5a6898501ae 0x119400e80810556))) (q (q (w 0x14143ff4023803e 0x227c0118497140a 0x200c16188bb0e22 0x204434c8c190022) (w 0x46000800f003e 0xef452f816d036d 0x25d439582cb16e2 0x8e000801f0b3a)) (q (w 0x180c38a88850051 0x8bc1e580728053 0xa6402782cb044a 0x8e000859d0046) (w 0x200c34c8c190051 0x440078023003e 0x2052008c01b0d36 0x1ebc408880b0616)))))) (q (q (q (q (q (w 0x200c00dc001003e 0x1a7400886991652 0x1a740ff40118d36 0x167407240118022) (w 0x114c5a287968053 0x10e30c89f08073 0x7c27980030129 0x2d2c3d78ae108a6)) (q (w 0x10c5948803100e 0x102c00482750016 0x2f443ee800f0002 0x4450140558022) (w 0x9d4572405580aa 0x42ce840b0032 0x3c0088bd10012 0x7c060847e8033))) (q (q (w 0x18400d40658002 0x1cac2c9401b8002 0x400f8225036e 0x1a140c386ea80c3) (w 0x1c1e589ad108e 0x6c1678a8500c2 0x4007859d009e 0x640328b2908fe)) (q (w 0x200c00780550022 0x66021800a800f 0x204200dc01100f5 0x26dc54f880b0e5e) (w 0x205438687970106 0x102c13a87af101a 0x3c60c8aff100e 0x44501801f0002)))) (q (q (q (w 0x15400d8b29000e 0x1f740088bd11006 0x1a7c003c00d008e 0x2044602880a801f) (w 0x1aac59487b5100a 0x1a943ee86a900a6 0x460038001003e 0x1ea00dc6a5000d)) (q (w 0x1a44054043801e 0x1dc440287af101a 0x7c02188070fba 0x4600386ab0022) (w 0x46008800f17a1 0x211c4a083e7089d 0x26b411283cb0e02 0x1674014801305ca))) (q (q (w 0x1aa434f801f0182 0x1a7c5e880010d4a 0x102c02c80188087 0x202a00cc0010012) (w 0x1aac4038b290106 0x2f443338809004a 0x20543ee80110002 0x1c00788170036)) (q (w 0x3e12c8282800f 0x1e023800d000d 0x12dc00a82950449 0x46000859d0c32) (w 0x2a00dc38d1081 0x29c44c8404f852a 0x430c8295000e 0x1d6433f814280a7))))) (q (q (q (q (w 0x1565c085830272 0x1e34025c04b0389 0x1663ac874d0dda 0xaa030c269110d) (w 0x1dc440b82c30c72 0x200c4058811100a 0xae34c801f0fba 0x12040b28c350445)) (q (w 0x23f452f890b04be 0x8bc39f8701047a 0x273c14c800b00fe 0x5d408d829f0596) (w 0x7c2ce80110362 0x1ab401880070002 0x22842b38a0c8063 0x1c000861900a6))) (q (q (w 0xb0c2f5873480cb 0x2044402880d0ee2 0x1a6401880b102a 0x1ab40188065100e) (w 0x12d2015c01f0056 0xada018c559118a 0x205c01887c70006 0x7c401880b1022)) (q (w 0x2400589ef08a6 0xac205800104ea 0x22ac22980ca8063 0x202c40a8811101a) (w 0x8c00589ef1006 0x6413a80310d32 0x7c015840b0012 0x122403a40198002)))) (q (q (q (w 0x13c402a402b814e 0x401587dc8063 0xc9c01b402b900e 0x1d6401886c516ca) (w 0xae201bcac11372 0x34c1d640558822 0x2c03a803f0936 0x114c22d879700aa)) (q (w 0xac0908123006e 0x20143b888ef102e 0x201c401880b102a 0x440ba829f149e) (w 0x7c2d287dd0b3a 0x1a8434d80070002 0x24c00d402b8032 0xaec40e88790c5e))) (q (q (w 0x192c11585cb0c2a 0x28343e38b050a3a 0x5a40c48267045a 0x2b405584eb1142) (w 0x27b431589950a12 0x186406c800b025e 0x1a8434d80070002 0x18200dc01f052e)) (q (w 0xd9435d86bd057a 0xc40bd832b064e 0xf4090812300b2 0x20144068771102e) (w 0x201c401880b102a 0x1a6c29385cf0036 0x64350802b003e 0x8b4582401b8fba))))))))) (q (q (q (q (q (q (w 0x187c24d84bd0bbe 0x27bc23684670c1a 0x102c00482750016 0x6600080190036) (w 0x6e00c810b1011 0x10b2015c0191405 0x1ac00583ad0432 0x167400a82d90fbe)) (q (w 0x2e5402b40158002 0x20243b888ef0bd6 0x6400f880b100a 0x8c33c88030fba) (w 0x280c408801b002a 0x2d9403e40158032 0x8e16188050bd6 0x18e4493802d10ed))) (q (q (w 0x152c0a5402d8586 0x2c3e38ab102de 0x17c02881370932 0x1d7a018c0070002) (w 0x24140ac80378522 0x14bc0b88227075e 0x114c0e1806d089e 0xa9400b832b064e)) (q (w 0xc440388ef09ba 0x23c4cf808b111a 0x173c000802d0102 0x202c00f82c30cf2) (w 0x492016c8150b76 0x5cc0b885a9046a 0x7c31c881d0ec6 0x72018c007027e)))) (q (q (q (w 0x99c0188081037a 0x14241098599169a 0x400f84cf01a2 0x7608c880d000e) (w 0x1e0c56785470961 0xebc01b40318eb2 0x2d5c2278159044e 0x18e459980810116)) (q (w 0x118422f80310e36 0xa94195832708a6 0x23bc090812309ba 0x8c016801d100e) (w 0x202440688150b76 0x440182c31016 0x5400f80190b9e 0x280c3ee86790036))) (q (q (w 0xac34d80191022 0x5200cc6a3002b 0x8a4579401b8d3a 0x221c1188267150e) (w 0x1f1c161836b1222 0x205c03b88110ee2 0x167435380291006 0x6400a8001003e)) (q (w 0x126c17440198036 0x1864087804e803b 0x1c00081d10a1e 0x1cf4440804a8047) (w 0x12d443b86390e22 0x1f1c0ad836b0586 0x1dc4068771100a 0xa6293801f102e))))) (q (q (q (q (w 0x9d400e84651459 0x201c014840b0012 0x6c00c88030046 0x300400a85cf0002) (w 0x5602387dd002a 0x2bc40c2401983a6 0x6e40882c30ee2 0x76560898f0071)) (q (w 0xc321818f1065 0xd5c49b89f708a6 0x24b45998081133e 0x1d643a9871b0c72) (w 0xb0c171800b003a 0x201c00d80091022 0x7c40a8001004a 0x54000802511de))) (q (q (w 0xec00c880b1006 0x1a6c00a8bd1002a 0xc00a8bd08007 0x6434d80688007) (w 0x94403801f0006 0x314599401b8002 0x70a00ec01f00c6 0x5e00e8169002e)) (q (w 0x37c07182150bd9 0x64c08982530452 0x76003803f003e 0x147c4df828d022d) (w 0x8e00380010936 0x10041d6864315d5 0xcc1df802312c2 0x7ec00e80170232)))) (q (q (q (w 0x114c3cb8a9f007e 0x13741528acd0646 0x167c003801f0b76 0x201c40688151016) (w 0xb8c16b802511de 0x240008041044a 0x200c00a800310de 0x545e8801b0032)) (q (w 0xc00a803a8007 0x2f4434e80470fba 0x1a7c001c00d002a 0x26457680e2802b) (w 0x8740b283330736 0x435481b1000e 0x201200bc003003e 0x9dc1f981690e66))) (q (q (w 0xc6419987250e42 0x6c43ee800702ca 0x1c0400b80890d52 0xc000859d0e7e) (w 0x126c1894019803e 0x58c05f862d15d6 0x1c0008217073a 0x77c0bf401b8006)) (q (w 0x59400c87250b7e 0x1c0400b87650036 0x2c0ba81b10e7e 0x4c00886a5053e) (w 0x54003801f0b3a 0x4600080030d52 0x8ba009c6a50005 0xc000819705b6)))))) (q (q (q (q (w 0x6600a8bd0802f 0x8ec26240118022 0x1c941bb80450042 0x65c16d800f002e) (w 0x874000813d0016 0x2832007c0070006 0x190401f88a10222 0x36414a800b00a6)) (q (w 0x87400880010c32 0xa0200bc0070006 0x6e00082510092 0x9940b283eb0b91) (w 0x1c00f81e3004e 0x7415889b4803b 0xfc392822f05ce 0x1c001821d000a))) (q (q (w 0x1400d800e800b 0xc000827705b6 0x2034477820a801f 0xc8c4028811102a) (w 0x1c10e82b31016 0x1dc440e401b8006 0xb741d082670576 0x439280050342)) (q (w 0xc003821d003e 0x3c0b4801b006a 0x1f740088013002e 0x6402380030d52) (w 0x23bc1d9832c800b 0x2244028811101a 0x1c4403880b0026 0x3e008801f000a)))) (q (q (q (w 0x77c11782bb0569 0xb7c0bf805d030e 0x16fc3d2879d09e2 0x202c00780a90c6e) (w 0x1c0008071100e 0x7c0028089002a 0xc35480030026 0x5450140058032)) (q (w 0x160068005001f 0x22ba006c0030086 0x256424d802f10a6 0x2d2c01f809f117a) (w 0x420582750016 0x240038003043a 0x2e0078019000a 0x894026806703b9))) (q (q (w 0x2c000801f016a 0x1052004c0050012 0x1612008c80b002a 0x2d2c22980110dc2) (w 0x3440580130012 0x640058005003e 0x102c4f34009801e 0x416f81890032)) (q (w 0xc0048005002a 0xc3548047001e 0x16c13682708003 0x1421e8001041a) (w 0xc3558003000e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h61 h91 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2573637 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4034 u27 27) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,Z797,Z1880,Z2859⟩,⟨Z300,Z1069,Z2058,(R u61 Z3185 61)⟩,⟨(R u65 Z449 65),(R (R Z1285 u81 81) u91 91),Z2242,Z3536⟩,⟨Z650,Z1538,(R (R Z2456 u47 47) u64 64),Z3863⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,Z826,(R u34 Z1916 34),(R u61 Z2929 61)⟩,⟨Z334,(R u82 Z1120 82),Z2102,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z525,(R u82 Z1334 82),Z2272,Z3633⟩,⟨Z679,(R Z1653 u95 95),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3909⟩⟩,⟨⟨⟨Z175,Z4113,Z175,Z175⟩,(R (R Z964 u81 81) u91 91),(R (R Z1982 u47 47) u55 55),Z2995⟩,⟨Z377,Z1190,(R u98 Z2154 98),Z3335⟩,⟨Z573,(R u61 Z1457 61),(R Z2327 u125 125),Z3706⟩,⟨Z724,Z1780,(R Z2671 u50 50),Z3938⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4156,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1011 82),Z2028,(R u128 Z3114 128)⟩,⟨Z403,Z1218,Z2211,Z3439⟩,⟨Z614,Z1510,Z2359,Z3787⟩,⟨Z781,(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4040 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,Z807,Z1887,(R (R Z2883 u55 55) u64 64)⟩,⟨Z310,(R u18 Z1081 18),Z2064,(R u128 Z3215 128)⟩,⟨Z471,(R u18 Z1305 18),Z2253,Z3543⟩,⟨Z654,Z1606,(R Z2461 u64 64),Z3869⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4067,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z906 82),(R u98 Z1932 98),Z2958⟩,⟨Z341,(R (R Z1151 u31 31) u55 55),(R Z2112 u97 97),(R u128 (R u127 Z3299 127) 128)⟩,⟨Z542,Z1411,Z2281,Z3641⟩,⟨Z703,(R u98 Z1736 98),(R (R Z2616 u55 55) u59 59),Z3917⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4124,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z972 18),(R (R Z2005 u111 111) u119 119),(R Z3015 u114 114)⟩,⟨Z383,Z1197,(R u98 Z2161 98),Z3352⟩,⟨Z590,Z1481,Z2332,Z3724⟩,⟨(R (R Z750 u31 31) u47 47),Z1790,(R Z2694 u114 114),Z3945⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4163,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1026,Z2041,(R u63 (R u61 Z3128 61) 63)⟩,⟨(R u1 Z411 1),Z1227,(R (R Z2222 u111 111) u123 123),Z3464⟩,⟨Z618,Z1515,Z2364,Z3826⟩,⟨Z785,(R u98 Z1838 98),Z2757,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z4046 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,Z811,Z1898,Z2901⟩,⟨Z318,(R u18 Z1094 18),Z2077,(R u128 Z3219 128)⟩,⟨Z497,(R u82 Z1319 82),Z2257,Z3614⟩,⟨Z659,(R (R Z1630 u31 31) u64 64),(R u128 Z2478 128),Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4074,(R u65 Z130 65),(R u65 Z130 65)⟩,Z917,(R u98 Z1942 98),(R (R Z2964 u123 123) u125 125)⟩,⟨Z345,Z1167,(R u34 Z2126 34),Z3318⟩,⟨Z551,Z1432,(R u61 Z2296 61),Z3670⟩,⟨Z714,Z1751,(R (R Z2642 u119 119) u123 123),Z3925⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4131,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z986 18),(R (R Z2010 u111 111) u119 119),Z3091⟩,⟨Z391,Z1210,Z2179,Z3395⟩,⟨Z599,(R (R Z1497 u95 95) u125 125),Z2341,Z3760⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1795 u97 97),(R u61 Z2705 61),Z3952⟩⟩,⟨⟨Z262,(R Z1048 u17 17),Z2045,(R u63 (R u61 Z3138 61) 63)⟩,⟨Z429,Z1233,Z2229,Z3491⟩,⟨Z631,Z1528,Z2369,Z3831⟩,⟨Z789,Z1850,(R Z2778 u50 50),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4050,(R u1 Z102 1),(R u1 Z102 1)⟩,Z817,Z1905,(R u61 Z2917 61)⟩,⟨Z330,(R u82 Z1109 82),Z2094,(R u128 (R u127 Z3291 127) 128)⟩,⟨Z512,(R u82 Z1328 82),Z2265,Z3618⟩,⟨Z665,(R u128 Z1648 128),Z2488,Z3902⟩⟩,⟨⟨⟨Z159,Z4105,Z159,Z159⟩,Z949,(R u98 Z1949 98),Z2978⟩,⟨Z349,(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),Z3325⟩,⟨(R Z562 u91 91),(R Z1444 u91 91),Z2320,Z3684⟩,⟨Z719,(R Z1770 u33 33),Z2647,Z3931⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4137,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1000 82),Z2019,(R (R Z3096 u59 59) u64 64)⟩,⟨Z399,Z1214,(R (R Z2195 u47 47) u59 59),Z3412⟩,⟨Z607,Z1501,Z2345,Z3764⟩,⟨Z777,(R u34 Z1813 34),Z2745,Z3960⟩⟩,⟨⟨Z288,Z1058,Z2053,Z3177⟩,⟨(R u65 Z441 65),Z1268,Z2236,Z3498⟩,⟨Z645,Z1533,Z2375,Z3854⟩,⟨Z793,Z1866,Z2787,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z4035 u27 27) u91 91),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z804,Z1881,Z2878⟩,⟨Z302,(R Z1070 u81 81),Z2061,(R u61 Z3186 61)⟩,⟨(R u65 Z450 65),Z1288,Z2243,Z3539⟩,⟨Z651,Z1540,(R (R Z2458 u47 47) u64 64),Z3864⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4061,(R u65 Z117 65),(R u65 Z117 65)⟩,Z827,(R u34 Z1917 34),Z2946⟩,⟨Z335,(R u82 Z1121 82),Z2103,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z530,Z1394,Z2274,Z3635⟩,⟨Z680,(R u34 Z1723 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3913⟩⟩,⟨⟨⟨Z177,Z4115,Z177,Z177⟩,(R (R Z965 u81 81) u91 91),(R (R Z1983 u47 47) u55 55),Z2997⟩,⟨Z378,Z1191,(R u98 Z2157 98),Z3337⟩,⟨Z574,(R u61 Z1467 61),(R (R Z2328 u111 111) u125 125),Z3708⟩,⟨(R (R Z747 u31 31) u47 47),Z1781,Z2679,Z3939⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4157,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1012 82),Z2031,(R u63 (R u61 Z3125 61) 63)⟩,⟨Z404,Z1222,(R (R Z2217 u111 111) u123 123),Z3445⟩,⟨Z615,Z1512,Z2361,Z3792⟩,⟨Z782,(R u98 Z1829 98),Z2753,Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4041 u27 27) u91 91),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z808,Z1892,(R (R Z2884 u55 55) u64 64)⟩,⟨Z314,(R u18 Z1083 18),Z2065,(R u128 Z3216 128)⟩,⟨Z472,(R u18 Z1308 18),Z2254,Z3564⟩,⟨Z656,Z1617,(R u128 Z2473 128),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4069,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z907 82),(R u98 Z1936 98),(R (R Z2959 u123 123) u125 125)⟩,⟨Z342,(R (R Z1153 u31 31) u55 55),(R Z2114 u97 97),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z543,Z1412,(R u61 Z2282 61),Z3642⟩,⟨Z704,(R u98 Z1739 98),Z2623,Z3919⟩⟩,⟨⟨⟨Z194,Z4127,Z194,Z194⟩,(R u18 Z973 18),(R Z2006 u111 111),(R Z3017 u114 114)⟩,⟨Z385,Z1199,(R u98 Z2163 98),Z3357⟩,⟨Z593,Z1490,Z2333,Z3756⟩,⟨Z751,Z1791,(R Z2697 u114 114),Z3946⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4164,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1027,Z2042,(R u63 (R u61 Z3135 61) 63)⟩,⟨(R u1 Z415 1),Z1228,Z2223,Z3465⟩,⟨Z620,Z1516,Z2365,Z3828⟩,⟨Z786,(R u98 Z1839 98),Z2767,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4047 u27 27) u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,Z812,(R Z1900 u97 97),(R u128 Z2905 128)⟩,⟨Z320,(R u82 Z1103 82),(R Z2089 u33 33),Z3222⟩,⟨Z498,(R u82 Z1322 82),Z2258,Z3615⟩,⟨Z660,(R (R Z1631 u31 31) u64 64),(R u128 Z2480 128),Z3897⟩⟩,⟨⟨⟨Z139,Z4075,Z139,Z139⟩,Z924,(R u98 Z1943 98),Z2965⟩,⟨Z346,(R (R Z1177 u95 95) u119 119),(R u34 Z2128 34),Z3319⟩,⟨Z556,Z1437,Z2307,Z3672⟩,⟨Z715,Z1763,(R Z2644 u123 123),Z3928⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4132,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z997 82),Z2011,(R (R Z3092 u59 59) u64 64)⟩,⟨Z392,Z1211,(R (R Z2191 u47 47) u59 59),Z3397⟩,⟨Z601,(R Z1498 u125 125),Z2342,Z3761⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1796 u97 97),(R u61 Z2708 61),Z3956⟩⟩,⟨⟨(R Z272 u2 2),Z1051,Z2046,(R u63 (R u61 Z3139 61) 63)⟩,⟨(R u65 Z434 65),Z1234,Z2230,Z3493⟩,⟨Z633,Z1529,Z2370,Z3832⟩,⟨Z790,Z1852,Z2781,(R (R Z4017 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4055,(R u1 Z103 1),(R u1 Z103 1)⟩,Z818,(R u34 Z1906 34),(R u61 Z2918 61)⟩,⟨Z331,(R u82 Z1113 82),Z2096,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z513,(R u82 Z1329 82),Z2267,Z3619⟩,⟨Z666,(R u128 Z1650 128),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3903⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4108,(R Z164 u2 2),(R Z164 u2 2)⟩,Z950,(R u98 Z1950 98),(R Z2987 u50 50)⟩,⟨Z350,Z1182,(R u98 Z2148 98),Z3327⟩,⟨(R Z563 u91 91),(R Z1445 u91 91),(R (R Z2323 u111 111) u125 125),Z3686⟩,⟨Z720,Z1777,Z2652,Z3934⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4139,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1007 82),Z2020,(R Z3097 u64 64)⟩,⟨Z400,Z1215,(R (R Z2196 u47 47) u59 59),Z3417⟩,⟨Z609,Z1502,Z2356,Z3769⟩,⟨Z778,(R u34 Z1814 34),(R (R Z2747 u119 119) u125 125),Z3963⟩⟩,⟨⟨Z293,Z1063,Z2054,(R u61 Z3182 61)⟩,⟨(R u65 Z443 65),Z1271,Z2239,Z3506⟩,⟨Z646,Z1534,Z2377,Z3858⟩,⟨Z794,Z1867,Z2788,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4038 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,Z805,Z1882,(R (R Z2880 u55 55) u64 64)⟩,⟨Z308,(R Z1072 u81 81),Z2062,(R u61 Z3187 61)⟩,⟨(R u65 Z452 65),(R u18 Z1299 18),Z2250,Z3540⟩,⟨Z652,Z1548,(R (R Z2459 u47 47) u64 64),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4063,(R u65 Z118 65),(R u65 Z118 65)⟩,Z829,(R u34 Z1922 34),Z2947⟩,⟨Z336,Z1126,Z2106,(R u128 (R u127 Z3297 127) 128)⟩,⟨(R Z536 u27 27),Z1406,Z2275,Z3637⟩,⟨Z701,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2594,Z3914⟩⟩,⟨⟨⟨Z184,Z4119,Z184,Z184⟩,(R (R Z967 u81 81) u91 91),(R (R Z1984 u47 47) u55 55),Z2998⟩,⟨Z380,Z1192,(R u98 Z2158 98),Z3339⟩,⟨Z586,Z1478,Z2329,Z3716⟩,⟨(R (R Z748 u31 31) u47 47),Z1782,Z2680,Z3940⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4160,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1021,Z2039,(R u63 (R u61 Z3126 61) 63)⟩,⟨Z405,Z1224,(R (R Z2219 u111 111) u123 123),Z3460⟩,⟨Z616,Z1513,Z2362,Z3800⟩,⟨Z783,(R u98 Z1836 98),Z2755,Z3971⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4044 u27 27) u91 91),Z88,Z88⟩,Z809,Z1893,(R u128 Z2899 128)⟩,⟨Z315,(R u18 Z1087 18),Z2068,(R u128 Z3217 128)⟩,⟨(R Z484 u2 2),Z1311,Z2255,Z3602⟩,⟨Z657,(R (R Z1628 u31 31) u64 64),(R u128 Z2475 128),Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z910 82),(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125)⟩,⟨Z343,(R (R Z1154 u31 31) u55 55),(R Z2115 u97 97),(R u128 Z3316 128)⟩,⟨Z545,Z1413,(R u61 Z2284 61),Z3651⟩,⟨Z705,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2636,Z3922⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4128,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z982 18),(R (R Z2008 u111 111) u119 119),Z3071⟩,⟨Z386,Z1200,Z2166,Z3378⟩,⟨Z594,(R (R Z1495 u95 95) u125 125),Z2337,Z3758⟩,⟨Z761,Z1792,(R Z2699 u114 114),Z3949⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4167,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1038,Z2043,(R u63 (R u61 Z3136 61) 63)⟩,⟨(R u1 Z417 1),Z1230,Z2224,Z3467⟩,⟨Z621,Z1525,Z2367,Z3829⟩,⟨Z787,(R u98 Z1840 98),Z2768,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4048 u27 27) u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,Z814,(R Z1901 u97 97),(R Z2908 u119 119)⟩,⟨Z328,(R u82 Z1107 82),Z2091,Z3223⟩,⟨Z501,(R u82 Z1323 82),Z2259,Z3616⟩,⟨Z663,(R Z1632 u64 64),(R u128 Z2481 128),Z3900⟩⟩,⟨⟨⟨Z146,Z4077,Z146,Z146⟩,Z936,(R u98 Z1944 98),Z2966⟩,⟨Z347,(R (R Z1179 u95 95) u119 119),(R u34 Z2134 34),Z3321⟩,⟨(R Z559 u91 91),(R Z1442 u91 91),Z2309,Z3680⟩,⟨Z716,Z1764,(R (R Z2645 u119 119) u123 123),Z3929⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4135,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z998 82),Z2013,(R (R Z3093 u59 59) u64 64)⟩,⟨Z395,Z1212,(R Z2192 u47 47),Z3399⟩,⟨Z605,(R (R Z1499 u95 95) u125 125),Z2343,Z3762⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1803 34),(R u61 Z2709 61),Z3957⟩⟩,⟨⟨Z275,Z1053,Z2047,(R u63 (R u61 Z3140 61) 63)⟩,⟨(R u65 Z437 65),Z1235,Z2233,Z3495⟩,⟨Z634,Z1530,Z2371,Z3847⟩,⟨Z791,Z1854,Z2782,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4056,(R u1 Z104 1),(R u1 Z104 1)⟩,Z820,(R u34 Z1910 34),(R u61 Z2919 61)⟩,⟨Z332,(R u82 Z1115 82),Z2097,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z517,(R u82 Z1331 82),Z2269,Z3620⟩,⟨Z669,(R u128 Z1651 128),Z2525,Z3906⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4110,(R Z165 u2 2),(R Z165 u2 2)⟩,Z953,Z1958,(R Z2990 u50 50)⟩,⟨Z351,Z1184,(R u98 Z2151 98),Z3328⟩,⟨(R Z564 u91 91),Z1447,(R (R Z2325 u111 111) u125 125),Z3688⟩,⟨Z721,Z1778,Z2664,Z3935⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4140,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1008 82),Z2021,(R u128 Z3109 128)⟩,⟨Z401,Z1216,Z2198,Z3424⟩,⟨Z612,Z1503,Z2357,Z3774⟩,⟨Z779,(R u98 Z1826 98),(R (R Z2748 u119 119) u125 125),(R (R Z3964 u27 27) u91 91)⟩⟩,⟨⟨(R Z296 u66 66),Z1064,Z2055,(R u61 Z3183 61)⟩,⟨(R u65 Z446 65),Z1280,Z2240,Z3517⟩,⟨Z647,Z1535,Z2381,Z3860⟩,⟨Z795,Z1868,(R Z2802 u114 114),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4039 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,Z806,Z1886,(R (R Z2881 u55 55) u64 64)⟩,⟨Z309,(R Z1074 u81 81),Z2063,(R u128 Z3214 128)⟩,⟨Z460,(R u18 Z1303 18),Z2252,Z3542⟩,⟨Z653,Z1552,(R (R Z2460 u47 47) u64 64),Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1929,Z2948⟩,⟨Z340,Z1129,Z2109,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z539,Z1407,Z2276,Z3639⟩,⟨Z702,(R u98 Z1735 98),(R (R Z2615 u55 55) u59 59),Z3916⟩⟩,⟨⟨⟨Z185,Z4122,Z185,Z185⟩,(R (R Z969 u81 81) u91 91),Z1997,Z3001⟩,⟨Z382,Z1196,(R u98 Z2160 98),Z3341⟩,⟨Z588,Z1479,Z2330,Z3719⟩,⟨(R (R Z749 u31 31) u47 47),Z1789,Z2682,(R (R Z3944 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4161,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1023,Z2040,(R u63 (R u61 Z3127 61) 63)⟩,⟨Z406,Z1225,(R (R Z2221 u111 111) u123 123),Z3463⟩,⟨Z617,Z1514,Z2363,Z3813⟩,⟨Z784,(R u98 Z1837 98),Z2756,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4045 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,Z810,Z1894,(R u128 Z2900 128)⟩,⟨Z317,(R u18 Z1089 18),Z2076,(R u128 Z3218 128)⟩,⟨Z486,(R u82 Z1316 82),Z2256,Z3613⟩,⟨Z658,(R (R Z1629 u31 31) u64 64),(R u128 Z2477 128),Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4073,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125)⟩,⟨Z344,(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),Z3317⟩,⟨Z547,Z1414,(R u61 Z2286 61),Z3661⟩,⟨Z706,Z1746,(R (R Z2641 u119 119) u123 123),(R (R Z3923 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4129,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z985 18),(R (R Z2009 u111 111) u119 119),Z3085⟩,⟨Z389,Z1202,Z2170,Z3380⟩,⟨Z595,(R (R Z1496 u95 95) u125 125),Z2339,Z3759⟩,⟨(R Z772 u111 111),(R Z1794 u97 97),Z2700,Z3951⟩⟩,⟨⟨Z251,Z1039,Z2044,(R u63 (R u61 Z3137 61) 63)⟩,⟨(R u1 Z421 1),Z1232,Z2228,Z3488⟩,⟨Z622,Z1527,Z2368,Z3830⟩,⟨Z788,(R u98 Z1841 98),Z2773,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4049 u27 27) u91 91),(R u1 Z101 1),(R u1 Z101 1)⟩,Z815,(R Z1903 u97 97),Z2912⟩,⟨Z329,(R u82 Z1108 82),Z2093,(R Z3228 u125 125)⟩,⟨(R Z510 u66 66),(R u82 Z1325 82),Z2262,Z3617⟩,⟨Z664,(R u128 Z1645 128),(R Z2483 u111 111),(R (R Z3901 u27 27) u91 91)⟩⟩,⟨⟨⟨Z158,Z4078,Z158,Z158⟩,(R (R Z941 u17 17) u27 27),(R u98 Z1948 98),Z2977⟩,⟨Z348,(R (R Z1180 u95 95) u119 119),Z2140,Z3324⟩,⟨(R Z561 u91 91),(R Z1443 u91 91),Z2311,Z3683⟩,⟨Z718,(R Z1769 u33 33),(R (R Z2646 u119 119) u123 123),Z3930⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4136,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z999 82),Z2016,(R (R Z3094 u59 59) u64 64)⟩,⟨Z398,Z1213,(R (R Z2193 u47 47) u59 59),Z3403⟩,⟨Z606,Z1500,Z2344,Z3763⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1811 34),Z2736,Z3959⟩⟩,⟨⟨Z287,Z1057,Z2052,(R u61 Z3149 61)⟩,⟨(R u65 Z440 65),Z1241,Z2235,Z3496⟩,⟨Z643,Z1532,Z2374,Z3848⟩,⟨Z792,Z1861,Z2783,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4059,(R u65 Z115 65),(R u65 Z115 65)⟩,Z821,(R u34 Z1912 34),Z2920⟩,⟨Z333,(R u82 Z1119 82),Z2100,(R u128 (R u127 Z3294 127) 128)⟩,⟨Z519,(R u82 Z1332 82),Z2270,Z3632⟩,⟨Z671,(R u128 Z1652 128),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3908⟩⟩,⟨⟨⟨Z172,Z4112,Z172,Z172⟩,Z962,(R (R Z1979 u47 47) u55 55),Z2992⟩,⟨Z353,Z1187,(R u98 Z2152 98),Z3333⟩,⟨Z565,(R u61 Z1456 61),(R (R Z2326 u111 111) u125 125),Z3697⟩,⟨Z723,Z1779,Z2665,Z3936⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4154,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1009 82),Z2025,(R u128 Z3110 128)⟩,⟨Z402,Z1217,Z2200,Z3434⟩,⟨Z613,Z1504,Z2358,Z3784⟩,⟨Z780,(R u98 Z1827 98),(R (R Z2750 u119 119) u125 125),Z3965⟩⟩,⟨⟨(R Z298 u66 66),Z1065,Z2056,(R u61 Z3184 61)⟩,⟨(R u65 Z447 65),(R (R Z1282 u81 81) u91 91),Z2241,Z3525⟩,⟨Z648,Z1536,Z2435,Z3861⟩,⟨Z796,(R Z1877 u33 33),(R Z2805 u114 114),Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
