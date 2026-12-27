import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s2577733 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 68723839311925) (lf 2072701) (lf 126456722931776)) (node (lf 1288081172622204954) (lf 53331750412305) (lf 3408175) (lf 1288081172622204954)) (node (lf 58827026571307) (lf 65427989127239) (lf 3211625) (lf 58827026571307)) (node (lf 32439284424723) (lf 62129454063665) (lf 123155503644696) (lf 32439284424723))) (node (node (lf 43433863553039) (lf 1581243) (lf 1056879) (lf 123159127523406)) (node (lf 53330676293663) (lf 1843353) (lf 3473723) (lf 53330676293663)) (node (lf 4094042157) (lf 62129454243913) (lf 3359091) (lf 4094042157)) (node (lf 9002857885867424759956) (lf 111830139851395719213367378) (lf 131951865233436) (lf 9002857885867424759956))) (node (node (lf 5570453523) (lf 11806492703664571285536) (lf 8657969217) (lf 131956428636256)) (node (lf 123708011454621) (lf 53332555817045) (lf 3342661) (lf 123708011454621)) (node (lf 25841409253391) (lf 15839617194) (lf 3391869) (lf 25841409253391)) (node (lf 66524279136281) (lf 136905641320629) (lf 1425454) (lf 66524279136281))) (node (node (lf 50029859659787) (lf 7315628109) (lf 3408159) (lf 138555109113976)) (node (lf 127005875364007) (lf 6510338127) (lf 3318163) (lf 127005875364007)) (node (lf 62126769446957) (lf 7584211047) (lf 105562780467216) (lf 62126769446957)) (node (lf 11585104750433446215706) (lf 113643749955258445950943288) (lf 138550679928886) (lf 11585104750433446215706)))) (node (node (node (lf 1812062219) (lf 95509714830349899516968988) (lf 114852675792889672658288700) (lf 136352327729216)) (node (lf 10805829787) (lf 53331750363153) (lf 3522863) (lf 10805829787)) (node (lf 10994520702001000833034) (lf 108203214782563847118798918) (lf 3391851) (lf 10994520702001000833034)) (node (lf 11289668611578937106450) (lf 111225898279995991730552880) (lf 136349643374616) (lf 11289668611578937106450))) (node (node (lf 25840603750407) (lf 1532087) (lf 974959) (lf 133054732320846)) (node (lf 53328528777233) (lf 1794139) (lf 3350935) (lf 53328528777233)) (node (lf 12684992683) (lf 13282196222757367775272) (lf 3309941) (lf 12684992683)) (node (lf 11437512781245968695334) (lf 1999091) (lf 102265185058846) (lf 11437512781245968695334))) (node (node (lf 1499295) (lf 178126521466952) (lf 3195139) (lf 128658296356966)) (node (lf 1417385) (lf 51133398229021) (lf 3457359) (lf 1417385)) (node (lf 11142328842871013425166) (lf 62129722712109) (lf 3359103) (lf 11142328842871013425166)) (node (lf 66524816023593) (lf 138555110105268) (lf 136351119769646) (lf 66524816023593))) (node (node (lf 85232590831888008332066826) (lf 100949364644900102929465358) (lf 3522847) (lf 85232590831888008332066826)) (node (lf 3825541159) (lf 6375989279) (lf 3473761) (lf 3825541159)) (node (lf 132503030849709) (lf 7449960527) (lf 126453501706256) (lf 132503030849709)) (node (lf 102816351084699) (lf 136905641238713) (lf 119859250413626) (lf 102816351084699)))) (node (node (node (lf 5033385995) (lf 139100906021045) (lf 139104664395965) (lf 1835104)) (node (lf 18144022470673) (lf 132505178595473) (lf 3309875) (lf 18144022470673)) (node (lf 129205167038635) (lf 1900775) (lf 3244397) (lf 129205167038635)) (node (lf 133053390700723) (lf 132506990739632) (lf 102265050841116) (lf 133053390700723))) (node (node (lf 113810124972175) (lf 1499295) (lf 8658067577) (lf 126458467762266)) (node (lf 53330676293657) (lf 104576584825608357357895706) (lf 3473729) (lf 53330676293657)) (node (lf 15906349229) (lf 136355080093864) (lf 3342711) (lf 15906349229)) (node (lf 1499315) (lf 2007157) (lf 119857371365406) (lf 1499315))) (node (node (lf 1269787) (lf 7047028807) (lf 3350935) (lf 138553901154406)) (node (lf 1368103) (lf 105180088500219139439820828) (lf 3277139) (lf 1368103)) (node (lf 792729753094504590) (lf 13429788191944845393964) (lf 3473791) (lf 792729753094504590)) (node (lf 106115288604825) (lf 7986896999) (lf 113261912113206) (lf 106115288604825))) (node (node (lf 102265185861787) (lf 13960339598) (lf 3260709) (lf 102265185861787)) (node (lf 11879653543) (lf 12987084341976450596896) (lf 3162467) (lf 11879653543)) (node (lf 106114751733905) (lf 7449731119) (lf 138548129792016) (lf 106114751733905)) (node (lf 35738222026781) (lf 8389615707) (lf 131953878499386) (lf 35738222026781)))) (node (node (node (lf 17043571204107) (lf 106115557073053) (lf 139104060407996) (lf 1982578)) (node (lf 35736342749209) (lf 6241820755) (lf 3506487) (lf 35736342749209)) (node (lf 128655344124075) (lf 15571148966) (lf 3457393) (lf 128655344124075)) (node (lf 12685058227) (lf 64329148555315) (lf 119857237147676) (lf 12685058227))) (node (node (lf 1187857) (lf 35738222010417) (lf 8658034801) (lf 136354072559706)) (node (lf 106113677893785) (lf 14765744282) (lf 3178821) (lf 106113677893785)) (node (lf 26941189349391) (lf 109412288176133265261609002) (lf 3539321) (lf 26941189349391)) (node (lf 35737953558569) (lf 68727329415221) (lf 131951999451166) (lf 35737953558569))) (node (node (lf 50031738724379) (lf 12175256455500821782538) (lf 3547567) (lf 136355548954736)) (node (lf 56628540203047) (lf 139103322218653) (lf 3391835) (lf 56628540203047)) (node (lf 35737416622097) (lf 131957302050988) (lf 85771570872336) (lf 35737416622097)) (node (lf 33539064487963) (lf 2039929) (lf 128655075131446) (lf 33539064487963))) (node (node (lf 121506840682637) (lf 53331750412365) (lf 3162411) (lf 121506840682637)) (node (lf 15637881001) (lf 194620672491619) (lf 3408231) (lf 15637881001)) (node (lf 1466419) (lf 62129856913457) (lf 102264782405656) (lf 1466419)) (node (lf 33539064438813) (lf 8255332411) (lf 1572928) (lf 33539064438813))))) (node (node (node (node (lf 2617368583) (lf 35738221912093) (lf 68727329366077) (lf 128655746220096)) (node (lf 10551960966121102983182) (lf 62128917192781) (lf 3440943) (lf 10551960966121102983182)) (node (lf 58827831877675) (lf 65427989127207) (lf 3309929) (lf 58827831877675)) (node (lf 63225878470707) (lf 111225898279995991999184976) (lf 126454038577176) (lf 63225878470707))) (node (node (lf 25840603750411) (lf 1581239) (lf 1056863) (lf 126457662455886)) (node (lf 35736342732825) (lf 2039961) (lf 3506491) (lf 35736342732825)) (node (lf 7315267629) (lf 62129454243881) (lf 3391859) (lf 7315267629)) (node (lf 1499191) (lf 111830139851395719213367346) (lf 136349911810076) (lf 1499191))) (node (node (lf 99516339658901) (lf 11806492703664302850080) (lf 8657838145) (lf 133055940280416)) (node (lf 106113677861009) (lf 53332555817037) (lf 3211591) (lf 106113677861009)) (node (lf 61026049810447) (lf 1925290) (lf 3416479) (lf 61026049810447)) (node (lf 35737953542169) (lf 139104664576181) (lf 126455514972206) (lf 35737953542169))) (node (node (lf 50031738740763) (lf 1695823) (lf 3440927) (lf 50031738740763)) (node (lf 100067236446375) (lf 6510338079) (lf 3375457) (lf 100067236446375)) (node (lf 35737416572945) (lf 7584211023) (lf 1179664) (lf 35737416572945)) (node (lf 11585104749883086422042) (lf 13872528070710259515448) (lf 105565599039546) (lf 11585104749883086422042)))) (node (node (node (lf 2885804043) (lf 106115557187765) (lf 114852675792889672121417788) (lf 138551351017536)) (node (lf 1302671) (lf 101553901283135817486237712) (lf 3211569) (lf 1302671)) (node (lf 10994736874783114616842) (lf 108203214782563847118798886) (lf 3457387) (lf 10994736874783114616842)) (node (lf 133603213615283) (lf 132507057856689) (lf 138548666662936) (lf 133603213615283))) (node (node (lf 43432789794823) (lf 1532079) (lf 974943) (lf 136353267253326)) (node (lf 53330676293661) (lf 50033349713947) (lf 3375425) (lf 53330676293661)) (node (lf 15906218155) (lf 13282196226605859799080) (lf 3342709) (lf 15906218155)) (node (lf 1396180759429439538) (lf 16376553650) (lf 105563719991326) (lf 1396180759429439538))) (node (node (lf 12215107736) (lf 56630151012359) (lf 3260675) (lf 131956831289446)) (node (lf 1482921) (lf 68725987057749) (lf 3490127) (lf 1482921)) (node (lf 11142328842320922066958) (lf 68726792478797) (lf 3383707) (lf 11142328842320922066958)) (node (lf 66524816023577) (lf 8121147507) (lf 102266795671606) (lf 66524816023577))) (node (node (lf 120407194837147) (lf 100949364644900102929432590) (lf 3178789) (lf 120407194837147)) (node (lf 3825606697) (lf 1843297) (lf 3490145) (lf 3825606697)) (node (lf 106114751783057) (lf 7449960495) (lf 128652524994576) (lf 106114751783057)) (node (lf 1548349) (lf 136905574121656) (lf 123157785346106) (lf 1548349)))) (node (node (node (lf 10470162573) (lf 139100906021037) (lf 139104597410012) (lf 1884262)) (node (lf 35736342749213) (lf 132506252353681) (lf 3326259) (lf 35736342749213)) (node (lf 129205167055019) (lf 15571148966) (lf 3342701) (lf 129205167055019)) (node (lf 4094107701) (lf 132506990543024) (lf 105563585773596) (lf 4094107701))) (node (node (lf 113811198713999) (lf 1433759) (lf 8658067569) (lf 128657491050586)) (node (lf 53330676293649) (lf 104576584825607806998102042) (lf 3506497) (lf 53330676293649)) (node (lf 8707709976289488486540) (lf 136355549880488) (lf 3375481) (lf 8707709976289488486540)) (node (lf 1499303) (lf 68727597867123) (lf 123155906297886) (lf 1499303))) (node (node (lf 17044376608787) (lf 7047094345) (lf 3449251) (lf 131957099724906)) (node (lf 30239724216359) (lf 139103322218715) (lf 3293523) (lf 30239724216359)) (node (lf 1450033) (lf 13429788193594314162220) (lf 3506559) (lf 1450033)) (node (lf 136902151184553) (lf 7986896951) (lf 119858981978166) (lf 136902151184553))) (node (node (lf 119859250970779) (lf 13960339598) (lf 3309861) (lf 119859250970779)) (node (lf 12416524455) (lf 15101305041) (lf 3195235) (lf 12416524455)) (node (lf 132504104607913) (lf 1974385) (lf 85772107743256) (lf 132504104607913)) (node (lf 68723839311931) (lf 8389615675) (lf 133053390143546) (lf 68723839311931)))) (node (node (node (lf 17043571204103) (lf 139101174472877) (lf 1139544861982818492) (lf 2031736)) (node (lf 53328528793625) (lf 7852433491) (lf 3522871) (lf 53328528793625)) (node (lf 3288703019) (lf 1892518) (lf 3482023) (lf 3288703019)) (node (lf 16443154611) (lf 64329148424243) (lf 123155772080156) (lf 16443154611))) (node (node (lf 114909770817677) (lf 35738222010401) (lf 8658034785) (lf 138553095848026)) (node (lf 123705863938201) (lf 14765744282) (lf 3227973) (lf 123705863938201)) (node (lf 61026184060971) (lf 109412288176133265261412394) (lf 3187075) (lf 61026184060971)) (node (lf 35737953558553) (lf 13724918087124272185396) (lf 136350046027806) (lf 35737953558553))) (node (node (lf 32437673615379) (lf 6241755211) (lf 3383707) (lf 138554572243056)) (node (lf 56628003266567) (lf 138553499295962) (lf 3473755) (lf 56628003266567)) (node (lf 62126769446959) (lf 138554371817644) (lf 86871082516496) (lf 62126769446959)) (node (lf 33539064422427) (lf 66528440393785) (lf 131953610063926) (lf 33539064422427))) (node (node (lf 8117414157133615939724) (lf 62127843434573) (lf 3195179) (lf 8117414157133615939724)) (node (lf 8560118009301034123400) (lf 194621209362531) (lf 3424615) (lf 8560118009301034123400)) (node (lf 32439284441139) (lf 62129856716849) (lf 105563317338136) (lf 32439284441139)) (node (lf 68723570860077) (lf 8255266907) (lf 113262583201856) (lf 68723570860077))))) (node (node (node (node (lf 4764852231) (lf 68723839311917) (lf 114852675792889672658419804) (lf 131954281152576)) (node (lf 1288081172622204942) (lf 53331750395921) (lf 3457327) (lf 1288081172622204942)) (node (lf 58827831894059) (lf 65427854876743) (lf 3342697) (lf 58827831894059)) (node (lf 63225610002451) (lf 111225898279995991999184944) (lf 128653061865496) (lf 63225610002451))) (node (node (lf 43432789794827) (lf 1581231) (lf 1007735) (lf 128656685744206)) (node (lf 53328528777241) (lf 16711950489) (lf 3522875) (lf 53328528777241)) (node (lf 7315365933) (lf 66527500755017) (lf 3424627) (lf 7315365933)) (node (lf 31339772796967) (lf 111830139851395719213236274) (lf 138548935098396) (lf 31339772796967))) (node (node (lf 1302681) (lf 869298094524989600) (lf 3162371) (lf 136354475212896)) (node (lf 368681) (lf 68725987057755) (lf 3162443) (lf 368681)) (node (lf 11142328842871013457958) (lf 1941613) (lf 3441021) (lf 11142328842871013457958)) (node (lf 66524816023605) (lf 139104933028021) (lf 128654538260526) (lf 66524816023605))) (node (node (lf 50031738707987) (lf 61028331806735) (lf 3473695) (lf 50031738707987)) (node (lf 126456052433063) (lf 6376087631) (lf 3408225) (lf 126456052433063)) (node (lf 62126769446953) (lf 7584210991) (lf 113259361976336) (lf 62126769446953)) (node (lf 12550824091) (lf 13872528070710259417144) (lf 1523770) (lf 12550824091)))) (node (node (node (lf 5033287691) (lf 106115557187741) (lf 139104664527069) (lf 1687630)) (node (lf 1318945) (lf 132506252353743) (lf 3162419) (lf 1318945)) (node (lf 10994736881380184383498) (lf 108203214782563847118569510) (lf 3539307) (lf 10994736881380184383498)) (node (lf 133603213631667) (lf 132507057660081) (lf 86871887822876) (lf 133603213631667))) (node (node (lf 43433863536647) (lf 1532063) (lf 909407) (lf 138552290541646)) (node (lf 35736342700049) (lf 104576584825608357357961290) (lf 3408193) (lf 35736342700049)) (node (lf 12685025453) (lf 136905372803303) (lf 3211639) (lf 12685025453)) (node (lf 1396180759429439526) (lf 16376553650) (lf 1294366) (lf 1396180759429439526))) (node (node (lf 1515673) (lf 1468216364308684806) (lf 3293443) (lf 133056342933606)) (node (lf 1482925) (lf 68725987057741) (lf 3539279) (lf 1482925)) (node (lf 96218744414351) (lf 68726792478765) (lf 3408255) (lf 96218744414351)) (node (lf 106115288703129) (lf 8121147495) (lf 105565330604086) (lf 106115288703129))) (node (node (lf 120409073885339) (lf 100949364644899552838074382) (lf 3195173) (lf 120409073885339)) (node (lf 7046832169) (lf 12987084341976450695200) (lf 3514795) (lf 7046832169)) (node (lf 106114751766673) (lf 7449927759) (lf 131951059927056) (lf 106114751766673)) (node (lf 35738222026805) (lf 8389615731) (lf 126456320278586) (lf 35738222026805)))) (node (node (node (lf 11543904397) (lf 106115557138589) (lf 139104597409980) (lf 1917034)) (node (lf 53328528793629) (lf 63227623530515) (lf 3359031) (lf 53328528793629)) (node (lf 102266259734699) (lf 15571148966) (lf 3285391) (lf 102266259734699)) (node (lf 7852204085) (lf 132506722107568) (lf 1277980) (lf 7852204085))) (node (node (lf 113811198828687) (lf 864793395251757214) (lf 8658067553) (lf 131956025983066)) (node (lf 123705863954589) (lf 1802459) (lf 3522881) (lf 123705863954589)) (node (lf 1433647) (lf 1925227) (lf 3424633) (lf 1433647)) (node (lf 35737953558581) (lf 66528306159669) (lf 126454441230366) (lf 35737953558581))) (node (node (lf 17044376608779) (lf 58829979639883) (lf 3482023) (lf 136355146301546)) (node (lf 56628003282983) (lf 123709890977949) (lf 3342675) (lf 56628003282983)) (node (lf 35737416622125) (lf 139104396091627) (lf 3539327) (lf 35737416622125)) (node (lf 1531963) (lf 7986798647) (lf 123157516910646) (lf 1531963))) (node (node (lf 51131384569883) (lf 1695886) (lf 3326245) (lf 51131384569883)) (node (lf 15637749927) (lf 123709823778976) (lf 3309923) (lf 15637749927)) (node (lf 132503030800529) (lf 62129856946281) (lf 86871619387416) (lf 132503030800529)) (node (lf 33539064504349) (lf 8255332459) (lf 136351925076026) (lf 33539064504349)))) (node (node (node (lf 25840603766799) (lf 139101174472861) (lf 1056891) (lf 2064508)) (node (lf 35736342749201) (lf 7852499029) (lf 3359035) (lf 35736342749201)) (node (lf 4094009387) (lf 1908841) (lf 3506545) (lf 4094009387)) (node (lf 16443187381) (lf 65428660183123) (lf 126454307012636) (lf 16443187381))) (node (node (lf 114909770817673) (lf 11806492703664571351088) (lf 8658034753) (lf 126458870415456)) (node (lf 106113677893777) (lf 1794202) (lf 3260741) (lf 106113677893777)) (node (lf 26941189316623) (lf 109412288176132714901618730) (lf 3219847) (lf 26941189316623)) (node (lf 66524816023607) (lf 13724936103172250435636) (lf 138549069316126) (lf 66524816023607))) (node (node (lf 50029859659795) (lf 7315497035) (lf 3293467) (lf 136355683172466)) (node (lf 56628540137479) (lf 138553499295900) (lf 3490139) (lf 56628540137479)) (node (lf 62125695688721) (lf 138554573168812) (lf 100065222246416) (lf 62125695688721)) (node (lf 11585104750433446281258) (lf 66528440295481) (lf 133053121708086) (lf 11585104750433446281258))) (node (node (lf 1302559) (lf 53331750412361) (lf 3244331) (lf 1302559)) (node (lf 1400875) (lf 1892455) (lf 3457383) (lf 1400875)) (node (lf 63225878454323) (lf 62129722695729) (lf 1245208) (lf 63225878454323)) (node (lf 68723570860061) (lf 8255266875) (lf 119859653066816) (lf 68723570860061))))) (node (node (node (node (lf 10201727113) (lf 68723839311901) (lf 114852675792889672658419772) (lf 133053792796736)) (node (lf 1288081172555055118) (lf 62128917192777) (lf 3506479) (lf 1288081172555055118)) (node (lf 58827026554891) (lf 65427854647335) (lf 3359083) (lf 58827026554891)) (node (lf 63225878437907) (lf 111225898279995991998988336) (lf 131951596797976) (lf 63225878437907))) (node (node (lf 43433863536651) (lf 1581215) (lf 1007727) (lf 131955220676686)) (node (lf 35736342732817) (lf 16644833432) (lf 3309885) (lf 35736342732817)) (node (lf 11879686315) (lf 13282160193960348811304) (lf 3277173) (lf 11879686315)) (node (lf 65424767508531) (lf 111830139851395168316571698) (lf 100066161770526) (lf 65424767508531))) (node (node (lf 1499289) (lf 630857) (lf 3187075) (lf 138553498501216)) (node (lf 160532187676712) (lf 53332555816989) (lf 3359055) (lf 160532187676712)) (node (lf 11142328842871013457934) (lf 68727060930667) (lf 3539325) (lf 11142328842871013457934)) (node (lf 35737953443865) (lf 136355885498548) (lf 131953073193006) (lf 35737953443865))) (node (node (lf 50031738707979) (lf 43435743043599) (lf 3490079) (lf 50031738707979)) (node (lf 3288670247) (lf 6376087583) (lf 3440993) (lf 3288670247)) (node (lf 91882494582086001678942224) (lf 7449960551) (lf 123154966773776) (lf 91882494582086001678942224)) (node (lf 12550758555) (lf 16712114409) (lf 113262180548666) (lf 12550758555)))) (node (node (node (lf 2885902347) (lf 139101174472891) (lf 139104664527037) (lf 1785946)) (node (lf 18144022470681) (lf 123709085573265) (lf 3277107) (lf 18144022470681)) (node (lf 102816082665643) (lf 108203214782563297027211302) (lf 3178861) (lf 102816082665643)) (node (lf 102266796671155) (lf 132506990739664) (lf 100066027552796) (lf 102266796671155))) (node (node (lf 43433863667727) (lf 1499311) (lf 14093889000144529899614) (lf 123159932829786)) (node (lf 53328528744465) (lf 104576584825608357357961242) (lf 3440961) (lf 53328528744465)) (node (lf 15906250925) (lf 136905372803241) (lf 3252619) (lf 15906250925)) (node (lf 1396180759362289702) (lf 1990834) (lf 113260301500446) (lf 1396180759362289702))) (node (node (lf 10805780617) (lf 5436416071) (lf 3326211) (lf 136354877866086)) (node (lf 12081004712) (lf 68725987057693) (lf 3260753) (lf 12081004712)) (node (lf 11745452175) (lf 13429734148749316948012) (lf 3441023) (lf 11745452175)) (node (lf 136902151184565) (lf 8121147447) (lf 1490998) (lf 136902151184565))) (node (node (lf 120409073901723) (lf 1704143) (lf 3227941) (lf 120409073901723)) (node (lf 7046897705) (lf 106390194929471084095471648) (lf 3539297) (lf 7046897705)) (node (lf 132504104607917) (lf 7449927727) (lf 136349106503696) (lf 132504104607917)) (node (lf 35738222026797) (lf 8389615723) (lf 128655343566906) (lf 35738222026797)))) (node (node (node (lf 1171471) (lf 139101174472885) (lf 139104597278908) (lf 1966192)) (node (lf 18144022437905) (lf 1522266157712302098) (lf 3424567) (lf 18144022437905)) (node (lf 128654538801323) (lf 15571148966) (lf 3375473) (lf 128654538801323)) (node (lf 7852236853) (lf 1990771) (lf 113260167282716) (lf 7852236853))) (node (node (lf 95668115996815) (lf 1581121) (lf 8658067521) (lf 133055537627226)) (node (lf 123708011454623) (lf 14765744282) (lf 3547567) (lf 123708011454623)) (node (lf 26941189349415) (lf 109412288176133265261609034) (lf 3449251) (lf 26941189349415)) (node (lf 66524279136309) (lf 68727329415253) (lf 128653464518686) (lf 66524279136309))) (node (node (lf 32437673631771) (lf 58829979607051) (lf 3514795) (lf 138554169589866)) (node (lf 30239724199943) (lf 139103053766813) (lf 3359067) (lf 30239724199943)) (node (lf 35737416622121) (lf 139104396091565) (lf 83572547584016) (lf 35737416622121)) (node (lf 33539064487979) (lf 13798705064518622167094) (lf 126456051843126) (lf 33539064487979))) (node (node (lf 121508719730843) (lf 1712209) (lf 3162407) (lf 121508719730843)) (node (lf 15637815465) (lf 63229100089443) (lf 3342691) (lf 15637815465)) (node (lf 132504104607889) (lf 62129856913489) (lf 100065759117336) (lf 132504104607889)) (node (lf 68723570860085) (lf 8255332443) (lf 138550948364346) (lf 68723570860085)))) (node (node (node (lf 43432789811215) (lf 139100905906333) (lf 1056887) (lf 119860592590926)) (node (lf 53328528793617) (lf 2040033) (lf 3391803) (lf 53328528793617)) (node (lf 7315234859) (lf 66528037642343) (lf 3539313) (lf 7315234859)) (node (lf 16443220149) (lf 63228563054643) (lf 128653330300956) (lf 16443220149))) (node (node (lf 5570256915) (lf 11806492703664571351072) (lf 8657969249) (lf 128657893703776)) (node (lf 123705863938193) (lf 1810525) (lf 3293509) (lf 123705863938193)) (node (lf 61026184060943) (lf 1933547) (lf 3375485) (lf 61026184060943)) (node (lf 66524279136297) (lf 139104933028083) (lf 105564793733166) (lf 66524279136297))) (node (node (lf 32437673615371) (lf 6241787981) (lf 3359007) (lf 138554706460786)) (node (lf 10847144912192706764806) (lf 6510338139) (lf 3342685) (lf 10847144912192706764806)) (node (lf 35737416605713) (lf 7584211051) (lf 102264245534736) (lf 35737416605713)) (node (lf 11585104750433446281242) (lf 13872528070710259515496) (lf 136351656640566) (lf 11585104750433446281242))) (node (node (lf 18144022454287) (lf 62128917192783) (lf 3359023) (lf 18144022454287)) (node (lf 32438747504683) (lf 61029942616103) (lf 3539303) (lf 32438747504683)) (node (lf 63225475784723) (lf 62129722499121) (lf 119856968712216) (lf 63225475784723)) (node (lf 35738221977629) (lf 8255135803) (lf 123158187999296) (lf 35738221977629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x170e32583650b85 0x170c1b0836f0b8d 0x117e2a5845e8b87 0x14dc24146638956) (w 0x19962a584aa8907 0x284333c0630101 0x18e42dd85f505be 0x12d622c84b48cd3)) (q (w 0x119c12184570965 0x19b629b85348cd7 0x18c2f5466f895e 0x11fe2a5847e8ce3) (w 0x14d629a853709cd 0xbc2339c3e305e2 0xf7a33ac0a105c6 0x138a33bc31f079a))) (q (q (w 0x1524217467988be 0x152c299445b88b6 0x19f62a585488cf7 0xbc433fc42f09c6) (w 0x12762a5849c8d03 0x31c25f84e108e5 0x115427e46838492 0x14ca342c30f09fb)) (q (w 0x1a1e217867d8cfa 0xcca33dc67b0929 0x1164234468981ea 0x1a3606c81448d17) (w 0x10ba347c15b0485 0x11642aa45538aa6 0x1192234c469085e 0x17a2348c4850a36)))) (q (q (q (w 0x192a349c3fb07fa 0x20a34ac35f06ce 0x1a66050869780c6 0x123234dc105028d) (w 0x6f40d4448d8a76 0x8f60f9823c8d3b 0x12aa34fc6910105 0x38418946a1893a)) (q (w 0x1a961aa833e8d47 0x1a9e2a0854309c9 0x12cc354c4ed09d5 0x132628d84c88d57) (w 0x121c265c4ed0995 0x114e22984968d5b 0x12b2357c67905dd 0x135a358c5410a86))) (q (q (w 0x1ace27184d78a96 0x1ad62f483f10bed 0x127a35bc4570945 0x1ae6230849f8a86) (w 0x183a26ec6b709b9 0x10ba35bc5e500da 0x1aac120454f8a9e 0x1af622a84848d77)) (q (w 0x125235fc4b10292 0x19bc1f144958a96 0x1b0e24a84aa8d83 0x1262362c17903bd) (w 0x6b623381ad08ae 0x1742231c45308c5 0x154224cc62b079e 0x121621784850a36))))) (q (q (q (q (w 0x116424446c78292 0x1502364c1490913 0x115c23346cb8a86 0x17fc0de864488cf) (w 0x13ac17746cd8baa 0xfb4204445788ae 0x1b4625c82488d9f 0x1b4e2d383cf0b75)) (q (w 0x1146063845108e9 0x11d630483cb0c0d 0x131a35fc6bf0481 0x150c26c44c78a96) (w 0x132626484648dab 0x1b5e21a84310c89 0x18ca241c483092d 0x125e34985ef07fe))) (q (q (w 0x1a4e30983610c2d 0x1b662dc835f0b6d 0x1b6e0f981f10b49 0x10bc12086650a91) (w 0x17b40f8859c8a93 0x19ae33580848ccb 0x18fa36ec2f70b6d 0x1a4404246df85ee)) (q (w 0xcc41c846e18292 0xd9c1b086528dc7 0x16d402b859c8dcb 0x11a404246e78bda) (w 0x1ba622a851888d3 0x1bae329836b0b8d 0x1bac1b2835f0b89 0x141e2a585068b8b)))) (q (q (q (w 0x1492375c1590485 0x152c29045258a6e 0x152e1a283908a43 0x18c2376c6b1047d) (w 0x52a377c5d301b2 0x14ec22244838906 0x1bc6063800108d6 0x16ea083c101020e)) (q (w 0x150c29146f38766 0x1bde082814a8deb 0x1be632a81bd0c05 0x2379c6f30b79) (w 0x1202222c447088a 0x6f42c444478a86 0x1a840f044818376 0x17d408285c88df7))) (q (q (w 0x116622c84a48b93 0x14fa252c0d9061d 0x6f412146fd893a 0x1c0618f83e48dff) (w 0x115628c84550961 0x1c0e1d881eb082d 0x186a382c1bd0b55 0x1832383c5f9037a)) (q (w 0x148a384c61105c2 0x146c2854523888e 0x77a250c4a10a17 0x41419d470b8306) (w 0xcec25081e08e1b 0x1c3e2a185088943 0x7721c6c38d06b1 0x111c284471188b2)))))) (q (q (q (q (q (w 0x12e429d84c4888f 0x18b212cc24904b2 0xd42e044b98766 0x171c0ac856c898b) (w 0x1c02284c13502b6 0x102a211c42b0846 0x704304456d868e 0x1c061a383868b8f)) (q (w 0x164a27dc53709f5 0x3dc198453783fa 0xbd2198c38f0726 0x4142f140b5816a) (w 0x14e636485388e27 0x1b2630082f70c05 0xa3c38ac03104e1 0xd601a82748e2f))) (q (q (w 0x108a38cc28d04dd 0x108e21680d90a72 0xc6c18880f501c5 0x7042118613085b) (w 0xa7c2e7857d0c36 0x5c2e08049008a 0x1c6430b815d04ea 0x1c5c2b180350b82)) (q (w 0x5ec0c086f0806b 0x10440cf83c882bb 0x183c172860c8823 0x14e635d82ec8847) (w 0xae2276c4ed0a39 0xb4c20b451d85aa 0x6360c683ae8d77 0xf8a38dc54308c1)))) (q (q (q (w 0xecc33ec42f0cfa 0x19fc176471d8796 0x1c7e36a854c8cff 0x104a156c42f055a) (w 0x118c04247218262 0x1b0411f47238356 0xd1c19b46c1887a 0x1362392c3ef06be)) (q (w 0xc741ca44d98e36 0x19e4178471b82a6 0x1c9e02b80808cf3 0x13aa359c6b305d9) (w 0xa1c1c144eb89da 0x19e404044ed8642 0x1ca613f83828cf3 0x10ba395c27d05e1))) (q (q (w 0xb3c33f472d8a9a 0x1cc6162867e8e5f 0x10bc2a085430a99 0x922202c4050a83) (w 0x14fc20344c18982 0x15361f887308a87 0x78c398c4590aa9 0x12dc24d4733885e)) (q (w 0x10bc0d585550937 0x1cd624d81ae896f 0x146c2a8c551085d 0x1cde13f83868a37) (w 0xe0c28cc51b0a31 0x12ee25d82488a37 0x1a2618886890635 0xac239cc06303c5))))) (q (q (q (q (w 0x11c153473b80c6 0x12fe25f8248854f 0xea41d7819b0791 0x1a1e34383e48793) (w 0x10ba29ac53507bd 0xaba398c1df0e62 0x102238fc42f0e3e 0x6ec121473d8dfa)) (q (w 0x19de21c86768e7f 0x199a33ac4430ce9 0xb8c34c466785ce 0x14e622185388d33) (w 0x19e216fc2df0a99 0x1134000454d85c6 0x113e2278000889b 0x2224c4490001))) (q (q (w 0x11ac06340018896 0x11ae23680c68897 0x31a236c46f018d 0x11cc063446f88e2) (w 0x92625e8248818f 0xf5a238c52d07ad 0x155421743d78a62 0x11ce29d84f0885f)) (q (w 0x11e223bc53b08ed 0x14f427944798a76 0x11ee29e847a897b 0x11aa224c53d0891) (w 0x14bc236446b8a7a 0x12ee29784ba88db 0x2267c515099d 0x145423740018a2a)))) (q (q (q (w 0x92628a824888df 0x134a22ec4e108b9 0x138422644d389c2 0x12fe27084be889b) (w 0x113a249c4a90925 0x10dc11e444f8952 0x12a61e7869c847b 0x8fa16fc43505bd)) (q (w 0x116c25544e183e2 0x13ce28c838689e3 0x132613684c90105 0x90228ac20508a1) (w 0xbd222ac1f308aa 0x13c412140bf817e 0x90c33783e48a33 0x14be08186828a5b))) (q (q (w 0x202279c34709e5 0x8fa298c55308ce 0x13c411f453b896a 0x15561cd84088a7b) (w 0xcfc1a1812b06b9 0x11ac28083268cf3 0x140600b8274864f 0xf1a15dc0510575)) (q (w 0x67e2098419033e 0x1a7619b811f06a5 0xab61b482550559 0xd3a3a0c4510a25) (w 0x10414b434f8a22 0xcda3a1c3a30742 0x141212dc26104b6 0x1a9c176474588a2))))))) (q (q (q (q (q (q (w 0x1aac17646a78812 0x1abc0404747847e 0x1d2625582428d5f 0xd723a5c1f30a91) (w 0x4461a1833f0222 0x8fa1aec3f908b5 0x42a381c67d0e06 0x154a085c46d08fa)) (q (w 0x7cc11f445788ae 0x1d360f9824088fb 0xe862a785250741 0xe5222ac4550711) (w 0x1bb4204474f84ee 0xaee15f82ba8ddb 0x4523a8c3570829 0x11ac24541158256))) (q (q (w 0xde4121416782ce 0xecc367437987ca 0x5840b2845088d7 0x12fc29483ba8917) (w 0x1d5624781888ea7 0xbc23abc4eb05e1 0xafc15a45358a6a 0xf941c082428eb3)) (q (w 0x1aa433684ab05e2 0xe062a9854f08b6 0x1b023adc4eb0711 0x7823aec3b30796) (w 0xf0c20b44dd89ba 0x1d8622c81e08ebf 0x174207bc0f70665 0x177a3b1c5d906d2)))) (q (q (q (w 0xd7c38047658396 0x15b61f7856c8e03 0x1d9e02d805f089d 0x1da60e28201047d) (w 0x80411f81950811 0x5540ab844a8ed7 0xfcc37d874c8edb 0xffc39d46fb83e6)) (q (w 0x174030844c8e77 0x5540ab80c68edf 0xd761e8835c8ee3 0x105a037c06f0579) (w 0xfcc3a541998332 0x56c18f852c8e97 0x1dd609683928ee7 0x1b8a3bbc1830745))) (q (q (w 0x18420b4c0c902d2 0x63a371c5ad05c6 0x1de61d783a90336 0xae23bdc34d080d) (w 0x22c371477d85ae 0xd0c08a833e8117 0x1b8e11385f8822b 0x22e04582750e11)) (q (w 0x35606d80d50de1 0x51206dc6f50749 0x60c0d443a58912 0x1cfe0ad873e8e13) (w 0x13e209bc13703b9 0x7dc0ee44f98e1e 0xefc1d441f782f6 0x84017855a8eff))))) (q (q (q (q (w 0x16bc00e85648043 0xbc23440218042 0x1ca621f87288b5f 0x7cc388c711085d) (w 0xd6c1c8478187e6 0x5a61ab816886b7 0xeb225cc4b90c51 0xd6420a43ad8762)) (q (w 0x1e0e1e6845a86b3 0xbba1c4c3650711 0x3c4122478584fe 0xd5c3ba40f181e6) (w 0x1dd612a82b081e7 0x146e21983470a35 0x12740a3800903c1 0x4141b583fd08fe))) (q (q (w 0x1e2608283388f0f 0x15422d8c2c50b61 0xcc139478b87e6 0x191c21d86608067) (w 0x6ec28c42738dae 0x154236bc0b10886 0x1a161fa82f70d0a 0xd6a3c6c2550cad)) (q (w 0x23c040435b865e 0xd843c185328f1f 0x9fc2e846778cee 0xdac34d47838bb6) (w 0x4be097838c8d37 0x22a1c6c2230b9d 0x10dc3a64035806a 0x1cee173873a8e9b)))) (q (q (q (w 0x1ca2380c4330e01 0xfcc0fb472986c6 0x11ae218846a83ef 0x13b22b6c4330ad9) (w 0xb9c34b44ed86c2 0x1da621887688d2f 0x1e223c2c43f0f09 0x3241ad478987fa)) (q (w 0xd6e21c86768193 0xab233bc4310e39 0x10dc37642ad87f6 0x115621984548ddb) (w 0x146a38ec4370ed5 0xd9c342451b86be 0x14d621d85348d0b 0x1e12276c43f09d9))) (q (q (w 0xdac3c4476b85c2 0x1bee21b86fa8f0b 0x19da39fc4410e7d 0xb94156467787da) (w 0x1d2e21b874a855b 0x146a3c0c4370f01 0xf44342451b87de 0x1dce22087728d0b)) (q (w 0xc2a3c4c2bf0571 0x2942c9479185ee 0xcce19983128f27 0xcf23a2c7450651) (w 0xf1c3a8479584aa 0xfb42a0846a878f 0xeb420445418862 0x15061e58540875b)))))) (q (q (q (q (q (w 0x105a3cbc1830355 0x103c1c847218e42 0xf4003479987d6 0x10b407280fb009e) (w 0xcbc1228223072a 0x33a003c22502e6 0xe441e2803d86ae 0xec009404f87d6)) (q (w 0xe4c20c813300f2 0x33c08a83570232 0x13e43c24013878a 0xbdc1ea80d90616) (w 0x17942e7861906d6 0x170430a86130752 0x4c20a834506aa 0x88c027831d065a))) (q (q (w 0x1c11282450442 0x10541c583ea8027 0xdbc1b586488077 0x1e602b8598809f) (w 0x4a072c0830d2e 0xcb4188403b8076 0xe8c291814481f7 0xec1e280ce8267)) (q (w 0x1e009816f000e 0x33a009c2250b81 0x1c01dc2170436 0x4141b584a0865b) (w 0xff40f043eb87fa 0x1e603180788943 0xcb40b9832f0f31 0x74c01e4007800e)))) (q (q (q (w 0x1792196c007039e 0x74c06744f98442 0x1d420e9c007039e 0x5bc003839107d2) (w 0x1e19681d30436 0x74e1fc83f50bdd 0x159a196c43b0d01 0x10ba1f4c0970136)) (q (w 0xba426443a5874a 0x148e219878a8993 0x9022ccc0570f1d 0xbc310475182b6) (w 0xdc41b586248f17 0x6f41e785188f1f 0xffc26e82b08a33 0x137616584be8563))) (q (q (w 0x130228ac2010a29 0x13723ccc2cd0596 0xc06f44dd859a 0xbc206fc145028e) (w 0x11423cdc42b050e 0x9620dbc1bf036e 0xb1416682cb04fe 0x1aa42b687010f36)) (q (w 0x12c425986cb0dd2 0x37a0dfc241095a 0xce206fc44b08ee 0xd7c27942598a16) (w 0x1094353447787de 0x12c41ed87468963 0x12c602f844487b7 0xe4a1a7c46d069d))))) (q (q (q (q (w 0x1d8421744f38526 0x152e18e854a8d4f 0xef21d6c6cb0759 0xfe4385429b8536) (w 0x8fc0d381de877b 0xd761b3835c834f 0x1c2e255849d0779 0xc2c18782510655)) (q (w 0xcae02d84b0861f 0x7ec06b80d30896 0x1ccc0ee81f7035e 0xfcc21784590936) (w 0xdac08287108963 0xe8c14d83a68e23 0x11cc29582f90537 0x1132239c44b08a2))) (q (q (w 0xca23a3c0290046 0x4941c3838504a6 0xa4c05f41258242 0xfcc16283ac817f) (w 0xca61f980630d8a 0xd1c3c381bf0675 0x12ac28383f3020a 0x110c0f9815b0482)) (q (w 0xcee08281dc837f 0xd4a1d6c74106a5 0x144c1a946c584ba 0x1414187474184ba) (w 0x56c3a5476188a2 0xbc34b478786ca 0x1dc63a387708f37 0xdc41ff82550e19)))) (q (q (q (w 0x1a5437286488e1b 0x182c16f85fc8d2b 0x163e0de858e8dcb 0x52a3cec1590dfd) (w 0x90a348c0850d22 0x1e860dc879f82c6 0x102616283f10811 0x16ba3d1c1b50895)) (q (w 0xd7c31345af86e2 0xdbc31147a586d2 0x5d41ca47a786e2 0x15da0bac291065e) (w 0x15ea197c4810eca 0x212240c4810b8e 0x56c2a44577805e 0xdbc06c86c68b8f))) (q (q (w 0xd9431346c787aa 0x6f42ae476586e2 0x90411f81590ade 0x1d3e18e874e8f53) (w 0x1ca239bc15b0e6d 0x1daa275c76b09d6 0x16f2394c27f0eb6 0xffc29845b18b62)) (q (w 0x4ec120475b80c6 0x117c24f84ab03c2 0x18ea09dc42708c2 0x50c37d442787e6) (w 0x18c09d8697027e 0x4e434b413b83e6 0x154c3a586a708ce 0xffc03181f30276)))))))) (q (q (q (q (q (q (q (w 0x4fe0ed81468277 0x169c36981bd0a79 0x18c2e541db8b76 0x109e1ff84268a7b) (w 0x18a22e4c5c90ca9 0x12ac0d346d38796 0x69e230845f093e 0x14623a9c2530ea5)) (q (w 0x1eae21e836502b6 0x4ea241c483035d 0x11042e3413b886e 0xf4c0c187308b8f) (w 0x2ac05985588f5b 0x15662c785a28167 0x163e2e881bd0c55 0x165a3d7c2d70831))) (q (q (w 0x19c22645978156 0x2542c9406580ca 0x1ce6082873880cf 0x1ec61e983d10bad) (w 0xf1a3d9c0d90f21 0x1c32a47b58436 0x19523dbc6570ca6 0x17ba3dcc5f507fa)) (q (w 0xfbc2fb47bb87e6 0x41432947bd87fa 0xbc2d447bf8be2 0xf4432447c18bce) (w 0x1eb61fc87ac8f87 0x197a213c4270d69 0x17ca35ac3f907e6 0x1ad635a85f707da)))) (q (q (q (w 0x17ce1fb83ff0be5 0x15ee050809b0af5 0x17cc2f483f90c6d 0x28405885748be7) (w 0x15fc1ff85788c6f 0x26c04a85728f8b 0x15d4052858c8ae7 0xfec3ba40a58ae6)) (q (w 0x27c05785748ae7 0x156c04d8556815f 0x5b412240af815e 0x1ef43dd40bd817a) (w 0x155e06687b482db 0x5b63de816d0cad 0x2f22adc27f0d01 0x18c31d40bd8432))) (q (q (w 0xf3432647758bee 0xf4432e464d8796 0x17dc08286568f6b 0x19343da864e8f77) (w 0x1b4e369862a8c9b 0x18a23dac3d10c95 0x187a314c62307a2 0x20401787c100c6)) (q (w 0xc7c34347bd810a 0x1a7e34f81468f8f 0x2e610680b90489 0x184c30d87c70c2d) (w 0x1f26022857c841b 0x155a384c3d30e11 0xf4c3cb4557800e 0x1a3e220868e8f97))))) (q (q (q (q (w 0xcea170c2e10e55 0xf343b9433b87fa 0xf1e06683c68e57 0x1ca2388c3fd0e21) (w 0xdc439b472986c6 0x1ce61fd87388e6f 0x1aba339c43b0ce5 0x31409242e385c6)) (q (w 0x49617485ae818b 0x6fa1edc41f07b5 0x10ec17041bf86d6 0x102621a840885c3) (w 0x1ca2172c2e50ae5 0x110439b4573887e 0x1abe21e879c8b5f 0x11da28cc43d0a31))) (q (q (w 0x10d419444778866 0x49e09381168653 0x1942000c0010ea9 0x1f1a394c65706ce) (w 0xd9c2f6473786c2 0xd9c31947558bde 0x23c2cd46338c62 0x7f402b81de8ee7)) (q (w 0x1f1e1b486228f3b 0x18f23e6c03704e9 0x190a3e7c64106c2 0x193a321c5eb07f2) (w 0x1caa3e8c65906c2 0x17e430b857d0396 0x72c2be472b8c26 0x18dc2d547d38bf2)))) (q (q (q (w 0x2c42bc46378af6 0x18dc39547d58bc6 0x8bc11185c10462 0x12d4347472b808e) (w 0x1d5e3ab83888faf 0x1d5c27783dd0fad 0x17e21eec15b05e2 0xffc30747d78446)) (q (w 0x16b23edc5e50fb3 0x19c2d547dd8462 0x12d4336837880cf 0xde621484ef09ce) (w 0xbc41bd83770a59 0x181a1bbc42906f2 0x17f21bcc60307ea 0xe021bdc5e307fe))) (q (q (w 0x2842c6437786ee 0x16b2033c0670156 0x1baa1c0c5f90142 0xd9c30144e789e2) (w 0xd9c30a44f18c02 0x7243cf452d8c26 0xbae17582a68b1b 0x1bae22d84ab0e05)) (q (w 0x1c0e2f6836d0bcd 0x19220ccc19b0331 0x8bc2e0419b8f8e 0xd9c1b686248f3f) (w 0xd9c2db419b8336 0xff42f245b78b6a 0x2a42b043fd8c2a 0xeba054c0b30b26)))))) (q (q (q (q (q (w 0xba430640b38362 0xb9c30741b18b5a 0xb4c15a42e78b5a 0x158614f861a85d3) (w 0x6c23e3c22f0229 0x22a0d8c23104de 0xb9c15a81b105e6 0xa8402581b18462)) (q (w 0x22415b42e78116 0x108c04582f505ce 0x6c60d885ce8113 0xecc10380a30d81) (w 0x10ac30c861d0b2a 0x10ae04582d505a6 0x1b8a360c2d30791 0x70417386c10856))) (q (q (w 0x22c2b082a10afa 0x22604481b10846 0x22401ac03505cd 0x108a044c08b053e) (w 0xbcc15a4035806a 0xd601a80890116 0x194a044c4810b99 0x1962045c7a506c6)) (q (w 0xaba0d8c4310866 0x15c2157c03500c6 0xfa42d942e7803e 0x17e2057c0af0b02) (w 0xda430142f38132 0x136417243e98bf6 0xd41ed867e8847 0xf54242814a87b7)))) (q (q (q (w 0x1892215c03501b2 0x1742045c7a50116 0x1762240c62307aa 0xca2242c64907aa) (w 0x13662308329893e 0x188e30f827f0c69 0x1cea360c2550e49 0x28601a80a10d66)) (q (w 0x16ca359c3d50bc1 0x19c2ff859b0126 0x1cee1ff82ae80cf 0x1e96308843b0c35) (w 0x17ea3efc0910ac5 0xa7c16d45978b2e 0x2cc3bc42db8792 0x1ac43a840b383aa))) (q (q (w 0xd421180828fc3 0x188421a862c8847 0x1f863f0856c8fc7 0x51a05cc1d10171) (w 0x15da3f2c15b0f82 0x18820d6c035035a 0xd438f45978b2e 0xda41fd84b68e3f)) (q (w 0x18523f3c035079e 0x10f43f387e9867e 0x6342e785f90e0e 0x88430d83af02f2) (w 0xb6c1d4840d077e 0x2cc307860d0bca 0xb6e25c862a8167 0xefe1e783d30cb9))))) (q (q (q (q (w 0xefc2ee83cb0bbd 0x18ac1b48654877f 0x18b41b486568973 0x77c37e846a8bbb) (w 0x54606881508cbb 0x212040c0350101 0xd41784085806a 0xbb601a82ec85e3)) (q (w 0x21a041c0350105 0xd41774087806a 0xace01a82b285df 0x9aa134c03504d1) (w 0xd4136426b806a 0x11a601a846884db 0x19aa370c0350dc1 0xd4391466b806a))) (q (q (w 0x19fe01a867e8dfb 0x19da29cc0350a71 0xd43934677806a 0x12de01a84b68e47) (w 0x19f222dc03508b5 0xd4217467d806a 0x153e01a854e885f 0x154a393c0350e59)) (q (w 0xd42a84553806a 0x1cb601a87328aa3 0x1d2a298c0350a61 0xd43404733806a) (w 0x1d2e01a87808d03 0x1a1228dc0350a35 0xd41d04685806a 0x14d601a85348743)))) (q (q (q (w 0x1b5a339c0350ce5 0xd422b46d7806a 0xd6e01a835a88af 0x392202c0350809) (w 0xd42a040e5806a 0x1cc601a87308a83 0x1662158c0350561 0xd428c4599806a)) (q (w 0xcb601a832c8a33 0x1c42291c0350a45 0xd41ae4711806a 0x11de01a847686bb) (w 0x15223c0c0350f0d 0xd42584549806a 0xe9601a83a48963 0x1b1a0edc03503b5))) (q (q (w 0xd435346c7806a 0x4ee01a813a8d4f 0x171a3c3c0350f55 0xd43d645c7806a) (w 0x1a7e01a869e8f57 0x1a4239bc0350e6d 0xd41064691806a 0x1a1e01a8686841b)) (q (w 0x1cba3d6c0350f79 0xd43ab472f806a 0x139e01a84e68eaf 0xdda2adc0350ab5) (w 0xd41ee4377806a 0x1d6e01a875a87bb 0x1baa2bbc0350aed 0xbc3cf4035806a))))))) (q (q (q (q (q (q (w 0x120e06c84828dd7 0xb543dec0710579 0x107c0d347e7856a 0x8cc2e041a7884a) (w 0x1fb611585c08fd7 0x1e7a3f7c6ab05e1 0x1ab413547f18ea2 0x9e416182ee8d5b)) (q (w 0x1fce02b80828587 0x2123fac0e90289 0x1d341a847f78d16 0x107c1ee4351820a) (w 0x1fe6077874487bb 0x10ba06fc7f501bd 0x21e04387fb8d16 0x1cb23fec6cb0e4d))) (q (q (w 0xd942e347ff820a 0x20061d9860a8b8f 0x20a070c0e10635 0x1842266c4cd0d16) (w 0x17e2401c5f90886 0x4ca402c61b087a 0x107c20e80d90306 0xcbc04441338842)) (q (w 0x200c14f88048113 0x4ce17b8132865f 0x9a2401c2d30165 0x116c3a44269899a) (w 0x1ae635c81e0899b 0x17fc2f584e10b35 0xd9c31f4749865e 0xe8c292854e900b)))) (q (q (q (w 0x202615f82ee900f 0x17ea405c6e90aa1 0x36c393458f8b1e 0x2036148839281b7) (w 0xbb229dc53b085d 0x142c2a8480f858a 0x10cc22d85429023 0xbc22a1c3ef068e)) (q (w 0xf141ac481384fe 0x3b41934359819a 0xf160d2830e864f 0xaca346c36f0d19) (w 0x1ff420542b384aa 0x156e1b1855a8ffb 0x1ff60f983f30ff9 0x20561f683b30809))) (q (q (w 0xa1614282890da1 0xcf2368c32f0e4d 0x6f42f1433d9022 0x18c2f848118bea) (w 0x15ec2ff48178c6a 0x986130834e8af7 0x1cb240cc735085d 0x51240dc3d30306)) (q (w 0x1b0c23e414582b6 0xa741dd46c38f96 0x14fc0f987fd080e 0xa4401943bb88b6) (w 0x8dc19784688067 0x12dc19587a2903b 0x8dc197815d0a62 0x1e8e068831a82bb))))) (q (q (q (q (w 0x572130c12304c1 0x7bc0dc80250056 0x12ac1208243103a 0x207611b832f08b6) (w 0x17ce2f982d70569 0x1a7a355c6ab0ce9 0x2ec17a481f803a 0x26437e482185b2)) (q (w 0xbc13648238376 0x20961fb860e84db 0xd543f448278c32 0x184c349852d06ce) (w 0x201e17b88069053 0x15ea415c06f104d 0x18dc2c085b30132 0x18de36f863c8af7))) (q (q (w 0x1ac612086b10811 0x154a36fc15b0e01 0x56c3054701865e 0x16c42d9482d8cb6) (w 0x1fee3fd86968b63 0x16f2417c3ff0c5d 0x9bc3064831886a 0x1fe612987f89067)) (q (w 0xe0a41ac0fb0c2d 0x186a41bc24f04a2 0x207a41cc6170872 0xe6c204481f80ae) (w 0x1b2c0ef82af0737 0x18c230849f0daa 0x201a157c2c50d2e 0x180c300860706f2)))) (q (q (q (w 0xfd430a4379865e 0x1efa303c6190813 0xebc303480782b6 0x5c40e882449077) (w 0x18541fd860e907b 0x18541f7861c907f 0x30e061883c9083 0x11f23cec3f30f39)) (q (w 0x11043a8447d886e 0x2d616c80b48ea3 0x9b2407c435101d 0x10fc409426d86e2) (w 0x1e561fd87949027 0x1cda2c6c43d0b19 0x1f43d64737879a 0x1d5e21f87568f5b))) (q (q (w 0x10aa32ec3f90cb9 0x110c050442b86de 0x10ce21987e08143 0x120a3d9c3670f65) (w 0xf2c40a448387aa 0x1b0e21b86c28fc3 0x1fc2397c4350e5d 0x110c35844418882)) (q (w 0xabe1fc82ae8d63 0xdda0dfc1bf0f01 0xd943f243778886 0xd4608f83508fcb) (w 0x8321edc44307b5 0x10f401a420d8d26 0x8dc1978240806b 0x21422f84ab087b)))))) (q (q (q (q (q (w 0x1a4e1ec82ea8887 0x5123cac3690f29 0x10e439b414586ca 0x1cde1ea87b28873) (w 0x1f82241c36f0905 0x10dc3fe47b38862 0x150e1af8542886f 0xde22adc43f0ab5)) (q (w 0x1c142d3437989e2 0x7ee0fd877a8b4f 0x1d7a1f5c05907d5 0xb9c2de4217842e) (w 0xaf403b82b485cf 0x1f542f540778f7a 0x2943b985808e0b 0x7cc26c8698814b))) (q (q (w 0x15e40e585f489b3 0xace03182b28ebf 0x1e603c86b901c9 0x17542f583d50eb5) (w 0x3962d9862f0c7a 0x16ca3b9c78d0c75 0x1acc328477b9062 0x4c609880ce8d67)) (q (w 0x172a2d3c5a70b75 0x6f432c478d9022 0x19fa3eac5db0c0a 0xffc3fd42c7858e) (w 0x1fc623380828fc3 0x1fee230870f0f29 0x1eb23fec1bd08f9 0x16ca3d6c4ef0d16)))) (q (q (q (w 0xb14316478b8f16 0x16e401786269023 0x164410385f6902b 0x204430f46db8db6) (w 0x1ffe1b587fe9023 0x20c630283610c01 0x78c0f981830cbd 0x17cc35a465f83c2)) (q (w 0x20f61fc85e48be7 0x159a421c77f0c32 0x2a42cd85ff014e 0x18741f985e48153) (w 0x17c2421c843108b 0x20bc382484784fe 0xdee1bd87c50162 0xbb4178827d0f31))) (q (q (w 0x1c74091844a8f8b 0x90411f80eb0816 0x3c08d810a8483 0x1652417c1df03ba) (w 0x17ba3efc5ad0fbe 0x1952424c5f106be 0x1bfe30185d90dfe 0x1a9a425c2d90b29)) (q (w 0x14f42e9484d820a 0x9dc1c186168a7b 0x138c1764383868a 0x7c435342ed88be) (w 0x44c1a1484f80b2 0x3bc074830a90a3 0x3be115842c81d3 0x166a185c4350809))))) (q (q (q (q (w 0xbdc2f644058146 0x41434648538bde 0x1cf639e81e090ab 0x202e1b2880b0711) (w 0x215e217801d0fed 0x18f42f681bf0ca1 0x19043c0864690b3 0x56c3ab485b8bd6)) (q (w 0x10ec21a87b68eaf 0x24c2ca47b7865e 0xdfc21b40938bf2 0x133242ec73308ae) (w 0xcb242fc15b06ca 0x1de430c43dd87ba 0x3ec1e7861a90c3 0x69e0f981a690c7))) (q (q (w 0x218e1ea88630c25 0x17e2432c3d50c25 0x187430b8615037e 0x18640ea8778837f) (w 0xeea433c1a307a6 0x122c1cc83bb8a56 0xd1c0fb83390e96 0x10bc22c85230a16)) (q (w 0x21a60f9854306be 0x6aa1ddc48b0775 0x10bc24d81b502f6 0x1e7403182d082f7) (w 0x13040c183bd050e 0x116424583bb09be 0x10dc12f81f3085e 0x1d4c1c2428782f6)))) (q (q (q (w 0xce43a588690732 0x148c28586e903ee 0x150c14e842f08b2 0xd1c21b825f03e6) (w 0x94c29741f786be 0xe140dc825f03ee 0x148c374823d08ee 0x150c14e842f096a)) (q (w 0xd7c1a3843703e6 0xc84344864e83ef 0x150c14e83730982 0xd7c1a3843703e6) (w 0xbdc3a2425f8bea 0x142c12f824704b6 0xeec24584370a46 0x17d41b981b1068e))) (q (q (w 0x91e0b2816106be 0xa1c12fc2330b75 0x56c2e082470a36 0x1ee41b981b103ee) (w 0x10dc0f98543053a 0x17d432a835f068e 0x91e12f85c883ef 0xdcc0d8817b03ed)) (q (w 0x17d432a835f0f72 0x20400d832a82f7 0xdfc29a401b810a 0x7040d641b186fa) (w 0x70615e8826835b 0x1c340a580d30759 0x1af416481f503f2 0x119421180790e1e))))))))) (q (q (q (q (q (q (q (q (w 0x4143cd802f08c2 0x9f4260407980b2 0xb0c33f86810582 0x14c2069c5530d52) (w 0x202415a41f580ba 0x144041845f09c6 0x65429d41f7857a 0x65624585150a86)) (q (w 0x19fa0fcc253064d 0x57c14480c709ba 0x116c25587690b1a 0x97e13f87ee84a7) (w 0x1aa4165828505e1 0x1d340f984b30a72 0x14ec0ec84b6850b 0x8de11b832f0a62))) (q (q (w 0xa1e111822f0b7d 0x12ec0bf8295074d 0xeb42878511088a 0x48c076837d06a6) (w 0xe94128800d000a 0x10bc24487910296 0x1c9c37a855109fa 0xdac17b833d04ba)) (q (w 0x181c1e5842e801b 0xecc2a1417f8c32 0xd1438642518796 0xa26148871484bb) (w 0x7ac285825d0829 0x95417282b109b6 0x1dfc30c425d820a 0x60c09b8708852b)))) (q (q (q (w 0xdac08284b0826f 0xac61d78618853b 0x10fc2c480070b0d 0xb2621a858b0876) (w 0x1742168c3290c31 0x18aa172c55d003e 0x160200fc56f003e 0x73c0d042c98592)) (q (w 0xb4c0cc818e8343 0x1eda0c7c4971076 0x13e41974199887e 0xbc630a8105039f) (w 0xc9e30e84310c35 0x1942194c221065d 0x159a1a9c63d086a 0xcba1bfc571086a))) (q (q (w 0x66431f42c98592 0x175421a85e08333 0x6ba1ccc32f0446 0x1c3d243ad88a6) (w 0xeee18d8612875f 0x88c11087790321 0x24440f4191865e 0xcbc11187788123)) (q (w 0x5d4098880c8863 0x743f1837f02ee 0xcbc139877b005e 0x17ac21a85f68263) (w 0x10de113832e82eb 0xce221dc41f0e69 0x13fc28687910a96 0x8840ba81830876))))) (q (q (q (q (w 0x107c20e861905ee 0x664178832f0842 0x884218839901b2 0x10d42cd4431865e) (w 0x2bc37044358b4a 0x4cc30c443b8842 0x10c0d083b10782 0x5d404884350876)) (q (w 0xdfc067801d0652 0x54c0b9817702de 0xcbc21080d90862 0x9cc0cc819105e2) (w 0x7621b877b0732 0x29410c80c9019d 0xcbc21081310d22 0x3ec1a9801d01b2))) (q (q (w 0x1dec1cc82f104e6 0x1ae42cc4043886e 0x8540ba843500ae 0x7ac197841d0416) (w 0x1a440bb80ae8123 0xb2404881310086 0x7406c832f0842 0x10dc3bd80fb06a6)) (q (w 0xa8c17882730732 0x76193829f04e6 0x1832021c38d065d 0xebc00e40918e32) (w 0x2be04880a5865e 0xbdc0a584470671 0x326210841d01b2 0x2ca098c8030831)))) (q (q (q (w 0x33c1e182170d76 0x2940988357065e 0x4c600e80af04c6 0x16b201ec03d0039) (w 0x1794307859500f2 0x3042e78615056a 0x8841228227011a 0x108420e8417033a)) (q (w 0x10041b9832f0446 0x30600e80a5015e 0x8842f2805904b9 0xcbc30a860f0b2a) (w 0x1034099c0af003a 0xafc16982d902df 0xf4052801d0182 0xc540648612807b))) (q (q (w 0x88c2e7861501c6 0x18641788135065e 0xd1405782630042 0xbd415f816e8043) (w 0x4c401080b7016a 0xf40bb838b025e 0xba4197801d014a 0x13ca010c0a5003a)) (q (w 0x1e201ec32f02ee 0x16b430a860f0fbe 0xb4c16c85cf1096 0x108420e82270832) (w 0x10041b9832f0446 0x8401e80af003a 0x7401d81cf014a 0x10440994021865e)))))) (q (q (q (q (q (w 0x29400382bf05a6 0xee197801d043a 0x17942ca825507d5 0x104c1a286150c1e) (w 0x87410781eb015e 0xf601d832f003a 0x1c1118779033d 0x83c01e840f065e)) (q (w 0xf601d832f003a 0x52c24384670aed 0xf203cc08d0842 0x6b201dc03b056a) (w 0x15f41dd809701b2 0xe54149861b0ac6 0x3c412281d101f2 0xcbc0b98007083e))) (q (q (w 0x36406883ba807b 0x8401d803d00f2 0x7405780a5005e 0x10dc2d6804305e2) (w 0x185c21f8610803b 0x16b2010c29f003a 0x8441c403b844e 0x88408a401d803a)) (q (w 0x7600e8135065e 0x168a010c1350f99 0x4a01ec24700ae 0x154a009c32f003a) (w 0x14fc2aa401d8fe2 0xfcc22d87310e3e 0xbc00e40438026 0x179a00ec01306e2)))) (q (q (q (w 0x74316861f0276 0x48c1a74079884e 0x18c0f981de812f 0x60c0da882e814b) (w 0x50440c40af81d6 0x4c40d83d30306 0x16b4017860c816f 0x3260c586188183)) (q (w 0x90a078c3ab0c31 0x4c1f140f98026 0x4c600983e4825f 0xf82099c01307bd) (w 0x4c1c341418026 0x5ce009840a82df 0x101a0bac0130709 0x4c177418b8026))) (q (q (w 0x666009823e8323 0x11a20cec0130d9d 0xe5c23a41a18026 0x73e009866a835b) (w 0x18620e8c0130cfd 0x4c25b418d831a 0x83e009854c8417 0x67a10bc3c90c31)) (q (w 0x4c22d419f872e 0x8fe009867c8433 0x153a121c013085d 0x4c393425d8026) (w 0xb26009855284e7 0xab2177c0130aa1 0x4c39642ad8026 0xc56009853085e3))))) (q (q (q (q (w 0x1a02193c3a90c31 0x4c1c443298026 0xd3e0098684865f 0x115a1a9c0130741) (w 0x4c171437f8026 0xe161cb83c685c7 0x1c421c3c0130e61 0x4c1ae43898026)) (q (w 0xe2e009854886bb 0xe92062c0130189 0x4c0ed43958026 0xe6600986c683b7) (w 0x1a9a092c0130249 0x4c3d043a18026 0xea600986be874b 0x19321d5c0130f55))) (q (q (w 0xe5c31443af872e 0xf061cb86d28777 0x1ad2106c0130419 0xe5c2ab43c3872e) (w 0xf260098686878f 0x139a1efc3970c85 0x4c3ad43e18026 0xefe1cb83be87c7)) (q (w 0x10aa059c0b30c31 0xe5c16d43e58026 0xb0e00982c285b7 0x206a1f5c0130999) (w 0x4c27044078026 0x103e00987a88817 0xb1a19ec0130679 0x4c04342c78026)))) (q (q (q (w 0x10461cb882a810f 0x20da1bcc39706f1 0x4c06d44138026 0x7ee00981fa81b7) (w 0x14ea20bc013109d 0x4c3ff441d8026 0x10861cb865e883f 0x1f12213c0130fc1)) (q (w 0xe5c2f9442b8026 0x39600980e4885f 0x902176c01305d9 0x136430c42418026) (w 0x10d600986fe8863 0x215a1c1c0130705 0x4c42644378026 0x10fe009885e8877))) (q (q (w 0x1cf2223c01310b9 0x4c06944578026 0x116e009880a81a7 0x7da0e0c3970381) (w 0x4c0fa41f78026 0x656009819483eb 0x97a129c01304a5 0x4c142425f8026)) (q (w 0x36009800c850b 0x5fe1cb801302fd 0x17fa009c0130539 0xbdc3ca429d90b6) (w 0x179c1b485ee872f 0xbbc17b825888d3 0x11d60f9818a84b3 0x96223bc36b0b81))))))) (q (q (q (q (q (q (w 0x65c06d425987a2 0x90c22c817d0676 0x1ce039807a832f 0x1ee0b787f902e9) (w 0x17bc2f687370b95 0x5d6058857c82df 0xa6a19dc7370b99 0xcec30144978a4e)) (q (w 0xf4c2ad433b8c02 0x17c42f585cb0bce 0x12de0c1820a8963 0x3c2266c183083d) (w 0x1b2c0c540f182f2 0xb141f8837e89b3 0x3be077886089b7 0xac443081e50579))) (q (q (w 0x14415e44df8346 0xfd405581d089c3 0x16542fc86111052 0xb4c1b988350fd2) (w 0x218c1ab82bf05ae 0x1c820e8c4df078e 0x4b41c881d107ce 0x7461ab81d10832)) (q (w 0x77401e81bd0f95 0x7ac24d8459077a 0x7441c2821f0426 0xf626f81830812) (w 0x165430880ab0321 0x13bc0cf82bf05a6 0x9dc1ab821f007a 0x137c0e8838501e6)))) (q (q (q (w 0x179426f83c70bf2 0x137c0e883850426 0x7441c281290682 0x158a01ec35709be) (w 0x16421d40a7814e 0x1fa42ca85e50fb6 0x165c2e083710c1e 0x2a4033880d0466)) (q (w 0x87c10981eb06ae 0x29a02cc21b025a 0xe4c2fc85950526 0x87c10d812d00b2) (w 0x16601e886306ae 0x28c1d8884b0835 0x12c11385f9047e 0xfec1b482a10afa))) (q (q (w 0x183c3f4861b0122 0xf443183570346 0xf1c430403d80b2 0x1140ba40598442) (w 0x18442fc838100cf 0xf60d1803d00b2 0xf40d180590e0d 0x1654051857c807b)) (q (w 0xf1414d40598bf2 0x11bc22885270a0a 0x1d82053c1b50372 0x19bc0cc40a982ae) (w 0x18ac2fd80ab8282 0x6f405540f38b1e 0x4a60d188608157 0x1842096c2a30b05))))) (q (q (q (q (w 0x2542ca41758702 0x7462d6819f8c22 0x30c12281cd019d 0x27c2b141cd82ee) (w 0x2340e6809f8c22 0x1c01e81d1043a 0x15f2003c2230b9e 0x5d400386110136)) (q (w 0x2dc04340078b5a 0x18c11285c106ca 0x18bc1ef85eb0c82 0xb6416b80070af6) (w 0x165201ec07d07a6 0xf2043c57d011e 0x88c2e7809b0442 0x1f404382d90af6))) (q (q (w 0x1ce408a8584807b 0x15e42bf84590306 0x173c1e982430442 0x161c1b282d7104a) (w 0x88c11285c1000e 0x21c03e82d90af6 0xf601d8007807a 0x15f42fc80b10c21)) (q (w 0x101201ec2d9007a 0x1e4c2ff40878162 0x162043c57d010e 0x1c2d68227007a) (w 0x11ca003c1d10542 0x6f40cc403d83de 0x161c1af8584811f 0xecc18e81408163)))) (q (q (q (w 0x1b6c29b860a816f 0x15b436582728283 0xd1c12c41cd86be 0x86e24a87088427) (w 0x1c603882d50569 0x10fa10fc8050c79 0x17c42f185ed07a2 0x50436d85e28683)) (q (w 0x18d41b086308283 0xe06119842c86af 0xb221c2c42f096d 0x9721e2c36707de) (w 0x63421643c789f6 0xc6a1efc83f10a2 0x20a077c0ef0366 0x16ca030c02500c2))) (q (q (w 0x198c07c41b3862a 0x1ae404043e78106 0x16b4179857c87df 0xfbe03183ee85e7) (w 0x12ac3a887d50839 0x9c22243f58432 0xc940994027805a 0x6ac2318080805b)) (q (w 0xfee1518688864b 0xe5209cc1390fe5 0xbbc35e86f70ee2 0x106617b8652880b) (w 0x1e5220dc1830649 0xb1a231c2550d3a 0xd9c12c42c787fe 0xffe1e8879084b3)))))) (q (q (q (q (q (w 0x1332109c3610425 0xdcc395447387a6 0xb61e6802c899b 0x3ca04ac095058d) (w 0xd7c0ca40f38932 0x4fe09f843c832b 0x119c25a84890106 0xe82163c7010486)) (q (w 0x1ff432a449980ae 0x195c2ec86030bde 0x139e3d8886089bf 0x862279c3d10591) (w 0x1aca27cc82507a2 0x1dd426444ff845e 0xf441e344c98ee6 0xc1c13543c787fe))) (q (q (w 0x145c24484c70292 0x1ab40a4426b8a3e 0x9ac19783030602 0x8140e4844a84d7) (w 0x12ac3b4838b07d6 0x3c0ef43018432 0x1c2c21e41df83ba 0x7bc005810a8607)) (q (w 0xf4c1c38407084e 0xc1e0da81b90306 0xcbe25184670101 0x180a1c3c22f0b85) (w 0x26c01d43ff8e26 0x18341b186168137 0x14361198476898f 0x146e30683710fd5)))) (q (q (q (w 0x97228fc1130859 0x60c1e9883d075a 0xeb618d80d10bca 0xeb41b482750c19) (w 0x46430a831b029a 0x46608a81188a4f 0x14be0d7867b0265 0x1a9430d861d0766)) (q (w 0x53413a84c701f6 0xeb4293831d01a2 0x60c08c83110636 0x4621d6c5e507a6) (w 0xeb42e7852781c2 0xeb42938860875b 0x149e0488616875b 0xd62298c2290759))) (q (q (w 0x84610880fb0a3e 0x44c35280e30665 0x33411581168667 0x14c406582110666) (w 0x3d406740cb875a 0x10b4188831b021e 0x32c29883ad019b 0x3d613f81f68197)) (q (w 0x43e1af83690a4d 0x79e1d681e70579 0x6ba064c0c90561 0x97419e8453073e) (w 0x95406483d3055a 0x53413a860d06d2 0x10b418d861501a2 0xeb407e851f019a))))) (q (q (q (q (w 0xb141f885310b9e 0x18740f3860f0c22 0xa8402540c98196 0x32403e85310197) (w 0x3241c085ac8193 0xe4430b40c98a62 0x4ac1ca831d06fa 0x49c2048259078e)) (q (w 0xdbc07e8615022e 0x184c2e780d907a2 0x302066c5c10192 0xf9400b8275045a) (w 0x1704352861d07da 0xe540ad86e2822f 0x17041b780c10822 0x8842fc412787a2))) (q (q (w 0xba428b86110b5e 0xf940a5882508fe 0x3641b7860d024e 0x185c19f83450b82) (w 0x20a093c1170222 0x1adc23385ad000e 0x121c03782b500a2 0x52c41283f70382)) (q (w 0x3640ea836f07ca 0x45c08881270a02 0x184c07e85cf019a 0x8a408c85c10192) (w 0x7a415e40078232 0x3f41f2883b107e 0x1c08c818d0b9e 0x3362e080c90c26)))) (q (q (q (w 0x45e1c1831f0c2d 0x30415881790905 0x8b413185c10b9e 0x1c08c818d01fa) (w 0x186a093c0c90c26 0x45e14a86a5022e 0xa44307806f006d 0x45c30e811107e2)) (q (w 0x33423f833f0a2e 0x9d400b83e50296 0x3641b780fd1066 0x1c08c818d0b9e) (w 0x18342e080c90c26 0x53c13a4007824e 0x173a01bc0070c1a 0x18c20380cd845e))) (q (q (w 0xe5c30a81130bca 0xf4441282ef0a16 0xdc1b6800701fa 0x44630780c90c26) (w 0x1f4089c1a30195 0x17940c680ca822f 0xac208cc07d00c6 0x6342f282f102f2)) (q (w 0x3f408c81170b9e 0x324309803706da 0x184c1e68560822f 0x1f6c428883e8233) (w 0x32408c8116824f 0x44400381270c1e 0x7d422780d2822f 0x184c1b68007024e)))))))) (q (q (q (q (q (q (q (w 0x34e30780370192 0x179430e81f307dd 0x186c0c687d7052a 0x34c1ea83cd0b9e) (w 0x9408881170c22 0x32430980fd0056 0x1c093860f006e 0x44611985ac81a7)) (q (w 0x1a069c00701a6 0x101c43041178466 0x8bc11585cf0bca 0x34c08b85ad00fe) (w 0xdb400380fd024e 0x1fe0648613006e 0x89415e807102e9 0x1a069c22b00e3))) (q (q (w 0x14418a41178456 0x1fc2d680d3057a 0x1c01b861306da 0x8bc273412b8192) (w 0x1c08b812b029b 0x1d64275412b8192 0x18441a28617063e 0x1f9c19f86a50c36)) (q (w 0x4ac1fe88451086 0xdc00380d3022e 0x1fe03f80c90c26 0xff419f840d064d) (w 0x8cc03f40d3907a 0x7f42ca407f800e 0xaf4028806b0742 0x3f4174861d108a)))) (q (q (q (w 0x1794309803706da 0x324003806f029a 0x173c20382b08257 0x7c40bc85f90446) (w 0xb7406983a105e2 0xad4028806b0b2a 0x17940a6812b057a 0xdb400380fd00de)) (q (w 0x1be0648613006e 0x34e15a82d70f79 0x1c4041412b80de 0xb2423382bd00a2) (w 0x1fc309803706da 0x324003814d0b5a 0x4ac422406f80de 0x1be003822b00de))) (q (q (w 0x1c630983d50199 0x8cc2fc86990b59 0x1c41648467044a 0xdc1b681170bca) (w 0x183c03f80c90c26 0x1c6003806f024e 0x7cc1d080630221 0x446309836d0232)) (q (w 0x8ec15282930419 0x2741d082f50ac6 0x1a5c031808d05e6 0x179416484670b5a) (w 0x187416c82330bf2 0x17e420b85950222 0x1794309836d0232 0x1c43088117044a))))) (q (q (q (q (w 0x1fc037860f024e 0x3f40648007006e 0x1c62718812800f 0x1fe1de86a1011d) (w 0x2762fe80630bc5 0x7b40f780e702cd 0x32604785190952 0x32c308809b0af9)) (q (w 0xa8404dc2270446 0x20f41e386148197 0x88c1108861022a 0xc5c309831f01b2) (w 0x185c2e080e306ca 0x9140bb816b01ee 0x186c11180cf042a 0x13602680bd0546))) (q (q (w 0x183c16280630cb9 0x1dc430861d0306 0x2e40f5821d0bca 0x186c02681710186) (w 0x88c2d686110546 0x88c2e7809b0196 0x13606581d1011a 0x32c026809f0b59)) (q (w 0x1de0ba804d844e 0x26404dc2a10af9 0x26602685f90b5a 0x147402c407780ee) (w 0x26a02cc04d008a 0x1ac2fc85950146 0x17e202cc04d00b2 0x19e026861100ce)))) (q (q (q (w 0x15f204fc07700b2 0x17e42b182a1015a 0xbd2056c067009a 0x1872046c08d0166) (w 0x28c33b8595016a 0x17e430d851b0112 0x13414f808d0462 0x22638b82a10afa)) (q (w 0x1f4c21c86890c25 0xa4c14f85610c2e 0x27c02682a10112 0x1982033c0ad00ce) (w 0x19c04c408982f6 0x19e026806702ea 0xbca019c0330b81 0x124430408d809a))) (q (q (w 0x2340338059104a 0xae416b861c80b3 0x21c382806b07e6 0x134046805906f6) (w 0x19e022805980ce 0x19c0ba82a100b1 0x8b403b404d809a 0x219c2e7404d809a)) (q (w 0xe1443040598bca 0x146c02c87c90376 0x179411385f90b9e 0xc413a40598462) (w 0x682018c22d00b2 0x1d3c1e4405986ca 0xc7418c40678652 0x1024279406b81a2)))))) (q (q (q (q (q (w 0xc002834e80ef 0x3c008833c8007 0x3e07587f4800b 0x20a008c1f30eb9) (w 0x6fc2e04005800a 0x23618e8756810f 0x2ba04cc6710c5d 0x28e3e5809f8472)) (q (w 0x2b604c86fb0c8d 0xc74098867b0e11 0x1e0038342815f 0x16ec2d383770b71) (w 0xd9c32a40b38b56 0xd9c2ec40b58c9e 0x1ccc04f847c8173 0x9cc24f82190956))) (q (q (w 0x173a061c781017b 0x175a065c1f300fe 0x111a067c5db06c2 0x7cc0ed40e38b62) (w 0x1da43b640f78b7a 0x52c40381488223 0x49e3cd879e822f 0x322095c3cb0c35)) (q (w 0x1ff432340c98306 0x1d7c33b41318baa 0xf2c2b041498bea 0x19840f983bc8297) (w 0xf8a0a6c6090bbe 0x3bc02685e50256 0xdc43cf414f8c1e 0x60c0de832482d7)))) (q (q (q (w 0x1fe0f9807e82e3 0x18520b5c16b029d 0x5de0a783690d4a 0x18c0de80cb0bc1) (w 0x32c20d85ce8197 0x17e430d80630852 0x53c0b585e502ee 0x32e30780ef009a)) (q (w 0x18ac2e887fd0c59 0x17da077c5fb0bce 0x53e2fa878d0cee 0x18320b5c78f0f3d) (w 0x83c30840cb8196 0x18c1378277051a 0x1f32065c0cb0bca 0x3840bbc26f0522))) (q (q (w 0x4ca0e0c07d02f7 0x54c18e874d0cde 0xecc1e58393071e 0x1d3438d813283a3) (w 0x151c2a284b50cda 0x7cc0e883450316 0x183a099c3b30796 0x34405740cb8196)) (q (w 0x32a057c31b0622 0xf743cf40cb809a 0x17ac2f8836304fe 0xf720e8c5e70bea) (w 0x743cf41d58eca 0x79e092879e83b7 0x1104255845f024d 0x32e065868883d3))))) (q (q (q (q (w 0x17d43c683770bd5 0x7f6031820e83ef 0x37a106c3cf0b9d 0xb340c840df820a) (w 0xb3c2a0421184f2 0x8562fb85910282 0x18b419581110e65 0x4460d0802f0052)) (q (w 0x1e620d0c243096a 0x64404082e10ece 0x994015845f0d52 0x1d3422184ab0966) (w 0xbe43a1408183e6 0x1d9c27b84d5043b 0x110c014814303c2 0x1484365819d0596))) (q (q (w 0x10f425584ad093a 0x7cc21483350552 0x17dc1d986728287 0xa043c685f5077e) (w 0x157c35285eb0bce 0x6f40d5419d8f8e 0x7cc22142278306 0x178200fc01f0cc2)) (q (w 0x73a115c7330a32 0x8720e7c5e1037a 0x92425f84d109ea 0x11ac10882e10596) (w 0x12cc29086cb0d52 0xecc3a684ab095a 0x73e1fc81cf03e6 0x8ac0e7808105cd)))) (q (q (q (w 0xfe41df807d003e 0x163c361862c803f 0xbf400f80818ba2 0x6a00fc0cb0552) (w 0x6d4251844b08ce 0x58c0af83f9013e 0x15bc33086c302bf 0x6f437e41638bbe)) (q (w 0xca20e7c5e10306 0x1f1c2e742118502 0x8740de875c843b 0x58c1df81cf03e6) (w 0x1f1c0ce86a5003e 0x6f436141cf866a 0x73c17282e7043b 0x1a9400f816300fa))) (q (q (w 0x20419a87c7033a 0x7e352819d0f8e 0x191432386cd0021 0x15bc1b884368103) (w 0x68400e41638c56 0x10da0d0c3f906e2 0xb6c31681590286 0x7c0b181a10aca)) (q (w 0x6741fc86a50102 0x1f1c1df80cb05fa 0x50e03e80d2803f 0xc0c02887890a71) (w 0x1e240b9416383e6 0x12740b3853f0246 0xcd4075809f036a 0x1b0c02881f307f2))))))) (q (q (q (q (q (q (w 0xcbc0a6416382c6 0x4942ef866102c6 0x58e1fc83bf0c56 0x173c0de86c30c39) (w 0xe42f2814302c6 0x32c1b987c7003e 0x1f1c2f281430102 0x20f40e8401f8196)) (q (w 0x17d41e581f68073 0x13bc01587f68103 0x154029876b088a 0x594225820f00ea) (w 0x23c07c820303fe 0x204217859104be 0x17d401c85cb0f1a 0x17c42f385eb04fe))) (q (q (w 0x50c0654039803e 0x112c195831480a7 0x7140e4802903de 0x1d9421f80590b8e) (w 0x1ac1d4405587f2 0x9fc0ad81f308aa 0x1ae01786590cc2 0x1d9403583cb0341)) (q (w 0x30a035c22f0b82 0x177c32c866106c6 0x196a03ac3bf07f2 0xcd403a87d50022) (w 0x7c03583bf0ab6 0x1ae029803907f2 0x2f4256837509b1 0x8bc2e880ef01e6)))) (q (q (q (w 0x18b402a81f30b82 0x189c31583c105b6 0x7c19a805300d6 0x79a035c03907f2) (w 0x1d632283cb07f2 0x2062ea86cd0f2d 0xf2c121849b00ea 0x1904322862106c6)) (q (w 0x7c01c83f900d6 0xe60298216803f 0xdc1a1401f803e 0x1f9c2fc801f04c6) (w 0x7e02680cb00fa 0xef40a685410bc1 0x107422c855900ae 0x170201bc3bf0486))) (q (q (w 0x11c0a4406b81c2 0x11e03e80d30bee 0x4140f981110741 0x12ac0d086250c5a) (w 0xf2c2e084090432 0x34c023861b01c2 0x11e03e80cb003e 0x6d4081821102cd)) (q (w 0x11f41c4874b01d6 0x19840c1881d03e6 0xdcc2fa85df0c8a 0x86425584df01de) (w 0x11c00f8409077e 0x32606485e080eb 0x1da40fd81c902cd 0x49406483b308fa))))) (q (q (q (q (w 0x86429f84ab0422 0x4c4115825d08a6 0x3bc26f8075029e 0xdcc065807d01a6) (w 0x11c1df82190956 0x51a023c01f0812 0xbc0ad807108fe 0x18ac32286590b92)) (q (w 0x9fc0ea40758b82 0x3262f385eb0be2 0x3ce20483cb0249 0xf2c07980550c4d) (w 0x8bc2e080750192 0x156023801f0812 0x8da03ac4090961 0x3261df85db0faa))) (q (q (w 0x102406483bf0ab5 0x1e5c2e840c9803e 0x97422980c90b1e 0x20400f8409077e) (w 0xefc12e845300ea 0x7c204804700aa 0x34c36185dc808f 0x11a40b58763037a)) (q (w 0x32c03e80470972 0xa1a023c04d003e 0x6aa02ac5fb024a 0xecc0fd842b036e) (w 0x14c30540758306 0x114c02a85cd00ea 0x864271853f04ba 0x180c0d685fb07d2)))) (q (q (q (w 0x7c20485e30c12 0x11e02680470bfe 0x11a03ac10303b9 0x7e2040c07d02f6) (w 0x8fc1e48121076a 0x1e341948519011e 0xf2c17e85eb0b96 0x173c0de80ae8193)) (q (w 0x20406480af8796 0xdcc30d817f096a 0x206344801f0812 0x3260e0822f0b89) (w 0x32430d80af0bc9 0x13400f80470102 0x50c10b40478bf2 0xe602380388103))) (q (q (w 0x6aa023c0d3042d 0x19b409783b101e2 0x1ff425584af092a 0x179423e861c815f) (w 0x12ac150857d0396 0x186c02984090432 0x14e00f80390256 0x162064c02f00b1)) (q (w 0x3c603e85f10f82 0x20c09f832b0ed9 0x7c0b5805281e7 0x14c0d6805480a7) (w 0x32c023801f0812 0x1a240e0804d00fa 0x18541b4803680a7 0xb4c0a085e50c1a)))))) (q (q (q (q (q (w 0xe406582bf05aa 0x7e00f840900a6 0x187415b805100fd 0x1794174861b0b9e) (w 0x14c01c80cb003e 0x7e03e80cb008e 0x17e201bc1bd046d 0x24401c401f803e)) (q (w 0x22200fc01f04c6 0x1a2201cc7d5037a 0x126200fc04d003e 0xd9c1f1404783e2) (w 0xbac2eb85d30bb2 0x1a9400f83af0c22 0x102411b40538bca 0x18c1924055837a))) (q (q (w 0x186c0de80550c66 0x60c352801f075e 0x175a029c5e500a6 0x50c02940558172) (w 0x17c426681f680a7 0x7c1d785f50bd6 0x19a2044c82500a6 0x2094164846700fa)) (q (w 0xf8c2e940b9875e 0x1a4c01b801f075e 0x7c1d788250172 0xdc1f1862e806f) (w 0xde044801f075e 0x170c1178171019d 0xdc3e8835700c6 0x14c00f83af0112)))) (q (q (q (w 0x14e11785de806f 0x192201bc143006d 0x89c2eb408981be 0x25a05cc25d08a6) (w 0x1e7a04bc18b0392 0x2f402940cb8f4e 0x198408a813500a7 0x37e19a83c30bea)) (q (w 0x1782088c7c7029d 0xecc23a40a38146 0xcfc11583450146 0x44408a87c7026a) (w 0x86429f833501be 0x90c22c825d08a6 0xdc1e1801f075e 0x2941cd873a8147))) (q (q (w 0x12b424e84d70d96 0x203a052c1f30956 0x8bc0a684a30d52 0x17d4330863900c6) (w 0x78415d817281bf 0x12ac256849d0d96 0x14fc3ac81728223 0x8bc2ef809f093a)) (q (w 0x3f4088847d0e9a 0x37c19f8343068a 0x19841b781f30b82 0xf0c00f864f0bea) (w 0xdc30e409f866a 0x1da40e4810a81bf 0x294376800b0236 0xb1415786b108ae))))) (q (q (q (q (w 0x2e0f983b300c6 0x2ac25582ff0435 0x18c42e981bd0ffa 0x2a052c1f30766) (w 0x37c34980a50276 0xcd41e1801f075e 0x179401b80a3013e 0x2c03783428017)) (q (w 0x1fc11785d48017 0xdc32386450132 0x18f41b785c10bd6 0x1be051801f0016) (w 0x44423e822f0d99 0xcfc1a1834501fa 0xdbc0f985c100de 0x2c2f5863d0c8e))) (q (q (w 0xdc1e1801f0146 0x17b41d9835a8017 0xf0c2fa85f10bee 0xd2c129828a80df) (w 0x10ac18087b306fe 0x124c24684cf09ba 0x53a03fc48f0922 0x10403f81890346)) (q (w 0x14943b4802d0746 0xdcc25a86a90a66 0xf141a9821904ba 0x1d54037817f0766) (w 0x17bc2fb85ed10a6 0x1061e183af0bea 0x17840c181bd0415 0x1984394869300df)))) (q (q (q (w 0x2c02083c3075e 0xce203fc01f006e 0x101204fc103069a 0x17c02d817d01aa) (w 0x17042e4843b0712 0x6c0b340a38caa 0x8bc2ef81b50896 0x3ac04f80a3026a)) (q (w 0x1ccc20e84670e1e 0x2d403b82f70da2 0xf0c1d7864f0caa 0x10403f81f306e6) (w 0x28e00f80370016 0x14fc16681c5012d 0x86439983db083a 0xb4341409783e6))) (q (q (w 0x7240fd85d7014b 0xb3416581bd038a 0x107404b85330a7e 0xecc0f9821907b6) (w 0x25c10e8054812f 0xdcc03f80a30d26 0x2c02083c3075e 0x198202ac01f006e)) (q (w 0x1a54330806f0d26 0x13b43cc406f875e 0x19642b68195068e 0x14fc28b864f0caa) (w 0x194a03fc6950432 0x29432540978362 0xb2c091809704a2 0x1da41ed818b059a)))))))))) (q (q (q (q (q (w 0x11f4075807f0766 0x14fc03781f30e66 0x1a5410c84ab0a66 0x7c1d7804100aa) (w 0x10600580370786 0x3ac12d82990d05 0x15043b4802d03f6 0x14cc29f870f083a)) (q (w 0x7cc39983530956 0x191c1d9835d0da2 0x17ac322863d043e 0x2c02086370c7e) (w 0x7c1d780370786 0xce4362833c8017 0x144c295829b03ae 0x14940f681ef08a2))) (q (q (w 0x39c1e3402d84ba 0x10741f5802d01da 0x76418a403785ee 0x7bc228852b0536) (w 0x10612e852503da 0x5202ac6a50c39 0x208417480730526 0x15f42ca82d90176)) (q (w 0x5600f807d02d2 0x1704163802f0121 0xebc0e58239002a 0x7c40f5800b003e) (w 0x114c3e580cc802b 0xcf2037c3af04ba 0x41422887850e82 0x167c2ce807385ee)))) (q (q (q (w 0x15ac039856880ff 0x55c03f82d9017e 0xfac03785c102b2 0x7c40f681ef002a) (w 0x1541b9861b0016 0x7c1d786d10e1e 0x8bc2ac40158bca 0xebc16484670e46)) (q (w 0x1fc09c804680df 0xdcc03785c102aa 0x7141c582c908ce 0x11e1d7841d0392) (w 0x3342e081590ac5 0x23c02382d9017e 0x1c3c2f280150716 0xebc10c86d10956))) (q (q (w 0x15430d800b003e 0x5438c819a802b 0x187402a800b003e 0x165416c8034802b) (w 0x11e0e5809a806b 0x11c30b84390c25 0x7c00a861b0016 0x3ac1304015907a)) (q (w 0x1ccc23e85410316 0xecc3b485e503e6 0x864255853f0c36 0x541f6801f075e) (w 0x4ca02ac33506e6 0xdb4048406f87da 0x2c00f80550c26 0xebc023841c80ab))))) (q (q (q (q (w 0x186c2f281f307da 0x11e00a801f0016 0x11c0cd828d00dd 0x7c02a861b0bca) (w 0x14a005c0150016 0xfb43c085c1066a 0xc22029c6590bea 0xedc26083210826)) (q (w 0x7342a1819504b6 0x14c32a834705ee 0x1ba427e850b01d6 0x7cc2918733083a) (w 0x193c2fa86590fa2 0x17c2029c3ed075e 0xecc1f685ed06b6 0x6f411780ce80ab))) (q (q (w 0x11c00885c300a6 0x54005805300aa 0x164a005c5f9003e 0x14404e80570efa) (w 0x183a00ac3150bc6 0x11e27085e500c6 0x940b2816102b9 0xf343094025903a)) (q (w 0x11c30d801f062a 0x202023c5e50fb2 0x85a023c0470016 0x8bc0bb40538802) (w 0x1f3a02ac0cb00fa 0xcc202ac0550d26 0x1704146804f06aa 0x32c02a822f070e)))) (w 0x7c005804710c2 0x2c029861d0c36 0x17 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(1,517972787932028935),(2,47522375595469486639536573279769837579),(3,235),(5,1116998273186660383),(6,168800327113330290232004987473045049655334),(7,11142328847818815782953),(8,37783396492972694656450592),(9,309520677080892674677219385375),(10,5131925054918510352403691057971231),(13,14352854951277199876113),(14,36876591285657796515979290),(15,1117019714067316767),(16,113810057855023),(18,1360506089165131395720945344581504200211554310),(19,1751943688910684175),(22,270891887467656997224095594552308821070741023618457640),(24,10671595665),(25,132505043869742),(26,42041399210952730052031449113177620508),(27,270891887467656997224095594552308821093259021621067808),(28,343045836792533022413230432043712215719991),(29,1581086),(30,276878198174164375577057872769414843562320489221603368),(32,11327998198126752551827961953576782128197493063711),(33,2535593389066406164736285002391578),(38,33),(39,128658296397871),(44,36876591438780183846576142),(48,10551947481160811274251),(50,1824007880823758854),(51,4888496506250583167825315270950944),(53,15503646766),(56,1855545175393820704),(58,94905178327220524782338093),(59,1927669291093442663),(60,41875103942605961650535457626578477082),(61,61146921975066266677517461295383052332),(65,1288047087694594062),(66,157232310509582),(67,623994323982949549588187930656),(68,3367731067491098289204029980762485136189415468),(69,131957100494959),(70,70424098393605956467810336),(71,11806461178467179749408),(73,105563585519647),(74,35667370399226972348866589),(76,8265123232001669980187),(78,8043645209524696244251),(79,896306371875979284963266093101),(80,29319845736432572427624479),(83,2268361299213629913678401214630472497481606433915556782124),(84,32702437340622753242139985522914085946076065792038),(86,343041848662213785122819237991125008777247),(87,2535600817613483694066713561063456),(88,1080992563630825496),(89,41210936123061255501018888722165530654),(91,113647623789529972868014136),(92,38218996579458139895627316823302086715),(94,170161456581014044388052876174899624132640),(96,113260301246479),(97,170161456581014045294894999489344707158048),(98,911232676665532743879649370157),(99,222104838832168),(100,36876591438797777039261727),(105,139102919278750),(106,31131758528153741401669642),(109,36876591452328371358941234),(112,15503646895),(113,188589250708901356626561219279307375149076655101968414),(114,4665508871870804225405733560909856),(116,108203214782563297027104809),(119,6490995069909336106780441988153376),(120,4868288392392138627511485523558431),(121,3568530340386272271626761501819073979379466246),(122,66192858024954202385801230),(123,41875712355464486981989244915060834334),(124,1441187618644951072),(125,16712081639),(131,32340684347767820887670790),(135,15100403819),(137,15100788791),(138,15772106926),(139,6125881982250684582246944434601998),(140,15436882039),(146,4501537022175023988767),(147,86444948020647964447080479),(148,12483182647),(150,136904633532440),(155,52178486683627208446127590441239322671),(157,309520676490623888115099762719),(160,1135012671697158205),(161,139102919278623),(162,11142342363015744405542),(165,15100469363),(168,792729753094307879),(175,156547502373078561719684839349417968656401),(179,33851841631294956146851856),(182,138554170097787),(183,7261682063565781206096727329161263),(186,123158188507169),(187,132505044107422),(198,12550856818),(199,9335106467317379678331),(200,1585320401323032608),(203,2474746160255451221013489789607983),(204,1441187618913452064),(205,128658297176175),(207,123155771564063),(211,710615365872289090911743508506),(217,554644894671262180227951099930),(223,623994323982949507254440026144),(233,128655343706227),(237,55312857784391458760155162),(239,11585104750433446281227),(244,3711960759423111458087899108737055),(250,36876591425293574220275731),(254,3579078221850168524831),(261,4501537039218058387506),(262,12214804599),(265,37783433386487233576230954),(266,5111642645316113074090306804916282),(268,227057339383918),(271,1053968771675185248),(286,11806479192865622130736),(288,7870515857365382818178954634428448),(289,237502699847790),(291,9150639005135377096734),(300,4501523527323087593514),(302,230905630081134),(308,272370990074094800674102657038),(309,2413886550532687705404740697710606),(310,12322780866295170981919),(313,228706606825582),(322,960679252996279167197676568593),(324,132505043984529),(330,16980582514),(333,61816606602597945616106508825640992818),(334,5111761499046008215244605474856992),(339,16644833463),(343,2535585955985303143781221217329166),(344,1458290),(345,856691383370994500845236084767),(353,12986944727088460570656),(355,261357130915813159593694875988565321572366),(356,235303676592238),(360,1032479775902164654429017956383),(367,4612217503663067455520),(369,3579082725447983947802),(372,16980386011),(374,157786428899360),(387,11145232427238905824151033183631261897580196651034),(389,309521886412797394347226832988),(391,59822521210100598451419113466395688998),(394,4501537039216447578138),(403,1998962),(404,4501537039220810055712),(406,36876702141797263219490848),(413,7261682063566002567025611843829807),(414,36876591425302374742835242),(416,39881505303181510709033325325967548448),(424,60486364449180741304786930597185806368),(444,579425458704267022670225735730),(452,4353913519544891490351),(453,36876591425279282448302112),(454,1581110),(460,4501469454986541129742),(466,11806208971389213605905),(469,4243246565901516333082),(477,1035941171979771982),(491,15053083661530871676982),(495,1040451373240377458),(496,302093036955887879617400537105),(497,4353927047386203684895),(499,19647110820264355939172366),(501,36876591425279282179866656),(506,337599988720117794183866749881340452528160),(509,16108019865),(511,8633941019883402027051),(517,11806208973589243494429),(519,792356585258722879859044245536),(524,8855491060922825105507),(526,36876591425279282448367648),(527,36876591411765184360210458),(528,6369300574202904886927544151261210),(529,264946977058585738679398121486),(531,35667370372187780586659854),(534,15503638702),(536,309519467786282299260091490318),(537,309519165923766780676683456544),(538,792356587177400500631468638240),(541,302093036956077033001578782746),(543,36876591438790081061969952),(544,11806740428032691372064),(546,213856219643910),(547,20771662180298961502388160993769775136),(548,216055242899462),(549,213308745809960),(550,222652312666118),(553,3449143),(555,309521886338902304170252255258),(556,3547451),(557,36876591438811523149332527),(558,3318043),(559,3383583),(561,495511276319016552322296805891542046335052),(563,3514655),(566,218256548134952),(567,220455571390504),(568,14462787851172166025270),(569,36876480731300742438445082),(571,11677851755),(572,3186987),(573,3219755),(574,11806479192865622130720),(576,1035941176207663182),(578,1053968768856678506),(580,3547439),(581,1842034374364004401),(586,3383607),(587,66468904587845151171269833536622198834),(589,3547447),(590,3383611),(591,3416379),(592,11585037196439035658266),(594,886400735498758529246915125295),(600,4868332964280543470781527675584544),(602,3547457),(603,36876591447822019529736247),(605,218258695880776),(606,3219811),(607,222656742391880),(610,113810124955694),(611,16107815023),(612,343043510197208524731801402103074946015246),(613,3514703),(617,3318099),(621,37783285790007848596013088),(623,6490995069910369124448569723273248),(624,1794075),(630,13577312604388663763017),(632,1053968769527701568),(636,1860106500589863015),(637,3449191),(639,1135033561679626359),(640,1695759),(643,3383659),(644,1080943079768596527),(646,10671218795),(650,1842040971433844776),(652,36876702105743724370067488),(654,123709756252314),(658,3449203),(662,15705358447),(663,36574359997418663060062246),(670,8043618185727237677083),(688,1843320),(697,34155991763780352463994912),(699,1288072927291637791),(723,9150449851754554531870),(731,1053968767246000158),(738,131957100232815),(739,36876591438790081330405408),(785,8855419053355559501905),(818,8486340029205837258813),(819,1288079525166710815),(822,3449209),(826,1585320400517603359),(828,16913400043),(836,16644964583),(837,3547423),(838,11142297321521979711530),(839,11806425149669892284448),(842,131957100691567),(843,10551947470165694996494),(845,11142315338119512449038),(847,272361317486802147735217848334),(849,127558852468911),(850,16980517099),(853,1445708812069117983),(855,96718529974000387191210001),(864,109412398870107956041179215),(865,37783174906860530037088288),(868,8634112159971199967296),(869,3416445),(872,1873603006290641006),(874,3416411),(875,302093036956031999753815719961),(876,1080992564033478686),(878,8633787858466026315806),(879,111225787599529898595065903),(882,623987673341081865379327246368),(883,8486340030308973068315),(884,3481969),(885,100610615795727),(887,8486484158686758821927),(888,1918659564040838266886),(889,9298275992726473170974),(890,3416435),(891,91277958146518317667762190),(892,9150639008432972570679),(897,1035941176476033082),(900,11437499272096421175334),(903,3416427),(910,940931148534693687421135396896),(914,13356005721448725102666),(916,1135035764393869423),(919,37783433399996382519230493),(921,37783285789990254262222880),(927,96718234826095207838384153),(931,1823983689688825871),(932,792349332072929274772731658272),(933,37783285789990254262239274),(934,11806479192865622065184),(936,11806425149670160719904),(938,1053968769125048378),(944,487304290244322318466603540218389549350950),(950,1747432393037717551),(951,1824007878944710662),(955,916112505662633731795905372215),(958,139102919041178),(960,37783285803501053144326176),(961,8855364996965891448886),(962,13355929156955920621615),(963,36876702119254523252170784),(965,8265069173412978876431),(973,86441553765684210439553055),(975,1499182),(977,1892391),(982,106695747289250943006408735),(983,1139540462795194525),(984,126456051982451),(986,1080990362393010288),(989,9298212957725321977899),(991,8855491099955487432747),(992,7600896314764337471503),(993,1053968764628787306),(997,1396179110363332663),(1003,1499200),(1006,1499166),(1010,6125797787819870336855373083172906),(1013,1302574),(1014,1531950),(1021,10588913037351588585514),(1022,96718677800160054364004384),(1024,9298023770806375309376),(1032,9298140911124588765262),(1034,8855364983772758269967),(1035,8855419042361449373723),(1038,20273120532423885284956605048982601759),(1041,35665710003086612272193550),(1046,9298239982621621100591),(1048,1080990367291924544),(1049,1704014),(1050,16711999600),(1053,15704932475),(1055,15705260155),(1056,16913350779),(1057,16711630971),(1059,8855274878243026100282),(1060,1080992565912526906),(1065,8634112156672665083962),(1066,91277847448039477437923375),(1068,41875347376087046700575975576000913440),(1072,12483739762),(1073,16174211127),(1074,15436013623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577733,get4 s2577733 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577733 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2a023c2d10959 0xbc264400b809a 0x3ec00540538c5a 0x1be04c81b280ab) (w 0x1ce2e783d30652 0x1fe236851106a1 0x206306827f0c2d 0x71c0e1807f00f5)) (q (w 0xf9c37484ab01fe 0x56c232845f0d3e 0x19042be869704f6 0x17ac310862f0132) (w 0x8bc2e080810f16 0x15417e83d900fa 0x188a03fc00b0546 0xf4c03783d307c6))) (q (q (w 0x1f403f85cf0962 0x1be02a800b1086 0x170430887ad0ce9 0xf4c194407f845e) (w 0x1f403940818a7a 0x2c037807f1086 0x19040f981e880df 0x17ac310862f0c8e)) (q (w 0x1fe0b280f880e7 0x10c2048c8470bcd 0x196c11785c1102a 0x11c220409780fa) (w 0x25c13f862d03e6 0x1a8a023c6230122 0x1f942b985c1063a 0x1c74102810d0916)))) (q (q (q (w 0x1b2c22080610d82 0x12d4244868b0a0e 0x13bc27184e505f6 0xf5c0c884bd08f6) (w 0x17c426d82c508e2 0xf6403e85f70bce 0x68c17e800b1086 0x1aac220409783fa)) (q (w 0x17a431d863503e6 0xa540398047012e 0x11e005805500de 0xb7c039c1a70ccd) (w 0x25e031827f0cb6 0x111c316806300e5 0x25c313862d1022 0x1ce3c186230122))) (q (q (w 0x90203fc1b900fd 0x111428180c7018a 0x17602e871d0ede 0xb8a015c02b0109) (w 0x18403f802b00ba 0x12d434586e90d96 0x64427784e909ca 0x179c2f885cb058a)) (q (w 0xf640fe82fd0bee 0x183c421829500e6 0x11c005805500de 0x199c0d383e280bb) (w 0x18bc04c86470baa 0xa54023805d0bd6 0x9b2023c00b00de 0x11e422281090496))))) (q (q (q (q (w 0xcdc231811f0a1e 0xcf438782c300c2 0x7d427184670996 0x13e403b82550da2) (w 0x179c42985ef07a2 0x17600588430bda 0x18603186eb0845 0x1c3c159839d08c5)) (q (w 0x1184093406f8daa 0xb0425d851100de 0xdcc42187c300c2 0x210c13c827d03b6) (w 0xeec18a406180c6 0x9a2037c00b1086 0x18c3e182550dd6 0x18c037806103b6))) (q (q (w 0x210c20086a500ba 0xb7a030c00b06e6 0x1be2f685f707a2 0x18b432883d103b5) (w 0x1ce03780631086 0xabc02186eb0775 0x18c03981f3058a 0x10e005806100de)) (q (w 0x14c3cd83050ff5 0x195c27f85c10f76 0x1872029c6510c5a 0x11843334061852a) (w 0x179403081f305a2 0x183c00580470086 0x56c13580f08087 0x17c42f3807d0f82)))) (q (q (q (w 0x210c2f680910f3e 0x1c430b40618016 0x1704306879b08be 0x10c0238061045e) (w 0x3240ad826a80c3 0x187c31a879f005e 0x2c42186310c46 0x1844023804300c2)) (q (w 0x18603785e88087 0x6a40a980fd02a1 0x60c183881d0842 0x1e42f0862d0b82) (w 0x109c031801705be 0x90c22c825d08a6 0xbc0da80f280df 0x18ec05e802b08fa))) (q (q (w 0x864255861f0ba6 0x90c24482c908ce 0xcd4352806100de 0x12c2017c8430f62) (w 0x1ec41f1406f9086 0x94040808280e3 0x187c2e986350056 0x1ec416484670c46)) (q (w 0xbc012c06f00e2 0x10c023800b1086 0xac02188608057 0x17420080608057) (w 0x183c03883730bd2 0x11c0058843004a 0x282012c02b0086 0x12040298255058a)))))) (q (q (q (q (q (w 0xa541f185e5090a 0xac012860f0bca 0x39402180470016 0x9603e80470086) (w 0x15433c402b8286 0x384043402f8056 0x1542f2802b005e 0x1704270801c8057)) (q (w 0x184c30683d1045e 0xac00580251086 0x4140f984568057 0x18741d88051057e) (w 0xad406981150c2a 0x17042f28327057a 0x2c421807d045e 0x1844012c0250056))) (q (q (w 0xbe05e86568057 0x1942021c2a30095 0x1f402140478e96 0x5b2015c02b0016) (w 0x894216404b831e 0x88c43040538446 0x1761d880da80ab 0x2182030c44d094d)) (q (w 0x1942037c22307f2 0x36437380130efa 0x14403181af0dde 0x1f411184730306) (w 0x14c432825d08a6 0xe342e0847700aa 0x89408a8615044a 0x1652009c5e500de)))) (q (q (q (w 0x18c02b860f0a3a 0x14e2f2831500a2 0x78a006c00d0949 0x11640be81970556) (w 0x343c240558486 0x1b743798776801b 0x15e43285a90b6a 0x1712031c1350469)) (q (w 0x4d4216406f826a 0x1ce09a817680e3 0x16b2009c0130075 0x1fac01dc0130016) (w 0x1e600985f880ef 0x184a03ec0310281 0xc42af408186de 0x2060408076810f))) (q (q (w 0x2462da83610b71 0x162a04bc01300c5 0x12ac3c0873f0546 0x26643288430432) (w 0x26e3c0813b0c69 0x178c2d487030055 0x1b5c2c5402b8026 0x1fac2d440a18e66)) (q (w 0x2963f585aa8147 0x12da055c0b30b65 0x4dc11e40b387f2 0x7cc25a849b08b2) (w 0x2ee3f585ac816b 0x171c03f81b50079 0x2c055403d887e 0x74c1e981a30026))))) (q (q (q (q (w 0x68c02140ab800e 0x52055c0ab017b 0x1c0e983d30026 0x1fac02680aa802b) (w 0x2fe20c864a8157 0x74c1e980530b59 0x1c34a80ab000e 0xa7c00540538fd6)) (q (w 0x31600580568157 0x125a029c04d00a5 0xc083846f030a 0x6d408b8145023a) (w 0x36418f83230ea2 0x17bc2f185f10682 0x4c2f6885302de 0x122410c84ab0346))) (q (q (w 0x97429284fb0486 0xf4c00381d30d2a 0xdf43c2400380a6 0x180c364833b10aa) (w 0x3260d186010c0a 0x1c065c2a30b09 0x194c3c3873f0caa 0xc06482190956)) (q (w 0x13ec139870f00a6 0x1a54121848904ba 0x4c00381d307a6 0x215411c8708819b) (w 0x60c1e9838901b2 0x1943d786ee819f 0x1ec06380d7068a 0x56c21f807f028a)))) (q (q (q (w 0x33c32580b90cca 0xe240f581ed03de 0x324066810508e6 0x68c00980030306) (w 0x122410c85170956 0x97427d82430936 0xf4c34a82730e1e 0x1004029800703a6)) (q (w 0x4c06485e28007 0x97427d82430912 0xf4c34a82730e1e 0x196029800703a6) (w 0x179a001c04d0005 0x99c13b801704e2 0x129439286df022e 0x17bc2f885f701b2))) (q (q (w 0x86428b85ed10a6 0x97427d82430912 0xf4c34a82730e1e 0x194029800703a6) (w 0x26426f40b98006 0x12ac0d180130ca6 0x74c1e986950432 0xc0328053000e)) (q (w 0x33c02340998172 0x11e0c183d3020a 0x2e4023804d0131 0x126c02980650006) (w 0xf4c34a82430912 0x169a001c00703a6 0x4c00f80538fd6 0x2f41e980b30346))))))) (q (q (q (q (q (q (w 0x7e3f580030bca 0x131436c88230161 0xf4c1fd8275002e 0x7c42481830116) (w 0x7e003800300f2 0x10d2032c1a3012e 0x512045c65302b6 0x41412184890f46)) (q (w 0x14640188508812f 0x22c04b85a10cb2 0x12ac0d183f503e2 0x22e1e9806f0432) (w 0x864255803d0ca5 0x1bc12e85250306 0x17420a403d87a6 0x241a28445007e))) (q (q (w 0x1a6c225807b01ae 0x56c03f868f028a 0x122410c85170956 0x7ac23981050486) (w 0xf4c1c481ef03da 0xf6401e86170306 0x100403782fd0116 0x7c001801300f2)) (q (w 0x1794032800703a6 0x194c06186568013 0xfec050403d87a6 0x1d2c4168003053a) (w 0xf40098183020a 0x1bc2f2800900f2 0x7c00381d307a6 0xe4152858a8007)))) (q (q (q (w 0x196c347873f0006 0x1e401e81050e96 0x4c2f281830012 0x1bc10c84ab0346) (w 0xf4c00381d3003e 0x2c0514003809a 0xc09440098026 0x4c00580a48007)) (q (w 0xe63f585bc803f 0x185201ec013037d 0x68c031405d821e 0x21a031c01300ee) (w 0x126c1f080630f96 0xc43180770486 0x1d22031c079037a 0x4c0de806300ce))) (q (q (w 0xc43182190956 0x4a403c851902a6 0x9e01386f680c7 0x18c00381d30251) (w 0x6040d2802680c7 0x12241c583890eda 0x186a013c1b50486 0xdac30a406380c6)) (q (w 0x13403b800700c6 0x1794205803480c7 0x218c10c84ab037a 0x68c00380630096) (w 0x18c02e80790006 0xd6026861b000e 0x12e08081550d19 0x2ea01fc03f00d1))))) (q (q (q (q (w 0x6ec0654015802a 0xd42f288630166 0x29a031c0070006 0xbdc020806580ea) (w 0x60c27d824308b2 0x19e0dc825d0a4a 0x218c05981bb0259 0x5400180350bca)) (q (w 0x16b4059806300ce 0x218c1ec840106e6 0x179401a88430006 0xb40324015802a) (w 0x13ec121845905ee 0x14940c182730e1e 0x52016c1b904ba 0x3ec0d188610fd6))) (q (q (w 0x3200ac0350006 0x1804364810501b2 0x9cc38784fb0c06 0xc42d6400d84ba) (w 0x16740f6813d01e6 0xfac06c80d70ad2 0x1c241f0840b083a 0x1a2c24482190956)) (q (w 0x5400682430936 0x210c2f2800310c6 0x4c0038401006a 0x122406780ca8063) (w 0x1bc2031c2430936 0x17c0d781ef01ae 0x192420f838900b6 0x60c121849b00c6)))) (q (q (q (w 0x18e0dd806280bf 0x16b403180450b05 0x6d40dd81b900be 0x1c009800d0062) (w 0xc2f288630802 0x218400a80351086 0xc1b988350346 0x1c2964015806a)) (q (w 0xd400180fb002a 0x20041bc4015809a 0x1fac02b40318c12 0x97429280130016) (w 0x2194003801502da 0x1abc0438214806b 0x4c2f185f50bd6 0x11c0184045802a))) (q (q (w 0x15c01a80450306 0x68c009800b09be 0x126c24482190956 0x5b412e85250486) (w 0xd64328007002a 0x90c34580190009 0x11340c2820a800b 0x31c282830f01ba)) (q (w 0x66410082050a2a 0x97427d82190956 0x6ec15185788033 0x157c1d280050032) (w 0xdcc2d4802b0066 0x21940b682190956 0x17bc001803507b2 0x1c42980130bc6)))))) (q (q (q (q (q (w 0x1fac00a85f70bda 0xc5402d8296800b 0x3a406383e309a6 0xee404f83a70f96) (w 0x1b2430585ab076e 0x126c30183790c02 0x9cc38784fb0486 0x6612e85250306)) (q (w 0xe9a015c02d0ca1 0x1b7416f872f007e 0x117400d85b30b6a 0x46c063844b02ce) (w 0x1ccc3a583ab03be 0x6d40dc802b03e6 0xdcc00c802f0166 0xf6412184590d16))) (q (q (w 0x1fac12e85250306 0x5b40018013000a 0xd44328007002a 0xfac10080a8800b) (w 0x13ec10c84ab0332 0x6e43b0401984ba 0x3640258019036a 0x178c42985ed0bee)) (q (w 0xc1b980130bde 0x97427d82430912 0x2194003801502da 0xe2420187848033) (w 0x180c1bc86c9001a 0x360c182730e1e 0xb632480630169 0x6400680470cae)))) (q (q (q (w 0x126c01a83d9000a 0x5b400982430912 0x164328007002a 0x1ca200cc7eb0b6d) (w 0x4c27880150d86 0xa1201ac0070eaa 0x1d34255845f0036 0xfe027856b02be)) (q (w 0x6ec01f83670259 0xc01980350032 0x4c27887550102 0x66c02780150e52) (w 0x1c002821f000e 0xa7c0184005809a 0x1400985e30306 0x664328007002a))) (q (q (w 0x540b680130189 0xa942ba4031800e 0x46c22581670036 0x6e4015874b0e66) (w 0xf6405981b50376 0x1a2c00283730062 0x6401780030486 0x97429285e50306)) (q (w 0x2194003801502da 0x137a00cc04d0fd6 0x340238657005a 0x12ac0d180130bca) (w 0x90c24d84890432 0x1c00a816d10ca 0x1c02e804d0032 0x1f42af4005800a))))) (q (q (q (q (w 0x362fa86af011e 0x3da002c0050251 0x5b40d180130016 0x15c200cc007002a) (w 0x6e357808f00fa 0x4c00580190b51 0xae00f87eb0033 0x86425580130019)) (q (w 0x540b6800310c6 0x1e400c802b000e 0x4c3fe801a801b 0x540b682190956) (w 0xa24077401b800e 0x7cc23e840f004e 0x137c006801b0cc2 0xc43182190956))) (q (q (w 0x1c00a801302da 0x1e400c802b0346 0xc00280fb009a 0x180c28685aa801b) (w 0x4c005800d000e 0x17bc28685a88033 0x1c009800b001a 0x91c05b83128037)) (q (w 0x19b438481dd01a2 0x12ac2578495093a 0x1400a816d08fa 0x4c005800d0852) (w 0x14c0f98183000e 0xe4009800b0346 0x64009800b002a 0x1be400840278036)))) (q (q (q (w 0x9c1b586570caa 0x1c00980190036 0x46026800d002a 0x4c00580150071) (w 0x169c05785ba802b 0x2c00684290346 0x2400a80110026 0x68c03887eb003e)) (q (w 0xc07d804d000a 0x2440714003800a 0x16ac2d485b30b7a 0x173a002c0130b72) (w 0x4c37240098006 0x363cf80088017 0x4c2ff88310015 0x4600983fe8017))) (q (q (w 0x2200ac0730019 0x1200cc03b0462 0x62002c5b507a2 0xa3c419401b853e) (w 0x14a414d401f8042 0xa401187470002 0x1f0c1e888588003 0x184406981be8043)) (q (w 0x1c00680130bca 0x8240148060804f 0x109c12b8349030e 0x10ec20f8055012a) (w 0x17f41e8833d04b2 0x442ff86c9013a 0x181430085ab0c06 0x6442180130bc6)))))))) (q (q (q (q (q (w 0x9c006800700de 0x64c0fa80008023 0x1b442e380590dea 0x214c1a085e907a2) (w 0x4c2f885ed0b52 0x6442183d90006 0x6006800700de 0xc3422d824f0499)) (q (w 0x13ec06a80c70646 0x1d1c22484c304ba 0xc52011c0230052 0x1bc00c884300b6) (w 0x8c0444029801a 0x10fc163819303de 0xc009815b0b8e 0x90c244800d04c6))) (q (q (w 0x1282011c0191086 0x205c01b800f0082 0x192c3df8653017e 0x1c3c24480290046) (w 0x4c3688243093e 0x1bc00c884307b2 0x44000800d000e 0xf440054001804e)) (q (w 0x12fa005c0130c02 0x13b414180c7076e 0x3a416281010616 0xd1c36f85c70326) (w 0x214c1a085e90426 0x26c2f785f10bda 0xa74000851709f6 0x1bc009821904ba)))) (q (q (q (w 0x14005800d000e 0x1600c8843004e 0x2c00280210f69 0x160138007001a) (w 0x184c2d683d10001 0x62000c0050802 0x32000c001052a 0x185408280ad007a)) (q (w 0x1794006815b0002 0x185c003802700f2 0x119c04240018b5a 0x34400b8117090e) (w 0x34037831b04ea 0x16b4003800100f2 0x98c00f40018036 0x540268000800b))) (q (q (w 0x16b2000c0090462 0x173c0008175004a 0x184400985f90006 0x184c1b680098092) (w 0x183400185cf00d6 0xdc4004400b8002 0x183400185cf0016 0x4c05540018002)) (q (w 0xc2e787dd0002 0x2001c2210003 0x1b400040098fda 0x3611480008017) (w 0x2007c22d0001 0x634000401183ca 0x61ef80008027 0x3d200ac2070865))))) (q (q (q (q (w 0xaf40058611033e 0x741068560802f 0xaf402885ad009a 0x24c00a40198346) (w 0x642e782230bf2 0x187433c86151082 0x1834060801705d2 0xad415f85ad0c2e)) (q (w 0x5615e800b0b2a 0x6603580430d11 0xfdc0004015802a 0xf3c19640018c1e) (w 0x68c02680430c36 0x342e7401b84fe 0x185c30686110036 0x3600a8001098e))) (q (q (w 0x4c026814b00b1 0x34089801b8b9e 0x42d686170182 0x60078019002a) (w 0x5e430d831f0a5d 0xac414a80d90762 0x4c30e85cf064e 0x185c21283f707e2)) (q (w 0x3630780010c26 0xb24233804d0aed 0xf5400985ce802b 0x3400a401987a2) (w 0x131c30b860d002e 0x5600086130032 0x3417486791081 0x362d680c1002a)))) (q (q (q (w 0xe640ad80030bf1 0x30400a800d0036 0x16b400086130c2e 0x1c2000c00f0012) (w 0x20ea001c0fb054e 0x1c41f82bd0022 0x184c00c8124801b 0x4306804d0006)) (q (w 0x600485ad001a 0x144005819f0105 0x4943064003857a 0x2e02685ad001a) (w 0x4641e5801300e1 0x2400085610016 0xafc1764001801e 0x184402682b50006))) (q (q (w 0xc003883e8007 0x13402c85ac8007 0x2e0398000800f 0xc4413b808d0fad) (w 0x64309826f00e2 0x16b43088003000e 0x4026800b0c2e 0x42808001000a)) (w 0x9001e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h95 h97 h107
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u108 := (R (R (R u107 (R (R Z2217 u99 99) u105 105) 107) u111 111) u123 123)
  have u75 := (R (R (R u107 (R (R Z2222 u99 99) u105 105) 107) u111 111) u123 123)
  have u44 := (R u108 Z2223 108)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s2577733 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1513,Z3177,Z4073⟩,⟨(R (R Z747 u11 11) u31 31),Z2020,Z3538,(R (R Z747 u11 11) u31 31)⟩,⟨Z1027,Z2602,Z3794,Z1027⟩,⟨Z1247,Z2878,Z3931,Z1247⟩⟩,⟨⟨Z310,(R u127 (R u95 Z1583 95) 127),(R u63 Z3234 63),Z4105⟩,⟨Z787,(R u108 (R u107 Z2256 107) 108),Z3594,Z787⟩,⟨(R u18 Z1087 18),Z2653,Z3833,(R u18 Z1087 18)⟩,⟨Z1337,Z2933,Z3957,Z1337⟩⟩,⟨⟨(R u1 Z426 1),(R Z1630 u31 31),(R u63 Z3273 63),Z4137⟩,⟨Z819,Z2330,Z3641,Z819⟩,⟨Z1141,(R (R (R Z2748 u113 113) u119 119) u125 125),Z3874,Z1141⟩,⟨Z1404,Z2995,(R u97 Z4021 97),Z1404⟩⟩,⟨⟨Z633,(R u34 Z1922 34),Z3462,Z4167⟩,⟨Z961,(R u63 Z2390 63),Z3756,Z961⟩,⟨Z1197,(R u63 Z2811 63),Z3903,Z1197⟩,⟨(R Z1471 u31 31),Z3093,Z4049,(R Z1471 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1526,Z3200,Z4077⟩,⟨(R u75 Z751 75),Z2029,Z3543,(R u75 Z751 75)⟩,⟨(R Z1044 u17 17),Z2615,Z3803,(R Z1044 u17 17)⟩,⟨(R Z1256 u17 17),Z2884,Z3938,(R Z1256 u17 17)⟩⟩,⟨⟨Z317,(R u127 (R u95 Z1592 95) 127),(R u63 Z3241 63),Z4111⟩,⟨Z792,Z2276,Z3613,Z792⟩,⟨(R u82 Z1107 82),(R Z2671 u50 50),Z3848,(R u82 Z1107 82)⟩,⟨(R Z1363 u31 31),(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),Z3965,(R Z1363 u31 31)⟩⟩,⟨⟨(R u107 (R u75 Z557 75) 107),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3319,Z4153⟩,⟨(R u82 Z906 82),Z2338,Z3684,(R u82 Z906 82)⟩,⟨(R Z1154 u31 31),Z2757,Z3880,(R Z1154 u31 31)⟩,⟨Z1412,(R (R Z3017 u106 106) u114 114),Z4032,Z1412⟩⟩,⟨⟨Z640,Z1982,Z3467,Z640⟩,⟨(R u18 Z972 18),(R u63 Z2402 63),Z3761,(R u18 Z972 18)⟩,⟨Z1212,(R u63 Z2820 63),Z3912,Z1212⟩,⟨Z1490,Z3112,Z4055,Z1490⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1533,Z3222,(R u97 Z4086 97)⟩,⟨Z779,Z2047,Z3560,Z779⟩,⟨Z1058,(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),Z3813,Z1058⟩,⟨(R (R Z1287 u73 73) u81 81),(R (R Z2907 u119 119) u128 128),Z3945,(R (R Z1287 u73 73) u81 81)⟩⟩,⟨⟨Z335,(R u127 (R u95 Z1598 95) 127),(R u63 Z3265 63),Z4127⟩,⟨Z796,Z2300,Z3617,Z796⟩,⟨(R u82 Z1120 82),(R (R Z2697 u100 100) u114 114),Z3857,(R u82 Z1120 82)⟩,⟨(R u95 (R u75 Z1379 75) 95),Z2965,Z3971,(R u95 (R u75 Z1379 75) 95)⟩⟩,⟨⟨Z618,(R u34 Z1802 34),Z3328,Z4157⟩,⟨Z917,Z2351,Z3703,Z917⟩,⟨(R Z1178 u119 119),(R Z2778 u50 50),Z3884,(R Z1178 u119 119)⟩,⟨Z1437,(R u63 Z3029 63),Z4038,Z1437⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R (R Z2006 u99 99) u101 101) u111 111),Z3493,(R (R Z665 u69 69) u73 73)⟩,⟨(R u82 Z997 82),(R Z2460 u44 44),Z3765,(R u82 Z997 82)⟩,⟨Z1225,(R u63 Z2826 63),Z3917,Z1225⟩,⟨Z1503,(R u63 Z3127 63),Z4061,Z1503⟩⟩⟩,⟨⟨⟨Z302,Z1540,(R (R Z3227 u125 125) u128 128),(R u97 Z4098 97)⟩,⟨Z783,(R u34 Z2122 34),Z3578,Z783⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R (R Z2645 u99 99) u119 119) u123 123),Z3829,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u82 Z1319 82),Z2921,Z3951,(R u82 Z1319 82)⟩⟩,⟨⟨Z353,Z1617,(R u63 Z3269 63),Z4131⟩,⟨Z815,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3632,Z815⟩,⟨Z1132,Z2722,Z3864,Z1132⟩,⟨Z1399,Z2972,Z3977,Z1399⟩⟩,⟨⟨Z628,(R Z1874 u33 33),Z3339,Z4163⟩,⟨Z935,Z2371,Z3735,Z935⟩,⟨Z1190,(R (R Z2802 u102 102) u114 114),Z3896,Z1190⟩,⟨Z1453,Z3071,Z4045,Z1453⟩⟩,⟨⟨Z712,Z2013,Z3517,Z712⟩,⟨(R u82 Z1011 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3786,(R u82 Z1011 82)⟩,⟨Z1235,Z2866,Z3924,Z1235⟩,⟨Z1508,(R u63 Z3137 63),(R u97 Z4066 97),Z1508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1514,Z3195,Z4074⟩,⟨(R Z748 u31 31),Z2025,Z3539,(R Z748 u31 31)⟩,⟨Z1032,Z2603,Z3799,Z1032⟩,⟨Z1248,Z2880,Z3934,Z1248⟩⟩,⟨⟨Z314,(R u127 (R u95 Z1586 95) 127),(R u63 Z3235 63),Z4108⟩,⟨Z789,(R u108 (R u107 Z2259 107) 108),Z3595,Z789⟩,⟨(R u18 Z1089 18),Z2654,Z3835,(R u18 Z1089 18)⟩,⟨Z1341,Z2934,Z3959,Z1341⟩⟩,⟨⟨Z497,(R Z1631 u31 31),(R u63 Z3274 63),Z4138⟩,⟨Z820,Z2331,Z3644,Z820⟩,⟨Z1145,(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125),Z3875,Z1145⟩,⟨Z1406,Z2998,Z4028,Z1406⟩⟩,⟨⟨Z634,Z1958,Z3463,Z634⟩,⟨(R (R Z964 u67 67) u81 81),(R u63 Z2392 63),Z3758,(R (R Z964 u67 67) u81 81)⟩,⟨Z1199,(R u63 Z2814 63),(R u97 Z3905 97),Z1199⟩,⟨(R Z1473 u31 31),(R Z3094 u44 44),Z4050,(R Z1473 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1527,Z3201,Z4078⟩,⟨(R u95 (R u75 Z767 75) 95),Z2034,Z3546,(R u95 (R u75 Z767 75) 95)⟩,⟨(R Z1046 u17 17),Z2616,Z3806,(R Z1046 u17 17)⟩,⟨Z1268,Z2898,Z3939,Z1268⟩⟩,⟨⟨Z318,(R u127 (R u95 Z1594 95) 127),(R u63 Z3242 63),Z4112⟩,⟨Z793,Z2294,Z3614,Z793⟩,⟨(R u82 Z1109 82),(R Z2673 u50 50),Z3849,(R u82 Z1109 82)⟩,⟨(R (R Z1364 u11 11) u31 31),(R (R (R Z2960 u113 113) u123 123) u125 125),Z3966,(R (R Z1364 u11 11) u31 31)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z1765,Z3323,Z4154⟩,⟨(R u82 Z907 82),Z2341,Z3686,(R u82 Z907 82)⟩,⟨(R Z1155 u31 31),Z2761,Z3881,(R Z1155 u31 31)⟩,⟨Z1413,(R u63 Z3019 63),Z4034,Z1413⟩⟩,⟨⟨Z648,Z1983,Z3488,Z648⟩,⟨(R u18 Z981 18),Z2435,Z3762,(R u18 Z981 18)⟩,⟨Z1216,(R u63 Z2821 63),Z3913,Z1216⟩,⟨Z1500,(R (R Z3119 u123 123) u128 128),Z4056,Z1500⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z1535,(R (R Z3224 u125 125) u128 128),(R u97 Z4092 97)⟩,⟨Z780,Z2057,Z3561,Z780⟩,⟨Z1064,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3817,Z1064⟩,⟨(R u18 Z1299 18),(R (R Z2909 u119 119) u128 128),Z3946,(R u18 Z1299 18)⟩⟩,⟨⟨Z336,(R u127 (R u95 Z1599 95) 127),(R u63 Z3266 63),Z4128⟩,⟨Z797,Z2302,Z3618,Z797⟩,⟨Z1126,(R (R Z2699 u100 100) u114 114),Z3858,Z1126⟩,⟨(R u95 (R u75 Z1384 75) 95),Z2966,Z3972,(R u95 (R u75 Z1384 75) 95)⟩⟩,⟨⟨Z619,(R u34 Z1811 34),Z3333,Z4158⟩,⟨Z922,Z2358,Z3704,Z922⟩,⟨Z1182,(R Z2779 u50 50),Z3885,Z1182⟩,⟨Z1438,(R u63 Z3031 63),Z4040,Z1438⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R (R Z2008 u101 101) u111 111) u119 119),Z3495,(R (R Z670 u69 69) u73 73)⟩,⟨(R u82 Z998 82),(R u108 Z2472 108),Z3767,(R u82 Z998 82)⟩,⟨Z1226,Z2859,Z3918,Z1226⟩,⟨Z1504,(R u63 Z3128 63),Z4062,Z1504⟩⟩⟩,⟨⟨⟨Z305,Z1541,(R Z3229 u128 128),(R u97 Z4100 97)⟩,⟨Z784,(R u34 Z2125 34),Z3579,Z784⟩,⟨(R u18 Z1077 18),(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),Z3830,(R u18 Z1077 18)⟩,⟨(R u82 Z1323 82),Z2922,Z3952,(R u82 Z1323 82)⟩⟩,⟨⟨Z394,Z1618,(R u63 Z3270 63),Z4132⟩,⟨Z816,(R (R (R Z2326 u101 101) u111 111) u125 125),Z3635,Z816⟩,⟨Z1133,Z2724,Z3866,Z1133⟩,⟨Z1400,(R Z2989 u50 50),Z3979,Z1400⟩⟩,⟨⟨Z630,(R u34 Z1910 34),Z3341,Z4164⟩,⟨Z936,(R (R Z2376 u102 102) u106 106),Z3738,Z936⟩,⟨Z1191,(R (R Z2804 u102 102) u114 114),Z3897,Z1191⟩,⟨Z1455,Z3075,Z4046,Z1455⟩⟩,⟨⟨Z721,Z2014,Z3519,Z721⟩,⟨Z1021,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3787,Z1021⟩,⟨Z1236,Z2869,Z3925,Z1236⟩,⟨Z1509,(R u63 Z3138 63),Z4067,Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1515,Z3198,Z4075⟩,⟨(R (R Z749 u11 11) u31 31),Z2026,Z3540,(R (R Z749 u11 11) u31 31)⟩,⟨Z1038,Z2608,Z3800,Z1038⟩,⟨Z1251,Z2881,Z3935,Z1251⟩⟩,⟨⟨Z315,(R u127 (R u95 Z1588 95) 127),(R u63 Z3237 63),Z4109⟩,⟨Z790,(R u108 Z2268 108),Z3596,Z790⟩,⟨(R u18 Z1094 18),Z2655,Z3837,(R u18 Z1094 18)⟩,⟨Z1343,Z2935,Z3960,Z1343⟩⟩,⟨⟨(R u107 (R u75 Z545 75) 107),(R Z1658 u128 128),Z3317,Z4139⟩,⟨(R u18 Z890 18),Z2332,Z3661,(R u18 Z890 18)⟩,⟨(R Z1151 u31 31),Z2753,Z3876,(R Z1151 u31 31)⟩,⟨Z1407,Z3004,Z4029,Z1407⟩⟩,⟨⟨Z637,Z1968,Z3464,Z637⟩,⟨(R (R Z969 u67 67) u81 81),(R u63 Z2396 63),Z3759,(R (R Z969 u67 67) u81 81)⟩,⟨Z1200,(R u63 Z2815 63),Z3906,Z1200⟩,⟨(R u95 Z1485 95),(R Z3096 u44 44),(R u97 Z4052 97),(R u95 Z1485 95)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1529,Z3220,(R u97 Z4080 97)⟩,⟨Z777,Z2045,Z3553,Z777⟩,⟨(R Z1048 u17 17),Z2619,Z3809,(R Z1048 u17 17)⟩,⟨Z1274,Z2901,Z3940,Z1274⟩⟩,⟨⟨Z319,(R u127 (R u95 Z1595 95) 127),(R u63 Z3244 63),Z4113⟩,⟨Z794,Z2297,Z3615,Z794⟩,⟨(R u82 Z1113 82),Z2678,Z3852,(R u82 Z1113 82)⟩,⟨(R (R Z1366 u11 11) u31 31),(R (R (R Z2961 u105 105) u123 123) u125 125),(R u97 Z3968 97),(R (R Z1366 u11 11) u31 31)⟩⟩,⟨⟨(R u108 (R u75 Z601 75) 108),(R (R Z1768 u33 33) u43 43),Z3325,Z4155⟩,⟨(R u82 Z910 82),Z2343,Z3688,(R u82 Z910 82)⟩,⟨Z1167,Z2762,Z3882,Z1167⟩,⟨Z1432,(R u63 Z3023 63),Z4035,Z1432⟩⟩,⟨⟨Z654,Z1984,Z3489,Z654⟩,⟨(R u18 Z983 18),(R Z2458 u44 44),Z3763,(R u18 Z983 18)⟩,⟨Z1222,(R u63 Z2823 63),Z3914,Z1222⟩,⟨Z1501,(R u63 Z3125 63),Z4059,Z1501⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z1538,(R (R Z3225 u125 125) u128 128),(R u97 Z4094 97)⟩,⟨Z781,Z2074,Z3572,Z781⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z2643 u99 99) u113 113) u119 119),Z3823,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u18 Z1303 18),(R (R Z2910 u119 119) u128 128),(R u97 Z3948 97),(R u18 Z1303 18)⟩⟩,⟨⟨Z346,(R u95 Z1600 95),(R u63 Z3267 63),Z4129⟩,⟨Z807,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z3619,Z807⟩,⟨Z1129,Z2700,Z3860,Z1129⟩,⟨Z1395,Z2969,Z3975,Z1395⟩⟩,⟨⟨Z620,Z1866,Z3335,Z4160⟩,⟨Z924,Z2359,Z3706,Z924⟩,⟨Z1184,Z2781,Z3886,Z1184⟩,⟨Z1447,(R u63 Z3036 63),Z4041,Z1447⟩⟩,⟨⟨Z681,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z3496,Z681⟩,⟨(R u82 Z1000 82),(R (R Z2485 u111 111) u128 128),Z3773,(R u82 Z1000 82)⟩,⟨Z1227,Z2860,Z3919,Z1227⟩,⟨Z1506,(R u63 Z3135 63),Z4063,Z1506⟩⟩⟩,⟨⟨⟨Z308,Z1542,(R u63 Z3232 63),(R u97 Z4102 97)⟩,⟨Z785,(R u34 Z2134 34),Z3589,Z785⟩,⟨(R u18 Z1081 18),Z2647,Z3831,(R u18 Z1081 18)⟩,⟨(R u82 Z1329 82),Z2926,Z3955,(R u82 Z1329 82)⟩⟩,⟨⟨Z397,(R Z1628 u31 31),(R u63 Z3271 63),Z4135⟩,⟨Z817,(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z3637,Z817⟩,⟨Z1135,Z2726,Z3868,Z1135⟩,⟨Z1401,(R Z2991 u50 50),Z3980,Z1401⟩⟩,⟨⟨Z631,(R u34 Z1911 34),Z3447,Z4165⟩,⟨Z937,(R (R Z2381 u102 102) u106 106),Z3739,Z937⟩,⟨Z1192,(R (R Z2805 u102 102) u114 114),Z3901,Z1192⟩,⟨(R Z1469 u31 31),Z3080,Z4047,(R Z1469 u31 31)⟩⟩,⟨⟨Z724,Z2016,Z3521,Z724⟩,⟨Z1023,Z2594,Z3789,Z1023⟩,⟨Z1242,Z2872,(R u97 Z3927 97),Z1242⟩,⟨Z1510,(R u63 Z3139 63),Z4069,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1516,Z3199,Z4076⟩,⟨(R (R Z750 u11 11) u31 31),Z2028,Z3542,(R (R Z750 u11 11) u31 31)⟩,⟨Z1039,Z2614,Z3801,Z1039⟩,⟨Z1254,Z2883,Z3936,Z1254⟩⟩,⟨⟨Z316,(R u127 (R u95 Z1589 95) 127),(R u63 Z3238 63),Z4110⟩,⟨Z791,(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3603,Z791⟩,⟨(R u82 Z1103 82),(R Z2670 u50 50),Z3847,(R u82 Z1103 82)⟩,⟨Z1345,Z2938,Z3964,Z1345⟩⟩,⟨⟨(R u107 (R u75 Z548 75) 107),(R u34 Z1719 34),Z3318,Z4140⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2333,Z3680,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1153 u31 31),Z2755,Z3879,(R Z1153 u31 31)⟩,⟨Z1411,(R (R Z3015 u106 106) u114 114),Z4030,Z1411⟩⟩,⟨⟨Z638,Z1971,Z3465,Z638⟩,⟨(R u18 Z971 18),(R u63 Z2398 63),Z3760,(R u18 Z971 18)⟩,⟨Z1205,(R u63 Z2817 63),Z3909,Z1205⟩,⟨(R u95 Z1487 95),(R u108 Z3111 108),Z4053,(R u95 Z1487 95)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1530,Z3221,(R u97 Z4084 97)⟩,⟨Z778,Z2046,Z3559,Z778⟩,⟨Z1051,Z2620,Z3810,Z1051⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2906 u119 119) u128 128),Z3944,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z320,(R u127 (R u95 Z1597 95) 127),(R u63 (R Z3247 u31 31) 63),Z4124⟩,⟨Z795,Z2299,Z3616,Z795⟩,⟨(R u82 Z1115 82),Z2691,Z3854,(R u82 Z1115 82)⟩,⟨(R (R Z1367 u11 11) u31 31),(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),Z3969,(R (R Z1367 u11 11) u31 31)⟩⟩,⟨⟨(R u108 Z609 108),(R u34 Z1800 34),Z3327,Z4156⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2345,Z3692,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u95 Z1169 95),(R Z2776 u50 50),Z3883,(R u95 Z1169 95)⟩,⟨Z1433,(R u63 Z3025 63),(R u97 Z4037 97),Z1433⟩⟩,⟨⟨Z660,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z3491,Z660⟩,⟨(R u18 Z985 18),Z2459,Z3764,(R u18 Z985 18)⟩,⟨Z1223,(R u63 Z2824 63),Z3916,Z1223⟩,⟨Z1502,(R u63 Z3126 63),Z4060,Z1502⟩⟩⟩,⟨⟨⟨Z300,Z1539,(R (R Z3226 u125 125) u128 128),(R u97 Z4096 97)⟩,⟨Z782,(R (R Z2086 u33 33) u43 43),Z3575,Z782⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R Z2644 u99 99) u113 113) u123 123),Z3826,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1306 18),Z2912,Z3949,(R u18 Z1306 18)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1606,(R u63 Z3268 63),Z4130⟩,⟨Z813,(R (R (R Z2324 u101 101) u105 105) u111 111),Z3620,Z813⟩,⟨Z1130,Z2721,Z3861,Z1130⟩,⟨Z1398,Z2971,Z3976,Z1398⟩⟩,⟨⟨Z621,Z1872,Z3337,Z4161⟩,⟨Z934,Z2365,Z3733,Z934⟩,⟨Z1187,Z2794,Z3895,Z1187⟩,⟨Z1452,(R Z3042 u43 43),Z4044,Z1452⟩⟩,⟨⟨Z707,Z2011,Z3498,Z707⟩,⟨(R u82 Z1009 82),Z2499,Z3774,(R u82 Z1009 82)⟩,⟨Z1228,Z2865,Z3923,Z1228⟩,⟨Z1507,(R u63 Z3136 63),Z4064,Z1507⟩⟩⟩,⟨⟨⟨Z309,Z1546,(R u63 Z3233 63),Z4104⟩,⟨Z786,(R u108 (R u107 Z2255 107) 108),Z3591,Z786⟩,⟨(R u18 Z1083 18),Z2652,Z3832,(R u18 Z1083 18)⟩,⟨(R u82 Z1332 82),Z2932,Z3956,(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1629 u31 31),(R u63 Z3272 63),Z4136⟩,⟨Z818,Z2329,Z3639,Z818⟩,⟨Z1139,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),Z3873,Z1139⟩,⟨Z1403,Z2992,Z4019,Z1403⟩⟩,⟨⟨Z632,(R u34 Z1916 34),Z3460,Z4166⟩,⟨(R Z941 u17 17),(R u63 Z2385 63),Z3749,(R Z941 u17 17)⟩,⟨Z1196,(R u63 Z2808 63),Z3902,Z1196⟩,⟨(R Z1470 u31 31),(R Z3092 u44 44),Z4048,(R Z1470 u31 31)⟩⟩,⟨⟨Z726,Z2019,Z3536,Z726⟩,⟨Z1025,Z2601,Z3792,Z1025⟩,⟨Z1245,Z2875,Z3930,Z1245⟩,⟨Z1512,(R u63 Z3140 63),Z4070,Z1512⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
