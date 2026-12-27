import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2577796 : Store4 := (node (node (node (node (node (lf 155655) (lf 68725718605853) (lf 128655746220096) (lf 155655)) (node (lf 106113677893785) (lf 138554573168812) (lf 106113677893785) (lf 106113677893785)) (node (lf 1466419) (lf 8255332443) (lf 1466419) (lf 1466419)) (node (lf 35738222010417) (lf 119856431841296) (lf 35738222010417) (lf 35738222010417))) (node (node (lf 1187857) (lf 6376054863) (lf 123159127523406) (lf 1187857)) (node (lf 100067236446375) (lf 4722875450107657584688) (lf 100067236446375) (lf 100067236446375)) (node (lf 12282388647) (lf 1056879) (lf 12282388647) (lf 12282388647)) (node (lf 1704143) (lf 119857237147676) (lf 1704143) (lf 1704143))) (node (node (lf 50029859676187) (lf 4353927054535982596166) (lf 136354072559706) (lf 50029859676187)) (node (lf 128655344124075) (lf 68727597867123) (lf 128655344124075) (lf 128655344124075)) (node (lf 1531963) (lf 8657969217) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 126455514972206) (lf 1761367) (lf 1761367))) (node (node (lf 35736342749213) (lf 4501501009324950700106) (lf 138554572243056) (lf 35736342749213)) (node (lf 11745452175) (lf 7986667575) (lf 11745452175) (lf 11745452175)) (node (lf 106115557138589) (lf 3342661) (lf 106115557138589) (lf 106115557138589)) (node (lf 123709622509721) (lf 105565599039546) (lf 123709622509721) (lf 123709622509721)))) (node (node (node (lf 10201727113) (lf 123709890977949) (lf 1687630) (lf 10201727113)) (node (lf 106113677861009) (lf 7584210991) (lf 106113677861009) (lf 106113677861009)) (node (lf 133603213631667) (lf 8255135803) (lf 133603213631667) (lf 133603213631667)) (node (lf 869298094524989600) (lf 131951059927056) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 47830836387863) (lf 4722803383716721393696) (lf 133054732320846) (lf 47830836387863)) (node (lf 3825606697) (lf 132506990739632) (lf 3825606697) (lf 3825606697)) (node (lf 35737953558581) (lf 1007711) (lf 35737953558581) (lf 35737953558581)) (node (lf 1712209) (lf 105563719991326) (lf 1712209) (lf 1712209))) (node (node (lf 120409073885339) (lf 15571148966) (lf 131956428636256) (lf 120409073885339)) (node (lf 7315267629) (lf 139104664576181) (lf 7315267629) (lf 7315267629)) (node (lf 549472143847800858) (lf 3178789) (lf 549472143847800858) (lf 549472143847800858)) (node (lf 1769687) (lf 105565330604086) (lf 1769687) (lf 1769687))) (node (node (lf 35736342749201) (lf 15839617194) (lf 35736342749201) (lf 35736342749201)) (node (lf 35737416605713) (lf 4722911483303528562744) (lf 35737416605713) (lf 35737416605713)) (node (lf 1581243) (lf 3244397) (lf 1581243) (lf 1581243)) (node (lf 4501428942933745877066) (lf 123157785346106) (lf 4501428942933745877066) (lf 4501428942933745877066)))) (node (node (node (lf 25840603766799) (lf 138553499295900) (lf 1884262) (lf 25840603766799)) (node (lf 1482925) (lf 7449927759) (lf 1482925) (lf 1482925)) (node (lf 4094107701) (lf 4722929499900524331068) (lf 4094107701) (lf 4094107701)) (node (lf 7047159881) (lf 102264782405656) (lf 7047159881) (lf 7047159881))) (node (node (lf 118208171548823) (lf 123709890896033) (lf 133055269191766) (lf 118208171548823)) (node (lf 8560118009301034123400) (lf 64329148424243) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 66524816023605) (lf 8658067577) (lf 66524816023605) (lf 66524816023605)) (node (lf 62128917192783) (lf 123155906297886) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 121506840682637) (lf 13282160193960348811304) (lf 131956831289446) (lf 121506840682637)) (node (lf 8707709976289488486540) (lf 8121147495) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 35738222026797) (lf 3326245) (lf 35738222026797) (lf 35738222026797)) (node (lf 1777753) (lf 119858981978166) (lf 1777753) (lf 1777753))) (node (node (lf 53328528777241) (lf 68727060930637) (lf 53328528777241) (lf 53328528777241)) (node (lf 91882494582086001678942224) (lf 136904835801273) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1532087) (lf 3187075) (lf 1532087) (lf 1532087)) (node (lf 1802459) (lf 133053390143546) (lf 1802459) (lf 1802459)))) (node (node (node (lf 113810124972175) (lf 6510338079) (lf 2031736) (lf 113810124972175)) (node (lf 10847144907794660253702) (lf 70926084153393) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 65424767508531) (lf 139104597409980) (lf 65424767508531) (lf 65424767508531)) (node (lf 4058707078566841499718) (lf 86871887822876) (lf 4058707078566841499718) (lf 4058707078566841499718))) (node (node (lf 119309428007063) (lf 123709555343520) (lf 126458467762266) (lf 119309428007063)) (node (lf 58827831861259) (lf 16376553650) (lf 58827831861259) (lf 58827831861259)) (node (lf 136901614297241) (lf 8658034801) (lf 136901614297241) (lf 136901614297241)) (node (lf 132505178595473) (lf 136350046027806) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 87421577519247) (lf 136905372803241) (lf 131957099724906) (lf 87421577519247)) (node (lf 495422350444281870) (lf 7986896983) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 68723839311925) (lf 3211569) (lf 68723839311925) (lf 68723839311925)) (node (lf 66526963769431) (lf 131953610063926) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 53330676293649) (lf 13429788193594314162220) (lf 53330676293649) (lf 53330676293649)) (node (lf 132504104607917) (lf 8389615723) (lf 132504104607917) (lf 132504104607917)) (node (lf 1499295) (lf 102264245534736) (lf 1499295) (lf 1499295)) (node (lf 1810525) (lf 113262583201856) (lf 1810525) (lf 1810525))))) (node (node (node (node (lf 141838208024582) (lf 68725987057749) (lf 133053792796736) (lf 141838208024582)) (node (lf 106113677893777) (lf 7584211051) (lf 106113677893777) (lf 106113677893777)) (node (lf 63225878470707) (lf 8255332411) (lf 63225878470707) (lf 63225878470707)) (node (lf 576496490458316832) (lf 123154966773776) (lf 576496490458316832) (lf 576496490458316832))) (node (node (lf 114909770817677) (lf 6376054815) (lf 126457662455886) (lf 114909770817677)) (node (lf 126456052433063) (lf 132507057856721) (lf 126456052433063) (lf 126456052433063)) (node (lf 12282388631) (lf 1056863) (lf 12282388631) (lf 12282388631)) (node (lf 13960339598) (lf 123155772080156) (lf 13960339598) (lf 13960339598))) (node (node (lf 50031738724379) (lf 4353927054535982596134) (lf 138553095848026) (lf 50031738724379)) (node (lf 3288703019) (lf 13724936101522781667380) (lf 3288703019) (lf 3288703019)) (node (lf 33539064487979) (lf 8657838145) (lf 33539064487979) (lf 33539064487979)) (node (lf 4353854988144777773126) (lf 128654538260526) (lf 4353854988144777773126) (lf 4353854988144777773126))) (node (node (lf 53328528793629) (lf 4501501009324950700074) (lf 136355683172466) (lf 53328528793629)) (node (lf 1450033) (lf 113038991888536552793096246) (lf 1450033) (lf 1450033)) (node (lf 139101174472885) (lf 3318163) (lf 139101174472885) (lf 139101174472885)) (node (lf 136903762043033) (lf 1523770) (lf 136903762043033) (lf 136903762043033)))) (node (node (node (lf 2885902347) (lf 139103053766813) (lf 1753174) (lf 2885902347)) (node (lf 123708011454617) (lf 7449960551) (lf 123708011454617) (lf 123708011454617)) (node (lf 102266796671155) (lf 2072701) (lf 102266796671155) (lf 102266796671155)) (node (lf 178126521466952) (lf 136349106503696) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 30238650327059) (lf 4722803383716721328160) (lf 136353267253326) (lf 30238650327059)) (node (lf 7046897705) (lf 132506990543024) (lf 7046897705) (lf 7046897705)) (node (lf 66524816023607) (lf 974959) (lf 66524816023607) (lf 66524816023607)) (node (lf 53331750412365) (lf 1294366) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 120409073901723) (lf 1892518) (lf 136354475212896) (lf 120409073901723)) (node (lf 11879686315) (lf 139104933028021) (lf 11879686315) (lf 11879686315)) (node (lf 549471593488007194) (lf 3195173) (lf 549471593488007194) (lf 549471593488007194)) (node (lf 14497276054) (lf 1490998) (lf 14497276054) (lf 14497276054))) (node (node (lf 53328528793617) (lf 1925290) (lf 53328528793617) (lf 53328528793617)) (node (lf 62126769446957) (lf 4722911483303528431672) (lf 62126769446957) (lf 62126769446957)) (node (lf 1581239) (lf 3342709) (lf 1581239) (lf 1581239)) (node (lf 4501428942933745877018) (lf 126456320278586) (lf 4501428942933745877018) (lf 4501428942933745877018)))) (node (node (node (lf 43432789811215) (lf 6510338139) (lf 1917034) (lf 43432789811215)) (node (lf 12081004712) (lf 7449927727) (lf 12081004712) (lf 12081004712)) (node (lf 16443154611) (lf 139104664527069) (lf 16443154611) (lf 16443154611)) (node (lf 58829979639883) (lf 1245208) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 118209782161559) (lf 123709823844560) (lf 136353804124246) (lf 118209782161559)) (node (lf 1400875) (lf 65428660183123) (lf 1400875) (lf 1400875)) (node (lf 35737953443865) (lf 8658067569) (lf 35737953443865) (lf 35737953443865)) (node (lf 53331750412305) (lf 126454441230366) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 1302559) (lf 13282196222757367775272) (lf 133056342933606) (lf 1302559)) (node (lf 1433647) (lf 8121147479) (lf 1433647) (lf 1433647)) (node (lf 35738222026781) (lf 3162407) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332287348821) (lf 123157516910646) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 53330676293661) (lf 68727060930605) (lf 53330676293661) (lf 53330676293661)) (node (lf 106114751783057) (lf 136905574121656) (lf 106114751783057) (lf 106114751783057)) (node (lf 1532079) (lf 3219847) (lf 1532079) (lf 1532079)) (node (lf 14765744282) (lf 136351925076026) (lf 14765744282) (lf 14765744282)))) (node (node (node (lf 113811198713999) (lf 6376087639) (lf 2064508) (lf 113811198713999)) (node (lf 10847144912192706764806) (lf 4722875450107926216784) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 531455546046693414) (lf 139104060407996) (lf 531455546046693414) (lf 531455546046693414)) (node (lf 4058707078566841499662) (lf 105563585773596) (lf 4058707078566841499662) (lf 4058707078566841499662))) (node (node (lf 119307817394313) (lf 63229100089443) (lf 128657491050586) (lf 119307817394313)) (node (lf 10994736874783114616842) (lf 16376553650) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 136902151184565) (lf 8658034785) (lf 136902151184565) (lf 136902151184565)) (node (lf 132506252353681) (lf 138549069316126) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 10671546511) (lf 136355549880488) (lf 136355146301546) (lf 10671546511)) (node (lf 495422350444249102) (lf 7986896951) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 68723839311917) (lf 3162419) (lf 68723839311917) (lf 68723839311917)) (node (lf 66526426882121) (lf 133053121708086) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 123705863954589) (lf 139104396091627) (lf 123705863954589) (lf 123705863954589)) (node (lf 106114751733905) (lf 8389615707) (lf 106114751733905) (lf 106114751733905)) (node (lf 1433759) (lf 105562780467216) (lf 1433759) (lf 1433759)) (node (lf 53332555817045) (lf 119859653066816) (lf 53332555817045) (lf 53332555817045))))) (node (node (node (node (lf 2617368583) (lf 68725987057741) (lf 136352327729216) (lf 2617368583)) (node (lf 123705863938193) (lf 7584211047) (lf 123705863938193) (lf 123705863938193)) (node (lf 11289920813158069854226) (lf 8255266907) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 576496490458251296) (lf 126453501706256) (lf 576496490458251296) (lf 576496490458251296))) (node (node (lf 114909770817673) (lf 6375989279) (lf 128656685744206) (lf 114909770817673)) (node (lf 3288670247) (lf 132507057856689) (lf 3288670247) (lf 3288670247)) (node (lf 12282290327) (lf 1007735) (lf 12282290327) (lf 12282290327)) (node (lf 13960339598) (lf 126454307012636) (lf 13960339598) (lf 13960339598))) (node (node (lf 50031738740763) (lf 1900775) (lf 126458870415456) (lf 50031738740763)) (node (lf 7315234859) (lf 139104933028083) (lf 7315234859) (lf 7315234859)) (node (lf 549472143847866410) (lf 3162371) (lf 549472143847866410) (lf 549472143847866410)) (node (lf 4353854988144777773078) (lf 131953073193006) (lf 4353854988144777773078) (lf 4353854988144777773078))) (node (node (lf 35736342749209) (lf 4501501008774590709802) (lf 138554706460786) (lf 35736342749209)) (node (lf 35737416622097) (lf 2039929) (lf 35737416622097) (lf 35737416622097)) (node (lf 106115557073053) (lf 3309929) (lf 106115557073053) (lf 106115557073053)) (node (lf 136904298930329) (lf 113262180548666) (lf 136904298930329) (lf 136904298930329)))) (node (node (node (lf 10470162573) (lf 139103322218653) (lf 1785946) (lf 10470162573)) (node (lf 123708011454609) (lf 7449960527) (lf 123708011454609) (lf 123708011454609)) (node (lf 133053390700723) (lf 4722929499901061333052) (lf 133053390700723) (lf 133053390700723)) (node (lf 56630687948871) (lf 138548129792016) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 30238650327047) (lf 4722803383716452892704) (lf 138552290541646) (lf 30238650327047)) (node (lf 15637749927) (lf 132506722107568) (lf 15637749927) (lf 15637749927)) (node (lf 66524279136281) (lf 974943) (lf 66524279136281) (lf 66524279136281)) (node (lf 62127843434573) (lf 113260301500446) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 102265185861787) (lf 1908841) (lf 138553498501216) (lf 102265185861787)) (node (lf 15906218155) (lf 138555110105268) (lf 15906218155) (lf 15906218155)) (node (lf 1548349) (lf 3227941) (lf 1548349) (lf 1548349)) (node (lf 14497276054) (lf 113261912113206) (lf 14497276054) (lf 14497276054))) (node (node (lf 53330676293663) (lf 1941613) (lf 53330676293663) (lf 53330676293663)) (node (lf 35737416572945) (lf 4722911483302723125304) (lf 35737416572945) (lf 35737416572945)) (node (lf 1581231) (lf 3252619) (lf 1581231) (lf 1581231)) (node (lf 4501428942933745811482) (lf 128655343566906) (lf 4501428942933745811482) (lf 4501428942933745811482)))) (node (node (node (lf 43433863553039) (lf 6510338135) (lf 1966192) (lf 43433863553039)) (node (lf 1368103) (lf 7449731119) (lf 1368103) (lf 1368103)) (node (lf 16443187381) (lf 139104664527037) (lf 16443187381) (lf 16443187381)) (node (lf 7315628109) (lf 119856968712216) (lf 7315628109) (lf 7315628109))) (node (node (lf 118209782210711) (lf 123709823844512) (lf 138552827412566) (lf 118209782210711)) (node (lf 32438747504683) (lf 4501537042520552914994) (lf 32438747504683) (lf 32438747504683)) (node (lf 66524816023593) (lf 8658067553) (lf 66524816023593) (lf 66524816023593)) (node (lf 132506252353743) (lf 128653464518686) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 88521357615255) (lf 136905372803303) (lf 136354877866086) (lf 88521357615255)) (node (lf 61026184060971) (lf 8121147447) (lf 61026184060971) (lf 61026184060971)) (node (lf 68723839311931) (lf 3211559) (lf 68723839311931) (lf 68723839311931)) (node (lf 66526426882133) (lf 126456051843126) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 35736342700049) (lf 13429734148749316948012) (lf 35736342700049) (lf 35736342700049)) (node (lf 132503030849681) (lf 136904768684216) (lf 132503030849681) (lf 132503030849681)) (node (lf 1532063) (lf 86871082516496) (lf 1532063) (lf 1532063)) (node (lf 14765744282) (lf 138550948364346) (lf 14765744282) (lf 14765744282)))) (node (node (node (lf 113811198828687) (lf 6376087631) (lf 117661569302606) (lf 113811198828687)) (node (lf 127005875314855) (lf 4722875450107926216752) (lf 127005875314855) (lf 127005875314855)) (node (lf 531455546046693398) (lf 1056891) (lf 531455546046693398) (lf 531455546046693398)) (node (lf 4058707078566841466894) (lf 1277980) (lf 4058707078566841466894) (lf 4058707078566841466894))) (node (node (lf 1269787) (lf 1892455) (lf 131956025983066) (lf 1269787)) (node (lf 129205167055019) (lf 1990834) (lf 129205167055019) (lf 129205167055019)) (node (lf 106115288604825) (lf 8658034753) (lf 106115288604825) (lf 106115288604825)) (node (lf 63228026216531) (lf 1425454) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 720663361889681550) (lf 1925227) (lf 138554169589866) (lf 720663361889681550)) (node (lf 495421800352890894) (lf 7986798679) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 68723839311901) (lf 3227973) (lf 68723839311901) (lf 68723839311901)) (node (lf 66526963769417) (lf 136351656640566) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 88521357598865) (lf 139104396091565) (lf 88521357598865) (lf 88521357598865)) (node (lf 132504104607913) (lf 8389615675) (lf 132504104607913) (lf 132504104607913)) (node (lf 864793395251757214) (lf 1179664) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 53332555817037) (lf 123158187999296) (lf 53332555817037) (lf 53332555817037))))) (node (node (node (node (lf 2617434119) (lf 139103322218715) (lf 138551351017536) (lf 2617434119)) (node (lf 123708011454621) (lf 7584211023) (lf 123708011454621) (lf 123708011454621)) (node (lf 133602945179827) (lf 8255266875) (lf 133602945179827) (lf 133602945179827)) (node (lf 576496490189815840) (lf 128652524994576) (lf 576496490189815840) (lf 576496490189815840))) (node (node (lf 1237015) (lf 1843297) (lf 131955220676686) (lf 1237015)) (node (lf 3825541159) (lf 132506990739664) (lf 3825541159) (lf 3825541159)) (node (lf 828762948696850582) (lf 1007727) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1695886) (lf 102265185058846) (lf 1695886) (lf 1695886))) (node (node (lf 120407194837147) (lf 15571148966) (lf 128657893703776) (lf 120407194837147)) (node (lf 4094042157) (lf 136905641320629) (lf 4094042157) (lf 4094042157)) (node (lf 549472143847866394) (lf 3350935) (lf 549472143847866394) (lf 549472143847866394)) (node (lf 4353854987594686316566) (lf 102266795671606) (lf 4353854987594686316566) (lf 4353854987594686316566))) (node (node (lf 53328528793625) (lf 1933547) (lf 138555109113976) (lf 53328528793625)) (node (lf 62126769446959) (lf 4722911483303528562776) (lf 62126769446959) (lf 62126769446959)) (node (lf 139101174472877) (lf 3342697) (lf 139101174472877) (lf 139101174472877)) (node (lf 136354476007576) (lf 119859250413626) (lf 136354476007576) (lf 136354476007576)))) (node (node (node (lf 1171471) (lf 138553499295962) (lf 1835104) (lf 1171471)) (node (lf 160532187676712) (lf 7449960495) (lf 160532187676712) (lf 160532187676712)) (node (lf 4094074931) (lf 4722929499901061201980) (lf 4094074931) (lf 4094074931)) (node (lf 7047094345) (lf 85772107743256) (lf 7047094345) (lf 7047094345))) (node (node (lf 47832447049751) (lf 123709890961617) (lf 126458199326806) (lf 47832447049751)) (node (lf 15637815465) (lf 1990771) (lf 15637815465) (lf 15637815465)) (node (lf 35737953542169) (lf 576527830432464990) (lf 35737953542169) (lf 35737953542169)) (node (lf 53331750412361) (lf 119857371365406) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 121508719730843) (lf 66528037642343) (lf 128658296356966) (lf 121508719730843)) (node (lf 15906349229) (lf 8121147507) (lf 15906349229) (lf 15906349229)) (node (lf 35738222026805) (lf 3309861) (lf 35738222026805) (lf 35738222026805)) (node (lf 1761430) (lf 117659958689846) (lf 1761430) (lf 1761430))) (node (node (lf 35736342732825) (lf 68727060930667) (lf 35736342732825) (lf 35736342732825)) (node (lf 62126769446953) (lf 136905641238713) (lf 62126769446953) (lf 62126769446953)) (node (lf 1581215) (lf 3342711) (lf 1581215) (lf 1581215)) (node (lf 4501428942383386017818) (lf 131953878499386) (lf 4501428942383386017818) (lf 4501428942383386017818)))) (node (node (node (lf 43433863667727) (lf 6510338127) (lf 1982578) (lf 43433863667727)) (node (lf 56628540203047) (lf 1974385) (lf 56628540203047) (lf 56628540203047)) (node (lf 1499191) (lf 139104127525053) (lf 1499191) (lf 1499191)) (node (lf 1695823) (lf 138548666662936) (lf 1695823) (lf 1695823))) (node (node (lf 100066162573463) (lf 123709823778976) (lf 123159932829786) (lf 100066162573463)) (node (lf 58827831894059) (lf 1999091) (lf 58827831894059) (lf 58827831894059)) (node (lf 66524816023577) (lf 8658067521) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709085573265) (lf 131951999451166) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 10805829787) (lf 132506789404841) (lf 138553901154406) (lf 10805829787)) (node (lf 495422350444281894) (lf 7986896999) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 68723570860061) (lf 3244331) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332287348809) (lf 128655075131446) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 53330676293657) (lf 13429788191944845393964) (lf 53330676293657) (lf 53330676293657)) (node (lf 106114751766673) (lf 8389615731) (lf 106114751766673) (lf 106114751766673)) (node (lf 1499311) (lf 100065222246416) (lf 1499311) (lf 1499311)) (node (lf 1794202) (lf 1572928) (lf 1794202) (lf 1794202)))) (node (node (node (lf 95668115996815) (lf 6376087583) (lf 119860592590926) (lf 95668115996815)) (node (lf 127005875364007) (lf 4722875450107926020144) (lf 127005875364007) (lf 127005875364007)) (node (lf 531454995955236886) (lf 1056887) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 4058707078016750108686) (lf 113260167282716) (lf 4058707078016750108686) (lf 4058707078016750108686))) (node (node (lf 32437673631771) (lf 65427989127207) (lf 133055537627226) (lf 32437673631771)) (node (lf 102266259734699) (lf 2007157) (lf 102266259734699) (lf 102266259734699)) (node (lf 136902151184553) (lf 8657969249) (lf 136902151184553) (lf 136902151184553)) (node (lf 7852466261) (lf 123156980039726) (lf 7852466261) (lf 7852466261))) (node (node (lf 1318945) (lf 61030076604459) (lf 136355548954736) (lf 1318945)) (node (lf 11745452199) (lf 7986798647) (lf 11745452199) (lf 11745452199)) (node (lf 106115557187741) (lf 3293509) (lf 106115557187741) (lf 106115557187741)) (node (lf 136904298930391) (lf 138550679928886) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 123708011454623) (lf 138554371817644) (lf 123708011454623) (lf 123708011454623)) (node (lf 132504104607889) (lf 8255332459) (lf 132504104607889) (lf 132504104607889)) (node (lf 1581121) (lf 113259361976336) (lf 1581121) (lf 1581121)) (node (lf 68725987057755) (lf 126456722931776) (lf 68725987057755) (lf 68725987057755))))))
set_option maxRecDepth 65536 in
private def p2577796 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0622882890781 0xf0414282930789 0x11a600880d88783 0x8b2235c04507d1) (w 0x11be036846d8432 0x46a238c309065d 0x2b412d44738256 0x11de04b80d688eb)) (q (w 0xf9a23cc0e7030d 0x10ba23dc305060e 0x10ca217c2d105a6 0x10be217845505ba) (w 0xe0a23ec0b701b1 0xd6a1c1c06d00d2 0x23c082834906e2 0x45608a82cc820b))) (q (q (w 0xbb21adc0e701ad 0x5540c1447f849e 0xaea240c33500da 0x9ec1334483858a) (w 0x121e10c822a890b 0x12261f382fb07e9 0x85620782150815 0xf7a245c101028d)) (q (w 0x7641ee448d85c2 0x112a1e7c3d3079e 0x123e1e983fd0256 0xd42248c2f7061d) (w 0x10321a3c08f068e 0xb3c20143518096 0xcc41dd4403880a 0xcd4198844a8927)))) (q (q (q (w 0x92612b8248892b 0x11ec1f683090875 0x1044142841484af 0xeac111840a88f7) (w 0x116414783c48447 0xa2414183c2878b 0xa3c22343c3878a 0x2dc0a443bf877e)) (q (w 0x125e0818146878b 0xd1224cc26d0551 0x23c001834906e2 0x9be13783108007) (w 0x992188c1030289 0x25c06e43458476 0x127609581868937 0x46a134c27b04d1))) (q (q (w 0x4ac20c449f8206 0x85c20444a187ee 0xc8c23f44a3881e 0x9c08f4323865a) (w 0xcb603d8236823f 0x90a23fc01501b1 0x93c14e44a5812e 0x7dc02c81a6894f)) (q (w 0x7600e81a680b3 0x282254c1b50341 0x12ae1258245015a 0x106409683230822) (w 0x7440ef83cb0726 0x73c0e480350062 0x102c00e84a9082a 0x102200ec40d0436))))) (q (q (q (q (w 0x1022191c40d043a 0x72110c40b0442 0x8240fa401d80b2 0x12b608482bc80b3) (w 0x60a257c2cf065d 0xd0419744b1867a 0x12d602281ec8967 0x8b2132c19304c9)) (q (w 0xa5419744b78366 0x12ee00c81a48973 0x93c25ec1b10535 0x27604e8248897f) (w 0xcba124c3610315 0xa4425f436185f6 0x6660c68198897f 0xcba260c1a90341))) (q (q (w 0x1140f544c38666 0x12f619f84bc898b 0x62a0e1c18d0385 0x11d4125435d86ba) (w 0x1140a44475848a 0x7fc11544c782aa 0x132e022814a8993 0x7240e7803303cd)) (q (w 0x62e1af818a83cf 0xadc15e81130599 0xb4419c82e686bf 0xbc08e44cd849e) (w 0x12d618484b4899f 0x12da237c34308dd 0xcfc25f44b7844a 0x1346170832e897f)))) (q (q (q (w 0x23a1a4c349011d 0xd34047434b8696 0x23e1a7808e869b 0xd4a171c36f05c5) (w 0xdcc1a5434f86e2 0xd361b6834c8697 0x62a1a9c36d06b9 0xb54239418b86c6)) (q (w 0xd8e10f84b486bb 0x12da1adc28906b5 0x7540c5436d80d6 0x64c0cc41d583b6) (w 0x60417441998516 0xcba0edc29d061a 0x5540c2436f860a 0xdbe146836e86e3))) (q (q (w 0xd1a02bc05703e9 0xb54197415b82b6 0xb3c180832e86e7 0x12d602181ea88e7) (w 0x99c13580cd0501 0x70e0de81c28503 0x12c225bc00f034d 0x8040f544d382aa)) (q (w 0x31413c40418082 0xc40e541eb84c2 0x9d61b482748397 0xae2019c0330399) (w 0xd9a13cc1070592 0x6c411642c9868e 0xd341ab80ba86cf 0xd5e0e8846e8177)))))) (q (q (q (q (q (w 0x70a237c2550489 0x9f418c41c385ae 0x135e06680be89ab 0x3c6078834b06b1) (w 0xd1e07580ef068d 0x7121acc2c5056d 0x10bc19744d9837a 0x2be057825a89b7)) (q (w 0x96e1eb828d0799 0x612137c2f904dd 0x5640c144dd81ce 0x12c0fb44df8262) (w 0x138607283708097 0x7b226cc2d909b1 0x86420741ed8326 0x44c08544e38756))) (q (q (w 0x99a085c2bd056e 0x138a089c26b09ae 0x73c10a405b80b6 0x135e0b783f6842b) (w 0x128a02dc05b0429 0x90a02dc05b034e 0x7440e642158476 0x90e10d840c839b)) (q (w 0x5600a801706e9 0x541d6801106fd 0xd9e19f8366802b 0xff41d4806b06f5) (w 0xa6e199829a86f7 0xae215ac1bd0569 0x93c25e4115822a 0x12f613d82a88947)))) (q (q (q (w 0xa8215dc2bf0575 0x39c25342bf8512 0xc2425a44a78526 0x90616b8240896b) (w 0x2fe04f8171017d 0x119a00dc01b0345 0x125624a844d0676 0x138e0da81bb0029)) (q (w 0xe0c1ba80790761 0xf640d883cc86eb 0x139619f82be8707 0xf2a23ec28f08f9) (w 0x7402d44e782d6 0x13a601a840a803b 0xdc21bac37506f5 0xccc137437b866e))) (q (q (w 0x136610d84d884df 0x1020ccc21d0331 0x8740e14041843e 0x137e19884de8387) (w 0x12ba253c339094d 0xcdc18744af8662 0x7a610d81e889d7 0x49a109c2130455)) (q (w 0xcec11640bf817e 0x76e19881da824f 0xd9a020c2fb0081 0xcdc2704217842e) (w 0xd9e17b84ae8437 0xdba132c28d04c9 0xd0c1b8436f843a 0x11e61a0847886e3))))) (q (q (q (q (w 0x13aa15cc2cd0571 0x63422b42cd82ba 0x1c41cd44af885a 0x94e164825280e3) (w 0xb2620584e9039d 0xc3a137c15d04dd 0xbec18742bb8576 0xbcc18a82a8861f)) (q (w 0xec0128008862b 0xab425580a30162 0x9640c4816b05ea 0x24a004c16d01fa) (w 0xaa4165802584fa 0x8c006403b85e6 0xaac18d80d100a2 0x24c089827d0182))) (q (q (w 0xb7c252400d8596 0xf2c20b828f0476 0xef42098411056e 0x954006831904f6) (w 0x5a40b5803b049a 0x36004816d0312 0x8e18c82a505e5 0xee149828f089d)) (q (w 0x32028c03f0741 0xb2c04940238046 0x3407c80090046 0x360b683bc8013) (w 0x240b181670125 0x28e18381488047 0x142058c303092d 0x96418a4051808a)))) (q (q (q (w 0x26004802301fa 0x2409d813f0049 0x960b483e28047 0x2409d813f0125) (w 0xaa417784d481a3 0x3440b380f90012 0xb6c24f40098046 0xa3c05b84688047)) (q (w 0x634112819e81a3 0x3f600b842081f3 0x4ee14a828f0849 0x56a09fc2030315) (w 0xd1c1b5415982b2 0x80c124415b8586 0x81409f4163840a 0x364002809a827f))) (q (q (w 0x1c04c400581ae 0xd241a78004800f 0x266071837a800b 0x59e0aa83370305) (w 0xaaa0c5c34d04e9 0x93424c419f8376 0x8160db82388407 0x51a12cc19304c1)) (q (w 0x4ac0b341198232 0xcd410c84c884c3 0x9d619e849c8433 0x51a13ec34f0691) (w 0x4640c142a58606 0xaa6073837a8233 0xaea161c27b0555 0x11424582fd03fe))))))) (q (q (q (q (q (q (w 0xb3c21842bb85fa 0x8fe11f80da8597 0xbbe16982d908c5 0x133a179c1ff061d) (w 0xa4c211430f85c2 0xbc26c4315852a 0xc6e09584ce8633 0xd261c4827b070d)) (q (w 0xd3e14a8289084d 0x612109c1ff0425 0x114193814901aa 0xcac19382b481ab) (w 0xc9e17e8442856b 0xc24197815501a9 0x5660ac816281ab 0xc9a068c0e501a1))) (q (q (w 0xb3c21440e58612 0xb4e169831a82c7 0x137206ac33701a9 0xb2c219431b8682) (w 0x4ac21542cb85de 0x123421a42ef879a 0xdae031839a864f 0x24a1cdc0b70995)) (q (w 0xb5c1ea40cb8196 0xc1c209443185b6 0x116a21ac3e30867 0x11a622e84590012) (w 0x11661f780b708b1 0x122e1f28017074d 0x1222246c2d7089d 0xc241d740e581ca)))) (q (q (q (w 0xbf42324489874e 0xbdc1f844978606 0xfc224bc49707ea 0x10fa1f8c3010612) (w 0xfc61f883e70606 0xe561ca83090721 0x10fe1e88309078d 0x6220f6c30503d9)) (q (w 0x20e0b2808301ee 0x3de1fa80450885 0x59616782d108a5 0xe2a229c2d708c5) (w 0x114c22a4499859e 0x58c215416582ca 0x114616b845082c7 0x10a621182d70851))) (q (q (w 0x2060af80810311 0x9920afc0310725 0xc141cd4265860a 0x114e19d82ea8737) (w 0x12e2179c33505e5 0xa2c1a2449d844a 0x7b610e81ec868b 0xaea10ec2ff0689)) (q (w 0x33404942bb866a 0xe940218438819b 0xd160ec84d88087 0x127e22e828b08ad) (w 0x129622282910841 0x12e61f6828b07d5 0x10ee21c828b0875 0x4141aa80010135))))) (q (q (q (q (w 0x31c08780a50696 0x11f41cd80a301ba 0x6022828f016e 0x69a04dc28d0845) (w 0xc2421c401f803e 0xa141f540a387d6 0xa1422240c787de 0x5c00041058892)) (q (w 0x43e10381f08003 0xd2e1f080770721 0xfda019c0330815 0xc24206435582d6) (w 0x5e41d5439b87c6 0xdae1b583a88847 0xfea1d4c20b03e1 0xe621fdc3e10612))) (q (q (w 0xdae1b5807300da 0x10e61ff806d0765 0x10f2264c06d07f5 0x104a265c3ef0612) (w 0x136a267c4110516 0xef226ac3bd0076 0x26c22744d982ee 0xa2c14884248137)) (q (w 0x10d426a409b8136 0x5dc11381e702e2 0x10940b88112884b 0x1324244442582ee) (w 0x1ce039839c8913 0x44a15dc1550575 0x48c15e44c982ee 0x8942044123839e)))) (q (q (q (w 0x87c20642258756 0x684112421f8756 0x77c0e4422582f2 0x16c11781c889ab) (w 0x87c0f88223044a 0xdc0e7421f82f2 0x136e0ef8418844b 0x16c0f0821f0449)) (q (w 0x7ca111c2230392 0x8dc11181cf00aa 0x12c202ac32300b6 0xf2a0aec15d00de) (w 0x5741ce41f3843e 0x16c10482070836 0xe4c096822309ae 0xc8c02d84db03c2))) (q (q (w 0x1560e4805503e6 0x882096c00f08f9 0x740e7405580aa 0x68402a401d8446) (w 0x57619482cc80ab 0x90c205801d0645 0x72411781f0803b 0x7ce00e805500b6)) (q (w 0x135a112c4d500b5 0x7cc110422f84de 0x104c117839c83e7 0x81c0fc82230836) (w 0x7cc0da84150412 0x7ce02a805b003a 0x7ce0f981f10039 0x57210fc21f0215)))))) (q (q (q (q (q (w 0x106c20b839d0582 0x8240fc821f0832 0x88c26b805b0646 0x574112822082bb) (w 0x5740f8832282bb 0x7ca0aec22302ea 0x16c0ae81b50502 0x7840e5405580aa)) (q (w 0x154087801c82bb 0x1561b9801d80b6 0x131202dc01d065d 0xb541b741cb803a) (w 0x87e095848083e7 0x886223806d0801 0xed2111c01d0455 0x9d423342218442))) (q (q (w 0x130a112c37b07be 0x74114422b803a 0x8be03283f68453 0xaaa121c01d06c1) (w 0xa3420040998132 0x6c421e42ab87f2 0x1841d842cd883e 0xc8e1b583fd0746)) (q (w 0xca6210828d088d 0x1062197c01d08e1 0xf421b0c40f0676 0x1354107436b82d6) (w 0x48c085420f86be 0x1041d641238282 0x25c1bb4141873e 0x4f4040436f870a)))) (q (q (q (w 0x112c03683b88103 0xe7e133841286e7 0xf2c1fb833d03e6 0xb140b48419095a) (w 0xf8c10782b70626 0x48e091840d0812 0x7ce16a82db08c5 0x7cc1ed82cf07b9)) (q (w 0x10ac146845a83e7 0x10b4146845c841f 0x8b600e822c858b 0x7120e3c01d038d) (w 0x740f741c5803a 0x66e00e819a83df 0xd9a0cec01d0339 0x742684367803a))) (q (q (w 0xed600e8472875b 0x49a1edc01d0969 0x7406a4127803a 0x100600e84b281ab) (w 0xfda00ec01d0849 0x42a19bc41b066e 0xcdc0b4842582d6 0x7da231c41706b2)) (q (w 0x7c4104804d809a 0x11ce0b7816908e3 0x113e1f5847d089d 0x502151c2a304cd) (w 0x1074216841f037a 0x6f410083da8283 0xebc1cc83bb074e 0x2c41b542018012))))) (q (q (q (q (w 0x241d0844302ae 0x21c231820100a2 0xe92028c47300fe 0x504257818d0082) (w 0x71c25481bd0382 0x2418f81bd08de 0x21c23184730402 0x1441f3414180fe)) (q (w 0x1041cb405188e6 0x6f40a08029071e 0x21c03f820100a2 0x11cc00484630116) (w 0x1060e4840a8053 0x77c20540518052 0x7a2014c02900a2 0xa2028c1bd0326))) (q (q (w 0xc7c08c402982d2 0x5ec1de407f864a 0x22e0fc8222810f 0x136208cc1730779) (w 0x5c26c414189ba 0x29e05380d682af 0x71e05b837b04ed 0x12055c0ab04a5)) (q (w 0xa5402d4005814e 0x7a6143805a814f 0x92a100c2890801 0x6a4093409f813e) (w 0x9de081830e84a7 0xd0e1fb8343081d 0xdae1fb83410829 0x6841b581b50685)))) (q (q (q (w 0x9de13b83d2871f 0xcf620c833d07ed 0x9621cbc10f0685 0x96611d8321063a) (w 0x2c21c7c38f0811 0x70c208415382a6 0xe3c205846f081a 0xcf40ef841703a2)) (q (w 0xd0c19b810f0686 0xe66231833c8387 0x70e1b581c3055e 0x8d20abc1570335) (w 0x10203dc20d00f6 0x66e1cc81bd0386 0x103202bc20700ad 0xd0c0cd8337021e))) (q (q (w 0x10c0ba83ea8337 0x964237807b03de 0xd0c231826d0326 0xcdc0e1836b0336) (w 0x9ec209840d063a 0xcdc087833706d6 0x6641cf40438686 0x10440208057081a)) (q (w 0x15e11982350352 0x104420681990081 0xa9c24281a90826 0xd0c0218057040e) (w 0x91419b81c306d6 0x90411d839e80af 0x9342088041031a 0x118c021805704aa)))))))) (q (q (q (q (q (q (q (w 0xcf419081c306d6 0x118c18e80508087 0x14620681f9067a 0xe040cc846f0709) (w 0x6a40dd83ab0026 0x10c0e180510466 0x99a028c36b067a 0x4c02bc3870692)) (q (w 0xa5c11981bb0756 0x15e14b805680f7 0x15c07a82c30825 0x8c400b8013077a) (w 0xcdc028807b0756 0x1461b580430386 0x6ec1d5801306f9 0xdac0e180510472))) (q (q (w 0x70c02083430086 0xd0a009c337072e 0x1460f88337040e 0x15e1cf827b0825) (w 0x11bc02080f90821 0x3d602281ee80f7 0xeac02b819300f5 0x10c0e183370642)) (q (w 0x10341b5833d0026 0x16c009c38f00a2 0x14617783f88087 0x8aa03dc3330859) (w 0xa1402d40f985f2 0x3e614180f88333 0x4a0cdc12b0961 0xa4c23b41c382d2)))) (q (q (q (w 0x81e24983b883df 0x74e0e981d70491 0x8720ebc17f0085 0x5bc009421d8326) (w 0xfcc09583e08457 0x8ce0ca818a8463 0x33e067831704fd 0x16a120c30f0761)) (q (w 0xccc0cc424985b6 0x95616b84168333 0x60a00dc1b90035 0x294054811b0286) (w 0xfc20a1c17f0026 0x12f421e41838752 0x9ee180840c84b3 0x93c12c427f882e))) (q (q (w 0x12c13f4259849a 0xbbe16c8416854f 0x16a13fc27f00b5 0xc2421b431785de) (w 0xcf60db8408866f 0x2aa1a1c1a10811 0x79417a418f831e 0x11bc20a41398272)) (q (w 0x105419c841885eb 0x1ee03d84268673 0xbca1a4c3310855 0x1140a381cb0562) (w 0xbfc20941cb83fe 0x1162179c41703ff 0x36e06e80db01ce 0x62217fc2bd05e5))))) (q (q (q (q (w 0x103209ec0fb027a 0x106a1b5c413060a 0x4a1c0c41305f2 0x22409e40298052) (w 0x4f6106832c8113 0x126a00ec33b0039 0xd040a0432d8526 0x72e18181ca8283)) (q (w 0x12ea062c0c5038d 0x4c0c241c7836e 0xb9400e417f82fe 0xd441828412803b) (w 0xc1608582f2830b 0xd061c683310715 0xd461f9833107e9 0x1340fb804f03e1))) (q (q (w 0xd2e1a583e8809f 0x4de1c8813707e5 0xf1a1b9c3730809 0x3f41d842318462) (w 0x99c066826a81fb 0x5540818464819b 0x125a0a4c1490296 0xc0c20b41838306)) (q (w 0xe1e1ac838587c6 0xf8a1c5c0e70779 0xe1c1c7c41b05fa 0xe460d883ee870f) (w 0x33606682c7056d 0xe5403b83370695 0xc2422042c787f6 0x2ea1cac38707e6)))) (q (q (q (w 0x51c0a2800b0186 0xbcc167805a8017 0x30e0f282048177 0x16a0a2c2ef04fd) (w 0x2f41354147870e 0x3c0d38014840b 0x9fe0b984aa802b 0xf4a177c06f0745)) (q (w 0x2cc19642418482 0x51e0b8814685e7 0xe5e1fb806906f9 0xad616081030569) (w 0x51a129c1d904a5 0x51e0b5801304aa 0xfa212ac0e709c9 0x5c41c24337866e))) (q (q (w 0xc1c189839e8733 0xf8c1af82b703e2 0x5c41c383990736 0xcec19a8468856f) (w 0x17c11c43078026 0x186030839c8627 0x11bc19dc2d50831 0x1fe0aa807e8733)) (q (w 0xe6616f83990821 0x106c20a82a907ed 0x22e04581f08553 0x8d21cfc1550281) (w 0xcc417342098412 0x2ec20b42e78582 0xf40aa83c48177 0x83610682348743)))))) (q (q (q (q (q (w 0x105a1d1c0e709b1 0xaf420b435986b2 0xc1e19f8306857b 0x104c05b80250025) (w 0x106c1988418804b 0xd261a4842c867f 0xe261c683330711 0xe9620d83330829)) (q (w 0xcce1dd8333076d 0xe9e222833508ad 0xf7a183c307088d 0x4c0b583d3066a) (w 0x260048360866b 0x25404b824b0821 0x5a4085810c86c3 0x4a086c01302d6))) (q (q (w 0xc8406e43af884a 0x62417882388763 0xd22014c0130052 0xa410380170346) (w 0xa600784e3055a 0x1ec1c481b70349 0x3c19980170022 0x80c13140298052)) (q (w 0xc7420b823b042a 0xc1c0128321063e 0x5a41d78335012e 0x38c0f7407b8026) (w 0xe9c19a802500f6 0x126a03dc49508de 0xf2c00a80250642 0x56009816b02de)))) (q (q (q (w 0x11bc1f5831107a9 0x4c0b5831d08c6 0x540e1814d004a 0x33c0cf4015867e) (w 0x6ec009808d046e 0xec200ac07b002a 0x139c009408d804a 0x33c04b8410819f)) (q (w 0xa419f846f011a 0x1ec009801502de 0xecc008844e802b 0x11bc00a80e302de) (w 0x11bc1b781690026 0x4c00a80ff02d6 0x4404b84e68023 0x38c19080d70026))) (q (q (w 0x116a008c025002a 0x11fa014c45d0662 0xd0401280e30642 0x44009801501fe) (w 0x6d409681a2811b 0x70c1a8808d0692 0x5407180110052 0x12a4204401180f6)) (q (w 0xa60dc81a0802b 0x5400980090021 0xc8418f82148013 0x1ee0b783aa8023) (w 0x2400b83610761 0x8ac1d580cf004a 0x7bc14c80108013 0x10542098411012e))))) (q (q (q (q (w 0x12ac0678009004a 0x46069801302d6 0x4340088483082d 0x241d280090672) (w 0x4c0b481128013 0x7a004c00901a6 0x24006401181a6 0x3602d80098026)) (q (w 0x102009c0610755 0xfda012c1c103c2 0x70402040138026 0x186004824280b7) (w 0xeb2046c009014d 0x240f440a78012 0x35e0aa80b0819f 0x2a086c0090939))) (q (q (w 0x2e05481030252 0x1362094c1550395 0x24124412d852a 0xeac00b8408833f) (w 0x15600480548347 0x61a083c107082d 0x2411641878012 0x70e0048228834b)) (q (w 0xbb20e5c00905d5 0x2417441e98012 0x80e004829e83df 0xc32103c0090539) (w 0x2411142298012 0x42608484168447 0x121a115c0090541 0x24248422d8012)))) (q (q (q (w 0x90e15784028477 0x105a124c4ad082d 0x241b6426386be 0xa76004846c8533) (w 0x105a14fc0090769 0x24197410b8216 0xab600482be8543 0x105a08ac115082d)) (q (w 0x9e420b42b98572 0xafe15782ca84f3 0x10a20b2c2af02c9 0xabc0b142cb855e) (w 0xba6157849682c7 0x105a0f9c2af03e5 0x2418b41238246 0xabc15342eb855e))) (q (q (w 0x5261578148854f 0x5120c1c2af0305 0xe120a2c009055e 0xaec20b42ed855e) (w 0x33606684168577 0x51a109c0090425 0x240454147855e 0xabc00480ba8117)) (q (w 0x10fc09583948013 0xabe218800c8177 0xbc61f2828d07d9 0xef2183c1f30019) (w 0xe64006428f851e 0x80c0c78206861b 0x80e16b800c831f 0xa82103c0770725))))))) (q (q (q (q (q (q (w 0x7440e1431185ae 0xc5e13682288387 0x3218ec2890019 0x9fc085431f8522) (w 0xcbe1c3800c8643 0x7a2198c03b0019 0x5ec1d54333849a 0xce61478412866b)) (q (w 0xcfe1fb806d081d 0xe6c00643418756 0xd4601881ce8693 0xfdc1ce806f0725) (w 0xd861b5800c86bf 0x7ba1b6c4b90019 0x45c085436f8256 0x474003811a870b))) (q (q (w 0xf4414582a0800f 0xe7208dc3d5078e 0xeac031c40f00c6 0x103c035837c8713) (w 0xbbe03b82ee80d7 0xe4c177807107f9 0xbbe067841480e3 0x32039c07307ed)) (q (w 0x21410443a5859e 0x5dc19883bc810b 0xbe617c800c8413 0x32198c2a107c5) (w 0xa2c17c41838306 0x9a406582c285f3 0x2fa04ec09d04f2 0x2460488107022a)))) (q (q (q (w 0xdac10282490955 0x2b605680cc817f 0x48404e80910571 0x2b423a82a3024a) (w 0x9ac19082450496 0x2760e881c88123 0x2b61d5822f0725 0x172065c1d10665)) (q (w 0x99200cc07d0032 0x85202ec19303d6 0xa1c0ce407d85ae 0x41e175840a819b) (w 0x42a08ac1650019 0x8fc15641218862 0x72c158811c824b 0x10bc006419d8256))) (q (q (w 0x3d412f814a8397 0x8560bb83c083d7 0x1052033c06700f5 0x21a03dc409050e) (w 0x92a117c409052a 0x44c06040df81be 0x47e08f81ce8183 0x105206fc0df0181)) (q (w 0x68c06e423f802a 0x97e046840881bb 0xc3a132c17101bd 0x9fc06f42698942) (w 0x6c404540df84ca 0x99601783448117 0x73c0e481e1006d 0x68c153800c84f3))))) (q (q (q (q (w 0xcb416b83bd0526 0x12dc196427f877a 0x2cc1e5827f0547 0x3041de80df0822) (w 0xf2a13fc0c102e2 0x9fc060824905e6 0xab61de80df0822 0xab40d1804b06c1)) (q (w 0xf2c16f83bd0526 0x104413f80c10492 0x372156c19701be 0xef41e580970526) (w 0xd6c26b40dd832e 0x106a158c485082a 0x12c20682b100c2 0xa4c05982ad01ba))) (q (q (w 0x9241e5809705be 0x37c208827f0182 0x2cc15140dd877a 0x9fc06082490796) (w 0x10241de80df0822 0xe3c00640c181ba 0x102407081a681bb 0x2f419840e18182)) (q (w 0x2cc16b821d0826 0x104407082910182 0x38205ec40d01be 0x87606f8411063e) (w 0x102c13fc4d50831 0xa8e20882dd05a2 0xab61cd820506d5 0x106a158c0c1043a)))) (q (q (q (w 0xd541ac83e3098e 0xb441e584190492 0x2cc05e82b105be 0xab420680df0822) (w 0x2f606083350182 0x482158c1730181 0x87610e82b982ee 0xb0e06f80c10562)) (q (w 0x103c13684bf0829 0x11c413384850832 0xb0c21a838f070e 0x37c20880e10562) (w 0x128c20a42b1817a 0x99c242841904da 0x341488435070e 0x7dc0f880470422))) (q (q (w 0x104407082910423 0x2f4158804b0572 0x89e11380df0182 0x103c06ec10f01b9) (w 0xac402582b9044e 0x38414880c1017a 0x37205ec0df0822 0xae420880e10522)) (q (w 0x89e06f80c10096 0xae41138211081d 0x38414880c10096 0x132108c0df0822) (w 0x844026c1f10416 0x37c10e80c08423 0x37c108838e81bf 0x2aa060c0c102e6)))))) (q (q (q (q (q (w 0x61c10b81110322 0xb2c00640ab82fe 0x19e033839281bf 0x44616d83030019) (w 0x103a0b9c33b0019 0x5bc0b5827900ce 0x104a0c8c02500cf 0x5a4085811300fa)) (q (w 0x1044127809702d6 0xef40508289048e 0x3fc07980af082a 0x5ac04981610312) (w 0xe404181e30832 0xe60e781c10082 0x40c20680450549 0x5341f1804f0216))) (q (q (w 0xe407d80890102 0xf2c033816b0756 0x6441c4805f02d6 0x10603583aa8073) (w 0x102027c0550795 0xe60b781910072 0xcda020c4390889 0xe41a040558912)) (q (w 0xe4c0f0808480cf 0xeac034806506fa 0x4c033803907ee 0x1641af40658072) (w 0x19e01c81cf0062 0xe741e581530215 0x11c0bc83f707c6 0x19e01c8067007a)))) (q (q (q (w 0x5ec00c825f0779 0xdf41c9815f05b6 0x1e403b810b0796 0xe420783f702f2) (w 0x103a00cc06500ce 0x19c00c804700e6 0xfda00cc03900ca 0x73c01c8031040e)) (q (w 0x1d41c94031881e 0xe41fb837d02ba 0x48c11b40658062 0x4f420d406b80be) (w 0x8bc0378367073a 0x77c03583f70832 0x5741c980390626 0x5e4027406b838e))) (q (q (w 0x136c19e8415050e 0x6403581bb0392 0x2b200cc0650062 0xc600c8039004a) (w 0xd02027c3970755 0x6601c80190062 0xd02018c01b0779 0xe4056406583c2)) (q (w 0xe4032805a80d7 0x73c01a810a80b7 0x1ac00c806704f6 0x7d4105841a806b) (w 0x1c41a5804705fa 0xe40358035058e 0xd61a880198032 0xd41a080250031))))) (q (q (q (q (w 0x16c05640198072 0x6600c81750072 0x960b5816d0955 0x5fa01ac1ff0405) (w 0x6740e2403982a2 0x16e1cf843c808f 0x952032c39f0891 0x5142054067849a)) (q (w 0x1be235843680d7 0x11a005c1810015 0x2f41354047805e 0x1154145845a80e3) (w 0x1d614583d680e7 0x1de1bd800b02cd 0x1e60aa80b10795 0x1f61ec828507a9))) (q (q (w 0x102a040c06107e9 0x9f40034083814e 0x2260948466800f 0x1132049c2cf0831) (w 0xf2a050c3d304c2 0x420940af82ee 0x2f614f83f28003 0x10141ee80d708cd)) (q (w 0x2f404982a081af 0x2bc00083bc8127 0x24411e839907c6 0x24412b800d0126) (w 0x15a000c40d0126 0x202bc001051a 0x11406b4091825a 0x2be0aa841a8127)))) (q (q (q (w 0xfdc02283cb0162 0x15e04883e300ae 0xa5402b84d90215 0x66c1e840018002) (w 0x4206405782aa 0x2461d283f28003 0x2f6000829f0855 0x1262048c27b0121)) (q (w 0xb3c22d80d10052 0x2441508243077a 0xc1c24280bd013e 0x2241f9409184f6) (w 0x22616782430896 0x24404482a10101 0x10b2040c001002a 0xf9421583cd04c2))) (q (q (w 0x4ec26c408987f2 0x2f600084088123 0x744068c4c10349 0x35e04f83bf0392) (w 0xa3c22d81d901a1 0x35c2058177077e 0x5405e8081090a 0x50c00140158002)) (q (w 0xac0c3814b0172 0x103a001c11d005a 0x6840d481b5053a 0x7aa015c1c903a2) (w 0x1141ee845b0206 0x4ac120402d837a 0x2e61e781d90206 0x2e418c80d107a5))))))))) (q (q (q (q (q (q (q (w 0x9941fe40b980a6 0x12a401680b90792 0x12141f1802b0816 0x20413d8015017a) (w 0xef406a841a802b 0xf8c1fb832b02ee 0xb4a015c081002a 0x11403c83df0206)) (q (w 0xf2415a8406805b 0x101a016c40b005a 0x254126835d05ce 0xf2c081824b048a) (w 0x24c01681c903a2 0xcac00a802b07c6 0x6e400f40158102 0x14c0bb801f8342))) (q (q (w 0x5408580bd0057 0x14c04f801e802b 0x5600a840c805b 0xb040aa83170131) (w 0x724065824480f3 0x102401483968103 0x33a000c0150002 0x112c2248015859e)) (q (w 0x23426c40298842 0x600084748127 0x2660d880ab0455 0x2641a381d305c5) (w 0x7f40a08151029e 0xcac11e822d053a 0xa72055c1b1022e 0xb541e5409d813a)))) (q (q (q (w 0x1600284788173 0x10b205ec2830825 0x137c11940cb8436 0x88a067c2290476) (w 0x34622981dd02b2 0x13ac128813f06c9 0x61c07680d106de 0xfd4160845303ba)) (q (w 0xfcc0f9823d05d2 0xf940d98231078e 0xa5c1bc848507d2 0xc0c00540d18992) (w 0x3561ee84670902 0x102c01381cd0531 0x40c095830f023a 0x33a013c3df071a))) (q (q (w 0x9741bb80e901da 0x55418184c9052e 0x9c10f82c101a2 0x121411280d503e6) (w 0x9e12e84c901a2 0x9c1e680770859 0x34418184c904ba 0x2842254027890a)) (q (w 0x33e181808c8143 0x9c06780cb06fd 0x7cc06884850142 0x14c02640278992) (w 0xc0c12e80768143 0x10ac08683dd08ce 0x8a203bc30303e6 0x59c05480f10192))))) (q (q (q (q (w 0x55416084df06f6 0x8a054c30307be 0x5440a780f1014a 0x66c0958021052e) (w 0x7cc06780a904ea 0x841f180a100ee 0x414b84c9004e 0x426480a10112)) (q (w 0xf9400a83f28043 0x5601082ed07de 0x544011c2870131 0x117c0a0845f047a) (w 0x24a013c45f0746 0x9c16780150606 0x75a013c0150042 0x7cc1774077850e))) (q (q (w 0x541818021004e 0x226181831c804f 0x3ac077814f000d 0x14408181870336) (w 0x2241de8177079a 0x9c213842b02c6 0xa400a8021047a 0x1e01080150606)) (q (w 0x14c00ac04d04c5 0x1c013c0010043 0xa60508000800f 0xfba011c0390045) (w 0x3841354039863a 0x11c41fb8007032e 0x11c419f800100a6 0xef2003c00100a6)))) (q (q (q (w 0x2420c4051813e 0x12041624089800e 0x24412d812b009a 0x224107832905e2) (w 0x24e003800100a6 0xafc02981830645 0xaac00640998032 0x1c0ff80930486)) (q (w 0xf2c09580808127 0x5dc1e14081859e 0x94c03c409f805a 0x123c09583df03fe) (w 0x27c1f180810816 0x1c04984190112 0x11c1ef40a58052 0x29413b81d909a6))) (q (q (w 0xf8c040840b0052 0x22404f832b0832 0xa623a80070126 0x24c04c801b051d) (w 0x1c029822106ea 0xa0c004401b8052 0x884036801b0892 0x1c029802906e6)) (q (w 0x70c0e4401b87ee 0x6c013402983f2 0x1c04880888037 0xb40298001002a) (w 0xa34183402788ea 0x7fc01384090826 0x14c0008015000e 0x623a801b0952)))))) (q (q (q (q (q (w 0x1e1f984b90011 0xa8200ac4850002 0x40b2844100e6 0xef401d80428037) (w 0x7fc000816502ee 0x46c1eb4027890a 0x12140008165004e 0xb60ff81d6804f)) (q (w 0x5940ff80030825 0x5440a781030256 0xb421d80450162 0x121400081650036) (w 0xf52001c015004e 0x284001401580ea 0x6e00081148007 0xc000847b04f6))) (q (q (w 0x6a001c053009a 0x1362013c00305d2 0x2c1ee402d862a 0xef40b3837b02ee) (w 0x11541f984670526 0x2e12e82e90002 0xf7c13580b30291 0x3dc14983bd02ee)) (q (w 0x9c174800108ae 0x15a01dc3e30006 0x401d801d0252 0xf8c00180270016) (w 0x2c060826a8017 0x59c0bb848e8017 0x11142268293077a 0x4013800b07d2)))) (q (q (q (w 0x127c004400b8006 0x4001800b08ce 0x115403980348013 0x5200ec0010016) (w 0x74104800d04c2 0x1c17481650012 0xe00080030016 0x26a003c4850835)) (q (w 0xc000801b0952 0x5dc03e4007800e 0x1c23d801a8013 0x1e2003c2ed0002) (w 0x3240c5400b85ee 0xdec114823b032a 0xb0412e829705ee 0x4c400383e302aa))) (q (q (w 0xf8c2698419026a 0x116a00ac0070832 0x40b2845505f2 0xdb200dc015000e) (w 0x2a00ec2f702ca 0x74013809b036a 0xc00080150036 0x66422f4003800e)) (q (w 0x2e17b816508aa 0x9cc04781d50065 0x8c409b813504e2 0x7440f781db09be) (w 0x31c1f784cd049e 0xb0417b816507d6 0x2c0958008802b 0x5401384d30782))))) (q (q (q (q (w 0x400380030016 0xb44208400387ee 0x1e20c8001001a 0x6fc0a7815b0995) (w 0x7a40cd848503de 0xc940c380e304b2 0xc241ca80e504ae 0x28c15b843f0176)) (q (w 0xc1f180070002 0x2400180208013 0x2418582628013 0xac01640098006) (w 0xc004810b042a 0x1292001c3f70002 0x2614981050062 0x2e00080190395))) (q (q (w 0x5620482910821 0x65c2088285047d 0x1540054015802a 0xdd4004800300a6) (w 0x1b400080530082 0x5400340098006 0x600080090736 0x14c238833f0005)) (q (w 0x11bc000c3f70002 0x1e0cf83ca8007 0x261a683690189 0x41c381c9020d) (w 0x10240d884148017 0x4bc004818e802b 0x3640c380b50266 0x11241c981ad01ce)))) (q (q (q (w 0x5407e83e90842 0xb940298177077a 0x40f18003047a 0x41c380070016) (w 0xd5c207400780d6 0x1c1c381070392 0xe7c21640078002 0xfa4032844c8013)) (q (w 0x5610983f48017 0x118200dc39107c9 0x6c4004401d8576 0x26166801b003a) (w 0x860bb838b06e1 0x8421680ab0019 0xe1c1728015003a 0x16c22140158002))) (q (q (w 0x2c004801507ce 0x4001800706b2 0x2e03f80608013 0x5602281b108c2) (w 0x34216804500fd 0xe0c166801b002a 0x2741938076802b 0x11842168219070e)) (q (w 0xe1c1ac80150432 0x40018007081a 0x2c1e940038012 0xfa421b806f089a) (w 0x1c1ac80090006 0xd41f540038002 0xd4c1b4805c800f 0xd8c07a81fb0566))))))) (q (q (q (q (q (q (w 0xa5c1c3848d0326 0xe1c0d581af001a 0x41c380de8013 0x12340c981568017) (w 0x1c00580090542 0x1e000830b090a 0x261c3820307d5 0x4a4004831108ad)) (q (w 0x1e00080070012 0xf8c15d83590835 0x10340008003000e 0x39c0928038800f) (w 0x13641f780530916 0x41c383eb0036 0x39c09280228013 0x23400b84150362))) (q (q (w 0x5dc1de840905ca 0xc0008009070e 0xaba003c40f000e 0x1c0018001070e) (w 0x106a001c0070216 0x13408984130742 0x5dc1de83e303ee 0xc000838700a6)) (q (w 0x7240f180368007 0x4840064007839e 0x2e08883e28013 0x29a00ac16d0225) (w 0xa3c00440178512 0x940b5841302da 0x542194009802a 0xe72004c3e30012)))) (q (q (q (w 0x11401f840d00b2 0x34c0be4015807a 0x7606983c08037 0x12aa010c0d30785) (w 0x8141de402381a6 0x9e15683bc804b 0x7a015c0d30671 0x64205401f81a6)) (q (w 0x2400083aa8033 0xfda018c087005b 0x83400940338012 0x794056403580be) (w 0x2f420a4035806a 0x6a005c0710016 0x2c1c2401b8012 0x45c03883048017))) (q (q (w 0xc4038802b02e6 0xe1c186800a8057 0x1c426740318056 0x2c14b82f50062) (w 0xae1e5800b8056 0x5e4015403189b2 0xc2016c02d006f 0x51c1ff401b8036)) (q (w 0x74016801b0012 0x6dc1a1401b8062 0xb5c10040118022 0x84197401d87d6) (w 0xe601680710062 0xb41c3801d07dd 0x544002401d8062 0x39c05b817f029e))))) (q (q (q (q (w 0xe4228848d05ae 0xc403880210016 0xb2002c01b003a 0xaa2002c00506b2) (w 0xf8c00280310012 0x25400780da800b 0xc4010824b034e 0x3e03880050066)) (q (w 0x3a008c1970021 0xdf200dc0090682 0xcc03480ad0186 0x17c01680090036) (w 0xc400f83ab001e 0xc1d5400f806e 0xd3c01580330007 0xdc00780090062))) (q (q (w 0xac0bc80048037 0x2ba00ec475000b 0x3416c831b06b2 0xb941c3827f0816) (w 0x1054028807b003a 0x141e583f707c6 0x3c00580090036 0x104c1368266800b)) (q (w 0x6a40fc81ed0536 0x8d4126841b081a 0x4e401a80850472 0x13c000801503ca) (w 0xd041d58013015a 0x141e5805f0012 0x102420a83e30016 0xf2c0bc800f00f6)))) (q (q (q (w 0xd0400140058016 0xfdc00583cb001e 0x11bc20840038012 0xeac00180010522) (w 0x3c20480050012 0xa8c06e4003806e 0x102420882910006 0xc1518349001e)) (q (w 0x104400784090522 0x11bc00084228007 0x2c00283cb0006 0xe0b480018012) (w 0x2002c0490001 0x464000400982e2 0x3e0ba80008017 0x2009c1090001))) (q (q (w 0x12c00040158492 0x7615380008037 0x2010c1850001 0x2fc0004025804a) (w 0x7fc00982fe8003 0xae0e881268027 0x1420780630115 0x2e413f402d83ee)) (q (w 0x45c053840b011a 0x5ac13783f68063 0x104c1c080310796 0xb4087841b0502) (w 0xeac03d84150812 0x141ce81f103f2 0x1c23a400583ee 0xb8407c403180a2)))))) (q (q (q (q (q (w 0x43c20d80310816 0x14420983cb005a 0x10542048005004a 0xc0400040058756) (w 0xac20c4001881a 0x6420580070392 0x1e0d88117002e 0x103c00380090795)) (q (w 0x1400084150812 0x45c13c8082800f 0xb3c13f40098002 0x54175840b063a) (w 0x105400380090796 0x1e002800100f6 0x14401880830795 0x1ec0028001000e))) (q (q (w 0x47c2054001801e 0x25c08080cd031a 0xc0400a83cb057a 0x104420a8409064a) (w 0xf2a002c40d0002 0xb5c16f8007802a 0x6c4002800c8013 0x1054204840f005a)) (q (w 0x4208800900f6 0x3e038836a800b 0x3c08782810701 0x341d581a3000a) (w 0x4208800900f6 0x7e4031822c800b 0x9c1c081f10752 0x6c4006840f004a)))) (q (q (q (w 0x1ec20a8409081e 0xeac00084110012 0x43c1c04017800a 0x5c0068025004e) (w 0x1044004807b000a 0xc1fb40058002 0x9b41ac8419094e 0xdac17d82670836)) (q (w 0x42088415003a 0x34002801b081a 0x4208800900f6 0x5c013800c802f) (w 0x104400480050036 0x8a000c07b0002 0x7c2002c46f03ce 0x102c00c840f0052))) (q (q (w 0x47400184a0802f 0xd641928017005e 0x4c1e5838103fe 0x1c41b582ff0202) (w 0xe041b5810f0756 0xdac0fb802100e2 0x24086401380e2 0x102420580050822)) (q (w 0x1a000c0130002 0x97a002c2e105b2 0x600080050026 0xeaa003c0050019) (w 0x32000c00b0002 0x1c4209828d0026 0x43420440198812 0x8a00ec3ab0026))))) (q (q (q (w 0x7415182cf002a 0x1c000840b04fe 0x1c4209828d0026 0x14413c40158812) (w 0x420580190546 0xa340098007002a 0x620480710826 0x1416480230821)) (q (w 0x4c00680010012 0x1c42098409051a 0x3a000c001010e 0x7c0004007802e) (w 0x6a403383548027 0x10440d08023048a 0x103c003831d0012 0x440008013082a))) (q (w 0x40413440018002 0x7fc17f800306b2 0xadc03883cb0702 0x105414483ab001a) (w 0x600080050026 0x2400d800f0019 0x5e401184110526 0xb0002)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2577796 : (runProg 5 (evenMask 217) (s2577796,get4 s2577796 0) p2577796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  intro h95 h97 h143
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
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
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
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
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577796 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z2339,Z4074,(R u1 Z9 1)⟩,⟨Z815,(R (R Z2805 u102 102) u114 114),Z815,Z815⟩,⟨Z1235,(R u63 Z3136 63),Z1235,Z1235⟩,⟨Z1617,Z3908,Z1617,Z1617⟩⟩,⟨⟨Z353,(R u63 Z2399 63),Z4105,Z353⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2884 u184 184),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u95 Z1378 95),(R u63 Z3234 63),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z3951,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119)⟩⟩,⟨⟨Z622,(R Z2615 u179 179),Z4131,Z622⟩,⟨(R (R Z1075 u69 69) u81 81),Z2966,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z1447,(R u63 Z3273 63),Z1447,Z1447⟩,⟨Z2170,Z4028,Z2170,Z2170⟩⟩,⟨⟨Z780,(R Z2721 u181 181),Z4164,Z780⟩,⟨(R u95 Z1169 95),(R u63 Z3037 63),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z1538,Z3641,Z1538,Z1538⟩,⟨Z2256,Z4050,Z2256,Z2256⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z2359,(R u97 Z4080 97),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z820,(R u63 Z2815 63),Z820,Z820⟩,⟨Z1274,(R u63 Z3140 63),Z1274,Z1274⟩,⟨(R Z1658 u128 128),Z3914,(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩,⟨⟨Z519,(R Z2458 u176 176),Z4111,Z519⟩,⟨(R u18 Z981 18),(R (R Z2907 u119 119) u128 128),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1395,(R u63 Z3239 63),Z1395,Z1395⟩,⟨Z2011,Z3966,Z2011,Z2011⟩⟩,⟨⟨Z654,(R (R (R Z2645 u99 99) u119 119) u123 123),Z4137,Z654⟩,⟨(R u18 Z1089 18),Z2998,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R (R Z1471 u31 31) u157 157),Z3488,(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩,⟨(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z4035,(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123)⟩⟩,⟨⟨Z785,(R (R (R Z2748 u113 113) u119 119) u125 125),Z785,Z785⟩,⟨Z1196,(R Z3093 u188 188),Z1196,Z1196⟩,⟨(R u127 (R u95 Z1583 95) 127),Z3813,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R Z2297 u173 173),Z4056,(R Z2297 u173 173),(R Z2297 u173 173)⟩⟩⟩,⟨⟨⟨Z308,(R (R Z2381 u102 102) u106 106),(R u97 Z4092 97),Z308⟩,⟨(R u82 Z910 82),(R u63 Z2823 63),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u18 Z1299 18),(R Z3201 u190 190),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u34 Z1813 34),Z3924,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨Z545,Z2476,Z4121,Z545⟩,⟨Z1021,Z2922,Z1021,Z1021⟩,⟨Z1407,(R u63 Z3265 63),Z1407,Z1407⟩,⟨Z2019,Z3972,Z2019,Z2019⟩⟩,⟨⟨Z712,(R Z2670 u50 50),Z4154,Z712⟩,⟨Z1126,(R u63 Z3023 63),Z1126,Z1126⟩,⟨Z1502,Z3496,Z1502,Z1502⟩,⟨Z2223,Z4040,Z2223,Z2223⟩⟩,⟨⟨Z790,Z2767,Z790,Z790⟩,⟨Z1205,Z3117,Z1205,Z1205⟩,⟨(R u127 (R u95 Z1592 95) 127),Z3866,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z4062,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125)⟩⟩⟩,⟨⟨⟨Z335,(R u63 Z2392 63),(R u97 Z4100 97),Z335⟩,⟨(R Z940 u17 17),Z2877,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1345,(R (R Z3225 u125 125) u128 128),Z1345,Z1345⟩,⟨(R Z1979 u167 167),Z3940,(R Z1979 u167 167),(R Z1979 u167 167)⟩⟩,⟨⟨Z601,(R (R Z2486 u111 111) u128 128),Z4127,Z601⟩,⟨Z1043,(R (R (R Z2960 u113 113) u123 123) u125 125),Z1043,Z1043⟩,⟨Z1430,(R u63 Z3269 63),Z1430,Z1430⟩,⟨Z2047,Z3979,Z2047,Z2047⟩⟩,⟨⟨Z761,Z2691,Z4158,Z761⟩,⟨(R (R Z1153 u31 31) u151 151),(R u63 Z3030 63),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨Z1513,Z3546,Z1513,Z1513⟩,⟨Z2229,Z4046,Z2229,Z2229⟩⟩,⟨⟨Z797,(R Z2779 u50 50),Z797,Z797⟩,⟨Z1223,(R u63 Z3126 63),Z1223,Z1223⟩,⟨(R u127 (R u95 Z1598 95) 127),Z3902,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2329,Z4067,Z2329,Z2329⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2341,Z4076,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z817,(R u63 Z2808 63),Z817,Z817⟩,⟨Z1248,(R u63 Z3137 63),Z1248,Z1248⟩,⟨(R (R Z1629 u31 31) u160 160),Z3909,(R (R Z1629 u31 31) u160 160),(R (R Z1629 u31 31) u160 160)⟩⟩,⟨⟨Z394,(R u63 Z2401 63),Z4108,Z394⟩,⟨(R (R Z969 u67 67) u81 81),Z2897,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u95 Z1379 95),(R u63 Z3235 63),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R (R Z2008 u101 101) u111 111) u119 119),Z3952,(R (R (R Z2008 u101 101) u111 111) u119 119),(R (R (R Z2008 u101 101) u111 111) u119 119)⟩⟩,⟨⟨Z628,(R Z2616 u179 179),Z4132,Z628⟩,⟨(R u18 Z1077 18),(R Z2990 u50 50),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1452,(R u63 Z3274 63),Z1452,Z1452⟩,⟨(R Z2191 u171 171),Z4029,(R Z2191 u171 171),(R Z2191 u171 171)⟩⟩,⟨⟨Z781,(R Z2722 u181 181),Z4165,Z781⟩,⟨Z1182,Z3042,Z1182,Z1182⟩,⟨Z1539,Z3756,Z1539,Z1539⟩,⟨Z2259,(R u97 Z4052 97),Z2259,Z2259⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z2365,(R u97 Z4082 97),(R u1 Z211 1)⟩,⟨Z822,(R u63 Z2817 63),Z822,Z822⟩,⟨(R (R Z1282 u73 73) u81 81),Z3177,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3916,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z524,(R Z2459 u176 176),Z4112,Z524⟩,⟨(R u18 Z985 18),(R (R Z2909 u119 119) u128 128),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1401,(R u63 Z3241 63),Z1401,Z1401⟩,⟨Z2013,(R u97 Z3968 97),Z2013,Z2013⟩⟩,⟨⟨Z660,(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),Z4139,Z660⟩,⟨(R u82 Z1103 82),Z3004,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1473 u31 31) u157 157),Z3489,(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩,⟨(R (R (R Z2219 u105 105) u111 111) u123 123),(R u97 Z4037 97),(R (R (R Z2219 u105 105) u111 111) u123 123),(R (R (R Z2219 u105 105) u111 111) u123 123)⟩⟩,⟨⟨Z786,(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125),Z786,Z786⟩,⟨Z1197,(R Z3094 u188 188),Z1197,Z1197⟩,⟨(R u127 (R u95 Z1586 95) 127),Z3849,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R Z2299 u173 173),Z4059,(R Z2299 u173 173),(R Z2299 u173 173)⟩⟩⟩,⟨⟨⟨Z309,(R u63 Z2385 63),(R u97 Z4094 97),Z309⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z2824 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1323 82),Z3220,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1866,(R u97 Z3927 97),Z1866,Z1866⟩⟩,⟨⟨Z548,(R (R Z2482 u111 111) u128 128),Z4122,Z548⟩,⟨Z1023,Z2926,Z1023,Z1023⟩,⟨Z1411,(R u63 Z3266 63),Z1411,Z1411⟩,⟨Z2020,Z3975,Z2020,Z2020⟩⟩,⟨⟨Z724,(R Z2671 u50 50),Z4155,Z724⟩,⟨Z1129,(R u63 Z3024 63),Z1129,Z1129⟩,⟨Z1503,Z3498,Z1503,Z1503⟩,⟨Z2224,Z4041,Z2224,Z2224⟩⟩,⟨⟨Z793,Z2768,Z793,Z793⟩,⟨Z1216,(R (R Z3119 u123 123) u128 128),Z1216,Z1216⟩,⟨(R u127 (R u95 Z1594 95) 127),Z3868,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R (R (R Z2324 u101 101) u105 105) u111 111),Z4063,(R (R (R Z2324 u101 101) u105 105) u111 111),(R (R (R Z2324 u101 101) u105 105) u111 111)⟩⟩⟩,⟨⟨⟨Z336,(R u63 Z2394 63),(R u97 Z4102 97),Z336⟩,⟨(R Z941 u17 17),(R Z2880 u184 184),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z1363 u31 31) u155 155),(R (R Z3227 u125 125) u128 128),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩,⟨(R Z1982 u167 167),Z3946,(R Z1982 u167 167),(R Z1982 u167 167)⟩⟩,⟨⟨Z609,Z2499,Z4128,Z609⟩,⟨(R Z1046 u17 17),(R (R (R Z2961 u105 105) u123 123) u125 125),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1433,(R u63 Z3270 63),Z1433,Z1433⟩,⟨Z2057,Z3980,Z2057,Z2057⟩⟩,⟨⟨(R u95 Z767 95),(R (R Z2699 u100 100) u114 114),Z4160,(R u95 Z767 95)⟩,⟨(R (R Z1154 u31 31) u151 151),(R u63 Z3031 63),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨Z1515,Z3553,Z1515,Z1515⟩,⟨Z2231,Z4047,Z2231,Z2231⟩⟩,⟨⟨Z807,Z2781,Z807,Z807⟩,⟨Z1225,(R u63 Z3127 63),Z1225,Z1225⟩,⟨(R u127 (R u95 Z1599 95) 127),Z3903,(R u127 (R u95 Z1599 95) 127),(R u127 (R u95 Z1599 95) 127)⟩,⟨Z2330,Z4069,Z2330,Z2330⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z2343,Z4077,(R u1 Z100 1)⟩,⟨Z818,(R u63 Z2811 63),Z818,Z818⟩,⟨(R Z1259 u17 17),(R u63 Z3138 63),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R Z1630 u31 31) u160 160),Z3912,(R (R Z1630 u31 31) u160 160),(R (R Z1630 u31 31) u160 160)⟩⟩,⟨⟨Z397,(R u63 Z2402 63),Z4109,Z397⟩,⟨(R u18 Z971 18),Z2898,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u95 Z1384 95),(R u63 Z3237 63),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R (R Z2009 u99 99) u111 111) u119 119),Z3955,(R (R (R Z2009 u99 99) u111 111) u119 119),(R (R (R Z2009 u99 99) u111 111) u119 119)⟩⟩,⟨⟨Z634,(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),Z4135,Z634⟩,⟨(R u18 Z1083 18),Z2992,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1469 u31 31) u157 157),Z3317,(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩,⟨(R Z2193 u171 171),Z4030,(R Z2193 u171 171),(R Z2193 u171 171)⟩⟩,⟨⟨Z783,(R Z2726 u181 181),Z4166,Z783⟩,⟨Z1190,Z3071,Z1190,Z1190⟩,⟨Z1540,Z3799,Z1540,Z1540⟩,⟨Z2268,Z4053,Z2268,Z2268⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z2371,(R u97 Z4084 97),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨Z823,(R u63 Z2820 63),Z823,Z823⟩,⟨(R (R Z1287 u73 73) u81 81),(R Z3199 u190 190),(R (R Z1287 u73 73) u81 81),(R (R Z1287 u73 73) u81 81)⟩,⟨Z1763,Z3917,Z1763,Z1763⟩⟩,⟨⟨Z529,(R Z2460 u176 176),Z4113,Z529⟩,⟨(R u82 Z1000 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1404,(R u63 Z3242 63),Z1404,Z1404⟩,⟨Z2014,Z3969,Z2014,Z2014⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z2647,Z4140,(R (R Z665 u69 69) u73 73)⟩,⟨(R u82 Z1109 82),(R (R Z3017 u106 106) u114 114),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1500,Z3491,Z1500,Z1500⟩,⟨(R (R (R Z2221 u99 99) u111 111) u123 123),Z4038,(R (R (R Z2221 u99 99) u111 111) u123 123),(R (R (R Z2221 u99 99) u111 111) u123 123)⟩⟩,⟨⟨Z787,Z2753,Z787,Z787⟩,⟨Z1199,(R Z3096 u188 188),Z1199,Z1199⟩,⟨(R u127 (R u95 Z1588 95) 127),Z3854,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R Z2300 u173 173),Z4060,(R Z2300 u173 173),(R Z2300 u173 173)⟩⟩⟩,⟨⟨⟨Z310,(R u63 Z2388 63),(R u97 Z4096 97),Z310⟩,⟨Z917,(R u63 Z2826 63),Z917,Z917⟩,⟨(R u82 Z1329 82),Z3221,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u34 Z1922 34),Z3930,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨Z557,(R (R Z2484 u111 111) u128 128),Z4123,Z557⟩,⟨Z1025,(R Z2935 u185 185),Z1025,Z1025⟩,⟨Z1412,(R u63 Z3267 63),Z1412,Z1412⟩,⟨Z2045,Z3976,Z2045,Z2045⟩⟩,⟨⟨Z751,Z2678,Z4156,Z751⟩,⟨Z1133,(R u63 Z3025 63),Z1133,Z1133⟩,⟨Z1504,Z3500,Z1504,Z1504⟩,⟨Z2226,Z4044,Z2226,Z2226⟩⟩,⟨⟨Z794,(R Z2776 u50 50),Z794,Z794⟩,⟨Z1218,(R (R Z3122 u123 123) u128 128),Z1218,Z1218⟩,⟨(R u127 (R u95 Z1595 95) 127),Z3897,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R (R (R Z2325 u105 105) u111 111) u125 125),Z4064,(R (R (R Z2325 u105 105) u111 111) u125 125),(R (R (R Z2325 u105 105) u111 111) u125 125)⟩⟩⟩,⟨⟨⟨Z346,(R u63 Z2396 63),Z4103,Z346⟩,⟨Z952,(R Z2881 u184 184),Z952,Z952⟩,⟨(R (R Z1364 u31 31) u155 155),(R u63 Z3232 63),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩,⟨(R Z1983 u167 167),(R u97 Z3948 97),(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩,⟨⟨Z618,Z2594,Z4129,Z618⟩,⟨Z1064,(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),Z1064,Z1064⟩,⟨Z1437,(R u63 Z3271 63),Z1437,Z1437⟩,⟨Z2076,(R u97 Z4021 97),Z2076,Z2076⟩⟩,⟨⟨(R Z772 u111 111),Z2700,Z4161,(R Z772 u111 111)⟩,⟨(R (R Z1155 u31 31) u151 151),(R u63 Z3035 63),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩,⟨Z1516,Z3635,Z1516,Z1516⟩,⟨Z2240,Z4048,Z2240,Z2240⟩⟩,⟨⟨Z808,Z2794,Z808,Z808⟩,⟨Z1226,(R u63 Z3128 63),Z1226,Z1226⟩,⟨(R u95 Z1600 95),(R u97 Z3905 97),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2331,Z4070,Z2331,Z2331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z2358,Z4078,(R u1 Z102 1)⟩,⟨Z819,(R u63 Z2814 63),Z819,Z819⟩,⟨Z1265,(R u63 Z3139 63),Z1265,Z1265⟩,⟨(R (R Z1631 u31 31) u160 160),Z3913,(R (R Z1631 u31 31) u160 160),(R (R Z1631 u31 31) u160 160)⟩⟩,⟨⟨Z512,Z2435,Z4110,Z512⟩,⟨(R u18 Z972 18),(R (R Z2906 u119 119) u128 128),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1391 u123 123),(R u63 Z3238 63),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z3965,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119)⟩⟩,⟨⟨Z648,(R (R (R Z2644 u99 99) u113 113) u123 123),Z4136,Z648⟩,⟨(R u18 Z1087 18),Z2995,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1470 u31 31) u157 157),Z3328,(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩,⟨(R Z2196 u171 171),Z4034,(R Z2196 u171 171),(R Z2196 u171 171)⟩⟩,⟨⟨Z784,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),Z4167,Z784⟩,⟨Z1191,(R Z3092 u188 188),Z1191,Z1191⟩,⟨Z1541,Z3800,Z1541,Z1541⟩,⟨(R (R Z2275 u100 100) u106 106),Z4055,(R (R Z2275 u100 100) u106 106),(R (R Z2275 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨Z300,(R (R Z2376 u102 102) u106 106),(R u97 Z4086 97),Z300⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u63 Z2821 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1293 18),(R Z3200 u190 190),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u34 Z1811 34),Z3918,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨Z531,Z2472,Z4118,Z531⟩,⟨(R u82 Z1009 82),Z2912,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1406,(R (R u63 (R Z3247 u31 31) 63) u191 191),Z1406,Z1406⟩,⟨Z2016,Z3971,Z2016,Z2016⟩⟩,⟨⟨Z707,Z2652,Z4153,Z707⟩,⟨(R u82 Z1120 82),(R u63 Z3019 63),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1501,Z3495,Z1501,Z1501⟩,⟨(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),Z4039,(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123)⟩⟩,⟨⟨Z789,Z2755,Z789,Z789⟩,⟨Z1200,Z3112,Z1200,Z1200⟩,⟨(R u127 (R u95 Z1589 95) 127),Z3857,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R Z2302 u173 173),Z4061,(R Z2302 u173 173),(R Z2302 u173 173)⟩⟩⟩,⟨⟨⟨Z320,(R u63 Z2390 63),(R u97 Z4098 97),Z320⟩,⟨Z935,Z2859,Z935,Z935⟩,⟨Z1341,Z3223,Z1341,Z1341⟩,⟨Z1958,Z3939,Z1958,Z1958⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z2485 u111 111) u128 128),Z4124,(R (R Z559 u67 67) u73 73)⟩,⟨Z1038,(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),Z1038,Z1038⟩,⟨Z1413,(R u63 Z3268 63),Z1413,Z1413⟩,⟨Z2046,Z3977,Z2046,Z2046⟩⟩,⟨⟨(R u95 Z753 95),Z2680,Z4157,(R u95 Z753 95)⟩,⟨(R (R Z1151 u31 31) u151 151),(R u63 Z3029 63),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨Z1510,Z3521,Z1510,Z1510⟩,⟨Z2228,Z4045,Z2228,Z2228⟩⟩,⟨⟨Z796,(R Z2778 u50 50),Z796,Z796⟩,⟨Z1222,(R u63 Z3125 63),Z1222,Z1222⟩,⟨(R u127 (R u95 Z1597 95) 127),Z3901,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),(R u97 Z4066 97),(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R u63 Z2398 63),Z4104,(R (R Z347 u67 67) u69 69)⟩,⟨Z961,(R Z2883 u184 184),Z961,Z961⟩,⟨(R (R Z1367 u31 31) u155 155),(R u63 Z3233 63),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩,⟨(R Z1984 u167 167),Z3949,(R Z1984 u167 167),(R Z1984 u167 167)⟩⟩,⟨⟨Z621,Z2603,Z4130,Z621⟩,⟨(R (R Z1070 u69 69) u81 81),Z2965,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1438,(R u63 Z3272 63),Z1438,Z1438⟩,⟨(R u34 Z2131 34),Z4025,(R u34 Z2131 34),(R u34 Z2131 34)⟩⟩,⟨⟨Z777,Z2716,Z4163,Z777⟩,⟨(R u95 Z1166 95),(R u63 Z3036 63),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨Z1529,Z3639,Z1529,Z1529⟩,⟨Z2255,Z4049,Z2255,Z2255⟩⟩,⟨⟨Z813,(R (R Z2804 u102 102) u114 114),Z813,Z813⟩,⟨Z1228,(R u63 Z3135 63),Z1228,Z1228⟩,⟨Z1606,Z3906,Z1606,Z1606⟩,⟨Z2332,Z4073,Z2332,Z2332⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2577796 ok2577796)
