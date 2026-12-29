import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2570515 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3244351) (lf 141838208024582) (lf 141838208024582)) (lf 11342766217) (lf 35738221944865) (lf 130857454583974)) (node (node (lf 918820095555379338) (lf 3219847) (lf 918820095555379338) (lf 918820095555379338)) (lf 1071953480082866342) (lf 5436448781) (lf 16175194319)) (node (node (lf 99516339658901) (lf 131953610063926) (lf 99516339658901) (lf 99516339658901)) (lf 7852236853) (lf 16309199059) (lf 16443580633)) (node (lf 6936696433977169445004) (lf 94905178124558541550600218) (lf 1810525) (lf 8658067569))) (node (node (node (lf 10134610055) (lf 3359055) (lf 10134610055) (lf 10134610055)) (lf 10994736874783114616842) (lf 696393) (lf 59930564976683)) (node (node (lf 927820697673220230) (lf 1179664) (lf 927820697673220230) (lf 927820697673220230)) (lf 62125695639569) (lf 100949364644900102929432590) (lf 132507057856689)) (node (node (lf 819738705199775878) (lf 128656685744206) (lf 819738705199775878) (lf 819738705199775878)) (lf 34638441930775) (lf 14564368533) (lf 8255332411)) (node (lf 53330676293649) (lf 1126002723126591642) (lf 1135030266232471756) (lf 3514795))) (node (node (node (lf 900812294652502150) (lf 3408225) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288703019) (lf 5973286983) (lf 9224444022773874507946)) (node (node (lf 97317584773263) (lf 128653061865496) (lf 97317584773263) (lf 97317584773263)) (lf 132504104607913) (lf 53331750412305) (lf 111830139851395719213236274)) (node (lf 101715631349897) (lf 101167352037526) (lf 999917878626533526) (lf 114852675792889672658288700)) (node (lf 160532187676712) (lf 106115557187765) (lf 106390194929471084095471648) (lf 3522845))) (node (node (node (lf 13624369291) (lf 3285391) (lf 13624369291) (lf 13624369291)) (lf 15906349229) (lf 8560262142083443769480) (lf 132507057627309)) (node (node (lf 14161191059) (lf 1835104) (lf 14161191059) (lf 14161191059)) (lf 102816485367955) (lf 123709085556881) (lf 1126033512673722546)) (node (lf 102265051635858) (lf 101717107875993) (lf 14564270233) (lf 1056879)) (node (lf 11342766215) (lf 7084401006900703232156) (lf 23757406307) (lf 3457327)))) (node (node (node (node (lf 9799024774) (lf 3473729) (lf 9799024774) (lf 9799024774)) (lf 15637815465) (lf 96718788228421268288176160) (lf 197919140020264)) (node (node (lf 43431850270727) (lf 3473789) (lf 43431850270727) (lf 43431850270727)) (lf 1071952929991475342) (lf 15906480331) (lf 16040943791)) (node (node (lf 954862087250813074) (lf 123157785346106) (lf 954862087250813074) (lf 954862087250813074)) (lf 12148170901) (lf 5973385299) (lf 16376463576)) (node (lf 8117414155484147122316) (lf 138001394393267) (lf 6510321693) (lf 8657969217))) (node (node (node (lf 13355901063) (lf 3490127) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 1745101) (lf 109412288176133265261412394)) (node (node (lf 1187857) (lf 105562780467216) (lf 1187857) (lf 1187857)) (lf 97318524526737) (lf 114912858267791) (lf 1085498367919587504)) (node (node (lf 48929945329673) (lf 131956428636256) (lf 48929945329673) (lf 48929945329673)) (lf 93694038668630720082395158) (lf 9003002018649834406036) (lf 16980599027)) (node (lf 106113677893777) (lf 35738222026781) (lf 1135028616360984732) (lf 3293449))) (node (node (node (lf 2885804043) (lf 3539297) (lf 2885804043) (lf 2885804043)) (lf 4094042157) (lf 7047159881) (lf 68726792478797)) (node (node (lf 6493974569610265067656) (lf 102265050841116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855234388183685070992) (lf 62127843385361) (lf 138005152948403)) (node (lf 7969822186296669536392) (lf 31339772813337) (lf 122059885166742) (lf 139105067245757)) (node (lf 12081004712) (lf 103916399665309) (lf 123710025179297) (lf 3260709))) (node (node (node (lf 24740957921293) (lf 3482023) (lf 24740957921293) (lf 24740957921293)) (lf 26941189349391) (lf 7181262859) (lf 1080994218401956012)) (node (node (lf 12013756563) (lf 2064508) (lf 12013756563) (lf 12013756563)) (lf 133603213631667) (lf 132505178546321) (lf 1675407238955171892)) (node (lf 15944730714125) (lf 12953526453) (lf 14564368537) (lf 1007727)) (node (lf 12282290311) (lf 9298010295745849426076) (lf 16040927459) (lf 3522869)))) (node (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123400) (lf 106115557105825) (lf 1908937)) (node (node (lf 96216999387275) (lf 3383707) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622121) (lf 14027432077) (lf 1974385)) (node (node (lf 30238247673863) (lf 138550948364346) (lf 30238247673863) (lf 30238247673863)) (lf 16443187381) (lf 7852466261) (lf 15571026104)) (node (lf 35736342732825) (lf 138001260109995) (lf 68725987057693) (lf 3195139))) (node (node (node (lf 40133852274697) (lf 3211609) (lf 40133852274697) (lf 40133852274697)) (lf 102816082649227) (lf 13893181639) (lf 131407411962027)) (node (node (lf 44531361882121) (lf 131951059927056) (lf 44531361882121) (lf 44531361882121)) (lf 132503030849705) (lf 8781587041621250719886) (lf 1990771)) (node (node (lf 84628054252200188107210772) (lf 138554169589866) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107957927) (lf 14967054535) (lf 16846315707)) (node (lf 123705863905425) (lf 68723570860061) (lf 778319) (lf 3522833))) (node (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (lf 11879686315) (lf 15638012103) (lf 13429788193594314162220)) (node (node (lf 7674638256168252850312) (lf 128653330300956) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 114912858316945) (lf 138005018599635)) (node (lf 1946378259) (lf 35737953542169) (lf 1549287205720621080) (lf 139104127525053)) (node (lf 30239724199943) (lf 139100906021021) (lf 123709890896033) (lf 3326247))) (node (node (node (lf 95117487743115) (lf 3391859) (lf 95117487743115) (lf 95117487743115)) (lf 91277957943850287122137102) (lf 129206375243915) (lf 7584211051)) (node (node (lf 1220629) (lf 113261375242286) (lf 1220629) (lf 1220629)) (lf 1089973376620331187) (lf 8855378520966094717072) (lf 139104664576213)) (node (lf 88521223397525) (lf 12953526425) (lf 14564270233) (lf 909407)) (node (lf 3825541159) (lf 4362592303) (lf 16040927399) (lf 3359035)))) (node (node (node (node (lf 9597689991) (lf 3162439) (lf 9597689991) (lf 9597689991)) (lf 32438747488267) (lf 106115489988768) (lf 15638012073)) (node (node (lf 113811198713999) (lf 3506559) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446957) (lf 8707854109071898132620) (lf 111225898279995991998988336)) (node (node (lf 10268893319) (lf 131954281152576) (lf 10268893319) (lf 10268893319)) (lf 1499191) (lf 16443416787) (lf 1024123)) (node (lf 53330676293661) (lf 1126003273486450858) (lf 123709890863261) (lf 3326211))) (node (node (node (lf 92919001391241) (lf 3490139) (lf 92919001391241) (lf 92919001391241)) (lf 837765199746654346) (lf 13893165191) (lf 9224444023324234498218)) (node (node (lf 82209907429036952849072140) (lf 102264782405656) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751766673) (lf 1712209) (lf 64329148424243)) (node (lf 101715094462613) (lf 828762948696850582) (lf 14967005335) (lf 68727329366109)) (node (lf 1008894837687255184) (lf 68723570810909) (lf 1843297) (lf 3244315))) (node (node (node (lf 10403045515) (lf 3457387) (lf 10403045515) (lf 10403045515)) (lf 12685025453) (lf 14027399305) (lf 139104127639757)) (node (node (lf 5570256915) (lf 1490998) (lf 5570256915) (lf 5570256915)) (lf 63225878470707) (lf 132506252353743) (lf 1126034063570518226)) (node (lf 10404224881745549475850) (lf 12416639157) (lf 15101272265) (lf 1139548160517701820)) (node (lf 96218610196615) (lf 139101174472877) (lf 1013431976714698912) (lf 3326251))) (node (node (node (lf 95118293082253) (lf 3211639) (lf 95118293082253) (lf 95118293082253)) (lf 97318524477583) (lf 128656552321162) (lf 7449960495)) (node (node (lf 10182981059645284720658) (lf 105565330604086) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3825639475) (lf 1728595) (lf 16443416757)) (node (lf 121506840682637) (lf 33539064487979) (lf 12765696389844770111562) (lf 2056431)) (node (lf 3825541129) (lf 11732417495893935570990) (lf 16040648871) (lf 3506491))))) (node (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 35737953509409) (lf 130857051930790)) (node (node (lf 918828891648401546) (lf 3375485) (lf 918828891648401546) (lf 918828891648401546)) (lf 8781442908838841073806) (lf 7315628109) (lf 16175194287)) (node (node (lf 117108525703317) (lf 138550679928886) (lf 117108525703317) (lf 117108525703317)) (lf 93091568025198314593337364) (lf 14295916691) (lf 16443580601)) (node (lf 8117288054694580748428) (lf 94905178124557991190806554) (lf 6510321749) (lf 8658067553))) (node (node (node (lf 11208351879) (lf 3408207) (lf 11208351879) (lf 11208351879)) (lf 10994736881380184383498) (lf 178126521466952) (lf 61030076604459)) (node (node (lf 927837190414786698) (lf 95667175669776) (lf 927837190414786698) (lf 927837190414786698)) (lf 62126769446929) (lf 100949364644899552838074382) (lf 132507057660081)) (node (node (lf 1253401) (lf 131955220676686) (lf 1253401) (lf 1253401)) (lf 65424767508519) (lf 16443482325) (lf 1007723)) (node (lf 88521223381137) (lf 1548349) (lf 1008927826794610844) (lf 3547567))) (node (node (node (lf 1138699) (lf 3473761) (lf 1138699) (lf 1138699)) (lf 4094009387) (lf 7047028807) (lf 1941613)) (node (node (lf 114909770817679) (lf 131951596797976) (lf 114909770817679) (lf 114909770817679)) (lf 132503030800529) (lf 62127843434513) (lf 111830139851395168316571698)) (node (lf 6789122479188201341064) (lf 100617260679318) (lf 122060287918230) (lf 114852675792889672121417788)) (node (lf 1417385) (lf 106115557187757) (lf 106390194929471083827036192) (lf 3178789))) (node (node (node (lf 13624500363) (lf 3375473) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 1663051) (lf 139104127393965)) (node (node (lf 10403111059) (lf 1917034) (lf 10403111059) (lf 10403111059)) (lf 133603213615283) (lf 132505178579089) (lf 2007157)) (node (lf 102265051635850) (lf 12416639145) (lf 1777817) (lf 1056863)) (node (lf 100617059360903) (lf 9298023808194401697964) (lf 23757471843) (lf 3506479)))) (node (node (node (node (lf 2617319431) (lf 3506497) (lf 2617319431) (lf 2617319431)) (lf 12416524425) (lf 96718788228421268019740704) (lf 1974505)) (node (node (lf 43433863553039) (lf 3506557) (lf 43433863553039) (lf 43433863553039)) (lf 1450033) (lf 13758980237) (lf 1958095)) (node (node (lf 954862087519248530) (lf 128655343566906) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443154611) (lf 7852433491) (lf 16376463544)) (node (lf 8117414157133615890572) (lf 138001394393259) (lf 8389369885) (lf 8657838145))) (node (node (node (lf 13356032135) (lf 3539279) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 14228750536) (lf 109412288176132714901618730)) (node (node (lf 26939175854093) (lf 113259361976336) (lf 26939175854093) (lf 26939175854093)) (lf 132503030849709) (lf 122609439694991) (lf 1085498367919390896)) (node (node (lf 48932092846101) (lf 138553498501216) (lf 48932092846101) (lf 48932092846101)) (lf 93696104730989123407855654) (lf 14967054547) (lf 16980599019)) (node (lf 123705863938193) (lf 68723839311931) (lf 1826911) (lf 3326221))) (node (node (node (lf 2885902347) (lf 3162467) (lf 2885902347) (lf 2885902347)) (lf 3288702989) (lf 5973286921) (lf 68727060930637)) (node (node (lf 7674566190327676371080) (lf 105563585773596) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827497320592) (lf 62128917192721) (lf 134706483716307)) (node (lf 7969822190145161576584) (lf 35737953558569) (lf 1777753) (lf 139104664527069)) (node (lf 1368103) (lf 139100906021045) (lf 123710025113761) (lf 3309861))) (node (node (node (lf 42333143965709) (lf 3506545) (lf 42333143965709) (lf 42333143965709)) (lf 25841409253391) (lf 12175328513094859710474) (lf 1135037413930401964)) (node (node (lf 14161240211) (lf 100067235512366) (lf 14161240211) (lf 14161240211)) (lf 133602945163411) (lf 132506252353681) (lf 16980549875)) (node (lf 85837127663781805736280084) (lf 12416622745) (lf 15101272265) (lf 1007679)) (node (lf 819750800968704134) (lf 9298023808193998979228) (lf 15638225095) (lf 3408183)))) (node (node (node (node (lf 4764852231) (lf 3195205) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 106115288670369) (lf 1908905)) (node (node (lf 113809185431691) (lf 3408255) (lf 113809185431691) (lf 113809185431691)) (lf 35737416622097) (lf 15906611405) (lf 111225898279995991999184976)) (node (node (lf 100615582834835) (lf 113262583201856) (lf 100615582834835) (lf 100615582834835)) (lf 12685058197) (lf 5973385237) (lf 2056315)) (node (lf 53328528777241) (lf 138001260109979) (lf 139103322218709) (lf 3227907))) (node (node (node (lf 9740205152083657170950) (lf 3359067) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167055019) (lf 13893181639) (lf 138004481728715)) (node (node (lf 44533509398541) (lf 138548129792016) (lf 44533509398541) (lf 44533509398541)) (lf 106114751783057) (lf 8781650092566125297806) (lf 65428794531923)) (node (node (lf 84628054252200188107210760) (lf 138554572243056) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107957911) (lf 14967054487) (lf 16846250171)) (node (lf 123708011454617) (lf 68723839311925) (lf 1843423) (lf 3277077))) (node (node (node (lf 10403029131) (lf 3342697) (lf 10403029131) (lf 10403029131)) (lf 12684992683) (lf 13490512009) (lf 139104396091627)) (node (node (lf 7674638256168252833928) (lf 131951865233436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32439284441139) (lf 123709085573321) (lf 138005018599603)) (node (lf 1946378251) (lf 35737953443865) (lf 15101272277) (lf 1139548161054703836)) (node (lf 1324083581899038726) (lf 106115557138589) (lf 123709622460577) (lf 3162411))) (node (node (node (lf 95118293049483) (lf 3424627) (lf 95118293049483) (lf 95118293049483)) (lf 91277957943849737030778894) (lf 129206509461643) (lf 7584211023)) (node (node (lf 15944596496403) (lf 128654538260526) (lf 15944596496403) (lf 15944596496403)) (lf 1089971177462849682) (lf 8855446076609906966672) (lf 139104664576181)) (node (lf 121506840682651) (lf 12416524441) (lf 6241804315) (lf 909375)) (node (lf 7046766631) (lf 4228341815) (lf 15637995687) (lf 3391803)))) (node (node (node (node (lf 10134560903) (lf 3162443) (lf 10134560903) (lf 10134560903)) (lf 58827831894059) (lf 106115221553312) (lf 1925227)) (node (node (lf 113811198697611) (lf 3539327) (lf 113811198697611) (lf 113811198697611)) (lf 62125695672337) (lf 1695823) (lf 111225898279995991730552880)) (node (node (lf 12282175639) (lf 133053792796736) (lf 12282175639) (lf 12282175639)) (lf 31339772796967) (lf 14295916693) (lf 8389615675)) (node (lf 35736342700049) (lf 1126003273486450842) (lf 139103322218653) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 3539291) (lf 110511187435657) (lf 110511187435657)) (lf 1053937981860438154) (lf 13893165191) (lf 8781713157805590528170)) (node (node (lf 82209907429036952849072136) (lf 105563317338136) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607917) (lf 53331750412365) (lf 65428660052019)) (node (lf 101715631349911) (lf 101167352135846) (lf 14161600663) (lf 68727329366077)) (node (lf 1008911880453062808) (lf 68723570745373) (lf 53332555800657) (lf 3277083))) (node (node (node (lf 11476787339) (lf 3506539) (lf 11476787339) (lf 11476787339)) (lf 11879686285) (lf 15638143177) (lf 139104127639725)) (node (node (lf 10134659219) (lf 1523770) (lf 10134659219) (lf 10134659219)) (lf 102816619602099) (lf 123709085573265) (lf 1126034063570518194)) (node (lf 102814874558611) (lf 106115288719529) (lf 1843417) (lf 1139544861982818492)) (node (lf 11745435815) (lf 139101174472861) (lf 1013431976446263456) (lf 3522861))) (node (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (lf 96218744414351) (lf 128656686538890) (lf 7449731119)) (node (node (lf 86321931657363) (lf 113261912113206) (lf 86321931657363) (lf 86321931657363)) (lf 4094107701) (lf 7718215763) (lf 1135041812513849524)) (node (lf 121508719763613) (lf 33539064422427) (lf 12765696389844770111514) (lf 2056415)) (node (lf 7046897705) (lf 1581121) (lf 130857454813382) (lf 3522875))))) (node (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (lf 12416589993) (lf 96718788228421268288241712) (lf 1908841)) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (lf 1071953480082866318) (lf 14027432139) (lf 1958123)) (node (node (lf 810733705035423890) (lf 105565599039546) (lf 810733705035423890) (lf 810733705035423890)) (lf 12416622771) (lf 16309182611) (lf 16443449529)) (node (lf 8117414157133615939732) (lf 103916399648939) (lf 6510321741) (lf 8658067521))) (node (node (node (lf 13355835527) (lf 3440975) (lf 13355835527) (lf 13355835527)) (lf 102816082665643) (lf 1679561) (lf 109412288176133265261609034)) (node (node (lf 927837190414786694) (lf 100065222246416) (lf 927837190414786694) (lf 927837190414786694)) (lf 91880723694654925561987088) (lf 114912858300615) (lf 132506789224625)) (node (node (lf 13745439023113) (lf 138552290541646) (lf 13745439023113) (lf 13745439023113)) (lf 34638307680279) (lf 14832803989) (lf 8255266875)) (node (lf 106113677893785) (lf 35738222026805) (lf 1135030266232471708) (lf 3383707))) (node (node (node (lf 1812045835) (lf 3490145) (lf 1812045835) (lf 1812045835)) (lf 3020251149) (lf 5973352521) (lf 68727060930667)) (node (node (lf 114910844559497) (lf 138548666662936) (lf 114910844559497) (lf 114910844559497)) (lf 132504104607889) (lf 62128917192781) (lf 138005152948451)) (node (lf 7969714099905612644488) (lf 1515577) (lf 118761350283414) (lf 139105067245805)) (node (lf 1482921) (lf 106115557187741) (lf 123710025212121) (lf 3195173))) (node (node (node (lf 7453250302387237781643) (lf 3408241) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8707709976289488486540) (lf 7181279307) (lf 1135039063399416012)) (node (node (lf 12013723795) (lf 1966192) (lf 12013723795) (lf 12013723795)) (lf 133602810945683) (lf 132506252353737) (lf 68727329415221)) (node (lf 102264984453258) (lf 12416639129) (lf 15101272277) (lf 1056831)) (node (lf 12282355879) (lf 9298023808194401697948) (lf 16309379299) (lf 3522863)))) (node (node (node (node (lf 4764803079) (lf 3522881) (lf 4764803079) (lf 4764803079)) (lf 15637881001) (lf 106115557171377) (lf 16175145161)) (node (node (lf 43433863536647) (lf 3539325) (lf 43433863536647) (lf 43433863536647)) (lf 35737416622125) (lf 14832771277) (lf 1958063)) (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (lf 12685090997) (lf 5704933397) (lf 16376332472)) (node (lf 1318945) (lf 138001394393243) (lf 68725987057749) (lf 3162371))) (node (node (node (lf 7305658333200028598407) (lf 3162451) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 1630279) (lf 138004616012003)) (node (node (lf 44531361898509) (lf 123154966773776) (lf 44531361898509) (lf 44531361898509)) (lf 106114751783081) (lf 8781650092566125297862) (lf 1085498367650955440)) (node (node (lf 84626873552489231146975240) (lf 131957099724906) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 93696104730989123407855638) (lf 14564352199) (lf 16980598971)) (node (lf 123708011454621) (lf 68723570860085) (lf 794719) (lf 3211535))) (node (node (node (lf 5033385995) (lf 3195235) (lf 5033385995) (lf 5033385995)) (lf 7315365933) (lf 14027399367) (lf 68727060930605)) (node (node (lf 7674638247921714299016) (lf 113260167282716) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497287824) (lf 123709085573325) (lf 134706483716275)) (node (lf 7969822190145161560200) (lf 35737953558553) (lf 53332287332377) (lf 139104664527037)) (node (lf 30239724216359) (lf 103916399599773) (lf 123709890961617) (lf 3326245))) (node (node (node (lf 9887797121270329483274) (lf 3539313) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 91277957943850287122169894) (lf 129206509478091) (lf 1135039063399170220)) (node (node (lf 14161436819) (lf 102266258800686) (lf 14161436819) (lf 14161436819)) (lf 133603213598867) (lf 8855446076609906966728) (lf 16443662549)) (node (lf 85837127663781805736280076) (lf 106115288604825) (lf 123709622395033) (lf 974959)) (node (lf 1384489) (lf 4362592315) (lf 15638225063) (lf 3424567)))) (node (node (node (node (lf 2617434119) (lf 3293509) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 106115490054320) (lf 16175145161)) (node (node (lf 96216999387271) (lf 3441023) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446959) (lf 14832738445) (lf 111225898279995991999184944)) (node (node (lf 10268893331) (lf 123158187999296) (lf 10268893331) (lf 10268893331)) (lf 16443220149) (lf 14564368595) (lf 8389615731)) (node (lf 35736342732817) (lf 138001260044443) (lf 123709890928797) (lf 3260675))) (node (node (node (lf 84122371432583) (lf 3391835) (lf 84122371432583) (lf 84122371432583)) (lf 129204361715851) (lf 1646791) (lf 138004481728683)) (node (node (lf 82208726765350394861289480) (lf 85772107743256) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132504104607919) (lf 8781650092566125265038) (lf 65428794531891)) (node (node (lf 84628054252200188107194376) (lf 138554706460786) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107859607) (lf 14564253847) (lf 1135045111048913082)) (node (lf 123708011454609) (lf 68723839311917) (lf 15101321423) (lf 3490073))) (node (node (node (lf 11476770955) (lf 3359083) (lf 11476770955) (lf 11476770955)) (lf 11611234445) (lf 14564335817) (lf 132507057873101)) (node (node (lf 5570207763) (lf 138548935098396) (lf 5570207763) (lf 5570207763)) (lf 63225610018867) (lf 132505178595529) (lf 138005018468531)) (node (lf 3959660571) (lf 106115288719541) (lf 1777877) (lf 1139548161054703804)) (node (lf 1324087979945549830) (lf 139101174472885) (lf 1013431976714764496) (lf 3244331))) (node (node (node (lf 112710479093899) (lf 3506547) (lf 112710479093899) (lf 112710479093899)) (lf 97318524510375) (lf 128656686547147) (lf 7584210991)) (node (node (lf 29139004497941) (lf 131953073193006) (lf 29139004497941) (lf 29139004497941)) (lf 1089973376486105234) (lf 8855446076609906933904) (lf 16980549845)) (node (lf 103914386186389) (lf 7084382990303170461848) (lf 6241738779) (lf 778303)) (node (lf 3825606697) (lf 4228341807) (lf 16040878247) (lf 3440955)))) (node (node (node (node (lf 11208302727) (lf 3244363) (lf 11208302727) (lf 11208302727)) (lf 58827026554891) (lf 869298094524989600) (lf 61030211084363)) (node (node (lf 113811198697607) (lf 83572547584016) (lf 113811198697607) (lf 113811198697607)) (lf 35737416572945) (lf 100949364644900102929465414) (lf 132507191877809)) (node (node (lf 12282159251) (lf 138551351017536) (lf 12282159251) (lf 12282159251)) (lf 65424767508531) (lf 14832836821) (lf 8255332459)) (node (lf 53328528744465) (lf 1126003273486385306) (lf 139103053717661) (lf 3449251))) (node (node (node (lf 756688309946753158) (lf 3318163) (lf 756688309946753158) (lf 756688309946753158)) (lf 1053944578930204810) (lf 1630343) (lf 9224444023324234301610)) (node (node (lf 88520417992845) (lf 113259898847256) (lf 88520417992845) (lf 88520417992845)) (lf 132503030833297) (lf 53331750412361) (lf 111830139851395719213367378)) (node (lf 119307817394327) (lf 101167352135830) (lf 14966907031) (lf 114852675792889672658419804)) (node (lf 1008911880453062800) (lf 95507501207548606221221916) (lf 106390194929471084095537232) (lf 3391773))) (node (node (node (lf 13624270987) (lf 3539307) (lf 13624270987) (lf 13624270987)) (lf 15906250925) (lf 14564270217) (lf 139104396091597)) (node (node (lf 10403094675) (lf 1572928) (lf 10403094675) (lf 10403094675)) (lf 100617462112403) (lf 132505178595473) (lf 1126034063570387122)) (node (lf 102814874558603) (lf 106115288719513) (lf 15101272217) (lf 1056891)) (node (lf 100616656707719) (lf 139100905971869) (lf 1013430876934635680) (lf 3359023))) (node (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (lf 131403384971431) (lf 1679437) (lf 16175194347)) (node (node (lf 117108257235091) (lf 123157516910646) (lf 117108257235091) (lf 117108257235091)) (lf 3825639445) (lf 7718199315) (lf 7986896951)) (node (lf 121508719730837) (lf 94905178124558541550665770) (lf 12765696389844770045978) (lf 1958111)) (node (lf 11879653543) (lf 35738222010417) (lf 130857454813350) (lf 3244349))))) (node (node (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (lf 11879653513) (lf 96718788228421268288241696) (lf 62129453998121)) (node (node (lf 25839664226315) (lf 3416479) (lf 25839664226315) (lf 25839664226315)) (lf 1071953480082833550) (lf 14832738507) (lf 16040943823)) (node (node (lf 954848893111279762) (lf 113262180548666) (lf 954848893111279762) (lf 954848893111279762)) (lf 12685058227) (lf 133055135768722) (lf 15638143161)) (node (lf 8117414157133615939724) (lf 103916399648923) (lf 8389402717) (lf 8657969249))) (node (node (node (lf 11208417415) (lf 3457359) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 1745097) (lf 109412288176133265261609002)) (node (node (lf 927837190347636870) (lf 102264245534736) (lf 927837190347636870) (lf 927837190347636870)) (lf 106114751783085) (lf 114912858300559) (lf 1085498367919587536)) (node (node (lf 48929945346069) (lf 128657893703776) (lf 48929945346069) (lf 48929945346069)) (lf 65424633258023) (lf 16443416725) (lf 1007675)) (node (lf 123705863938201) (lf 35738222026797) (lf 1135030266232406172) (lf 3408135))) (node (node (node (lf 1812062219) (lf 3514795) (lf 1812062219) (lf 1812062219)) (lf 7315234859) (lf 7047094345) (lf 62129722712141)) (node (node (lf 114910844690577) (lf 1277980) (lf 114910844690577) (lf 114910844690577)) (lf 8855301943827497320616) (lf 62128917192777) (lf 138005152948435)) (node (lf 7969822190145161576596) (lf 35737953558581) (lf 122060287819926) (lf 139105067245789)) (node (lf 1482925) (lf 139101174472891) (lf 123710025212065) (lf 3227941))) (node (node (node (lf 15944059559947) (lf 3457393) (lf 15944059559947) (lf 15944059559947)) (lf 1433647) (lf 7181295691) (lf 1135039063399415980)) (node (node (lf 14161207443) (lf 1982578) (lf 14161207443) (lf 14161207443)) (lf 102816619585683) (lf 123709085524113) (lf 1675403390463148084)) (node (lf 1286173) (lf 106115288703129) (lf 123709622493337) (lf 1007735)) (node (lf 11745419399) (lf 9298023808194401632412) (lf 16242262243) (lf 3211569)))) (node (node (node (node (lf 1543626759) (lf 3547567) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 106115557171361) (lf 16175145129)) (node (node (lf 9961593105863866925062) (lf 3359103) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 26941189365777) (lf 15906513101) (lf 16040714415)) (node (node (lf 30238247673875) (lf 133053390143546) (lf 30238247673875) (lf 30238247673875)) (lf 12416622741) (lf 6241853525) (lf 134155989614776)) (node (lf 18143888220177) (lf 102816351084699) (lf 68725987057741) (lf 3187075))) (node (node (node (lf 13745036271623) (lf 3277139) (lf 13745036271623) (lf 13745036271623)) (lf 129204227498123) (lf 179225227747334) (lf 130307900334251)) (node (node (lf 26939175837705) (lf 128652524994576) (lf 26939175837705) (lf 26939175837705)) (lf 97318524493969) (lf 8191291231262545068174) (lf 1085497268139327664)) (node (node (lf 84628054144109948558278664) (lf 133056611369066) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93696104730988573316399126) (lf 14564352151) (lf 16846315755)) (node (lf 106113677861009) (lf 68723570860077) (lf 6510338127) (lf 3490065))) (node (node (node (lf 5033517067) (lf 3342691) (lf 5033517067) (lf 5033517067)) (lf 90673421238059478307651596) (lf 14564270279) (lf 13429788191944845393964)) (node (node (lf 7674638256168252850316) (lf 123155772080156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827363070096) (lf 132505178595533) (lf 134706483585203)) (node (lf 1269787) (lf 31339772715033) (lf 53332287234073) (lf 139104664395965)) (node (lf 30239321546759) (lf 139100906021037) (lf 123709890961569) (lf 3162407))) (node (node (node (lf 86321394720907) (lf 3359091) (lf 86321394720907) (lf 86321394720907)) (lf 91277957943850287122169870) (lf 113813212455051) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 105564793733166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 837769598330101906) (lf 8265082710607389065360) (lf 16443662517)) (node (lf 85837127663781805736230924) (lf 12953526441) (lf 15101272217) (lf 974911)) (node (lf 3288670247) (lf 4362592311) (lf 16040927431) (lf 3522871)))) (node (node (node (node (lf 79187223900077411688054791) (lf 3342661) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 58827026571307) (lf 106115490054304) (lf 16175145129)) (node (node (lf 113809185431687) (lf 3473791) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688721) (lf 15906480269) (lf 111225344864161882050265136)) (node (node (lf 100615582834823) (lf 128655746220096) (lf 100615582834823) (lf 100615582834823)) (lf 9002857885867424759956) (lf 14832804051) (lf 8389615723)) (node (lf 53328528777233) (lf 846779546229620890) (lf 139103322218701) (lf 3293443))) (node (node (node (lf 92919001325703) (lf 3473755) (lf 92919001325703) (lf 92919001325703)) (lf 129205167022219) (lf 1695943) (lf 9224444023324234498250)) (node (node (lf 82209907356971112272592904) (lf 1245208) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 132503030849681) (lf 8781650092016033906830) (lf 64329148555347)) (node (lf 84122774184073) (lf 100617327796375) (lf 14967005383) (lf 2072701)) (node (lf 864779649611399312) (lf 68723839311901) (lf 1827023) (lf 3522841))) (node (node (node (lf 13624254603) (lf 3391851) (lf 13624254603) (lf 13624254603)) (lf 15906218155) (lf 15638077641) (lf 132507057873069)) (node (node (lf 1812127763) (lf 1425454) (lf 1812127763) (lf 1812127763)) (lf 63225878454323) (lf 114912858284177) (lf 133605898215603)) (node (lf 3959644179) (lf 101717107974297) (lf 14564368537) (lf 1139548161054572732)) (node (lf 100617059377319) (lf 106115557073053) (lf 1013431976714764448) (lf 3309867))) (node (node (node (lf 112711552835723) (lf 3342709) (lf 112711552835723) (lf 112711552835723)) (lf 97318524510351) (lf 113263389532298) (lf 7449960527)) (node (node (lf 46731190542357) (lf 102266795671606) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 8855446076609772716176) (lf 16980549813)) (node (lf 121508719730843) (lf 1531963) (lf 5570650139) (lf 115457138689183988937637950)) (node (lf 7046832169) (lf 4228309039) (lf 15235342503) (lf 3473723)))) (node (node (node (node (lf 13355786375) (lf 3293515) (lf 13355786375) (lf 13355786375)) (lf 10994520702001000833034) (lf 630857) (lf 59930565173291)) (node (node (lf 783705509597364358) (lf 85771570872336) (lf 783705509597364358) (lf 783705509597364358)) (lf 62126769446953) (lf 100949364644900102929465358) (lf 132507057856721)) (node (node (lf 12282159239) (lf 123159127523406) (lf 12282159239) (lf 12282159239)) (lf 34638441930791) (lf 16443449557) (lf 1007731)) (node (lf 53330676293657) (lf 9224218816401005428890) (lf 139103053652125) (lf 3482023))) (node (node (node (lf 900812294115631238) (lf 3375457) (lf 900812294115631238) (lf 900812294115631238)) (lf 1417261) (lf 1646665) (lf 9224435015574619766954)) (node (node (lf 88520417992841) (lf 123155503644696) (lf 88520417992841) (lf 88520417992841)) (lf 106114751733905) (lf 62128917192783) (lf 111830139851395719213367346)) (node (lf 119307817394325) (lf 828762948696850582) (lf 122060287918278) (lf 114852675792889672658419772)) (node (lf 1008911880453030032) (lf 95509714816837451367415836) (lf 106390194929471084095537184) (lf 3490077))) (node (node (node (lf 11476885643) (lf 3342701) (lf 11476885643) (lf 11476885643)) (lf 12684992653) (lf 15638012041) (lf 139104396091565)) (node (node (lf 12013707411) (lf 1687630) (lf 12013707411) (lf 12013707411)) (lf 133602945179827) (lf 132506252353741) (lf 1099011914909499570)) (node (lf 85772310036618) (lf 12953526455) (lf 1777865) (lf 1056887)) (node (lf 12282306727) (lf 139100905906333) (lf 1859683) (lf 3408175))) (node (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (lf 792729753094504590) (lf 5436448843) (lf 1974511)) (node (node (lf 117108525670547) (lf 128655075131446) (lf 117108525670547) (lf 117108525670547)) (lf 7852204085) (lf 1522279351851835410) (lf 205616661282870)) (node (lf 121508719730829) (lf 94905178124558541550665754) (lf 12765696389844098957338) (lf 16779165918)) (node (lf 12416524455) (lf 35738222010401) (lf 127558517047462) (lf 3277117))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24de14b82a311dd 0x24dc45182951151 0x19cc2d7849c9147 0x11542154937897e) (w 0x24ee44888049273 0x12ca49ec05b013d 0x203249fc09909a2 0x2506205880d8f46)) (q (w 0x10aa4a1c5e50bf5 0x22443ee49458ac2 0xfc41f788ea928f 0x1e94447877691d7) (w 0x252e448883e9293 0x1ddc41f8891111d 0x1fc24a7c5c3129b 0x254641f87f19122))) (q (q (w 0x254e47284cb1141 0x12d23eec93b0fb9 0x121449c49558042 0x218a4acc4b512af) (w 0x2576447895b9122 0x135e26884d70855 0x10aa4afc4990855 0x211c3d7496188de)) (q (w 0x258e11982888f5f 0xd024b2c2130739 0x218a08bc11703c6 0xa542054967928e) (w 0x226644c877692d3 0x236a4b5c3a911a5 0x170a4b6c8d70466 0x23ba4b7c4cb033a)))) (q (q (q (w 0xfbc47b497187ea 0x256425b497387da 0x25d62d688e092b3 0x236c4bbc21b04dd) (w 0xfb4476497991ae 0xbb400448ed87e2 0x10161d5840492f7 0x1de4356848f0d51)) (q (w 0x25fe15586a892fb 0x2606142805d0c79 0x260e3bf85f90a8d 0x1d524c2c30505dd) (w 0x20124c3c25304ae 0x194c35349898fe2 0x263630586a89317 0x17f24abc51512ad))) (q (q (w 0x19fc305898f83ca 0x264e2b187109323 0x24424cac6eb0db9 0x7224cbc91d078a) (w 0xf44482499986ce 0x21024cbc99707b6 0x176a4cdc885110e 0x1854384499d89b2)) (q (w 0x26861f68408933f 0x268e46e83db11d1 0x202c4d2c8471089 0x209a4d4c5c1134f) (w 0x13942ed482790d2 0x26b63c588dc9357 0x211c41449af91c2 0x1fb24d8c7e31053))))) (q (q (q (q (w 0x221c403479d8f3a 0xfcc46d47ed910a 0x26d644888329367 0x1e843fc49b7907e) (w 0x26ee44387f29373 0x24224dcc9b91071 0x24aa4dec9050f16 0x26d444149bf8f0a)) (q (w 0x270e4d484089383 0x7043d988610f91 0x9641f440f981f2 0x205a3d9c4170836) (w 0x27163e684230f36 0x165c2c984d30855 0x12b24e3c5d70bb6 0x22543bb49c9886e))) (q (q (w 0x165c2c9842a912b 0x273612e84189397 0x25124e7c36d1331 0x79414049458aae) (w 0x274e4d389a093a3 0x5823f0c79f0fc1 0x10aa0b0c163000e 0x1e8c4364163899a)) (q (w 0xfb446e49d58d36 0x27663d187e493af 0x10624edc2270509 0x277e1ec89dd854e) (w 0x22124f0c1e50685 0x158c38649e3910e 0x279e10181c893cb 0x1e863d088450b81)))) (q (q (q (w 0x1d024f4c2a70391 0x204421149eb8e2a 0x239433988de93db 0x7043cd87cc93df) (w 0x1f3602c82888f37 0xe6407483310012 0x23624f8c225073a 0x1bac38649f387de)) (q (w 0x27a615689e893eb 0xf0c20a82510731 0x1c4437789e693ef 0xf1c1cd49e78e1a) (w 0xe6c02f839893f3 0x27f64a3883e93f7 0x23ba4ffc9a70811 0x8cc31e48ef87ee))) (q (q (w 0xad420a4a018e66 0x1fae4dd87ea9407 0x18e2502c6eb0db5 0x22444104a078bca) (w 0x272a505c83f1413 0x221c41a4a0d89ca 0x23a450688e4906b 0x283e3058932941b)) (q (w 0x1c22508c4370969 0x182c4724a138dd6 0x285e4708787142b 0x72250cc65d0d55) (w 0x1c4418a8a1b8412 0x106250ec2590e1a 0x15bc50e4a1f8576 0x28760d984170836)))))) (q (q (q (q (q (w 0x17404f4a2186ba 0x10aa511c4b5095a 0x28962ec84ad090e 0x242a513c3070675) (w 0x236a514c7230e4e 0x27a2515c8d707ea 0x238a513c1e5144e 0x1802516c8e50ce2)) (q (w 0xa22517c1e50d1a 0x19dc4714a3183ca 0xba446d4a3391be 0x23a438a871b11ce) (w 0xeac1d488d4946b 0x102449d888e946f 0x28ee1db8a398eee 0x28f646e83f111ad))) (q (q (w 0xe7251fc60b13dd 0x1df43bd82310f9a 0x2906184810a8f9b 0x26c521c2310509) (w 0x25f6155897c948b 0x155c523c5030a85 0x292e10186ac9493 0x293618586c905e9)) (q (w 0x293e0eb82ad050d 0x29461e082db0731 0x294e08982e70679 0x295622a845b0d59) (w 0x12dc22a848509ed 0x1e7c4334a57896a 0x24b433c88f494b3 0x19d433888f294b7)))) (q (q (q (w 0x18f42f348f394b6 0x162c4954a5b80c2 0x98431e4a5d919e 0x123c3364a5f84a6) (w 0x109c21484f694c3 0x2996448885494c7 0xe02533c43b0969 0x102a534c3b10436)) (q (w 0x259c34a4a6b8526 0x21ce43e887294db 0x21f602a805b0191 0x21ba537c95b10a9) (w 0x24ec42a486f9122 0x22463f6840690ab 0x18a249dca651105 0xc341cd4a7194de))) (q (q (w 0x21fc3c64a73860a 0x70400087c314eb 0x21c6443887094ef 0xfa53cc21b04e5) (w 0x1f742044a7b88ba 0x1e340004a7d84de 0x278c432478d8f1e 0x29fe128823c8f1f)) (q (w 0x1fce3f988870fbd 0x10aa4c4c9890701 0x1e8c3fd4a8189aa 0x1fee3f888828f47) (w 0x1aa4355845709dd 0x16c02e86409507 0x2a1e3298638950b 0x2022410c95b1041))))) (q (q (q (q (w 0x148c2d1479f8f3e 0x1e7e3cf886692b7 0x1d4a3f5c7eb0655 0x29b413748678ca6) (w 0x2a2615a88e494db 0x1fdc545c86910b1 0x1d6418a8752951b 0x94c12c8284951f)) (q (w 0x2a4e16c837e9523 0xe0254ac21b0c51 0x215a546c629151a 0x1a8c3344857910e) (w 0x2a663218758952f 0x1a9a54dc7a306f9 0x259c1374a9d8c1a 0x204443f882c92cf))) (q (q (w 0x206e43f881a905b 0x1d5a54fc4d90ba9 0xa4c4584aa1878e 0x23d6133829511ea) (w 0x1752551c6450e85 0x154c2154aa58ab6 0x2a9e2a485430862 0x151a554c4370a91)) (q (w 0x151a555c5590862 0x145428b85d5094a 0x12965558aa70856 0x12da553c6450d31) (w 0x2722556c68b086e 0x10c421549c98d16 0x232e1d888ca955f 0x12b2558c51d0855)))) (q (q (q (w 0x38c2a14ab38862 0x2ade3718708956b 0x151a55cc1c7059d 0x1174215495792ae) (w 0x1564215445d8a3e 0x10e42a44abb8aa6 0x2afe28b842a957b 0x1c2438883110df5)) (q (w 0xb340e182ca9583 0xb363028ab68597 0xd1455bc6050e21 0x2b1618283749587) (w 0x18a2563c2090e21 0x134c0b14ac99516 0x298413089cc82c7 0x1f964ea87e4939b))) (q (q (w 0x275620d830d0831 0x1e963d288830e85 0x108c0008a751021 0x3cc018802f1023) (w 0x63c098813301ee 0x4c618384168063 0x4ce03983d70301 0x29d62a185170bad)) (q (w 0xd0a565c4e50855 0x12342eb4acd85d2 0xba41d04acf8bb6 0x2b4e1e1839c95a3) (w 0x27140e04ad58ef2 0x106c12c8416938b 0x2b6628f875295af 0x1c2256dc7f110c5))))))) (q (q (q (q (q (q (w 0x1e2c48e4add8c32 0x27fc2df4adf8f06 0x169421485a695c3 0x169e26585c28b4b) (w 0x21aa571c061096d 0x148c36c4ae5908e 0x1c24106870c95cf 0x123424a80cc95d3)) (q (w 0x281e3428a0695d7 0x2bb639882e90dc1 0xcf2577c35513d1 0x27a45778af185ba) (w 0x6d427085d895df 0x25364a685be95e7 0x15e457ac8351125 0x1e0c2c38af78eee))) (q (q (w 0x11343004af98b5a 0x156c2a14afb88ae 0x2bfe13081c895fb 0x2c063c283b7080d) (w 0x17542eb81ab09e1 0x19aa581c429084e 0x1e944194b058926 0x14d429447a58af2)) (q (w 0xb0435448338a76 0x19c43228624960f 0x114c0204b098e2e 0x1ab2585c20b003e) (w 0x2c3e3be8b0d8c16 0x2b2a588c1a5082d 0x9745824acb89be 0x20da582c6ad0d4e)))) (q (q (q (w 0x18ac2bc885910d2 0x1984215485988ce 0xe62434ca550d52 0x1dfa589c30b062a) (w 0x1ca43a94b158e62 0x33c00c8040962f 0x16dc5544b1981a6 0x1c642c3857c9553)) (q (w 0x15ec4db85be9637 0x1af44238874963b 0x2b9442246bd9072 0x21d617486da908b) (w 0x1272572c4010e85 0x1a4a58fc5c31416 0x1bc0324b21897e 0x2c9644987769647))) (q (q (w 0x2532593c6ed0db1 0xf145884b298b0e 0x221444388929657 0x108a442c73d0eee) (w 0x220c39f4817902e 0x2ca638c8b289127 0x101c596c7ed0e85 0x1c22597c3ab033e)) (q (w 0x252c2de469f8d3e 0x8dc4bd488f911e 0x2cc63d1889a9297 0x2c02599c7770706) (w 0x1fba59ac849101a 0xcb444d87ef901e 0xa42a14b378eee 0xec41bf4b398a7e))))) (q (q (q (q (w 0x2cf60d984169677 0x12fc49b88210d25 0x2d0625f8698967f 0x17025a1c54b0b7d) (w 0x123c2ea4b45936e 0x2d262158b478926 0x1dda5a5c69f0ba9 0xf1c515495d92ba)) (q (w 0x8141a04b4d947a 0x17f40ff8710969f 0x77c2fe4b518c26 0xb7c36d4b538c26) (w 0x1cbc3bf4b558dde 0x1cf25acc68516af 0x2d763498b5b8f1e 0x1c225afc43b0c05))) (q (q (w 0xd7c1a04b618c16 0x2d963758b1696c7 0x18f25b3c83f0b81 0x1d025b4c21308c6) (w 0xb7c36e4b6b8dc6 0x20542114b6d8dde 0x2dbe2ef86d8902b 0x1702447c88f0eed)) (q (w 0x108a5b8c49f1416 0x211c41c482d905a 0x2cc659887769073 0x14a24a8c9510705) (w 0x2cd42df4b738206 0x18dc0318476966b 0x2cc41bf4b758c72 0x1ddc57a857a9663)))) (q (q (q (w 0x176428e85da95eb 0x2a7e2da8a9e96ef 0x12145bcc5b31549 0x10dc29f4b7b890e) (w 0x2dfe30586a696fb 0x12825c0c1b51479 0xd342054b83885a 0xcf4013833a970b)) (q (w 0x2e261af870c970f 0x2722520c0df1481 0x1cbc50349c98b6e 0x292608a8a48940f) (w 0x2af2522c68f1489 0x16cc5554abd8b6e 0x24fe347893e9557 0x25ba58dc5ad1635))) (q (q (w 0xfb4202496f8f0e 0x271e2da89c6880b 0x289a2d3c7870b4d 0x1c6c5344a27881a) (w 0x2be638c8af894d3 0x2cfa581c5951605 0x28ac4bc4b3f8f0e 0x1e9638c87a492f3)) (q (w 0x2c7a570c78b15c1 0x16b45944b1f8b5e 0x2c762d68b1c9653 0x2cba512c5b51449) (w 0x1e5c0004b2f87da 0x1e663cc80008f2f 0x23c8c7910001 0x1e5400047938f26)))))) (q (q (q (q (q (w 0x5e3d380168003 0x7023cac7c30381 0x1f1c0e047a78f8a 0x1f163e481c08f87) (w 0x93a0e0c7cb0381 0x1fa4181424f8fb6 0xfe640083f88607 0x1bfa211c8130845)) (q (w 0x226c3bb46ff90f2 0x1dde44b87768f8f 0x1ed23dec8870f79 0x211c3df47b5908e) (w 0x1ec640787b08f7f 0x1f023dbc80f0f6d 0x203c12747c1901e 0xc0e4078302849f))) (q (q (w 0x20623e4c87f1095 0x21fc3e747cb90fe 0x1f4e43f87d28f9f 0x1e423edc8811099) (w 0x22043d347919102 0x108e44084228f4f 0x1f0a3c9c87b0f25 0x218400047c390f6)) (q (w 0x1f1643087c48003 0x207a3d4c83d0f51 0x20f43cb47e9907a 0x200641e88148f2f) (w 0x1f423d5c8030f55 0x200c3ec47d19006 0x1e6640187988fb3 0x1012401c48f152d)))) (q (q (q (w 0xfd453444058f0a 0x204e3398b3e901f 0x2ca240ac05f14b5 0x16d425248198f06) (w 0x207e38d8b2e894b 0xbba41ec4870ba9 0x20d4411484783d2 0x21360aa8b3a9097)) (q (w 0x101a430c3331309 0x124c35548798752 0x21fe02f823a90f7 0x22061cd805f02bd) (w 0xe841cd82530475 0x225e00380eb110f 0x1a6244dc9491009 0xdec3144a5b92ba))) (q (q (w 0x2a5e3cf869894d3 0x1b82573c51715cd 0x1dfa594c6db0a32 0x17423c4b2f8cfe) (w 0x1c2259dc4b5095a 0x148c573853f0bd6 0x9743354b3f8a2e 0x19a25c5c6a70d5a)) (q (w 0x1e6a5c6c75704c2 0x27042be4b8f876a 0x162c0aa87431723 0x1bb45b04b938762) (w 0x2e5e1eb8418972b 0x2dba5ccc5531729 0x2cb42044b6f89f2 0x13840d585d8965b))))) (q (q (q (q (w 0x2a5c2044b9b8b32 0x2e763c7873e952f 0x1dfa5cfc89b0815 0x13e436e4ba18b66) (w 0x2c125d2c2d11747 0xa2c5964ba78c16 0x182c35386ad0c86 0x2ea61e38758965b)) (q (w 0x2252dc64514b5 0x2eb608e8bab823e 0x10625d3c67f174d 0x1d025d7c28b0746) (w 0x21cc4124bb193c6 0x101a5d9c6bf093e 0x27042bd4bb5901a 0x2ee64418740976f))) (q (q (w 0x1e925ddc7ed0e81 0x7223d2c64508ce 0x2efe1b48bbd86de 0xec40aa8bb713d5) (w 0x1ae42bd4bb78e3e 0x127235cc741109a 0x2f0633986931042 0x19045e1c2570cd9)) (q (w 0x2f1e0118008978b 0x22428c80110a1 0x162c5db4bc980ba 0x193432589c4976f) (w 0x105c12c82c8938b 0xf0c20c4bcb8836 0x25743494bcd8576 0x2f3e322869292bb)))) (q (q (q (w 0x1dfa5e8c5b30bad 0x2f562da8bd38d16 0x27aa5ebc6850efd 0x1aec359884d0ff6) (w 0x21325ecc58b0e3e 0xc340e44bdb8f46 0x2f7e2d98bd697bb 0x2e3637a8b8d0ea5)) (q (w 0x2f861a286e30e19 0x1ae25f1c51916f9 0x1a6a35cc58b02aa 0x15e25f2c40b0f3e) (w 0x152235ec71f0d7a 0x6b451e4be7804a 0x20b641684fe97d3 0x2bde33b846715ed))) (q (q (w 0x16f25f5c013085d 0x12fc4474bed934a 0x167c215488f8ce6 0x177c3614bef8b3a) (w 0x1bc42808b7297e3 0x2fd63cd885e97e7 0x101a56cc51d15b1 0x13e429f4bf7833e)) (q (w 0x2fee2bc842d17f3 0x39c2834bfd926e 0x17ea5ffc5470a7e 0x300621a867f0c1a) (w 0x17ea601c2c50831 0x17946004c05886a 0x1aac22b86a8980f 0x127c5f5849c9813)))))))) (q (q (q (q (q (q (q (w 0x250e342894297d7 0x1a14605c5e50c6d 0x1bc428086d8981b 0x46c2a34c0f8e52) (w 0x304e0ef83409823 0x72260ac1fd0391 0xf4c0e44c1787ba 0x262e33e898a9833)) (q (w 0x14fa60dc79b10a5 0x266c2df4c1d886a 0x16fa610c741183f 0x118c24f4c23934e) (w 0x180c22885fc984b 0x30a61e3839c984f 0x1794605848716e9 0x30b621e85469857))) (q (q (w 0xe841ce830705e5 0x115422d898a985f 0x30ce402840a9863 0x8dc61ac15d0739) (w 0x46408a8008986f 0x30ee56585d89873 0x30f61d5889b1341 0x21fa44bc0ed112d)) (q (w 0xe7261fc39b04a2 0x175a620c3c3045a 0x16cc2a9cc3b0aa6 0x109c2268bfe9877) (w 0x109c21a8bfe9887 0x19fc3068b8a988b 0xba419d4c47884a 0x53406d810a9893)))) (q (q (q (w 0x16442e0410b8296 0x3136162841a9897 0x18dc32084931785 0x313e371870a9787) (w 0x278c2038741068a 0x17044248841101a 0x882596cb2d0972 0x2cb2110c7c30faa)) (q (w 0x1e8444c47d58c16 0x21464288608965b 0x1d0a628c35f0829 0x31562e08c539336) (w 0x7aa62bc5910762 0x31662fe85fb0056 0xd0c1a0830505e9 0x31762a585c298b7))) (q (q (w 0x25341a2854b0e19 0x18542154c5f880e 0x157c2aa842a98c3 0x319630885fa98c7) (w 0x30b2602c6111809 0x19f43bf4c67823e 0x31ae1b8841a98d3 0x2d84636c5231581)) (q (w 0x123449c4c6f8c16 0x195435349398a3a 0x196c52f875898e3 0x31d61b8841698e7) (w 0x101a63bc3710e21 0x17cc1a04c798756 0x1c4463ec54718f7 0x32061b28c7f8236))))) (q (q (q (q (w 0x2682641c59118a9 0xcd40f54c858756 0x151c2ff802703fe 0x190c1ed8758990f) (w 0x1bdc1ac870a9913 0x1bdc1e587569917 0xe7407482f2991b 0x2b02648c399191f)) (q (w 0x87a649c42708ae 0x17ea64ac7950fa6 0x19bc3bf4c978c0a 0x326e17383429933) (w 0x146464ec5f30a89 0x46c388870d0682 0xb343494c9f86ca 0x278c4218a590e7a))) (q (q (w 0xd6438642cd9082 0x328e27c85449943 0x1d62652c3150df5 0x329e395865b07be) (w 0x1c42654c6f50e11 0x32b63098cab86c6 0x185c35482050e21 0x52a657c6530cfa)) (q (w 0x12e43d04cb18072 0xf7c0e447a19116 0x301265ac3dd1967 0x204265bcc450efa) (w 0x31ec2a44045808a 0x31ee399877e9023 0x2b8265cc5ed0681 0x1cac3bf4cbb8756)))) (q (q (q (w 0xd0265fc685197b 0x33060ef85ff0a6a 0x330e2df89b70af9 0x17ea65cc7071971) (w 0x2b2c6384cc58a62 0x32863778ca098e3 0x3162448c8910e81 0x14bc19e4cc796a2)) (q (w 0x332e1d587d49993 0x1d5a666c455188d 0x21142e04ccf84c2 0x28244da8bfc99a3) (w 0x1b9c210860897fb 0x1b9e4d2885a8843 0x2f3a669c2e90735 0xb8c36e4bcf897e))) (q (q (w 0x1e40644cd58dde 0x336632f875499af 0x301266dc3c30829 0x1c2266ec5e50d0a) (w 0xec435c4cdf8c22 0x338632a842a8d73 0x338e34584370bf5 0x1c32672c2570471)) (q (w 0x1e9c3f34ce78df2 0x10e44aa85468f4f 0x255604984b68fcf 0x25c674c0930011) (w 0x27b440d846a99d7 0x33b637a842a9037 0x33be32b82bd0d55 0x33c63888365198d)))))) (q (q (q (q (q (w 0x17025c6cb8d0855 0x12d2679c4cb032e 0x10dc4e487e71792 0x33de072839a99eb) (w 0x170467cc8450d31 0x33d4073854699f7 0x2ffa67acb7d086e 0x12ca67ec4270862)) (q (w 0x3f40774cff80b6 0x34061ea81c881fb 0x109c2d14d0387b2 0xa6414f879a9a0b) (w 0x181414586948533 0x1082683c70b082a 0x10863cd885310ee 0x105a429c1a9082d))) (q (q (w 0x121c5584d0986be 0x106415c89ce9a17 0x15f2686c3c7082e 0x150a687c8991072) (w 0x2c9a688c505023a 0x12243534b278a02 0x133c340860b1392 0x12b268acc631a27)) (q (w 0x133c5404d1788da 0x2a0626a8ab2899f 0x194c6188ad90855 0x25064a088489567) (w 0x2cea618c2050d59 0xc1c1774b3b886e 0x2c1e3078b069a33 0x2afa68dc2ed0741)))) (q (q (q (w 0x21142e14d1d890e 0x34863058ce29a3f 0x2df2691c5150a0d 0x10dc2db854701ce) (w 0x3ac0718aa89a4b 0x34a619a870c9a4f 0x184c695c3730e21 0x1a2c2198c649a5b)) (q (w 0x34be394877e98cb 0x169c698c8450d35 0xdc45884d338996 0x141429f4d3587b6) (w 0x25ec1cd4d378862 0x34ee55d85da9a73 0xcea69ec9b90701 0x340c20b4d3f85a2))) (q (q (w 0x350e5df84169a83 0x1d5a6a2c6f70e19 0x19746314d478dee 0x352e291842a9a93) (w 0x35363a989390e11 0x17646a7c56b1395 0x18444e54d518bb6 0x3556414885a9aa7)) (q (w 0xe026abc6f516c1 0x124c3534d598f46 0x9c0904d5b8856 0x357e30585fa9abb) (w 0x1c426b0c4cd1575 0x1c043534d6386de 0x1d526b2c65d0ea6 0x148c6524d6784ba))))) (q (q (q (q (w 0x10526b4c70d082e 0x314c2df4d6b8516 0xf040e44d6d8b22 0x35c63998bd69adf) (w 0x1c2c6b9c51f0df5 0x35de3438b569aeb 0x35e62658cf90b4d 0xafc6bdc2b90391)) (q (w 0x313e62787409afb 0x30826bfc3150e15 0x65c6104d818b22 0x7f41644d838b22) (w 0x361e2db877e9b0b 0x5542bd4d898d0e 0x33d63458cf49b17 0x39c0044d8d8b6e))) (q (q (w 0x10e42a34d8f804e 0x32ee2c38cba9b23 0x144c17e80d501f1 0x15ec0fa824b0256) (w 0x101c4d0816d02d6 0x20fc40687c1136a 0x35639383a91092 0x170207cc5911669)) (q (w 0x8cc1d0424b8b0e 0x144e02f800885fb 0x2cd62c389a91909 0x10126c9c5e50c81) (w 0x134423c4d959136 0xec43a14d97896e 0x2a9e3388aa69b33 0x2a9a551c7171545)))) (q (q (q (w 0xbfc3a04d9b8f3e 0xa1217fc3b3080e 0x16542154d9d8132 0x138c50c4d9f8b32) (w 0x24fe236893e9433 0x36861ce83070741 0x325a6d1c5930eb1 0x145436c4c978bbe)) (q (w 0x2541434da58a3e 0x36a6119839c9b4f 0x36ae2f686a5050d 0x12da6d6c2ab0509) (w 0xc1c3ab4daf8136 0xa1c53f82889b63 0x15946388aba94ff 0x219e39588669b67))) (q (q (w 0x17f26dac18d0831 0x121423c4db783b6 0x16fc4db85789b73 0x18e424484769b77) (w 0x1c6c61e4dbd8c82 0x36fe1b6841a987b 0xd9c20b4dc1857e 0x2e5e15c8b969b87)) (q (w 0x105a6e2c2ed0735 0xf5c60c4dc787a6 0x61c06e818a9833 0x302c2f28bc49b93) (w 0xb8c37786da978b 0x37360ed82809b97 0x373e1ce80e90731 0x22fa6e8c155101d))))))) (q (q (q (q (q (q (w 0x231a6e9c34d0ac6 0x1fec5514dd5832e 0x12d23fdc3b1101e 0x1c22407c439012e) (w 0xc2c1794c6d98da 0x20763e1881c9baf 0x376629f8d8f0a8d 0x9c26edc1cb0511)) (q (w 0x86c4b347e58fca 0x12142774967954e 0x26264c489a09bbb 0x377e12c830707d5) (w 0x226f0cd230a8d 0xc2c1774de381ca 0x12d26f2c6e10db2 0x255c25a4db99b72))) (q (q (w 0xa8c6cd8c8492af 0x379e0f283409b37 0x7aa6f4c2570d51 0x37ae2fd86030406) (w 0x23f26f6c21b124d 0x14542a348fd9ba6 0x242221cc439157a 0x1a2c5334dd39bda)) (q (w 0x1fae3f5837e94cf 0xdf26f6c4930cd9 0x339431b47f38fe6 0x10dc3014ce58c82) (w 0x37c621a842a9bdf 0x168a6f9c4371bd5 0x1d5c3aa8df58926 0x37e614b88a69bef)))) (q (q (q (w 0x1a526fdc68718f5 0x1c3430286e3173a 0x21c43604b9d8e22 0x21c64ec826c8d83) (w 0xcaa6fec6871979 0xa545c24dff85b2 0x2ab44ab8aa8970b 0x1f741364957886e)) (q (w 0x380621b86008fbb 0x380e22d84510a8d 0x2ba4186840f06e9 0x1d3c6524e058e1a) (w 0x3826130866c9c0f 0x180a705c7f304e5 0x1a62706c023004a 0x72c69f4e0f8972))) (q (q (w 0x27643d1826d06fa 0x3846340877e9a7f 0x9b2709c60b0bf9 0x16540b14e158396) (w 0x18cc23c4e178bb6 0x386e33187589c33 0x338270ec4331395 0x1a453b4ce194aa)) (q (w 0x3cc0b54e1f80ce 0x1bac43a4e2182a2 0x1a0454e48758e5a 0x18fc1c282ee9c47) (w 0x2c5c3aa8487060e 0x1b640768c630cb2 0x1d52712c6eb0db6 0xc140e4865b079e))))) (q (q (q (q (w 0x38943868ae9130a 0x1bac36d86d901da 0x18e424486409c4b 0x1e2414a8a6c9c4f) (w 0x38a604588a094db 0x156c4ba4e2b91be 0x38be261869a9c5b 0x23ae47588ef11f1)) (q (w 0x16fa1fbc3f711b1 0x14ac5ac48ef8b22 0x8143854b598db2 0x38ce593842a9c63) (w 0x7244c2822d1c4e 0x2d64574870d060a 0x184436d86d901da 0x1a4a5accb590e12))) (q (q (w 0x12fc24f4e358f02 0x38e60cc88c69c6f 0xe72590c7871641 0x382671386391c12) (w 0xeac54dca9b0f8d 0x8d41444e3b8e36 0x2d142be4e3d8d12 0x1dd43b587650b12)) (q (w 0x87c3cb87d6968b 0x2ea63968ba88faf 0xa124d9c9b311b1 0x212c24f4e3f8d1a) (w 0x1dd43b9876b0afa 0xa0402c8bc69c83 0x119c5a24bc7850a 0x390e1fb88d6968b)))) (q (q (q (w 0xe741cb873105e5 0xe746e78bc69c8b 0x724724c2251c8f 0x27ce4f988dc9c97) (w 0x127a726c5170a0d 0x119c5538e4f9042 0x2e445514e518986 0x1dd43b5876508ce)) (q (w 0x1a0c1558bc69723 0x1dcc3b28e509ca7 0xd944f94e518eea 0x1a0c1404e5586e2) (w 0x19ae247866a9caf 0xa0272cc6a90d5a 0x94c1cd4e5b8716 0x119c5b84e5d8742))) (q (q (w 0x1dd43b987650982 0x25c64b8890496e3 0x18f42ef84631765 0x1dcc3b7876b0c72) (w 0x17943014bb38eea 0x398618683989cbf 0x398e10281ff0501 0x3982732c3cf1921)) (q (w 0x132c4914e61860a 0x162446a4e678982 0x334434d4e698b0e 0x1d9414b8d7899a3) (w 0x25c2735c7750ee6 0x2b2c35648ed91da 0x39b627a895e92e3 0x25cc48283f311f1)))))) (q (q (q (q (q (w 0x25ce504849e87e7 0x2d12737c4670939 0x78c1a14b45897e 0x34943838ce29ce3) (w 0x39d634286009ce7 0x16a26e2c7311b89 0x8ea73bc5d7159e 0x1bac3aa4e798e66)) (q (w 0x1926324873c9cf7 0x39f61cb80e51c89 0x19a273fc3c1082d 0xb841cb4e818926) (w 0xa9c15681c90782 0x1a244b1427784ee 0x2e8e3718ba292c7 0x3a0e21284270b51))) (q (q (w 0x2972742c6431401 0x10644f94a5d9cd2 0x3a261b7841a9d0f 0x3a1c1e183c10392) (w 0x3a144714e8793e6 0x3a2e32288e29d0b 0xf04746c369082d 0xab4748c1c91d1f)) (q (w 0x390c4f98e87054e 0x3a0674087569d0f 0x8cc72c4e938eaa 0x238274ace570d06) (w 0x2ce40904e978b66 0x7646d34e998a86 0x8c400481c903b3 0x2440044e9b844a)))) (q (q (q (w 0x3a6c1428e9d812a 0x3a7e2f385fc9d37 0x1a62750c7330e62 0x3a163c08aa71d0a) (w 0x84c233863d11c5 0x28f4045826f093e 0x139c2154ea391ae 0x9c1434ea589c2)) (q (w 0x3aa63be8ea78042 0x231c3ac86f71965 0x1dec2c3858911d2 0x844247845c9967) (w 0x75c38886a90e16 0x11763be83630c2e 0x395c755c2570391 0x378a22ec6a308ba))) (q (q (w 0x3aa61a0833b1d52 0xac4756c2ab0391 0x23a46d18aca9d5f 0x368e3c5878511c2) (w 0x2fbc24689cb0b45 0x1d644c38eb18a46 0x3ace12982570ef6 0x1c6c471822d11b5)) (q (w 0x1ccc7254eb58e2e 0x97434481c3038e 0x19d434d4eb784c2 0x112c00580329d73) (w 0x2c3d481c08017 0x2e05c80bb048a 0xce279842509e9 0xe6a05cc42909dd))))) (q (q (q (q (w 0xc2c18a8b1300be 0x97414042458ef6 0x1702225c77d04ae 0x1c6447444f3897e) (w 0x36d23d4c9cb09eb 0x269434c84f30516 0x12fc444888b14b2 0xa1c02d823c9b6b)) (q (w 0x7fc0e18e631d77 0xb0c0e44ebd840a 0x512760c2bd1d7f 0xf1c20a4ec38076) (w 0x3b1e38f88e69d8b 0x311e2138acb188d 0x1a9c356865f1829 0x7fc0fe841c982b))) (q (q (w 0x197c15d8c089d93 0x23744d18ec90392 0x6340cb81a1118e 0x1f2c3ca4ecb8e6e) (w 0x7e4006842f05f6 0x2ec250840b0812 0x251c3d78829100a 0x1e2c33d82710fc6)) (q (w 0x25d447088df1c56 0x305425c8acb099e 0x72c213843f0c1a 0x2a72006c67f1142) (w 0x7e632f80bb8cfe 0xaec46b800d11b9 0x3024765828b0556 0x13a4450867f0c02)))) (q (q (q (w 0x71c0fc8457089a 0x1d62006c65f047e 0x1aa2217c7551d62 0x2a76305843f8cfe) (w 0x197c2178eb184b2 0x3b3633f8b7e9d97 0x2382765c65f1d96 0x109c0fc800d1596)) (q (w 0x3a8a006c76f1d96 0x20fc4ec8a09184a 0x6843c585c11092 0x235c46e867b1c56) (w 0xa2c15582bb0d3a 0x139447089750972 0x13a445084d511be 0x20d45fc857883f3))) (q (q (w 0x1c8c233849f1046 0x19f446b88e31c56 0x30243be866f0d06 0x113422a84b903f2) (w 0x237c272897509d2 0x197c3ac858109aa 0xa4c10d8a7c83f3 0x1e2c46b88e31c56)) (q (w 0x65c33786830cfa 0x236c4638c0911ba 0xf3c1ef825907b2 0x135432f81f90746) (w 0x13a445084e511c2 0x16040c68b7083f3 0x238c71587590832 0x19f446b8b4d147a))))))))) (q (q (q (q (q (q (q (q (w 0x237c4708c090d06 0xaec51e4bf99142 0x13a40fc8bf90556 0x7e632f84e509aa) (w 0x86c471867d18e5 0x37743c5848d14fa 0x275c1d188e109de 0x231c0ca83cf11b6)) (q (w 0x38ac46f867b07be 0xf6446e88a10526 0x2fe632f81f9085e 0x272c56586f50ea5) (w 0x197c0fc8bf9184b 0x197c0fc8c2497f3 0x26942c485c0984b 0x28cc3928ea39132))) (q (q (w 0x1e2c2468c7311c6 0x25d447084ef1bba 0x2fe446b8683184a 0x236c4eb84b9001a) (w 0x231c4508195079e 0x10bc1ec88dd07be 0x238a5fcc65f03f2 0x118c3118c2594be)) (q (w 0x1e8c4da83810afa 0x354424883f129a 0x162439381550b82 0x13644ba88e10f16) (w 0x22840ca8bf90d02 0x231c1d184b9001a 0x236c4eb88dd07be 0x7e421783d9079e)))) (q (q (q (w 0x118c52f46238cbe 0x26d43378a330afa 0x170406a883f129a 0x6642c4872702aa) (w 0x13744ba88e10f16 0x23744eb862309d6 0xf7c1ec88db118e 0x12e40fc842f079e)) (q (w 0x362a006c00d0cbe 0xf2c3aa40d58e4e 0x2d820fcc72d0dee 0x59c2dc85a30a3a) (w 0x398443f8a728c47 0x2fe635686830e16 0x231c31189cb11c1 0x1bdc5fc861517de))) (q (q (w 0x194c3968c8d0926 0x24e45b0462383f2 0x67c4a085be97f3 0x22dc46e89f30f16) (w 0x152c4a2834506d2 0x25d4384870b1916 0x25062c086f70b72 0x23844e5856b0e11)) (q (w 0x188c14586a11282 0x32340fc849317f2 0x1aba311c72d0dee 0x2b74388874b040a) (w 0x1cdc4e58a0d0ad6 0x2cb2350c6170d22 0x19bc6d1819f0972 0x2364357871d0dfa))))) (q (q (q (q (w 0x1aa446e89f3116e 0xdcc1b1820511ce 0x1bac3a5874f06de 0x32bc574871111c6) (w 0x23844ba85810c2e 0x19fc35646a18d42 0x24e430b82050e9f 0x1d2c33f86a69283)) (q (w 0x250649c89410e16 0x3b12350c6170d42 0x2b2c2ea4a0d86de 0x2fe66a4875295bb) (w 0x1c744a44d8b8e5a 0x262c35388e30cde 0x202c4d285c30972 0x368e2dc8975100a))) (q (q (w 0x138c46b82931141 0x1aa435789450d06 0x10241a6828b116e 0x231c0cc8da3080e) (w 0x35243ac83a307a2 0x152c39688d913e6 0x3b2e3c583fb11ce 0x12e4471871d129d)) (q (w 0x1aa4357866f0cfa 0x231c0cc84090516 0x1cb43ac83a307a2 0x3b3e3c585b912ea) (w 0x3b3c1e88e391b45 0x239c2a58d490eb2 0x1a846c586eb0f16 0x1ab26d1c6170e5a)))) (q (q (q (w 0x75c3bf86a908ba 0x368c51e86830562 0x362c37586171d96 0x11761fd872d0d42) (w 0x1dfc6d1c5330681 0x1bf446c867f03be 0x23741608ec49d97 0x1c144738ecb08ba)) (q (w 0x1cb43508d8b0dd6 0xf440db8d5088bb 0x1d645d48ec10efa 0x137c32e86af1aca) (w 0x11744708abb0ade 0x117639686a10c2e 0x179c350c67f0bf9 0x2ba438886eb03fe))) (q (q (w 0x185c22e8caf0d5f 0x17f222ec6230392 0x32bc38885e703fe 0x19fc57486eb0c2e) (w 0x72437b8b608c47 0xc343854caf8c46 0x1d526c5c6f71acb 0x362c6a486a70ef2)) (q (w 0x7226c5c9390dee 0x182c6578d8b1282 0x1ab43a28e309283 0x1a9e5fc87790d4e) (w 0x179c33f8c150bf9 0x1a9e4c586a70dd6 0x6843c589d30b85 0xe8c5658e2d11c2)))))) (q (q (q (q (q (w 0x12e42a5842f15b2 0x1cac74f474588aa 0x228446e8b650e8a 0x3b040fe82c10d46) (w 0x1a8e35388db0516 0x19fc3518d490d51 0x182c657845d0392 0x35943ad445d9282)) (q (w 0x1a9e6a486a38dee 0x32bc305894108ba 0xc145018e4288bb 0x119c2be474585b6) (w 0x274e274842a9283 0x257256cc51902c5 0x32ea4aec7810c8a 0x1d5a5fcc5b912ea))) (q (q (w 0x86c3134c1587ba 0x32ee55489ee995f 0x359622d844f1285 0x76c177800719c9) (w 0x1bbc4a581c903be 0x1a1439786d90dc2 0x184c2fe4ce58bca 0x10f428280089b17)) (q (w 0x38ac14580cc9c5b 0x2392718c27304da 0x38a425084c30d5a 0x3a7e33d80cd1142) (w 0x3392765c71b0eed 0x72430985fd0056 0x1a143978c0d04ae 0x252c11c4ce58bca)))) (q (q (q (w 0x184c2fe802b03b6 0x3b3e2f286850392 0x316401582eb0011 0x2f6c415402b8bfa) (w 0x23840c48937118e 0x245bc80e901be 0x1c6416888df085a 0xa41a082ee926f)) (q (w 0x17cc3818937000a 0x8a446d8a2b0056 0x3b3c0e18253045a 0x12242458b7f11ca) (w 0x33942318485090e 0x10dc342842b1c4e 0x1cbc37086ef0dda 0x23a471684350bca))) (q (q (w 0xac71686d88057 0x281a015c5e50e5e 0x2d4c0e4865b130e 0x1bac71286db05be) (w 0x12262f286850e5e 0x1cbc36c853717ad 0xcc4388448b8bca 0x10ac2278611184e)) (q (w 0x8bc713848b0dda 0xac16f8b530392 0x1794342872f0912 0x331c75b81c88917) (w 0x10ac227861116a2 0xbbc4a586391c4e 0x1a1439786ed0dde 0xac00380030bca))))) (q (q (q (q (w 0x122c5ac848b0912 0x122e2f286850e5e 0x80474f89b11c61 0x298446b8a2b03fa) (w 0x8d411b80550392 0x27bc46f821304ae 0x389c6f849378396 0x1cbc2458b290d0a)) (q (w 0x2a944ba494b8bca 0x298449b8aa58b56 0x2a1421b842d1786 0x184c2fe8063181a) (w 0xac4a5822f0392 0x122c36d86ef0912 0x24de34285e50e5e 0x19542158a5516a1))) (q (q (w 0x184c2fe81fd126e 0x18c1178c0d0392 0x1b6c59486ef1296 0x1cbc244802b0916) (w 0x722015c5e50d0a 0x8d41178deb16aa 0x180c101872f0006 0xac4a185e50d0a)) (q (w 0x3b40f38008845f 0x372c36c86db0472 0x95c0e482398dde 0x1a1430182030e5e) (w 0x8bc01589430bca 0x180c0e382388913 0x1cbc117802b0bca 0x211c00442398d0a)))) (q (q (q (w 0x20ea423c0ed0917 0x742bc8e3113b2 0x23840048cb31c1a 0x16c45bc85051bb2) (w 0x11b4242867511be 0x1c042158d1d11ca 0x1b6c59486110c16 0x84c0e584f9108e)) (q (w 0x12246058463045e 0x28ac46b82550e5e 0x72475a822d0452 0x1a1430182030472) (w 0x122601589430bca 0x122c00282eb1bd5 0x16043ac448b8c06 0x24de00686aa908f))) (q (q (w 0x1b8424486eb11d1 0x8a4116848b0db6 0x1cbc11782390392 0x179434286030406) (w 0x38ca117c02b1286 0x389c01589430c22 0x1794342872f045e 0x8be308842a8057)) (q (w 0x12ca11cc06102c9 0x2546f144898132 0x122e14383410676 0x250e46d871b11d1) (w 0x12be257877d0961 0xf9a258c6810d59 0x286a1f2c3e5038e 0x184c0e443e78572))))))) (q (q (q (q (q (q (w 0x2f8a542c3151297 0x1b1c5be4b298ef6 0x13cc46f8b290df6 0x2a1413086ab11ca) (w 0x222c4d285c10972 0x231c3c185910e82 0x6d40d4897511c2 0x1dec1f3841b031a)) (q (w 0x1b8c1d187790e26 0x1c043a488e9062a 0xd7c66d43e78e06 0x2b7c4df8914950b) (w 0x2fbc1ef875a937f 0x28163948a049653 0x67c3c5834d173d 0xfd40aa8d0e96a7))) (q (q (w 0x2dfe1bb89b296b3 0x7225cfc35f0e21 0x106c18a8bc384b2 0x152c1af870d082e) (w 0xd6c20d4bdb96fe 0x2dfc5ed82ad17c7 0x3b417a4bdb93ae 0x13c2605c30b0d9e)) (q (w 0x30362ea84270852 0xcea659cc6d1582 0x302c19e4cc78616 0x343e08e800899cb) (w 0x37c615383d90829 0xacc45084cb19a1 0x280c20a88e50516 0x16dc1f3877e99a3)))) (q (q (q (w 0x13cc26588df1142 0x2bfc35543e78b82 0x12e41f388e50c2e 0x1d0444589a50b82) (w 0x33441d18411062a 0x1814371818d0b0e 0x2bfe02d828087cf 0x7240eb8a4f0916)) (q (w 0x10444d183d90372 0x27a420a448b91d2 0xf9c47486f70916 0x2e7c346835f11c2) (w 0x12821f3c54b1712 0xa8405589c50882 0x1d942618e2f16ba 0x122e3ba87730ed6))) (q (q (w 0x1914150881d08d5 0x1dac3b28b5d0d36 0x19145ce481d8ee6 0x207422280b31036) (w 0x28243b9854b0916 0x1d044448a591106 0x143450a876b0eca 0x1ac033806901ea)) (q (w 0x5b40b580d50afa 0x223444187c1136a 0x1d942c583b10e82 0x231c0aa87750ed6) (w 0xbd2245c6050dc6 0xbd61a0833b01ca 0xbd40eb8df10391 0x122c47486eb0dee))))) (q (q (q (q (w 0x6342a58b89173e 0x6d445081ad116e 0x1dd41f68b7f07ce 0xddc3b2876b0ee6) (w 0x1d6a1f3cbdb13ae 0x122e21485930cd2 0xf9a286c6891979 0x28ac5bf89d706be)) (q (w 0x46c6f343e786ee 0x26cc1f38e55103b 0x312a1f3c3771456 0x69445088c70996) (w 0xd02527c18d035e 0x312e0fe8bdb8236 0x106c1eb83d30392 0x2602716c35d082e))) (q (q (w 0x2bfc1434981846a 0x127c5b488e295ff 0x19ec260897904de 0x235c45088df1c56) (w 0x2da651585b912ea 0xb04718c2bb0391 0x13642758e2a9c67 0x3ad61b481c89d3f)) (q (w 0x3382767c02b11cd 0x1c4472c870b0a3e 0x824101828699c3 0x3b4e30b8e589da3) (w 0x1c4259ec3711679 0x39ea228c53f08a2 0x1a343bf4e7b8e52 0x7ce0f988509dab)))) (q (q (q (w 0xdc4428c3c5082d 0x22840d088e09daf 0x3b6e4a2814c9db3 0x176276ec2bf0391) (w 0x3a941644edf9ac2 0x4040a64ee19596 0xb4437183169dc7 0x5ac1bf874101e2)) (q (w 0xec43de89bb13c6 0x19e44bb40f18e36 0xea40cc89c28f7b 0x200e12e880292ef) (w 0x31024e1c5231c0d 0x1cb46464c418e66 0x28063448a00991b 0x2372556c5b71559))) (q (q (w 0x19fc5834e079db2 0x3b5e0d28ed6960f 0x2df276cc72d0efd 0x1ccc61b4b7d8b6e) (w 0x32163c28c84986f 0x2a9a68bc6871a2d 0x1cc468d4aa78f02 0x2a062db8a809a37)) (q (w 0x203a590c6731641 0x1cc46e5480f8b6e 0x38963948e249b97 0x10e226ac4d51c45) (w 0x1e0455144398b6e 0x37363468dcc9547 0x37ba711c7791d41 0x47c7384def8d16)))))) (q (q (q (q (q (w 0x2fce2ab8bf29ce3 0x310a426c7191099 0x16dc3f34c4388aa 0x32de2af8cb68fcf) (w 0x31ca67ec5b719f9 0x19cc71b4c738e56 0x13ce3c384f29c6f 0x32ba717c6731c5d)) (q (w 0x1a244c04caf8e4a 0x2fde3c58bf69303 0x207a228c55f08a1 0x1c6c5c9481f8f06) (w 0x2cee2db8b3a9727 0x2f3a559c72b1565 0x19f46d94bcf8f0e 0x36ae33f8daa9b67))) (q (q (w 0x366a3fdc7810ff5 0x16dc4ab4d9b8f12 0x2f163978bc492af 0x37ca5c2c3ef1709) (w 0xfc45364df38d16 0x3a860e18ed294db 0x2d7242cc5b110b1 0x1e1c4474b5d8f02)) (q (w 0x2bde3918af6911f 0x327a5ecc75f17b1 0x1cbc6154c9f8aaa 0x315e38d8c569857) (w 0x31c2448c7851121 0x16b459a4c718cfa 0x35e63c38d78966b 0x360a17fc78505fd)))) (q (q (q (w 0xfc453e4d838f06 0x30f61f68c3c94fb 0x257271dc3ed1c75 0xfbc5a9495d8ce2) (w 0x2d663938b5896a7 0x259a527c787149d 0x1c7c35c49678cf2 0xb363c082cc8d73)) (q (w 0x34fa5cec7811739 0xfb466543f587ea 0x1f5633f87d487db 0x28e05180030149) (w 0x30a2052c6811501 0x16745f94a818e5a 0x30a62db8d3697e7 0x38da665c55f19f9))) (q (q (w 0x16bc2794d378b5e 0x32be33c8cae89e7 0x2f3a59dc68b1675 0x1a2c4ab4bcf8cee) (w 0x2f163428bc492af 0x29b25c2c7891709 0xc1c3a24a6d8cea 0x216633b88588e8b)) (q (w 0x2bda2d7c5af111d 0xec45ec488f8b62 0x2f663428c2a95ef 0x2cd2615c78318ad) (w 0x1e1461e4b358f16 0x315e3c28e3a987b 0x259a4aec71712b9 0x1e2c1f649678f02))))) (q (q (q (q (w 0x1f563c587d487db 0x1c9469fc3a91471 0x38ee12b86689c6f 0x316a5f3c02117cd) (w 0x1a345184ee583c6 0x3b9e24784ee9463 0x1dd43b587651ad9 0x249426088b29adb)) (q (w 0x227c26088cc9dd3 0x3bb61aa84149dd7 0xd6c777c3550391 0x3bce55d8b889de3) (w 0x11da77ac4671725 0x841a04ef7890a 0x3bee30587109df3 0xc5477ec60b0e15))) (q (q (w 0x3c060f2833a9dff 0xd0419d8ef91bc5 0x3602781c28715fe 0x36063ba876b0eca) (w 0xd7c781c1e51e05 0x2dfc1bb8a2b13ae 0x3c1e4f18aa29e0b 0xddc5154f099082)) (q (w 0xddc3468a2a9e17 0x17c5e34f059e0a 0x3c3e0da88a09e1b 0x12fc2618f1191c2) (w 0x3c5612a80ce9e27 0x10a428b84f10ba9 0x2bc0b74f17884e 0x306c3044f19826a)))) (q (q (q (w 0x306e2f385fa8c13 0x228278dce1f02dd 0x16246614f1d8566 0x132c78e89d69987) (w 0x247a78ecf0b1e0a 0x2278fc8ad0986 0x3c8e04e8f218136 0x24259846f0949)) (q (w 0xd04577827903c6 0xab415381c906aa 0x2842577c5b50d1e 0x16d4577811d1e46) (w 0x228426188df0d1e 0x3c744eb88e10566 0x3c2c7828b7f0972 0xb7616e833a95df))) (q (q (w 0x3c76385830b0679 0x296434d8605145d 0x46c45b896f1086 0xf9c3ba87730eca) (w 0xacc4508aef0516 0x2dfc4eb8f051e16 0x3c9e1aa8de69e4b 0x3c2c15682a70392)) (q (w 0x3ca65bf89d71e0a 0x296434d8605173d 0x22dc29a896f1086 0x1d94794811b1e4a) (w 0xa2c1f387750ee6 0x3c2c15988a115de 0xf9e4eb8b7f1e0a 0x2e22577c30b0e15)))))))) (q (q (q (q (q (q (q (w 0xcec1858f258ab6 0xd541f388e103ca 0x3c2c15682a70392 0xf9e4eb8b7f1e0a) (w 0x19b631c8e270cd9 0x330a5bfc4670c55 0x330e3ba876b0eca 0x3c2c1f38a8913ad)) (q (w 0xe1419c43e79e0a 0xf040e481d71cae 0xad41af8a0319b6 0x3a524ebc3e711b6) (w 0x7247628a898c2e 0x236c50183c119b6 0x1dfa713c2b507ce 0x3a5634187330b96))) (q (q (w 0x12e474a8c8311c1 0x1aa43568e590c86 0x23a44638e270406 0xe8c1e083c50392) (w 0x1d945018cdb1d8a 0x1a0c15a87750ed6 0x320e0c683e711b6 0x389e39982331c8d)) (q (w 0x236c6e78225177d 0x8c47234e9587ce 0x1a0c15a8e950012 0x228274ac3e711b6) (w 0x291404888df16e2 0x2dc604283e711b6 0x17ec5b884a90141 0x182c35682850186)))) (q (q (q (w 0x179c2c38bbf044a 0x238c0c68e950e62 0xf9c46d840f1c4e 0x23a447082b50d06) (w 0x8947298e4496e3 0x2efc729c005038e 0xf9c46d840f16e2 0x24de32f893696e3)) (q (w 0xad45b8872d177e 0x2dc61f388db0d06 0x10ac34f85190a85 0x1ab44be8c470ba6) (w 0x182c3bd872d0d52 0x389c0e381c31c96 0x103c5b88bbf0d06 0xad41f388db13ae))) (q (q (w 0x2f34778469f9906 0x25f615a8e870836 0x2824ebc0e302bd 0x2dc61438aff0042) (w 0x394c73e80e30241 0xd7c5df81c7044a 0x25f434f8e55081e 0x3962641c3e711b6)) (q (w 0x395c1d082030e66 0x8cc7504e538d06 0x1a0c07180e51ca6 0x336c1e081c91d8a) (w 0x1a7c6418a03056a 0x394e1f388db12fa 0x1aa42e0864318a5 0x237c10185910982))))) (q (q (q (q (w 0x291457f88a111c2 0x4840048e9b0366 0x6343ba876b0eca 0x72476288e90746) (w 0xf144638cdb0782 0x1a7c7538c831406 0x1a0c1f388db12fa 0x2a2234fce53056a)) (q (w 0xf040e4869f03ae 0x320c5018cdb1d8a 0x1a7e15a83e711b6 0x395a4bec2291cad) (w 0x117c0204a8983ca 0x320e30b86ac98a7 0x2a12729c3c31add 0x147c6524e958576))) (q (q (w 0x185c6288b9f0e16 0xba40e482c1141a 0x390c74a835f0e8a 0x1dfa3a2c69f1456) (w 0x1cc433f8ca58a66 0x2e7c385851f0df6 0x31441e0835f1d8a 0x1d1419e860b1c66)) (q (w 0x1a7c5158e4306be 0xe5c73c839a9e0b 0x31ea73cc00701c6 0x14d42fd85e70a66) (w 0x1c2c33f8f050dde 0x1d1419e860b173e 0x1a7c7218a2b06be 0x294443f839a8e8b)))) (q (q (q (w 0xcf2782c3c1038e 0x18bc3544f0b8236 0x3cae2d98c7a9e53 0x1d62796c7310731) (w 0x6a44634f2f8cbe 0x3cce12b83989e63 0x105a79ac5991575 0x2041324f37836a)) (q (w 0xb6c0e44f398cca 0x3cf61538cda9e77 0x3c1a79fc5190df5 0x127c20a88230746) (w 0x1dcc72884c30516 0x22327a0c4670eea 0x1a4551816d0f82 0x1ff41de4f438776))) (q (q (w 0x269412543bd8f86 0x2284265869910d6 0x6343ba87730eca 0x23840d4874511ca) (w 0x26cc74389f3035a 0x19341dd88c70ffb 0x27cc3a288e50492 0x1f163e287fe8493)) (q (w 0x1cf415083010779 0x1dac3b28645154e 0x118c2be430187ce 0xe74145814f1d0a) (w 0x1ccc11986891c4e 0x29644f1830111c6 0x20fc4218841136a 0x1dcc3b587650b82)))))) (q (q (q (q (q (w 0x6341fd8e430eea 0x228426582490746 0x231c0d688e10352 0x1d1447289b31d0e) (w 0x6b4470858713e6 0x26cc74389f3118e 0x237c2618bb28603 0xc021dec8a111ce)) (q (w 0xef447247ff8b16 0x390c34489f30e8a 0x3a1c78988de877b 0x27cc3a288e51366) (w 0x3d1615684149767 0x1840af4f4786de 0x1dfa7a4cdcf073a 0x8cc23d85b50d1e))) (q (q (w 0xe8c7218f490462 0x3d2e4d9830102ce 0xc00381210949 0x1ccc5bd847508f2) (w 0x3a1c4f981b31e96 0x383c25944a59366 0x1d94522809b0516 0x38340044b7b8ee6)) (q (w 0x156c3868e73155a 0x3d2e04d8aac9c1f 0x104c5df82251e71 0x12e42668e851ad6) (w 0x59c1d187370ee6 0x19145bd81b50602 0x1de4743873311c6 0x1d1447284a50ef6)))) (q (q (q (w 0x27244d98e4313e6 0x1b8c39e888914b2 0x12943ff876b0eca 0x239439988e30c8a) (w 0x2dee4d989f30e8a 0x390c5bd8f4b1c1d 0x1cc42f38779094a 0x482252c9b30e66)) (q (w 0x151c29f802301ce 0x89421682850502 0x18142098bbf1782 0x1d942ad8cb30e1a) (w 0x130c0d98e430eea 0x3a1c0da88a111be 0x27cc3a288e51366 0x1b8c3028b5c96f7))) (q (q (w 0x119c2ad8b7b1966 0x228425288df0986 0x1ccc39888e30c8a 0x1dcc3b5877b0ef2) (w 0x1ffc3a288e50e6e 0x27cc4d98e87036a 0x26cc7898e86894b 0x2dee4f9874511ca)) (q (w 0x27a42e48b130e19 0x1a24723877f0826 0x16cc76a4bc18466 0x129672184a51967) (w 0x26cc0e482251921 0x35ac34c4e0f9c86 0x7dc3d382a49ad7 0x1dcc3b28b210d32))))) (q (q (q (q (w 0x1a2472342a5897e 0x238c3d3c7330466 0x228415282b30c8a 0xe8c1fd83f71c86) (w 0x296418083b90492 0x3a1c0c684f31086 0x1d1447287ff1366 0x92625288e113e6)) (q (w 0x27a435f82e311cd 0x18e471382d10bbe 0x1ccc11986890732 0x190c322873b11c6) (w 0xe8c721876f0ed6 0x634279883f10de 0x23943ff89b31d0e 0x129447089f30e8a))) (q (q (w 0x2a40dc8e551ad6 0x13cc4218a590492 0x6343b98765097e 0x1d1447289b31d0e) (w 0xc040b383a313e6 0x92625288e10ffe 0x2efc0dc82251b39 0x3a1c4f984151caa)) (q (w 0xe8c721868f1366 0x237c252830102ce 0x132c67c42498492 0xacc0dc88a1149e) (w 0x1dcc3b282490516 0x26cc7438e430eea 0x59c4f9874511ca 0x92625288e10602)))) (q (q (q (w 0x12ca152c4cb19f5 0x3d2450044a58b6e 0x191447187330466 0xc040b382490c86) (w 0x239472189b30746 0xa22124c9f30e8a 0x373c004809d03ce 0x722180ce431366)) (q (w 0xf04208873b9b9a 0x11cc18087ff8786 0x190c1198a011d0e 0x238c34489b30e66) (w 0x27cc3a288e50c8a 0x1ffc743486f9c86 0x390c4d9823313e6 0xef439c8e408fff))) (q (q (w 0xb8c0f38289010a 0xacc5d989e90012 0x391c168814f00c2 0x1ffc1cc8dcf073a) (w 0x2804231886f11be 0x238c39982330d12 0x26cc72186430c8a 0xef64f9874511ca)) (q (w 0x2f044708c5d1739 0x3a1c0c687750ed6 0x390c4d987330492 0xef434c886b134a) (w 0x27cc3a288e50ee6 0xa2c2098bb30eca 0x1ffe4d989f31d0e 0x1dd43b98b7b093d))))))) (q (q (q (q (q (q (w 0xf0c1e0873a90d7 0x1a24437ce470e77 0x27cc4d987331c86 0x2ecc20887fe9767) (w 0x1ffe4d98e8713e6 0xa2453085f7095d 0xb8c239809b102a 0x7241cc839d0602)) (q (w 0xa9c15684110cda 0x390c34487331d0e 0x21bc4d989f30e8a 0x1cdc39986890ffe) (w 0xc064f989b31c86 0x390c4f9873b1365 0x1cc42f38ce28e77 0x274004873b1b9e))) (q (q (w 0x390c522868f050a 0x37623ffc3011366 0xa043ff87070be6 0x373c4f984150ef6) (w 0xa1404e80090e76 0x26cc7218a450d1e 0xa2c1de87fc8e77 0x1ffe2c588c68ffb)) (q (w 0x2722437c73b0ffa 0x1dd43b5857d08c6 0x53c5778396948b 0x1a5425c8605148a) (w 0x22244da8a590d32 0x7244378aa31106 0x104c15382ad0822 0x1dcc3b2873b0516)))) (q (q (q (w 0x23944d98e871c86 0xef412489f30e8a 0x1f5a39dc30111c6 0x18a434c80130482) (w 0x299452c886b093a 0x22240a981511412 0x162c5518b911106 0x1dd43b9876b0eca)) (q (w 0x1d1447283f707ce 0x2dec1de824913e6 0x238c39d88df08ce 0xf146da40138602) (w 0x6b447085871546 0x1dcc3b28013118e 0x23944d98e870eea 0xef412489f30e8a))) (q (q (w 0x1cec46f830111c6 0x3cc07a8e1e8027 0x13ca079c16d02d6 0x26425243019e12) (w 0x3a1c0d687fe894b 0x22dc08880f28e77 0x23840d681b3118e 0x27cc3ba87650b82)) (q (w 0x1f5e4d98e87031a 0x6b4435c58711c1 0x1f5c2c588c710df 0x29644d286990542) (w 0x2234444888b0f82 0x239474387730eca 0xef412489f30e8a 0x27ca3ebc8d91366))))) (q (q (q (q (w 0x1ffc4d98e8710de 0x27cc3a288e51546 0x4c11988e30492 0x2912437ce431366) (w 0x23840d688c70b16 0x12e478984cb11be 0x21bc44187d7136a 0x27cc3a288e51d0e)) (q (w 0x1f040b547d79366 0x35b45518127111a 0x238446388b70b22 0x22840da81a9035e) (w 0x2394743818d0fae 0xef412489f30e8a 0x26cc009823311c6 0x120402247d79c86))) (q (q (w 0x1f044d2816f0b82 0x1534093888d1116 0x35b40888aa30a9e 0x238446388b70b22) (w 0x1d940da81a9035e 0x2394743818d0eea 0xef412489f30e8a 0x26cc009823311c6)) (q (w 0x1f5c06b88d91c86 0x120625c89c8808b 0x1e5440b85110605 0x1a6434982a10892) (w 0x49c0b780690902 0x3a1c0c687730eca 0x27cc3a288e51366 0x2c455341278f82)))) (q (q (q (w 0x4d678c816f026a 0x49440b84c9016d 0x49c09a816901ee 0x119c232808f11be) (w 0x1e643c687910f5a 0x3a1c0c683f70222 0x9244f9874511ca 0x228406b8321064a)) (q (w 0x1f043db87b111b2 0x118c4448a59111a 0x220c5328629009a 0x84c3b9804510de) (w 0x8cc471876b077a 0x1f5c72189b30026 0x6cc52788e0808b 0x23944d98e870eea))) (q (q (w 0x562092c9f30e8a 0x43dd8575008a 0x13409288b70222 0x222c53289a50c52) (w 0x1f5c06b886f1106 0xef41f387730ed6 0x4c11988e30426 0x11646c8e431366)) (q (w 0x1e542ad829b1739 0xc41a28349069e 0x1d1447287730ed6 0x1ed402283bd0492) (w 0x48c0dc88d91142 0x27cc4d98e8702ce 0xd3c0958f1a81af 0xa6c12741278692)))))) (q (q (q (q (q (w 0x1a62095c7951c3e 0x4b40b780b1015e 0x1efc3da87730eca 0x2d4150812a815f) (w 0x2bc0b480f50252 0x3a1c0c680d7024e 0x22343df87af008a 0x1e34450888914b2)) (q (w 0x18a4233808f08ca 0x924551888314ca 0x1dcc4f9874511ca 0x238c3b583bd0426) (w 0x390c4d980130466 0x23641fb87910f5a 0x205c3038694811f 0x5ac07980f70542))) (q (q (w 0x6343b28465011e 0x222452c87bf1d0e 0x2a8c4418a650c52 0x27cc3a288e50492) (w 0x1dac1de82130ee6 0x26cc009823311c6 0x38843cc88a11c86 0x3a1c12487bf031a)) (q (w 0x19c0b6408f9366 0xc7c018404d809a 0x20042218449002e 0x2cc05581c10d26) (w 0x278c3b987650542 0x1ac017888914b2 0x10b40e780168063 0x1a3c2da84ad0f36)))) (q (q (q (w 0x132405688df102e 0xc455384b91e26 0x3d0c03580f701ea 0x1ed4022816d02d6) (w 0x118c4448a5913c6 0xbc0b381230372 0x2994314804d011e 0x1d144728aa31106)) (q (w 0xef4109877313e6 0x4c11988e30ed6 0x63412487bf1c86 0x236445089b31d0e) (w 0xc62248608802f 0x119c46f84810d26 0x2bc0978349069e 0x1dcc3b2816900d2))) (q (q (w 0x238c4f9874511ca 0x3a1c0c684630f6a 0x2ab2033c02f1366 0x200426480b7010a) (w 0x704233846511be 0x3a1c0c682a10536 0x27cc3a288e51366 0x12ca034c4630f5e)) (q (w 0x21446f868f0b6a 0x2a9c05a84b91e26 0x5bc07b80f500d2 0x23c017801700ce) (w 0x63445081b9009a 0x48c02288d91d0e 0x222452c87bf0f5e 0x220c532862908c6))))) (q (q (q (q (w 0x1d1447282491546 0xef4109877313e6 0x4c11988e30ed6 0x5e0b38e431366) (w 0x12e446f868f0949 0x6d447085c109e6 0x63472187750eca 0x1d1447289b31d0e)) (q (w 0x132c2e0402f93e6 0x5c46381ad11c2 0x18a4231802f1142 0x1d94551888314ca) (w 0x6343ba87730ed6 0x27cc3a288e51d0e 0x238c10983bd0492 0x390c4d980130466))) (q (q (w 0xbe5df8414802f 0x8944f983c50ffa 0x1164d98e430026 0x114463858b002d) (w 0x222c2c58aa2802f 0x239402288c7002e 0x238c12489f30e8a 0x390c4d980130466)) (q (w 0x278c39d8aa2802f 0x8cc47180171082 0x92472189b30026 0x21ac4f9874511ca) (w 0x5c42089e31546 0x9244f9874511ca 0x26cc009823311c6 0x164478340179c86)))) (q (q (q (w 0x49447088c71082 0x5c45b81b3034a 0x924009823311c6 0x390c743874511ca) (w 0xfe2009c9b313e6 0x1a640fb82970f86 0x1dcc3b284cb0d26 0x3cec782401787ce)) (q (w 0xafc15c80458392 0x6bc20b404d8566 0xeec46e80171142 0x2a8c1d183b70772) (w 0x210c4208a5913c6 0x191472a80130632 0x1dd43b28cf2802f 0xae473f81c880cf))) (q (q (w 0x2374034cc6b057e 0x1d942e0818d0332 0x39541f388db0eea 0xf0c1e08edc80d7) (w 0x1a2047c4170836 0xf9c46d8775149e 0xaa40e440ab9caa 0xb6c0eb80ad9d36)) (q (w 0x1a3c08d833d0682 0x237c52980ab147a 0x19c450806b097e 0xf9c46d8013002e) (w 0x79451e40179caa 0x2ae0ef8f3a80d7 0x97403088150c6d 0x1ac3998cdb1882)))))))))) (q (q (w 0x236c00982e90156 0x238c72a868507ce 0x296475c406b916e 0x7a400440af9086) (w 0x3954529806b0163 0xf9c46d8013116e 0x5c72a801317b6 0x4c78588e1116e)) (w 0x237200bc8b71caa 0x6340cc88a1011e 0x1dd43b58d811b06 0x35c3e711b6)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,3033022500816123363345640462213086264139325454),(6,1139548160853156013),(9,12214837311),(11,67704458093395000827289624),(21,1990891),(23,106115489988780),(24,472926892631359528),(25,1080987069898670224),(34,619040748924423079455479922856),(38,75566497671438364191367313),(51,106389641527147771350720529),(52,7121285486748013633681),(53,455599717668964420971798167581),(71,869297544769044625),(81,113261375783055),(82,132505044336841),(85,842273747646120103),(86,71937986160098154736926865),(87,106692426456437832179646511),(88,100616522317962),(92,8265100726655300206736),(93,132506990543049),(106,12765570287955020832797),(120,4649961296809474806876480130086741615703203866),(124,21270183473947891050308348524210946077),(126,64383048328715367900954771),(133,534854176828936409132123234440),(139,828762948495417479),(152,869295895300432032),(153,58337054090517623562469515),(176,12483526811),(177,123709286916303),(224,222104838832168),(236,8781442908838773792903),(249,472924145463132199),(252,139104060137653),(272,32038452888361113923944458),(279,15638102220),(284,111612913737874),(290,1103504516803109003),(293,106390195055573523063504928),(315,58337570675922776699854991),(332,1842034374364004401),(338,21269940117223319824223813714787434513),(357,1080969475564880016),(358,7160225417969444321410521246695504),(366,828762948898177171),(378,8929061902373466046630),(382,9224430485583491883162),(383,7708107968796210687353941775523872),(384,309519165923789313519502458912),(498,1135012671898730652),(499,516155),(502,40047820896028145406723141297884323872),(505,105565600006207),(506,71948197688348574202777934867376496682),(514,11806479192865622130736),(528,4317051581333405794344),(529,216059672625224),(535,9335178530960275210428),(540,117111881121927),(543,132506990739632),(549,1067475718978773158),(552,122059885191352),(558,16980517036),(580,71939277558301698439897233),(581,626471413208890032881357258924),(599,936862535504150670),(600,1085495067505451184),(615,132505379938511),(618,132506990534857),(619,116562259992721),(633,12987016787981905813536),(634,2064507),(646,139103993315503),(649,94018647244934),(681,1085491220154384544),(722,138553499295900),(723,106389641527148872540094481),(727,302093037066712479041694851134),(772,472917546782523432),(785,139104395919529),(804,940873120095352198417707925581),(821,1135037413930442924),(822,623997346519066714172260974762),(847,132504104591423),(848,132506722255014),(849,1139540463667871925),(851,9335137996365343957173),(855,9335137997465660883113),(860,63145348290971402350547985948245188637),(862,292188912363311110522160169034),(864,126035018231867612016033842),(883,2974049),(895,215512265932854),(930,16174817343),(935,132506722107568),(955,128150859795137595272052798),(967,3121521),(969,218254266155014),(970,213308745809960),(971,222652312666118),(973,224853617901608),(974,3449143),(975,3023169),(976,115157895633830324409696288),(977,3547451),(978,2596457948433337590067968986439740),(979,1058449279075877039),(980,123709890822267),(981,3350797),(983,3514641),(985,76169447916704787734986908),(990,91277847263391892245962766),(992,3547421),(994,174276083023912),(995,130568711434366853621465150),(996,3187043),(997,3187015),(998,8228094636420488282251),(999,3186983),(1000,3350823),(1001,3186987),(1002,40045528976307736635190875691632001056),(1004,3350827),(1005,3219811),(1006,97020355587019775702024230),(1008,3481903),(1010,21269940117222110271070761202089246734),(1011,1071975472530317447),(1012,3318091),(1013,20273120413575898894542489486824357914),(1014,3121473),(1015,3547447),(1016,3383611),(1017,91580632120618311320223786),(1021,309519165923766777377276010522),(1023,10470006877),(1025,130307833077937),(1030,3547457),(1031,1071971074416189575),(1032,8597182652926997749910),(1033,34156139369260888311283782),(1034,75566793022032467763355787),(1035,224306009833544),(1036,37783285790007848394539040),(1037,32039633624114613744893962),(1038,101167352111257),(1039,309517654397557380915957006361),(1040,3023183),(1043,3481935),(1044,3514703),(1046,4206235996809310306322),(1049,9003002016999626956948),(1050,3416411),(1052,3514715),(1054,8302034751047790600395),(1058,3023201),(1059,1139548160517439581),(1061,2842959),(1062,11585118262331840020509),(1064,869297544769044637),(1065,869298094524833937),(1066,2974017),(1067,3416427),(1068,36876185542881310193344554),(1072,837771247530205330),(1075,1139544862318485724),(1076,72846562326914918312706221),(1080,130870278536229392593797158),(1081,3449203),(1082,1139544311555645623),(1084,792320313167227029267520159773),(1085,8892402621749313249456),(1086,6494024117452704669832),(1087,1053937981860438171),(1088,75564800543957036540592274),(1090,21270183535852147602715405446500024382),(1091,75566497644411818020651146),(1095,38689980141205272211873854),(1096,2535603292888287698282355087573024),(1097,124524082349806706056069180),(1098,126941933975522966097346622),(1099,9224425995178608017555),(1100,129359785614752224446758974),(1101,97021019940060894023368766),(1105,864786795631353905),(1125,7084252354570109820987),(1141,105565331505215),(1142,105565599940671),(1143,871548477895258300936769241117),(1145,131957100232815),(1146,1080943079768596527),(1150,8265118726203019632697),(1179,9335178533711000240301),(1180,14832836817),(1181,3121515),(1182,783720353071489158),(1183,8670969627573977735313),(1184,104576584884156252092489754),(1185,16912957563),(1186,14564294809),(1187,3383599),(1188,124826313791197365041610814),(1189,15637840044),(1190,21270122678717397780733520955706949664),(1191,21270122678717397780733518756146823200),(1192,106692204865800625644191770),(1193,131951059804241),(1194,71939277553795349764776075),(1195,13892763790),(1196,71939277598836844201033870),(1197,1103505068840812700),(1198,309520677302469803284835729470),(1199,71334740879533037279838348),(1200,954876934080757899),(1201,1058448728514674830),(1202,1126003273486254123),(1203,2535581007247054731934273276076046),(1204,792320314938127972791786790944),(1205,8855139778499468304443),(1206,129204092354606),(1207,106389641527148872540037137),(1208,8892402627797768110256),(1209,124825649582289029129912334),(1210,1835103),(1211,21269615559050743809766483858041471005),(1212,91280762353386738126553102),(1213,1094477525801844870),(1214,8892389086209204658342),(1215,8892402629997260824749),(1216,9224435015571264102539),(1217,1126021967130189974),(1218,837771247731761298),(1219,1139548161054187691),(1220,21270122547481245141431124632495456282),(1221,1139543212648366288),(1222,132507124990128),(1223,1071984269831102639),(1224,132506319249583),(1225,15570763929),(1226,1139548160987381938),(1227,851266649557827642),(1228,869296444452176025),(1229,3121505),(1230,8892344075504450134176),(1231,134156593594569),(1232,96718788228420168709439520),(1233,103914385932352),(1234,3514721),(1235,2892097),(1236,97021019827457707991498784),(1237,8892344075504450085024),(1238,12885958753),(1239,15033958529),(1240,2744623),(1242,3383643),(1243,2892123),(1244,2842939),(1245,3416379),(1246,1008911882130563130),(1247,138553499058305),(1248,3121499),(1249,134706416558269),(1250,37783101318056363772248104),(1251,1139534415280070816),(1252,13960339658),(1253,139103322218696),(1254,9298240007366338158752),(1255,106115288629401),(1256,1071957328440713386),(1257,1085484072456257681),(1258,106115020226720),(1259,85772310077578),(1260,3547439),(1261,8781442908839042203787),(1262,869298093920985248),(1263,1139516820342284448),(1264,100617260753046),(1265,3416445),(1266,16376070297),(1267,1094493469056270503),(1268,106114953126063),(1269,114852675792886374056296508),(1270,213310893555784),(1271,16107815023),(1272,5071191717198030884435351511081094),(1273,12886392895),(1274,139104530137272),(1275,9224241334399545000109),(1276,9335178507319298637978),(1277,1126003273486450827),(1278,2892079),(1279,106692426240241958979502112),(1280,1062978718233223343),(1281,1085473625686343855),(1282,139104530219186),(1283,133606502391978),(1284,3383631),(1285,2892111),(1286,1139516821147615401),(1287,138554102481008),(1288,1071978771065200782),(1289,139104530268376),(1290,1908848),(1291,15638200449),(1292,9335137999662871871633),(1293,128105185681580),(1294,123708011643033),(1295,1085473625686253728),(1296,123708011634841),(1297,589326561757607511420547760262),(1298,589327468599550683531280171168),(1299,869298644213702831),(1300,15704998011),(1301,12483674175),(1302,16108044399),(1303,127556637876399),(1304,100617059385486),(1305,15705161839),(1306,138550747488379),(1307,1134992872366907451),(1308,21270122678717397669922435629702316064),(1309,174245343525700791347465382513046616014877),(1310,12886327359),(1311,15638052975),(1312,116560246309013),(1313,8781492448984833310859),(1315,999917878827466899),(1316,122060086124691),(1317,8892402614600339890343),(1318,1130538209128112274),(1319,871568124268244830591187165278),(1320,9224241334399477915818),(1321,842274297670213779),(1322,1085498366644265136),(1323,4868367632043137972941084997845134),(1324,3481969),(1325,174245343525700792254750232203155886030896),(1326,138553498763357),(1327,9224444022772263788717),(1329,1080987070167130256),(1330,3383659),(1331,999913480378237063),(1332,7342534367140935344304050072412187),(1333,792320313167227027617648738321),(1334,34156139369243293977493518),(1335,3023211),(1336,111527908360458866317148202),(1337,1126002723596443802),(1338,8302034751048125776022),(1339,1918659564040838266886),(1340,747749033136291575730863915022),(1341,977373487780929670),(1342,2596420795723314992150918662979598),(1343,71939720181062681064751242),(1344,1139516821147566234),(1345,596759038729692485308101558416),(1346,869297544702066861),(1347,76473782548160517928403114),(1348,1085468127322824874),(1349,3481963),(1350,20272958268203758727243901650770149402),(1351,1139548160517701813),(1352,1071960626908471438),(1353,777463221151747451945881100314),(1354,896305464738883709021490470959),(1355,21269940117223319196903894327599956000),(1356,1139548159443697773),(1357,21270122678717397669908923731241484330),(1358,16175169712),(1359,1085491220020134095),(1360,9335178535359059861691),(1361,14020088508102268911676),(1362,14765654111),(1363,13577366650333239574576),(1364,14094557334),(1365,123708951306390),(1366,13893189774),(1367,116562125750471),(1368,121510599164104),(1369,1139543212648243404),(1370,999917878626181267),(1371,14497022057),(1372,8855301946026721869968),(1373,15101272268),(1374,115462613680263),(1375,121510196510920),(1376,1135040162575352020),(1377,14496374841),(1378,7084382990303103352984),(1379,118759605280937),(1380,128452869835063674763034666),(1381,132506252378321),(1382,1094477526070509718),(1383,1013431976446238880),(1384,9224466514380846350490),(1385,9224241334398806737050),(1386,8818412964777196601498),(1387,106115221528736),(1388,1103505617925578959),(1389,3023163),(1390,8892344075504718643412),(1391,138551351058529),(1392,1967626492090138453476072975892512),(1393,71939277553793147855814795),(1394,7707632599821125173400818158018593),(1395,1126033512673812693),(1396,16376332457),(1397,8154384215269987958920),(1398,1094498968359362743),(1400,828762948898046099),(1401,8302034753246612430993),(1402,2596450522304369832769048317247514),(1403,37783322706006295624245277),(1404,37783285790007847991984190),(1405,130855911104678),(1406,123709958013078),(1407,1071953480082833547),(1408,96718677547956825762299933),(1409,72543851211628798608523421),(1410,76171219038350535756062928),(1411,132506990420137),(1412,13356005721448725102666),(1413,109413823348873),(1414,132507124760752),(1415,132506118127792),(1416,869298094524833945),(1417,1126034609567867050),(1418,133606636503227),(1419,1139544862452711644),(1420,515043509127709532471063355532),(1421,1558314197057093658),(1422,316949525873638326413390250010),(1423,2596420805395754710868862205214752),(1424,13577312604388730871887),(1425,61057026490673648194666635),(1426,125733008155908336922640446),(1427,137455262777557),(1428,9335151509361906786461),(1429,869297544769020057),(1430,21270122678717397780733520955170078752),(1431,16779190494),(1432,21270122678717397669908923731241484314),(1433,21270122678717397669908923180881625114),(1434,37782510891631169639940128),(1435,21270122678717397669908921531949793302),(1436,122060287918215),(1437,128656820789452),(1438,123708011675801),(1439,9224466533624850350293),(1440,911162558709727166456853553200),(1441,106393478589529442245902368),(1442,279806791223194802764604743706),(1443,1067476821644869837),(1444,8744770122914773762248),(1445,73753367394612729305858264),(1446,139100905914431),(1447,824256049930616982),(1448,130857052078249),(1449,2474746158743814272593145599754265),(1450,1126033512673501365),(1451,133606636609758),(1452,2596440616365613605670135666171933),(1453,111528129788949442427977820),(1454,2535603292889062664220725840937040),(1455,1071980970021011591),(1456,16376537304),(1457,106115154362518),(1458,139104530301148),(1459,124524082223690521716064288),(1460,454667425634406399467112294829720228077616),(1461,114856992344515369245573180),(1462,1126033511599759541),(1463,1126034063569477715),(1464,71938687118358557056229520),(1465,73752592536779443454320793),(1466,75566645439072129009696972),(1467,1013431976244936864),(1468,15101296848),(1470,14497235151),(1471,109412288176132714901659690),(1472,1013405584475693119),(1473,100952648237410513916125198),(1474,96718234826095207838384153),(1475,101167352135815),(1476,134154915684535),(1477,76171219038350535755956428),(1478,76473782543654718270963912),(1479,15089999637986056503336),(1481,38690238400127002747559965),(1482,133606837780693),(1483,869289846577012881),(1484,133606837854421),(1485,1013431975707648145),(1486,4381456074106651208992154276298800),(1487,127557845917879),(1488,16779165921),(1489,1126033509451735123),(1490,1126034063569346611),(1491,1135039612953796816),(1492,1139540462862344379),(1493,100615448576138),(1494,12282159242),(1495,106113609998385),(1496,126035239624324992524320828),(1498,130870942632534542473691168),(1499,316950433269082898276198866973),(1500,124524082349806706055938108),(1501,97021019953573892331372604),(1502,106115288694956),(1503,12953526444),(1505,103915929870504),(1506,9298253519816232632522),(1507,8781442908838840983698),(1508,111610229284998),(1509,72542670448848202592682128),(1510,1085473625619144864),(1511,111225787599529900205940815),(1512,123709823844512),(1513,16779034831),(1514,16779059407),(1515,16779141342),(1516,1094504467595501774),(1517,101167352037529),(1518,103916265373864),(1519,16779141345),(1520,14496473145),(1521,869295345208991904),(1522,21269940117222110271084279698156814368),(1523,122059884716167),(1524,1013405584475791423),(1525,827042477755639694477195034696),(1526,129662016957052695708631120),(1527,139103053611165),(1528,111834013685666696240185394),(1529,1139544310682984601),(1530,200664362090536),(1531,96717644530288698296041497),(1532,309514329519390448519748124704),(1533,856721610538014692829676781639),(1534,68625898512155265987676742228443258954),(1535,1089993170111594694),(1536,16175087817),(1537,1085473625686147217),(1538,15973761225),(1539,133606837936329),(1540,1085498367919333552),(1541,134704335896755),(1542,594279229125681134249270952080),(1543,139104530219221),(1544,999917877821104281),(1545,101167352062102),(1546,9335178535359059763357),(1547,1139514621117661341),(1548,106115557032093),(1549,1090001967412740294),(1550,122060287918281),(1551,115154907121677145612156960),(1552,21270183535851542438757256940415844384),(1553,97021019827457707991564320),(1554,9224444004629449384042),(1555,130857051955366),(1556,1094493470600011923),(1557,309517654397566396361548759069),(1558,122060287426695),(1559,75566792792319196128297106),(1560,8892402627796627038377),(1561,124524082079557739037982752),(1562,9224218816400468451467),(1563,1058449279075721355),(1564,10268893322),(1565,132506252443808),(1566,309520677191730770604596789280),(1567,619040748739955635969806680235),(1568,1058452027854921882),(1569,133055806841033),(1570,133055806898377),(1571,1135039612953829577),(1572,1094477526137757862),(1573,828762948629766297),(1574,1085473625417711761),(1575,940904554343405006020550557756),(1576,106115490046128),(1577,1049431082355728518),(1578,21270183535849124587118027681529561120),(1579,309520677191730770604596805674),(1580,8781695138456325701800),(1581,8929061901822569136274),(1583,29232753611777124084149886631723927149729328627744),(1584,132506789249228),(1585,1777868),(1586,15168299209),(1587,122060287697031),(1588,137455128633566),(1589,106114684551321),(1590,1135040162575392984),(1591,1135040163179372760),(1592,8892389116998885998797),(1593,9335124487215729164461),(1594,106115489857689),(1595,127557845917849),(1596,792320315380849830561017430048),(1597,130857656107195),(1598,8597182656225532633238),(1599,999917876881580185),(1600,122060287697049),(1601,1085498366040080553),(1602,11806479192865622065184),(1603,70126036465887686671409326),(1604,9335178522163108094061),(1605,139103791669429),(1606,139102986395829),(1607,619043166591594867427380715690),(1608,75566792796825545340256426),(1609,1135040161501552841),(1610,17531343052985563827470346),(1611,130855172120675),(1612,16779034735),(1613,842273746773524627),(1614,1049457474527355030),(1615,14295687321),(1616,133605159788725),(1617,118760544583763),(1618,137454927159447),(1619,1139539913106366621),(1620,139103791939797),(1621,127557845835945),(1622,14497013929),(1623,13355929156955920621615),(1624,65288783422205408773849233),(1625,16779059375),(1626,139100905865373),(1627,16242196681),(1628,1049463522311200918),(1629,131955489423471),(1630,139104194748638),(1631,16980467934),(1632,8560307183026378825897),(1633,29319698085912739557122074),(1634,1071984269831430361),(1635,1103483076057931942),(1636,977397129965658290),(1637,16242041033),(1638,1135039612953764041),(1639,9335178535360200933549),(1640,262729227853262124092080657297794138865696),(1641,9224466514930870706330),(1642,1126033511599792309),(1643,53199119357155448965939336),(1644,9335178535360469106861),(1645,869297544769175725),(1646,16309379273),(1647,16376332489),(1648,623994626362181099710066327724),(1649,15571108047),(1650,9039854957905986379926),(1651,118761551495349),(1652,932325396946477190),(1653,113809252556943),(1654,139104664256712),(1655,8892402629445894381713),(1656,8781695138458607403161),(1658,122060287901903),(1659,9224218816399394660499),(1662,133055404171465),(1663,71939277558301698439864459),(1664,1139516821281800360),(1665,139101174472872),(1666,1008927826257715356),(1667,7464530907220593582497019481407596),(1668,106115490046112),(1669,121510599155912),(1670,9334921798840191492241),(1671,100615448510598),(1672,1094496769738727571),(1673,16174932173),(1674,16175014095),(1675,8670969628123868012742),(1676,851282596369686674),(1677,1094477525197996179),(1678,121510196502728),(1679,111528129662833257819537440),(1680,16175087823),(1681,133055471313042),(1682,14497210515),(1683,13892804755),(1684,1098997068616491159),(1685,127557845721241),(1686,14496899225),(1687,139104530317534),(1688,106692426456441132325404720),(1689,21269940117222110898404196886589472785),(1690,139101174210713),(1691,12322934001327489499150),(1692,75566829690313690879967366),(1693,1013431975909359776),(1694,104878816136379232241926170),(1695,174244844984052921712004592677971617382429),(1696,1139516820946223264),(1697,106115489956000),(1698,139102717935797),(1699,1139548159443697845),(1700,139104396091609),(1701,134705007132872),(1702,9335178535360133923025),(1703,139103322218713),(1704,1139534415682732192),(1705,139103859122397),(1706,2974031),(1707,139104395919573),(1708,130870721258093759498108954),(1709,72846562326917117336223944),(1710,819746951604134034),(1711,132507124908230),(1712,123709622460623),(1713,127557845917865),(1714,133606435135689),(1715,9335178535356912246957),(1716,76171255855267591287668896),(1718,309517654397539365418002808861),(1719,869298644482097320),(1720,15772401851),(1721,1135041812513890484),(1722,9298249011817350627508),(1723,133606435176655),(1724,2292184664665857762898551278665745),(1725,869293696008650897),(1726,106114953126033),(1727,127556033904821),(1730,8855234388183685062800),(1731,16779165903),(1732,16779141327),(1733,130857051693222),(1734,14497218767),(1735,116009685147786),(1736,999917878424813703),(1737,9224466542421882781866),(1738,174245343525700791347465382513047354409008),(1739,4827792908710577778856812633768074),(1740,940873120095352194018654511133),(1741,309519165923712737481087778833),(1743,123709890822301),(1744,1126002723327918234),(1745,1004422026264764582),(1746,1126033512673779925),(1747,8781442908838572466311),(1748,9224430486133851676826),(1749,8892380107049778143374),(1750,8892402596458196713614),(1751,71939277553795349765021835),(1752,9335178535359059763379),(1753,1085496718383653081),(1755,1071984269831037097),(1756,589330189051575192122328989834),(1757,2596450515956918974972488166490144),(1758,75566645434563580237529226),(1759,869291496448458905),(1760,869287647553724561),(1761,869298094323531929),(1762,1094478076094660755),(1763,869295895300276381),(1764,8117414157133615882380),(1765,133605830910133),(1766,96768768688297),(1767,1126003273486385299),(1768,11585118287070851620893),(1769,8634085135073625366571),(1770,85768416796689),(1771,1103514961828012178),(1772,999917877820973194),(1773,1071952929991278631),(1774,8265082710607321956496),(1775,9298023808193931911324),(1776,8929224046804464746642),(1777,98416425255046),(1778,75566829861463123251609746),(1779,101167352111254),(1780,8892402627794479456427),(1781,8781668101465398689926),(1782,1135039063399309484),(1783,15168299174),(1784,1139516820946280621),(1785,1017927327454445702),(1786,1067476271821914268),(1787,76473782561663618685304988),(1788,6862837375892594237487),(1789,129207516127419),(1790,139103993315535),(1791,767558491911644794567556259878),(1792,130857454657702),(1793,128108004450454),(1794,9002983989405837172888),(1795,123158188392481),(1796,5111786262684194522499162911883418),(1797,20272958154299069681152071912466464782),(1798,130857051480199),(1799,75566792796822796426870847),(1800,137455128527055),(1801,132507124908198),(1802,91280061088855168773382186),(1803,68010268703105896915665053),(1804,1130528314731618442),(1805,9335178522163913654445),(1806,1139534415615615175),(1809,138004280074406),(1810,1139544312159944886),(1812,79170139185167),(1813,113259361722383),(1814,869295344135151769),(1815,111225898279992691517685777),(1816,1085473625149415592),(1817,132504104632497),(1818,111225787599531549741875280),(1819,174244180207788324784619065101214072176669),(1820,85768417058849),(1821,1080994218401956011),(1822,1058442130840731787),(1823,96768768688270),(1825,12215238719),(1826,56826413423925238221193362),(1827,75566645222872955261149354),(1828,75566645222872955261149357),(1829,619041957665775251698425913512),(1830,133055739748498),(1831,111527465566528108208144398),(1832,309519165923708232781210460174),(1833,106115557187752),(1834,12416393279),(1835,1085464278964977830),(1836,76171219038350535755694252),(1837,75868876682280212182196390),(1838,1126002723126616218),(1839,1094505567106941094),(1840,1126002723596443818),(1841,1071958427885191337),(1842,626473226671194738295756398762),(1843,1080977166776803345),(1844,138548934877277),(1845,279807093454690238819551412241),(1846,39881627076877574323610770959315894412),(1847,100949364703454594733826118),(1848,100617260753031),(1849,124258706989203),(1850,129208187142310),(1851,76170628670472686065156252),(1852,56826413405907541311021203),(1853,139104530301116),(1854,56826413423925238221193367),(1856,626473226745220435611039006892),(1857,138553297805468),(1859,102816552321087),(1860,106114684625056),(1861,128651249983597),(1862,106115490029728),(1863,106115422920864),(1864,869297543963803808),(1865,76473782561672416254722220),(1866,1085473625619226797),(1867,1826912),(1868,8191327261707488919698),(1869,71937986160098704962502801),(1870,96217066512527),(1871,1085491219280551951),(1872,9298244511517398925481),(1873,21270122678717397780733514356892106781),(1874,123709286916241),(1875,1071953480082710663),(1876,67404403669590202182320266),(1877,130304208887976),(1878,1085466478122492072),(1879,132503232192687),(1880,132506990387373),(1881,9335056918926325031083),(1882,106115288629416),(1883,1067482316853862573),(1884,111225898279992691584794671),(1885,589330187723269991831885406374),(1886,8781704123665549222057),(1887,1085466478122467473),(1888,132503232192657),(1889,65289410570967669760229521),(1890,1139516821147680944),(1891,1982587),(1892,869298093518282912),(1893,1049811843552447644910913830971),(1894,16175169744),(1895,1925234),(1896,1071984816164249742),(1897,76171219038350531997565097),(1898,16779034799),(1899,106115422724249),(1900,139104194642107),(1901,7527100332376132321416),(1902,869293696008683665),(1903,8302034753247417852064),(1904,68009899714159784504950952),(1905,65288783476248604570755208),(1906,73146875099735434166681735),(1907,8744765612167649624208),(1908,9298086833846011830353),(1909,7600761199081552486428),(1910,869298094457921712),(1911,869296445190406312),(1912,106115288719532),(1913,1099002017828315319),(1914,316950432973898964299625750557),(1915,114912791191690),(1916,828762947891355783),(1917,16175005880),(1918,16376537272),(1919,132503836229813),(1920,101167352135855),(1921,1071957878666297519),(1922,619040748924423079455949734062),(1925,101167352135833),(1926,8781442908837834277003),(1927,123708011454480),(1928,106113677393936),(1929,869283246352506959),(1930,62870636653091417364766862),(1931,594279229125663118201359810704),(1934,1044936280902115478),(1935,8265069165717538734161),(1936,932341339932188806),(1937,113811198722191),(1938,134155519664311),(1939,869295345544585366),(1940,72846562340433964538658987),(1941,130857656131771),(1942,1094478076094857386),(1943,9335178533709792379053),(1944,106113677795356),(1945,9224439493333106442413),(1946,123709890961565),(1947,1013416031648415889),(1949,842273747646120104),(1950,869297544769167533),(1951,1135041812513841332),(1952,32071357671197333264929139996965871630),(1954,869298094524981417),(1955,106115489980585),(1956,9224286370945775779996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570515,get4 s2570515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c059c08f1141 0x2d60cc88dd031a 0x2a2205bcded0c79 0x28f411882db1d5e) (w 0x4c1f388db0e8a 0x35e72a80131e16 0x294c079c1170011 0x23943a28a3d01ae)) (q (w 0xf9c46d8013002e 0x2f6a00bc8b71caa 0x4c0f280131caa 0x2a8c3c78aa681af) (w 0x35e06b88b681ef 0x35c51e81a51c59 0x5c46388b70026 0xe741e68f3a802f))) (q (q (w 0x1a1431e40d78742 0x53c58d8463022f 0x238c3218733073a 0x26d452c8aa70d32) (w 0x6742e0883f1086 0x1dcc3b282970996 0x1d1447288d70eea 0xf9c46d8a3d078a)) (q (w 0xae415f8f3a824b 0x22840d4841d024f 0x4c51e83c5024a 0x4a094c3e711b6) (w 0x47c1a0412b98a2 0xf0c79d81dd025b 0x236c00981270256 0xe8c627412b87ce)))) (q (q (q (w 0x105c097c76b0eca 0x29644f18eb90c0a 0xa5c26588431082 0x4ac45081b900ce) (w 0x23843b28129118e 0x239446b80170246 0x4c1af8a3d0e8a 0x6a44504129947a)) (q (w 0x4ae1e28419024a 0x4d651e83e711b6 0xcea0b4c15f072d 0xf0c0e4835b03ba) (w 0x236c00981690782 0x23a0b4c00907ce 0x6a415c82bf1dde 0x5a409a81251142))) (q (q (w 0x236c00980090252 0x28f400b88e107ce 0x49c09288a08253 0x4c1e2815d072e) (w 0x49651e83e711b6 0x1ccc1ce8061022d 0x2a9c34c88e30c86 0x19c265884314b2)) (q (w 0x1dcc3b281271142 0x23941f388db0026 0x237a09ac28b0e8a 0x1ccc4718aad168a) (w 0xe640a7806100b2 0xf9c46d8135072e 0x64c51e874511ca 0x23840948125118e))))) (q (q (q (q (w 0x278c0974135802e 0x82445080671082 0x103420881c9011e 0x231c09a83c10786) (w 0x23841f388db024a 0x28f43a288e5002e 0x6e4744408f8252 0xf040e480170246)) (q (w 0x28f41f388db0786 0x4be309870a824b 0x3d43d5806d02dd 0x22344e288170f82) (w 0x1ac3a0854f0a9a 0x192c326812f0dc6 0x1d14472876b0eca 0x7241ad81ed0086))) (q (q (w 0xf9c46d83c30782 0x28f40c983a30026 0x35b42a58cac80d7 0x72409280a900d6) (w 0x4c1d183c10786 0x4a451e83e711b6 0x23844638193011e 0xba4796406b802e)) (q (w 0x4c0358c5080db 0x23c095808f147a 0x5c47083e711b6 0xd7c19e406b947a) (w 0xb9c1cb80e3011f 0x3d61f388db0026 0xd6c094c11d0679 0x4ae1e083c30392)))) (q (q (q (w 0x4c03582e701ea 0x1ae51e83e711b6 0x4c173812b1479 0x4a07ac3e711b6) (w 0xb9c1cd80e3011e 0x23e1f388db0026 0x1ccc11d82511509 0x4c00380f5011e)) (q (w 0x1ac51e83e711b6 0x12fc16684f2811f 0x169424c88df18c6 0x1540d480c7155a) (w 0x199c164806300b6 0xcec12881fd0476 0x1dac1af8c51082e 0x238400987370ee6))) (q (q (w 0x191403583910716 0xf9c46d873311c6 0x3d651e874511ca 0x106420b82511de1) (w 0x4c1c580f5031a 0x1ac51e83e711b6 0x4ae1af801281eb 0x49c11b80b10675)) (q (w 0xf14095841d009a 0x6740c988a1118e 0xf9c46d8013031a 0x1e84066412b947a) (w 0xe8c1e281251546 0x80402d8055082a 0x27dc0e4823b03fa 0x1dd43b2833b1e0a)))))) (q (q (q (q (q (w 0x23941f388db0026 0x3d40958a3d0e8a 0x238400b806b011e 0x152c5cf412591c6) (w 0x22841048e6b025f 0x1054128804d1e76 0xf9c46d8013070a 0x1d1447288e30c8a)) (q (w 0x4ac51e88d7024a 0x5c035808f01ea 0x9c19e401791c2 0xcf2026c2e91892) (w 0x3d601381dd1e76 0x8dc1168009025a 0xf9c46d8013002e 0x28f41af806b011e))) (q (q (w 0xd640e440178026 0x28c40108bc880d7 0x8cc75b8a011bce 0x205a047c3e711b6) (w 0xd6419d41258532 0x179a095c1c91e76 0x10b423186031402 0x97404284a1093e)) (q (w 0x1a3411282810512 0x2ca09ac7750ee6 0xd7c47284c31e26 0x2ce1f388db0e8a) (w 0xb6c17386130159 0x794346833b0e16 0xaa41128280815b 0x228405683630256)))) (q (q (q (w 0x2b60f2868d0986 0x1ab438583591d5d 0x1a3405688e50c16 0x236c25c80b3147a) (w 0x944f840ad87ce 0x89451886011c46 0x4d2059c1e50d1a 0x1d940568e2f1042)) (q (w 0x1b415488a10516 0x794346828104b2 0x2b61f388db044a 0xb9c64d80e3072d) (w 0x2b446f81359e46 0x96447280b30c0a 0x79451882811d5e 0xd640e482250d1a))) (q (q (w 0x5a61f388db06c6 0xa0414482590269 0x72209ac2250d1e 0x156c470416b93ee) (w 0x1dcc3228d7902db 0x35e20b7c54b0eea 0x172447080170e72 0x5bc471873317ae)) (q (w 0xf9c46d87750ee6 0x1d520b7c54b031a 0x5bc47481cf8e5a 0xf9c46d86e30e1a) (w 0x14cc5eb416f91ca 0xa9c5f487fe8493 0xc0e3468a3c849f 0x172439e877f049e))))) (q (q (q (q (w 0x35e443288e113c6 0x92447186450d2a 0x1dd43b9876b0eca 0x634145854b0c0a) (w 0x1d147578a3c8493 0xc7e29a8602849f 0x1de439983218bce 0x9261f388db0492)) (q (w 0x236c056813511bd 0x92445040ad87ce 0x2b451e8127082e 0x73c474824f11ca) (w 0x824095825904ba 0xf9c46d82db1892 0x4d638686050682 0x974093816f1141))) (q (q (w 0xcec20b828b026a 0x28f41e1835f082a 0x2209ac3e711b6 0x5be01080e300b2) (w 0x239430280ad0269 0x15242278ab0815b 0x181471741358a86 0x231c2c888e08493)) (q (w 0xe62127c1a91702 0xd7c18143258746 0x89412c89d0869f 0xf9c46d830d0392) (w 0xd3e1a7835f147a 0x236c059870302d1 0xd3c1af8a3d07ce 0xf3c0e4406b80d6)))) (q (q (q (w 0x5a67388d0e8167 0x73a035c36300d5 0x18021a7c72d1d02 0x57a1dcc68d087a) (w 0x9fc3ab805902e6 0x89456a86eb1b9e 0xda45df8e0f1c96 0x103c2098e4306de)) (q (w 0x23a439689f31d0e 0xf9c46d806b0026 0xef63468e4a8777 0x103c2098e4306d2) (w 0x23a439689f31d0e 0xf9c46d806b0026 0x3112035c3bb03fe 0x3a1c2e789cb0b8e))) (q (q (w 0xe641718b130eae 0x37c40e4872d078e 0x4c4748ec5055a 0x390c03583e711b6) (w 0xa9447043bb93e6 0x190c2c082330776 0x1bdc0fc8c8d069e 0xacc15681c91142)) (q (w 0xf1c7628df10516 0x1a7c472818d11d2 0x27cc7218e870026 0x236c3ba87730eca) (w 0x1c32009c06b07ce 0x19a152c6f50a3a 0xae445084cb015e 0x3cec4728c510516))))))) (q (q (q (q (q (q (w 0x32b43058a3d11ae 0xf9c46d87651462 0x4c03587110c0a 0x119c4e488de80cf) (w 0x238c033854b1986 0x123405a8059022e 0x231c7a4815f0926 0x53c1cc8bef0856)) (q (w 0x1cb41ce85811b9e 0x1ac15283e711b6 0x5cc09381b880cf 0x28bc51e841718a2) (w 0x1844388844f0ae2 0x4c03585b900ce 0x236c396839d0732 0x1844388406787ce))) (q (q (w 0x2384057c9cb0ad6 0x3be2033c06b00ce 0x1154388434f8046 0x39ac45043bb88ae) (w 0x3144472818d024e 0x28f446b8745082e 0x2aec22788e1145e 0x10ac30887110a96)) (q (w 0x4c03583e711b6 0x184c6608cac87ef 0x198c32c8f3b0bce 0x1d6437a864307ee) (w 0x1b41cc80670eae 0x236c396801300d6 0x3294656406787ce 0x75c1a0872d0d1a)))) (q (q (q (w 0xf2c1e781c9169a 0x4c1f388db00ce 0xb6c6ba406780d6 0xf9c46d8c490676) (w 0xfde033801300d6 0xfe64708587002d 0x19c47484658ab6 0xba416d86fa8903)) (q (w 0xe8402c8a90894b 0x1cc4036868d0993 0x147c2528d730392 0xf9c46d801300ce) (w 0x14d44ac88de8c0f 0x231c05a8cc308ce 0x238c0a7815d00b2 0x9143bc8733072e))) (q (q (w 0xcf43038b13062a 0x152c385851f094a 0xfdc24081d70012 0x4c033855b11c2) (w 0x9161f388db00d6 0xcea1fbc1e30511 0x35cc25281c701ea 0x914026870b0a3e)) (q (w 0x4c03583e711b6 0x3abc72b424580ce 0x181c056894a8c0f 0xcec16d82450e02) (w 0xf9c46d801300d6 0x2b603388e908ca 0x4c05681e50901 0x9160358efb015b))))) (q (q (q (q (w 0xd3c0f1868d0511 0xe62232c01300d6 0x96457f44818992 0x22841458e508993) (w 0x3c8c0488aff11be 0x23a451881e5010a 0x119400488e500ce 0x23c47182450d1a)) (q (w 0x4aa047c01300d6 0xf9c46d808f03ca 0x2b1c140408f8026 0x4c0eb806b015a) (w 0x4a047c68d011e 0x2eaa122c0ad195a 0x2b4c29e8603102a 0x97462483410ef6))) (q (q (w 0x236c035812b19b6 0x23c51e801307ce 0x162c5ad4465848a 0x62432288c70d2a) (w 0x1dfc63d839311c6 0x149c145825b08ca 0x129466d83c30a46 0x1dac3b2833b0256)) (q (w 0x1ac1f388db0ee6 0x1d14472806711d2 0x2e7c3028b890dc6 0x2b4009808f147a) (w 0xcdc2a0412b848a 0x1bec1cb85190be6 0xf9c46d81c70786 0x28f45cf8b8900ce)))) (q (q (q (w 0x11960568013011e 0x72479d83c1072d 0x4c1f388db08ca 0x1196122808f147a) (w 0x278c463858b0e79 0x1a54004886502ba 0x105419e828b004e 0x1914232838d0726)) (q (w 0x1dfc63d8b1511c6 0x236c3b9876b0eca 0x19c474806b07ce 0x2e24371874511ca) (w 0x23c51e8b9f0c0a 0xe3609580ad0026 0x237c715858b1e81 0x57447185b5118e))) (q (q (w 0x17b4004863907f2 0x97456988a103d2 0x29440e48cdb0572 0x236c095838d0ef6) (w 0x19c474806b07ce 0x2b40098b9f11ae 0x23c51e874511ca 0x394447140ad848a)) (q (w 0x1a2c34288df1c56 0x336c15c828b1142 0x2b43bc8a510392 0x235c3a288e5048a) (w 0xf9c46d808f147a 0x19c474801300d6 0x23e0ef81c880cf 0x4ae1e180ad8782)))))) (q (q (q (q (q (w 0x91600983e711b6 0x19c094c2e70251 0x4c03583e711b6 0xe361e580b280cf) (w 0xb9c1cb80e30679 0x19b412e86388727 0x119614b88a087f3 0xcf401380e30011)) (q (w 0x236c02f838f0676 0x19c009806b07ce 0x94c0568a3c8a83 0x236c19d839b04fa) (w 0x19c009806b07ce 0x3612056c5410ef2 0x1d1420a8251024e 0x9f61c2827d147a))) (q (q (w 0x318c0dc859f0311 0x2eac09e80550ab6 0x147c09e8d730212 0xb2410487110e16) (w 0x105c12889e9024e 0xba42a08745082a 0xd04173838505b6 0x236c03380ad04fa)) (q (w 0xc0c035801307ce 0xcec7688f3a815b 0xcf213ec1e3069e 0x9f400482e702d2) (w 0x894056801300d6 0xf9c46d8a3d0462 0x2b4009898f00ce 0x236c51e82330bce)))) (q (q (q (w 0x312213ec06707ce 0x236c51e827d03ca 0x9f6009806b07ce 0x9d411d4303848a) (w 0xe6c20a873304a2 0xf9c46d85410606 0xc0e13e806700d6 0xb245c0824f002d)) (q (w 0x1ac181833a802f 0x944628424f8026 0x19c1c2827d1e76 0xf9c46d8013049e) (w 0x774035812c8607 0x93c18182e70012 0x93e00983e711b6 0x2ae19e80ab0681))) (q (q (w 0x5a181c863154d 0xcec628841703fa 0x1cb41c8838b11d2 0x8ac118874500d6) (w 0xf9c46d8067049e 0x2e7a00bc27d0026 0x3cec10481fd1b46 0xcea1c5c39b18a2)) (q (w 0x1dfc1c58385048a 0x93c115805f002e 0x4c03380ad04fa 0x4e1f388db00d6) (w 0x220c2bd8ba30e81 0x1c6444c89491072 0xd6c095833a802f 0x19e1e183c10392))))) (q (q (q (q (w 0x1ae471846711bd 0x2e7a056c55b1959 0x91630b812b9aea 0xd6c3098d751959) (w 0xba41e183c10392 0x3732033c067078e 0x19d44b688d7055a 0x22da127c8e5145a)) (q (w 0x231c0c980b506da 0xf0c1e081c9078a 0x190c25c8c5484fb 0xb0430786a90d5a) (w 0x19bc3b4827d049e 0xf040e483a306ee 0x16443c189750786 0x231c1e388e911c2))) (q (q (w 0x1c643a1424f878a 0xb041d186a90c86 0x278c1e183c10392 0x9f425c85c11082) (w 0x23a447085910f06 0x25d41e288c7078e 0xf0c1e081c90c2e 0xf040e482c11906)) (q (w 0x2ee213ec67f0786 0x238a1c5c7191292 0x150647383918056 0x184c05a8b430e21) (w 0x2a8c44589a506de 0x16443c1802b11c6 0xdbc3098c4e816b 0x239c37e89491106)))) (q (q (q (w 0x9f44728719016a 0x23843c18591049e 0x231c1d1801312ea 0x7241e388e9078a) (w 0x19c46c83c30782 0x2d66b9871080cf 0x9f6309824f8e16 0xdbc385460786de)) (q (w 0x1a7e3bc8d5e8c9b 0x3ad239cc2d90659 0x722326c70b0c9a 0xe6a39dc35906c6) (w 0x1c323a2c72d0796 0x225c36e476986ea 0x8946e7476b8e62 0x1e363958a868ee7))) (q (q (w 0x38ca3c7c72d0731 0x1e4620a8efd0dee 0x1d3458347999a06 0x1e643c886170e16) (w 0x1e46375870a8e9b 0x1c9410d86791519 0x119c48f479987ce 0xda432f81c88f43)) (q (w 0x31623d5c74d06de 0xf1c3c747ad8cfe 0x1e3633e878c8f1f 0x1eb20e7c3c7039d) (w 0x1ed613387b18c16 0xa023dbcbbf0e99 0x2ce23ddc1cb0426 0x1c0c21f47bf957e)))))))) (q (q (q (q (q (q (q (w 0x1c8438e890a887f 0x1d3421f87548f83 0x1eac3db83d90576 0x10fc3bc898c887f) (w 0x10fe3d587b70576 0x65e0cb81931139 0xa123d5c3e71bfd 0x554463423d847a)) (q (w 0x1f0e2d888de8f6f 0x20923ebc6771cdd 0xf5420b47fd8f3a 0x9bc4d8849e8fff) (w 0x209643887c69003 0x3b2a435c4dd0961 0x2cc2437c3e70f02 0xa5420449b187ce))) (q (q (w 0x27161af833a9367 0x358a4f8c1190011 0xd640904a458c26 0x2986003800306d6) (w 0x247a543c6f7137d 0x228c48c4a898b6e 0x19e449048f591ea 0x1e146ca4a8d8cf6)) (q (w 0x2afe10282c69563 0x33c0658207058d 0x2c1e159841895df 0x2cc61cc83310501) (w 0x2d0e1b583730391 0x150a5a2c2e90db9 0x18c411d4b4d81ca 0xae420c46318d1a)))) (q (q (q (w 0x1e042618a5a96b7 0x1c9c69e857c96f7 0x2e460f2844a9703 0x2e8e131825d019d) (w 0x2e3a5d5c581030d 0x1241114b8f8766 0x163c2c688168093 0x9b402482708447)) (q (w 0x16363f9826c8093 0x2d7a3f9c6b105e9 0x440ea4b5f83ce 0x74a008c26d04de) (w 0x8c42404015802a 0x7562c38aa283a7 0x1206204880713c6 0x2ece3ca87cf0021))) (q (q (w 0x2204bc09714cd 0x8d41424a6782ba 0x290e0488a429773 0xa1252dc67114b5) (w 0x1c5c52d4bc18136 0x1eb60fe87ac94b7 0x362a5e4c56f0e19 0x95c72c4bd783b6)) (q (w 0x35643e34bdb953a 0x16d426d85da97d3 0x1d0c310857c989f 0x31765cc8aca98ab) (w 0x320e1e983671621 0x1c32652c4d91619 0x92a660c6ef06d2 0x10aa125c7810996))))) (q (q (q (q (w 0x138c2748945172a 0x30245f74b0f961e 0x211a661c65f0eb2 0x269434c85c10c86) (w 0x211e404880b14b2 0x51c0a1801d14f5 0x1752189c30d0626 0x162406a4a7b82c6)) (q (w 0x1ba628586e899e7 0x2a7267cc7cf0f29 0x25143884cfb8ca6 0x34f61b9865d0c2e) (w 0x2a4a6acc5210315 0x3a92549c3e70e42 0x159e2eb85d90ace 0x357e39486eb0ead))) (q (q (w 0x1e8c203831d06fd 0x13cc5968849101a 0x1e2c1f38673097e 0xf9c3938ea29ad7) (w 0x9b4193837c9adb 0x203462f432787ce 0x1fc41934c5f8f8e 0xc8c2c64327928e)) (q (w 0xc9c4028405063a 0xc761d5871b07ce 0x1aac52a84930855 0x16363978d92864f) (w 0x2672435c2c510d5 0x161c3a0499d8b6a 0x19e410d8a9a9b03 0xf9c3f54a9b87ce)))) (q (q (q (w 0x16640b18d3a8fd7 0x3cd42ed4d838b2a 0x19742154d858bb2 0x1afc37486c29b17) (w 0x1e6c3e488770bc2 0x179471245e18f2a 0x19fc57d80ba8dd3 0x1f2614582708177)) (q (w 0x1aaa43bc0ed05dd 0x36763298d958cfa 0x2f22193c51d064d 0x179c2ff4da386e2) (w 0xadc3554db59cea 0x37fe114863c9bdb 0x108e21188310aa1 0x1546128825d0c79))) (q (q (w 0xeac14a83e70901 0x198463044818f16 0x274a418c6ab0d5a 0x20c641889d389c6) (w 0x1d52630c21b06f9 0x3aa2707c311061a 0x152c55b4e1f95fe 0x19465fa8650956f)) (q (w 0x183630684e90d59 0xd9430885710e21 0xc1c186833a8ae3 0x19d414a8c3c97eb) (w 0x1c9c2338a949c43 0x75c17a4a958cf6 0x86c70a85fc9c4b 0x389e55d85d69c2b)))))) (q (q (q (q (q (w 0x159a716c4e71395 0x1742a845678362 0x71418983389c83 0x33843544313860e) (w 0xa4c045826e8673 0x30d2670c91d124a 0x39463bd8c358462 0xe6c1d0825307d5)) (q (w 0x98412b839c9cab 0x39be25c80cc9cd7 0xa761a5829d0815 0xefa738c02b1459) (w 0x1c643a043bf8f8a 0x1c5449747c58b0e 0x185c19c4e758e2e 0x28ca740c2c31cff))) (q (q (w 0x1b8c5d84e858056 0x317c4418b6a9763 0x16444634b6b9292 0x3a1e1308eb098bf) (w 0x248a751c09d0511 0x2402754c6770ce2 0xb0473f4eb18c16 0x3ade22f803e9cff)) (q (w 0x399c45584bf1161 0x336c1288ad29ccf 0x80c1a04ecb8ef6 0x27ee3bd89fa9da3) (w 0xe6a777c6130c01 0x3bc63bd817b02e6 0x24a277cc5230949 0x161c2df4f078f02)))) (q (q (q (w 0xe2e2c3838a9e13 0x89478cc2a90509 0x1c4428f84a49e37 0xa1a796c60b1dfa) (w 0x28e279cc1d7169e 0x357c1794f41852a 0xf440ad8173191a 0x1bdc1b5870c9e87)) (q (w 0x62432c80829e97 0x95c00380fb0476 0x1dec6af875905e6 0x290407281488107) (w 0x2ba44fa86f505e6 0x7247a5803906e6 0xdcc0a44f4d9e96 0x2ba40e44f4f8072))) (q (q (w 0x1c7c391892e9ea3 0x3d560fe8c589ea7 0x3d5e1b083570391 0x3cce3bd83cf1e65) (w 0xe6a7abcf570679 0x95c64740838106 0x8ea647c77b038e 0x3d663bd839913f6)) (q (w 0x1df430b82c30d51 0x72c43888489eb7 0xa4c0458a7c90e3 0x1dec1e78f2e94fb) (w 0x34f669e8f5a9e5f 0x3d6e33d86751245 0xa5425f884712d1 0xa545a04f5d8ef6))))) (q (q (q (q (w 0x1a6c55b85c29683 0x20244058a59134a 0x3d7e14a84bf0812 0x3d86489808b1151) (w 0x146437d86cb0c05 0xfc00e801f0a8a 0x71c3be814908be 0x158c38689930386)) (q (w 0x5740ad817113e2 0x21142794171837a 0xa5446e445f9682 0x210c52c8eb91ec7) (w 0x3d9647284bf09e6 0x18140c6860b11be 0x13ca7b3c8d71326 0x2382698c4bf1a62))) (q (q (w 0x68c4df8a5d1ece 0x5c62db81711ecf 0x3ae47b4c5871265 0x251c4d288630b82) (w 0x399c47a826f0fc6 0x161c4594f6b91ae 0x3db42c38ce09edb 0x28244ec883f0b82)) (q (w 0x2e0c2a24ce19056 0x1bec3678ce11872 0x1aac25c84ef0852 0x1df446f8f6b0c2a) (w 0x2a341098e2b137e 0x18142b188eb11ae 0x3c7c30589289707 0x249c14987a11002)))) (q (q (q (w 0x2e0c48a891f115a 0x38ac2b189930e1a 0x23ac46b8a8d0426 0x9441158257045a) (w 0x1dec1e6839d0736 0x5c40e385b7031a 0xa546984171837a 0x30e62938a409707)) (q (w 0x3d92670c77b1cd5 0x3d9c0b84e6b8c16 0x26a453541718b6e 0x235c46e88a10982) (w 0x161c47449a9937e 0x23ac46f89a91ecb 0xd142db818d11c2 0xedc49949a982e2))) (q (q (w 0x1640af4f6791a6 0x95c1318dcf019a 0xa2c25c8f670d56 0x25a420585c10746) (w 0x1dec402883f080e 0x8b46c94f6b8efa 0x119c35988e311ce 0xedc4488b6b08c6)) (q (w 0x231c38c8b1b0af6 0x1dec7b589b511d2 0x23740a7867b0efa 0x13cc4d389688d67) (w 0x338415e8a9c934f 0x237c35989a711ca 0x23740c688eb11ae 0x68c47089bf14ba))))))) (q (q (q (q (q (q (w 0x5c41a281411352 0x2e0c50a41718b6e 0x235c46f867b0c0a 0x1ace0c689931eca) (w 0x246c69686ef0391 0x161c2608b2d0dfa 0x247445488f90e32 0x1c3446f867b0d66)) (q (w 0x158c47588d7031a 0x5c44df85b71686 0xa5407b46b391c2 0xac47288e3097e) (w 0x2dac37e88e70faa 0x23644638719076e 0x39aa47cc67b11d2 0x237c5a189930c0a))) (q (q (w 0x68c47089bf14ba 0x16dc0c681710d66 0x7c41df417191ae 0x9bc13882fb0486) (w 0x20344ec8a6b0812 0x130414985c11092 0xefa359c67b114a 0x102413783470486)) (q (w 0x20344ec8a6b053a 0x130414985c11092 0x1cdc1bb86b31142 0x23ac46b867b1c56) (w 0x20c1ce424391ba 0x10aa041c3d10ef6 0x19641b989930c32 0x3d0c7998f590392)))) (q (q (q (w 0x1d5c3ac86f50106 0xf4446f82430b02 0x158c7a581bd02ce 0x5c42db818d0ef6) (w 0x3cca041c8e1135a 0x3747a74243991e 0xe6c0af81c9022a 0x3d2c3bd8f4d13f6)) (q (w 0x90c3ac40dd8ac6 0x27d43028b830b02 0x1dec7ae83451326 0x168a121c67b0ac6) (w 0xaf437a86ab09c6 0x1dec7978cd90cbe 0x90c46e43bf8efa 0x37606e83bf11ca))) (q (q (w 0x1a6c3028d2b0391 0xa54204880914b2 0x239446e867b097e 0x7241b989930c2e) (w 0x237c06e83a3079e 0x68c0c685631e96 0x7241e783be81bb 0x24642b18d3d1e96)) (q (w 0x68c06e878b0f0e 0x235c0b8808311c2 0x1702041c5b711d6 0x327c25240dd8b02) (w 0xd9478585630e1a 0x327c2838c9c82e3 0x46c4c982e90682 0xd945298f0b0ac6))))) (q (q (q (q (w 0x292c1a040838106 0x90e3be83610586 0x9c21dfcf3b1ead 0xe9414e826f0016) (w 0x253c3d7880d13b2 0xa4c44c87c71472 0xa7649b845c8017 0x1dec145829511ca)) (q (w 0xb444d846b38efa 0x22967738a9c8f5f 0x3bea4d4c1df05e9 0x4f61b2833d027a) (w 0x18f46ce8c091bb9 0x26b63be877b0ca6 0x1c341a08c0b1939 0x292e1b28f0b1326))) (q (q (w 0xd141a04a538236 0x2d0e138840b0396 0x23925b5c60b1325 0xf7c1a28b611eba) (w 0x239c0e489f50dd6 0x48c00586fd1a5a 0x3d2c260867b0f16 0x2c52988d88017)) (q (w 0x2cd447487270ac6 0xa4c2db88df0982 0x6f471588db11ae 0x2384476818d1142) (w 0x2e04188d70b6e 0x3d2c4728ec10539 0x1dec46c88f91ad6 0x1edc393878b0efa)))) (q (q (q (w 0x294e46385890752 0xd947af8a151325 0x19ec3c5856314a6 0x231c1d485b711be) (w 0x238446d800b0346 0x20c47688d7031a 0x8b4648400b91ba 0x3d2c3bd86e90392)) (q (w 0xb8c7ac40839a5a 0x20d423f857c8dd3 0x11fe2c28b25165a 0x61a476c22b0739) (w 0x140af4a1580f2 0x25a47b34a538006 0x3cec3a24b83880e 0xf344764c9d8392))) (q (q (w 0x1dec4ca48ed8ef6 0x34ae18581c8993f 0x34f66048ddd0d55 0x35ae001800502c9) (w 0x1c326c9c07b0305 0xf7c50a4d9d8dea 0x12646e48238942b 0x1bd42b8842a8473)) (q (w 0x15c61b289450e1a 0xf7c3bd859f1c35 0x27d410182f49cd7 0x185c4c94ee78e22) (w 0xd846584f2f86e6 0x46c2b18a4a9963 0x28663be8a189497 0x33ba1b0c3611825)))))) (q (q (q (q (q (w 0x56c0044cef8efa 0x3d027a6c15d1e87 0x138c4a24f418f12 0x3d5e3088bee9e9f) (w 0x46c6588f4f0485 0x8e611c81868487 0x3d3e37e82d91361 0x28ee3c581991475)) (q (w 0x3643c987b902b1 0x223c41c8b1b02b3 0x161c3c588991476 0xfc410e879388ce) (w 0x3ae210ec67b0e32 0x1dec6de47b9897e 0x1dec6484a3b8efa 0x18945b7888e9b7b))) (q (q (w 0x39ec6af86430b02 0x2dbe233877b0dd6 0x19644a28f4b1ea1 0x3d763758e7b0cb6) (w 0x276410e808d04e1 0xfc43c587c7104a 0x11c137408d8cf6 0x276410e87931636)) (q (w 0x22643e381d11072 0x19ec1f8878b011a 0x2d72046c4670e46 0x239410ec645097e) (w 0x1c34302860b0dc6 0x1c8c2db88df1326 0x2f3c47247938ac6 0x33c27afc6050c16)))) (q (q (q (w 0x15147af87090d96 0x56c0ae8009087a 0x29642058199118e 0x2c6c41d8837101a) (w 0x119c3c5877d029e 0x1bf447385b711be 0x2d02678c56311b2 0x2a74472864514e2)) (q (w 0xe74670821304a2 0x29c633d878b0ef6 0x7ac52c8f5f0c01 0x2c6c08c853d106e) (w 0x724538814f19e2 0x34b43c9834506d6 0x19ec1f8877d0ac6 0x16dc46f84670e46))) (q (q (w 0x236c7b288e9011a 0x23646c85b711be 0x72475982511e29 0x2147158d2d196e) (w 0x179c6de821304de 0x27642b18b6f1e96 0x19ec3bb8a8b0f8e 0x238c39185b711be)) (q (w 0x29c646d83f10f16 0x184422f8bef1c71 0x1c24321858111ca 0x357c7a581c919b2) (w 0x158c69686eb1cf6 0x23453886fd11ce 0x19ec3c5877b11c6 0x23646c85b711be))))) (q (q (q (q (w 0x181430587b911c9 0x1c644a488631326 0x16dc46f867b11d2 0x8b40158dbc8f73) (w 0x1ee41b583730392 0x3b3a3dcc3f10f16 0x158c0414a718dfa 0x23640468a710f72)) (q (w 0x5c446d408391b6 0x15c473581c8811b 0x52c1a08c390402 0x3d2c38681471e16) (w 0x80608d856306ca 0x8040b8408d811a 0x235c04680828403 0x1bbc38640838016))) (q (q (w 0x2b94596408d86d6 0x1ab435484b90c86 0x2524441828b0efa 0x323c1cc45718f16) (w 0x1dec3548e5904ae 0x1c8c49847b98efa 0x161c2b84ae58e32 0x1ee45ca88308ae3)) (q (w 0x1df430585631cb2 0x182c2b847b98516 0x1c643dc8a710ae3 0xa5447283f111d2) (w 0x237c33d82931142 0x1ee635988d90b6e 0x90c1df893702e1 0x239445087b90236)))) (q (q (q (w 0xa2c14a829311b6 0x235c3be877b0106 0xf240e440838016 0x19144914171879a) (w 0xe3447c42439242 0x5c446381990b12 0x236c46f85631a5a 0x235c1f8878b0b6e)) (q (w 0x2c10040838106 0x237a005c8db0106 0x1df474040838cf6 0xefe0cc88cc8403) (w 0x1ee63c581991a7d 0x23e635482611cb1 0x2dbe1f1825f0305 0x1b6436d80ed1309))) (q (q (w 0x21dc36d4c8f8ef6 0x34b243bc77b0db2 0xf7c1ee81c90ac6 0x1c9c35987b9118e) (w 0x16dc46f867b07e2 0x148c5f785a2996f 0x1dec3aa87591812 0x2a544714cd98efa)) (q (w 0x286466c86430ca6 0xa5414988e51142 0x309c5f74a198516 0x18ac0e587590bbe) (w 0x2a5423388250c86 0x1df43bd88e30436 0x19ec39387771516 0x330c15e8b6899b3))))))))) (q (q (q (q (q (q (q (q (w 0x1df43bd845d0ca6 0x1afc2ef8b749987 0x1d543ac86e30b3e 0x330c4728b410c86) (w 0x23647ae88e705b2 0x1e2c3be877b1496 0x16dc46f867b06ee 0x1ee44638cd90e4e)) (q (w 0x22644148cb71432 0x252443187c713b2 0x225443987771516 0x19ec1f8878b0e4e) (w 0x239250cc5b711be 0x19ec39382950ae2 0xfc42db88df11d2 0x2ac41a289e48ae3))) (q (q (w 0xeac1c586e30ae2 0x19ec3938a1911d2 0xfc43c585b711be 0x3bf22b8c00b11ae) (w 0x29bc75c4a198dde 0x177c30284bf0c56 0x2d8443b870911ca 0x1e2c37586b31e96)) (q (w 0x239458788a08d67 0xc7414582950526 0x86c23386b311d2 0x1bf42b188e311ce) (w 0x1db41bb88d914e2 0x292c2db88df0ece 0x235c00583770ae2 0x3a1c0e4400b91c2)))) (q (q (q (w 0x1ace075839a8ae3 0x1c2a005c00b11b9 0x19145ae48778dde 0x2ac632e8ecc9497) (w 0x722587c2610d51 0x1bf446c4cb784a2 0x24ba66cc8e71987 0x24be3e0890f0e4a)) (q (w 0x24c22bbc5770d85 0x16245ac46c38e3a 0x119c69a88c711b6 0x238c46f88d70016) (w 0x2d6666c88d7151a 0x6bc1458e2b0f79 0x2a6c1d18417082a 0x236c46b837105b2))) (q (q (w 0x23643e389d90016 0x24bc46b8a8d11c6 0x181410e8eb099c3 0x264c2c3821d8dc6) (w 0x23fc481837113ca 0x2c67086fd11f6 0x2d6449788d7151a 0x2d661e38c74925f)) (q (w 0x127c670c4c11141 0x1ddc41388e308ce 0x33c67a98e2b151a 0x2d640d788df19b2) (w 0x2d6649788d70016 0x34d61e186070391 0xdb41b38cb71b79 0x19c69fc419082e))))) (q (q (q (q (w 0x6bc6784dbd8016 0x2c46b892f1b7a 0xf140d28d3e99e3 0x33c667888de9a7f) (w 0xdc44f2821d1325 0x33c437e88fb1206 0x238c38e8a8d1cd2 0x24bc69f88d716b2)) (q (w 0x87647088e70016 0x2c1b88a171325 0x10fc005421d843a 0xdc42b189f48e3b) (w 0x24be3098d029207 0x240e10e89030015 0x2d660e383d51d25 0x1ba615d86e91c65))) (q (q (w 0x242a232c46511c9 0x3a1c20a4cf18e36 0x286c4c94d3f8576 0x31ac12c8c831437) (w 0x36f60058371082e 0x3a0639287171221 0x36f41f486ef13c9 0x105c6358259043a)) (q (w 0x36f6481800b06e2 0x3ac63c387831265 0x3ace486821b1259 0x2974471879311d1) (w 0x36f40d28a8d06e2 0x1e4e48188d70016 0xd9c20a83c10dd1 0x336c0e446e98782)))) (q (q (q (w 0x38cc3be83711d42 0x240c10e800b0dd2 0xf046e1421d8f26 0x105c1e18a1a8dd3) (w 0x2c63586e906e2 0x158c52247938f26 0x238c7af88e89b7b 0x210c52c88df1e2b)) (q (w 0xdc44c98a5d0b82 0x6340d281af1cce 0x240c10e8eb10f26 0xf546e1421d8016) (w 0x87610e88e08f27 0x240e0e482c118d5 0x105c1ec87930391 0xd7420d8c4b06ba))) (q (q (w 0x46c04783408f27 0xf541ec821d06ba 0x71c1644c4b8016 0x3743ac4dc3838a) (w 0x1f8c12e89a501bb 0x72c0fe82710592 0x2a343bd811b0682 0x1c747338e2b031a)) (q (w 0xa2c46b8793035e 0x8741ae8c4b082a 0x1e1c47247938016 0x1c7638e87931897) (w 0x26323c9c1af1899 0x3a8418381c904c2 0x106c20a877d027a 0x1c74005821d06ba)))))) (q (q (q (q (q (w 0x31366ea88a0931b 0x724208811b0625 0x263416082bb0f26 0xc4e005821d06ba) (w 0x105c09e830b13c9 0xaec16081c90626 0x2c10e835d131a 0x12fc55388e8827b)) (q (w 0xfd443688df11ca 0x238c74088db0436 0x105c20d83a30516 0xd7446b8a8d035e) (w 0x4f438e800b043a 0x23a44b388e48627 0x86c70543f591b6 0x26346fc890c931b))) (q (q (w 0xcf41a082d10396 0x24326eace2b0236 0x26344a389110606 0xd0416881cb04e2) (w 0x399c6ea811b067a 0xfd2181ce811c56 0xc0c1d184150516 0xc4c7338e2b11c6)) (q (w 0x235c546871d027a 0xc0e005821d06ba 0x1a61ae81af00d1 0xd7466d811b0155) (w 0x269473485c08627 0xd040e582710fc6 0x3134189828b0236 0x3ac40348e671c56)))) (q (q (q (w 0xc0c595813d0e3a 0x8741ae88d7151a 0x1a600988e10016 0x3d3a09ec31513c9) (w 0x4f420b421d8e42 0x106c20b82591436 0x34f452f43038016 0xc4e3be877b0cae)) (q (w 0x236238ecce11659 0x297438e898d94e2 0x10fc0c688df1286 0x390c18181a5035e) (w 0x23a238ec00b00d2 0x10fc38e8a1b8f06 0x1624463471d8016 0x26340344ce1965a))) (q (q (w 0x375639388da9a7b 0x6940c68d3d19c2 0x6bc38e8e671c86 0x1c74625800b0606) (w 0xc0e47088d70106 0x1c763aa848712b5 0xc0e00583710605 0x37043748bcd0391)) (q (w 0x8b44d6495b835e 0x256e4ad8ec5139e 0xf040e4877d1cfd 0xdc44ad8cdb082a) (w 0x2764041826e92b7 0xaec4cc8b6a935b 0x2c034895b0582 0x3d242a8495b8606))))) (q (q (q (q (w 0x6bc1648999845a 0x2cac7298417082a 0x2c034877d0ef6 0x2c1b8895b0606) (w 0x256e0d78dc08607 0xc0e0058dbd0605 0xc1c5e183130391 0xc0c1ae87931e16)) (q (w 0x722189c00b00d2 0xd7412c8f0b060e 0x293a3c9c00b0606 0x23a4472849f1416) (w 0x3d6c0d78e6711be 0x118c47081af1c56 0xc1c0e48a5f07b2 0xc4c3c9841b1e16))) (q (q (w 0x235c1ae877d0ef6 0xc4e00580690606 0x1dec3298d2b0ea9 0x3bac42688da8f27) (w 0x269447487830b82 0x1f8e3ef87e31376 0x38ac3f1808304e1 0x1e4a3f1ca5d11c2)) (q (w 0x1c743ac47938576 0x1e4c164825d0aa2 0xd0416881cb0fc6 0x1df43bd811b1e16) (w 0x2c440348a2b11ae 0xa2c20b81af031a 0xc0c1ae8313082a 0x26640e443138016)))) (q (q (q (w 0x1df43bd8f0b05b6 0xc4c5958e53082a 0x2c181835d00d2 0x2c08d83608017) (w 0x220c551400b8606 0xc0e1e18b5a80d3 0xc4e1cd89fb02bd 0x2462005c5b70015)) (q (w 0x243a1b0c8c3033e 0x22da38ec71f0e4e 0x33145a8471f833e 0x1e4417a47938efa) (w 0xcf23f1c1df0c26 0x49c1cd89fb13ae 0x1dec20a84170372 0x22dc0c988c6921f))) (q (q (w 0x105416281b89333 0x15546fa4a0b882e 0x1bdc5c487570eaa 0x6e415c82bf0392) (w 0xd7c3bd8417082a 0xf543f18d029457 0x2c1af8a2b078e 0x2502515c5b904ce)) (q (w 0x6a45ad49418e46 0x197c15d8a829657 0xf6c3be8e6b1656 0x3b2c0b987589657) (w 0x105c3bd81c904ba 0x372625c3db082a 0x16e4595825d1cce 0x2da206ec3db0ef6))))))) (q (q (q (q (q (q (w 0x212441f89d91412 0x724625825d01ba 0x105c0d4877d0ef6 0x3761ed84150516) (w 0x8241a085330e21 0xf6c20a80dd03fa 0x37421f8dc281bb 0xd7c20b84150352)) (q (w 0x3761338a2b07b6 0x22841aa835b1af5 0x6340ce84170832 0x28ac1ed88b701ba) (w 0x3762dc82670016 0x152c515c3591a89 0x16dc06e88dc9657 0x22d40ce889e81bb))) (q (q (w 0x318c5c44197832e 0x1cf416486550dc6 0x1ef4321825d11c6 0x23a42c388db16d2) (w 0x1df43bd82671c56 0x21244ec828b1286 0x21044f1883f1412 0x161c77446558b6e)) (q (w 0x2e7a625c5c30b7e 0x3d942e04cc58c16 0x312c2a58cc51cce 0x6a432a85b719c3) (w 0xd7c20a8417031a 0x239462f84f28cab 0x16dc62fc8e911be 0x231c07881c89a7b)))) (q (q (q (w 0x39a446d87b711d2 0x6e415c8d3d1082 0x10540c686551416 0x99c005835f082e) (w 0x169c7b440f18b72 0x35e232ac5bf1eda 0x22844728b690c86 0x1df43bd82671eb6)) (q (w 0x20fc50485b713b2 0x82409786551092 0x63414582bf0582 0x3c41ad8417082a) (w 0x33840d4890e81e3 0x3c42dc82670016 0x4be1af85b7082e 0x105c0d4800b121d))) (q (q (w 0x84c4d6465584ce 0x22487c77b14a2 0xb9c0ae81cb025a 0x3d6c4fb8ecb04e2) (w 0x6e44878e330592 0x2c3bd86551c56 0xa2c20b89d904ce 0xd7c2dc85b7082a)) (q (w 0x4b6078812f1092 0x7f41048c490255 0x7141ad8415025f 0x2282078c0f1025a) (w 0x22dc0e4819d0572 0x105c20c835506b6 0x99c00580f1031a 0x14cc5c440f18b72))))) (q (q (q (q (w 0x4b61838315067a 0x170425c86ab18bd 0x309232ace690efa 0xe042be821b08c6) (w 0x1e8c4da88db0f6e 0x250c32a8849107e 0xf5c12c82611cd2 0x1df43bd812d0392)) (q (w 0x394c2db80f10746 0x2662096c35f01e2 0x99c005812d1832 0x3a22096c0f10b72) (w 0x3b4232ac2bf0352 0xd6c5c4870b0a66 0x278c6c088e8921f 0x29124d6c9431082))) (q (q (w 0x1b8c4d68c4b0a96 0x4b41d18655121e 0x106a487c0f1078a 0x282e15f89ad8352) (w 0x4ba487c5b7121d 0xfa2097c35b038a 0x70c0e2890f00ce 0x3c607885b9025a)) (q (w 0x22840cec19d116d 0x3c44cc8a0b121f 0x99c005812d06b6 0x64c46640f18b72) (w 0x64c469412d917a 0x2fd417a41939186 0x24941218742919b 0x237400980f09417)))) (q (q (q (w 0x149408440dd81ba 0x1072078c181030e 0x33c2292c1a90572 0x6a46014b699d02) (w 0x214e1ed885297eb 0x1b0e73a86c31269 0x24d67408b691261 0x253a4d4c1c51351)) (q (w 0x96c0c44b69897e 0x14fa601c3d7082a 0x121c0324c258bde 0x14961eb85249897) (w 0x1b1c36a8cc91711 0x1c2c2f686de8dab 0x14fc38085fa98bf 0x14d42f98b9e99c3))) (q (q (w 0x271462f86c519c2 0x317e36a8779067a 0x152218fc337063d 0xc7c4084ce18be6) (w 0x1b4c3648b890e16 0xc7e3bc86d518be 0x1de415d8b0f0829 0xcd429d86028da7)) (q (w 0x20460d48b968dab 0xb240dc83d31dd9 0x2e7a5cbc1c71796 0x317e3058d1318c6) (w 0x182c34f8535173d 0xd7c78e812a99e3 0x244410d89309a7b 0x255623989549af7)))))) (q (q (q (q (q (w 0xd7c7968cf10679 0x36f616d8f049b03 0x370679d81271509 0xf144ec87c90829) (w 0x2f2c2e181b91092 0x16e41338e2b1cce 0x27123e4cf5b0026 0x7141224dc19b82)) (q (w 0x714303424586b6 0x20fc26089728c0f 0x37d62f98bfe92e7 0x10dc5be851917fd) (w 0x382e21b85469bf3 0x17a41a0852f0db1 0x1bac3c889f50be2 0x3a4a721cd2f0e52))) (q (q (w 0x1a2c4ac4d679ace 0x37d417a4e69886e 0x1c3437b86f51cd7 0x2ea273ac54b173e) (w 0x94412e80d702e6 0x27146e08f3b0372 0x34245228b9f0be2 0x37061e3872d18a2)) (q (w 0x49c0e581fd0f91 0x2cba3e4c33d0682 0xfec06e835f063e 0x9c44fe8f089d03) (w 0xa2c16281cb1c56 0x1b4c29a83390c02 0x19fc3058b9f1a7a 0x4c1fd80dd165e)))) (q (q (q (w 0xd7c46f867b11d2 0x26b446346d39d02 0x2a9c615828b08ca 0x4aa4d6c8e50c8a) (w 0x3ae45cb89fd8c0a 0x3144684828b0352 0x26a435c88c71832 0x26b4471802b11ce)) (q (w 0x4c2dc826706be 0x12fc47488db0246 0x29644f188df11ca 0x210c42087a3136a) (w 0x170c740c849107e 0x237c36988e5097e 0x342432a8c188da7 0x26640ce88a11da3))) (q (q (w 0x48c369819d831a 0x239474084f28da7 0x1b4c2a58b9f0c16 0x6a476846d391be) (w 0x1b4e7b286d29d03 0x1b4a768ce811141 0x317c369c123033a 0x231c2658ed098bf)) (q (w 0x1e8c52c8dd1135a 0x3d942df88491086 0xd7c474802b11c6 0x27f469949ad91ca) (w 0x99c23288a1172e 0x19d41af81230b72 0x278c35c49fd91ca 0x20fc42087a3136a))))) (q (q (q (q (w 0x231c2c885bf1092 0x239c4d489fd1d02 0x23a446d8013135a 0x22824d6cc5f06be) (w 0x239433a84651af2 0x2f4c18f8df893fb 0x26b42a5835f0e1a 0x48c1fd80dd033a)) (q (w 0xb04769431f8da6 0xd7c72146d38386 0x25bc43882f4935b 0x99c23288a1172e) (w 0x19d409180130b72 0x1aec4a8487191ca 0x162458e85bf129a 0x21c442988c70f6e))) (q (q (w 0x239433a819d0026 0x238c10d8a290e9a 0x26a447388db197e 0x374091831f135a) (w 0x26b473a835f07f6 0xd7c18f83fb01ba 0xcf40718512833b 0x134033839b0732)) (q (w 0x2cba18fc73105d2 0xe8c68345139b02 0x278c39e8aa30dc6 0x16fc421884114b2) (w 0x191474088c70b22 0x144c472864513fa 0x179c47488e70e2a 0x238c33c85b9063e)))) (q (q (q (w 0xfec06e819d1ae2 0x1c547b2873c8a27 0x1c5637188e911ce 0x29645e78df911bd) (w 0x239432287151112 0x2e7c38686050c16 0x35c447185130a96 0xc7c47483fb01ba)) (q (w 0x2662289c5b9033a 0x48c289818d10a2 0x5aa289c35f033a 0x14d42ff833703be) (w 0x37042a587010f92 0x3b646de8d670bce 0xfec06e8cbf17a6 0x105c0c68ec50e5a))) (q (q (w 0x144c18f843f078e 0x99c2dc8123033a 0x974164416b86be 0x44e0898af0833b) (w 0xc7e6e1831518a1 0xd74289c56318fd 0x3b721aec3fb01ba 0x105c20d83d907aa)) (q (w 0x14645be4715835e 0x35c44fb80448e9b 0x31240ef82e90e62 0x1f263228884808b) (w 0x22da428cd711b79 0x2e8a0b5c16b06ba 0xd763338665091e 0x25340c985af0259)))))))) (q (q (q (q (q (q (q (w 0xaec5878418825b 0x33c22c80408327 0xf5c50f46658192 0x254633e8c7a90e3) (w 0x2a4b7c20f18a5 0x1cc45a2400b8b56 0x23d613388f4935b 0x23b22c6c6850b19)) (q (w 0xf9c1bf48ed82ba 0xe061f3838086ff 0xdf21c1c3e70705 0xf9c426437d87ce) (w 0x1ef61f387bc909b 0x1eaa4c7c68d131d 0x1cc466a47ab8dfa 0x1f5e2d887d693fb))) (q (q (w 0x33ca306c67f0c19 0x1a3c7514a1f8b5a 0x2c3e3be8f3895e3 0x21623c9c6130f25) (w 0xf9c57b48598e46 0x2c761ac8f1c95ef 0x1ce25a2c0e51cf1 0x1e244b447398dfa)) (q (w 0x2e5e3458ca492d3 0x92a5d1c68d1e05 0x1df470f424b8b5a 0x29ae1f88a6a98a7) (w 0x91262fc72518c1 0x16dc7344245887e 0x31fe38d8d9898c3 0x3c5a5fcc3e717f1)))) (q (q (q (w 0xf9c4b34ca58a2a 0x2e061f38b8092cf 0x2a6a3b5c2ed0ed5 0x1db418e4a9b8e4a) (w 0x33563398d30863b 0x3b9a5a0c67b1681 0x19ec53e4cf386c6 0x8060e1820094fb)) (q (w 0x2cca683c5b71bf1 0x1ccc7044b3387ce 0x25de3c589769a63 0x360a400c67b1001) (w 0x1e0c1c54d338b6a 0x117e339845e8717 0x3e24d3c78b134d 0xf9c5f440f98f06))) (q (q (w 0x4ae1af812a97d3 0x38da35cc3e70d71 0x19dc5bd4d8187ce 0x360e21f8e7e96f7) (w 0xfb21fac01307e9 0x1c5c62a43ed8e36 0x211e3c3884698ab 0x25a239cc3e70e71)) (q (w 0x1e0c3e2496987e2 0x16c62d889408f8b 0x324a4a0c3e718bd 0x1e1c66a4c5f88aa) (w 0x2d063c48b409927 0x25da66ac1c519e5 0x1e0452d497787ce 0x20c615e883094b7))))) (q (q (q (q (w 0x117a1c5c5ad0715 0xfc44d3445f8f12 0x3e60cc80f88b5b 0xfb24d3c71716f5) (w 0x130424f43ed8cfe 0x2e621380b896f7 0x33ce5f380251bc1 0x36661ea8dc31dd9)) (q (w 0x2f8a6e0c2510475 0xd543ff4be3857e 0x374632289268fff 0x7226f0cdb31989) (w 0x4be12c83c1025e 0x37e60e282090255 0x1fea4b3c4c312cd 0x98433647fb82aa))) (q (q (w 0x382617380088cdb 0x277270fcc4d11c1 0x1a2463d49dd87ae 0xdfc5d280d498f7) (w 0x389271bc7f1136a 0xa5c4b34e25838a 0x237c26183f492cf 0x38ac47184651142)) (q (w 0x231c2c587fa9c87 0x29d23fdc8db11c6 0x13862708ea51576 0x1ef23fdc7fb11c9) (w 0x390c4724a7593b2 0x307660e842a9c87 0x39a61ad82ad1745 0x238a6e3c3551b8d)))) (q (q (q (w 0x63c450497992f2 0x3bb20c7c8b7118e 0x3aec1404e7587aa 0x39fe156841a9cf3) (w 0x1c964848725124d 0x162427989b70b61 0xf645ad4e8182aa 0x130c233880096b7)) (q (w 0x239446f88a108ca 0x200c3ac4ea39c56 0x166c1ed85d90832 0xcec13a83988bb3) (w 0x3aee11281c89007 0x27a2401cf3b1005 0x79419d8ba305b6 0x2ee60488bb89da3))) (q (q (w 0x9b2769c71f11b9 0x67c45c4edd9ec6 0x307c3e24ee7920a 0x3b462d47c58b0e) (w 0xf3c64e4c1f8686 0x3272774c72d073a 0xe6a64ecee90456 0x1f742044ee99c12)) (q (w 0x347e68f8eb88fbb 0x24c23986870965 0x3c0e3cf89689ddb 0x3c1607d81a30285) (w 0x2fbc50a8c170309 0x285607d80390076 0x1b7260bc68f096d 0x47464d4f098a02)))))) (q (q (q (q (q (w 0x3c760d181809e2f 0x3ba271cce3911b9 0x38e2774c72d07a2 0xec0654f2d9e86) (w 0x2b463988ad09e73 0x131c28482f90249 0x101c4a6847f1362 0x1ee40aa8d6d143e)) (q (w 0x252440283a90b12 0x4961f388991072 0x62217cc6891771 0x226c53547b98a4e) (w 0x6f40a2489b87e2 0x2ee60318cfe9363 0x1a0c15881d70501 0x36c61858db099ff))) (q (q (w 0x1b827a7c4cf0959 0x11da7aec0e901d6 0x16c446f44a7894e 0x5747964f6391c6) (w 0x13747764f2d9c72 0x3da657385a09ecf 0x25d42d5855b18cd 0x17660d685d89ed7)) (q (w 0x78c04e868f14fd 0xa241028eba9edb 0x2f9446e4f6f850e 0x10e42838abc9ee3) (w 0x146794439800a 0x1804383833e957b 0xcfe6f7868b0dae 0x12d2378c6f11e11)))) (q (q (q (w 0x276c0e44cf380ba 0x156467e49db93d2 0x3dd662f84f09ee7 0x156c7bbcd250011) (w 0x272421b84b500ba 0x3dac4ba85ab0d16 0x3dee14a86949ef3 0x1f0a7bccf790f85)) (q (w 0x3df67bc897509b2 0x2df434586d50e19 0x18141a28f708dab 0x1194384870d1de6) (w 0x179c3198daf11ae 0x175c2a3818d0daa 0x239455d8d071eee 0x1dd43b185ab086e))) (q (q (w 0x3df425c8f6b0ee2 0x1f0c26684db0d16 0x1dfa3b1c9751ef2 0x1d8c3e1868b0b56) (w 0x34947268b7c8ec7 0x3de44ba85cd0ee3 0x32fc2f347758f86 0x1d8e3ba87629c9b)) (q (w 0x2aec3bac50116f9 0x1f0c779c4cd02c6 0x1d8e3b189751ef2 0x1c34013813b0241) (w 0x341c6928def0a8e 0x1f0c3b185ab086e 0x179c7b5c9750ab6 0x2ab43198bd49ee3))))) (q (q (q (q (w 0x1c3409d81210042 0x341c6928f6b0a8e 0x156c3b185ab086e 0x175c7b887c312ea) (w 0x16ae4ba85ab0ab6 0xc9610983250e7d 0x272459d846f1eed 0x25d47798aa48e7f)) (q (w 0x3dda2d5c5ab0f86 0x1a1c3f389c908e6 0x27242438b3a8ec7 0x1f0c3f3873e954b) (w 0x1f0c34589750ab6 0x25d42ad87c30ec6 0x1d8e28b8b7c8e7f 0x1f0c2ad873f02c6))) (q (q (w 0x366a2d5c9750b56 0x22c4b3473f8986 0x259e15180f68f87 0x1c345748ac50db5) (w 0x2b160fe8ea092eb 0x2cee3d8860b0d42 0x1c425eac1cb0f55 0x2d4430586f906ea)) (q (w 0xbba683c67f16c2 0x1d8a098c9850262 0xedc4b347638ab6 0x1c24363853e92cf) (w 0x1b1e3bd8457089a 0x24b2692c48708e9 0x2e9a779cea90ce6 0x3dc63948f6b8e5e)))) (q (q (q (w 0x842a34f798ba2 0x1e0477a4f7d804a 0x238c46388e50c8a 0x1cbc77ac5ab11be) (w 0x23a27bfc72911d2 0x3dfc46d4f819dea 0x3e027bfc7311ef2 0x3dfc73b88db1732)) (q (w 0x1cc439787290ef6 0x2c1430a8d9e9eff 0x1ca43bc85d18ba2 0x176a582cf7f0e5e) (w 0x16543bd8b051596 0x1cfc46e4b059efe 0x237c47188e51142 0x6347bf81ad0356))) (q (q (w 0x238a39fc72f160a 0x367a582c8df111e 0x1dec39f85db0d8e 0x311c6cf46c79efe) (w 0x2b2c2e885da8e7f 0x1b1c47445d18b2a 0x393c55346c78e52 0x1b1c46d4e4f8986)) (q (w 0x2fec3eb46c78e62 0x1c4c3bd8a09136a 0x3a325fdc5ab08ce 0x243c4704f7f87a6) (w 0x16842918b60921f 0x1b1c3948f71091a 0x3e0610681c89ee3 0x22aa5b3cbfb16cd))))))) (q (q (w 0x3e0e48f89130342 0x2d9a034cbfb00d1 0xf9c63c4b678b56 0x3e1625f88e498f3) (w 0x12fc0344f8796ce 0x238c46e83ab11ca 0x1cbc2c088e111be 0x1ca447486c71ee2)) (w 0x1e0c2c08f8680d3 0x1cbc46f88e111c6 0x1f0f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,123160269013145),(6,1139548160853156013),(8,6126015642293651950521924173774888),(9,63),(10,1324083581899038743),(11,2787923933854894409042773961854226654556553242),(21,1990891),(23,106115489988780),(24,472926892631359528),(25,1080987069898670224),(34,73450434765254994173550766),(36,50184401271321309864566001267208716326),(38,1094477526137757831),(51,123158255870139),(52,75869061293852082285576251),(53,15705161803),(54,1094478076094898346),(65,13825335343),(70,133605159772313),(71,100617394946215),(75,999913480378261639),(81,113261375783055),(82,132505044336841),(85,842274297670369430),(86,15100993705),(87,139103322218680),(88,100616522317962),(89,1139514622124392616),(90,9298262528114797510836),(91,5111786262684194522496415139463338),(92,1008923428546789520),(93,132506990485670),(106,12765570287955020832797),(107,75564763632450092364177562),(110,67404366528360639111888943),(120,465519862336850895076083253388),(121,6789226074074460078218),(122,6899911046515666509959),(123,37783101309053563100954672),(124,309514329740854961845161099293),(126,64383048328715367900954771),(133,534854176828936409132123234440),(137,828762948898070675),(139,1126029664986939562),(146,174244844984060354189124319157342471192605),(147,7121285486199533084817),(148,102816686727315),(149,9298249011815740006580),(150,21924821749080447314274887576827101728590176911422),(151,9298028311794096201905),(152,7121280982050149761170),(153,58337054090517623562469515),(154,999920627405652118),(158,103916198338713),(172,3062420740409147867142),(176,12483526811),(177,123709286916303),(180,824256600088961162),(181,7121267441558950232111),(182,1777760),(183,10403111055),(184,103916399558813),(199,85772108693537),(201,8892402627795620307104),(203,702645114417979425),(206,8855504605810728960144),(224,222104838832168),(231,1139544861982597307),(233,75566645218364407764328587),(234,14020088508102268952636),(236,8781442908838773792903),(249,472924145463132199),(252,139104060137653),(256,9298244503267706216593),(270,316947410733078338533331492890),(272,32038452888361113923944458),(273,1837537373954220104),(279,15638102220),(284,4787193422950786419182440184782988),(286,589330187723269991831885168778),(289,8855491110951476633678),(290,1090003613928317097),(292,111229772163807112736407569),(293,12987070839973862440977),(295,1135040162575089844),(315,58337570675922776699854991),(318,1135040159353831593),(332,1842034374364004401),(334,1139548160853393584),(338,139103053717688),(357,1080969475564880016),(358,7160225417969444321410521246695504),(366,828762948898177171),(378,8929061902373466046630),(380,1058442681200550027),(382,9224430485583491883162),(383,7708107968796210687353941775523872),(384,309519165923789313519502458912),(385,869297544030847121),(393,75566091820550744108662930),(398,309520977762821076142776508458),(399,74055561757846763080106128),(400,8929296117044161593495),(402,63143400865227793495171395887746089003),(403,8892402621749917253808),(412,76171219038349433022841004),(415,601704451103867260325932089494),(423,101167351849095),(430,76171182140358783877128334),(432,8855301930079440609313),(446,11585104750433446281258),(447,11585104750433446281242),(448,11585104750433446215706),(449,11585104749883086422042),(453,37783285817036593588322364),(454,139100906021032),(456,1990762),(457,6936818046012461760659),(476,127555094233223),(477,14027399352),(478,75564800543958136387920040),(479,7600761173241754034209),(498,1135012671898730652),(499,516155),(502,596724881446507988909610721312),(505,105565600006207),(506,623994322211679260863409545230),(507,8781474434036232470663),(508,623997346519066714172261015722),(514,11806479192865622130736),(528,4317051581333405794344),(529,400866551425204248),(535,9335178530960275210428),(540,133054799724679),(543,16980517057),(549,1067475718978773158),(552,122059885191352),(558,16980517036),(559,279807093454708262015361998880),(562,131951059410991),(575,21270122678717397780733512707624665114),(576,309519165923789298674753200160),(580,71939277558301698439897233),(581,626471413208890032881357258924),(594,9298262511619103187123),(595,941364485930737802),(599,936862535504150670),(600,1085495067505451184),(612,8781501455634198216843),(615,132505379938511),(618,132506990534857),(619,116562259992721),(624,8302034747196278227089),(633,12987016787981905813536),(634,2064507),(646,139103993315503),(649,122058140213401),(658,869295894763380881),(672,933994),(680,9224444022772263690413),(681,1085491220154384544),(691,1013431976714248337),(696,132503836197032),(699,916112505662629218848885587995),(710,133606435012778),(722,138553499295900),(723,106389641527148872540094481),(725,95),(726,279803768724178326555694850080),(727,302093037066712479041694851134),(728,1558304301116940314),(744,5111763979158876856856117448999069),(748,76473782516628172838543517),(752,61479310125936249069473611737521815592),(771,138554707026089),(772,472917546782523432),(774,132504641470609),(785,139104395919529),(792,1076485117055426698),(804,940873120095352198417707925581),(806,134155989426348),(808,37480832969660159670714408),(810,106114214764689),(818,435805674616520401644369838214),(821,1135037413930442924),(822,5111786262684194531511312586350762),(847,138004884373702),(848,132506722255014),(849,1139540463667871925),(851,9335137996365343957173),(855,9335137997465660883113),(857,9224322399742794809491),(860,7708172398800220013494627190923293),(862,292188912363311110522160169034),(864,126035018231867612016033842),(865,138554707361915),(867,9261360023421536895182),(873,9298244511517399064745),(874,9003029040247195754647),(883,2974049),(884,869297544567718041),(888,1139548160987406514),(895,215512265932854),(906,1139516820946100369),(910,16241868923),(911,83569393803297),(914,1053965470590263392),(924,11437499272096421175318),(925,12416639148),(927,9298244509317772058781),(930,1139513522210095258),(934,134704671662287),(935,132506722107568),(945,123709890928847),(948,73752444854723418277609624),(949,9003105611335123452051),(952,133055739789519),(953,9224218816400804126867),(954,133605160034511),(955,128150859795137595272052798),(966,1139543212648317098),(967,1139516821147631786),(968,139104530268344),(969,15168430249),(970,213308745809960),(971,222652312666118),(972,32644945066126123295170586),(973,224853617901608),(974,3449143),(975,3023169),(976,1008919573410086987),(977,3547451),(978,2596457948433337590067968986439740),(979,1058449279075877039),(980,123709890822267),(981,11437499272096421175334),(982,72846340938945192231551143),(983,3630868268580297488532157522993178),(984,1085491767225467048),(985,76169447916704787734986908),(986,1085491767225417775),(987,10469466139),(988,74054823978158554413744268),(989,1071953480081825831),(990,11142315338119512449038),(991,8191349783005637443719),(992,128655343706227),(993,37783101309046414865981457),(994,316950433269001833483308859424),(995,130568711434366853621465150),(996,174245343525700793161555290896516671832126),(997,3187015),(998,8228094636420488282251),(999,3186983),(1000,3350823),(1001,3186987),(1002,40045528976307736635190875691632001056),(1003,1504261104783188038),(1004,3350827),(1005,3219811),(1006,21269879158566001321336497119823183904),(1008,3481903),(1009,9334890271995076182185),(1010,21269940117222110271070761202089246734),(1011,1071975472530317447),(1012,3318091),(1013,2474746143630839403718395256160282),(1014,3121473),(1015,3547447),(1016,3383611),(1017,6863017558368784269427),(1021,8855491099958440861743),(1022,2744631),(1023,1139516820879220896),(1024,1906744597028558015456429025345550),(1025,5071067922891760202029264258039976),(1030,3547457),(1031,1071971074416189575),(1032,106114483200145),(1033,34156139369260888311283782),(1034,75566793022032467763355787),(1035,224306009833544),(1036,37783285790007848394539040),(1037,32039633624114613744893962),(1038,101167352111257),(1039,309517654397557380915957006361),(1040,3023183),(1042,21270122678717397669908917133366345766),(1043,3481935),(1044,3514703),(1046,4206235996809310306322),(1048,1085498366308491409),(1049,9003002016999626956948),(1050,3416411),(1052,3514715),(1054,8302034751047790600395),(1058,3023201),(1059,436964601032919585575355612521183198969888),(1061,2842959),(1062,1414199006430904349),(1064,75566054949580595162161326),(1065,1139516820946133137),(1066,2974017),(1067,3416427),(1068,3948044635120364806186),(1072,837771247530205330),(1075,1139544862318485724),(1076,72846562326914918312706221),(1077,1085495067438227601),(1079,128150749096656005726191675),(1080,1085473624679514269),(1081,3449203),(1082,1139544311555645623),(1083,133606233538741),(1084,792320313167227029267520159773),(1085,8892402621749313249456),(1086,6494024117452704669832),(1087,1053937981860438171),(1088,75564800543957036540592274),(1090,21270183535852147602715405446500024382),(1091,75566497644411818020651146),(1095,38689980141205272211873854),(1096,2535603292888287698282355087573024),(1097,124524082349806706056069180),(1098,126941933975522966097346622),(1099,9224425995178608017555),(1100,129359785614752224446758974),(1101,21270122678717397669922432330294886417),(1105,864786795631353905),(1106,72846045714492014896480400),(1125,7084252354570109820987),(1126,8929075414271926919334),(1141,105565331505215),(1142,1004405532851937419),(1143,871548477895258300936769241117),(1145,131957100232815),(1146,1080969473349263407),(1148,76171219038350535755800752),(1150,8265118726203019632697),(1153,8892199937223676919961),(1159,123155504037921),(1175,139103858860221),(1178,138554170097787),(1179,9335178533711000240301),(1180,14832836817),(1181,3121515),(1182,783720353071489158),(1183,8670969627573977735313),(1184,11585037196439035723823),(1185,16912957563),(1186,14564294809),(1187,3383599),(1188,124826313791197365041610814),(1189,15637840044),(1190,21270122678717397780733520955706949664),(1191,21270122678717397780733518756146823200),(1192,132506923548859),(1193,131951059804241),(1194,71939757236698009402744971),(1195,13892763790),(1196,71939277598836844201033870),(1197,106114214731921),(1198,309520677302469803284835729470),(1199,71334740879533037279838348),(1200,954876934080757899),(1201,1058448728514674830),(1202,1126003273486254123),(1203,309519165923766788923356061713),(1204,11806425149669892284448),(1205,8855139778499468304443),(1206,129204092354606),(1207,128103306305670),(1208,8892402627797768110256),(1209,874018916774609608481387454478),(1210,619043773083822181927989199000),(1211,240188780772685950386870550557),(1212,91282533294896194345369614),(1213,1094477525801844870),(1214,8892389086209204658342),(1215,8892402629997260824749),(1216,9224435015571264102539),(1217,1126021967130189974),(1218,837771247731761298),(1219,1139548161054187691),(1220,21270122547481245141431124632495456282),(1221,1139543212648366288),(1222,15772074103),(1223,127558516924591),(1224,132506319249583),(1225,15570763929),(1226,1139548160987381938),(1227,851266649557827642),(1228,85772108308513),(1229,3121505),(1230,1085491219751624864),(1231,134156593594569),(1232,96718788228420168709439520),(1233,103914385932352),(1234,3514721),(1235,2535593388461832583465130476830737),(1236,1089973376754573481),(1237,8892344075504450085024),(1238,1099011913835569335),(1239,15033958529),(1240,4543794599349140874029354768793736),(1241,792320314938127972792055226400),(1242,3383643),(1243,2892123),(1244,2842939),(1245,3416379),(1246,1008911882130563130),(1247,138553499058305),(1248,3121499),(1249,134706416558269),(1250,106115154460838),(1251,1139534415280070816),(1252,13960339658),(1253,139103322218696),(1254,9298240007366338158752),(1255,106115288629401),(1256,1071957328440713386),(1257,132505379938449),(1258,106115020226720),(1259,85772310077578),(1260,3547439),(1261,71938207521027039251513483),(1262,869290946961080477),(1263,1139516820342284448),(1264,100617260753046),(1265,3416445),(1266,16376070297),(1267,1094493469056270503),(1268,106114953126063),(1269,114852675792886374056296508),(1270,213310893555784),(1271,16107815023),(1272,84122774159498),(1273,12886392895),(1274,139104530137272),(1275,9224241334399545000109),(1276,9335178507319298637978),(1277,1004406083547447435),(1278,133604757168309),(1279,106692426240241958979502112),(1280,1062978718233223343),(1281,1085473625686343855),(1282,139104530219186),(1283,133606502391978),(1284,3383631),(1285,63143441561285572801942744025963020348),(1286,1139516821147615401),(1287,138554102481008),(1288,1071978771065200782),(1289,139104530268376),(1290,626446022704158281875865084041),(1291,15638200449),(1292,133606837518517),(1293,16912490593),(1294,123708011643033),(1295,1558298802887548957),(1296,123708011634841),(1297,589326561757607511420547760262),(1298,589327468599550683531280171168),(1299,869298644213702831),(1300,15704998011),(1301,139102717927605),(1302,16108044399),(1303,127556637876399),(1304,100617059385486),(1305,15705161839),(1306,138550747488379),(1307,1134992872366907451),(1308,21270122678717397669922435629702316064),(1309,8670987650768647307402),(1310,12886327359),(1311,15638052975),(1312,116560246309013),(1313,8781492448984833335435),(1314,14497095849),(1315,999917878827466899),(1316,122060086124691),(1317,2535603292889062664220176085123152),(1318,1130538209128112274),(1319,871568124268244830591187165278),(1320,9224241334399477915818),(1321,10470252679),(1322,1085498366644265136),(1323,4868367632043137972941084997845134),(1324,3481969),(1325,309520677302469797786337919024),(1326,138553498763357),(1327,9224444022772263788717),(1328,101716973510795),(1329,1080987070167130256),(1330,3383659),(1331,842259452384133254),(1332,7342534367140935344304050072412187),(1333,96718788228417968880746513),(1334,34156139369243293977493518),(1335,3023211),(1336,15771557943),(1337,1126002723596443802),(1338,15975362285431414972430),(1339,1918659564040838266886),(1340,747749033136291575730863915022),(1341,8302034753247350784207),(1342,316936528740341710701602275345),(1343,71939720181062681064751242),(1344,1139516821147566234),(1345,596759038729692485308101558416),(1346,869297544702066861),(1347,1103505066894467201),(1348,123160268374094),(1349,3481963),(1350,128656685785135),(1351,1139548160517701813),(1352,1071960626908471438),(1353,11585073225236054728730),(1354,13355929156954645553199),(1355,21269940117223319196903894327599956000),(1356,1139548159443697773),(1357,316948317316762585062955171887),(1358,16175169712),(1359,1085491220020134095),(1360,9335178535359059861691),(1361,14020088508102268911676),(1362,128657693212879),(1363,13577366650333239574576),(1364,14094557334),(1365,123708951306390),(1366,13893189774),(1367,116562125750471),(1368,139104395854029),(1369,1139543212648243404),(1370,999917878626181267),(1371,12348891225),(1372,8855301946026721869968),(1373,15101272268),(1374,1089993165681844359),(1375,8855301948225745174700),(1376,1135040162575352020),(1377,14496374841),(1378,9298244511517398868135),(1379,118759605280937),(1380,128452869835063674763034666),(1381,132506252378321),(1382,1094477526070509718),(1383,1013431976446238880),(1384,1094477526070542490),(1385,9224241334398806737050),(1386,8818412964777196601498),(1387,106115221528736),(1388,1103505617925578959),(1389,3023163),(1390,8892344075504718643412),(1391,138551351058529),(1392,1967626492090138453476072975892512),(1393,71939277553793147855814795),(1394,16913350779),(1395,1126033512673812693),(1396,16376332457),(1397,8154384215269987958920),(1398,1094498968359362743),(1399,4868293345967603203088656224075916),(1400,932341341542989959),(1401,8302034753246612430993),(1402,2596450522304369832769048317247514),(1403,4612222010010534109213),(1404,37783285790007847991984190),(1405,130855911104678),(1406,123709958013078),(1407,1071953480082833547),(1408,96718677547956825762299933),(1409,72543851211628798608523421),(1410,70729761082539804719726654),(1411,869298093920878737),(1412,13356005721448725102666),(1413,109413823348873),(1414,132507124760752),(1415,8228072111824878878862),(1416,869298094524833945),(1417,1126034609567867050),(1418,133606636503227),(1419,1139544862452711644),(1420,515043509127709532471063355532),(1421,1558314197057093658),(1422,127555631227030),(1423,2596420805395754710868862205214752),(1424,13577312604388730871887),(1425,61057026490673648194666635),(1426,125733008155908336922640446),(1427,137455262777557),(1428,9335151509361906786461),(1429,139100503318617),(1430,21270122678717397780733520955170078752),(1431,16779190494),(1432,5071191717198030884435351578206378),(1433,2596450522304369832750904227741722),(1434,37782510891631169639940128),(1435,21270122678717397669908921531949793302),(1436,122060287918215),(1437,76171219038350535353090222),(1438,123708011675801),(1439,9224466533624850350293),(1440,111225344855148633803726895),(1441,3568530323273273278275974938840425835614437390),(1442,6936818040514165268627),(1443,1067476821644869837),(1444,8744770122914773762248),(1445,73753367394612729305858264),(1446,999917878626377875),(1447,824256049930616982),(1448,130857052078249),(1449,2474746158743814272593145599754265),(1450,1126033512673501365),(1451,133606636609758),(1452,76473782561672416254763189),(1453,1139516820207960209),(1454,2535603292889062664220725840937040),(1455,1071980970021085319),(1456,16376537304),(1457,106115154362518),(1458,139104530301148),(1459,5091419639303114828489170688270368),(1460,174244844984060354189124319169988197335072),(1461,16174743705),(1462,1126033511599759541),(1463,41875144472763757057525538908229812372),(1464,71938687118358557056229520),(1465,73752592536779443454320793),(1466,75566645439072129009696972),(1467,1013431976244936864),(1468,15101296848),(1469,826977195281765158035220733966),(1470,14497235151),(1471,109412288176132714901659690),(1472,28413151295152709897109530),(1473,53174231592875126823705870541974265888),(1474,96718234826095207838384153),(1475,101167352135815),(1476,134154915684535),(1477,76171219038350535755956428),(1478,76473782543654718270963912),(1479,1842040971433844776),(1480,1067475719515660461),(1481,38690238400127002747559965),(1482,133606837780693),(1483,132506252337328),(1484,133606837854421),(1485,1013431975707648145),(1486,4381456074106651208992154276298800),(1487,127557845917879),(1488,16779165921),(1489,101167352119471),(1490,1126034063569346611),(1491,1135039612953796816),(1492,1139540462862344379),(1493,6936696433977169379421),(1494,12282159242),(1495,106113609998385),(1496,126039556175950689111605308),(1497,50180588059457863174494884593957945384),(1498,130870942632534542473691168),(1499,316950433269082898276198866973),(1500,8781650092566125043851),(1501,97021019953573892331372604),(1502,106115288694956),(1503,12953526444),(1504,8781582520977380950155),(1505,103915929870504),(1506,9298253519816232632522),(1507,8781442908838840983698),(1508,134155519590553),(1509,72542670448848202592682128),(1510,1085473625619144864),(1511,111225787599529900205940815),(1512,123709823844512),(1513,16779034831),(1514,11437733490063571353655),(1515,130857051742377),(1516,1094504467595501774),(1517,76171219038350535755694251),(1518,103916265373864),(1519,16779141345),(1520,14496473145),(1521,869295344739156113),(1522,21269940117222110271084279698156814368),(1523,122059884716167),(1524,2596450522304369832751454587535386),(1525,827042477755639694477195034696),(1526,129662016957052695708631120),(1527,139103053611165),(1528,111834013685666696240185394),(1529,1139544310682984601),(1530,1085473625686122641),(1531,96717644530288698296041497),(1532,37782510927659966658904096),(1533,124830852113571814042107983),(1534,68625898512155265987676742228443258954),(1535,1089993170111594694),(1536,16175087817),(1537,66498041350774506225090708),(1538,15973761225),(1539,133606837936329),(1540,1085498367919333552),(1541,134704335896755),(1542,594279229125681134249270952080),(1543,139104530219221),(1544,999917877821104281),(1545,101167352062102),(1546,9335178535359059763357),(1547,8191286724913870004366),(1548,106115557032093),(1549,1090001967412740294),(1550,999917878760849612),(1551,8929174493463661822102),(1552,21270183535851542438757256940415844384),(1553,97021019827457707991564320),(1554,1076488418946121938),(1555,130857051955366),(1556,1094493470600011923),(1557,309517654397566396361548759069),(1558,122060287426695),(1559,75566792792319196128297106),(1560,8892402627796627038377),(1561,124524082079557739037982752),(1562,9224218816400803995787),(1563,1058449279075721355),(1564,134702188167317),(1565,132506252443808),(1566,309520677191730770604596789280),(1567,619040748739955635969806680235),(1568,1058452027854921882),(1569,133055806841033),(1570,133055806898377),(1571,1135039612953829577),(1572,1094477526137757862),(1573,66800715464475091397607563),(1574,85771571437601),(1575,1013428677307007121),(1576,106115490046128),(1577,8228076619823022727334),(1578,63145347830456800377844449368525332506),(1579,309520677191730770604596805674),(1580,8781695138456325701800),(1581,8929061901822569136274),(1582,133606837854417),(1583,138554707157193),(1584,119311240388750),(1585,1777868),(1586,15168299209),(1587,122060287697031),(1588,137455128633566),(1589,106114684551321),(1590,1135040162575392984),(1591,1135040163179372760),(1592,8892389116998885998797),(1593,9335124487215729164461),(1594,106115489857689),(1595,127557845917849),(1596,96718788498638895130804256),(1597,129207515963567),(1598,8597182656225532633238),(1599,114852675792881974466011165),(1600,122060287697049),(1601,106115020071065),(1602,11806479192865622065184),(1603,70126036465887686671409326),(1604,9335178522163108094061),(1605,139103791669429),(1606,139102986395829),(1607,73753441132048326315155638),(1608,75566792796825545340256426),(1609,34155991763780352463994912),(1610,17531343052985563827470346),(1611,130855172120675),(1612,16779034735),(1613,842273746773524627),(1614,9334894775043940892811),(1615,1139544311354507442),(1616,133605159788725),(1617,118760544583763),(1618,72543851211627149206864016),(1619,1139539913106366621),(1620,139103791939797),(1621,127557845835945),(1622,14497013929),(1623,13355929156955920621615),(1624,65288746528717261354746001),(1625,16779059375),(1626,139100905865373),(1627,98967926169768),(1628,1049463522311200918),(1629,131955489423471),(1630,139104194748638),(1631,16980467934),(1632,133605159870645),(1633,12214788211),(1634,132505648242871),(1635,1103483076057931942),(1636,977397129965658290),(1637,16242041033),(1638,1135039612953764041),(1639,9335178535360200933549),(1640,262729227853262124092080657297794138865696),(1641,9224466514930870706330),(1642,1139529465464283305),(1643,53199119357155448965939336),(1644,16241836151),(1645,869297544769175725),(1646,16309379273),(1647,16376332489),(1648,1049460773062238358),(1649,15571108047),(1650,9039854957905986379926),(1651,118761551495349),(1652,932325396946477190),(1653,113809252556943),(1654,139104664256712),(1655,8892389112049942503569),(1656,9261351016770158649495),(1657,71939277558301698507194507),(1658,122060287901903),(1659,9224218816399394660499),(1660,162181455118376),(1661,139104396075184),(1662,133055404171465),(1663,1085468127255675049),(1664,1139516821281800360),(1665,139101174472872),(1666,1008927826257715356),(1667,72846119532997354880155800),(1668,106115490046112),(1669,121510599155912),(1670,9334921798840191492241),(1671,100615448510598),(1672,1094496769738727571),(1673,16174932173),(1674,16175014095),(1675,8670969628123868012742),(1676,851282596369686674),(1677,1094477525197996179),(1678,121510196502728),(1679,21269940102364714696087817548676325408),(1680,16175087823),(1681,133055471313042),(1682,128657693196491),(1683,13892804755),(1684,1098997068616491159),(1685,134702188298408),(1686,14496899225),(1687,139104530317534),(1688,623994324130717185555184304282),(1689,1013431426086076573),(1690,9298248990374994862260),(1691,12322934001327489499150),(1692,75566829690313690879967366),(1693,1013431975909359776),(1694,9298249011815740006550),(1695,132504104665261),(1696,1139516820946223264),(1697,106115489956000),(1698,139102717935797),(1699,1139548159443697845),(1700,139104396091609),(1701,134705007132872),(1702,9335178535360133923025),(1703,139103322218713),(1704,1139534415682732192),(1705,139103859122397),(1706,2974031),(1707,139104395919573),(1708,66498926925102680015872140),(1709,72846562326917117336223944),(1710,819746951604134034),(1711,139104530170044),(1712,123709622460623),(1713,127557845917865),(1714,133606435135689),(1715,76473782561672416254722225),(1716,76171255855267591287668896),(1717,12483518599),(1718,2596440616365724295145075712983069),(1719,869298644482097320),(1720,15772401851),(1721,1135041812513890484),(1722,9298249011817350627508),(1723,133606435176655),(1724,2292184664665857762898551278665745),(1725,9298212957725321977899),(1726,106114953126033),(1727,127556033904821),(1728,21270041529271035740309942820357275677),(1729,8892402606354539577513),(1730,1013431975908999325),(1731,16779165903),(1732,16779141327),(1733,1139543212782420168),(1734,14497218767),(1735,116009685147786),(1736,999917878424813703),(1737,66498483964537087903039633),(1738,1085497268340654256),(1739,4827792908710577778856812633768074),(1740,76473413397076021429518480),(1741,309519165923712737481087778833),(1742,139102718173368),(1743,123709890822301),(1744,1126002723327918234),(1745,134155519664281),(1746,1126033512673779925),(1747,8781442908838572466311),(1748,9224430486133851676826),(1749,8892380107049778143374),(1750,8892402596458196713614),(1751,71939277553795349765021835),(1752,1139548159443640499),(1753,1085496718383653081),(1754,133056477839526),(1755,1071984269831037097),(1756,589330189051575192122328989834),(1757,2596450515956918974972488166490144),(1758,75566497671438364191400110),(1759,869291496448458905),(1760,1053939631262097546),(1761,1080963428250927248),(1762,1094478076094660755),(1763,869295345544462493),(1764,8117414157133615882380),(1765,133605830910133),(1766,96768768688297),(1767,1126003273486385299),(1768,8634085101539662078048),(1769,8634085135073625366571),(1770,1523835),(1771,1103514961828012178),(1772,999917877820973194),(1773,1071952929991278631),(1774,8265082710607321956496),(1775,9298023808193931911324),(1776,8892389116998885843127),(1777,98416425255046),(1778,75566829861463123251609746),(1779,101167352111254),(1780,8892402627794479456427),(1781,8781668101465398689926),(1782,8892402629995650211985),(1783,15168299174),(1784,1139516820946280621),(1785,1017927327454445702),(1786,8929273592448888242343),(1787,76473782561663618685304988),(1788,9298248990374592127145),(1789,129207516127419),(1790,139103993315535),(1791,75566645439072127398830253),(1792,130857454657702),(1793,128108004450454),(1794,9002983989405837172888),(1795,123158188392481),(1796,842273747645841542),(1797,122060287893654),(1798,130857051480199),(1799,1139548160517415093),(1800,137455128527055),(1801,132507124908198),(1802,50183184628838729895669905538003894319),(1803,68010268703105896915665053),(1804,1130528314731618442),(1805,9335178522163913654445),(1806,1139534415615615175),(1807,123155772473377),(1808,309520677302411235046854090784),(1809,138004280074406),(1810,8929061902373466005673),(1811,1013431976714666144),(1812,79170139185167),(1813,113259361722383),(1814,1139534415615631505),(1815,111225898279992691517685777),(1816,1085473625149415592),(1817,132504104632497),(1818,111225787599531549741875280),(1819,562188013477768239288329274200847385075738),(1820,105563586043937),(1821,1080994218401956011),(1822,1058442130840731787),(1823,96768768688270),(1824,75566645434536639987835019),(1825,76171182126832593577050159),(1826,56826413423925238221193362),(1827,75566645222872955261149354),(1828,75566645222872955261149357),(1829,619041957665775251698425913512),(1830,139104463118558),(1831,20771479618803674029681954077615988750),(1832,8228094636420488208523),(1833,106115557187752),(1834,623997344747949569275357003930),(1835,1085464278964977830),(1836,76171219038350535755694252),(1837,75868876682280212182196390),(1838,1126002723126616218),(1839,1094505567106941094),(1840,1126002723596443818),(1841,1071958427885191337),(1842,626473226671194738295756398762),(1843,1080977169931051089),(1844,106115154436265),(1845,4908920071245364166720487459053748),(1846,39881627076877574323610770959315894412),(1847,6493907013966452818001),(1848,16309420143),(1849,124258706989203),(1850,1139516820879220912),(1851,76170628670472686065156252),(1852,71939720181063231424790694),(1853,139104530301116),(1854,56826413423925238221193367),(1855,869295894897696928),(1856,34156102444237646553415709),(1857,138553297805468),(1858,16309141615),(1859,16174784685),(1860,106114684625056),(1861,128651249983597),(1862,106115490029728),(1863,106115422920864),(1864,869297543963803808),(1865,76473782561672416254722220),(1866,1085473625619226797),(1867,1826912),(1868,8191327261707488919698),(1869,71937986160098704962502801),(1870,96217066512527),(1871,1085491219280551951),(1872,9298244511517398925481),(1873,594273483849836915423764144170),(1874,123709286916241),(1875,1071953480082710663),(1876,131955220668523),(1877,130304208887976),(1878,1085466478122492072),(1879,132503232192687),(1880,138554572284001),(1881,8855491099955487432747),(1882,106115288629416),(1883,1049431081818857606),(1884,111225898279992691584794671),(1885,842272098110234792),(1886,8781704123665549222057),(1887,1085466478122467473),(1888,132503232192657),(1889,65289410570967669760229521),(1890,1139516821147680944),(1891,1982587),(1892,869298093518282912),(1893,8228117154419229171866),(1894,16175169744),(1895,1925234),(1896,869297544769233071),(1897,105563317608481),(1898,16779034799),(1899,106115422724249),(1900,139104194642107),(1901,7527100332376132321416),(1902,747773816337170778944841269286),(1903,8302034753247417852064),(1904,68009899714159784504950952),(1905,65288783476248604570755208),(1906,73146875099735434166681735),(1907,7084387477404552478753),(1908,76471457997153916479946886),(1909,7600761199081552486428),(1910,8670969628123867521163),(1911,130855172645030),(1912,8228243255208392794269),(1913,1080992567254704207),(1914,8855491110953557139515),(1915,114912791191690),(1916,9298262516566905512115),(1917,16175005880),(1918,16376537272),(1919,132503836229813),(1920,101167352135855),(1921,13614206068893428342816),(1922,55616380669045303061651592),(1923,1080987064529297504),(1924,1126034063570411698),(1925,101167352135833),(1926,8781442908837834277003),(1927,123708011454480),(1928,106113677393936),(1929,869283246352506959),(1930,13577938674014824964175),(1931,102816619479187),(1932,8781438404139701903502),(1933,8781492448434943303822),(1934,56825306493165181198278796),(1935,8265069165717538734161),(1936,932341339932188806),(1937,113811198722191),(1938,134155519664311),(1939,869295345544585366),(1940,72846562340433964538658987),(1941,130857656131771),(1942,7084391982655930638369),(1943,16174620825),(1944,106113677795356),(1945,9335119977016817238189),(1946,123709890961565),(1947,1013416031648415889),(1948,62871558931738411075223692),(1949,842273747646120104),(1950,869297544769167533),(1951,1135041812513841332),(1952,20273120539860895765709081796495663136),(1953,842259452384067718),(1954,869298094524981417),(1955,106115489980585),(1956,9224286370945775779996),(1957,139102717911193),(1958,102814874558598),(1959,72846562281876172924600518),(1960,134154915578028),(1961,16242262139),(1962,71939646574234220350521511),(1963,139103859089565),(1964,70730388542092227409985708),(1965,131955220668463),(1966,1126033512673271955),(1967,13577853045690065494095),(1968,7600923328665922953231),(1969,1558374127755821082),(1970,16912228445),(1971,8892389111500119351435),(1972,76171551102257462081462476),(1973,9298289550262921830608),(1974,70729798237272470224715911),(1975,71937986182618902122774670),(1976,9261360032217629917390),(1977,133056008151241),(1978,76171255940832136789590160),(1979,118761148465286),(1980,9261360032217898393761),(1981,911162558709727166457323200559),(1982,122060287369351),(1983,106115020095645),(1984,128105521250476),(1985,8265069192107898028065),(1986,131947905556559),(1987,5091486521919476284861412138786848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a645d7cbaf1545 0x3e2632288631106 0x63447284bf17f6 0x3bcc47088e30f06) (w 0x1cbc2c08f8711be 0x1b1c7b8806911d2 0x100448240698e52 0x220c7c48aa71546)) (q (w 0x2d9c5fd818d10c6 0x19dc7b8890d097e 0x241c48589110f06 0x160436380691212) (w 0x1a6398872f0e52 0x1a2363c9b50b61 0x1edc5c0416d82da 0x2e025b3c5ab08ce))) (q (q (w 0x119c2d581550762 0x16c41bd8aa297f7 0x2a2c41c88830c52 0xf9c43788991292) (w 0xdee2d586450f02 0x21be48b819f1181 0x23725f6cbed1115 0x16fc424880d190a)) (q (w 0x158c7694f718b56 0x152c1458adf1ee2 0x160419388e90e52 0x16e42d0848d0ef2) (w 0x1ca40b680690a3a 0x12fc5f68aa2864f 0x23742d583ab11ca 0xc9c46f88e911c6)))) (q (q (q (w 0x1cbc394858115be 0xc9e0b680690a96 0x3daa56fc08b1001 0x5b42dc85a1091a) (w 0x2fb6034851d0e52 0x26d42338a690b61 0x19145518a6994ca 0x278c41f871311ca)) (q (w 0x16042a585bf1082 0x3dae77988e30b56 0x278c5d7cbaf154d 0x16f4421884114b2) (w 0x16ac0c688e5097e 0x152c2c08f6b11c6 0x2fb475888df11d2 0x1cbc394816d064e))) (q (q (w 0x1a639888db00d2 0x16ac1f387af002d 0x124c57385a8802f 0x1dfa0b6cbd90bca) (w 0x86c5b343278d06 0x2e645658ba68f5f 0x2fb6034816d16cf 0xeac3c28a7d1141)) (q (w 0x23a447188dd0436 0x6340d681ab11be 0x2b2c34185db11ae 0x17462ca85b30ba2) (w 0x2fb42e88c071b3d 0x109421385a08ba3 0x22c4b985c097db 0x2d824b9c5ab0982))))) (q (q (q (q (w 0xb047444c078dde 0x244c33b89169ed7 0x12345ca85a09ee3 0x3e262e88f87974e) (w 0x2f642f284931ed1 0x185c32b81c89ed3 0x3e2e33e86ad0d56 0x3e2243dc48d10f5)) (q (w 0x17462e880691ed2 0x7227c4c9d50391 0x185c6554f7f9efe 0x244c1d58a0a9f1b) (w 0xdee233837a9417 0x24823d2c5ab0f49 0x1f5a754cea91de6 0x14fc5048ef3885a))) (q (q (w 0x1e9455184f91106 0x55400b4f8f897e 0xdec47240178762 0x3e4628282ee86f7) (w 0x1c227c9c6890efd 0x3e562ca8599045e 0x278c505837b11c5 0xf9c2c08ea9164a)) (q (w 0x16ac2e883771286 0x5b46cf8f6886f7 0x1a41bd8a0b99ba 0x234c7598bfa86f7) (w 0x235a5fdc377125a 0x5b477a4f979daa 0x321a77ac5d100d2 0x1b2c38885fb0d1a)))) (q (q (q (w 0x367c60e8611086a 0x16542cc8f999f2a 0xc277ac5b31dea 0x2a9c2de8bcf03ee) (w 0x29a425f883f10c6 0x246448b89150c8a 0xeac1d683af1226 0x3e3c47240318b56)) (q (w 0x2f3c2168c9683ef 0x299452c87d70c4a 0x12fc44188891412 0x22262338aa30c8a) (w 0x238c0fb877d11ca 0x3da401888e111be 0x250c03485811dea 0xdec3b685d106ee))) (q (q (w 0x7de07288608063 0x16c21bdc3651e15 0x2462430caa31382 0xc44e0c7810f0a) (w 0x1b2c64340318ba2 0x176c30884350776 0x6b46cf8f95183a 0x390a60ec5950b32)) (q (w 0x17ac36c4c878352 0x321c46b4c978e12 0x3d7a643c3771daa 0x238c3228a9514de) (w 0x237c537c8e511c2 0x31dc58c4f958e12 0x390c0e48a6f0572 0x125446f8a6f86ee)))))) (q (q (q (q (q (w 0x148c37785a1091a 0x3b5446b8c871f2a 0x2fb42d28a4500d2 0x1ae0358578990f) (w 0x170427c883f136a 0x23847538e670a8a 0x2bfc143890f0142 0x17ac2f682a71022)) (q (w 0xdc464788d70392 0x1c343848f9506d2 0x1df452283771712 0x3a2c4724c8f8b56) (w 0x21044f1873d1c87 0x6a44708e670b82 0x235a745c5ab031a 0x3a2c0e489dd14de))) (q (q (w 0x1684246849511be 0x323c37185230dde 0x16945f68f69190e 0x1a42c08a451dea) (w 0xc42e883771286 0x1b6c1b48f9094df 0x2fb65c4870d0db2 0x3a22643c1ad1b09)) (q (w 0x3072563c36f158e 0x2fea60ec5b31daa 0x3b5446b8c1d02da 0x248c01880690b02) (w 0x1e0c3c089290b66 0x14fa018c5d114de 0x16cc59f45d1992e 0xc601888e894df)))) (q (q (q (w 0xc259fc5ab17f9 0x37444944bfb8ab6 0x2fde1a28bf697fb 0x2a5260ec2ad1d11) (w 0x12345d34c8f8c8a 0x299464788e29ba3 0x239425f85bd107e 0x16ac3c18ed511ae)) (q (w 0x152c2c088df1ba2 0x1a4470851d0b42 0x23926e8c03117f6 0x3da46e84e8b8b5e) (w 0x39fa5fdc06917f6 0x119c5844dd186da 0x3a9e47288e31cff 0x238c7218a691111))) (q (q (w 0x239425f85bd107e 0x250c4708ea90efa 0x235a534c5ab06ee 0x29a446f4ef59bce) (w 0x16042a58939174e 0x29a60188bfb0b8a 0x2e9c53487831e0d 0xc45fd85c51272)) (q (w 0x1a45fd85c51ed2 0x176a018c8e90062 0x6c42ed45c589ce 0x21bc4934a6989ce) (w 0x2fee71c88e090df 0x3da648f8677124d 0x5127c8c2bd1141 0x168a7cac0fb022a))))) (q (q (q (q (w 0x2f642f28493181e 0x34162128d0497b3 0x101a7c2cf8511bd 0x182c4948bfb0f12) (w 0x5541d48e37100a 0x1bac1f38915119e 0x38de2d583771452 0x354e3758d530e11)) (q (w 0x3a064718e8111c9 0x38dc30588df118e 0x1bac38489f5068a 0x1a40188d530b02) (w 0x3d5c0188d5317f6 0x38de01886eb0e12 0x24a43c48f1f17c9 0x1e2c48c4f9b922a))) (q (q (w 0x32fc71b4f9d8f0e 0x7dc64f4f9f8062 0x325c2a24c9f8a72 0x3d5c2d98bd8992f) (w 0x1bac3848f9f1c6e 0x86c42c4e378062 0x151c0138dea9eaf 0x1a142f28435184e)) (q (w 0x17160da85c49f3f 0x3e860c68b07121d 0x3e8e39387b706fd 0x15127d2c1a9160d) (w 0x10ac28b853f193e 0x39ec24986110bd6 0x1c245748bed1a06 0x1a471b86eb13ea)))) (q (q (q (w 0x244a5f6c03106ee 0x25ac48c43bf877e 0x1b742958ed492d7 0x1e8c46b837f05a2) (w 0x16c45c0883b0436 0x249c46787a102aa 0x28a4375855b123e 0x3b3241dc5ab06ee)) (q (w 0x14742d18493091a 0xd825c0cbed0ab6 0x16fc2de83bf097e 0x15ea1b0c5ab1f3a) (w 0x1e8c3db8fa3174a 0x16ac41f89b51092 0x152c5c08361077f 0x20ec1bb8a290ac6))) (q (q (w 0x1bac28e8df70746 0x1a40188bed0ab6 0x184c32643618b02 0x2d641ec883b8392) (w 0x14746fb8361087e 0x2fb42ad80310dd6 0x184c3c8436180d2 0xd825d2c36f1703)) (q (w 0x2fb42af803117de 0xc42ad8bd886c3 0x157c5f7836117da 0x231a018c03117da) (w 0x64646e88b70322 0x238a1b0c3f11365 0x16ac03549b388ce 0x2d9e5b385a480d7))))))) (q (q (q (q (q (q (w 0x2b7a4b3c4c312cd 0x246445484670986 0x2b7e2d588f5122e 0x22bc49682490e11) (w 0x15e43a084670dc6 0x20244da89e314b2 0xedc2048805100e 0x2ec440342498b56)) (q (w 0xedc27c84090ba2 0x119c72742498492 0x16ac46888d3113e 0x227c12488dc913f) (w 0x3aa447a8e2b11be 0x2402124c8e91382 0xd8458088c3069a 0x1b8c2e8489f876e))) (q (q (w 0x278c035874109f2 0x227c4028807136a 0x270446e88c7076e 0x964036489f91d2) (w 0x72402c805f15d6 0x319c72a804102be 0x32b465082e91a22 0x236c12481b1113e)) (q (w 0x160476a88d7147a 0x2b942d98e830062 0x29bc2d4818d16ce 0x10603485a50ab6) (w 0x29ba124c7ed06c1 0x84c68d45a98ab6 0x13e40a78ea31d32 0x16ac009806b0b62)))) (q (q (q (w 0x209c789849e8fdb 0x3aa423387ed106e 0x238c2d58e2b11ca 0xd7c02247ed91be) (w 0x235c57288db0fda 0x6d42ad85b31daa 0x16a473b80410366 0xc4034858116ce)) (q (w 0x5b42d2855b0b66 0x119c4b9404180d2 0x5b65a68e98808b 0x34e22d4c67f1d41) (w 0x46461647ed986a 0x11c0448158904f 0x26d424f85790b62 0x13042e0883f1412))) (q (q (w 0x11e2d584670cee 0x369a044c8e31142 0x114454415983ce 0x1165468913122e) (w 0x1cfc5d389391f0d 0x25ec443473f8082 0x7a408f8acc913f 0x334c02f8f429153)) (q (w 0x22447048d180da 0x1fb24e0c90f12e7 0x24b23f6cc351e86 0x156c7cc4a3d897e) (w 0x29be2d985950b32 0x218c2798401154d 0x12fc42d8a65134a 0x12c363886295d7))))) (q (q (q (q (w 0x1f6414c821f154e 0x2c2431485e3109e 0x12fc1da83b315d6 0x242423388890c8a) (w 0x242c4888905121a 0x1a341338ea9120e 0x39fc49d8aa2843f 0xece49589271252)) (q (w 0x1b1e1b980390299 0xed414f84691929 0x101c2058b090c4e 0x203453289e305fe) (w 0x16fc424883f1082 0x22f41f7819f069a 0x2484121892311f6 0x3aa448f89251226))) (q (q (w 0xa2217fc5ab137e 0x180401086131d76 0x1a3421e81e70a8a 0x8c4077800887df) (w 0x18043668e630a7a 0x76c3098ae90e22 0x5dc0be83cd0392 0x1a344fe83ef0fda)) (q (w 0x2484121862687df 0x13ca234cea9124a 0x2164493892d10de 0xdac545883f08d2) (w 0x15ec0e48837136a 0xe640a78213044a 0x5c42d585df0736 0x1b5c3658ae90e1a)))) (q (q (q (w 0x29bc2c083ef09f2 0x245447e8f9a87df 0xaa41458e070112 0x184c0e4822504ca) (w 0x1fb40f383b90c0a 0x189e4f98ea902ce 0x1f6634681db1ddd 0x894036862705fd)) (q (w 0x27f43ec81c9079a 0x14ac2988493092a 0xfbc2a5856318c6 0x99c4df85df1daa) (w 0x16043588a6f043e 0x10f40f3860285ff 0x1a345eb43ef8d1a 0x1fb41e681c90c4f))) (q (q (w 0x87c17f8dcb07de 0x2b9401886b10b02 0x1a40208a6f0e7e 0x12fc57580f6843f) (w 0x242446b8e7f052a 0x242c4888905121a 0x8ec1cf42ff920e 0x34b474c800702b6)) (q (w 0x299c0c0484f8392 0xdd409d8139022a 0x168424a884f0386 0x174438885230d9a) (w 0x2ce429f88d10bd6 0x177c17f89fd0a86 0x1a40208a6f043e 0x213e2c080310e7e)))))) (q (q (q (q (q (w 0x22f40cf8c231709 0x247c489892311f6 0x21544b4493b8b56 0x245449488fd1cfe) (w 0x230242ac92b124e 0x245c47f892d170a 0x203453288c196fe 0x21542df8849107e)) (q (w 0xe740788213031a 0x177c4df800902ba 0x3712533c5ab0a96 0x28f2575ca6702b6) (w 0x16ac25184a108ce 0x2c26721845e947b 0x234446b8aeb1275 0x29bc4df8ea90b02))) (q (q (w 0x12542b1854b13fa 0x22442a4aeb98c6 0x16040b980cb1c0e 0x23a25a6c9bf02ce) (w 0x20fc5b3ca651d4e 0x3c40c688550b7e 0x6c46b893b169a 0x10f44548be70a92)) (q (w 0x24e424a8aeb000a 0x213c2a5856318c6 0xbfc4df8ae513fa 0x104537821f0bbe) (w 0x1604018873f00d2 0x29842a3484f8b56 0x2ba438685eb0392 0x216447148558e12)))) (q (q (q (w 0x152c2b1893b15d7 0x235c109822b10aa 0x23447a68009073e 0x381c4b948558bbe) (w 0x16040b989738196 0x71c1ba4b4d82ce 0x8ec5d8cae90e1a 0x6c46f8b4d073e)) (q (w 0x26fc6168f7d0232 0x21bc2df423b8006 0x24aa437c5ab124e 0x3b4c2df4bd797fa) (w 0x21bc233862517ae 0x20dc4da8a8b107e 0x16ac4df814f0af6 0xe7c1098aea8af7))) (q (q (w 0x152c2b1893b0af6 0x215445488d70476 0x1b2c2d0848d092a 0x13e428285170dae) (w 0x26fc7548ae5109e 0x29bc10f85df05fe 0xc439f80690082 0x152c49d423b8b02)) (q (w 0x1b3402a8c9714ce 0x2409082e30dae 0x3d346e2839b073a 0x15ee4df8ea911a2) (w 0x3bc4246849512e5 0x1c3429186cd0b42 0x9c300861306ea 0x27f42a2801b0042))))) (q (q (q (q (w 0x10f43be89bf02ce 0x177c17f88a911be 0x1604572800b0062 0x1b2c5d88f588c4b) (w 0x22a400586250dae 0x160401885df05fe 0xe7410988c08c4b 0x26d45328f63029e)) (q (w 0x16fc424883f101a 0x152c49d88e11da6 0x235c2bd88a90c4a 0x3aa4572823b0016) (w 0x87c2ef82ff137e 0x1cfc034804114de 0x8ee2d585810062 0x3a640b68007110d))) (q (q (w 0x123406980888af7 0x148c55f820b0b42 0xc47698ae90e22 0x177c1d989bf15ca) (w 0x184c0b38d2d0b02 0x77c19d462591be 0x24c239dc2e90e76 0x84c3718b7f1842)) (q (w 0x20fc53283a10dba 0x28f2427c5ab0b7e 0x1942a48085085a 0xbb44bd83850242) (w 0x20fc50483a3109e 0x24b242ac5ab0b7e 0x36ec233891706c2 0x2124406885509f2)))) (q (q (q (w 0x177c7548ed30b7e 0x24ca42ac5ab0746 0x1c2a437c91d06c2 0x213c30086cd03fe) (w 0x1df429585311da6 0x158c49d83b310aa 0x349457286250a96 0x5dc1d189bf1d52)) (q (w 0x235c309817b02fe 0xf341e481c90e76 0x29bc2ef82ff0476 0xc439f80690082) (w 0x222312c21f0b02 0x2f9c49c8aef1c0e 0x221c1d986d71672 0x784300877d11be))) (q (q (w 0x184c3128003087a 0x5fc1e6817b0392 0x8ec1d181770792 0xc42c085df05fe) (w 0x26fc39f8ae502ce 0x87c034804114de 0x2c2b18b3e82ff 0x2a9c22f88631dce)) (q (w 0x119c14a84bf0c8a 0x2414486890911ae 0x8ee483890b1222 0x2342124c2491545) (w 0x1b3c4ba42ff9152 0x34b4312ce990767 0xe744bd822b0392 0x372c7a68dc50736)))))))) (q (q (q (q (q (q (q (w 0x215614a8c92909f 0x1604537884f0475 0x2d341d9839a909f 0x30b47be81190036) (w 0x12344df884f1672 0x29bc11d88df092a 0x29bc11d82ff0b02 0x27fc022401b8b02)) (q (w 0x15ea022c5ab0b82 0x92427c8e070d8e 0x245449481c90f4a 0x235c4df892b124e) (w 0x22bc7c788b28493 0x16c53e8aef1162 0x1b1c05142ff8426 0x1c1d080650c4a))) (q (q (w 0x2b7c70382fe8767 0xecc109805b15de 0x26fc124889f0392 0xe8c47588d71b96) (w 0x32b40e44249879a 0xf346e5824905ff 0x376430985fe8493 0x924001843d0392)) (q (w 0x5dc0be83cd02f6 0x125424688df0036 0x1604537823b1b96 0x5de47681c88037) (w 0x221a0bdcf4d113d 0x742a286cf169a 0x180c46f8975004e 0x26fc21e88a91c1a)))) (q (q (q (w 0x5dc0bd85810476 0x6c3be800b0f26 0x8ec6e58495091a 0x2eca00dc58114de) (w 0xd8417d824d0646 0x7614a85ad08be 0x742ff8ef3122d 0x239425f8edd0396)) (q (w 0x20fc40689d91412 0x238474585bf1092 0x6340e481ed0c26 0xe7407882130456) (w 0x3aa40bd8f4d000e 0x23ac46b893b1b96 0x16ac2b188d10a96 0x26dc7b1401d937e))) (q (q (w 0x53c4708ed30b7e 0x17fa0bdc5ab0a96 0x3b720bec1cb1e2a 0x2964472817d12ca) (w 0x16fc424884313b2 0x5ec078818d11c2 0x22a447588d71276 0x160400e8005087a)) (q (w 0x125453789bf1d52 0x16ac2b1854b1b96 0xd845518916803b 0x20344f1886f11ca) (w 0x3b4c2df88491082 0x152c4df88d711c2 0x741d185ab0ac6 0x2b9c2d0823b0036))))) (q (q (q (q (w 0x1604537821f02fe 0x2b94020803100d2 0x270200dc73f1a4a 0x760b385810352) (w 0x3ac46be890f0111 0x7420c841706d2 0x160446f88e11d62 0x236c76b83c502ce)) (q (w 0x104018801b14de 0x2200dc73f15ca 0xd342d6401d8462 0x3c1c4954041833e) (w 0x2ba43b440899d62 0x5ee28b852313fa 0x6e00d80691415 0x337a0becd4f1aa5))) (q (q (w 0xc446d417f98c6 0x10ac6b28f9e8063 0x303c2d985971daa 0x6c03485e517b2) (w 0x231c0ca88a0833f 0xf1c440878e832b 0x8ee2d58af4843f 0x5ea124c0691da9)) (q (w 0x399c022417b8a3a 0x238447a8f9d032e 0x1e4455f820b01a6 0x1160dd88d70c26) (w 0x123424a8ecd071a 0x168c1d18751079e 0xc42c0817b1bee 0x1a400d817d0dd6)))) (q (q (q (w 0x2cc6fb41978492 0x2ba41b585d10a2e 0x5f40cb856313ea 0x6c375803100d2) (w 0x14c43ec804482fb 0x12540e48ecd15d2 0x1d441e583cf091a 0x5ec6fb85a30746)) (q (w 0x16cc37580690b02 0x39ec12e8e46808b 0x2ba40e483cf044a 0x1142b18f4b0016) (w 0x1a40be877d0b66 0x27cc00d86eb0062 0x4847014045833e 0x5ee2d989cb14a6))) (q (q (w 0x145c64b8a530241 0x2a046e7817b1bee 0x2ba41b483711d56 0x124c63189f50e12) (w 0x1a402283c7039e 0x11600d86eb0062 0x2fbc375859f02fd 0x1b2022c01b008a)) (q (w 0x7220bdccd300be 0x5ec1e583cf0e76 0x26b428288a90012 0x6c02280310dd6) (w 0x19dc498401b80d2 0x3cd46224031924a 0x5a41a140459b3e 0x5f62d585c280d3)))))) (q (q (q (q (q (w 0x15f20bfc5ab0b7d 0x16ac2bc41978b56 0x73e2d585c0833f 0x15fa124c5ab0b79) (w 0x16ac24f43b38b56 0x12862d584a0893f 0x128a24ec5ab0939 0x16ac4a644a38b56)) (q (w 0x15ee2d58ae08af3 0x2cda2bec5ab0b4d 0x16ac4a4457f8b56 0x16b62d58bb68b4f) (w 0x22522dec5ab0f8d 0x16ac59245bf8b56 0x170e2d588988b83 0x1af22e8c5ab0eed))) (q (q (w 0x16ac5f546258b56 0x1b1e2d58b328d7b 0x2e4a35cc5ab0d71 0x16ac1f6473b8b56) (w 0x1cfe2d58c2a87db 0x35e23a8c5ab0fa9 0x16ac61e47698b56 0x1f1e2d5894e8eef)) (q (w 0x3523eac5ab18ad 0x16ac4ae40d58b56 0x21be2d58cd0909f 0x3602440c5ab16a5) (w 0x16ac4bb48878b56 0x22662d58b2c912b 0x200244fc5ab149d 0x16ac44248018b56)))) (q (q (q (w 0x23062d589a6910b 0x2a6a468c5ab18a9 0x16ac52d48eb8b56 0x24ee2d58e209267) (w 0x35b24a4c5ab1471 0x16ac423494d8b56 0x20962d58824908f 0x11fa07cc5ab01f1)) (q (w 0x16ac5f4447f8b56 0x3762d580dc929f 0x8724aec5ab1e81 0x16ac0b5421d8b56) (w 0x1f262d587c882d7 0x23ba4b2c5ab16f5 0x16ac09648ef8b56 0x25ce2d58d1e825b))) (q (q (w 0x1f1244dc5ab1135 0x16ac5b447c58b56 0x4962d5812492eb 0x3bf4305865f0169) (w 0x398419e40b5953a 0x16ae3bd81c91e76 0x16ac0eb8e630681 0x841fb45ab8efa)) (q (w 0x1df426487cc87ef 0x1f3641c85c28993 0x214045828511ad 0x269e30b8d6292ef) (w 0x2a724e0c36919cd 0x35d44d349f38cae 0x10fc0e2861706de 0x27fe6c58b64934f))))) (q (q (q (q (w 0x1b7a505c2df0391 0x2b2c5bc46df9992 0x64c381841a9473 0x23722e5c2bb0b96) (w 0x28e251ec8e90f0a 0x2ba251cc8e71732 0x18544e54a4f8dda 0x296e375855b0e12)) (q (w 0x299e51c8f7911cd 0x299c537c99d0035 0x1dfa533c8e71472 0x239c5338a6f0b8e) (w 0x1ebc46d4a399472 0x28e23d7c8df11c6 0x3a6251cc55b0cfe 0xa140f380a1000e))) (q (q (w 0x3aac28c85cb1cae 0x27045b08c770392 0x123c4b884eb1576 0x181c54e8b970d5a) (w 0x3522e5c43f0c16 0x1ac42e540d59372 0x119c47f45cb9472 0x27cc2f387b091ff)) (q (w 0x172c51c86b10386 0xd7c6728b888b97 0x72420985ca9373 0x33145b087110622) (w 0x1ac44d3867f0c16 0x32422e5c55b1472 0x3b1439683c706d2 0x1a6412686089383)))) (q (q (q (w 0x318c7bb424d8d36 0x2ab44e484d10126 0x29be0108abc94cf 0x2a6e2db8f7d1eed) (w 0x1d9c3af83b70e81 0x2b7e3968e64957b 0x2d8477d83111e7d 0x2b9e037818295c3)) (q (w 0x2bae2a6854f102d 0x175a577c31106e9 0x86c4004af58ab6 0x2b147114b2588ce) (w 0x2b16305867f0e66 0x58a26fc4df1561 0x2e8c46b4ab18ec6 0x2cce1a2828b165b))) (q (q (w 0xa5e14582971659 0x10241b08b33080d 0xd64663870c9667 0x201450484a0966f) (w 0x2cfe2f386029673 0x6ea523c11d148d 0x20b2066c0cd00f2 0x120c34c482d8a12)) (q (w 0x131441f8863039e 0x16dc08f8d908907 0x12ec2c281ce898b 0x150c1858f3e969b) (w 0xd7c5d14b53867a 0x22525bdc2b516d3 0x14d438848958b12 0x211e423840a9727))))))) (q (q (q (q (q (q (w 0x3bf25cbc6831b59 0x9b25d8c359198e 0x19fc5864bb783e2 0x2f6625c828b161b) (w 0x3425f3c5b71c15 0x97458640cd819a 0x1cb45974be99d9a 0x86c642864e97d7)) (q (w 0x7ee0fd86088c9f 0x2eca304c72d0eb1 0x27645a14bb3976e 0x24e40a64b43901a) (w 0x24e40694bb78306 0x45a5fec14517db 0x278c2e04c0f891e 0x308e0038f0c9843))) (q (q (w 0x2572615c659022d 0x4fc084495d87e2 0x6240c385210612 0x1c1ce839b00aa) (w 0x86c3634c3582ba 0x31561db8360987b 0x30aa253c485094d 0x2722615c72b08da)) (q (w 0xa542bd4c579272 0x26dc0cb4c678b12 0x257633a895c936f 0x45a613c1cb184d) (w 0x2845484c859e92 0x325e1b18340992b 0x3c6a64fc2db0392 0x2bc47904cc78122)))) (q (q (q (w 0xb9c07183a09993 0x212e425849e8743 0xa22668cdb9182d 0xcdc79d82811c82) (w 0x337e34487330462 0x127a17ec73305f9 0x7943014ce59042 0x37606e891499cf)) (q (w 0x7241ba82ab0015 0x10bc60483bb040a 0x1dec3aa86f70efa 0x26fc48a8f9d1d9a) (w 0x115c2268c1a9a07 0x1dec4df8ecd085e 0x346e3be89151f3a 0x180431283351945))) (q (q (w 0x1e342a885df08c6 0x3e340e482511a36 0x24e460484570776 0x340c766842f089a) (w 0x3e7448d877d0ebe 0x1d5437b86e3122a 0x1dec4df87590b02 0x1c321ddc9bf1cf6)) (q (w 0xc541868a8f1272 0x14c430046258ef6 0x1aa40fe82050e22 0x24547ce877d0c2e) (w 0x24547438f9c8f1b 0x1e340e4491b8776 0xeec4df86251236 0xeee48a8f9d1d9a))))) (q (q (q (q (w 0xeee1dd878b11c1 0x1974312cc6316c1 0x26fc47083bb1f3a 0x318c357478d950e) (w 0x194c3c681c90c2e 0x23847ce865f0cba 0x34a1ddc9bf0776 0x2d82357c25904be)) (q (w 0x51a3c6c60b1b66 0x16cc1dd491b9872 0x26fe13888d68777 0x2a3e1558de9172d) (w 0x2a7c52d8f731395 0x1c2454381c894b7 0x28f426a86150cbe 0x1354689842a89ab))) (q (q (w 0x3bec51e8a5b040a 0x1aac30a8d8a89ab 0x1a0426784d50962 0x1e2448a44b1947a) (w 0x2ffa26acf9d1252 0xeec0b185d51aa6 0x175470e8a3d09aa 0x28f425884d502c6)) (q (w 0x71c24544b18776 0x179c36a83751c0a 0x4ec5be850115d2 0x13544e386f50e1a) (w 0x28f46fe8a3d17ce 0x28f42588d570776 0x156c68a84d48917 0x94c0e4448b8916)))) (q (q (q (w 0x12c6386830d15d2 0x245a30ac36b0391 0x324236ac9270f16 0x1ca436c4a5b9cc2) (w 0x23943c488dc950f 0x244c3c5891e9813 0x35247664ca38916 0x22b2681c4d5147a)) (q (w 0x122c0458f610f16 0x2c9436a4d1b9946 0x328c51e87650e56 0x1a741dd8ed88dab) (w 0x328e68184d5147a 0x328c4de86d50efd 0x1a7414584b90776 0x274a34ecd0309aa))) (q (q (w 0x340c26a86d58aaa 0x122c34e88a5137b 0x1a76681845509aa 0x135434e86d51a35) (w 0x1a8c756469d9a06 0x28f43058a9d0c4e 0x27fc2478e4d09aa 0x235c4de80b909de)) (q (w 0x340c49c84550d3a 0x122c51e83bb09aa 0xb643f544558ab6 0x135600d8c448917) (w 0x1d5a34ec2d90705 0xbd2059cc8d0166 0x2b2c76646a38e06 0x1fae2168bfe8dab)))))) (q (q (q (q (q (w 0x2b743a5899f0855 0x164c5a548a58cba 0x115460489af0dea 0x26bc45283bb147a) (w 0xeec51e84551812 0x1b566ab86d48777 0x26bc22a8a3d0776 0x385449043bb9812)) (q (w 0x1cac4838a8d0bce 0x73c2c087590e5a 0x20144058947134a 0xaac47883f114d6) (w 0x22ac48f8f830516 0x3a1c36a8a9d0972 0x72432f8be91062 0x19fc6ab83bb1226))) (q (q (w 0x1bac37b86230c16 0x115677d834516c2 0x11542678be90391 0x2d846ab86230dee) (w 0x1b562d38c3288ab 0x24544848879119d 0x194c21748798776 0x18dc2428b74885f)) (q (w 0x1a0c1558e48914b 0x267e0eb8c5291e3 0xa545f249af86c6 0x29642e849bd9eb6) (w 0x2d2e1518698947b 0x249200bc58b002d 0x8a478c4b758f02 0x223419284689813)))) (q (q (q (w 0x90e492824310ba 0x1702192c77b1cb9 0xc1c36e46c18d82 0x3d12446c77b062a) (w 0x200c20a4c3386b6 0xf0479e877b1866 0x30ce0d68dc69007 0x334a646c42d1b69)) (q (w 0x2ed42de4ca38e62 0x1a942f68280976b 0x25401a80d099a7 0x340e6df8e5281a3) (w 0x364a564cac90ba1 0x161c0bf45998b32 0x1d3e307874e9a37 0x138e03d84e301a5))) (q (q (w 0x238268fc0fb0305 0x231c46f88db1d02 0x1c2c36686a09a4b 0x35fa69cc20503fa) (w 0xc8c1364d49861a 0x1d7c40689d90816 0x391a191c76d0ede 0x1dbe11283c3054e)) (q (w 0x1c4243bc36910ed 0x23c2577c70915de 0x2a2c2e84d4f9d0e 0x1e042d388929517) (w 0x2a449c7170c8a 0x161c27941b38366 0x35b607682f29ac7 0x29a26bac5b30ba9))))) (q (q (q (q (w 0x159c4e5856d8ada 0x97473d8a5a94d3 0x5f26bcc72d04a2 0x16240cb4d7f897e) (w 0x2bc60f38af09b03 0x3a4a6c8c7791cb5 0x170a6d3c1c70dee 0x35cc77d4dad9052)) (q (w 0x119c5644dbb9dfa 0xe62564c6770e46 0x362a43fc39b10fe 0x81428a86a914aa) (w 0x185c3c88a130dba 0x19e42d345158dd6 0x18740cb47178e2e 0x30843a1461d8e86))) (q (q (w 0x362e1028cb69843 0x22626dfc419082e 0x36026e2c7830b22 0x1c842d34d8182aa) (w 0x19cc4ba4de987ce 0xeac38d8c2092eb 0x16cc2ad85da9843 0x2b5e56b83ba9c07)) (q (w 0x105251dc5e51475 0x50401e4e059b86 0x12d40ff80bf0032 0x176c38884610c02) (w 0x16d42b586110866 0xd7c1dd40198d16 0x5060f28b62807b 0x2bfc1448091059d)))) (q (q (q (w 0x14d43ec44338462 0x2a2c3154b63995a 0x1fee3fd88e88c57 0x1b1e37e82d90d8d) (w 0xd7c684812f0835 0x200e1aa8802825f 0xa9c11283c31661 0x2a2e3be877b1e7a)) (q (w 0x1a623cfc79f1681 0x38c67b4b3199ca 0x33de18881c899cb 0x1e7c1b04e0b840a) (w 0x38560d18ec28f3f 0x258a70ecb0309d9 0x8cc344828503fa 0x3886302870892c7))) (q (q (w 0x373271bc5b7197d 0x51a720c233055e 0x129a05fc149017e 0x56c0c0414980ba) (w 0x29a62d98a68894f 0x2df2723c6851e55 0x28c02c8a811e7e 0x3cf41288127013e)) (q (w 0x2e2465681c919b6 0xccc01082db05d2 0x310456a83209c9b 0x944093809f00b2) (w 0xba40e48cdb1e7a 0xccc010833705b6 0x14d46da4ad59c9a 0x393456a86131883))))))))) (q (q (q (q (q (q (q (q (w 0x228256ac33705d2 0x231c47188df12ce 0x3c452e88dd11d2 0x239440e8a01037e) (w 0x36ec219825904ba 0x16402e868d1746 0x2d8c048809b00a2 0xccc16d82e705d2)) (q (w 0x395a219cad5066e 0x259e16d8cff1d5a 0x1c3477c8c0d0949 0xb6c0e484c90ab6) (w 0xcdc118833312ce 0x24404d843316c6 0x259e3c388e08867 0x5cc0dd4a0191ca))) (q (q (w 0x96c1ce86090196 0xf3c0668cb704ba 0x3340938ec4819b 0x5cc30440cd85b6) (w 0x3b145e5819d0372 0x2b561e7843f1d96 0x2d8e4728e2f1141 0x2382606c1270835)) (q (w 0x243c6068cff9da6 0x49c56a4c0d831a 0x2f3c4744ad59d8a 0x2f3e47188df11ca) (w 0x2d72726c295154d 0x23a4463858b1c86 0x6ac7134e4f91ca 0x1a525cdcd9f1736)))) (q (q (q (w 0x389e47288e91c86 0x271e4e38d611aa1 0x165c39683cf1c35 0x303e2428c0e9ac3) (w 0x384a70dc11f1c11 0xba42f38e138cfe 0x2acc77d4e55866e 0x8dc329811708e2)) (q (w 0xccc70d872d1caa 0x2ace0ae80d688e3 0x1ee677c87b90949 0xb6c17484711b75) (w 0xfc446e44718666 0x12d42e98a569cab 0x24a45eb8f7a8ba7 0x28c25ebc3bb122a))) (q (q (w 0x226272bce1b0462 0x189c64e4e5b8b12 0x179c72b80590866 0x1f62219c2e91c36) (w 0x386c63d8cdf0a7a 0x146428344338866 0x337e2ad870c98f7 0x6e2219c43311ad)) (q (w 0x46c0c84e578b66 0x386c64e815d1cbb 0x3996199818d082e 0x1bd4388820f0215) (w 0x6340c88bc90ade 0xe7424b8e3a8217 0x166c0ae8609030e 0x1cb4732810b186e))))) (q (q (q (q (w 0x105c2388e1b05b6 0x1772085c333031a 0x1d40378c631eea 0x39740ae8d9f030e) (w 0xba4085824f0c22 0x105c2388e1b05b6 0x3032085c333031a 0x42e199810b0236)) (q (w 0x32b4631859f1869 0x125e396815d193a 0x1cb46fb87011b69 0x177663185350852) (w 0x8bc16d866305fd 0x1774388870d0dea 0xba419b8e1b092e 0x3212117c6090666))) (q (q (w 0x324c47042ff846e 0x25bc0664c3591ca 0x46c16d81c90e5a 0x5aa066c3330596) (w 0x247c0668c858f0e 0x9941458c351246 0x168c2468cad0392 0xc1ce805900a6)) (q (w 0x1c4430286f50216 0x1774386874b0b02 0x99c24b822f066e 0xb6c19984710866) (w 0x3361748e1b0e5a 0xe3c117ccad1939 0xba424b85dd019a 0x35a066ce1b066e)))) (q (q (q (w 0x82465b86030ef2 0xccc174824f066e 0xe3e70d815d05b6 0x252c24bc22b04c9) (w 0x125424985a5071e 0x3be43868c630a6a 0xb6c199824f1c36 0xe3e17480cd0bce)) (q (w 0x1c3409f85210211 0xb9c3dc8189030e 0xccc13e413f85b6 0x125617480cd05b6) (w 0x1b8c4708f851c9d 0x18147ad85350e1a 0x6ec1ae88f48bbb 0x30d41458415092e))) (q (q (w 0x1640298a5d11be 0x17743018779073a 0x93c11586050236 0x4fa2eec5e70d86) (w 0x7242ee815d00e6 0xb6c174838f092a 0xccc2388e1b066e 0x42e066810b0866)) (q (w 0x23944708f8516b9 0x14cc38686e311d2 0x29743028f5b1ae2 0x18408b8ec70c86) (w 0x1ccc11b8c37073a 0xba4066824f0216 0x10cc1998e1b05b6 0x3dd45bc40cd88e2)))))) (q (q (q (q (q (w 0x11c420a81270217 0x1c3425284291df2 0xccc17480cd0ab6 0x390c39982fe822f) (w 0xedc14a8b9d0c86 0x23744638a3511d2 0x11c42198f5b11ca 0xccc70d80cd0ab6)) (q (w 0x1541ce4117822e 0x2c0c0ae81890ef6 0x129477c81170a4e 0x386c199855b0e1a) (w 0x2d2208bc0cd08e2 0x31ec2ad85b308a2 0xba43ab86090dea 0x1cb4066833305ce))) (q (q (w 0x33408b80af022e 0x2acc2d240af8666 0x1c2c2ad8613193a 0x1c32066c9c30e1a) (w 0x309408bcd2318f6 0x2bc1c4877f0e22 0x4fe19982e905ce 0x10244048a5916c5)) (q (w 0x2c6447a88df01ba 0xf0c12c825f0376 0x10a42768cad0392 0x8bc04484a5084e) (w 0x181409f800b181a 0xe8c009870d0e22 0x10cc13380af070e 0xb6c1998e1b08e2)))) (q (q (q (w 0x238442a88dc827f 0x2fec117c8e511be 0x1814238843314ba 0xb6c19982e9049e) (w 0xbfc569894a85ff 0xe1c1c48385049e 0xba416d8333015e 0x237463388c685ff)) (q (w 0xf1c5fd88e511c2 0x4c09f854b05fe 0x11c421980af0746 0x23847b2822e827f) (w 0xf4413e80d6845f 0xe1c1c482db027e 0xba419980af070a 0x3340c68bd0827f))) (q (q (w 0x2bc1c283870712 0xba470d813f0ab6 0x162c5dd427d8666 0x237446388e906c2) (w 0x156c38686e311ca 0x35a17fcec70776 0x9f412782ff0c26 0xe1409f82db0746)) (q (w 0xba419984710866 0x9f605783870712 0x9f409781b50215 0x156c38684a50852) (w 0xe141c38389019a 0xccc70d8471015e 0x3672066c13f05d2 0x2b464e410b8aca))))) (q (q (q (q (w 0x2bc1c3813f019a 0x3d9447040ad9c36 0x381c0ae8ae6815f 0x24a2066c18d17f6) (w 0x2c2209fce671e3e 0x238446e88e9015e 0x381a13ec8e511be 0x271a17fc18d0192)) (q (w 0x11cc2f343338b6a 0x37ba1c7cdef155a 0x37ec17485e7066e 0x2b605685b7015a) (w 0x10ce00180710cc9 0x11461b18617049d 0xe7417482db0ae2 0x11c63bd805b00b2))) (q (q (w 0x1a941ce88150bf9 0x1df43bd825904ba 0xe1c24b44958456 0x3774330807700ca) (w 0x16cc0dd843309de 0x8ac2388c5f092a 0xcc41af81770392 0x11446dd83650b6e)) (q (w 0x7245f482db05d2 0x1de17482db08a2 0x8c42d581e50991 0x2b464f4231815a) (w 0xe1c19880aa870f 0x16cc06e4387815a 0x16cc11740dd8776 0x10ce30288d7045f)))) (q (q (q (w 0x6445e4856f1235 0x2b4219818d17f6 0xb6e16d82e9049e 0x336c0d981271cad) (w 0x16dc19882db025e 0x1dc118838711da 0x1abc02c839c824f 0x12e473380710196)) (q (w 0x29644d28bd7039e 0x29745c188091016 0x25bc2d980dd0376 0x8ac001877b0c0a) (w 0x3d6c00988ed0322 0xd143be85e70bfa 0x2e0c06e4071807a 0x38a206ec0130322))) (q (q (w 0x174251849d1cde 0x97c6ef8a5f08c6 0x6ea0d9c77d0ef6 0x6ee71480c90b66) (w 0x128447284bf1d2d 0x16402985510376 0x1dec0d9839d1e92 0x10b4476822b0efa)) (q (w 0x181411741b39616 0x282446f81b31b6a 0x3d6c03880dd100a 0xd7c01e819111ae) (w 0x49c1a0834506ca 0x1dc118838711da 0xf605682e90b6e 0x2b401e80b10681))))))) (q (q (q (q (q (q (w 0x2b52038c2e706be 0x2a2c00581c306be 0x722038c38700e2 0x2203bc80303ae) (w 0xf046de8237168a 0x1dc3bd81c914a2 0xcf45c381df00ef 0x1c44e2877b13ee)) (q (w 0x361c00d407186be 0x314a058c77d0ef6 0x37615681d706b6 0x1df425c86ab1f09) (w 0x6ce1538b68824f 0x3c9c0f28533166d 0x6cc06e81c88377 0x14cc65640dd8376))) (q (q (w 0x72460981c90367 0xae420d41bb86be 0x6ec1af8d3e845f 0x235c64288e48377) (w 0x6ee47081bb01ba 0x3314299860b1639 0xa942d142318376 0x1d543ab88530cb2)) (q (w 0xf5437b8da71b32 0xd5406e877b0112 0x36120ddc2310376 0x3122118c1ab1d4a) (w 0x275a152c36303be 0xb6e34689e103a6 0x2e5477e856906e9 0x71c33f88310dda)))) (q (q (q (w 0x31745f444338386 0x11c626184a088a3 0x722223c44703f5 0x286224ac1ff14e6) (w 0xacc20d449786b2 0xba2b4c1b50993 0xbe1428e53044a 0x4be68483c7025d)) (q (w 0x174a2d5c5350ba5 0x3c822eec68f086e 0x342459b85dd0042 0x271446682f501ca) (w 0x1776159835f03ca 0x177450581e51389 0x237c5b482ad054e 0x16ac5cf41418282))) (q (q (w 0x10ac23784b70be6 0x12d22d5c0270012 0x16aa2eec4b7090a 0x1bb43628c65023a) (w 0x17b436f45ab8efe 0xd7c2d58b890e16 0x17cc2e945ab866e 0x174e1af8b890e16)) (q (w 0x10aa357c51f18c1 0x18442f985dd0e9a 0x174c3578b9f0d87 0x72412c82b91a12) (w 0x1b0c5c446af83fa 0x16ac37d46c3973e 0xf640da85650ba6 0x77c0e486c3082a))))) (q (q (q (q (w 0x23841af86af0836 0x2f2a2d5c8d702d6 0x7141af831f0ba6 0x17cc2aa89588ba7) (w 0x1abe1af8b890e16 0x1abc37c84d71421 0x2df22d5c5ab0ba6 0x156c66f89c915b2)) (q (w 0xd7c04f805d11c2 0x235c0b5809f804e 0x24c0138d0e8ba7 0x16ae34585ab0ba6) (w 0x2f8c2e9cbc30835 0x2f8c2e98d088d5f 0x1ca43758d668ba7 0x1b7e0b588e08d87))) (q (q (w 0x1b7c5e98a4d19bd 0x16ac4e280e506be 0x26e42a145ab91ae 0x7f45e5474b8ab6) (w 0x16ac3a5474d8836 0x136c5bb8a248b57 0xc1c5e1474b836a 0xd7c684841b17c6)) (q (w 0x5ac2d588e08eab 0x5060a088df11ae 0x2b1a2d5c14f0305 0xc5479247b98ab6) (w 0x205612c81c91007 0x6d42e9c7ff0ba5 0x1e1c3c0891f124a 0x1d2a42ac35f1246)))) (q (q (q (w 0x15ac6a4868b0be6 0x6d46848c4f0d5e 0x174a2b5c9c506be 0x36c08345d386be) (w 0xf546a283170a42 0xf6404741078dee 0x6bc0838d7d082a 0x15ac04488530ba6)) (q (w 0xd7c4e2833d10aa 0xae4628408f8282 0x1e1c788410787b2 0x2a4047875511ca) (w 0x7143f1408f8282 0x6b41f4431786b6 0x75c0fe874d082a 0x14861ad81c3038a))) (q (q (w 0x1dfc3fd868711bd 0x82446b870b0d92 0x6b41f48c511e8e 0x27140e282f50386) (w 0xc5c0a080890a42 0x248a290c35b011e 0x58c643456b96ea 0x2b1c3d985650ad6)) (q (w 0x50418b80890a42 0x12b21adc35b038a 0x1c043ad8d0b1272 0x1bd453d88e08a43) (w 0x17cc2908b890e8e 0xd7c6cc82f50efe 0x37f469785e718ca 0xf64628819d19c6)))))) (q (q (q (q (q (w 0x1a2c69785e70392 0x23c46f8d991bfa 0x504472878706b6 0x1b0c3bc8320811f) (w 0x35145ac8de703ca 0x72437b83d51cea 0x1434190c35f1be2 0x1e04474835b011e)) (q (w 0x3bf2047c14111ca 0x27141a080e5149a 0x5060478e1106be 0xd7c1adc30b1df9) (w 0x1a0429a8a228a43 0x331477e86f9099e 0xb14290833d004e 0x3bfc628452186be))) (q (q (w 0x3142290c35f0a42 0x5042908e310ae2 0x35dc7504141811e 0x1a040a082c1134e) (w 0x27644bc4141811e 0x23c21f81408a43 0x23e0478b7b11be 0xf4c6e381a91c09)) (q (w 0x5ac544414186aa 0x16cc06e81bb11ae 0x1c4428408f811e 0x3d1c19043558e5a) (w 0xf1c39680711f26 0x2f4c48f4321811e 0x1cb4038816b07a7 0xc8619088d7011e)))) (q (q (q (w 0x23c396807107a5 0x1e1c5e9892287a7 0x1c4396832107a6 0x1c45e94321811e) (w 0xcec101812a87a7 0xf0c1c483c10392 0x28422b5c73106be 0x30616480c1018e)) (q (w 0xe5c2f98ae30011 0x944095809f0726 0x7a406081c70572 0x4bc1af833b067a) (w 0x338204fcc511bf2 0xb9c69e8341022e 0x1cc42b5809f015a 0x5ac48f83d30ef2))) (q (q (w 0xc841af808911ae 0xd7c768808f00e2 0xd7c768409f811e 0x2b42f9833a8183) (w 0x1c445c48b530a7e 0xd7c094855b022e 0x23c04f85b31db2 0xb9e05683408257)) (q (w 0x237a190c35f138a 0x4ae09583938d16 0xba44fb855b13cd 0xd7c190812b0e62) (w 0x19fc04fc08f013e 0x2c542e480708257 0x4bc1af89e70256 0x23c04f8e950642))))) (q (q (q (q (w 0x36f42f38cf080e3 0x1dc1e089511406 0xcf403882450392 0xc8474a838701ea) (w 0x1c604f808f06be 0x14042678cf31e9d 0x152203bc43716fa 0x23e21b8505023a)) (q (w 0x27e1d0825319c9 0x1cc456882530929 0x1cc4672800881eb 0x27c3188aec8257) (w 0x1c39883a101ce 0xd0c07a8ca2813f 0x3d7207ac2e9067a 0x27c1a180f50bea))) (q (q (w 0x2c5204fc2e90e62 0x71c56f40f58726 0x77c62080aa848b 0xd8c0e18cad0c26) (w 0xb9e173833a8157 0x3d3a0eec1dd06c6 0x1c8c471433b8d02 0xe4e12b8e7a870f)) (q (w 0xe8615f836d0839 0xeea0cac19511b9 0x10a463841bb8376 0x5ee398817a87a7) (w 0x2a8224ac7331b51 0x1bac543456b8e5a 0x115621f84548ae3 0x622e4c5cb0775)))) (q (q (q (w 0x6bc1d0401989a6 0x134e3c188ee8743 0x44a2e5c67f0da5 0x1ca4378411386ae) (w 0x18c63478dae8ba7 0xd82357c78518f1 0x1a340ac43618f12 0x1b265df83ba82b3)) (q (w 0x1662369c7831a35 0x1c9c6c045998356 0x11c633984708de3 0x35fa095c17b0255) (w 0x1a346db474b8f0e 0x1d563c187c48e9b 0x2dfa3e2c7310fd9 0x159465447e38e46))) (q (q (w 0x1fb63c48c548acb 0x2b12241c7870905 0xdbc6c148518e5a 0x23b63c3897290ab) (w 0x1e9210fc72d043d 0xf9c59247a58f02 0x246e3478cd091df 0x3082491c5b31a75)) (q (w 0x1e2c3cf43e787ce 0x24963398b308f3f 0x334a4a5c2591af1 0x1e043e449518cfe) (w 0x13862d984e08f93 0x1f724b7c78917c9 0x395476e47dd87e2 0x25e60098b0492e7)))))))) (q (q (q (q (q (q (w 0x2cca3f2c6750fc9 0x183c69c49a78f12 0x271e2138e1c9373 0x2aa24f3ca2d1c4d) (w 0x1c6400b433f867e 0x193e123864e802f 0x1da3c4c7891379 0xa9405540778b6e)) (q (w 0xa9639383be8157 0x2d0a1dfc7231111 0x664092472787e2 0x11e3918046824b) (w 0x18ea391c78b108d 0x2e5c02e86a90bda 0x8a434182810cae 0xeec20448478556))) (q (q (w 0x14d4655440987f6 0x77c1b183410bfe 0x19dc3f148898c26 0x21560e188548fc7) (w 0xf9a05ac1c70169 0x19c444943e78f0a 0x1f2633887c88f0b 0x25ca449c78712e9)) (q (w 0x19fc59d49738cea 0x10be395842e92eb 0xcfa4dec429138d 0xfc43c4433f886e) (w 0xefe2c383be87e3 0xce2092c78b0249 0x10cc33547898c16 0x532335ca9d161a)))) (q (q (q (w 0x124c73d41bd837a 0x18441c6842b0eae 0x37621c6c6eb0c26 0x383421b800318c2) (w 0x14fa3c5cdf31bde 0x6b42eb49c78d96 0xa9c54884189423 0x65e42581969433)) (q (w 0xecc0cf814f1755 0xc5e18b81c89097 0x1e3c47447ff8ffe 0x37640e483370456) (w 0xc7c10185f30a8e 0x156c0608b890e22 0x1e0405481b90b66 0x1c42060c35f05ce))) (q (q (w 0x156c511ced90be2 0xb9c0da88b30b66 0xd540e44a2586be 0x3b1408382bf0566) (w 0x3045128089115a 0x3063c0878706be 0x1cb408d85631305 0xb9c51081bb0112)) (q (w 0x39aa060c0c106be 0x156c3888a2b13ea 0xd561af810b0b66 0x23a44b381670182) (w 0x200c3d940c18f02 0x3424097835f1256 0x3040978ad70ffe 0x1e043c3816706be))))) (q (q (q (q (w 0x59e3968ba08183 0x200e1af8df1062d 0x234a060c0c111c9 0x30cc46ac8d50f02) (w 0x7f43ff81c90112 0xd7c097841b15ae 0x6b4463492b8182 0x1e1c470892b0182)) (q (w 0x67473d492b91ca 0x37c408382f5082a 0xd7c0e381c307b2 0xc8418b81078642) (w 0x233c44988d285eb 0xbd46a281410a96 0x1d7c3ae835f00e2 0x1ffc0c680c10eca))) (q (q (w 0x24ac1908089020e 0x14d43468b3e820f 0xd044e28d4505be 0x41c286880306be) (w 0x24ac19081bb0112 0x24ac1908354820f 0x6b43dc4141820e 0x41c060814111aa)) (q (w 0x6ec56b81c88377 0x50446a81ad1866 0x3061af80c1020e 0x34241af88150835) (w 0x162c3a041078f72 0x278c46388e90762 0x1b8c3028e2f10ca 0x156c5c48711052e)))) (q (q (q (w 0x6b4060835f00e2 0x50646d88e5020e 0xfdc301863514fd 0x250c0a08f108377) (w 0x41a0a0c1070b72 0x1cc44fb42979e1e 0xc7c6b984a50392 0x77c3858b9f0a3e)) (q (w 0xb7e1af82e703ca 0x251c4318e2f11c9 0xa5c0e580c104e2 0x38ac33d82df0c0a) (w 0x50417381e511ae 0x126c08381b506be 0x35bc628410780e2 0x4c0834297950a))) (q (q (w 0xb9c0ef82970516 0x288a083c35f0282 0x6743ac85c70b9e 0x1cb40fe81e5036a) (w 0xd7c173812f078e 0xd54083412f820e 0xf6418b412f825e 0x4bc6288e751d8a)) (q (w 0x235a083c35f020e 0x41c060c0c10dbe 0xd3c01481ba825f 0x379c190877f1bc6) (w 0xd7c0f2868d1e02 0x506322873e8053 0xa609780dd0051 0x14424c85811869)))))) (q (q (q (q (q (w 0x18b43198e3d18c6 0x14d430286030bce 0xcc59b870b031a 0x27a45268a0b1a12) (w 0xa2c1538a270566 0x2e8c3468e690efe 0xc841a0812f01ba 0xd7c038849b138a)) (q (w 0xa60148007020e 0x41c01481e50181 0x238450d816a8053 0x306743878880e3) (w 0x331424b85351835 0xd7c19e860b0cfe 0xa415d82c10392 0xa421f807081bb))) (q (q (w 0x235c15a8ba280e3 0x1c61af802900e2 0x1c43058de101b9 0xb040e4835b0052) (w 0x1c6014835f0576 0x30206ece8707d1 0x1c462880c18cfe 0xa61af8029087e)) (q (w 0x2f02038c48508e9 0x37b445041078d1e 0x12e4260864311ae 0xec40cb873b0f5e) (w 0x3a143db84670f06 0x238c47488c711b6 0x28a452e88df11c2 0x2d9432f845c825f)))) (q (q (q (w 0x5ae47084f311ca 0x181446e8bf70f21 0x239446d8b210ad6 0x9841d1845d054a) (w 0x1bac5b28d5f0c86 0x203446385890026 0x5ac4218a591092 0x2384463858911be)) (q (w 0x14ac4d688da82d7 0xd14371870d054a 0x1dec36980f90eaa 0x16cc47085890026) (w 0x231c01488dd076e 0x2c045f08abc81f3 0x210440685a713c6 0x23920cbc849107e))) (q (q (w 0x152c0cb84f30ea2 0xa446e83b701f2 0x1e0c2c4801311be 0x2c40b588e90e32) (w 0x16dc74289990ef6 0x22dc2d988e1118e 0x1b8c5b088e481f3 0xd340cb889109e6)) (q (w 0x23643c18013076e 0x12e47198b0c832f 0x1e0c27981cf11ca 0x3e40cb88dd1982) (w 0x23a446f85890e32 0x26643bd80b102d6 0x238446385b71d0a 0x19220cbc8b70b66))))) (q (q (q (q (w 0x544384882d0dc6 0x238c7b1806b1ebe 0x169c52c89e3131a 0x20fc4218841136a) (w 0x1ac42a5854f032e 0x1e0c2c4801311be 0x2c40b588e90e32 0x16dc74289990ef6)) (q (w 0x22dc2d988e1118e 0x38cc354419781f2 0x2af43218e4311ba 0x444194419d8e7a) (w 0x20bc30080010396 0x13fc298834505a2 0x142c384870b0dba 0x236c4fe819d0dc6))) (q (q (w 0x1bc40a8815309f2 0x119c2d88f5f00d6 0x1fbc4da8a5913c6 0x20fc421884111c6) (w 0x2064369898d1092 0x1c6407c88d9032e 0x16240b588e90f06 0x231c0098e851332)) (q (w 0x1ac446f88b711c2 0x16cc2db877d0ef6 0x3bdc31e40018162 0x8a442382ab0d56) (w 0x16dc742406b8cae 0xc3429589f481f3 0x1bcc6d887570dba 0x6340c281908223)))) (q (q (q (w 0x584029818a82a3 0x2dbc0c2405382ca 0x5863bd8b2682a7 0x5ae36c87010a89) (w 0x1e4c4bd81770001 0x67601f89b0832f 0x14f40bb8c39198e 0x2c2fd8c7712f6)) (q (w 0x158c3be8c050b66 0x6f20ddc7930392 0x5dc6638c39007e 0x7240058f3d0efa) (w 0x1b640dd87030012 0x158c3be8c0505da 0x1dec2d981970f26 0x331c520819c8377))) (q (q (w 0x14e44bd876f02ee 0x30142b181c90376 0x5843be877b0f26 0x5de2d981970016) (w 0x65e3a682091b99 0x18143058d5f179d 0x2bc4da819e833b 0x5ac6af886309f2)) (q (w 0xe1c1e68467033a 0x237c000802b0722 0x78401381c911c2 0x10f400585fb0c06) (w 0x1df43bd817707de 0x5de05885b30b6e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,133605629329560),(5,123160269013145),(6,1139548160853156013),(8,6126015642293651950521924173774888),(9,63),(10,1324083581899038743),(11,619043466609161223873560535069),(12,15101190345),(13,16309264590),(14,842269349062525062),(20,1581239),(21,1990891),(23,71938207552552786868895886),(24,1135035762783256687),(25,1080987069898670224),(30,9298163418683137220747),(32,279803768724178326555627741209),(34,1089994819781763229),(35,2596413377755666568024655168503825),(36,50184401271321309864566001267208716326),(38,1094477526137757831),(41,66497856892333821424468114),(51,123158255870139),(52,824256600089084042),(53,75566756128543769179316397),(54,1094478076094898346),(56,128656887890123),(59,8966203118189419290763),(65,13825335343),(68,138554573062273),(70,133605159772313),(71,1094496769134747795),(75,999913480378261639),(79,1094506113641406611),(81,113261375783055),(82,132505044336841),(85,12550856873),(86,102816619585687),(87,16913268829),(88,16309280989),(89,9335178535359059812520),(90,1090003613324279981),(91,5111786262684194522496415139463338),(92,1008923428546789520),(93,132506990485670),(95,65288783350142316842197135),(96,1135039609933594800),(102,67707963330605608711839777),(104,62870636662092568835793031),(106,1418684465659994141),(107,75564763632450092364177562),(110,9298244484576142852252),(120,465519862336850895076083253388),(121,6789226074074460078218),(122,133605562474574),(123,37783101309053563100954672),(124,16309280879),(126,64383048328715367900954771),(131,932341891634380939),(133,139103322153144),(136,9335178534809505595573),(137,100617461899411),(139,133055068438674),(146,302093037066771028584086069277),(147,8707867618769321599057),(148,102816686727315),(149,8965964399369407094918),(150,2676369842417046791293321237405652066344042558),(151,41875611089517576008288450592948584462),(152,7121280982050149761170),(153,58337054090517623562469515),(154,999920627405652118),(158,103916198338713),(159,1080987069696835665),(160,309519165923789306921090285597),(164,14027415695),(168,66498004475290311619412001),(169,5111711971772808855189187672096916),(172,96768768483463),(176,133605831205077),(177,123709286916303),(179,139104194666683),(180,824256600088961162),(181,75566829892997118346969238),(182,8191327261707489140888),(183,10403111055),(184,103916399558813),(187,8966135555946725146803),(189,1094478076094898315),(190,12987084341976047943712),(191,12987084341976316444704),(199,85772108693537),(200,105563586494497),(201,8892402627795620307104),(202,105563586428961),(203,124256559382697),(207,1558312547454173258),(217,122607828803735),(224,222104838832168),(231,12987084341976316379168),(233,75566645218364407764328587),(234,14020088508102268952636),(236,8781442908838773792903),(238,102816619503751),(249,472924145463132199),(251,102266997989527),(252,139104060137653),(253,472917547118133292),(256,9298244503267706216593),(270,38689869474234035106930714),(271,9334921798841399476370),(272,32038452888361113923944458),(273,1837537373954220104),(279,869295894763405457),(280,1013431976177410193),(284,4787193422950786419182440184782988),(285,316949526648482644501507588122),(286,589330187723269991831885168778),(289,39463354442151642157421269997929857146736610132046),(290,9335142475223409205418),(292,12987084341976316444752),(293,12987070839973862440977),(294,61147084234343094857728078955860590632),(295,1135040162575089844),(315,58337570675922776699854991),(318,623994323983093682374825074720),(332,1842034374364004401),(334,1139548160853393584),(357,1080969475564880016),(358,7160225417969444321410521246695504),(365,619026543677067189293726007451),(366,828762948898177171),(371,102816686727334),(380,1058442681200550027),(382,1058448728716075162),(383,67706930240855147390500897),(384,309519165923789313519502458912),(385,869297544030847121),(393,75566091820550744108662930),(398,309520977762821076142776508458),(401,1072092041962597307233769701408),(402,1004405533187612826),(403,137455128527023),(409,139103322103968),(412,76171219038349433022841004),(413,8892330559207405863110),(415,8966095014753717239958),(430,76171182140358783877128334),(432,11806425149670160719904),(445,12282380441),(446,11585104750433446281258),(447,11585104750433446281242),(448,11585104750433446215706),(449,11585104749883086422042),(451,1917051),(453,37783285817036593588322364),(454,9335178534810176618683),(455,1089984920418369675),(456,1990762),(457,1139544309005394091),(464,869298093518168209),(473,1558312546783019034),(476,127555094233223),(477,1572993),(478,75564800543958136387920040),(479,589297241801163583461444411452),(489,1085496718383653069),(498,1135012671898730652),(499,37783285790013895976951867),(502,72842392754699580916326432),(503,15168036999),(504,4868288370328578165624912596033568),(505,105565600006207),(506,623994322211679260863409545230),(508,623997346519066714172261015722),(514,11806479192865622130736),(516,11806208975238779502624),(528,4317051581333405794344),(529,400866551425204248),(535,9335137998013873062076),(537,8966203092898369872017),(540,133054799724679),(543,16980517057),(547,472922494920458284),(549,1067475718978773158),(552,133606837854381),(554,139104395919438),(558,16980517036),(559,279807093454708262015361998880),(562,131951059410991),(564,7342856270845887706040300701597738),(568,12322933991431280402446),(575,2596450522304369846271599519727642),(576,309519165923789298674753200160),(577,124523528879916753845878816),(580,71939277558301698439897233),(581,2474746160253606330419042800943130),(586,1058449279075868826),(587,133606837510325),(590,12322920481182758551622),(591,12322920481182758551566),(592,12322920481182758518798),(593,12322920480632667160590),(595,56826413324833400558870668),(599,936862535504150670),(600,134154915651755),(610,118761148833927),(612,869295894897623185),(615,132505379938511),(617,12987070831177165439005),(618,999920627808321737),(619,116562259992721),(623,139104395993293),(624,1013424825862111377),(625,72845344589573134576918664),(633,12987016787981905813536),(634,2064507),(646,139103993315503),(649,122058140213401),(650,76473782557169366651519145),(656,130874853887275299816996878),(658,869295894763380881),(672,933994),(680,9224444022772263690413),(681,1085491220154384544),(690,139103792013525),(691,1013431976714248337),(692,1013416031379906705),(694,1013431975439179921),(696,139104530219218),(699,916112505662629218848885587995),(700,2596450522304369846279847602012192),(701,240188176162134634838995894304),(702,12987016787981636993041),(703,2596450522304369688634067220054038),(710,133606435012778),(716,8301958157414907936913),(722,138553499295900),(723,15237587132714522099774),(724,1135039612953428137),(725,8117288054694178029595),(726,38690238436167345175486493),(727,302093037066712479041694851134),(728,1558304301116940314),(734,15938563407515485061182),(735,15495841549746455822398),(736,15348267597156779409470),(737,15790989454925808648254),(738,8302034751047320739985),(740,132506251960449),(741,1135039612953567401),(744,15643415502336132235326),(745,139104530112690),(748,76473782516628172838543517),(750,8781650092016235233422),(752,61479310125936249069473611737521815592),(771,138554707026089),(772,1139540462862303419),(774,132504641470609),(778,101716369670297),(782,63145347830456800931323341021962010650),(785,139104395919529),(786,16376537292),(787,15168037033),(789,2596450522304369891319141471076394),(792,8191286724913870004363),(806,134155989426348),(807,60486364449180741304786930597185806368),(808,37480832969660159670714408),(810,106114214764689),(818,435805674616520401644369838214),(821,623995230935757838677662105745),(822,5111786262684194531511312586350762),(846,94905178363248771776987162),(847,138004884373702),(848,132506722255014),(849,74055635724968692414840998),(851,9335137996365343957173),(855,11806479192865622130720),(857,9224322399742794809491),(860,940939013525417482116043071517),(862,100957333710397539493691464),(864,2596450522304591288283420611297330),(865,9335147007963584495793),(867,316949526537802161915496316954),(868,12416548993),(873,1585335794821431328),(874,2596450522304369702148164704141344),(883,2974049),(884,869297544567718041),(888,1558298802350678045),(895,215512265932854),(906,1139516820946100369),(907,124826313804708163722133551),(910,16241868923),(911,83569393803297),(913,2821384581220194851474595433775956547921641504),(914,1053965470590263392),(915,71948177324236741347024346671300739086),(924,11437499272096421175318),(925,4722929492201660964893),(930,1139513522210095258),(933,12987016787981637378080),(934,127558516859049),(935,132505111232681),(936,4888370236365690498203405829767200),(945,123709890928847),(948,279807698323468961896357691409),(949,9003105611335123452051),(951,9224443999681512857773),(952,133055739789519),(953,9224218816400804126867),(954,133605160034511),(955,37783285789990254262222880),(962,37783285817038243526852668),(964,9298244511514043482284),(965,71939425195307432014168238),(966,134156593750241),(967,1139516821147631786),(968,139104530268344),(969,15168430249),(970,213308745809960),(971,222652312666118),(972,32644945066126123295170586),(973,224853617901608),(974,3449143),(975,279807093454649707523289243680),(976,1008919573410086987),(977,3547451),(978,37783101309053563235328060),(979,1058449279075877039),(980,123709890822267),(981,11437499272096421175334),(982,72846340938945192231551143),(984,1085491767225467048),(985,76169447916704787734986908),(986,1085491767225417775),(987,10469466139),(988,123708011520160),(989,1071953480081825831),(990,11142315338119512449038),(991,8191349783005637443719),(992,128655343706227),(993,37783101309046414865981457),(994,8965964399368870273158),(995,2596450522304369846277648041885728),(996,309521886412797395996427124798),(997,3187015),(998,12802616914984861286462),(999,3186983),(1000,3350823),(1001,3186987),(1002,37783285789990254262239274),(1003,1504261104783188038),(1004,13288988841),(1005,3219811),(1006,2596420795723314992150918663028768),(1008,3481903),(1009,1630361895557521450),(1010,2596428235151315378489095767769102),(1011,1071975472530317447),(1012,3318091),(1013,1089993170111594567),(1014,96718677764131256539545629),(1015,3547447),(1016,3383611),(1017,6863017558368784269427),(1021,9298240005715526909999),(1022,2744631),(1024,198094285300995605387404460046),(1030,3547457),(1031,1071971074416189575),(1032,106114483200145),(1033,34156139369260888311283782),(1035,224306009833544),(1036,37783285790007848394539040),(1037,32039633624114613744893962),(1038,101167352111257),(1039,309517654397557380915957006361),(1040,3023183),(1042,2596450522304369688629668636606502),(1043,122060287451271),(1044,3514703),(1046,4206258514807447158802),(1048,1085498366308491409),(1049,9003002016999626956948),(1050,3416411),(1052,3514715),(1053,134153372074156),(1054,8302034751047790600395),(1058,3023201),(1061,856711332602670283503960735818),(1062,1414199006430904349),(1063,37783285803524145908678718),(1064,138004884054185),(1065,1139516820946133137),(1066,132507124637865),(1067,3416427),(1068,3948044635120364806186),(1072,37783101309053563033845786),(1075,1139544862318485724),(1076,72846562326914918312706221),(1077,1085495067438227601),(1079,32071438946931411632334064611547119648),(1080,1085473624679514269),(1081,3449203),(1082,1139544311555645623),(1083,133606233612469),(1084,6490925728341436618938218147414048),(1085,1085498366912733360),(1086,6494024117452704669832),(1087,75566497648920365718945964),(1088,302093036956031999753815719961),(1090,2596457951153826611659595391402046),(1091,2596440616366093099410615099981853),(1092,15168102569),(1094,1094497319091937461),(1095,38689980141205272211873854),(1097,302093037066712476842067476512),(1098,3579028674007930372125),(1099,9224425995178608017555),(1100,2596450522304369846279847065141280),(1101,2596450522304369702144865565147153),(1103,106392593294463480296775777),(1105,864786795631353905),(1106,75566645439072129009721550),(1108,133603213631623),(1120,309520677302469789538792636433),(1125,7084252354570109820987),(1126,8929075414271926919334),(1128,7708172342585058639872488351555610),(1141,38689980141187678482087983),(1142,279805884528870633536292773920),(1143,32341717509559933328547854),(1144,9224457507731615899821),(1145,131957100232815),(1146,1080969473349263407),(1148,76171219038350535755800752),(1150,8265118726203019632697),(1151,1053942373665038390),(1153,8892199937223676919961),(1159,123155504037921),(1165,70730351734178520023285898),(1169,123709018439840),(1170,316946806196318514975489785870),(1175,139103858860221),(1177,37783285803524144297918512),(1178,138554170097787),(1179,9335178533711000240301),(1180,14832836817),(1181,37783285803501053144326176),(1182,783720353071489158),(1183,8670969627573977735313),(1184,11585037196439035723823),(1185,16912957563),(1186,14564294809),(1187,3383599),(1188,2596450522304369702148164972576800),(1189,9334894776144392233133),(1190,316948317427456571299210723357),(1191,316949526648482626907777875994),(1192,8892380107049778143402),(1193,131951059804241),(1194,71939757236698009402744971),(1195,13892763790),(1196,71939277598836844201033870),(1197,106114214731921),(1198,36876591438790081330405408),(1199,71334740879533037279838348),(1200,954876934080757899),(1201,1058448728514699406),(1202,100949364658410351719751694),(1204,11806425149669892284448),(1205,8855301932278463569979),(1206,129204092354606),(1207,2292184663456304623366733671301152),(1208,8892402627797768110256),(1209,11142698173774585741350),(1210,9298244509317838848174),(1211,8781442906083953877007),(1212,8634004038395972255826),(1213,1094477525801844870),(1214,8892389086209204658342),(1215,8892402629997260824749),(1216,9224435015571264102539),(1218,837771247731761298),(1219,1139548161054187691),(1220,21270122547481245141431124632495456282),(1221,1139543212648366288),(1222,15772074103),(1223,127558516924591),(1224,132506319249583),(1225,15570763929),(1226,1139548160987381938),(1227,851266649557827642),(1228,85772108308513),(1229,3121505),(1230,1085491219751624864),(1231,8228076619823022727337),(1232,96718788228420168709439520),(1233,103914385932352),(1234,3514721),(1235,96720817586443807854395424),(1236,1089973376754573481),(1237,8892344075504450085024),(1239,1004403334030155945),(1241,15704121419),(1242,3383643),(1243,1589837744845701146),(1244,1094507212616114345),(1245,3416379),(1246,72543740504141109051113629),(1247,91280319343272200707031054),(1248,76473487184054515358105770),(1249,134706416558269),(1251,9039999095636601012422),(1252,13960339658),(1253,139103322218696),(1254,9298240007366338158752),(1255,106115288629401),(1256,1071957328440713386),(1257,132505379938449),(1258,106115020226720),(1259,85772310077578),(1260,3547439),(1261,71938207521027039251513483),(1262,869290946961080477),(1263,1139516820342284448),(1264,100617260753046),(1265,3416445),(1266,16376070297),(1267,111230473644551595707138096),(1268,106114953126063),(1269,114852675792886374056296508),(1270,213310893555784),(1271,16107815023),(1272,84122774159498),(1273,132506923172013),(1274,139104530137272),(1275,9224241334399545000109),(1276,9335178507319298637978),(1277,1004406083547447435),(1278,133604757168309),(1279,9335147008512400982216),(1280,16107962497),(1281,1085473625686343855),(1282,139104530219186),(1283,133606502391978),(1284,3383631),(1286,1139516821147615401),(1287,138554102481008),(1288,8302034753247350628509),(1289,139104530268376),(1290,626446022704158281875865084041),(1291,15638200449),(1292,8781519470032707649678),(1293,16912490593),(1294,123708011643033),(1295,1558298802887548957),(1300,15704998011),(1301,139102717927605),(1302,16108044399),(1303,127556637876399),(1304,100617059385486),(1305,15705161839),(1307,1134992872366907451),(1308,16175079538),(1309,8966176088344646467722),(1310,13614273654228081557566),(1311,15638052975),(1313,8781492448984833335435),(1314,14497095849),(1315,999917878827737235),(1316,122060086124691),(1317,2535603292889062664220176085123152),(1319,133605160034473),(1321,10470252679),(1322,1085498366644265136),(1323,4868367632043137972941084997845134),(1324,3481969),(1325,75566792796825545541599402),(1326,138553498763357),(1328,101716973510795),(1329,1080987070167130256),(1330,3383659),(1331,113813010653318),(1332,139103321661585),(1333,96718788228417968880746513),(1334,34156139369243293977493518),(1335,133055806300295),(1336,15771557943),(1338,15975362285431414972430),(1339,1918659564040838266886),(1340,747749033136291575730863915022),(1341,8302034753247350784207),(1342,316936528740341710701602275345),(1343,71939720181062681064751242),(1344,1139516821147566234),(1345,596759038729692485308101558416),(1350,128656685785135),(1351,8892402627794412347534),(1352,1071960626908471438),(1353,11585073225236054728730),(1354,13355929156954645553199),(1355,21269940117223319196903894327599956000),(1356,1139548159443697773),(1357,118761148506250),(1358,16175169712),(1359,1085491220020134095),(1361,14020088508102268911676),(1362,128657693212879),(1363,13577366650333239574576),(1364,14094557334),(1365,123708951306390),(1366,13893189774),(1367,116562125750471),(1368,123709890896079),(1370,999917878626181267),(1371,12348891225),(1372,8855301946026721869968),(1373,15101272268),(1375,8855301948225745174700),(1376,1135040162575352020),(1377,14496374841),(1379,118760209195168),(1380,38689980145717117974986794),(1381,132506252378321),(1382,1094477526070509718),(1383,1013431976446238880),(1384,1094477526070542490),(1389,3023163),(1390,8892344075504718643412),(1392,1135040163179331795),(1394,16913350779),(1395,66496823744058005491163275),(1396,16376332457),(1397,1837521980254421017),(1399,8560262133286075433112),(1400,113811198918791),(1401,8302034753246612430993),(1402,123709958095008),(1403,4612222010010534109213),(1404,37783285790007847991984190),(1405,130855911104678),(1406,123709958013078),(1407,1071953480082833547),(1409,72543851211628798608523421),(1411,869298093920878737),(1414,16174940336),(1415,8228072111824878878862),(1416,869298094524833945),(1417,1126034609567867050),(1418,133606636503227),(1419,1139544862452711644),(1421,1558314197057093658),(1422,127555631227030),(1423,2596420805395754710868862205214752),(1424,13577312604388730871887),(1425,61057026490673648194666635),(1428,9335151509361906786461),(1429,139100503318617),(1430,101167352119342),(1431,16779190494),(1434,37782510891631169639940128),(1435,118759538204838),(1436,11843305135266310176782),(1438,123708011675801),(1440,111225344855148633803726895),(1443,1067476821644869837),(1445,911162558709727166455712587793),(1446,12987084341975443939360),(1447,824256049930616982),(1448,130857052078249),(1450,1126033512673501365),(1451,133606636609758),(1452,76473782561672416254763189),(1453,1139516820207960209),(1455,1071980970021085319),(1456,16376537304),(1457,111230030490289986723242032),(1458,139104530301148),(1459,15238145643947286609999),(1461,16174743705),(1462,1126033511599759541),(1464,71938687118358557056229520),(1465,73752592536779443454320793),(1468,15101296848),(1470,14497235151),(1472,139104529875113),(1474,96718234826095207838384153),(1477,76171219038350535755956428),(1478,76473782543654718270963912),(1479,1842040971433844776),(1480,1067475719515660461),(1481,127556704993431),(1482,133606837780693),(1483,1085463729074946190),(1484,133606837854421),(1485,1013431975372103825),(1488,16779165921),(1489,101167352119471),(1490,139104529948841),(1491,1135039612953796816),(1492,1139540462862344379),(1494,12282159242),(1495,7708226831593123118503808989888592),(1496,132503433552038),(1497,50180588059458769942664586809143820330),(1498,2596450522304369702148164972642336),(1499,4239479217460481894408915371786376),(1500,8781650092566125043851),(1502,106115288694956),(1503,12953526444),(1506,9298253519816232632522),(1507,8781442908838840983698),(1508,134155519590553),(1510,1085473625619144864),(1512,123709823844512),(1514,11437733490063571353655),(1516,16173899825),(1517,76171219038350535755694251),(1518,103916265373864),(1519,16779141345),(1523,14497210518),(1524,16174940333),(1525,139104395968699),(1526,66801158213357756927279240),(1527,139103053611165),(1528,111834013685666696240185394),(1529,1139544310682984601),(1530,1085473625686122641),(1532,37782510927659966658904096),(1533,123158188490785),(1534,4482848325663525781442146834940040),(1535,1089993170111594694),(1536,16175087817),(1537,66498041350774506225090708),(1538,15973761225),(1539,133606837780661),(1540,8781708621217057087630),(1541,134704335896755),(1543,1126029113486319786),(1544,999917877821104281),(1545,101167352062102),(1546,9335178535359059763357),(1547,8191286724913870004366),(1548,106115557032093),(1550,106114617516192),(1551,8929174493463661822102),(1553,1071953480082743435),(1555,130857051955239),(1556,1094493470600011923),(1557,1139539912234213546),(1558,122060287426695),(1559,75566792792319196128297106),(1560,8892402627796627038377),(1565,132506252443808),(1566,2596450522304369891297699383599130),(1567,619040748739955635969806680235),(1569,133055806841033),(1570,133055806898377),(1571,1135039612953829577),(1573,66800715464475091397607563),(1574,85771571437601),(1575,1013428677307007121),(1579,121510599188682),(1580,8781695138456325701800),(1581,8929061901822569136274),(1582,133606837854417),(1583,138554707157193),(1585,1777868),(1588,137455128633566),(1589,106114684551321),(1590,1135040162575392984),(1591,1135040163179372760),(1593,9335124487215729164461),(1594,106115489857689),(1595,127557845917849),(1597,134706416476306),(1598,8597182656225532633238),(1599,114852675792881974466011165),(1600,122060287697049),(1601,106115020071065),(1604,9335178522163108094061),(1605,139103791669429),(1606,133056477577287),(1607,109412398870107954765848623),(1608,75566792796825545340256426),(1609,34155991763780352463994912),(1610,589321725353208649168901456006),(1611,100616656699542),(1612,16779034735),(1613,842273746773524627),(1616,133605159788725),(1618,72543851211627149206864016),(1619,1139539913106366621),(1622,14497013929),(1623,13355929156955920621615),(1624,65288746528717261354746001),(1625,16779059375),(1626,139100905865373),(1627,98967926169768),(1628,1049463522311200918),(1629,131955489423471),(1630,139104194748638),(1631,16980467934),(1632,133605159870645),(1633,12214788211),(1635,8781492448434943303819),(1636,7637740269920173834383),(1637,16242041033),(1638,1135039612953764041),(1639,9335178535360200933549),(1642,1139529465464283305),(1643,53199119357155448965939336),(1644,16241836151),(1646,16309379273),(1647,16376406200),(1649,15571108047),(1650,1126003273486229651),(1651,1071980969417171119),(1652,932325396946477190),(1653,113809252556943),(1654,139104664256712),(1655,8892389112049942503569),(1657,71939277558301698507194507),(1658,122060287901903),(1659,134702590951592),(1660,162181455118376),(1661,139104396075184),(1662,133055404171465),(1663,123158188458017),(1664,1139516821281800360),(1665,7121294495597609615513),(1666,123160135016604),(1667,72846119532997354880155800),(1669,121510599155912),(1670,9334921798840191492241),(1672,1094496769738727571),(1673,16174932173),(1674,16175014095),(1675,8670969628123868012742),(1676,851282596369686674),(1678,121510196502728),(1679,66496823744058005826723980),(1680,16175087823),(1681,133055471313042),(1682,72544183262023825264705568),(1683,13892804755),(1684,1098997068616491159),(1685,134702188298408),(1686,14496899225),(1687,139104530317534),(1688,623994324130717185555184304282),(1689,1013431426086076573),(1690,9298248990374994862260),(1691,12322934001327489499150),(1696,1139516820946223264),(1697,106115489956000),(1698,139102717935797),(1699,1139548159443697845),(1700,15570804917),(1701,134705007132872),(1702,9335178535360133923025),(1703,1126032410544562349),(1704,1139534415682732192),(1705,1139544311488815320),(1706,2974031),(1707,139104395919573),(1708,66498926925102680015872140),(1709,72846562326917117336223944),(1710,819746951604134034),(1711,139104530170044),(1712,1139534414541709485),(1713,12987070839973862826016),(1714,133606435135689),(1715,76473782561672416254722225),(1716,76171255855267591287668896),(1717,12483518599),(1718,1089987120515678387),(1720,15772401851),(1722,123709823844560),(1725,9298212957725321977899),(1726,106114953126033),(1730,1013431975908999325),(1732,16779141327),(1733,101716906614955),(1734,14497218767),(1735,116009685147786),(1736,9261116808147917725862),(1737,66498483964537087903039633),(1738,1085497268340654256),(1739,4827792908710577778856812633768074),(1741,309519165923712737481087778833),(1743,123709890822301),(1744,1126002723327918234),(1745,134155519664281),(1746,1126033512673779925),(1747,9335178533160976089269),(1749,8892380107049778143374),(1750,12359895057215832047678),(1753,1085496718383653081),(1754,133056477839526),(1756,589330189051575192122328989834),(1759,869298094256513184),(1760,1053939631262097546),(1761,1080963428250927248),(1762,2535603293493414835001407033311261),(1764,8117414157133615882380),(1765,133605830910133),(1766,96768768688297),(1767,1126003273486385299),(1768,869290946692645017),(1769,8634085135073625366571),(1770,1523835),(1771,1103514961828012178),(1772,999917877820973194),(1773,1071952929991278631),(1775,9298023808193931911324),(1777,98416425255046),(1778,75566829861463123251609746),(1779,101167352111254),(1780,15237587130515297517627),(1781,8781668101465398689926),(1783,15168299174),(1784,1139516820946280621),(1785,1017927327454445702),(1786,8929273592448888242343),(1791,75566645439072127398830253),(1792,130857454657702),(1793,15101198496),(1795,123158188392481),(1796,842273747645841542),(1797,134702590992556),(1798,130857051480199),(1799,1139548160517415093),(1801,16175087782),(1802,65289410557456870878118033),(1803,68010268703105896915665053),(1804,1130528314731618442),(1807,123155772473377),(1808,16376332393),(1809,138004280074406),(1810,8929061902373466005673),(1813,113259361722383),(1814,1139534415615631505),(1815,111225898279992691517685777),(1816,1085473625149415592),(1817,132504104632497),(1818,111225787599531549741875280),(1819,16980467919),(1820,105563586043937),(1823,96768768688270),(1824,1058448728514699409),(1825,131957099831405),(1826,56826413423925238221193362),(1827,15772426427),(1828,75566645222872955261149357),(1829,619041957665775251698425913512),(1830,111225787599529898595065903),(1832,8228094636420488208523),(1833,106115557187752),(1836,76171219038350535755694252),(1837,2596450522304369846273248787169309),(1839,1094505567106941094),(1840,1126002723596443818),(1841,1071958427885191337),(1843,1080977169931051089),(1846,39881627076877574323610770959315894412),(1848,16309420143),(1849,124258706989203),(1852,71939720181063231424790694),(1853,139104530301116),(1854,56826413423925238221193367),(1855,13356005721448725102671),(1857,138553297805468),(1858,16309141615),(1859,16174784685),(1860,106114684625056),(1862,106115490029728),(1863,106115422920864),(1864,869297543963803808),(1867,1826912),(1868,8191327261707488919698),(1869,71937986160098704962502801),(1870,96217066512527),(1871,1085491219280551951),(1872,9298244511517398925481),(1874,123709286916241),(1876,131957100494959),(1877,130304208887976),(1879,132503232192687),(1881,8855491099955487432747),(1882,106115288629416),(1883,1049431081818857606),(1884,111225898279992691584794671),(1886,8781704123665549222057),(1887,1085466478122467473),(1888,132503232192657),(1891,1982587),(1892,869298093518282912),(1894,16175169744),(1895,1925234),(1897,105563317608481),(1898,16779034799),(1899,106115422724249),(1900,139104194642107),(1901,7527100332376132321416),(1903,8302034753247417852064),(1904,68009899714159784504950952),(1905,65288783476248604570755208),(1906,73146875099735434166681735),(1908,76471457997153916479946886),(1909,7600761199081552486428),(1910,8670969628123867521163),(1914,101167351906350),(1915,114912791191690),(1917,16175005880),(1918,16376537272),(1921,13614206068893428342816),(1922,55616380669045303061651592),(1924,1126034063570411698),(1925,101167352135833),(1928,106113677393936),(1929,869283246352506959),(1931,102816619479187),(1933,8781492448434943303822),(1934,56825306493165181198278796),(1937,113811198722191),(1940,72846562340433964538658987),(1942,7084391982655930638369),(1943,16174620825),(1944,106113677795356),(1945,9335119977016817238189),(1947,1013416031648415889),(1948,62871558931738411075223692),(1949,842273747646120104),(1950,869297544769167533),(1951,1135041812513841332),(1955,106115489980585),(1957,139102717911193),(1958,102814874558598),(1960,134154915578028),(1961,16242262139),(1962,71939646574234220350521511),(1963,32342381650906028492415023),(1965,131955220668463),(1966,1126033512673271955),(1967,13577853045690065494095),(1969,1558374127755821082),(1970,16912228445),(1971,8892389111500119351435),(1972,1053965471932342368),(1973,132504104542368),(1974,70729798237272470224715911),(1975,71937986182618902122774670),(1976,1053955575388168256),(1978,76171255940832136789590160),(1979,118761148465286),(1983,869289297358094493),(1984,128105521250476),(1986,131955220553809),(1988,869291496649851040),(1989,1085496716772671664),(1992,132503030833168),(1993,137454725873839),(1994,7969714102104837218440),(1995,16779034670),(2000,8265010643115799937057),(2001,1414216048928317490),(2002,869298093920854161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570515 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29647af8a0511d1 0xe1c23383b3106e 0x237c470802b0722 0xf3c7998608833b) (w 0xc940a7819c8377 0x17ec2db85b309f2 0x1df43bd86e10a6e 0x17ec30182030392)) (q (w 0x1dec0bb86e10a6e 0x2cd446e41778efa 0x292a0cec8db11d2 0x23a405788e51f0a) (w 0x181437180f90722 0x182c36d8a051286 0x1dec37085370bf6 0x1df42db85b302ee))) (q (q (w 0x1c320dec5b311c2 0x180c60583310a56 0x6f429b850505de 0x1d4a0f0c77d02ee) (w 0x14f41a04297999e 0x1df42fe86030e06 0xb7e2f98710854b 0x5ac2fd42f58a62)) (q (w 0xcdc19882f502d7 0x1dec36c877d054a 0x1b62152c1e1037a 0xc5e0f0877b0dd6) (w 0x5ae3be877b02d5 0x99218fc3d70001 0xc86050827b017a 0x954194c1890001)))) (q (q (q (w 0x2c43be8321050a 0x98c19443218b6e 0xa9c18f84190642 0x98e0f580b106ea) (w 0x325218fcbfb1a49 0x1fc0a981890346 0x1df41318c77063e 0x7ac05885b30b6e)) (q (w 0xc7e1148a3a84c7 0xc7c131866112fd 0x1df40f585f305ea 0x2131c5310b6e) (w 0x2fc24c80c30306 0x112c53f80a100fa 0x16dc23d80b10efa 0x300c0c6827c80fb))) (q (q (w 0x235c3fd807f0306 0x2c42d985b700fa 0x17f430587030056 0x10ac0b5853104c6) (w 0xc5c3c98c050392 0x1c7ae80df01ca 0x1b641528de5000a 0x1dec0bb81bd03c2)) (q (w 0x3b4a015c1610efa 0x1f6470818d1d12 0x257a05fc1fd169d 0x1640b2416188c2) (w 0x29fc113828882d7 0x6f63be8a8e82ef 0x11ea0bbc77d02ed 0x94c20a41e180ba))))) (q (q (q (q (w 0x2c1b882a70502 0x1c05042278efa 0x286c4704263800a 0xeec42a8088854b) (w 0x2c48742f58efa 0x6340c38bfa862f 0xc4e3bd8312863f 0x42608481bf0315)) (q (w 0x119c05789b7039d 0x238c1dd8e070643 0x238473388df15ca 0x23c42f281c90552) (w 0x16dc3be8e490ede 0x1b3405981c90b66 0xe740a780b10056 0x179401543298ef6))) (q (q (w 0x2b9419083908663 0x238473388df0112 0x20440004321921e 0x16dc2d9832104fa) (w 0x6341818ed2866f 0x16dc2d98321066e 0x21a2190c5b311c2 0x182c2aa83750576)) (q (w 0xcc41908b611dfa 0x53c194800b11ae 0x7242d9877d073a 0xac36680b305d2) (w 0x13ca190c77b0162 0x23943f183298dce 0x16dc46f8391015e 0xc0c48743378b66)))) (q (q (q (w 0x16cc19b818d1da6 0x32dc0058a9d11c2 0xc84109822504ae 0x2cc0e485df0b66) (w 0x1dec058802b0d9a 0x12644a287088643 0x17b40048cc70066 0x2a4414081e10046)) (q (w 0x16dc3be80010016 0x97c6ef838505da 0x2c436680b304c2 0xc841e183cd0ef6) (w 0x2a7401585b30392 0x1b3405982611bbe 0xf0c1e6877b0162 0x179401581c90642))) (q (q (w 0x2c00040238056 0x2059c5b30067 0xa042fb85450ac6 0x244eb82590a0a) (w 0x2cc11281d30732 0xc94529877d0ef6 0x2ce01581c90046 0x2c65b886915dd)) (q (w 0x10cc6a783990172 0x1dec743860b17d2 0x16dc13e40b98efa 0xe6411288d70b66) (w 0x1dec05c80b3079a 0x8c0dd85b30b6e 0x2ce19880b10392 0x1dec382852b0db9)))))) (q (q (q (q (q (w 0x18444088e6c8173 0x1b74384815f0a02 0xc9405885b30ed6 0x27ec23d877d0ede) (w 0xe6412a82570b6e 0x1dec4fb80b90786 0x18046728d5c8377 0x74e3be877b0a8a)) (q (w 0x74c21e8f4d0001 0x2e40dd86cb0e06 0xe6412b8cb7153a 0x1dbc4fb83c30016) (w 0x16cc3be877b0166 0xcc40e48023064a 0x36fc1cc40b38056 0x3c6a05cc77b0786))) (q (q (w 0x3b4c703800b012a 0x1df40c680b91e5a 0x8c2d980b3064a 0x2ce2d988e10392) (w 0x22a47a682db0065 0xc942d9877b0166 0x1c42011c1c90046 0x158c11383710bda)) (q (w 0xac0e480010b66 0x1f8c10989768067 0x20fc5048a6512ca 0x228423384c1039e) (w 0x237c1c880af054a 0xcc1eb8fa50167 0x3e42d985b70efa 0xac0e482a70bbe)))) (q (q (q (w 0x2a72019c5b311c2 0x1f8c32184690576 0x20b205cc21b195e 0x2d340abc157088a) (w 0x3d8c3698f57039e 0x237c47480af054a 0x2e442d8839134a 0x236c47188e11286)) (q (w 0x235c2f285df0d62 0x7242d985b70066 0xc5a019c0230056 0x2e60c6881113ba) (w 0x2e401183710f65 0x724019818d0b66 0x16cc01980b90002 0xf646af40338392))) (q (q (w 0xce0e480b10066 0x6ee6af826116c9 0x6720e9c0b10392 0xaa470388e11f0a) (w 0x2382113c28b0556 0x308c00440b38166 0x68c03c8dc9030e 0xb6c2198d2485b7)) (q (w 0x89c2ef80b302b2 0x2fec0ac82da85db 0x2c43be82ed1c0e 0xcc00581d3044e) (w 0x3e401581c90046 0x54a16dc5b70b66 0x45409d8139178e 0x264c38486cb0a8a))))) (q (q (q (q (w 0xac058877d0ac6 0x16cc00580330046 0xf9414085ed0bee 0x74c11382db04a6) (w 0xac0e485b70efa 0x16cc00580330046 0x7220a9c02b0bca 0x177c3be80b3044e)) (q (w 0x177c05941d3921e 0x149c78442db921e 0x37240c582ef0212 0x96c12c82cb025e) (w 0x235c71585e505b6 0x16dc3be877b03a6 0xac0e480f90162 0xcc0a981bf0046))) (q (q (w 0xd3440f41098b66 0x2bc46d88dd116e 0x74e47088d911d2 0xcc01185b30c86) (w 0x30c6e442db82a6 0x36ac57f82530012 0x1aac03c85ed12a2 0xaa40ac812f0d52)) (q (w 0x23a472181d2825f 0x1df416d812f03a7 0xcc01180b10b66 0x4240e485e502a6) (w 0x74a097c5b70056 0x21414385ed037a 0xcc2d9877d025e 0xaa42f2802302a6)))) (q (q (q (w 0x4be01581090392 0x22dc020843311c9 0x237c46c80af11ba 0x42409788d711c2) (w 0xcc0a981c90b6e 0x72405881bb0b66 0xe4410d87e28083 0x6ea084c8df11b6)) (q (w 0x190c093412f8162 0x1ddc1f388990516 0xefc1f688e482a7 0x236c46e83910756) (w 0x237c47088e9015e 0x1df409781bd99fe 0x4be07c85b30b6e 0x94c04a831f0165))) (q (q (w 0x2bfc140800904aa 0xbac0b58753044e 0x7944f081770d9a 0x1df43bd85e51722) (w 0x177c07c80b10b6e 0x2ce08d85b30016 0x5de47282a31141 0x6760ce822791ba)) (q (w 0xcc02080b3025d 0x8e01581c90046 0xce157877d03b1 0x3e52020c1151e09) (w 0x155452740b3928a 0x8c0ef8c96825f 0x18aa0d9c0230366 0x86c14a885d0646))))))) (q (q (q (q (q (q (w 0x239446d810908ce 0xeec2ef80f90722 0x33fc46c8a290026 0xcc401581b30b66) (w 0x23742db88df0b6e 0x1f64298871083b3 0x95675e81df8c26 0x8c3be81d911ae)) (q (w 0x95400541d98662 0x8c2d9877d03b2 0xdcc00041d98662 0x90a12ac02303be) (w 0x20144068a090942 0x24641df89968487 0x90c2038913122e 0x1ec1d184990972))) (q (q (w 0x2c43bd82550f8a 0x4c1dd85df01f2 0x10ac1a2842d06ee 0xdcc67f812f086a) (w 0x2b940f080850b66 0x1b8c0e18a130cce 0x1f642988ae90d9a 0x16dc1028aff0142)) (q (w 0x7643be81df1ede 0x8c0ed86130772 0x128a050c02b0662 0x249c3d087e31aaa) (w 0x84c04280a1123e 0x77c2168e631ede 0x16dc3be81db0fb2 0x8c2ef80f90b66)))) (q (q (q (w 0x2860ec802b0662 0x9f41a683d10e45 0xa5446c8001116e 0x3e42db877b097e) (w 0x33fc47088dd0026 0x76419888e50b66 0x6cc050800b11ae 0x2862db88df0b66)) (q (w 0x7f430085311df5 0x183c3be85a9040a 0x27fc4dc8a548367 0x1dec09785150c46) (w 0x8c05080b10efa 0x8c19880a10366 0x8c3be88548143 0x2e94011412f8142))) (q (q (w 0xefc47441b38142 0x237c470839111ca 0x73c0c68bae83b3 0x29944d288631106) (w 0x23a40578e7f10b6 0x23841c88f8511ca 0x2842ef85b711be 0xac0d982f5025e)) (q (w 0x442011c5b30046 0xae01180b10ef6 0x8c0158a0f10ed 0x28674b87870f06) (w 0x8a015c02b11d1 0x182c16441118dde 0x2bc000886f0352 0x181439b81c7038a))))) (q (q (q (q (w 0x105c0c6841510ee 0xda4660852b111a 0x3e474b80a10056 0x2792015c0230b66) (w 0x8c088802b06ce 0x2861b5870a8057 0x1bbc011836b13c9 0x45407741118046)) (q (w 0x23241db891081df 0xc34386412f946e 0x608880008367 0x13d40efc6f31829) (w 0x1dec05880230002 0x1440b5818883c3 0x14e029818480a3 0x1c2c305898d03a5))) (q (q (w 0x2bc46d815313ca 0x14c0c688dd11d2 0xc24182830705ca 0x16cc2db830b05c6) (w 0x4c1dd8e9701f2 0x8c00081df0056 0x54e0f0877b0162 0x236c1d583ed03b1)) (q (w 0x74e05788e90efa 0x216411d898d11c5 0x372c4fe85df09f2 0xe6c1cc814f0426) (w 0x237405781d30792 0x4c1dd877b11be 0x3a5c07c85b30b6e 0x8c00081df0056)))) (q (q (q (w 0x54c0f0877b0162 0x40888cfe8003 0x3282000c5b30056 0x2db400080230a56) (w 0x63bd80230002 0x387a011ccc90511 0x2c6487802b9906 0x3e631b8eab0c81)) (q (w 0x44634084d91771 0x17520a9c6791879 0x1e346d980191a96 0x182c2da84d907a6) (w 0xd5c08980f28033 0x76c158821081e7 0x147449c8d5a8227 0x246425f891283a7))) (q (q (w 0x77e55d871083b3 0x3b1a0f0c4bf1219 0x12f411142118002 0x882111c17f02fa) (w 0xdfc1be804b0482 0x133c67980a48097 0x267a052c6810862 0xabc0e442418562)) (q (w 0x3a9449142438552 0x37c0a885990b2a 0x2c1c0c8815b0736 0x3fc0c24151831a) (w 0x5443bd82310b2a 0x634583819102b6 0x33fc1e2899881ff 0x2ef42b4415191c2)))))) (q (q (q (q (q (w 0x5c2118c3c10786 0x3644659425583b6 0x6441e4824304aa 0x2e6a0a8c1510462) (w 0x33fa118cd8509ce 0x290c00480ff0832 0x5440c6868d02b2 0x5662d9823081ff)) (q (w 0x63407f82b319fe 0x3fc583819081ff 0x2d7a07fc18d02a2 0x3ec25341518d1e) (w 0x25401a8cd684ab 0x23e000808e812b 0x145c0b18cf31391 0x9f6345843716fa))) (q (q (w 0x12cc25a8487155d 0xb260b180010d16 0x2a6a16dc1771291 0x6c000855b04fa) (w 0x9f43b182c884fb 0x74c637427d8036 0x31f2164c60b0cfe 0x238a171c11b06ca)) (q (w 0x1ae455188db1ae2 0x201c3f889b513c6 0xb8c0c889a7100a 0x23942ad8c6d0b66) (w 0x4c13e88e70592 0x23741db83bb0b02 0x23a46cf88c70052 0x1adc73f42e59396)))) (q (q (q (w 0x238c3c088df12f2 0xbac2ad877085d7 0x28b43e485c110ae 0x1ea42c0801311c6) (w 0xb9413e8cd911ce 0x272c47488e50f02 0x34740b189c885d7 0x156c5be42ed8a2e)) (q (w 0x391c46d42ed85da 0x239c2e088350d72 0x16f43d185a71106 0x23a43c087a90026) (w 0xb9413e8cd91396 0xbb44f78d9f118e 0x9f416488e505d6 0x190c6ca42e59396))) (q (q (w 0x1cac5a3866885d7 0x2e6c1f042ed8ef6 0xc343bd872d059e 0x1c0c3ad8753081a) (w 0x27a416742ef8412 0x2de41048ea51dc2 0x272c1778d450216 0x237a167c6110c16)) (q (w 0x148441582ef8942 0xa9c46b8ea91c56 0x175c06384b90516 0x221c46d42f58baa) (w 0x23744718cd9118e 0x207218bcea90776 0xa2c0db831706ca 0xc8606382cb031a))))) (q (q (q (q (w 0x179c0f286a3131d 0x3a62191c2cb038e 0x37d4144826318f6 0xc840d3832315de) (w 0x133421482510386 0x1de430480c70596 0x1754394875b0bae 0x9743ac872b0ef6)) (q (w 0x23bc471432184b2 0xc843f582f48647 0x1cac3048429099a 0x1d643bd85d50e52) (w 0x33b217ac25904ba 0xbd42b2832188ae 0x1d6c3ac877b0baa 0xc5a192c25904ba))) (q (q (w 0x77c2098375034e 0x71c145832502c6 0x1cac39486090386 0xbd419085d7031a) (w 0x1d6c3ac877b0baa 0xb2a0efc25904ba 0xc840ef8029131e 0x1cac2f3875b05ea)) (q (w 0x17542eb80c70e52 0x96412e87590ef6 0x2b743528564818f 0x1d643bd85d5018e) (w 0x272a063c25904ba 0x39ec2d98bff086a 0x31c2c9825904ba 0x77e3e685b0818f)))) (q (q (q (w 0x38d2165c467093d 0xc3c0a242f58c8a 0x3394189430f8296 0x1bac57443138ef6) (w 0xc8610d894e862f 0x2372192c05d0931 0xb6e00983bb05b6 0x2bf2198c4c31695)) (q (w 0x2b46e7829718f6 0xf3c3ac82570732 0x1a6214bc72d0b66 0x2aec6224337852a) (w 0x35842d989cb069f 0xe4c0364297852e 0x3dda14bc3cf052e 0x1f9c4e484b500ba))) (q (q (w 0x1f1c2c48eea86ab 0x123c58643578af2 0xc5c5ee435b953a 0x38c21afcd5f13ea) (w 0xc6c202436b8b96 0x169c4758825100a 0xc6e1d5821b063a 0x168a18ec7831109)) (q (w 0x1de43ab86d90a2e 0xe463428e5e86eb 0x1ec21afc1bb06bd 0xe4e7098a9d03fa) (w 0x3ada1cec1990af5 0x11cc31843b9841e 0xf867bb8437077f 0x3cea1f2c42f1315)))))))) (q (q (q (q (q (q (q (w 0x8361a08343041a 0x2eb4616833f0871 0xcfe0f480030b6e 0x8c21f4c0051dc9) (w 0xc7b641ab8356 0x103614a88ec87ef 0x3b1c24d800101e9 0x13842ed442f9baa)) (q (w 0x10c2219c5b30863 0x15742d98195031a 0x652218cbfb0322 0x15740c6811b0866) (w 0x10ce014819117f6 0x10f614a86750da9 0x18e2230c1c51571 0x1acc10f44698cda))) (q (q (w 0x193223ac72d078e 0x213c472447b925e 0x366c46e448591d2 0x2de409f44a391ca) (w 0xa8c48b413f8972 0x271c60044a5915e 0x45c5842b089a 0x284c2158cdd0cfe)) (q (w 0xd6c6318b9516c2 0x1cbc63444b58c16 0x25d43628b2e897b 0x81425e81c90556) (w 0x3bec5b08c071426 0x1db40de44bd8c16 0x13661bb86fd11ce 0x179426c887706d5)))) (q (q (q (w 0x27fc68a85630ab6 0x1554305867f03a6 0x425a84bd0abe 0x136618c86fd11ce) (w 0x19fc26c87ad0bf9 0x1bf447384b50c16 0x27fc0de44d98632 0x345426c82b503a6)) (q (w 0x156c2af85630aaa 0x1db430584b5097a 0x1bf447383190002 0x10aa0dec67f06ee) (w 0x39468c44bd8bba 0x2a946b28d0a89b3 0x10dc00084ad06aa 0x24e43ba44ad8036))) (q (q (w 0x19fc00d84ad099e 0x185c618871089c3 0x12f621b84bc89eb 0x128227fc68d19cd) (w 0x9e60428279191a 0x13ba285c8211c5d 0x179c62f869f0952 0x8945cb8d4f0e62)) (q (w 0x8945e68b970186 0x1aa43568e59091e 0x340c20c40c38d06 0x1cdc30580c289df) (w 0x27545e68f808187 0x3da40ef45158836 0x1e9a0efc927123e 0x8cc344846907f2))))) (q (q (q (q (w 0x1cb44fc43f98e66 0x147e2f3897488d3 0x14862eb8af31575 0x21aa295ce8d1b7d) (w 0xd4c36a45378c16 0xad406145398522 0x3984589870a8187 0x32422a2c77b0466)) (q (w 0x1ccc58945658e66 0xab475a45698466 0xe8c20c8417054e 0x70c1018e78855b) (w 0x15ee21f83ba8ad7 0x91611282970489 0x27822cac77b1a8d 0x66472d4599860a))) (q (q (w 0x305c031891a8333 0x16a63058bda8b47 0x17ea2d8c1e51935 0x12a6586860b0952) (w 0x16d655d84cd1a2d 0x156c06382ed059d 0xb3e74383e2818f 0x23720a4c1490c75)) (q (w 0x142c23842ed8052 0x171e3458e008a17 0x1f5a052c4270149 0xd7a2f9c6771b5a) (w 0x166c2eb45f79aa6 0x33047558e448c2f 0x30a4555812114a6 0xa400d8e7b062e)))) (q (q (q (w 0x310c2784317878e 0x239a315c48d0b66 0x16144f643918722 0x1c7c45f46338b06) (w 0x1e1c21f88c28c6b 0x3dfa31bc783118a 0x34ba31cc6551022 0x20ac25046418002)) (q (w 0x18de31b88be8c93 0xa420b894b0831 0x1e1c6e94655878e 0x198646b843f1d66) (w 0x147e51c86b10a3d 0x32441af83171395 0x176459e8da70ab6 0x16cc014872d078e))) (q (q (w 0x24243c18d7a862f 0x86c13383bb0cc2 0x1ac4164466191c6 0x11345098bfe8cd3) (w 0x164c4e585cd08ae 0x16cc6a88af50b66 0x173632a81c88b27 0x26ac164c01b0591)) (q (w 0x164c4ce85b30bae 0xc0c36446558ab6 0x2ac400d8f751ad2 0x16cc2ed8acf0bae) (w 0x164c2ad86550776 0x1e0428f890c8cab 0xa42c986551af6 0x238c10d82670776)))))) (q (q (q (q (q (w 0x2f347b58e908a3f 0x1b0c64845938776 0x1cb41e38da70832 0x147c33085930112) (w 0x147e10983bb0052 0x318c1ba85e91425 0x39ec6af849302e6 0x369c64886410dd6)) (q (w 0x22439683c71502 0xeea0b9c3bb0052 0x1e044724317862e 0x164e39888e686eb) (w 0x29121bac37511d1 0xdd232ac3bb0ab6 0x147c1098173062e 0xc5e471821b11b6))) (q (q (w 0x10fc152851f0b92 0xeea18bc3bb062e 0x18dc1dd451f9ca6 0xb0418281c88c6f) (w 0x34ac77e83bb0576 0xaee1dd82c10576 0x3cdc6e142c186ea 0xa436182f106d2)) (q (w 0xb0415d82670776 0x156c6b6816c8cc3 0x359c18586c3167a 0xeec01486610e5a) (w 0x5b616085b30576 0x32446eb80071b81 0xa43968d671b4e 0x1c2a330c6c30776)))) (q (q (q (w 0xbc437b8369142e 0xa40b686c30cc2 0xb0415d82670776 0x318c000854282db) (w 0x5cc0fb898501da 0x357c73d84931d56 0xeec1b78029060a 0x150c3be8c5882e7)) (q (w 0x33944c387050e06 0x35b439689c10392 0x5cc2f382f105e6 0x99c014857b06de) (w 0xeec20a83050832 0x339457e417382da 0xbc41798d6d0e5a 0x16cc18283bb0052))) (q (q (w 0x357c2e785f683ef 0x10540b981f70577 0x5ce0b683bb0832 0x106415285c906e9) (w 0x5b60b9816d0776 0x2bf20b9cc0b0a85 0xe2468c80e501da 0x5b41dd80291742)) (q (w 0x1b3c2f7870881cb 0x7de2ad8afd0a8e 0x7240fb83c309b1 0xeec014855b148a) (w 0x34d417841f7860e 0xc1c1dd802903ee 0x2e02072c0e502da 0xf1c18382f1081e))))) (q (q (q (q (w 0x3a241dd802902da 0xeec07283d90392 0xeea072c16d060e 0x104412c81c90f72) (w 0x5b418383bb01ca 0xddc06e40e58b66 0x24243c1891081bb 0xeec2e5851e83ef)) (q (w 0x172c0e442c182da 0xb040fb80dd07ae 0x5b418383bb0af6 0x1bac41d40dd81ca) (w 0xf1c1ec82f103ef 0xc1c1dd80290112 0x2260b680e501ba 0x182c4ba88770bcd))) (q (q (w 0x12d42f340dd8052 0xa44ba80dd06d6 0x236a072c2670776 0x10fc072416d8f56) (w 0xf1c43f40e58776 0x1edc7b142c18e5a 0xbce69788e685e3 0x11a410f84751569)) (q (w 0x21fc4c387050efa 0xeec3bc85d90f1e 0x26ec34e421f8efa 0x9bc15d87df11ce) (w 0x236423288c702aa 0x17640da821f11b6 0xa43b287610eba 0x394044831704ce)))) (q (q (q (w 0x106420a87790efa 0x394500421f8776 0x1e3a10fc21f060f 0x2422234c779187e) (w 0x239a23ac90d0f0e 0x236416c84d98d86 0xa43ae87b70706 0x1df41dd87790bb2)) (q (w 0x1f7c4dd80e511b6 0xc5c3b2828b04de 0x22410f84690ec2 0xdd41dd830704ce) (w 0x3941ba408981ca 0x72432a8306843f 0x22410f83d507b2 0x1a2c71540898776))) (q (q (w 0x22420b821f836a 0xdd2234c3bb06de 0x1ee228fce2b0666 0x106a208c3bb0822) (w 0xdbc2348411043e 0x369a208c0890776 0xeec0e4846987aa 0xdd4208877901ca)) (q (w 0x2d6c28f441181ca 0xdd41dd821f0776 0x280407280890822 0x3d542fe408981ca) (w 0x87c063877e843f 0x1b0c2f383070b66 0x39413383bb0052 0x2b6c34b40c78112))))))) (q (q (q (q (q (q (w 0x55432184b90706 0x2394172875b0baa 0x39418b87610eba 0x316430282d90b66) (w 0x1ac42f3808904ce 0x231c23283bb0052 0x316430887070e06 0x22407282670052)) (q (w 0x1ac42f383bb06de 0x10640d681b5082a 0x34ba063c3bb018e 0x31c46d421f8b66) (w 0x59c044821f11ce 0x1482063c3070112 0x16cc0da8d511c5a 0xa406388d882cf))) (q (q (w 0xa446c40c78776 0x26cc400421f8776 0x12e4232851f11be 0xc5c3b283331aa2) (w 0x1c2a199c5b301ca 0x724309877f0e92 0xf541ec8089081e 0xccc2d983bb018e)) (q (w 0x43c0438a768667 0x9cc1478349001e 0x72c13687ab065e 0x1d843af86130bfa) (w 0xb6404483170eca 0x394458800f83da 0x1e1c00788ac810f 0x158c5a8400f810e)))) (q (q (q (w 0x1f843ce800f0c6e 0xb641be87f70fea 0x179c19984750392 0xc5c3ae81f711ce) (w 0xf641d1808901ca 0xeec06383c707aa 0x59c1dd400f843e 0x3941ba8307001e)) (q (w 0x36cc6378552801f 0x1cbc395877b0c16 0x5243324087801e 0x14fc129825f0bd6) (w 0x1efc15c85170832 0x317c364862b0856 0x35a463689cd1562 0x175c56785db158e))) (q (q (w 0x1cbc04383bb0ab6 0x3c3bd87790e56 0x21c5ef800e810f 0xdd465f800e810f) (w 0x3e2d980870b92 0xeec00783711439 0x21e4ca88e6801f 0xeec21f800f0549)) (q (w 0x3512007c00f1402 0x29ea044c55b06d2 0x31e2d987470dea 0x3961dd843f1401) (w 0x3940078cb311ad 0x5b43fe87d6821f 0x17f42fd81cb085a 0x31c2ea88df0972))))) (q (q (q (q (w 0xd142d987030e8e 0x236447385e711c6 0xaec12287790052 0x235c4ef810f1be2) (w 0x31e07283bb001e 0x13c414281071535 0x1d6c2ea866304ae 0x16cc21f861105ca)) (q (w 0x277c3bc81b5054e 0x3941dd800f11ae 0x31e08780c70e12 0x1c142e786630eb5) (w 0x277c6f880c71576 0x39400788d70776 0x3d1c04481c8818f 0xeec00788d701ca))) (q (q (w 0x3512063c0c70113 0x41e32c80e598c6 0x5e405e84870101 0x9944c0863d0eb2) (w 0xa9c114865b050a 0x1a24395808913be 0xeec00788d7018e 0x10fc2d98a008103)) (q (w 0x3c46b8f930776 0x1a3446b40898e56 0x7dc2f38626817b 0xf6400788d70392) (w 0x2241dd808107aa 0x106428a88f88103 0x235c15a83748113 0x3e04083bb001e)))) (q (q (q (w 0x2efa063c08106e9 0xeec20d84191d0e 0xa92007c0c7001e 0x204063800f0b92) (w 0x20651682da801f 0x313c2d9801b0acd 0x6440ca818d0aba 0x301c0e440c797f6)) (q (w 0x278c30e410f97d2 0x22ea0a4c00f106a 0x3fc487416d8c6a 0x266431c890e81ff) (w 0x236a0bcc5b9031a 0x6d646e88e9080a 0x128a0f6c77d13a1 0x23a445088db0336))) (q (q (w 0x1a6a0fbc8b711ba 0x87e0078673147a 0x66e450819b116d 0x7d416c83470095) (w 0x7d6155897c8097 0x38aa122c0911645 0x281c473425f9afa 0x9ce2b1814684db)) (q (w 0x1cb4234810703f1 0x1bbc473410786d2 0xa3e36d88e683f3 0x239a152c72f11cd) (w 0x1ac437d42bb8bca 0xc1e4bd88e685b7 0x239a18bc6b10bcd 0x1b4447343338dae)))))) (q (q (q (q (q (w 0xdbe36588e68693 0x141a1bac00f0815 0x3c0be43838d62 0x5fe007817e82fb) (w 0x239a1ddc72911cd 0x140447343d58dd6 0x102e28288e6880b 0x1a62207c6cf11cd)) (q (w 0x3c3494411801e 0x11d6007873c88d3 0x1a52251c00f0e85 0x3c0e74501801e) (w 0x9260078248839f 0x239a282c6b10e69 0x1bb447342e985d2 0x101e00784068a0f))) (q (q (w 0x268228ac00f0d35 0x3c4f5451f801e 0x154e3588ac08a43 0x239a2bcc00f0af1) (w 0x3c58f457b962a 0x15fe007857e8b93 0x239a2e7cb6511cd 0x2b3447345d5962e)) (q (w 0x17963588bfe8bb3 0x239a2f3cb9511cd 0x3c2d3461d9732 0x16b600785ac8b4f) (w 0x16f231acbf311cd 0x3c2df45bd801e 0x170600785c08b7f 0x17422e1c00f0b85)))) (q (q (q (w 0x3c44745d1801e 0x18f600786b88c6f 0x31ba32ac00f0e75 0x1ac462246618d62) (w 0x19b63588c5e8ccb 0x239a340c6b11885 0x328447346939a22 0x1a5e3588cfc8d2b)) (q (w 0x332a34ccda511cd 0x1ac462d469b8d62 0x1a8e43a88e68d3b 0x239a352c00f0f8d) (w 0x1ac463646a9978a 0x1ace35889c28d5b 0x239a35bc00f1d71 0x3c44c46b9940a))) (q (q (w 0x13602688e68d87 0x239a036c06d11cd 0x2d5c47346c59cf6 0x181e35886068d93) (w 0x239a365c79111cd 0x3c46846cd9bca 0x1b4600788ea8d9f 0x239a36bc00f1291)) (q (w 0x2d5447346d99abe 0x1b76007894c8db7 0x239a2c6c58d11cd 0x39c447346df9d0a) (w 0x1b9e0078a6a8dc3 0x29f223fc00f08fd 0x3c10e46eb801e 0x1bb635888cc843b))))) (q (q (q (q (w 0x4b2377c00f18fd 0x1ac44d4412d801e 0x1bee3588e248de7 0x239a382c00f1135) (w 0x3c3ee45d38ba6 0x1c8e3588a6e8e3f 0x10e2394c6b1183d 0x1ac438e44398d62)) (q (w 0x6e00d88e68e3b 0x239a397c8a911cd 0x5ec47347318f8a 0x8ee007823a82f7) (w 0x5a39ac00f12f1 0x11a00bc8e7001e 0x3c3f24047801e 0x1cf63588ae08e77))) (q (q (w 0x93205ac6b10169 0x1ac46da424d801e 0x1d0656888e68e7f 0x32423a1c6b114b5) (w 0x3c36a47498d62 0x1c9e00787268dab 0x239a2b8c57111cd 0x330447347539426)) (q (w 0x1d763588f3e8eab 0x2492363c00f0d8d 0x21dc473475f801e 0x1d8e0078ac88ec3) (w 0x1c5a3b2c00f1bd1 0x3d44734717801e 0x125e24b88e681eb 0x93a335c66b11cd)))) (q (q (q (w 0x1ac408b424f8d62 0x114622888e6822f 0x239a03bc07711cd 0x4ac473438d871a) (w 0x1dae0078b628257 0x30ba3b8c00f13cd 0x1ac469147758d62 0x1e0e3588ec68f03)) (q (w 0x239a3c3c6b11ea5 0x3c360409f813e 0xe3e358838e8d83 0x239a3c7c6b118f5) (w 0x6ec473427d84fa 0xd5e00783568377 0xd3a084c10911cd 0x3c5da434f8d62))) (q (q (w 0x1e4e0078a968f23 0x54a198c00f0661 0x44734153801e 0x88e00782228003) (w 0x239a047c08f11cd 0x3c29c44e189c2 0x12b625688e68a73 0x77a190c00f0641)) (q (w 0x3c21e41df801e 0x15963588564887b 0xfa213cc6b104f1 0x317447343e98d62) (w 0xd7e1af88e68f43 0x35b219bc00f066d 0x12d447347a78d62 0xc6e007831a896b))))))))) (q (q (q (q (q (q (q (q (w 0x6623d4c00f1311 0x1ac40224199801e 0x142e007850a808b 0x239a007c00f0be5) (w 0x1ac431545f38bee 0x18ae32088e68bef 0x239a087c10f11cd 0x23447340c7818e)) (q (w 0x190645189be811b 0x231c470812511c9 0x144a092c8db11ba 0x158c0b9451386ca) (w 0xd944f2837b0236 0x30450141738ef6 0xe0a060c43f056a 0xad404446b1994a))) (q (q (w 0x140c2a940898d06 0x1b3c1c047ad8a86 0x1c6c0aa858b0762 0x35606a884c82ab) (w 0xe0648386771215 0x1de470982750b51 0x1c6e33c88d68d9f 0x239447089530821)) (q (w 0x37240b281868f5f 0x1ece0d784c882cb 0x111e20884470a01 0x13e43bd842d0a91) (w 0x214c4a947b9821a 0x1a942bc8589118e 0x1bf447f47bf8e26 0x172625f88930b92)))) (q (q (q (w 0x1efe1dd86fd0f7d 0x172648085c911f5 0x3aa41dd87130f7e 0x1efe00988e10e56) (w 0x1efe3df818d1a81 0x1c4c37e8f850d49 0xfcc3958ea90776 0x33fc47085c90e5a)) (q (w 0x3aa41a087bf07e6 0x184c383842d0a6a 0x156c2fe86031bde 0x1de4389854b0ac6) (w 0x1cac1dd83170e5a 0xfce16c857e8683 0x10522e4c2d902a5 0x3a3c1b481b90566))) (q (q (w 0xc0c37481c88f7f 0x9641f1430392b6 0x1914233875e87c7 0x1f166e881c88ebf) (w 0x2323e3cc8313ba 0x6340ac47c98ade 0x1f762d981aa8f9b 0x34cc0d68edf1421)) (q (w 0x385c5e847df835a 0x1f962ad8bd08fc7 0x1f9e2c387190d85 0x1ec2270c4e10375) (w 0x1fae0e18a9d0556 0xc6465387f5862e 0x1fde1ef865f0d8a 0x15440f580031ded))))) (q (q (q (q (w 0xaac3a383170176 0x2a745b087eb17de 0x115424d8be90cfe 0x197c36281c30632) (w 0x2fa205dc7f707be 0x2ee3fb80bb1272 0xc641dd872b0fe9 0x139468241c38cbe)) (q (w 0x3a1c18b83e50eb2 0x197c3f5860b1d9a 0x13840e180bb0632 0xcb400a832a8177) (w 0x2c60588e06802b 0x70e15e807901a5 0x1172196c43f17f5 0x33fc4e9803b0386))) (q (q (w 0x167c215818d1c0e 0x70e21f832d0b3a 0xb643f78c270655 0x28b446d85bd0856) (w 0x105c18b86fd068a 0x1de439683bb0e56 0x4c0e1818d0e26 0x167c2ce802911b2)) (q (w 0x2e409a432d87b6 0x1b040e4810d09f2 0x81437183110afe 0x106420b8d67068a) (w 0xb641ed859f031a 0xa446c80130dfa 0xf961c381c3145a 0x115663186110ea5)))) (q (q (q (w 0x6344ee87c51f41 0x2e605c8d4289c3 0x115226cc4d90831 0x10ac19688db07ca) (w 0x17321f2c59d0b3e 0x105c6b382050622 0x70c0c683e50832 0x1382196c32d07b6)) (q (w 0x63446b8b070162 0x3b240f543e587b6 0x243c39f88df012e 0x152c2b0845b0b5e) (w 0xa40c685e50d02 0x63405c84350f06 0x2394133842b0b02 0xf94014898d0026))) (q (q (w 0x16740e1832d1d9e 0x166c47083db0b3e 0x248a05cc59b19fe 0x165c172818f09ce) (w 0x2382196c0b9031a 0x2e419683e59332 0x165c2d9834e8173 0xcb670f89cb1c3e)) (q (w 0x16cc1a7c56d05c9 0x340222ac32d0172 0x116e58389df1ba2 0x343446d83a31f45) (w 0x2fec1b3871489c3 0x139605c832d08aa 0xae4273c3710839 0x13841d084e50392)))))) (q (q (q (q (q (w 0x235c33a85bd0f46 0x239446d82d908b6 0x1bf40098d0d0e3a 0x70c5fd802911b2) (w 0xcb405c818d08aa 0x84c6ed832a8173 0x1e7454986c707fe 0x1bf42e089bb0b7e)) (q (w 0x19cc486432d85b2 0x1eac3dd837c8743 0x8cc18b445b85b2 0xde01b814289c3) (w 0xaac77d8cf716c1 0x188c57744e58562 0x7f417386f28aa3 0x542163c2c7157e))) (q (q (w 0x14820a8caf109c2 0x232c48e44e19106 0x278c2e04521825e 0xfa22bfc6711546) (w 0x1604279411f823e 0x165e6748e0687d3 0x32fc39e8a630bc9 0x1744e484370b72)) (q (w 0x842db852f0012 0x181439d459b81ce 0x348467181cb11ca 0xc5a2cec0131bde) (w 0x272425c859d0b36 0xa4c010800900ba 0x235c450802911ba 0x166e04280e71e46)))) (q (q (q (w 0x3d403b82f30339 0x14bc4e484b90b36 0xa446e81a10d16 0x126c004805d1142) (w 0x1de07380210b6e 0x28c408882351459 0x58c67a41119e46 0x337a0d0c52f0b6e)) (q (w 0x44446b459b868a 0x10bc00986d5087a 0x23942db802911ba 0x1db4710896e8223) (w 0x66c113859b0222 0x23946c684b909b6 0x68428c8517153e 0x46c01488dd0026))) (q (q (w 0x39c29784c50012 0x24c694838e8223 0x16dc67a8b6109ee 0x109c21484050a32) (w 0x39c26280090222 0x258419d41a18a5e 0x33d2052c5b7014a 0x1d4a19dc5b709ae)) (q (w 0x254c0fb8cf508ae 0xe0c47187410676 0x11cc03180610856 0x44447085b708de) (w 0x684052811b0052 0x39c29784c50012 0x1dc55640638a76 0x1de031811111c2))))) (q (q (q (q (w 0x29604984d7095d 0x240d0806300ee 0x39c29784c50a76 0x1de302851480c7) (w 0x44602b80610305 0x24120d0c1a315cd 0x2382097c521025e 0x228447284850996)) (q (w 0xaec6f541f791c6 0x46434385b707c2 0xcee29d852f00c6 0xcec09080270721) (w 0xcee29d806301ce 0x2d821c7c5b707c1 0x298c67a43918f1e 0x39c2db85e50722))) (q (q (w 0xe46297853b0676 0x37ba1f0c0e713e1 0x19d47cb44279c32 0x1bf447488e515f2) (w 0x12dc213801308c6 0x1a1c40784dd0042 0xe4471b83e10242 0x363c03188d901ce)) (q (w 0x14bc29d85e50852 0x238427c833b0b6e 0x14ec2db839112aa 0x2bec25e40218d0e) (w 0x14bc1aa8d8f1536 0xcee2db868b0a76 0x115c671836f0e11 0x101434585b7097a)))) (q (q (q (w 0x17b40ff870e8723 0xe8c1cf41eb83d6 0x3d9447483f51546 0x123443285cf13c6) (w 0x18142158515091e 0xdbc0f5860115f6 0x37cc23283490666 0x164791805b11ae)) (q (w 0xcec0018391010a 0x133c26b8a2d11ca 0x238c03180e7080a 0xd5425c88e10042) (w 0x16dc345853b0a5e 0x276c396812483d7 0x12147a581a1171a 0xe1c0098a2d14c6))) (q (q (w 0x1a5c25c868b11c6 0x18c40308d210852 0x80c0908df31e46 0x17ec6ec80270c0a) (w 0x330c28d85171bde 0xd540f585e5062e 0x16dc03180e70d16 0x86010853b0a5e)) (q (w 0x9e0c6811117f5 0x11bc02b8f390855 0x15e26b8093014a 0x11e2052c52f1535) (w 0x2ab2088c4af107a 0x16dc08884cd08f2 0x8429d852f1536 0x37bc70c8d888223))))))) (q (q (q (q (q (q (w 0x1a1c05284b70bba 0x14ec2db8d8f0222 0x16dc2978cf4814b 0x45c09d8bd08223) (w 0x4440b184050a2e 0xc09080210a5e 0x860738063014a 0x132c55388450495)) (q (w 0x14d42ab895880c7 0x845be40a58b6e 0xc073c1210ac6 0x158c09041118052) (w 0x31dc08bc0290006 0x83c01480030242 0x58e1c1801a824b 0x60403783b918ed))) (q (q (w 0x4840d281251832 0x49608b80290006 0x4940a68133139d 0xa40018121034a) (w 0x16cc0054125822e 0x7ae4ec85bc8267 0x121c215813309a9 0x1494051818700ca)) (q (w 0x1074153807304a2 0x312c0c34073834a 0x82463b40a380ea 0x69420e80730392) (w 0x40409c81170222 0xc09081250206 0x291460c40738052 0x31da039c073022e)))) (q (q (q (w 0x5d44e7814d041e 0x4460d283d71832 0xa400183710241 0x45c03981111622) (w 0x1ce01480030242 0x722088c78307e5 0x476a41179d7a 0x4ce37e81258b26)) (q (w 0x350a09cc1a50f8d 0x37120a6c76f00ce 0x23a46618953145a 0x1ccc39685930112) (w 0x231c0dc814d0e26 0x22607f88e10052 0x105424a83171ce5 0x56c1e282770e62))) (q (q (w 0x3c8c34780130112 0x1f9a04ec099013a 0x387c0618953145a 0x164c3d988e91986) (w 0x238401487330e5a 0x19342f6802282eb 0x25b41fc85691b9e 0x210c52c8aa711c6)) (q (w 0x254c08388e9113e 0x6bc0e4828b11ca 0x5347a384151406 0x4e479e817500ce) (w 0x1a3c133801306e2 0xba0a6c8e111b6 0x254c574809d0566 0x1f9c371854b1f0a))))) (q (q (q (q (w 0x390c516831d1032 0x23a466180af0186 0x1de4399872d0b26 0x238401480130e26) (w 0x1efc1de402f81fe 0x19c7a382b31f4a 0x87c46f409d805e 0x15147a6860502a2)) (q (w 0x24cc4718541092a 0x23a43bf81330e32 0x41c14588e512a6 0x2efc0e484151406) (w 0x2364009876f0112 0x19c7a388e10052 0xbe346809d005e 0x164464986051325))) (q (q (w 0x634472810711d2 0x105c50181c90516 0x237c0338f47082a 0x4e40a68f3d118e) (w 0x238446d802f06e2 0x2a7406e836a805f 0x106c4ea811680cf 0x845f3408993ba)) (q (w 0x276631802196fa 0x3ca43a640c39a26 0x37633f860f1b9a 0xad406089f3177d) (w 0x41e2ad802081ff 0xaec01086990f15 0x45e2db82a50d0e 0x37fa099c3bb1965)))) (q (q (q (w 0x17d4315414d8cae 0x315c01041518bb2 0x6e609f875e82eb 0x1b220d7c1af18d5) (w 0x15478e420f8002 0x1ccc18b405580be 0x7740e442518b26 0x1b41e483cd1e9a)) (q (w 0x6440d5819a80db 0x140c07e41ab99fe 0x168428b813481fb 0x66e0cd88dc826b) (w 0x11d20cec9530339 0x7762c386d31336 0x2e5a13bc9e308e9 0x1dec035814d0956))) (q (q (w 0x3a0a6c2290efa 0x4c2dd86330882 0x80e10182e6854f 0x3bb216ec2dd0fe5) (w 0x6c36c433389ae 0x2ab43458db88677 0xd562b180208693 0x69c7ca820b028d)) (q (w 0x1592105c0fb0aba 0x98a116c3cd045a 0x34c21b5c9631c82 0x1a142c682bb00c2) (w 0x7ac3de4061846e 0x4c46b892d11e6 0x37cc27c8bf083d7 0x27e04f857a86df)))))) (q (q (q (q (q (w 0x1c002815b1dd1 0x109422c89228723 0x82e7ca820b007e 0x21a1cfc5b31aa1) (w 0x102c07740878776 0x9c6009827081df 0xdd2137c01304dd 0x4c20443758026)) (q (w 0xf160098406877b 0xcba195c0130655 0x4c2bc432f8026 0xfce0098af887c3) (w 0x169a1fac0131031 0x4c2d743f98026 0x102600985bc880f 0x1702205c0130b7d))) (q (q (w 0x4c2e144278026 0x115e00985d0885f 0x1d4222cc0130c6d 0x4c352446f8026) (w 0x121600986c288f3 0x42024c0130091 0x4c46040118026 0x12be00989328957)) (q (w 0xe2a25bc0130dad 0x4c23f438b8026 0x4b6009812c88ff 0x8ea262c0131125) (w 0x4c5d9423b8026 0x133600989a68997 0x21e2267c0130da9 0x4c3c244f78026)))) (q (q (q (w 0x146600987628a07 0x371228dc0130e2d 0x4c36045218026 0xd5e00983568a4b) (w 0x1e4a29ac0130f21 0x4c29c45458026 0x77e00981de8a73 0xc7221ec0130879)) (q (w 0x4c18d431d8026 0xe76009839c8637 0x1ea20ccc0130331 0x4c10f45658026) (w 0x3e009800e843f 0x7da2b4c0130c81 0x4c08841f78026 0xcb6009832c8223))) (q (q (w 0x15fa2bcc0130fcd 0x4c53c457b8026 0x4e00980148aff 0x1d0200ac0210035) (w 0x16cc57e406d80da 0x167600086928b37 0xb2a039c00700e5 0x19cc19842cb8cee)) (q (w 0xbd633882f48663 0x1f7a2d3c6891811 0xa409845af8b66 0x1162d980448263) (w 0x12a22d4c67f0b51 0x1bf42e444a98d16 0x8b60e3822c8b77 0xfc22dec2431d35))))) (q (q (q (q (w 0x1a3c01143f18d22 0xe361dd838c8047 0x1aa028c00700a1 0x1a2c25e406b8d06) (w 0x843c08aa8897b 0x2c741ac8b928b7f 0x23a43f688c68b83 0x148447445c391ba)) (q (w 0x150a290c8e1118e 0x1de431f45c98ac6 0x22c13745cd8c76 0x7945d845d18526) (w 0x134095833c8bb3 0x407a404d85d2 0x27bc07f8a3281eb 0xacc33782870132))) (q (q (w 0x2fd40ed8c188257 0x306429545ed93de 0x17b404c828503b6 0xf9409582b30cde) (w 0x16e40c68cff121e 0x14dc472412b8246 0x48c67f890f11be 0x4ac46b86750cf6)) (q (w 0x320c481412b8b72 0x16e4487818d10e2 0x19d409c88d683b7 0x16e448781db11ca) (w 0x76e2dc8e07189a 0x22295c2bb0d99 0x13767b384dd012e 0xd40f381190059)))) (q (q (q (w 0x5b421b83bf0012 0x19d446b85b90256 0x33ac0ed84dd11ca 0xbe4004412b83b6) (w 0x76c33988e5056e 0x4ac46f867b11ae 0x19ec46b83ef02db 0x2a7217cc12b11be)) (q (w 0x79c14182f90c5e 0x239415b8e9d02da 0x237c33d867311ae 0x4ae0ed866f0256) (w 0x51a0b6c3731db5 0x23642b1811b06ca 0x238c354818d043a 0x38e4769810310c2))) (q (q (w 0x23a42c386730d22 0x10a424d800708ee 0xeac46e41db91b6 0x76e47488db03b6) (w 0x344141c06f0011 0x38e4769818d019e 0x3462dc8e071d3a 0x2d8479786f90391)) (q (w 0x46414180c885f3 0x155c05981451d3a 0x3b4c01c84e30206 0x16e470382b11c72) (w 0x274c0684145831a 0x51405985b91c0e 0x3b4c71c803909c6 0x16e40c682b11c0e)))))))) (q (q (q (q (q (q (q (w 0xa0e03488d8828b 0xac62c08759015d 0x73c25c8be91f09 0x72412c825d0562) (w 0xdd440589a506b2 0xa446e88e1068a 0x3e447c243bf8516 0x72223bc8df0982)) (q (w 0x9e429e85c1161e 0x330c01482c7145e 0x27bc64984850c0a 0x84400088e51f0a) (w 0x16cc47085b711be 0x9e641f8a090516 0x182c12785331639 0xd14000845d1df6))) (q (q (w 0xa2c01488dd06ea 0xd345b588b6858f 0xad446e8375068a 0x330c1fc867b11ae) (w 0x203413c82c711b2 0x8440008849107e 0x9e614585b711be 0xb1e46c8cc31101)) (q (w 0x22dc16383bf1df5 0x235c00588dd0cf6 0x228415b82c50586 0x73c2a584c11f0a) (w 0x43bd827902fe 0x23842db88df0422 0x93a0bfc28b0b66 0x71c3058be9001a)))) (q (q (q (w 0x1f5c135804884f3 0x107c221864f0942 0x1e5442f87d3049a 0x2c45b83530f36) (w 0xef417d82670996 0x1c442998ef50822 0x9e44728c930c0a 0x16dc46f80010ef6)) (q (w 0x21244ec880d047e 0x210c52c883f1412 0xc642d988e1039e 0x1261a2802911ba) (w 0x27bc33d806b11ad 0xbb211fc8df1466 0x330c024824d86ea 0x2124406823f090a))) (q (q (w 0x1dec0bf8477039e 0x238410885b70002 0xac20bfc28b0b66 0x1bb2135c25904ba) (w 0xf740e4820503fa 0x14f4300427987a2 0x72405f81fd0412 0x9ac13c85950efa)) (q (w 0x44708589118e 0x5fc05785810ef6 0x194c4f741fd8b66 0x38cc3d742799466) (w 0x22da1dfc28b10a6 0xefc46e82c71326 0x231c14581c90412 0x382c32188e10b12))))) (q (q (q (q (w 0x218c13585810eae 0x1dec158827907f2 0x7f4661817f015e 0x8442d985b70002) (w 0x5fc05785810b2a 0x44c46b42798b66 0x19ec10282070412 0xf7425b81c913de)) (q (w 0x330c13c83a31346 0x1624463826b03fa 0xa2c0bf80af0b0e 0x237c10880010ef6) (w 0x44e2d988e10b6e 0x5fe5198cfb13dd 0x12dc1ce8b2b1985 0xc4c1ac833c83fb))) (q (q (w 0x7160e28cc31e76 0x7140cc845d1f09 0x7f41d183a911b6 0x5fc47088c70b12) (w 0x16cc00082110226 0x167c07241c58b6e 0xd14072c3dd0b2a 0x330c1ac80e483fb)) (q (w 0x5fc0e281fd099e 0x16dc00082110226 0x7162998c1281cb 0x714388820319a9) (w 0x3e1403b41c586c6 0x218c1a2899311ca 0xfe426788b708ba 0x7240e28cc3058e)))) (q (q (q (w 0x44c0bf88e101ca 0x16dc2d980010422 0x396224842280ef 0x87c24284830a1e) (w 0x330c16383f9098a 0x87c1a28ab683fb 0x7ea101c4cf098a 0xdd43a582fb0892)) (q (w 0x7ee402883f077a 0x162415883df118d 0x269420884f30c86 0x2384404880b14b2) (w 0xc5c6028b8c840f 0xac42c0865b0cc6 0xef41ba83a30092 0x23947c281fd040e))) (q (q (w 0x1dec0bf8077126e 0x237c10880010efa 0x44c2d988e10b6e 0x10444d18a988093) (w 0x16042c48863118e 0x3e144f7848507f2 0xa7203bc73711ca 0x1dc0bfc77d0ef6)) (q (w 0x12446e80291986 0x8442db80010ef6 0x12608985b311c2 0x2efc0178bd50895) (w 0x6a41a2846511ae 0x268c3ac8419082a 0x16042c487ef118e 0x3e144f784850812)))))) (q (q (q (q (q (w 0xa446c8cc302fe 0x2384000877b11ba 0xd1c009402f8e6e 0xe442de407785aa) (w 0xdfc2b9852482ff 0x5fc46d83a505ae 0xa6417b807711b2 0x112431988170f9e)) (q (w 0x1d5c32186e308d2 0xac443187ef0f46 0x231c2c085830b0a 0x66424283f90812) (w 0x235c14f88e1098a 0x1c0c2fe4077852a 0x7241148987062e 0x7945d1836306b2))) (q (q (w 0x1df43bd8cc303da 0x1c4430d856a82ff 0xd140e288d90096 0xf7429a81c911b6) (w 0x1e8c1d183df07a2 0x102403b854b118e 0x235c0bf84c50332 0x3e1411389ef052a)) (q (w 0x43be877b11ca 0xbc1fd88e111be 0x16cc10881130092 0x1df43bd829d0b6e) (w 0xc14034402f8226 0x1df40f28ba315fe 0xd8c12040498226 0x53418b899080d3)))) (q (q (q (w 0x1dc02481c880ef 0x802024c00100d2 0xd643c4406986c6 0x266c0e740778392) (w 0x190c25c86e308ea 0x155454e8b0d16c2 0x228403480771062 0x1df402488d70526)) (q (w 0x23847b281130422 0x237401788e90b66 0x392c46d40498052 0x26bc1d183ab06b2) (w 0x212440684cd1746 0x239414a84f311ae 0x1dec01488dd0092 0x44c2db88df0efa))) (q (q (w 0x23a42d988e11eca 0x2c347c24049805e 0x1de2bc80698972 0xd6c312414d9986) (w 0x44c0ccc31102ff 0x71451f8338838b 0x8fc06ec0dd0392 0x235c0a68a3313de)) (q (w 0x16dc000877d0ef6 0x23a42d988e10226 0x1da0a6c049005e 0x124661814d0cf6) (w 0x44c2db88df0002 0xbc47485b311c2 0xbc43a488da8093 0x204412b8cef04c2))))) (q (q (q (q (w 0xa45df83691142 0x12e426081271072 0x133c2bc842f11ba 0x1de1a288df0ef6) (w 0x1b8c3218277100d 0xbb40bf8a9d06ea 0x16dc00080771986 0x23847b281130422)) (q (w 0x12401788e90b66 0x20341264077868a 0x13cc24288491986 0xd1403b88e51f0a) (w 0xbc7b2804911be 0x16cc000821111c2 0xf44fd40778b6e 0xef40f480090746))) (q (q (w 0x236c406812905ce 0x1240e78b351092 0x23840178f6511d2 0x466182ed00ee) (w 0x238408980690b66 0xc7201ec5b70b66 0x152c321870d0dc6 0xf42bc83e1024e)) (q (w 0x44c10885b700ee 0x23a42d988e11eca 0x37446b403d805e 0x28cc4f7867b047e) (w 0x237c089802f007a 0xbe2db877d0ef6 0xf630580b50671 0x6641ad8c631df5)))) (q (q (q (w 0x1a62cc8de68093 0xd1403bc1cb0655 0x376161874e816b 0x1ba41708f2d0735) (w 0x16002818d0ef6 0x3ec253807b0165 0x7245fd8e070072 0x373c3b980051b7e)) (q (w 0x3a5c017818d0ef6 0x722002c5b30016 0x241218033012a 0x2c0c68bfb1c0e) (w 0xa46df87488067 0x2560c6877b0066 0xb403d827505fd 0xc3c3a18531128a))) (q (q (w 0x46401a80f30286 0x3a745fd80090202 0x1dec04a80b10dd2 0x2c017818d0002) (w 0x387a002c0050b66 0x147288bfb0606 0x16cc005802f031a 0xacc09c8c4c800b)) (q (w 0x2560c68419005b 0xd608c8035061d 0x51c1a28e0f0369 0x152c01a8009022a) (w 0x104432182b1080e 0x330c1fc880510c6 0x844000877b01e6 0x4041458005031a))))))) (w 0x12fc3398bfb0486 0x237c70382b711ca 0x16cc2db800b012a 0x89ce97005e))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1826930),(2,122608164495513),(5,123160269013145),(6,1139548160853156013),(7,4501537037570401755206),(8,747804643834638278270824824872),(9,767611684758361278896310435880),(10,14832828530),(11,75562475943420186382000157),(12,132506923573455),(13,14832746610),(14,842269349062525062),(16,1769679),(17,932341341542989970),(19,67707963380147953391984673),(20,1581239),(21,8265010639266032779297),(22,7121240445803467382817),(23,1826848),(24,1135035762783256687),(25,554664542298654335091130581025),(26,7969808679346279424135),(27,55616823422429918951276679),(30,9298244511514043482227),(32,6789108968389117878408),(34,123709890470003),(35,264948488252753759407003893777),(36,16174719152),(37,427414925912373997432589333134469683879982),(38,846779546632380530),(40,66497856892332171687223435),(41,66497856892333821558685842),(42,56825823015510043947835531),(43,64080706283422559432220811),(48,9298240006265349693554),(49,37783101309056309732311057),(51,9298244510417887436974),(52,100617462079638),(53,9224457533571414220973),(54,842273747042017394),(56,128656887890123),(57,106113409409163),(59,11437733491712637460530),(62,1008903084896878625),(64,594281948101628297487237742624),(65,13825335343),(67,139102315233394),(68,589330187981569445410049884317),(70,118759403757682),(71,113811735601266),(74,7121289985399368458273),(75,999913480378261639),(78,1695948),(79,999901933895573618),(80,134155989328025),(81,507612241893141447603477659787),(82,8781627574014608334990),(85,12550856873),(86,102816619585687),(87,16913268829),(88,123157450194977),(89,7526992244335807979656),(90,11437814583448125759538),(91,5111786262684194522496415139463338),(92,1139532212229529633),(93,139104395567159),(94,1957934),(95,100617193595030),(96,132504104665263),(97,1974479),(99,105563586183201),(102,67707963330605608711839777),(104,62871226962414773035868193),(106,4612100394677042561053),(107,75564763632450092364177562),(110,132505111175313),(114,472926894779105304),(115,932345188558454918),(119,6567734528705788272754),(120,465519862336850895076083253388),(121,824258249356419210),(122,12550291534),(123,37783101309053563100954672),(124,75566645434563579969175720),(126,7859114700806605160595),(127,132506923311279),(131,1843407),(132,13356370553151186288687),(133,139103322153144),(135,1085486271412109426),(136,35667554925196912213024790),(137,1004406082876153994),(139,1058459724100780146),(143,837770147750010995),(146,12550791282),(148,102816686727315),(149,71032583121499591308746785),(150,39881018436209064370942585840151003224),(151,1135012671697158205),(152,869296994677686418),(153,139103321841778),(154,9298167941526768418966),(158,103916198338713),(159,1080984870673580113),(160,309519165923789306921090285597),(162,8892195430875068637217),(164,1032479776197375618801394483226),(168,9335074921229065568370),(169,36876591411765184360210458),(170,114860719424487788259008541),(171,34457669753305356172746779),(172,123705796829329),(176,39216931939441972540383522010923368584),(177,995412080043081874),(178,66497856892333821558620298),(179,139103321989265),(180,824256600088961162),(181,102264984453263),(182,7527032778381721763976),(183,10403111055),(184,103916399558813),(185,138001193033881),(186,14832754890),(187,131951059542065),(188,106113073422369),(189,846779546564911218),(190,1585320401054597152),(191,16376537264),(199,85772108693537),(200,105563586494497),(201,8892402627795620307104),(202,105563586428961),(203,124256559382697),(205,105563317993505),(206,76171181937670411292254240),(207,1558312547454173258),(208,66496713050082214595928203),(213,999904680593596449),(215,106114684493969),(217,134154915651765),(218,11807051219845809373232),(220,39881302513735101681885264126876712974),(221,139102986281074),(222,132499137585207),(224,222104838832168),(225,1139543211910078497),(231,1585320401323032608),(233,8892402627797499715784),(234,14020088508102268952636),(236,8855365002463449587776),(237,41875002495895623362320046741359173658),(238,37783433390988083753320480),(239,579423645832064450287077392410),(240,8855274878243026100282),(245,4868357713407561149992679969783822),(249,472924145463132199),(250,1085496714558021798),(251,76171182126842486362914920),(252,16443154546),(253,8356632562891248499662818132721696),(257,20273120539860895876457109579347918880),(261,4564076999281422881024415974424710),(262,8597025012095827361942),(263,15973834866),(264,1826939),(270,4243246565901516333082),(271,36876591438811523149586480),(272,32038452888361113923944458),(273,123323420671523352985853984),(275,131954281414705),(278,8670811987840976789619),(279,869295894763405457),(280,1013431972687749265),(284,4787193422950786419182440184782988),(285,4501537039220474527770),(286,589330187723269991831885168778),(289,98967926202513),(290,61057211016662830317445259),(292,1585320401323098192),(293,12987070839973862440977),(295,1135034661795692659),(296,16846184635),(298,56826413324833400894414988),(303,7600927852064342925327),(305,113259563843727),(310,129758144053362),(311,11142328842871013457934),(312,11142328842871013425166),(313,828750302635278484),(318,15101304946),(321,801736952080580662),(327,1126034062429274226),(331,1139534413333717165),(338,16846250098),(339,960678347076866879399687561295),(342,106114617442365),(349,15772442738),(352,76473192036149335736828076),(356,1135039612081258696),(357,1504261104783187982),(358,7160225417969444321410521246695504),(359,9298244486225611669684),(365,1135041810500321395),(366,6863017558367844589683),(367,118760611971239),(369,1049460773465022617),(370,15101305032),(371,102816686727334),(372,102816619585650),(373,1085496716772638829),(374,1499200),(375,12323352843239727611918),(377,139104194642034),(378,13577366650333239771216),(380,1085486271747686553),(382,1058448728716075162),(383,67706930240855147390500897),(384,309519165923789313519502458912),(387,842271545871089778),(395,15705333875),(397,2535603291075452371180973009010735),(399,67707963330606158870315041),(400,302093036956077033001578782746),(401,70725112282324409625468942),(402,71334740861516985543000203),(403,137455128527023),(404,13392845157603515949088),(406,323977893051545468100651120425291976286234),(407,11437512780695877238806),(408,13577312604387052888081),(409,8670969630322890776715),(411,111225344864161880439529519),(413,139102046879858),(415,13893034119),(416,1139548710541926566),(420,8634076139426088599690),(423,1013431976781357201),(426,1695897),(427,4178562659170332189144773391220768),(429,16174915760),(430,76171182140358783877128334),(431,139102986633330),(432,11806425149670160719904),(437,8670897558982810214547),(439,61481074906040918433270915922794537010),(442,1441187618644951072),(445,12282380441),(446,11585104750433446281258),(447,11585104750433446281242),(448,1053955574985515066),(449,116562393710707),(451,1917051),(453,4612217506962474803260),(454,1139538813057982578),(455,1058464673580834950),(457,1085497267736461486),(463,139103322112160),(464,1080966172600033338),(473,1558312546783019034),(476,128102769434758),(477,16980598898),(482,1441187618913452064),(489,1085496718383653069),(490,16980549746),(496,36876591425296876782157856),(497,9298023808194401697969),(498,123155772538913),(499,37783285790013895976951867),(500,12987503185538090393632),(502,72842392754699580916326432),(503,15168036999),(504,510065452177263877572287389728),(505,4612217503663067381834),(506,4612217503663067430944),(507,8634008573885799587975),(508,227057339383918),(514,14295916658),(515,36876591438807675664269391),(516,237502699847790),(517,230905630081134),(518,279805884528870633537433624608),(519,134704335839346),(520,13577312605488510795824),(528,4317051581333405794344),(531,228706606825582),(535,235303676592238),(536,105563586478113),(537,12282200097),(540,113809520910451),(542,36876591438790081061969952),(543,16980517057),(547,911158025127214111915369693228),(552,132506252058738),(554,9335065932719696273441),(555,233104653336686),(556,531483586076491855),(557,427446165265184669058005675855055015051319),(558,16980517036),(559,279807093454708262015361998880),(560,1080969475833340048),(562,131951059410991),(567,596724882368858703393970421792),(568,12322933991431280402446),(572,36876591425296876513656864),(573,1139544859096883372),(575,36876591425296875775066138),(576,309519165923789298674753200160),(578,36876591425296876782092320),(580,71939277558301698439897233),(581,2474746160253606330419042800943130),(586,1058449279075868826),(587,132503433551986),(590,12322920481182758551622),(591,12322920481182758551566),(593,14020088513050138345532),(594,8633940996796946661425),(596,1085491768903205007),(597,37783285803524144230694929),(598,130856716468338),(599,4612217505313005895728),(600,134154915651755),(602,16174678130),(603,36876591425279282448302112),(606,999915679401967758),(610,36876591438807675395760160),(612,869295894897623185),(613,6125560064340632663774546123653162),(614,11806740428032691372064),(615,36876591425279282179866656),(617,12987070831177165439005),(618,999920627808321737),(619,116562259992721),(620,76473413581729104179495026),(623,139104395993293),(624,15200680130469484527676),(626,132505648111791),(627,869298093987987609),(631,869297544232173721),(633,12987016787981905813536),(634,1085498366577213609),(635,792349332072929274772731658272),(639,124258102993071),(640,13577312605488510992432),(641,4612217506962676211772),(642,1135045110511648883),(643,16443416690),(645,34155991682703462462791694),(646,139103993315503),(649,14899667097),(650,13577312605488242360368),(652,531484136838914090),(653,1860055373500473391),(655,11806208974139200765984),(656,623989485401663732813430128672),(658,36876591452328371358941234),(661,75566534641487155452592242),(666,36876591425279282448367648),(668,302093036955887874669195558937),(672,933994),(674,279807698323392388059114111008),(680,76473450466222696996192408),(681,1135034663943438451),(690,302077016844076552413734240282),(691,1013431976714248337),(692,747773818587826706366511497230),(694,1013431975439179921),(696,139103389237362),(699,916112505662629218848885587995),(700,4612217503663067365408),(701,37783433399998032458252348),(702,12987016787981636993041),(703,91277958146518317667762190),(710,129206173646962),(713,16845856882),(715,67707483715237151939543073),(717,15101214870),(718,118759537926258),(721,70730351734178520023523470),(722,138553499295900),(723,1058442131310518414),(724,1135039612953428139),(725,8117288054694178029595),(726,4612208499211584888861),(727,123708951240861),(728,842273747377504403),(730,8670983146620002623686),(733,36876480731300742438445082),(735,113809521000563),(736,127556704985269),(737,96723363592960381536296992),(738,8302034751047320739985),(739,15570952358),(740,122059884798102),(741,1135039612953567401),(742,1062978719843958954),(743,139104060407922),(744,91277958020420826636304401),(745,139102516559986),(746,1139544861982818418),(748,132503433552047),(750,8781650092016235233422),(752,61479310125936249069473611737521815592),(754,999917878760751219),(755,132505648406642),(761,139103322177650),(763,72543851207121350220185715),(771,138551418495091),(772,1139540462862303419),(774,132504641470609),(778,101716369670297),(779,9335065933273478987933),(782,132506252386418),(785,139104395919529),(787,15168037033),(789,16980492402),(794,1139527814250438770),(796,106113610784913),(798,114860719424487788795879453),(804,15938482319629830635534),(806,134155989426348),(808,37480832969660159670714408),(810,563009332015751197),(816,1135039612081340531),(818,122060287844467),(820,1135039612081209459),(821,623994626214404457648830423154),(822,138552492499059),(832,122059818082419),(842,118759538204786),(845,13893181555),(846,6863013045421294633075),(847,138004884373702),(848,132506722255014),(849,1139534963089530994),(851,9335137996365343957173),(854,1135034664279015539),(855,11806479192865622130720),(856,594279229125640596350569676915),(857,134705007009907),(859,13577312602188096602159),(860,139103388975218),(862,100957333710397539493691464),(866,139104060145778),(867,36876480744811541320515610),(869,139103791677554),(871,76171587986742808426176683),(872,4353913519544891490351),(873,1585335794821431328),(876,139102986403954),(877,1126024163938967666),(878,35667370399220925034922013),(879,13825359983),(880,16107061359),(883,11806208971939372072977),(885,23878683284360327426474001),(887,14020088505352482938909),(888,1558298802350678045),(893,6863017558368448749683),(895,215512265932854),(898,302093036955887879617400537105),(909,11677851755),(910,12483256435),(911,272366455901177885670498418720),(913,122055388356723),(914,1053965470590263392),(915,8782736489774328554754950251675662),(916,7785363769252576936051),(919,102816619225202),(922,1053955570421956690),(924,11437499272096421175318),(926,1135039611745755251),(928,842273747041992818),(930,1139513522210095258),(932,75564800543959236167942259),(933,12987016787981637378080),(934,127558516859049),(937,139103791939698),(938,118760209293426),(942,1135041810433212531),(943,37783101309046965963980814),(944,127556302315634),(946,1860051525008474171),(948,279807698323468961896357691409),(949,13577884581332616077360),(952,13577938677313427013680),(954,75564763627946491797192819),(955,37783285789990254262222880),(961,1007731),(963,15704481907),(966,134156593750241),(967,134704335569011),(971,222652312666118),(972,32644945066126123295170586),(973,224853617901608),(975,279807093454649707523289243680),(976,132506252353650),(977,3547451),(978,37783101309053563235328060),(979,950359589014364275),(981,11437499272096421175334),(982,76170886924889713838022771),(984,1085491767225467048),(986,1085491767225417775),(987,10469466139),(988,137994279903255),(992,128655343706227),(993,37783101309046414865981457),(996,123707206082674),(997,3187015),(998,123705595404321),(1000,3350823),(1002,37783285789990254262239274),(1003,1504261104783188038),(1004,13288988841),(1005,3219811),(1006,15100780689),(1008,3481903),(1009,8302034751047723122845),(1010,15101296800),(1012,3318091),(1015,3547447),(1016,3383611),(1017,6863017558368784269427),(1030,3547457),(1032,106114483200145),(1033,34156139369260888311283782),(1035,224306009833544),(1037,32039633624114613744893962),(1043,122060287451271),(1044,3514703),(1046,4206258514807447158802),(1048,1085498366308491409),(1049,9003002016999626956948),(1050,3416411),(1052,3514715),(1061,856711332602670283503960735818),(1062,1414199006430904349),(1064,138004884054185),(1067,3416427),(1075,1139544862318485724),(1081,3449203),(1085,1085498366912733360),(1086,6494024117452704669832),(1088,302093036956031999753815719961),(1092,15168102569),(1098,3579028674007930372125),(1099,9224425995178608017555),(1106,75566645439072129009721550),(1142,279805884528870633536292773920),(1143,32341717509559933328547854),(1145,131957100232815),(1146,1080969473349263407),(1150,8265118726203019632697),(1159,123155504037921),(1178,138554170097787),(1181,37783285803501053144326176),(1182,783720353071489158),(1183,8670969627573977735313),(1184,11585037196439035723823),(1185,16912957563),(1186,14564294809),(1187,3383599),(1193,131951059804241),(1195,13892763790),(1197,106114214731921),(1198,36876591438790081330405408),(1204,11806425149669892284448),(1205,8855301932278463569979),(1208,8892402627797768110256),(1209,11142698173774585741350),(1210,9298244509317838848174),(1221,1139543212648366288),(1222,15772074103),(1223,127558516924591),(1225,15570763929),(1230,1085491219751624864),(1234,3514721),(1241,15704121419),(1242,3383643),(1245,3416379),(1246,72543740504141109051113629),(1253,139103322218696),(1255,106115288629401),(1257,132505379938449),(1258,106115020226720),(1260,3547439),(1261,71938207521027039251513483),(1262,869290946961080477),(1264,100617260753046),(1265,3416445),(1266,16376070297),(1271,16107815023),(1273,132506923172013),(1275,9224241334399545000109),(1281,1085473625686343855),(1284,3383631),(1286,1139516821147615401),(1290,626446022704158281875865084041),(1292,8781519470032707649678),(1295,1558298802887548957),(1300,15704998011),(1301,139102717927605),(1302,16108044399),(1304,100617059385486),(1305,15705161839),(1313,8781492448984833335435),(1314,14497095849),(1315,999917878827737235),(1316,122060086124691),(1323,4868367632043137972941084997845134),(1324,3481969),(1326,138553498763357),(1328,101716973510795),(1330,3383659),(1331,113813010653318),(1332,139103321661585),(1334,34156139369243293977493518),(1336,15771557943),(1338,15975362285431414972430),(1345,596759038729692485308101558416),(1350,128656685785135),(1352,1071960626908471438),(1354,13355929156954645553199),(1358,16175169712),(1361,14020088508102268911676),(1362,128657693212879),(1363,13577366650333239574576),(1364,14094557334),(1367,116562125750471),(1368,123709890896079),(1373,15101272268),(1377,14496374841),(1381,132506252378321),(1383,1013431976446238880),(1394,16913350779),(1397,1837521980254421017),(1401,8302034753246612430993),(1402,123709958095008),(1403,4612222010010534109213),(1407,1071953480082833547),(1409,72543851211628798608523421),(1411,869298093920878737),(1414,16174940336),(1421,1558314197057093658),(1424,13577312604388730871887),(1428,9335151509361906786461),(1430,101167352119342),(1431,16779190494),(1434,37782510891631169639940128),(1435,118759538204838),(1436,11843305135266310176782),(1440,111225344855148633803726895),(1452,76473782561672416254763189),(1456,16376537304),(1459,15238145643947286609999),(1464,71938687118358557056229520),(1465,73752592536779443454320793),(1468,15101296848),(1474,96718234826095207838384153),(1479,1842040971433844776),(1491,1135039612953796816),(1492,1139540462862344379),(1495,7708226831593123118503808989888592),(1499,4239479217460481894408915371786376),(1503,12953526444),(1507,8781442908838840983698),(1508,134155519590553),(1512,123709823844512),(1516,16173899825),(1524,16174940333),(1525,139104395968699),(1526,66801158213357756927279240),(1527,139103053611165),(1532,37782510927659966658904096),(1533,123158188490785),(1534,4482848325663525781442146834940040),(1538,15973761225),(1543,1126029113486319786),(1544,999917877821104281),(1548,106115557032093),(1550,106114617516192),(1553,1071953480082743435),(1557,1139539912234213546),(1558,122060287426695),(1565,132506252443808),(1571,1135039612953829577),(1580,8781695138456325701800),(1585,1777868),(1593,9335124487215729164461),(1594,106115489857689),(1595,127557845917849),(1600,122060287697049),(1604,9335178522163108094061),(1605,139103791669429),(1607,109412398870107954765848623),(1612,16779034735),(1619,1139539913106366621),(1622,14497013929),(1623,13355929156955920621615),(1624,65288746528717261354746001),(1626,139100905865373),(1627,98967926169768),(1628,1049463522311200918),(1629,131955489423471),(1630,139104194748638),(1631,16980467934),(1633,12214788211),(1638,1135039612953764041),(1649,15571108047),(1653,113809252556943),(1659,134702590951592),(1660,162181455118376),(1663,123158188458017),(1667,72846119532997354880155800),(1675,8670969628123868012742),(1679,66496823744058005826723980),(1682,72544183262023825264705568),(1683,13892804755),(1686,14496899225),(1691,12322934001327489499150),(1697,106115489956000),(1700,15570804917),(1702,9335178535360133923025),(1707,139104395919573),(1708,66498926925102680015872140),(1713,12987070839973862826016),(1717,12483518599),(1720,15772401851),(1722,123709823844560),(1730,1013431975908999325),(1733,101716906614955),(1734,14497218767),(1737,66498483964537087903039633),(1739,4827792908710577778856812633768074),(1741,309519165923712737481087778833),(1743,123709890822301),(1744,1126002723327918234),(1745,134155519664281),(1747,9335178533160976089269),(1753,1085496718383653081),(1759,869298094256513184),(1768,869290946692645017),(1770,1523835),(1772,999917877820973194),(1775,9298023808193931911324),(1777,98416425255046),(1779,101167352111254),(1783,15168299174),(1785,1017927327454445702),(1793,15101198496),(1795,123158188392481),(1796,842273747645841542),(1798,130857051480199),(1801,16175087782),(1802,65289410557456870878118033),(1807,123155772473377),(1809,138004280074406),(1813,113259361722383),(1817,132504104632497),(1823,96768768688270),(1825,131957099831405),(1826,56826413423925238221193362),(1830,111225787599529898595065903),(1833,106115557187752),(1836,76171219038350535755694252),(1854,56826413423925238221193367),(1857,138553297805468),(1859,16174784685),(1863,106115422920864),(1867,1826912),(1868,8191327261707488919698),(1870,96217066512527),(1871,1085491219280551951),(1872,9298244511517398925481),(1874,123709286916241),(1876,131957100494959),(1877,130304208887976),(1879,132503232192687),(1886,8781704123665549222057),(1887,1085466478122467473),(1888,132503232192657),(1895,1925234),(1898,16779034799),(1899,106115422724249),(1900,139104194642107),(1905,65288783476248604570755208),(1917,16175005880),(1918,16376537272),(1921,13614206068893428342816),(1925,101167352135833),(1928,106113677393936),(1929,869283246352506959),(1931,102816619479187),(1933,8781492448434943303822),(1934,56825306493165181198278796),(1937,113811198722191),(1943,16174620825),(1944,106113677795356),(1949,842273747646120104),(1957,139102717911193),(1958,102814874558598),(1960,134154915578028),(1965,131955220668463),(1969,1558374127755821082),(1970,16912228445),(1971,8892389111500119351435),(1972,1053965471932342368),(1973,132504104542368),(1976,1053955575388168256),(1983,869289297358094493),(1986,131955220553809),(1988,869291496649851040),(1989,1085496716772671664),(1993,137454725873839),(1994,7969714102104837218440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570515 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53c19681e511b1 0x1bc04882891e3a 0x1df446e811300aa 0x1446d82110002) (w 0x19cc5fd82430202 0x237c70382b711ca 0x16dc74b800b012a 0x10aa02ac02f0b66)) (q (w 0x51c70a831116e6 0x5fa089c0eb128a 0x70c43d85a10a46 0x16cc01780550efa) (w 0x116c20081b4824f 0x51c70a834517de 0x1e8c01a8009022a 0x10242a588050fde))) (q (q (w 0x23944f7840707f2 0x8443be8581024e 0x236c70388df031a 0x2fec0808055000a) (w 0x236474b809511ba 0x2c0798cc3005e 0xd62d985b70002 0x61403d81150225)) (q (w 0x40401a816500a6 0x381c5fd8005031a 0x16cc74b800b012a 0xe40594035805e) (w 0x63403c807b0392 0xd40198e0717f6 0xbc74b800b012a 0x198447240f38b66)))) (q (q (q (w 0x44a285a103b6 0x3c740a785b711be 0x4545fe803b17de 0x59470380fb00aa) (w 0xcc0c6800501e6 0x2c04a8bfb006a 0x44e2d9802f1d2e 0x9ec33986c70505)) (q (w 0x99406788e50426 0x44c249848d10f6 0x53c07480390392 0x3cc78e816517fa) (w 0xd4019811501f6 0x63410880010efa 0x381c5fd85b711be 0x16cc005809511b6))) (q (q (w 0x15401780051d2e 0xec081842a800b 0xbfc0c0831f091a 0x1bc0488c2301a2) (w 0x381c02a8005000e 0x6343be809517f6 0x16cc0058e97005e 0x1df42588284800b)) (q (w 0x24400080050d66 0x16cc005802f1c0e 0xd40d98242806b 0x1acc005802f1c0e) (w 0xd62d98001000a 0x306202ac0b90b49 0x158c01a40959ba2 0x6340008055012a))))) (q (q (q (q (w 0x142d9800b005e 0xe408081c8806b 0x63461182ff0306 0x2fec703806f0122) (w 0x90c18a81b280ab 0x244548856300aa 0x2c017877d1c0e 0xd601a80050b66)) (q (w 0xacc04889d513b5 0xd46e880951c3e 0x2c017818d0efa 0x122a01ac0050b66) (w 0xa040e588db0f6e 0x7241a283d704a6 0x1df427789d50836 0x1bf40c68dd10746))) (q (q (w 0x2c016802911b2 0xc5418689e4805b 0xb4703800b0486 0x41088e97000a) (w 0x1202ac02f0b66 0x3ec1394095827a 0x63404a8033022a 0x140168bfb006a)) (q (w 0x16cc00082111d2e 0x1ac0e44033805e 0x19dc47288e3028a 0x1da01ac8df0ce6) (w 0x102416c82810fde 0x72437e88db04a6 0xd941b988d902e2 0xcc1a2830d006a)))) (q (q (q (w 0x140168bfb00aa 0x43be877b0016 0xbc10885b30b6e 0x5e467f40019d2e) (w 0x16cc0178e970002 0x1652e812c8003 0x442005c4c911ad 0x156c4ce402d8dfa)) (q (w 0x19b416485f6805f 0xd6344820e8067 0x1f40c688111f11 0xae47bf40558fba) (w 0x1560c68055057e 0x156455d82e515e5 0x1714172406b8002 0x1ae000806b0bae))) (q (q (w 0x15602a83e5031a 0x63c2d780450035 0x243c57a8055121e 0x1560c6800100aa) (w 0x175c2d784d51b3d 0x13c203bc0010aba 0x176c5678e831562 0x42ae85d708aa)) (q (w 0x1f60c6805500ee 0x1f422a802f0065 0x15742eb85db00ee 0xbe000818d00aa) (w 0x42ae80150bad 0x560c68055005e 0x175c75285231b45 0x54000855d0bb6)))))) (q (q (q (q (q (w 0x2200ac18d00aa 0xce08c802f80e6 0x52a039c24911c1 0xdb402080330ac6) (w 0x1de0c680550072 0x30640c68c7500a9 0xdc402a407780ee 0x1f40c6822e80fb)) (q (w 0x2560d7805480fb 0x15403e895b0391 0xb1409e841c80fb 0x15403e8367031a) (w 0x1bf43b284e08173 0x158c4f2808d0dc6 0xa446c83b10b22 0x238433a805506ce))) (q (q (w 0x158c7a5408d802a 0x231c46d808d11d2 0x1f404a82b311ae 0x1dc05c88e500aa) (w 0x1de0c6807d1d1e 0xae02a80150056 0x1f64ab80a50041 0x4644e780370391)) (q (w 0x15408a802e806f 0xbe00a80771c3e 0x151a046c36d04e5 0x256000856108a6) (w 0x63404a808d007d 0xfe017807700aa 0xbc01f83710285 0x35aa017c055031a)))) (q (q (q (w 0xf5c12d81811dae 0x387c0c6802b006e 0x154017801500ee 0xbc01b83d709ce) (w 0x1dc70f8055031a 0xee2015c02b002a 0x40a58547003e 0x158c1b88c770066)) (q (w 0x15401580fb031a 0x5600a80771c3e 0x1c944848a750811 0x8c40cd401f924e) (w 0x540c680010322 0xa1c6c582888057 0xac2ae8826805f 0x4616402b8002))) (q (q (w 0x540158cff0232 0x540158cff0ac6 0x61c08083e28057 0x82019c06f0342) (w 0x1a046cf40378a96 0xfe3f185d70036 0x64202ac0011576 0x540c680010462)) (q (w 0x2363db821c80ef 0x10cc46c88db13de 0x29a43e680c7025e 0x1de275801500ee) (w 0xb610e83ff0059 0x6542ae818d007d 0x5403b80010336 0x20d4057819e807f))))) (q (q (q (q (w 0x1de3eb84671046 0x12342488d1f0705 0x68400440958852 0x10ac09a8a470206) (w 0xac0c68001012a 0x33fc08d8e0717f6 0x1cf427640a5802a 0x29407583830852)) (q (w 0x1cdc03b88e31d9e 0x113421688df0972 0x29629684f9007e 0x1e3c214886709d9) (w 0x3ac50a40b98706 0x2e476740c79f2a 0x20d465a884a81a3 0x238c3eb84671046))) (q (q (w 0x31c004806f01a2 0x32c405288e917de 0x12e40c684f90a5a 0x10b446f8e0717f6) (w 0x33fc08d844d0056 0x46c2e48015007e 0x5401f8cff0002 0x31e2b18cfe814b)) (q (w 0xa9429540d1802a 0x13b432b82f881d3 0x2a72079c48f0856 0x26f4188805307c6) (w 0x264c35687090206 0x33fc0c680010aa6 0x44e00a803f17f6 0x19cc10f84030221)))) (q (q (q (w 0x44c302860b11ca 0x45429d80e90dfa 0x3cc46f84b9021a 0x236c05288d901a2) (w 0xfc00a8cff089a 0x254075838281d3 0x3b3c39e84ed0852 0x63400080e90a86)) (q (w 0x3442268bfb19fe 0x238204ac03f002a 0x2392074c4671636 0x278c07485731546) (w 0x1dc41181bd106a 0x25447187d7001e 0x236c25c88e90756 0x2364216803f11be))) (q (q (w 0x158c1af4077814a 0x25600a8cff0dfa 0x3d2c6538d2d0391 0x194c27640e997de) (w 0x3a467f40f3891e 0x2fbc04a800f11c6 0x10b405288d917f6 0x1dc00a88df0972)) (q (w 0x2392074c03f089a 0x15dc24e41118ce6 0x102c363882910e6 0x303c1098111085e) (w 0x3a42ab894513a6 0x22942ef82bb05b2 0x238c342872b01e6 0x1dc5f78095001e))))))) (q (q (q (q (q (q (w 0x10b422680a511b2 0x381c5fd8cff0972 0x5401f88df11b6 0x5401f80c680ef) (w 0x145c05c873c814b 0x24a44e984e9080a 0x19dc471812b0a7e 0x1dc46f80010ce6)) (q (w 0x5401f8e07014a 0x4202853e8173 0x3a60008c10818f 0x43428b85ab0059) (w 0x63400085470a7e 0x274c079c103018e 0x1bc67f80e911b2 0x44600a8e0717f6))) (q (q (w 0x3b8a089c27f11ad 0x31612180c514c2 0xecc233826d11c5 0x60c247814f00be) (w 0x32401d813709da 0x33fc0c68091018a 0x381c5fd806f11be 0x192c28880e4818b)) (q (w 0xe2c14a821f00e6 0x238447280af1682 0x23a41d580c511ae 0x20fc431883906be) (w 0x237c25c83f9085e 0x2e40888cff0246 0x151c46d802b0012 0x14fc0b185e509f2)))) (q (q (q (w 0x400a803f014a 0x1e942a0407380ee 0x23a41d588e5015e 0x17940b18073012a) (w 0x33fc07488d911be 0xac00480b90222 0x29429f84f911b6 0x1dc0008015007e)) (q (w 0x2403780b901e6 0x236c7038bfb0056 0x1dc05280e911b2 0x1ce00a803f19fe) (w 0x29403981150a8d 0xfc67f800100ee 0xfe00a88dd002a 0x82039c01511b9))) (q (q (w 0x33fc70384d1128a 0x8203bc03f002a 0x1dc26d819b0aba 0x235a01fc015007e) (w 0x3ac6c940778132 0x3ec52485430856 0xca052c001022a 0x1bc06980cb02d6)) (q (w 0x17342f587ac8067 0x236437e845911c6 0x94c06780a713c2 0x60418681c907c6) (w 0xe427c80eb01da 0x3e542a18547028e 0xfc015818d0002 0x237c07d8115000e))))) (q (q (q (q (w 0x5d400d8563002a 0x10ac03d8493090e 0x16040008a4917de 0x2e62b08e14814f) (w 0x2e405385630149 0x29607d8115031a 0x294703855d0415 0x4540158015031a)) (q (w 0x29600a81150862 0x29e01f818d1c05 0x88205cc12b1465 0x91c3728295053e) (w 0xe2c2bd821f0faa 0x236466182d907ce 0x4356860505c6 0x23947c283ab0b02))) (q (q (w 0x236c47080b90cd2 0x294004804311be 0x19945f788e90056 0x2fec00080210036) (w 0x5446e8015014e 0x2e60008c808087 0x62c2a181030705 0x87401683a3021a)) (q (w 0x150a016c18d0002 0x32d41c18033026e 0x53c0d081870206 0x2e446c8073005a) (w 0x236c01f818d1a5a 0xac052800900de 0x19cc0218e0717f6 0x29c46f800111ca)))) (q (q (q (w 0x3bea016c021002a 0x2d845f48f2f19ee 0x31a016c03f005a 0xadc46b40c59066) (w 0x190c1ae8799018f 0x51c062842b0932 0x7242338315061a 0xec12c88e3196a)) (q (w 0x32c067858d0072 0x53c0b5805f0746 0x6340c1802700a6 0x8446f88db007e) (w 0xac052800900de 0x540538e0717f6 0x23ba013c02d0086 0x238c0f5801f097e))) (q (q (w 0x235c2c682c30cf6 0x17402d8095196a 0xcc1458243010a 0x4dc46c80d30196) (w 0x236c01f818d0236 0x24037802111be 0x10c703802b014a 0x2fec0138101005a)) (q (w 0x52a00fc015014e 0xb601c80d3040a 0xf8c1308325019d 0x10ac0168cb50392) (w 0x63400f8547086a 0x240378001007e 0x10c703802b014a 0x2fec01381030202)))))) (q (q (q (q (q (w 0x8e200fc015014e 0xec0e4842b04ba 0x5ac06580cf0072 0x404081801f063e) (w 0x240378043004e 0x6340538bfb1c0e 0x29401f802b002a 0x380c67f401f8ac6)) (q (w 0x540c6803f003e 0x6c0c3401f9baa 0x40ae833300de 0x3ba013c01f031a) (w 0x24183815b01f6 0x2fec67f801f0056 0x274c030402d802a 0xe42c6805d0196))) (q (q (w 0xf441e683c90392 0x1bc67f818d004e 0x2fec01682371c0e 0x2da013c01f002a) (w 0xf3434384731ece 0x18d406681810036 0x411b80270206 0x5742c98cff031a)) (q (w 0x2fec016806f003e 0x582013c0151c0e 0x8244a2842b086a 0x40c0c680d30932) (w 0xf240e48039019a 0x165c00d831f079a 0x574003802b00ca 0x7c5fd802d00de)))) (q (q (q (w 0xce00a8e0719fe 0xa544f181d51229 0x12e4165875f1046 0x238c47286670066) (w 0x21412288d7004e 0x23a41e683a311be 0x165c00d831f07a2 0x574003802b00ca)) (q (w 0x7c703802d00de 0x34a019c01517f6 0xe401989d30586 0xf341e481030392) (w 0x165c00d831f019a 0x33fc015818d00ca 0x1bc00f815d000e 0x547038bfb005a))) (q (q (w 0x4041e481808067 0x2bc07b88e88077 0x6c18f83a307a2 0x23945db810309ae) (w 0xa2c16182050972 0x72401c887d0196 0x9c471822b00b6 0x574703806f0076)) (q (w 0x5467f8bfb005a 0x2eda01fc18d003e 0x1c410284d70206 0x10e01c80cb0192) (w 0x6c0818aaf00ad 0xf340c381810146 0xcc02e80430392 0x1bc013803b007e))))) (q (q (q (q (w 0x7c0c6802d02ba 0x547038bfb19fe 0x46c1c185c8804f 0x8ac0c081031c8a) (w 0xf3412a800902ba 0x63400081c700f2 0x2fec67f801f0056 0xb601380151c0e)) (q (w 0x46c65880bf17d9 0x7c01d81871c8a 0x3d42019c039031a 0x9c21482db005a) (w 0xb6c08180cc807f 0x2fec1e88cff0d66 0xe40c6816c8087 0x1c3a029ce0719fe))) (q (q (w 0x40c21583730c32 0x34401f804300a6 0x9c703803307a2 0x57401d81c9000e) (w 0x7c00a8cff17f6 0x1a02019c02d031a 0x12ba01fc0270002 0xe144748f0b1986)) (q (w 0x10ac246831f07a2 0x2edc4728103007e 0xa2c16182050972 0x16c43e88e30196) (w 0x72401c8033046e 0x7c0c6815d0076 0x547038bfb19fe 0x2ff2013c02d004e)))) (q (q (q (w 0x72401c8041040a 0x45407d803b0306 0x634013800902b6 0x2fec67f801f0056) (w 0x9e01680151c0e 0x10ac0e482e101f9 0x45407d8e150072 0x244a280b302b6)) (q (w 0xb4013806f00f6 0x63467f8bfb1c0e 0x7e00f802b002a 0x15742eb834f0329) (w 0x400a80730356 0x2b3c02a801f031a 0x40d5855d0bb6 0x1cc00f8015031a))) (q (q (w 0x22f426288c2802b 0x1c444c9854b11fa 0x238a00fc345002a 0x9e46b88db0b76) (w 0xc04b843b1b2d 0x1b3c2548e3e8007 0xaac46b402b856a 0xce11288d6805b)) (q (w 0x132a01cc7d911ad 0xe9c28f403b874e 0x106302840c807f 0x3562021c58107c1) (w 0x20c474385e70a3a 0xf6426c405380f2 0x15e1d184cc80ab 0x1ddc35783fd0095)))))))) (q (q (q (q (q (q (q (w 0x109c4dd83f9100a 0x16e0178de68097 0x17637089530909 0x16a009ccf90025) (w 0x1a7202dc1e500d2 0x168c518405f84c6 0x41fb80090136 0x16d2030c437011e)) (q (w 0x1960008021086e 0x1a625f81fb0a29 0x48202dc68d00b5 0x255c03e8349000e) (w 0x434580990006 0x79402f805a8007 0x12ec2c781ce80b7 0x1be575822280bf))) (q (q (w 0x1c602f83510f36 0x1a6339886300d1 0x235a01fc805007e 0x14ec394407389fe) (w 0x79416e800880f3 0x23e2ef828e80fb 0x140a04ac68311ad 0x1bd44e940978756)) (q (w 0x194c395898b1a9a 0x296282877e8147 0x72415b8c8b0f61 0x182c5f48b0d01ba) (w 0x274c2aa8d56814f 0x19fc17940a7814e 0x13d408740b38002 0x7e405040b78cfe)))) (q (q (q (w 0x2fe0008cbe8143 0x22aa062ca0908e1 0x145415184a5001e 0x3b52064c3f910c6) (w 0x263a065c1e50682 0x406540cd862e 0x428680cc8197 0x23dc37e8578819b)) (q (w 0x78448340cf9222 0x34e0008ed481a3 0x73a06ec0010a19 0x157c33040e59082) (w 0x1d742a140e98cd2 0x41ad817f18c6 0xa2c1a2803c81d7 0x1e430140ef8d5e))) (q (q (w 0x3ce1b186fa80f3 0x29a077c0ef0eed 0x28e30580a3062e 0x24c2053c67f01dd) (w 0x1ad406a40ef8096 0x11ea06ac5ad0b16 0x3de1ea86d90376 0x401085550979)) (q (w 0xa947c9811681f7 0x241a07ec0010052 0x6b404441018742 0x25d401583268207) (w 0x421f8029062e 0x43e50188d68057 0x434554843906dd 0x18e43db410d85b2))))) (q (q (q (q (w 0x286411e411191b6 0x45634780990566 0x72208bc3171bdd 0x169c00589d503fe) (w 0x99c04c82b3050e 0xb642f041198d0e 0x11ac27e83f305f6 0xbec0e087e90f2e)) (q (w 0xcbc39c81d103e2 0x1b1c10a8219021a 0x235c2a0821d05b2 0x1fbc24d80290232) (w 0x186c20588730812 0x444470847f11b6 0x190c0338e42821b 0xc344ed406791d2))) (q (q (w 0x26408a8b071d7a 0x2e46b800b0d1e 0x1b6427c85810475 0x7342bf4099810e) (w 0x12cc40b80850f36 0x118c25c84450a12 0x1b4c2bc83af0476 0x26447480af1636)) (q (w 0xb4416983a30d16 0x11fc2dd81530642 0x269441c88db11c2 0x238c20489d9085e) (w 0x43408880010016 0x87415688d68017 0x27547c540998b76 0x15e447284b9056a)))) (q (q (q (w 0x235c05f88e90496 0x436450842f134a 0x104446385811911 0x239423286dd090a) (w 0x4461fc886312a6 0x236c3958115887e 0xdc369411b91c2 0x2694086811b11d2)) (q (w 0x43600588e1085e 0x350a08dc6430eb5 0x29446b89dd07b6 0x29600088d70d1e) (w 0x149431486e30235 0x215c2c085730aea 0x10fc4a9411b884e 0xe8c10d811b090a))) (q (q (w 0x10243d182d91282 0x25d4472411b91b6 0x99c08d88e90496 0xc5c04c87b7014a) (w 0x236c21789a50052 0x26647188a111c2 0x29646b868f0c55 0x17446382b50111)) (q (w 0x29447480af02aa 0x10bc41c88d70d1e 0xfe444184090f46 0x22647188e111b6) (w 0x29646d83bb0229 0x1742a584b9016d 0x23a405786d30af2 0x43404c8089014a)))))) (q (q (q (q (q (w 0x2c21789a511c2 0x434582f28017 0x15c4076813080bb 0x92c47440898d72) (w 0x12b204cc8a111ca 0x592052c0f7091a 0x134403d8093154a 0x434584370bba)) (q (w 0x1ec4a98bae80f7 0x55425188c70746 0x1e8c4da8a5913c6 0x212441f88431082) (w 0x2bc47286d31c86 0x238c46d88e111d2 0x30c05280210a96 0x1bf434580fd013a))) (q (q (w 0x1cac64c407b9baa 0x181c7bf40938002 0x278c31e88c713ba 0x20fc42087a3136a) (w 0x235c08c80991092 0x23a437088e50cea 0x2c04988db0186 0x24e4708dd500f6)) (q (w 0x1aac0a484b901c9 0x2ec130858911d2 0x30640e487b7118e 0x275420c8ebd0746) (w 0x28b438d82b50836 0x2c337809311c6 0x238446d8dd500f6 0x1ee14580628017)))) (q (q (q (w 0x2e014800b11b1 0x1212049c0d1019d 0x2964f78f85015e 0x2c05f87830dfa) (w 0x352420b40b791c2 0x182c0c981c906d2 0x1a1405b80cf9ed6 0xa9c3e586bc816f)) (q (w 0x34621788291366 0x13cc06884410fad 0x237c4728f85098a 0x10bc4d2882911c6) (w 0x2c3c386fd1d52 0x33a05bc8e1016e 0x3b3c05bc0b70cfe 0x17a402a864c819f))) (q (q (w 0xeec3bf808907aa 0x15606780b70002 0xe8c450807b0831 0x349447483010c72) (w 0x238c46f88e51eca 0x238402a80cf0016 0x1cd40ab8f6280ab 0x17c7b2857907ea)) (q (w 0x6f42178839134a 0x1b7c46d88df11d2 0x15447080b3126a 0x2e05b800b019e) (w 0x323a02ac01b01ed 0x1544748f650652 0x238c46f88e111ca 0x2c46c405591b6))))) (q (q (q (q (w 0x13ec40d400b8052 0x1b1c23f84c7009e 0x1edc36e86f1143e 0x1bf42178839118e) (w 0x6a465e8098809f 0x2c21789a5009e 0x1a1c30d849b0dfa 0x239438e88e111b6)) (q (w 0x38465d404f8002 0x5d4693818901b6 0x11b468b84911e46 0x8421b809d14ae) (w 0x235c34381a91832 0x1ee00088e50cea 0x269404c893f0139 0x1ec463884d0ff2))) (q (q (w 0x235c05f88e90c0e 0x239416c804f0cea 0x400588db11c2 0x1ee34d80fa809f) (w 0x12e4231868f0911 0x1edc36e86f1004e 0x20e446d81a9118e 0x437e8787085e)) (q (w 0x228401b857c804f 0x10bc4d288e5004e 0x238437e8787145a 0x1bba013c00b009e) (w 0x226322804f8b22 0x235c36e8f310221 0x3e144f7872b0a1a 0x437e871d11b6)))) (q (q (q (w 0x238438e800b014a 0x349205bc0270dfa 0x9c05b800b034a 0x22dc2a780d0819f) (w 0x237c47284c5019e 0x238438e8f85090a 0x238c01389ef0dfa 0x2de7678027816e)) (q (w 0x3b5446b805d00a9 0x401380b70776 0x36342a584d280ab 0x222c25c8f85134a) (w 0x22647280890282 0x23947b282cd0131 0x108204cc95311d2 0x3d940ee8aa3075a))) (q (q (w 0xa6c52c89e305ea 0x1da442188410542 0x254c04c854b02fa 0x22446381a91142) (w 0x236c47288e91c86 0x9c00580551baa 0x9c37080b711c6 0x2ec22e402791c2)) (q (w 0x12e41754055804e 0x6a44638521009e 0xfe444188e9058a 0xfd2027c029131a) (w 0x2a0a044c029131a 0x10a431684130186 0x154c62c8efb0efe 0x182c07f86070a96))))))) (q (q (q (q (q (q (w 0x23a433e80290112 0x236c02a8943009e 0x4767800b004e 0x19ec06188de8017) (w 0x2c01380ff11ae 0x13e00085488017 0x1dfa044c0010a7d 0x42a140998002)) (q (w 0x33e0008b02816f 0x3b62068c0010bc9 0x433240e18002 0x3b60008b2e81cb) (w 0x376207bc001127d 0x474c40fd8002 0x4460008566821b 0x35c208ac0011b09))) (q (q (w 0x439141198002 0x48600083268237 0x2faa091c0010ad9 0x42d141278002) (w 0x4b600085128257 0x3e4a098c0010d61 0x404f41358002 0x60008616813f)) (q (w 0x30209bc0c3004d 0xb644ba8e13016a 0x2d60de8029062e 0x2d43b08e330969) (w 0x28cc20487ef0c16 0x15446d81bd026e 0x2384013800b070e 0x23415280168017)))) (q (q (q (w 0x235a00bc8c70762 0x8d446b402783ae 0x30611488d680ab 0x235a09bc23311ad) (w 0x79c46b413983c6 0x506133893c827b 0x235a0a1c28111ad 0xad446b4145850e)) (q (w 0x52614488d6828f 0x235a0a5c1e511ad 0x26c46b414d84f6 0x24604888d68137) (w 0x235a0a9c2af11ad 0xaa446b41558d1e 0x57613388f282af 0x225a0b0ca9111ad))) (q (q (w 0x3dc46b416384ce 0x5961338df281ef 0x235a0b5ceaf11ad 0x2bfc46b416d978e) (w 0x34e06988d682eb 0x235a0bcca3111ad 0x5a446b417d931e 0x5fe78d88d682d3)) (q (w 0x25d20c0c9dd11ad 0x48446b418384ce 0x61631388d68243 0x235a0c3c3ef11ad) (w 0xbf446b418b892a 0x63e3a688d6831b 0x235a092c12511ad 0x37446b41939486))))) (q (q (q (q (w 0x8e01188d681bb 0x235a0cace9d11ad 0x65c46b41998486 0x66e1338392832f) (w 0x235a0d0c38f11ad 0x16c446b4035806a 0x4ae09588d6834b 0xb020d4c1f511ad)) (q (w 0x99c2b441ab84ce 0x7600e88d6835f 0x235a0d9c4e511ad 0x3fc46b41b58d9e) (w 0x4ce09988d681ff 0x235a0ddc36b11ad 0x176446b4135826a 0xbe01788d68383))) (q (q (w 0x235a065c0cb11ad 0x99c03340cd819a 0x16e02d88d680cf 0x235a079c0f311ad) (w 0x2dc446b41038206 0xe00188d68387 0x235a03ec07d11ad 0x47c46b406180c2)) (q (w 0x71660e88d6823f 0xa446c80150015 0x1f920e6c1070017 0x5c08a866d05ca) (w 0x3b3c4748a7111b6 0x5a08ac00b017e 0x23a45388115035a 0x5e46d800b017e)))) (q (q (q (w 0x456261808b0595 0x236c715846511dd 0x2284261801711c6 0x73e0e688df11ca) (w 0x1ee408187b70765 0x72c3b5832f0516 0x10b42fd86030c0a 0x218c00788390fde)) (q (w 0xb644d9842f0812 0x2f418b86fd0eca 0x130c0e7813301a6 0x238c46f88e51142) (w 0x5c51481cd11b6 0x3e00581670016 0x1f0c0e281811efd 0x195446381591142))) (q (q (w 0x390c47288e31366 0x26cc32a410391d2 0x390c08181ad118e 0x73446d88df11d2) (w 0x3e005800f002e 0x182c22887610391 0x1fbc05a88da8207 0x172c08186fd0812)) (q (w 0x5c514800f087e 0x1944f7400f8016 0x5e007800b145a 0x6607f80190105) (w 0x172c081802b1465 0x2c00b843f0032 0x2bdc06a400b801e 0xa400588d8801f)))))) (q (q (q (q (q (w 0x239449d88e88017 0x6602588e8802f 0x15e2015c0a511c1 0x4a025c91d03b2) (w 0x1eac1d383a503de 0x10243f78535099e 0x1402009c72105b2 0x4040494065852a)) (q (w 0x12c48a40939212 0x375430d800b0032 0xc6405f80930dfa 0x5404e804b93de) (w 0x2c0ce88e08127 0x2fc04980f7014b 0x24c00580f71c0e 0x24c00a804a8127))) (q (q (w 0x24e00588dc8097 0x236c05f86fd002e 0x23a2025c04b002a 0x161c1f640b5817e) (w 0x2d407bc8e101ab 0x5446d804b0126 0x3bec69686148097 0x201405340b5928a)) (q (w 0x41c02540a787f2 0x236c4f7801881ff 0x2fc37e8dd50c36 0x236a00cc09301fe) (w 0x24c00c8017802e 0x2200cc0bf0dfa 0x44c012805104c6 0x7fc01c81b70c5e)))) (q (q (q (w 0x2a740e480b5030a 0x2c16781b313e6 0x154c2938d7509d6 0x30ec3c68efb0622) (w 0x36cc1e980bf0d5a 0x3fc00c860b0096 0x29c38288b2804b 0x375446d80250106)) (q (w 0x13ac1a280ff0dfa 0x36cc77d86ad1aea 0x2fc00c804b0c16 0x6676780150126) (w 0x230c03b857d1139 0xd5407d854b11fa 0x9605e8c050042 0xfc1fe861f06f9))) (q (q (w 0x1afc47288631642 0x238445b89e50dc6 0x7c30288df11c6 0xfe441f8319004a) (w 0x102c43984090f46 0xd341a282d90f82 0x6418b86fd0026 0x25aa00fc09311b6)) (q (w 0x224046842d0192 0x1b8c302852509f2 0x2f4453481a70972 0x272c6ba870d0e22) (w 0x1bf4602855b116e 0x2c08382d9062e 0xd3400c87c1017a 0x236c0098345003e))))) (q (q (q (q (w 0x6451686fd0126 0x25c4724025802a 0x22dc5e486e311d2 0x1bf4009834d068a) (w 0x236c04980ef003e 0x643e086fd004a 0x7e00a8019145a 0x20145c28355116d)) (q (w 0x1bf400f815d07f2 0x9604980190f82 0x94470803f11bd 0x24c0ae83f9052a) (w 0x1bf400c87c1003e 0x2012c8e511b6 0x22dc463856f034e 0x20144ae8b850752))) (q (q (w 0x236c47286fd07f2 0x1f040ae8093004a 0x24c00b801f0032 0x600a86fd003e) (w 0x400bc55b0be5 0x961dd80d2803f 0xfa42e740398002 0x1e7c4058643134a)) (q (w 0x190c22f404b86c2 0xe8c36c86c50b02 0x218c223404b8096 0x25741fc8347076a) (w 0x127a028c295087a 0xcc404584c30c42 0x402e40838ba2 0x239402588de8117)))) (q (q (q (w 0x22c025c8dd11c2 0x5401c80010016 0x292045c8e90073 0xe400c84370006) (w 0x2bc180408d8632 0x150404688df012f 0xe400088e90756 0x238447288db0126)) (q (w 0x22c18d8540811b 0x24d446d8001052a 0x2340ae80930072 0xe600a88e50032) (w 0x366c472401f803e 0x22e47488e31142 0x6400f80930222 0x6c2ad8d750972))) (q (q (w 0x401c88db020e 0x24c00c808a811b 0x156c6ba84b9003e 0xe446d81070036) (w 0x36c086401f8002 0x141c20285290b36 0x35d4046801f1d4a 0xc64083855b0036)) (q (w 0x600a80390002 0x1b4465782d1011d 0x1d5c2ea83a30c86 0x318c311401f8776) (w 0xe60cd87b50cba 0x22e23c8bd9099d 0x1bdc3d583451df9 0x6142fe81c90396))))))))) (q (q (q (q (q (q (q (q (w 0x182c04a80bb062e 0x133c14584b4811b 0x6404680b2811f 0x236c0de84090fde) (w 0x7a046cdd50002 0x215c48b89150086 0x18345f74043884e 0x13dc456828b003e)) (q (w 0x1c1404584cf124e 0x1b2c2a583450086 0xe418b83d50ea6 0x201442b808d0c16) (w 0x236c0de83f9084e 0x400c83190016 0x74c353401f9baa 0x72437b8b61089e))) (q (q (w 0xc5c01c85fb031e 0x182c05d80190632 0x7c33780b30002 0x2d42a8401f8002) (w 0x7c30584df1576 0x405d83190016 0x2e9c5bc401f802a 0x2312021c61d1596)) (q (w 0x4c1a2834d1326 0x7c49a88db014e 0x6437e80930c16 0x2009c0150002) (w 0x24d4045c093011e 0x22a046c01f0032 0x6400f89350026 0x10ac0b5835a8117)))) (q (q (q (w 0x3bf4666850703f2 0x6404583451df6 0x4e0098001003e 0x4c045c1bd11b5) (w 0xfd2009c0150002 0x2341a28efb0a96 0x60c18b89111212 0xc6400f80010026)) (q (w 0x19ac459408d8032 0x1abc26786e70516 0xfe44028183062e 0xe9c3288cae811f) (w 0xa2c3bb84b71262 0x141c215847d06b6 0xd2c77d8efd199a 0x2340478345068e))) (q (q (w 0x24d4005842710ae 0xc5c2ef80930d22 0x7c00080130306 0x404580190632) (w 0x4ec0754013802a 0x25c42ad80491a0e 0xf6305867f007a 0xd3445c87771189)) (q (w 0xa2c0d984cf0ade 0x19a40c18c3b007a 0xc6400586fd062e 0x4c6238093126a) (w 0x10c0008019003e 0x4c0008019003e 0x30c0004013802a 0x3da406a83808087))))) (q (q (q (q (w 0x2c02180311ee2 0x4c00f80010032 0x6cc01e4031802a 0xc5c3348c3b0ab6) (w 0x156c0d9403d988e 0x2a3401e84511cb2 0x4c30580310086 0x64000801f0cfe)) (q (w 0x2364000c00b0632 0x32dc1ac807c8027 0x3cc0bc814500aa 0x47465c40198296) (w 0x6846f780090b8e 0x6404d814b067e 0x45c0aa8013067e 0x3ea00cc0130296))) (q (q (w 0x18200fc09d084a 0x6600980191d9e 0x10f44ec83a50075 0xc614a840912ba) (w 0x11b46158a670281 0xcfc00c809d00f6 0xdc5fc403b8026 0x239447088e9052a)) (q (w 0x6401d809311b6 0x3e4236809c806f 0xa9415d88890db6 0x41c3438013006e) (w 0x2a943ad4037802a 0x29b41d184b90c86 0x1c04042871f11da 0x7c0e586050a96)))) (q (q (q (w 0xc5c6f78ce30042 0x86c474805d052a 0x239447088e30902 0x57400588db11ba) (w 0x540838019006e 0x2bc27940198186 0xeac266880b134a 0x237c47288e111d2)) (q (w 0x4c06e801911b6 0x2fbc65340378126 0x329c51581c88077 0x184c4768bef0a96) (w 0x15a021c6050c22 0x167c4248759101a 0x152c631874b0cb2 0xec0e440498e56))) (q (q (w 0x322c0248cad01ca 0xee14a84bf0086 0xa5401d8895118d 0x239447088df097e) (w 0x6401b809311b6 0x2cd4474403b8026 0x238425f82950076 0x236c04988df11ca)) (q (w 0xde7678019006e 0xee05b8de302d1 0x1c0c40986431651 0x7243f984671a4a) (w 0x301459b8605085a 0x52c06680730196 0x238c47288df017a 0x4c00c88e101e6)))))) (q (q (q (q (q (w 0xea021c037062e 0x52c05e811f00f2 0x2cb40ba87070077 0xa2c05e814b02fa) (w 0x23a472183ab0a8a 0x12fc46d83170086 0x24c47288e111be 0x4c00c80371d52)) (q (w 0xfc41a980108087 0x153c57581f30fa2 0xa5400c80010a9a 0x10b432385ff0082) (w 0x25cc0e587d7152a 0x251c5048a65116e 0x86c14a803f025a 0x238447184bf0086))) (q (q (w 0x236c04988df11ca 0x3aa400583170026 0x25a008c019006e 0x238c01288e90756) (w 0x237446f88e511c2 0x6401b800b11b6 0x12c47440258022 0x239447088e30902)) (q (w 0x4401288db11ba 0x4600c800b006e 0x442012c7270c91 0x248201bc12305ca) (w 0x3a9201fc8ab1b36 0x4bc1a2839f0216 0x3754005895d087a 0x24401740418fba)))) (q (q (q (w 0xc5c59b87f30076 0x4bc06e862b0682 0x52c05e800b0fba 0x1fca01dc01101a6) (w 0xa2c23084cf068a 0x64005805b0386 0x4c176814b017a 0x242c15184aa8087)) (q (w 0x6448388a71222 0x1241d588e88093 0xec0218133041e 0x2f41fc8805099a) (w 0x375400982ed0022 0xee472801913de 0x1f7402081b11169 0x14e40f882711c56))) (q (q (w 0xa5422b87e10032 0x1502020cdd5087a 0x86c1bc80410bc2 0xc41d283a9074e) (w 0xa5446d895d0eee 0x21cc00880010126 0xec7ad8dd50816 0x50a018c8e50032)) (q (w 0x3cc0cc81c90182 0x52c2ad8b37017a 0x228201dc0110026 0x237c2168805018a) (w 0x4c4145808906ea 0xec02d82630386 0x2141a282ed0032 0x2cdc05e87f3005e))))) (q (q (q (q (w 0x4c0a580110ab6 0x237c28588a08077 0x4740ca81c30516 0x1e4302842d0b36) (w 0xec18b817d00e6 0x2cdc3f9802f010a 0x2f400880190ab6 0x14a201dc0130296)) (q (w 0x41475284050a0e 0x16740b9869516f2 0x1f7400c855b0036 0x44009803b01a6) (w 0x13345b388048083 0x178c46d83ab007e 0x1bfc09f87db11d2 0xc400c80010036))) (q (q (w 0xec099803505da 0xd602080110026 0x118c5158c730391 0xb9400783b311d2) (w 0x26d41bf86bb118e 0x1d9c1b088050fe2 0x3e3db855b0026 0x272c0e4865b0eb1)) (q (w 0xe8c0978a2b0e56 0x1a1407288db001e 0x1f74005855b195a 0x238a007c0130126) (w 0xee14a85650436 0x1edc01d83a9118d 0x1f74049800f11b6 0x4401880350ece)))) (q (q (q (w 0x380c2fb8bd0801f 0x2b0c35b403b8ab6 0xfe402886312d2 0x1db4068842d05dd) (w 0xfc50480191c56 0x6dc02280cf027e 0x3c47a80930076 0x64005855b0172)) (q (w 0x4401a80130062 0xfc5328108801f 0x2de42f182950972 0x1bfc00d87db0126) (w 0xc400c80010ab6 0x23940078011006a 0x6a40e4400f802a 0x7040a580f3062e))) (q (q (w 0x17c037401182fa 0x182c00880128063 0x1cac1914011801e 0x38ac25c800d0526) (w 0x11740518be91142 0x2c46e88db001e 0xfb2006c01911be 0x4e47488e1015e)) (q (w 0x224357842d1671 0x1cf425c8e9f068a 0x4c2ad8b791df6 0x19ec00688e901d2) (w 0x237446d800f0022 0x3600c88df0016 0x5ac31585a90285 0x125c767867f0296))))))) (q (q (q (q (q (q (w 0x2c3427580f68023 0xeac37588a11d82 0x4410d80b311d2 0x237c0068541092e) (w 0x2c46c88db11ba 0x5400780190002 0x2005c3770003 0xb84000400d81c2)) (q (w 0x461e08000801f 0x2009c3cb0001 0x1ccc00040198792 0xee09b8000806b) (w 0x201fc3950001 0xe64000404182b6 0x11639680008087 0x2024c3970001))) (q (q (w 0xba400040558b26 0xce019800080af 0x202dc3c70001 0xe24000405d8786) (w 0x1be115800080c3 0x2039c3cf0001 0x27dc0004079879a 0x1f60b1800080f7)) (q (w 0x2042c6a30001 0x39f4000408b9752 0x23e5068000811b 0x2049ce230001) (w 0x35c00040979e76 0x27672980008137 0x2051c7450001 0x5c400040a582fe)))) (q (q (q (w 0x2d608c8000814f 0x205cc1290001 0x1cbc00040bb9e9a 0x3160bd80008183) (w 0x2005c00b008d 0x3c5c0004047824e 0x32e3a080008193 0x2066c7490001)) (q (w 0x63400040cf8316 0x356428800081a3 0x206bc6090001 0x2ac00040db81ea) (w 0x37609280008157 0x2070c2e70001 0xe3400040ad815a 0x3a63ba800081cb))) (q (q (w 0x2077c1930001 0x83400040f3852e 0x3de0d2800081eb 0x207ccda10001) (w 0x7400040fb8356 0x3fe0a88000803b 0x2080ce090001 0x1b4000410384a2)) (q (w 0x416116800080db 0x2084c1bb0001 0x134000409f813e 0x67228000809b) (w 0x9e1b1802701c1 0x3a845df809d021d 0x48204ac095028e 0x1dc052410b80aa))))) (q (q (q (q (w 0xd64070407782aa 0x9c019814d0392 0x237c7218518814b 0x2da086c8e311d2) (w 0x10fc04a410f8262 0x54c0ab8096812b 0x50c09c8100812f 0x4aa04bc09701de)) (q (w 0xec21b8def029a 0x432077c03b062e 0x28c661803b0426 0xc5c0c281c9001e) (w 0x7407780330076 0xce02280d2803b 0x7401d8317030d 0x7401f80d2803b))) (q (q (w 0xee07385be803b 0x238447180631141 0xfe47288e9044e 0x3443d38de31551) (w 0x7da031c03b000e 0x338c46c86050dfa 0x1dc18b8033020e 0x18c18b81970392)) (q (w 0xc0404063803a 0x4446c86fd086e 0x3c01a80490746 0x7401d806301f2) (w 0x4240e440038f06 0x18e01a810501d2 0x2382000c0a70001 0x1de0c4858107c2)))) (q (q (q (w 0x152c46c807f0dfa 0x1e405b8c630ab6 0x12404687a701be 0x65c00081c900f2) (w 0x7403183171d52 0x4d2000c0030f06 0xcc0154063806a 0x5da03cc7830006)) (q (w 0x240b084b70122 0x2f404e83eb11ba 0xe8c75487830066 0x3f41a282de80ff) (w 0x96446e8143078a 0x1fc00381c900ba 0xc5c0cb80bd0746 0x1e0c7548409101a))) (q (q (w 0x1e9c2cd40078ab6 0x1e40038049011a 0x18c0008003003a 0x1d403b40019986) (w 0x152c0048c630ab6 0xc1446c86fd0e1a 0x12400783090616 0xd475487830032)) (q (w 0xc00e800101f2 0x156c00288fc800f 0x1c341e2854b13ca 0x44186831511ba) (w 0x1e0c204880d0746 0x156c01540059d52 0x12418583050e1a 0xd43c18033000a)))))) (q (q (q (q (q (w 0x40038cc301f2 0xea000c01d0006 0x3d8a001c0011a4e 0x20e447488c70b16) (w 0x3aa43c1814f085e 0xc05d80b51986 0xc5a000c0330002 0x5247068103026a)) (q (w 0x2001c0bd027a 0x37400e8003002a 0x234071816c8003 0x724743802d01d6) (w 0xc5c0da80d5017a 0x2d409080330216 0xc2c1828efc8007 0x77c5198356800b))) (q (q (w 0x30c01e80b114ba 0x14024814f0176 0x31c2a588d90dfa 0x352472c80950366) (w 0x6d409e8003038e 0x48418b87870126 0x4085860b016a 0x377a000c033017a)) (q (w 0xd406880cf0136 0x43c0df40038052 0x184011825b01e2 0x3dc1a180f5012e) (w 0x26438383650052 0x50c001831702fa 0x2940658033004e 0x52c0708359005e)))) (q (q (q (w 0x122002c001017a 0x9c00280ad014e 0x3841ac802f014a 0x1600080bd0296) (w 0xdd44048a590ee1 0x5f430280050322 0xcc0658003062e 0xd1401382ed0052)) (q (w 0x2940a1828b06ca 0x52c0708359005e 0x22001c001017a 0x29403680410236) (w 0x2f4017800300b2 0x40a580e106b2 0x5bc07b815e800b 0xbc0018059000a))) (q (q (w 0x40a580e106b2 0xb40e44003817a 0xbc05281430006 0x52c01380e106b2) (w 0x2d62000c0bd0002 0x71c02280fb0616 0x2384788806a8007 0x38340b240058152)) (q (w 0x1e000868b003e 0x85c534806911c1 0x20c45b826f1142 0x433c8b85052a) (w 0xb2a007c863100a 0xc0668dbf1e26 0x11400788dd00b6 0x20a420489d907f2))))) (q (q (q (q (w 0x44718679085e 0x3e47287870dfa 0xc5c007800711bd 0x3e00083170072) (w 0x4600083170071 0x29a44708f850405 0x23745c28295116e 0x38ac47283f9100a)) (q (w 0x22a00cc8df0002 0x13cc04785811d56 0xc066800504be 0x38ac46f801900b6) (w 0x19e41fc883f008a 0x1e1c37e800111c6 0x1c00888e5001e 0xe05f88d9062e))) (q (q (w 0x45469b80051141 0x3e47180011366 0x1e1c546842f1052 0x237400088df11ca) (w 0x2a344728e4300a2 0x2d43c386fd0002 0xc5c0c1800311d2 0x4600180b50002)) (q (w 0x143c385b90055 0x2394721805111ba 0x2d43c386fd151a 0x44715800311d2) (w 0x2d418b81830002 0x1a001c0030002 0x236400180b5062e 0x72c71581ae8007)))) (q (q (q (w 0xa400080e10fba 0x3242fc804e800f 0x2de2008c11d00fa 0x19425c86050d5a) (w 0x72200cc55b1c9a 0x190c51580d700e6 0x13cc5a0854b0b02 0x2374424886d0e96)) (q (w 0x2b4027401d8052 0x1bc38580430f1e 0x7a42f885f90012 0xd146d380e10392) (w 0x203426689690746 0x1140068011003a 0x239401488dd0002 0x117a008c0030156))) (q (q (w 0x444748645015e 0x2d447188df11c2 0x2394001802911ba 0x4c6d340118002) (w 0x4e02280f30392 0x170c4b48345000d 0x64436880d13b2 0x2ac00988e90c8a)) (q (w 0x237405a88e31eb6 0xc00088e50052 0x2e3c1e240078022 0xc4146829100e2) (w 0x92008c805107e 0x12e414582bd1c56 0x72419a8be901d6 0x1a8421685c1049e)))))))) (q (q (q (q (q (w 0x182c05581030d3e 0x19ec01488dd01da 0x1c023800111be 0x2e467540078006) (w 0x156c006803f0e0e 0xa40108ce3003e 0x1a2c00180b5062e 0x30c0034003800e)) (q (w 0x12a001c0150006 0x1e0018001008e 0x44440400d99fe 0x238c4748ae50a36) (w 0x405a8a8d001a 0x236447088df19fe 0x2d02006c8b711ba 0x472188e51e06))) (q (q (w 0x153c06c882c8023 0x26cc3698f63033e 0x26d44d2805f015e 0xa2c1ba88051016) (w 0x1c4748011096a 0x2d4001800d0ece 0xd3447088df19fe 0x1e45b88dd11b2)) (q (w 0xcda006c003002d 0x1e8472188e51e06 0x6c4748d750972 0x2a34001855b0be6) (w 0x236445b834d0002 0x2d400388dd002a 0x3942978708800f 0x21404383d501fe)))) (q (q (q (w 0x4e00180570ba6 0x1540764017800e 0x13200ec0030033 0x443cf83450746) (w 0x36c0008e4311ca 0x23a447080190006 0x33fc00b88dd0006 0x1512008c007016a)) (q (w 0x2de406284b90746 0x27c060801b0012 0x4c4748645052a 0xc00e88e511c6) (w 0x23740008a8d002a 0x1e00880b5000e 0x263148269154d 0x1a2c00180550131))) (q (q (w 0xcea003c0070023 0x4e003805b0006 0x299452c8009001d 0x358c41f88431412) (w 0x454680071366 0x4c57288e911c6 0x2646f84bf016a 0x6c71584650371)) (q (w 0x239446f8001000a 0xc02a80990cfe 0x23a403388e50012 0x2d4009800111c6) (w 0x15400380990cfe 0x1600a80110006 0x1e001805706f6 0x262c883b708dd))))) (q (q (q (w 0x19ac0d180531d7d 0xc30580a10cfe 0xd54025400f800a 0x4600180050002) (w 0xd5446f8f6508bd 0x239400888e91c86 0x238446e8001000a 0xd5446f4011816a)) (q (w 0x3c4508f650016 0x2b944748009118e 0xc00280110166 0x2d447188e111ba) (w 0x34003c015000e 0x237c715875e8013 0x239413e8355027e 0x15bc69681c908a2))) (q (q (w 0x228414980030f92 0x23a40008005006e 0x2d400488dd11c6 0x103c03d4001800e) (w 0x29142f781c90112 0x158c4c989e50eaa 0xdc400180550132 0x50002)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h79 h95 h97 h107 h109 h115 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2570515 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3609,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z999 82),Z1620,(R (R u115 Z2645 115) u123 123)⟩,⟨⟨(R Z295 u66 66),Z3868,(R Z295 u66 66),(R Z295 u66 66)⟩,(R Z1177 u95 95),(R u34 Z1918 34),(R u127 Z2840 127)⟩,⟨⟨Z497,Z4046,Z497,Z497⟩,(R u18 Z1306 18),(R u107 Z2093 107),(R u124 Z3111 124)⟩,⟨Z718,Z1471,Z2329,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3680,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1046 u17 17),(R u34 Z1720 34),Z2710⟩,⟨⟨(R Z348 u79 79),(R (R Z3897 u15 15) u79 79),(R Z348 u79 79),(R Z348 u79 79)⟩,Z1201,Z1983,Z2898⟩,⟨⟨(R Z559 u79 79),Z4109,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1347,(R u98 Z2158 98),(R u63 Z3137 63)⟩,⟨Z797,(R Z1499 u95 95),(R Z2376 u109 109),Z3337⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3759,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1077 18),(R u34 Z1801 34),Z2752⟩,⟨⟨Z387,Z3935,Z387,Z387⟩,Z1226,Z2020,Z2935⟩,⟨Z608,(R (R Z1392 u95 95) u123 123),(R u107 Z2218 107),Z3200⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1527,Z2459,Z3458⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3823,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1120 82),Z1850,Z2795⟩,⟨⟨(R u65 Z441 65),(R (R Z3972 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1267,Z2052,(R Z2964 u123 123)⟩,⟨(R (R Z667 u79 79) u109 109),Z1428,(R u107 Z2258 107),(R u63 Z3234 63)⟩,⟨(R u115 Z953 115),Z1547,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),Z3540⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3617,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1009 82),Z1630,(R (R (R Z2671 u50 50) u51 51) u60 60)⟩,⟨⟨Z307,Z3877,Z307,Z307⟩,(R Z1181 u95 95),(R u98 Z1937 98),(R u127 Z2847 127)⟩,⟨⟨(R Z509 u66 66),Z4056,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1322 82),(R u34 Z2119 34),(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨Z722,Z1480,(R u45 Z2333 45),(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3686,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,(R u98 Z1739 98),Z2724⟩,⟨⟨Z353,Z3903,Z353,Z353⟩,Z1211,Z1991,(R Z2907 u128 128)⟩,⟨⟨Z580,Z4137,Z580,Z580⟩,Z1362,Z2166,(R u127 Z3151 127)⟩,⟨Z817,Z1503,(R Z2380 u109 109),Z3357⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3764,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1087 18),(R u34 Z1813 34),Z2761⟩,⟨⟨Z400,Z3945,Z400,Z400⟩,Z1231,Z2030,Z2945⟩,⟨Z615,Z1397,(R (R u107 Z2222 107) u123 123),Z3210⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1532,Z2468,Z3493⟩⟩,⟨⟨⟨Z261,Z3830,Z261,Z261⟩,Z1132,(R u45 Z1872 45),(R Z2802 u114 114)⟩,⟨⟨(R u65 Z449 65),(R (R Z3980 u15 15) u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1274,Z2056,(R (R Z2991 u50 50) u60 60)⟩,⟨Z676,(R u124 Z1433 124),(R u124 Z2265 124),(R u63 Z3238 63)⟩,⟨(R u115 Z963 115),Z1551,(R u115 Z2621 115),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1021,Z1646,(R u124 (R u115 Z2681 115) 124)⟩,⟨⟨Z329,Z3881,Z329,Z329⟩,Z1187,(R u98 Z1944 98),Z2859⟩,⟨⟨Z520,Z4064,Z520,Z520⟩,(R u82 Z1329 82),(R u34 Z2131 34),(R (R u124 (R Z3122 u123 123) 124) u128 128)⟩,⟨Z789,Z1491,Z2345,Z3319⟩⟩,⟨⟨⟨Z159,Z3726,Z159,Z159⟩,Z1063,(R u107 Z1777 107),Z2739⟩,⟨⟨Z366,Z3914,Z366,Z366⟩,Z1215,Z2007,Z2912⟩,⟨⟨Z588,Z4161,Z588,Z588⟩,Z1369,(R u107 Z2201 107),(R u127 Z3163 127)⟩,⟨Z821,Z1510,(R u63 (R u45 Z2396 45) 63),Z3399⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1103 82),(R u98 Z1828 98),(R Z2779 u50 50)⟩,⟨⟨Z404,Z3956,Z404,Z404⟩,Z1235,Z2041,Z2955⟩,⟨(R u45 Z625 45),Z1406,(R (R Z2247 u43 43) u60 60),Z3223⟩,⟨Z934,Z1536,Z2476,Z3506⟩⟩,⟨⟨⟨Z276,Z3835,Z276,Z276⟩,Z1154,Z1888,(R u63 Z2808 63)⟩,⟨⟨Z459,Z4022,Z459,Z459⟩,(R Z1283 u81 81),Z2060,Z2997⟩,⟨Z698,(R u124 Z1439 124),(R u124 Z2269 124),(R u63 Z3244 63)⟩,⟨(R u18 Z972 18),(R u63 Z1562 63),(R u115 Z2627 115),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3642,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1037,(R (R Z1656 u95 95) u128 128),(R u124 Z2693 124)⟩,⟨⟨Z336,Z3885,Z336,Z336⟩,Z1197,Z1955,Z2883⟩,⟨⟨(R u107 Z547 107),Z4075,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1341,(R u98 Z2151 98),(R u63 (R u45 Z3127 45) 63)⟩,⟨Z793,(R Z1495 u95 95),Z2370,Z3327⟩⟩,⟨⟨⟨Z184,Z3739,Z184,Z184⟩,(R Z1070 u81 81),(R u107 Z1790 107),Z2748⟩,⟨⟨Z377,Z3924,Z377,Z377⟩,Z1222,Z2011,Z2922⟩,⟨Z594,(R Z1388 u95 95),(R u107 Z2209 107),Z3194⟩,⟨(R Z825 u79 79),Z1519,Z2435,Z3445⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3806,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1113 82),(R u98 Z1838 98),Z2787⟩,⟨⟨(R u1 Z424 1),(R (R Z3964 u15 15) u79 79),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1248,Z2045,(R Z2959 u123 123)⟩,⟨(R Z639 u15 15),(R u124 Z1424 124),(R u107 Z2254 107),(R Z3227 u128 128)⟩,⟨Z949,Z1541,(R Z2485 u128 128),Z3525⟩⟩,⟨⟨⟨Z287,Z3852,Z287,Z287⟩,Z1161,(R (R Z1903 u97 97) u109 109),(R u63 Z2821 63)⟩,⟨⟨(R Z483 u2 2),Z4035,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1290 18),Z2064,(R u124 Z3007 124)⟩,⟨Z712,Z1452,(R u45 Z2297 45),(R u127 Z3254 127)⟩,⟨(R u18 Z984 18),(R Z1574 u15 15),(R u115 Z2639 115),Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),Z1623,(R (R u115 Z2646 115) u123 123)⟩,⟨⟨(R Z296 u66 66),Z3873,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1178,(R u34 Z1922 34),(R u127 Z2841 127)⟩,⟨⟨Z498,Z4049,Z498,Z498⟩,Z1311,(R u107 Z2094 107),(R u124 Z3112 124)⟩,⟨Z719,Z1473,(R u45 Z2330 45),(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1048 u17 17),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2716⟩,⟨⟨(R Z350 u79 79),Z3900,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1202,Z1984,Z2901⟩,⟨⟨Z565,Z4110,Z565,Z565⟩,Z1350,(R u98 Z2160 98),(R u63 (R u45 Z3138 45) 63)⟩,⟨Z814,Z1500,(R Z2377 u109 109),Z3339⟩⟩,⟨⟨⟨Z194,Z3761,Z194,Z194⟩,(R u18 Z1081 18),(R u34 Z1802 34),Z2753⟩,⟨⟨Z388,Z3936,Z388,Z388⟩,Z1227,Z2021,Z2938⟩,⟨Z612,(R (R Z1393 u95 95) u123 123),(R (R u107 Z2219 107) u123 123),Z3201⟩,⟨(R u82 Z906 82),Z1528,Z2460,Z3488⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3826,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),Z1852,Z2799⟩,⟨⟨(R u65 Z443 65),(R (R Z3976 u15 15) u79 79),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1268,Z2053,Z2965⟩,⟨(R (R Z668 u79 79) u109 109),(R u124 Z1429 124),(R u124 (R u107 Z2259 107) 124),(R u63 Z3235 63)⟩,⟨Z960,Z1548,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3618,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1010 82),Z1631,(R u124 (R u115 Z2678 115) 124)⟩,⟨⟨Z310,Z3878,Z310,Z310⟩,Z1182,(R u98 Z1938 98),(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨(R Z510 u66 66),Z4060,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1323 82),(R u34 Z2125 34),(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨Z723,Z1482,(R u45 Z2339 45),(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3688,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2726⟩,⟨⟨Z356,Z3906,Z356,Z356⟩,Z1212,Z1999,(R Z2909 u128 128)⟩,⟨⟨Z581,Z4140,Z581,Z581⟩,Z1363,(R u107 Z2197 107),(R u127 Z3152 127)⟩,⟨Z818,Z1504,Z2382,Z3380⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3765,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1088 18),(R u34 Z1814 34),Z2767⟩,⟨⟨Z401,Z3946,Z401,Z401⟩,Z1232,Z2031,Z2946⟩,⟨Z616,Z1399,Z2223,Z3220⟩,⟨Z917,Z1533,Z2470,Z3495⟩⟩,⟨⟨⟨Z262,Z3831,Z262,Z262⟩,Z1141,(R Z1875 u33 33),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z450 65),Z4017,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1277,Z2057,(R u124 Z2992 124)⟩,⟨Z694,(R u124 Z1436 124),(R u124 Z2266 124),(R u63 Z3240 63)⟩,⟨(R Z964 u81 81),Z1552,(R u115 Z2623 115),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3633,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,Z1649,(R u124 (R u115 Z2682 115) 124)⟩,⟨⟨Z330,Z3882,Z330,Z330⟩,Z1190,(R u98 Z1948 98),Z2880⟩,⟨⟨Z541,Z4067,Z541,Z541⟩,(R u82 Z1331 82),(R u34 Z2132 34),Z3124⟩,⟨Z790,Z1492,Z2367,Z3321⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3733,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1064,(R u115 Z1778 115),Z2743⟩,⟨⟨Z369,Z3917,Z369,Z369⟩,Z1216,Z2008,Z2915⟩,⟨⟨Z590,Z4164,Z590,Z590⟩,Z1370,(R u107 Z2203 107),(R u127 Z3165 127)⟩,⟨Z822,Z1513,(R u127 (R u107 Z2414 107) 127),Z3417⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3800,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1107 82),(R u98 Z1829 98),Z2781⟩,⟨⟨Z405,Z3957,Z405,Z405⟩,Z1236,Z2042,Z2956⟩,⟨(R u45 Z627 45),Z1411,(R u107 Z2250 107),(R Z3224 u128 128)⟩,⟨(R (R Z940 u17 17) u51 51),Z1538,Z2479,Z3517⟩⟩,⟨⟨⟨Z281,Z3837,Z281,Z281⟩,Z1155,Z1894,(R u63 Z2814 63)⟩,⟨⟨Z460,Z4029,Z460,Z460⟩,(R Z1285 u81 81),Z2061,Z2998⟩,⟨Z701,(R u124 Z1440 124),(R u45 Z2283 45),(R u63 Z3245 63)⟩,⟨(R u18 Z974 18),(R u63 Z1566 63),(R u115 Z2630 115),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3661,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,(R (R Z1657 u95 95) u128 128),Z2700⟩,⟨⟨Z342,Z3886,Z342,Z342⟩,Z1198,Z1958,Z2884⟩,⟨⟨(R u107 Z548 107),Z4076,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1343,(R u98 Z2152 98),(R u63 Z3128 63)⟩,⟨Z794,(R Z1496 u95 95),Z2371,Z3328⟩⟩,⟨⟨⟨Z185,Z3741,Z185,Z185⟩,(R Z1072 u81 81),(R u115 Z1791 115),Z2749⟩,⟨⟨Z378,Z3925,Z378,Z378⟩,Z1223,Z2013,Z2928⟩,⟨Z597,(R (R Z1389 u95 95) u123 123),(R u107 Z2211 107),Z3195⟩,⟨(R Z826 u79 79),Z1520,Z2446,Z3446⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3808,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1114 82),(R u98 Z1839 98),Z2788⟩,⟨⟨(R u65 Z434 65),(R (R Z3965 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1262,Z2046,(R Z2960 u123 123)⟩,⟨Z650,Z1425,(R u124 (R u107 Z2255 107) 124),(R Z3229 u128 128)⟩,⟨(R u115 Z950 115),Z1542,(R Z2486 u128 128),Z3534⟩⟩,⟨⟨⟨Z288,Z3854,Z288,Z288⟩,Z1167,(R (R Z1904 u97 97) u109 109),(R u63 Z2826 63)⟩,⟨⟨Z486,Z4038,Z486,Z486⟩,(R u18 Z1299 18),(R u45 Z2070 45),(R Z3016 u114 114)⟩,⟨Z713,Z1455,(R u45 Z2299 45),(R u127 Z3255 127)⟩,⟨(R u18 Z985 18),Z1606,(R (R u115 Z2641 115) u123 123),Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1007 82),Z1628,Z2647⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,(R Z1179 u95 95),(R u98 Z1932 98),(R u127 (R u115 Z2843 115) 127)⟩,⟨⟨(R Z506 u66 66),Z4050,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u82 Z1316 82),(R u107 Z2106 107),(R u124 Z3113 124)⟩,⟨Z720,Z1478,(R u45 Z2331 45),(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3683,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1051,(R u98 Z1735 98),Z2721⟩,⟨⟨(R Z351 u79 79),Z3901,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1203,Z1985,Z2904⟩,⟨⟨Z567,Z4113,Z567,Z567⟩,Z1353,(R u98 Z2161 98),(R u63 Z3139 63)⟩,⟨Z815,Z1501,(R Z2378 u109 109),Z3341⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3762,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1082 18),(R u34 Z1810 34),Z2755⟩,⟨⟨Z398,Z3939,Z398,Z398⟩,Z1228,Z2025,Z2943⟩,⟨Z613,Z1394,(R (R u107 Z2220 107) u123 123),Z3208⟩,⟨(R u82 Z907 82),Z1529,Z2462,Z3489⟩⟩,⟨⟨⟨Z244,Z3827,Z244,Z244⟩,Z1126,(R u45 Z1860 45),(R Z2800 u114 114)⟩,⟨⟨(R u65 Z446 65),(R (R Z3977 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1271,Z2054,Z2972⟩,⟨(R (R Z670 u79 79) u109 109),(R u124 Z1430 124),(R u124 Z2261 124),(R u63 Z3236 63)⟩,⟨(R u115 Z961 115),Z1549,(R u115 Z2525 115),Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3619,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1011 82),Z1643,(R u115 Z2679 115)⟩,⟨⟨Z319,Z3879,Z319,Z319⟩,Z1184,(R u98 Z1942 98),(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨Z512,Z4061,Z512,Z512⟩,(R u82 Z1325 82),(R u34 Z2126 34),(R (R u124 (R Z3120 u123 123) 124) u128 128)⟩,⟨Z777,Z1483,Z2341,Z3317⟩⟩,⟨⟨⟨Z139,Z3697,Z139,Z139⟩,Z1058,Z1746,Z2731⟩,⟨⟨Z357,Z3909,Z357,Z357⟩,Z1213,Z2005,(R Z2910 u128 128)⟩,⟨⟨Z586,Z4158,Z586,Z586⟩,Z1364,(R u107 Z2198 107),(R u127 Z3154 127)⟩,⟨Z819,Z1507,(R u63 (R u45 Z2385 45) 63),Z3384⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3767,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1094 18),(R u98 Z1826 98),Z2768⟩,⟨⟨Z402,Z3949,Z402,Z402⟩,Z1233,Z2039,Z2947⟩,⟨Z617,Z1400,Z2236,Z3221⟩,⟨Z922,Z1534,Z2472,Z3496⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3832,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1151,Z1881,(R Z2805 u114 114)⟩,⟨⟨(R u65 Z452 65),Z4018,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1280,Z2058,(R u124 Z2994 124)⟩,⟨Z695,Z1437,Z2267,(R u63 Z3241 63)⟩,⟨Z970,(R u63 Z1557 63),(R u115 Z2624 115),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3639,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,(R (R Z1654 u95 95) u128 128),(R u124 Z2690 124)⟩,⟨⟨Z332,Z3883,Z332,Z332⟩,Z1191,(R u98 Z1949 98),Z2881⟩,⟨⟨(R u107 Z542 107),Z4070,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u82 Z1332 82),(R u98 Z2145 98),(R u63 Z3125 63)⟩,⟨Z791,Z1493,Z2368,Z3323⟩⟩,⟨⟨⟨Z172,Z3735,Z172,Z172⟩,Z1065,(R u115 (R u107 Z1780 107) 115),Z2744⟩,⟨⟨Z374,Z3918,Z374,Z374⟩,Z1217,Z2009,Z2916⟩,⟨⟨Z591,Z4166,Z591,Z591⟩,Z1375,(R u107 Z2205 107),(R Z3175 u109 109)⟩,⟨Z823,Z1515,(R u127 Z2416 127),Z3437⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3801,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1108 82),(R u98 Z1836 98),Z2782⟩,⟨⟨(R u1 Z415 1),Z3960,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1239,Z2043,Z2957⟩,⟨(R u45 Z628 45),Z1421,(R u124 (R u107 Z2252 107) 124),(R Z3225 u128 128)⟩,⟨(R (R Z941 u17 17) u51 51),Z1539,(R Z2482 u128 128),Z3521⟩⟩,⟨⟨⟨Z282,Z3840,Z282,Z282⟩,Z1156,(R (R Z1899 u97 97) u109 109),(R u63 Z2815 63)⟩,⟨⟨Z471,Z4030,Z471,Z471⟩,(R Z1286 u81 81),Z2062,(R u124 Z3003 124)⟩,⟨Z703,Z1441,(R u45 Z2285 45),(R u63 Z3246 63)⟩,⟨(R u18 Z981 18),(R u63 Z1568 63),(R u115 Z2633 115),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3665,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1039,(R Z1658 u128 128),Z2703⟩,⟨⟨Z345,Z3895,Z345,Z345⟩,Z1199,Z1979,Z2895⟩,⟨⟨(R u107 Z554 107),Z4078,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1345,(R u98 Z2154 98),(R u63 Z3135 63)⟩,⟨Z795,(R Z1497 u95 95),Z2374,Z3333⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3756,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1074 u81 81),(R u115 (R u107 Z1792 107) 115),Z2750⟩,⟨⟨Z381,Z3928,Z381,Z381⟩,Z1224,Z2016,Z2933⟩,⟨Z598,(R (R Z1390 u95 95) u123 123),(R u107 Z2214 107),Z3198⟩,⟨(R Z827 u79 79),Z1521,Z2456,Z3452⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3809,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1115 82),(R u98 Z1840 98),Z2793⟩,⟨⟨(R u65 Z437 65),(R (R Z3966 u15 15) u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1264,Z2047,(R Z2961 u123 123)⟩,⟨Z652,Z1426,(R u107 Z2256 107),(R u63 Z3232 63)⟩,⟨Z951,Z1545,(R Z2487 u128 128),Z3536⟩⟩,⟨⟨⟨Z289,Z3861,Z289,Z289⟩,Z1168,Z1905,(R u127 Z2834 127)⟩,⟨⟨Z489,Z4041,Z489,Z489⟩,(R u18 Z1302 18),(R u45 Z2083 45),(R u63 Z3031 63)⟩,⟨Z716,Z1469,(R u45 Z2300 45),(R u127 Z3260 127)⟩,⟨(R u82 Z997 82),Z1617,(R (R u115 Z2642 115) u123 123),Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1008 82),Z1629,Z2666⟩,⟨⟨Z303,Z3875,Z303,Z303⟩,(R Z1180 u95 95),(R u98 Z1936 98),(R u127 Z2846 127)⟩,⟨⟨(R Z507 u66 66),Z4053,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1319 82),(R (R Z2115 u97 97) u109 109),(R u124 Z3117 124)⟩,⟨Z721,Z1479,(R u45 Z2332 45),(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,(R u98 Z1736 98),Z2722⟩,⟨⟨(R Z352 u79 79),Z3902,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1210,Z1988,(R Z2906 u128 128)⟩,⟨⟨Z569,Z4136,Z569,Z569⟩,Z1356,(R u98 Z2163 98),(R u63 (R u45 Z3140 45) 63)⟩,⟨Z816,Z1502,(R Z2379 u109 109),Z3342⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3763,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1083 18),(R u34 Z1811 34),Z2756⟩,⟨⟨Z399,(R (R Z3940 u15 15) u79 79),Z399,Z399⟩,Z1230,Z2028,Z2944⟩,⟨Z614,Z1395,(R (R u107 Z2221 107) u123 123),Z3209⟩,⟨(R u82 Z910 82),Z1530,Z2465,Z3491⟩⟩,⟨⟨⟨Z249,Z3829,Z249,Z249⟩,Z1129,(R u45 Z1866 45),(R Z2801 u114 114)⟩,⟨⟨(R u65 Z447 65),(R (R Z3978 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1273,Z2055,(R (R Z2989 u50 50) u60 60)⟩,⟨Z671,Z1432,Z2262,(R u63 Z3237 63)⟩,⟨(R u115 Z962 115),Z1550,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3620,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),Z1644,(R u115 Z2680 115)⟩,⟨⟨(R Z326 u15 15),Z3880,(R Z326 u15 15),(R Z326 u15 15)⟩,Z1185,(R u98 Z1943 98),(R u127 Z2852 127)⟩,⟨⟨Z515,Z4062,Z515,Z515⟩,(R u82 Z1328 82),(R u34 Z2128 34),(R u124 (R Z3121 u123 123) 124)⟩,⟨Z788,Z1490,Z2343,Z3318⟩⟩,⟨⟨⟨Z146,Z3703,Z146,Z146⟩,Z1059,(R (R (R Z1770 u33 33) u43 43) u51 51),Z2733⟩,⟨⟨Z365,Z3913,Z365,Z365⟩,Z1214,Z2006,(R Z2911 u128 128)⟩,⟨⟨Z587,Z4159,Z587,Z587⟩,Z1367,(R u107 Z2200 107),(R u127 Z3161 127)⟩,⟨Z820,Z1509,(R u63 Z2390 63),Z3397⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3774,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1100,(R u98 Z1827 98),(R Z2778 u50 50)⟩,⟨⟨Z403,Z3952,Z403,Z403⟩,Z1234,Z2040,Z2948⟩,⟨Z618,Z1402,Z2241,Z3222⟩,⟨Z925,Z1535,Z2474,Z3498⟩⟩,⟨⟨⟨Z275,Z3833,Z275,Z275⟩,Z1153,Z1882,Z2806⟩,⟨⟨Z455,Z4019,Z455,Z455⟩,(R Z1282 u81 81),Z2059,(R u124 Z2995 124)⟩,⟨Z697,(R u124 Z1438 124),(R u124 Z2268 124),(R u63 Z3243 63)⟩,⟨(R u18 Z971 18),(R u63 Z1560 63),(R u115 Z2626 115),Z3579⟩⟩⟩,⟨⟨⟨⟨Z113,Z3641,Z113,Z113⟩,Z1027,(R (R Z1655 u95 95) u128 128),(R u124 Z2691 124)⟩,⟨⟨Z333,Z3884,Z333,Z333⟩,Z1192,(R u98 Z1950 98),Z2882⟩,⟨⟨Z546,Z4074,Z546,Z546⟩,Z1337,(R u98 Z2148 98),(R u63 Z3126 63)⟩,⟨Z792,(R Z1494 u95 95),Z2369,Z3325⟩⟩,⟨⟨⟨Z175,Z3738,Z175,Z175⟩,Z1069,(R u115 (R u107 Z1789 107) 115),Z2747⟩,⟨⟨Z375,(R (R Z3919 u15 15) u79 79),Z375,Z375⟩,Z1218,Z2010,Z2920⟩,⟨Z593,Z1381,(R u107 Z2207 107),Z3177⟩,⟨(R Z824 u79 79),Z1516,(R u127 (R u107 Z2425 107) 127),Z3439⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3803,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1109 82),(R u98 Z1837 98),Z2783⟩,⟨⟨(R u1 Z417 1),(R (R Z3963 u15 15) u79 79),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1242,Z2044,Z2958⟩,⟨(R u45 Z637 45),Z1423,(R u107 Z2253 107),(R Z3226 u128 128)⟩,⟨Z948,Z1540,(R Z2484 u128 128),Z3524⟩⟩,⟨⟨⟨Z283,Z3849,Z283,Z283⟩,Z1158,(R (R Z1900 u97 97) u109 109),(R u63 Z2820 63)⟩,⟨⟨Z472,Z4034,Z472,Z472⟩,Z1288,Z2063,(R u124 Z3004 124)⟩,⟨Z707,Z1447,(R u45 Z2294 45),(R u63 Z3247 63)⟩,⟨(R u18 Z983 18),(R u63 Z1571 63),(R u115 Z2636 115),Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3668,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1044 u17 17),(R u34 Z1719 34),Z2707⟩,⟨⟨(R Z347 u79 79),Z3896,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1200,Z1982,Z2897⟩,⟨⟨(R u107 Z558 107),Z4105,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1346,(R u98 Z2157 98),(R u63 (R u45 Z3136 45) 63)⟩,⟨Z796,Z1498,Z2375,Z3335⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3758,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1076,Z1799,Z2751⟩,⟨⟨Z384,Z3931,Z384,Z384⟩,Z1225,Z2019,Z2934⟩,⟨Z604,(R Z1391 u123 123),(R (R u107 Z2217 107) u123 123),Z3199⟩,⟨(R Z828 u79 79),Z1525,Z2458,Z3456⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3817,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1119 82),(R u98 Z1841 98),Z2794⟩,⟨⟨(R u65 Z440 65),(R (R Z3969 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1265,Z2051,(R Z2962 u123 123)⟩,⟨(R (R Z666 u79 79) u109 109),(R u124 Z1427 124),(R u124 (R u107 Z2257 107) 124),(R u63 Z3233 63)⟩,⟨(R u115 Z952 115),Z1546,Z2488,Z3538⟩⟩,⟨⟨⟨Z293,Z3866,Z293,Z293⟩,(R Z1176 u95 95),(R u34 Z1906 34),(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨Z492,Z4045,Z492,Z492⟩,(R u18 Z1303 18),(R (R Z2088 u33 33) u43 43),(R (R (R Z3042 u43 43) u51 51) u60 60)⟩,⟨Z717,Z1470,(R u45 Z2302 45),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128)⟩,⟨(R u82 Z998 82),Z1618,(R (R u115 Z2644 115) u123 123),Z3602⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
