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
private def s1872411 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 129206375243915) (lf 3359083) (lf 9518817198302440800262)) (node (lf 50029725442067) (lf 118761350283414) (lf 1876154) (lf 50029725442067)) (node (lf 129204361715851) (lf 130857454583974) (lf 129204361715851) (lf 129204361715851)) (node (lf 12416639157) (lf 16443662549) (lf 12416639157) (lf 12416639157))) (node (node (lf 9597722763) (lf 1504246261309063182) (lf 3539325) (lf 9597722763)) (node (lf 6509830161) (lf 1810525) (lf 6509830161) (lf 6509830161)) (node (lf 1071953480082866342) (lf 9224444023324234498250) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1126003273486385306) (lf 16846315707) (lf 1126003273486385306) (lf 1126003273486385306))) (node (node (lf 783705509597364358) (lf 123709085573325) (lf 1573027) (lf 783705509597364358)) (node (lf 1384611) (lf 1843423) (lf 1384611) (lf 1384611)) (node (lf 132504104607917) (lf 9298226494919463764140) (lf 132504104607917) (lf 132504104607917)) (node (lf 106115557073053) (lf 1958111) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 7748434236364146507923) (lf 14832804051) (lf 1523894) (lf 7748434236364146507923)) (node (lf 6715398561535624495238) (lf 16309379299) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12416622771) (lf 1085498367919587504) (lf 12416622771) (lf 12416622771)) (node (lf 125358554317000) (lf 3547567) (lf 125358554317000) (lf 125358554317000)))) (node (node (node (lf 1204363) (lf 128656552321162) (lf 3457393) (lf 1204363)) (node (lf 85772310036618) (lf 15101272277) (lf 13825998926) (lf 85772310036618)) (node (lf 8633913990596238000266) (lf 16175145161) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 101717107875993) (lf 9298262528114529304756) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 11476885643) (lf 8191291231262545068174) (lf 12483428368) (lf 11476885643)) (node (lf 123708011454621) (lf 68725987057693) (lf 123708011454621) (lf 123708011454621)) (node (lf 1450033) (lf 9224444022773874507946) (lf 1450033) (lf 1450033)) (node (lf 68723570745373) (lf 68727329366077) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 1187857) (lf 132506252353741) (lf 16107462768) (lf 1187857)) (node (lf 1876137) (lf 1585320401323098144) (lf 1876137) (lf 1876137)) (node (lf 1466419) (lf 16175194287) (lf 1466419) (lf 1466419)) (node (lf 106115557105825) (lf 3482023) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 1237015) (lf 16443482325) (lf 1491034) (lf 1237015)) (node (lf 15637749927) (lf 1941733) (lf 15637749927) (lf 15637749927)) (node (lf 12685090997) (lf 138005152948435) (lf 12685090997) (lf 12685090997)) (node (lf 1695943) (lf 3440975) (lf 1695943) (lf 1695943)))) (node (node (node (lf 4764852231) (lf 15906480331) (lf 3252619) (lf 4764852231)) (node (lf 121506840682651) (lf 15101272217) (lf 15705047146) (lf 121506840682651)) (node (lf 12684992683) (lf 16175145129) (lf 12684992683) (lf 12684992683)) (node (lf 12953526441) (lf 16376463576) (lf 12953526441) (lf 12953526441))) (node (node (lf 1171471) (lf 8781650092016033906830) (lf 11678220316) (lf 1171471)) (node (lf 1008894837687255184) (lf 123709890863261) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 97318524526737) (lf 139104396091627) (lf 97318524526737) (lf 97318524526737)) (node (lf 106115557187741) (lf 1711436585126035516) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 7674638256168252850316) (lf 8855378520966094717072) (lf 1573038) (lf 7674638256168252850316)) (node (lf 100617059377319) (lf 123710025179297) (lf 100617059377319) (lf 100617059377319)) (node (lf 102816619585683) (lf 1958095) (lf 102816619585683) (lf 102816619585683)) (node (lf 106115489988768) (lf 3473695) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 12282175639) (lf 14967054535) (lf 15704965226) (lf 12282175639)) (node (lf 1400875) (lf 16040927399) (lf 1400875) (lf 1400875)) (node (lf 101717107957911) (lf 134706483585203) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564270279) (lf 3473755) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 11208417415) (lf 14832738445) (lf 3391869) (lf 11208417415)) (node (lf 1318945) (lf 15101272265) (lf 131955220676686) (lf 1318945)) (node (lf 15906349229) (lf 1630361895557480490) (lf 15906349229) (lf 15906349229)) (node (lf 138001394393243) (lf 16980599027) (lf 138001394393243) (lf 138001394393243))) (node (node (lf 113809185431687) (lf 62127843434513) (lf 1425571) (lf 113809185431687)) (node (lf 1400995) (lf 1008927826794610844) (lf 1400995) (lf 1400995)) (node (lf 106114751783057) (lf 139104127639725) (lf 106114751783057) (lf 106114751783057)) (node (lf 103916399599773) (lf 1139548161054572732) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 14161207443) (lf 16309199059) (lf 1876142) (lf 14161207443)) (node (lf 100617059360903) (lf 1013431976714764496) (lf 100617059360903) (lf 100617059360903)) (node (lf 6863008549520194945170) (lf 1657386792527921200) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1745097) (lf 3309867) (lf 1745097) (lf 1745097))) (node (node (lf 7969714099905612644488) (lf 14967005335) (lf 1573050) (lf 7969714099905612644488)) (node (lf 102815948431499) (lf 16040648871) (lf 102815948431499) (lf 102815948431499)) (node (lf 101167352135830) (lf 1126034063570387122) (lf 101167352135830) (lf 101167352135830)) (node (lf 15638143177) (lf 3408225) (lf 15638143177) (lf 15638143177))))) (node (node (node (node (lf 1138823) (lf 129206509461643) (lf 3457387) (lf 1138823)) (node (lf 50029725442059) (lf 122060287819926) (lf 15704997994) (lf 50029725442059)) (node (lf 129205167022219) (lf 130857051930790) (lf 129205167022219) (lf 129205167022219)) (node (lf 106115288719529) (lf 16443662517) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 10403045515) (lf 1504246261309030414) (lf 3383707) (lf 10403045515)) (node (lf 53328528777233) (lf 68725987057755) (lf 53328528777233) (lf 53328528777233)) (node (lf 1071953480082866318) (lf 9224444023324234498218) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1126002723126591642) (lf 16846250171) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 927820697673220230) (lf 123709085573321) (lf 13825761358) (lf 927820697673220230)) (node (lf 1482915) (lf 15101321423) (lf 1482915) (lf 1482915)) (node (lf 106114751733905) (lf 9298240007367613317292) (lf 106114751733905) (lf 106114751733905)) (node (lf 139101174472877) (lf 16779165918) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 15944596496403) (lf 16443416787) (lf 1573046) (lf 15944596496403)) (node (lf 7046832169) (lf 1089999767986790562) (lf 7046832169) (lf 7046832169)) (node (lf 12685058227) (lf 1085498367650955440) (lf 12685058227) (lf 12685058227)) (node (lf 1630279) (lf 3342661) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1335435) (lf 128656686538890) (lf 3482023) (lf 1335435)) (node (lf 1286173) (lf 1777877) (lf 1572954) (lf 1286173)) (node (lf 3288703019) (lf 16175145129) (lf 3288703019) (lf 3288703019)) (node (lf 12416639145) (lf 16443580633) (lf 12416639145) (lf 12416639145))) (node (node (lf 13624369291) (lf 8781587041621250719886) (lf 12886081552) (lf 13624369291)) (node (lf 106113677861009) (lf 139103322218709) (lf 106113677861009) (lf 106113677861009)) (node (lf 62125695639569) (lf 1941613) (lf 62125695639569) (lf 62125695639569)) (node (lf 1423171020843745308) (lf 1711436585663037532) (lf 1423171020843745308) (lf 1423171020843745308))) (node (node (lf 44531361898509) (lf 123709085556881) (lf 16912769148) (lf 44531361898509)) (node (lf 1482925) (lf 1585320401323032608) (lf 1482925) (lf 1482925)) (node (lf 102816619602099) (lf 1958123) (lf 102816619602099) (lf 102816619602099)) (node (lf 106115288670369) (lf 3547567) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 1677910023) (lf 16443416725) (lf 15033876576) (lf 1677910023)) (node (lf 12416589993) (lf 2007269) (lf 12416589993) (lf 12416589993)) (node (lf 16443187381) (lf 138005152948403) (lf 16443187381) (lf 16443187381)) (node (lf 13893165191) (lf 3457359) (lf 13893165191) (lf 13893165191)))) (node (node (node (lf 10134610055) (lf 14832771277) (lf 3449251) (lf 10134610055)) (node (lf 121508719730843) (lf 1777865) (lf 16107700336) (lf 121508719730843)) (node (lf 15906218155) (lf 1630362445917470794) (lf 15906218155) (lf 15906218155)) (node (lf 12953526425) (lf 16376463544) (lf 12953526425) (lf 12953526425))) (node (node (lf 5301739535) (lf 1712209) (lf 12215091228) (lf 5301739535)) (node (lf 1008911880453062800) (lf 139103053717661) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 132503030849709) (lf 132507057873101) (lf 132503030849709) (lf 132503030849709)) (node (lf 139101174472891) (lf 139104664527037) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 12013707411) (lf 8855446076609906966672) (lf 13825851470) (lf 12013707411)) (node (lf 96218610196615) (lf 123710025113761) (lf 96218610196615) (lf 96218610196615)) (node (lf 133603213631667) (lf 1958063) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115221553312) (lf 3522847) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 12282159251) (lf 14967054487) (lf 16107618416) (lf 12282159251)) (node (lf 1342096881098178570) (lf 15637995687) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 101717107859607) (lf 133605898215603) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638012103) (lf 3539291) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 13355901063) (lf 8707854109071898132620) (lf 3416479) (lf 13355901063)) (node (lf 2214830105) (lf 1558296054712647754) (lf 138552290541646) (lf 2214830105)) (node (lf 97318524510375) (lf 138004616012003) (lf 97318524510375) (lf 97318524510375)) (node (lf 846779546229620890) (lf 16980599019) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 113811198713999) (lf 62127843418129) (lf 1490979) (lf 113811198713999)) (node (lf 1466531) (lf 1135030266232471708) (lf 1466531) (lf 1466531)) (node (lf 132504104607919) (lf 130307900154029) (lf 132504104607919) (lf 132504104607919)) (node (lf 139100906021037) (lf 1139548160517701820) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 12013756563) (lf 16309182611) (lf 15704899690) (lf 12013756563)) (node (lf 12282355879) (lf 1013431976714764448) (lf 12282355879) (lf 12282355879)) (node (lf 8929043885775664726162) (lf 1657386792527724592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1876169) (lf 3211569) (lf 1876169) (lf 1876169))) (node (node (lf 7969822190145161560200) (lf 14966907031) (lf 13825949774) (lf 7969822190145161560200)) (node (lf 129205167038635) (lf 130857454813382) (lf 129205167038635) (lf 129205167038635)) (node (lf 101167352037526) (lf 1126033512673722546) (lf 101167352037526) (lf 101167352037526)) (node (lf 1663051) (lf 3473761) (lf 1663051) (lf 1663051))))) (node (node (node (node (lf 1204359) (lf 128656686547147) (lf 3375473) (lf 1204359)) (node (lf 102814874558611) (lf 122059885166742) (lf 16107651184) (lf 102814874558611)) (node (lf 6862972516324592599178) (lf 1908841) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 106115288719513) (lf 16980549845) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 11476787339) (lf 114912858300615) (lf 11678122000) (lf 11476787339)) (node (lf 106113677893785) (lf 53332555816989) (lf 106113677893785) (lf 106113677893785)) (node (lf 1071953480082833550) (lf 9224444023324234301610) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1548349) (lf 2072701) (lf 1548349) (lf 1548349))) (node (node (lf 927837190414786698) (lf 132506252353743) (lf 1335386) (lf 927837190414786698)) (node (lf 1417385) (lf 1827023) (lf 1417385) (lf 1417385)) (node (lf 132504104607913) (lf 16175194347) (lf 132504104607913) (lf 132504104607913)) (node (lf 9298023808193998979228) (lf 3293443) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 46731190542357) (lf 14832836821) (lf 1491011) (lf 46731190542357)) (node (lf 11879653543) (lf 1876195) (lf 11879653543) (lf 11879653543)) (node (lf 12148170901) (lf 1990771) (lf 12148170901) (lf 12148170901)) (node (lf 13893181639) (lf 3359055) (lf 13893181639) (lf 13893181639)))) (node (node (node (lf 1335443) (lf 14027432139) (lf 3506545) (lf 1335443)) (node (lf 85837127663781805736280084) (lf 15101272265) (lf 15033958496) (lf 85837127663781805736280084)) (node (lf 4094042157) (lf 1908937) (lf 4094042157) (lf 4094042157)) (node (lf 12416639129) (lf 16443580601) (lf 12416639129) (lf 12416639129))) (node (node (lf 13624500363) (lf 8781650092566125297806) (lf 12215058456) (lf 13624500363)) (node (lf 123708011454617) (lf 123709890928797) (lf 123708011454617) (lf 123708011454617)) (node (lf 1369121227708629008) (lf 68727060930667) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 106115557187765) (lf 1711436585663037500) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 114909770817679) (lf 132506252353737) (lf 1491118) (lf 114909770817679)) (node (lf 1876149) (lf 1585320401054597152) (lf 1876149) (lf 1876149)) (node (lf 133602945179827) (lf 16040943823) (lf 133602945179827) (lf 133602945179827)) (node (lf 106115490054320) (lf 3522845) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 100615582834835) (lf 14967054547) (lf 1491045) (lf 100615582834835)) (node (lf 15637815465) (lf 15638225095) (lf 15637815465) (lf 15637815465)) (node (lf 16443220149) (lf 134706483716307) (lf 16443220149) (lf 16443220149)) (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)))) (node (node (node (lf 11208351879) (lf 15906513101) (lf 3219847) (lf 11208351879)) (node (lf 121508719730837) (lf 1777817) (lf 16913006716) (lf 121508719730837)) (node (lf 12685025453) (lf 1630362445917470762) (lf 12685025453) (lf 12685025453)) (node (lf 7084382990303170461848) (lf 16376332472) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 96216999387275) (lf 62128917192783) (lf 12483526684) (lf 96216999387275)) (node (lf 352291) (lf 139103053652125) (lf 352291) (lf 352291)) (node (lf 106114751783081) (lf 132507057873069) (lf 106114751783081) (lf 106114751783081)) (node (lf 103916399665309) (lf 1139548161054703836) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 10403111059) (lf 8855446076609906933904) (lf 1425498) (lf 10403111059)) (node (lf 11745435815) (lf 123709890961569) (lf 11745435815) (lf 11745435815)) (node (lf 133602945163411) (lf 16040714415) (lf 133602945163411) (lf 133602945163411)) (node (lf 11953940565911115726914) (lf 3195173) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 12282159239) (lf 14564253847) (lf 16241836146) (lf 12282159239)) (node (lf 102816082665643) (lf 16040878279) (lf 102816082665643) (lf 102816082665643)) (node (lf 100617327796375) (lf 1126034063570518226) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564335817) (lf 3318163) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 13356032135) (lf 1695823) (lf 3473789) (lf 13356032135)) (node (lf 2214830097) (lf 1558296054712647706) (lf 2214830097) (lf 2214830097)) (node (lf 131403519221927) (lf 138004481728715) (lf 131403519221927) (lf 131403519221927)) (node (lf 1126003273486450858) (lf 16980598971) (lf 1126003273486450858) (lf 1126003273486450858))) (node (node (lf 113811198697611) (lf 62127843385361) (lf 1491107) (lf 113811198697611)) (node (lf 1859747) (lf 1135030266232406172) (lf 1859747) (lf 1859747)) (node (lf 132503030849681) (lf 139104396091565) (lf 132503030849681) (lf 132503030849681)) (node (lf 139100906021021) (lf 2056431) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 14161240211) (lf 133055135768722) (lf 16107552880) (lf 14161240211)) (node (lf 11745419399) (lf 1013431976446263456) (lf 11745419399) (lf 11745419399)) (node (lf 8929061900174174208146) (lf 1657386792259289136) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1745101) (lf 3244349) (lf 1745101) (lf 1745101))) (node (node (lf 1269787) (lf 122060287918278) (lf 1523802) (lf 1269787)) (node (lf 102816082649227) (lf 130857454813350) (lf 102816082649227) (lf 102816082649227)) (node (lf 100617260679318) (lf 2007157) (lf 100617260679318) (lf 100617260679318)) (node (lf 58829979639883) (lf 3490145) (lf 58829979639883) (lf 58829979639883))))) (node (node (node (node (lf 1335431) (lf 113263389532298) (lf 3408241) (lf 1335431)) (node (lf 102814874558603) (lf 1777753) (lf 16912957564) (lf 102814874558603)) (node (lf 8633859947400709554314) (lf 1974505) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12953526455) (lf 16980549813) (lf 12953526455) (lf 12953526455))) (node (node (lf 13624270987) (lf 8781650092566125297862) (lf 12214992912) (lf 13624270987)) (node (lf 106113677893777) (lf 68725718605853) (lf 106113677893777) (lf 106113677893777)) (node (lf 1071952929991475342) (lf 9224435015574619766954) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 68723570810909) (lf 68727329366109) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 927837190414786694) (lf 132505178595473) (lf 15704809578) (lf 927837190414786694)) (node (lf 1482921) (lf 1585320401323098192) (lf 1482921) (lf 1482921)) (node (lf 8855234388183685070992) (lf 1974511) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 106115557171377) (lf 3326211) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 954862087519248530) (lf 16443449557) (lf 13825917006) (lf 954862087519248530)) (node (lf 12416524455) (lf 1908965) (lf 12416524455) (lf 12416524455)) (node (lf 16443154611) (lf 1666395641519816754) (lf 16443154611) (lf 16443154611)) (node (lf 1646791) (lf 3408207) (lf 1646791) (lf 1646791)))) (node (node (node (lf 89070240874630) (lf 14832738507) (lf 3424627) (lf 89070240874630)) (node (lf 85837127663781805736280076) (lf 1843417) (lf 1876160) (lf 85837127663781805736280076)) (node (lf 11879686315) (lf 1908905) (lf 11879686315) (lf 11879686315)) (node (lf 12953526453) (lf 15638143161) (lf 12953526453) (lf 12953526453))) (node (node (lf 15944059559947) (lf 8781650092566125265038) (lf 12886147096) (lf 15944059559947)) (node (lf 123708011454609) (lf 139103322218701) (lf 123708011454609) (lf 123708011454609)) (node (lf 106114751783085) (lf 68727060930605) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115557187757) (lf 1711436585662906428) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 114910844690577) (lf 132506252353681) (lf 1523886) (lf 114910844690577)) (node (lf 1026919682631073954) (lf 123710025212065) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 133603213615283) (lf 16040943791) (lf 133603213615283) (lf 133603213615283)) (node (lf 106115490054304) (lf 3359007) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 10268893331) (lf 14564352199) (lf 1876150) (lf 10268893331)) (node (lf 15637881001) (lf 16040927431) (lf 15637881001) (lf 15637881001)) (node (lf 101717107957927) (lf 134706483716275) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027399367) (lf 3391835) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 13355835527) (lf 15906611405) (lf 3375485) (lf 13355835527)) (node (lf 1288047087359016974) (lf 15101272277) (lf 128656685744206) (lf 1288047087359016974)) (node (lf 15906250925) (lf 1630362445917274154) (lf 15906250925) (lf 15906250925)) (node (lf 103916399648939) (lf 15571026104) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 96216999387271) (lf 53331750412305) (lf 12886179868) (lf 96216999387271)) (node (lf 1368227) (lf 1135030266232471756) (lf 1368227) (lf 1368227)) (node (lf 132503030849705) (lf 139104127639757) (lf 132503030849705) (lf 132503030849705)) (node (lf 139100906021045) (lf 1139548161054703804) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 12013723795) (lf 1728595) (lf 15033811040) (lf 12013723795)) (node (lf 12282306727) (lf 123709890896033) (lf 12282306727) (lf 12282306727)) (node (lf 133603213598867) (lf 1657386792527921232) (lf 133603213598867) (lf 133603213598867)) (node (lf 1679561) (lf 3227941) (lf 1679561) (lf 1679561))) (node (node (lf 819738705199775878) (lf 14967005383) (lf 16912924796) (lf 819738705199775878)) (node (lf 129204361732267) (lf 15235342503) (lf 129204361732267) (lf 129204361732267)) (node (lf 101167352135846) (lf 1126034063570518194) (lf 101167352135846) (lf 101167352135846)) (node (lf 15638077641) (lf 3375457) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 900812294115631238) (lf 1504246261309063238) (lf 3506557) (lf 900812294115631238)) (node (lf 6509830173) (lf 1558296054712582170) (lf 6509830173) (lf 6509830173)) (node (lf 792729753094504590) (lf 138004481728683) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1126003273486450842) (lf 16846315755) (lf 1126003273486450842) (lf 1126003273486450842))) (node (node (lf 113811198697607) (lf 62128917192721) (lf 1523875) (lf 113811198697607)) (node (lf 10773348927599370633250) (lf 1135028616360984732) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 106114751766673) (lf 8855504637150434525356) (lf 106114751766673) (lf 106114751766673)) (node (lf 139101174472885) (lf 2056415) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 14161436819) (lf 14564368595) (lf 16912859260) (lf 14161436819)) (node (lf 12282290311) (lf 1859683) (lf 12282290311) (lf 12282290311)) (node (lf 7852236853) (lf 1085498367919587536) (lf 7852236853) (lf 7852236853)) (node (lf 1876173) (lf 3350935) (lf 1876173) (lf 1876173))) (node (node (lf 6107144219) (lf 122060287918230) (lf 15033909344) (lf 6107144219)) (node (lf 129205167055019) (lf 127558517047462) (lf 129205167055019) (lf 129205167055019)) (node (lf 106115288719541) (lf 16980549875) (lf 106115288719541) (lf 106115288719541)) (node (lf 113813212455051) (lf 3514795) (lf 113813212455051) (lf 113813212455051))))))
set_option maxRecDepth 65536 in
private def p1872411 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3a24ec1f503c1 0xb8417d43cf8846 0xf3e1e783f6893f 0x1012250c013045d) (w 0xf2c1e944a38846 0xf4e07f81268797 0x129605d8157001d 0x129e09180270649)) (q (w 0x3de07b8133066a 0xd7a19ac16102b1 0xc1c1b044a98662 0x12b614a83968957) (w 0x12be20c841b07f1 0xfaa258c3ff07f9 0xf3c16543eb8816 0x108c1f643cf812e))) (q (q (w 0x3a259c3f707db 0xfb420b4445888a 0x112e225800e896b 0x3a220c441001d) (w 0x7a4113443f887e 0xabc15581e0896f 0x90612081e08973 0x74221ec43d001d)) (q (w 0x36c0be44bb825e 0x106620d8418897b 0xeda25fc12f019d 0x49a260c2e905d6) (w 0xdfc1ca44c38046 0x12fe09a84be898b 0x6bc0e6810f0339 0x67c014819c898f)))) (q (q (q (w 0x132e07f81208993 0x13361d180ff0649 0xc8a267c13b0399 0x108c1f244d185c2) (w 0xfba26ac3f709a7 0xfac1e843ef8836 0x2dc05d817687a3 0x89c01380408837)) (q (w 0x58c0bb4227845e 0x106e20d80db097e 0x12fe06d83530601 0x68226bc0db024d) (w 0xf041df80fd0986 0x136621c800e8987 0x19a221c443001d 0xbac1ba406782ca))) (q (q (w 0x3f4091416585ca 0x3a41b144db807a 0x59c1b5815c89bb 0x6b40a5819c86d7) (w 0xb9c175839289bf 0x1b40a8817889c3 0x7d40fc836280db 0xf261e4840889c7)) (q (w 0x1026015832505c5 0x139617482150685 0x103a200c4230801 0xba41a0440f8826) (w 0x101e20c84068827 0xf92084c10f0211 0x102c20143e58946 0x44408a81228847))))) (q (q (q (q (w 0x139e07281228947 0xee2274c24505b1 0xcb41d844eb8366 0x13be1dd849489db) (w 0x782278c28f05b1 0xa1413f81e50512 0x13ce0f4828484ff 0x79614681e50505)) (q (w 0x98416c82250505 0x79413f81e104be 0x896196835a83cb 0x8c61a881e90461) (w 0x78213fc351096d 0xe5a146c289051a 0x90c12044b781da 0x306060800e8483))) (q (q (w 0x5f2121c24d03c1 0x84c16d424d82a6 0x54c0d144f585ba 0x13e60d781a089ef) (w 0x99c1da44fb877a 0xaec0ee82bc89fb 0xaf611f82cc8577 0xdd21ffc3ff0819)) (q (w 0x3bc1ca44ff84d2 0xd2c26845018722 0x5a408c80ce89a3 0x140e1ca8501076a) (w 0xd821a0c2170681 0x13541634505828a 0xd8a283c2350442 0x2940e74509860e)))) (q (q (q (w 0x90e12482428a17 0x9260fe807f053d 0xd8c1af81170681 0x100c20583f08683) (w 0xc660fe83190536 0x100e0b3816d0339 0xed2205c3a10785 0xb1427943b58732)) (q (w 0x1436151829e89e7 0x139e1aa84e7024d 0x89e1178015044d 0xdda1fec3ff07f9) (w 0x8d41ab43ff82a6 0x14461c083748a1f 0x752285c1b10a15 0xb8428841d587c6))) (q (q (w 0x40c25243e3873e 0x56400481048a27 0xd5c1fe82c6820b 0x113c0a9844c858f) (w 0xb1e11a82c68a2b 0x7406b85130209 0x33c18782fb05fa 0xdd41bd832902ce)) (q (w 0x84419d82e10696 0x116421c83e303c2 0x12cc1654105873e 0xbf4073839687c7) (w 0xcec06744b3861e 0x144e131838303c2 0xd2c17084b3072a 0x114c18282c68a2f)))))) (q (q (q (q (q (w 0xb1e13b82c505f6 0x97c13085030771 0xe7c19b837f03c2 0x146612c81e08a07) (w 0xddc0b080cf0676 0xb8425985128677 0x116408282870696 0xe7c1e145138872)) (q (w 0xb1a28ec34b0a37 0x11741a582e10656 0x140c22f82a30a3a 0xb1e21c8459020a) (w 0x144c259833b0a2d 0xb841cf82c7050e 0x10e422c81050696 0xb1c1608456858f))) (q (q (w 0xeaa163c4550a3a 0xe4219dc357080e 0xccc28c4503860e 0x4160828459058e) (w 0xed2163c18702f5 0xfdc165451386fe 0x88426a82ca8a2f 0x81a28cc03309ab)) (q (w 0x81e1918321005a 0x13c2274c2c309d1 0x83c10684f18582 0x147e0f4827c841b) (w 0xc3c06780fb089d 0x14860b384590872 0x3c259815501c1 0xbec17e801d04e2)))) (q (q (q (w 0xdec01683750a42 0xb84190843909a2 0xf0c1a5839f020a 0x114200ec39f0696) (w 0x640bb4105815e 0xcc212415582f2 0x13460c383948873 0x572029c05300cd)) (q (w 0x2dc07040678176 0x576175838881c3 0x56a171c0bd05c5 0x2e4083415b8176) (w 0x56605d8158820f 0xd0a19fc2e9067d 0x2ec19a434385d2 0xdae05d836a866b))) (q (q (w 0x42213fc2c504fd 0x2d407941098172 0xe261aa84da81e7 0x106a07bc34901ed) (w 0x2f420441c7838e 0xf161e280008813 0x2fa000c3c70001 0xf5c05f43c787aa)) (q (w 0xf361f083cc817f 0x2fa1e3c415078d 0xfd41e240bf8822 0x61ef8000878b) (w 0x3a05bc0b7001d 0x2f400740c38186 0x2e605c800e817b 0x3a05dc0bb001d))))) (q (q (q (q (w 0x111c00743d58892 0x1e00380ce801f 0x33a005c00b019d 0xb94171400d801a) (w 0xb8e0148408819f 0x14720f2c2c303c9 0xfbc1f343d78582 0x2c00380ba87bf)) (q (w 0xfd6014810687c3 0xf0a204c26109fd 0xbd41e14411868e 0x11640f0828904fa) (w 0xd8c08b84128513 0xa2428842f586be 0x78412c845903c2 0x12d414f428988b2))) (q (q (w 0x106e1d0844e882b 0xe0428142898512 0x93c21c82208703 0xa9c124424f8466) (w 0xa2616082888873 0xfac11c80330441 0x92405783f1084a 0xa84158843108a2)) (q (w 0x9221f5c1fd09ea 0x10c41f382a707de 0x114401980a90442 0xb64119824b084a) (w 0x114c22e81fd07d6 0x13d41e18351068e 0xb0414483d708b6 0x101c1d6424b851e)))) (q (q (q (w 0x13621ebc35b075b 0xf9e005800d000e 0xabc289821509e1 0x92e144824b08be) (w 0x92a144c3070681 0x6cc1dd424b8836 0x92e1258454855f 0x742144c3470511)) (q (w 0xfa21a0c129034a 0xd9e1b38221081e 0xb0413e82ef0785 0x9a413082650722) (w 0xf9a177c45903c2 0xfa622c818f0322 0xcb422d83a3089d 0x87a1f7c3ab07d7))) (q (q (w 0x1092203c35707ca 0x8cc11c82dd020a 0x116c19681fd080e 0x147c229844f0746) (w 0x78c1c8830508ba 0x98428183bf04fa 0x9a422a82ab08be 0x11640f0826505de)) (q (w 0xbbe00a80b68557 0x93a203c02709b1 0x117c0fe843907be 0x113c1d1839d08b6) (w 0x73c08a8146849f 0xcb41ab440f83a6 0xaac16082da8837 0x111e22c81e1052e))))))) (q (q (q (q (q (q (w 0xf0a224c3510785 0x41412844b58696 0x78414b82ab05b2 0xb04223841108b2) (w 0xb0c1e183510823 0x93c21844118822 0x41412884510152 0xdf41ca424f88a6)) (q (w 0xb6c12782d884a3 0x11640f08297077e 0xcea127c4110556 0xe54153830506fa) (w 0x2a40c38431072e 0x116c22f832d08a2 0x113c22683a3073a 0x61c12844478466))) (q (q (w 0x13a4223845c89b7 0xefc16c82db049e 0x78414b82ab0822 0xa72127c45508b2) (w 0xf9a155c07f054e 0xad40f042d988b2 0x99427e42b38566 0x78c12b827c87cf)) (q (w 0x16412e429b8536 0xbea208c28304fa 0xd2c24f444783ce 0xc861708320893f) (w 0xb62274c0d702f5 0xd1425444f181ca 0x13f60f3827c8953 0xebc257c4af0591)))) (q (q (q (w 0x14760d981a089ff 0xb84190820f040d 0x6840b1815a8643 0x7e425445218346) (w 0x21c0d041f583ea 0x682291c1030953 0xbd2292c1af01f6 0xbd60eb83470612)) (q (w 0x882184c15302ed 0xdf41c943d187a2 0x14a60c381cc8a4f 0x782295c2870599) (w 0x111a149c2930516 0x84c24e4447861a 0xccc1af449d84ca 0x14be0c983968a5b))) (q (q (w 0x64073817301c1 0x56a298c28305fe 0x14ce0ce81a100b6 0x5f229ac30505f5) (w 0xbcc140453782a2 0xe540bd82630a73 0x14ee0c68071072e 0x57229ec1810729)) (q (w 0x62c1cb453f82da 0x93a2a1c30f0a83 0xf0a0eec1d903ba 0xe6c1e145458746) (w 0x152613882fa8a8f 0x72296c2430a59 0x7624f81f104de 0x106a0f8c153033d))))) (q (q (q (q (w 0x53c1bc426f846a 0x6f415c441b8706 0xe641bf8513076e 0x144e0d781cc893f) (w 0x152e170834b088d 0x7822a6c30d0721 0x7a417d43338666 0xf1c1ed454f86a2)) (q (w 0x7ac2508282878f 0xf6c203822e87b7 0xd6a1edc1e904fe 0x1286165840787fa) (w 0x7a41ed80590505 0x9411643db8a3e 0x154e0c381ce8aa3 0x78212cc2590a21))) (q (q (w 0x7d619881f507ce 0x1152185c30b0a09 0x16428f43e78546 0x14160f482c50506) (w 0xaf41fec3fd06b9 0x12940cf4511847e 0x155e1c383948aab 0xfa416c83870725)) (q (w 0x12e21f4c141028a 0xc3425c42998532 0x156e1a5845a8ab3 0x113a2aec191072d) (w 0x3b408a82d9035a 0xe3c2afc1d3039e 0x158e09481cc8ac3 0x4a41ac83a907dd)))) (q (q (q (w 0xec21d4c1a5039a 0xf2420c83a907d6 0xa8c16483fb07f2 0xc14143845d08aa) (w 0x113a1f5c099071e 0x9bc2ad45658362 0x8d416683fb0792 0x264182828708ba)) (q (w 0xd4422983eb0786 0x117c2b083eb0786 0x6b416c43eb88ae 0x113c187855b8a26) (w 0xf241ae8129039a 0x157c04c82cd07f6 0xe3c2298305046a 0x11741f582c5050e))) (q (q (w 0xe8c25a43eb88ae 0xfba2b0c44f0abf 0xfbe1c984b506fa 0xe4c25ac26702b9) (w 0xcb42b0845a8acf 0xb341fd83c906b6 0x4a414381cf0132 0x117422f8235039a)) (q (w 0x113c28a84c6859b 0x14540bb844c8ac3 0xb3616684528ad3 0x29c0a380cb0acd) (w 0x113a2b5c1cf039a 0xfbc22f456d8a8a 0x149c1d5456f88ba 0x10642b7845b065a)))))) (q (q (q (q (q (w 0x10c415482c907f2 0xa1c22f845d0ad6 0x15b22b7c1cf0132 0xd6c196845b069a) (w 0x8fc15e83fb0792 0x11742b78143084a 0x734094828708be 0x146a2b6c1cf0132)) (q (w 0x101c15e456f869a 0x4fc16c42bd847e 0xcb415e84250286 0xe4c1c1856f08b6) (w 0xa1c22f845d0ada 0x73c04c81cd0252 0xb361f58457059a 0x101e20c8527075d))) (q (q (w 0xfe2293c16d0725 0x10c415482c9080e 0x69422f80990aca 0x10641f7845a880f) (w 0xb2415e83f9065a 0x6c421882a90146 0xb640a1844f084a 0x101c0e98129022a)) (q (w 0x149c143845f08ba 0x10c415484fe87df 0x101e0d280990aca 0xfac22b83ef0599) (w 0xfbe0c3844c859b 0x31c2b542cd859a 0x13c227fc26702ba 0x13fc1c185690ac2)))) (q (q (q (w 0x5e2278c1cd0726 0x13fe0b3844d04e6 0x99c27f801d02b9 0x12bc1d5401d8726) (w 0x13c404c84310552 0xdf4143845f039e 0x50c21244af8726 0x4541eb82d9047e)) (q (w 0x149c20381d30252 0x116c19684af034a 0x11741c9837d003a 0xfbc1df828708be) (w 0x761f58457059a 0xfe420c8251075d 0x27c212823f0596 0x6c416c84310286))) (q (q (w 0x74c08a844f035a 0x11740e783e7034a 0xb3616283c284a3 0xea422d8453069a) (w 0xd741d7832d046a 0xfe41e4841906b2 0xd441ed435d87f6 0x8cc11a8453058a)) (q (w 0xc141be835d0596 0x4a404c8397072a 0x150c226435d839a 0xd740e4844f0ab6) (w 0x115c00e825108ba 0x115c22f83e708be 0x16405b401d87de 0x3f40d040598032))))) (q (q (q (q (w 0xd76151846884a3 0xab40f043a98596 0x2c21e43af8562 0xf5e003846f001a) (w 0xdd21edc2df0a69 0x49a12fc26704be 0xa32084c1250212 0x742146c2970a5a)) (q (w 0x11bc1eb43e78132 0x53c1c1837687af 0xfbe06a812087d7 0x101e0d781ad07ad) (w 0x16e0d0805b0339 0x7ec03e850d08d1 0xfdc1d4446f87da 0x54090446f88de))) (q (q (w 0x12be094844d0246 0x13c62398239084d 0xe60f58039045d 0xa0a0f5c32b06b5) (w 0x71202cc27d00b2 0x2ea0e2c11502c6 0x3f4290422f80ae 0x143606d817a89ff)) (q (w 0xbec18180e901c1 0x14860f4830281c3 0xee41db82170571 0xd361a685448573) (w 0xc141be83ad06b1 0x8b21d6c397072a 0x7cc14141ff83fe 0x5c18141f383f2)))) (q (q (q (w 0xc1c17e4017802a 0xa0e271833283f3 0xcce1ce837f07fd 0x58c193819702b1) (w 0xcdc1da83b7041e 0xdd402f8293032f 0x652107c37f06ee 0xedc0d9849f0522)) (q (w 0x32417484e102b2 0x65c12f820f019a 0xdfc1bb837500be 0xce40dd83b68193) (w 0xcd40b082e707c2 0x3241ca85010722 0xdfc1bb837500be 0xc8c10883288193))) (q (q (w 0x83e11a8220832f 0x8461a78101024d 0x97e15283e3053d 0x3ce07983c507b1) (w 0xf82148c39d055d 0x10fa157c135025e 0xc9e240800b000e 0xca614f83df0441)) (q (w 0x1c05c80b70241 0x8c17743358016 0xc9a177c1230242 0x7f412f4327801a) (w 0x66c1d0815a84bf 0x16c177415b8342 0xcd600683348673 0x3d419cc3390341)))))))) (q (q (q (q (q (q (q (w 0xf16130825c876b 0x7f411283e50441 0x105427643d98472 0x3422043ff83fa) (w 0x105624780070016 0xbbe1a4813305dd 0x127e0c9818d08c5 0x104a271c3490241)) (q (w 0x149e1b08363042a 0x135611b81fd09a9 0xc9416f81fb06cd 0x5a40ce43678646) (w 0x3ac07381208a5b 0x135615284d481cf 0x87a296c1610a59 0x3640be453583fa))) (q (q (w 0x63c0c880068ab7 0x14141c7854e8ac3 0x15a61a583008acb 0x5840cd805f02b5) (w 0x13d415f456b8336 0xe8c08342db85b6 0x13d61bf83b6820f 0x135219fc217067d)) (q (w 0xd3c1e940a38146 0x75c0ec82be87a7 0x15b60e8846289ab 0xf5c2b7c19103a5) (w 0x118c2b681af035a 0x6b40c781ce8adb 0x15b4097813507ae 0xee22b6c44d08c6)))) (q (q (q (w 0x49219fc3b7067e 0xf042b8c0130032 0x15ce0bd8177045e 0x75e12981d704a9) (w 0x5b42018029033d 0x482129c3bf02ce 0x9561e08113022e 0xf9a2bac2350595)) (q (w 0x12c41ad85750252 0x8d420e841f0792 0x15de0d981cc87cf 0x7660ec824305e9) (w 0xc1c121c34706c1 0x6dc1db42f5822a 0x15da2bcc39d070e 0x133c226457b8322))) (q (q (w 0xa7a0b0c14b02c2 0xfc117457d83fa 0x4940bb817b007a 0xc3c17e457f877a) (w 0x160e18681e08b03 0x8a611483c10455 0xe5a115c1870a25 0x17c0334585830e)) (q (w 0x5da02fc16706e2 0x70c0e6458782ce 0x940904589825e 0x5dc02b8066804b) (w 0xd3c2a3406782f6 0x40608084a68a8f 0xa0a012c0250249 0xe5c293839304ce))))) (q (q (q (q (w 0x129e18885268507 0xf0a27ac39909e9 0x5041eb458b86a6 0x15b4230458d828a) (w 0x17602e83c48b1f 0x13321e2c3a30a49 0xb1411844cd869e 0xc2e1a3830a8463)) (q (w 0x147a292c39d0785 0xe8c291451f858a 0xe616280388a47 0xfaa1f0c00d07c1) (w 0xe6406443eb8742 0xfbe1a983ee8193 0x156a290c3510a41 0xb94171455b80ea))) (q (q (w 0x4061a7810085c7 0xa320fac39b03e9 0x2d4079428d868a 0x3ce06284a6816b) (w 0xc82145c28b0a75 0xc0234321873e 0xe7428e4045808a 0xd1600484fe808f)) (q (w 0xc820b0c16302c1 0x4ec1f443218696 0xf5c0b581cc8737 0x101c02d80f50236) (w 0x1204193416b81aa 0xfa61a984d6864f 0x129e09c813b09e1 0xcd226bc17f0399)))) (q (q (q (w 0x81a27fc18302fe 0xd82103c1df05d2 0x5ea28ec2e705d2 0x146c209453b8026) (w 0xe5a10ac21505a6 0xc1c1c942d3860e 0x146e06d81768827 0x14322c8c0cf05f5)) (q (w 0x59c1c9459382fe 0x165e14784d08b2b 0x65e19181970685 0x32c07a82ef02b5) (w 0xc442034343800a 0x63c1eb4599899e 0xd2409d85088b37 0x25c0fe83d08b3b))) (q (q (w 0x3fc03f847107a3 0x10c019812308d2 0x1674119824508ce 0x15c403480af084e) (w 0x264004813b0692 0x97a2cec07308c2 0x11c412fc46900fe 0x91c091846701fe)) (q (w 0x2641a480b1009a 0x8cc235843308c2 0x10cc2ce813b00de 0x4ec1a4850900e6) (w 0x149c077859a80df 0x66c1d1839d01ea 0x1bc0d884cf033e 0xd2409d807308c2)))))) (q (q (q (q (q (w 0x163a037c05700aa 0x163e09d81d3030e 0x138c01280f5087d 0x15c428e84ff02e6) (w 0x138a27fc13b0692 0x133c09d811101b6 0x4462c7806f09fe 0x10fc2cdc0db0049)) (q (w 0x1bc09d83490ae2 0x94060443f8b1e 0x10fc0d6833501a2 0x147427f84cf0222) (w 0x1bc09d83490ae2 0x1fc23440c18b1e 0x11dc15483cf0223 0x11ac21982370066))) (q (q (w 0x2942338577084e 0xe2424f80ab015a 0x304230843d00ee 0x4ec034857100de) (w 0x1be2c780990692 0xaa41d8832b0615 0x15dc23b80a50866 0x127c26781a5080e)) (q (w 0x163c23080ad08d6 0xc441b140c18276 0x107c25882cb0466 0x10cc15483490182) (w 0x101c2bb8477014a 0x2b4235849f099e 0x4ec2c7809908c2 0x3fc0d980f2814b)))) (q (q (q (w 0x4ec1a4846109c6 0x3042b084ce8183 0x4ec28e80c501a6 0x8cc12f40c18692) (w 0x1582069c47106c6 0x30420384cf0686 0x11841a4813b0a3a 0x91c12280b08183)) (q (w 0x340c784ce81e7 0x4ec28e8407048b 0x3f421e80f50692 0x133a123c0c108c2) (w 0x97e23081b10322 0x3cc1b180ef0b31 0xd2409d824704be 0x91e23080a50b1e))) (q (q (w 0x1664077818f0019 0x11841a4813b0a3a 0x11aa077c0c1087a 0x34e219809901a6) (w 0x10c1dc816b0249 0x6cc06980af05ae 0x3bc1b18527073a 0x3d42c783490276)) (q (w 0x30423080fd087a 0x912069c24708ce 0x10f406981b104be 0x4ec28e80fd01ea) (w 0x34e06084610692 0x8c0ad81610335 0x13ca077c4610012 0x10f402180850ad6))))) (q (q (q (q (w 0x6c405384cf01de 0x304230806f0b1e 0x5ae09d83490246 0xd2409d80f30a11) (w 0x6bc0748526848b 0x8c0778047080e 0x34c09184e308c2 0x1422123c13b0692)) (q (w 0x9141238043009a 0x4ec069812302d6 0x304052858f0692 0x16c074840681a7) (w 0xd4026843d06c6 0x138c1d180c10b1e 0x118406980ff0246 0xd8a026c13b0692))) (q (q (w 0x11c20380e9042a 0x3bc1a2810101ee 0x48c27183a30046 0x134058813b0692) (w 0x118406980ff02d6 0x101a077c0a50b1e 0x10c02d80f309ba 0x5ac02680ef087a)) (q (w 0xe8c07f84e30246 0x118405280c101a6 0x10e2c783490276 0x1bc02182c701b6) (w 0x1360a0822a8087 0x16141c982670a7d 0x5142bd83110a52 0x13840b0815307c2)))) (q (q (q (w 0x113c226804d030e 0x9cc1e1406f8086 0x99c0ae83a1068e 0x61c2bb85850726) (w 0xb62052c529035a 0xc1c0528145009a 0x11340c3806f02f2 0x67a052c043089e)) (q (w 0x2402a819b020e 0x33c13985448183 0x2941c1827505f6 0xc1c2c28393068e) (w 0x113c0c3806f02f2 0x67a021c043089a 0x6b406584df07ea 0x296038817880df))) (q (q (w 0x672069c2c10a89 0x44c0ce40ef8742 0x7f4019832881e7 0x3405e40f78472) (w 0x40617280070016 0x2da083c14b07c1 0x4bc2894161801a 0x856131815c82d7)) (q (w 0x2fe05f83dd0355 0xd6c20684b10751 0x2a42358427047e 0xcbc0d48433014e) (w 0x11842b68099021a 0x436231804308e6 0x8fc2b680990751 0x4ac0af80be8353))))))) (q (q (q (q (q (q (w 0x2fe19682250756 0x11bc25781eb0999 0x148c02d81a1087a 0x2fc23880ff069e) (w 0x26422684690546 0x8fc236843b034a 0xfe420c83fb0792 0x11ac05384270352)) (q (w 0x434219856d0152 0x1184231804308e6 0x11a415180be8257 0x11b421d83a308e2) (w 0xf2420c812b047e 0x109c0d483fb07f2 0x29c086804308e6 0x118c21980a908d6))) (q (q (w 0xd9a05fc4610ada 0x109c23a84670472 0x57e15384688257 0x4ac23941a9817e) (w 0x11341a784630086 0x113425384668257 0x4d40e641ab88c6 0x222112c19103d7)) (q (w 0x91602d81a10056 0x82c16183550785 0x113412280fd01fe 0x118405f808b034a) (w 0x3f410682088417 0x118410583a3089a 0x56c06681e4848f 0xc004802b00ee)))) (q (q (q (w 0x91c10682050412 0x2b40d2820b0746 0x56e230856d08c6 0x159411880170879) (w 0x147a0f2c28f072a 0x105c1f682ab04ae 0x56c0f2837d0756 0xa3c19680cf077a)) (q (w 0x2bc21380f708ce 0x11c423480bf00fe 0x11cc0d4856d0746 0x11841d084630086) (w 0x79401e823083cb 0x3dc233815b089a 0x2fc03f80af084e 0x15b41d1847108d2))) (q (q (w 0x10c23981a908c2 0x10c27840f788c6 0x100c1ca415b88c6 0xf0c0e582af05a2) (w 0x67402d82e90672 0x79607f834f099a 0x3dc102c2c10b15 0x3d429940f7889a)) (q (w 0x826226846107ae 0xcac19684cd08e1 0x82c2b1835a8417 0x127c019820f03f6) (w 0x69422680b1084e 0x134c11a80bf0116 0x15d41fd83c907ee 0x6a4230856d0132))))) (q (q (q (q (w 0x11ac231804308e6 0xf1c096420b81ee 0x143c1ad80e381c6 0xd3c19c412d846a) (w 0x11c4106c3a301fe 0x12409c812d065a 0x113421d846d0416 0x2fc0d3810d034a)) (q (w 0x2642ba83fb0792 0x11cc0d484610ada 0x3dc23584630086 0x109c11f84a0825b) (w 0x732105c1290272 0x22c0d280b1093e 0x3dc235820b017e 0x15b404c804308e6))) (q (q (w 0x6a4230844d08c6 0xd6c07183568463 0x8b6162822c81c7 0xc5c0fd80e30466) (w 0x48c07880ff08e2 0xf2411880490076 0x4341fb83fb0802 0x10ec1aa80bf034e)) (q (w 0x3dc235820b08da 0x26402184730352 0x118422684630ada 0x10f2024c12d08ce) (w 0x8fc21380390a0a 0xb2416582870466 0x26410583890092 0x10c23984610ada)))) (q (q (q (w 0x3dc23581a908c6 0x1134096846706aa 0x3fc12284cc8073 0xcac19684710746) (w 0x69405f808b0072 0x10c239844d08c2 0x374093403988c6 0x118402d843d007e)) (q (w 0xfbc1eb4049889a 0x6bc0d681c90117 0x15b41018049017f 0xe8c19580ff099a) (w 0xcb4238834f08c2 0x1134231804308e6 0x118c05f856c81c7 0x2fe226846101fe))) (q (q (w 0x4ac1d3832908d1 0x53c06e81270062 0x4e40d582af087a 0xce40a4807d0056) (w 0x2fc0ce805b0342 0x7ec17280e308ce 0x3fc1a784cd0646 0xcac19684710746)) (q (w 0x10c2398461089a 0x14ac1d640bf88c6 0x15b404c81e508d6 0x113423083a30072) (w 0x2fc1ad840d0962 0x38e231804308e6 0x49c01580dd016d 0x38c0fd82210062)))))) (q (q (q (q (q (w 0x6ac1ad840509a6 0x11cc2b681290396 0xd3c05f84630086 0x68402d8467089a) (w 0x11aa015c4610746 0x83c071c15b015e 0x11cc230856d0442 0x38a07bc4630086)) (q (w 0x11cc230856d046a 0x22a071c4630086 0xce4045c1af035a 0xe8c226834f021b) (w 0xaa095c46308c2 0x15b4231812b0392 0xbdc114402b88c2 0xf4171812709ca))) (q (q (w 0x684024814f0406 0x7240cb83d7033a 0xe8c2b6812f026a 0x118c021844d069e) (w 0xd3c015810d08c2 0x118422683a50746 0x22c230402b88c6 0x153a024c44d08c6)) (q (w 0x12402d83a1019e 0xd54091803f087a 0xac230844d0712 0xe3c17980588117) (w 0x7341df81210116 0x10f4024805b08c6 0xe241aa8123007e 0xeb201fc461089a)))) (q (q (q (w 0x11ac21382bd050e 0x10c23980990152 0x4e409480bf0072 0x11842b6844d0396) (w 0x57c219404988c6 0x12601f804900b3 0x11a414f81fb04fd 0x1f42ca819a8117)) (q (w 0xd6411983050116 0x10741f683c906b6 0xf5c02484ed082e 0x72c09781350392) (w 0x15b4226803f0252 0x118c021847308c2 0xac23880bf0072 0x4408580b4807f))) (q (q (w 0x3dc10f831706b6 0x20426984010792 0xffc20b841d0106 0x10c23982a709da) (w 0x38c05f803908c6 0x11c401f846703fa 0x6c41f340118056 0x2a423582a309da)) (q (w 0x15b423480110866 0x118c021847308c2 0xac23880bf0072 0x46232803f08ce) (w 0xd54213803b0459 0x7ec2338233047e 0x12c418b85750596 0x13b420b841f0802))))) (q (q (q (q (w 0x10c239856d0132 0x3c405f803908c6 0x118400880ff08e2 0x2015c35d089a) (w 0x19404b81d500d6 0x234025802f00c6 0x10841e583cd011e 0x611d823d09da)) (q (w 0x11842b680a900b1 0xbe015846b08c6 0x26401781110001 0x11c401c804308e6) (w 0x1194226801101fe 0x2a4219846d0876 0x2b421680af084e 0x15b4231802b08d6))) (q (q (w 0x814226400188c2 0xbec0f48466805f 0xbc1de846903fa 0xc5c1ab82df060a) (w 0x107420083c9062a 0x10c23984ed082e 0x11c407880bf0072 0x11ac226801101fe)) (q (w 0x423084630056 0x11ac054843302be 0x11842b684630056 0x4606d84508003) (w 0x48a015c0d7020d 0x41a017c349027a 0xe60d181a10372 0xee0da814b0335)))) (q (q (q (w 0x41a01fc34b0649 0x3ba024c13f0286 0x1cc0bc404b82a6 0x18e1ce83b680b3) (w 0x19606782750605 0x118a035c3a30645 0x39c22840118022 0xa9c1ff40818306)) (q (w 0x5600a853a8107 0x572045c27505fd 0x49a046c1530296 0x21c01d408f81b2) (w 0x2b608a80248077 0x5ea02cc15100b1 0x1612015c1790056 0x62c08040b58ace))) (q (q (w 0x6dc0cf40bf8302 0x1c05c40d9873a 0x5140e640e3801a 0x3de0bb858c81df) (w 0x3da085c39d0339 0x340058007016e 0x104c175838707c2 0x3be0e6814101de)) (q (w 0x1c05b817707ad 0x138400583e1001a 0x3de07781bf0386 0xc441c983b30615) (w 0xe4a077c0f701de 0xe6c27140f786fe 0x1c05c80b705b2 0xba419e800d0016))))))))) (q (q (q (q (q (q (q (q (w 0xc1c0778191031e 0x42e0d9810a821b 0xcd2031c1b300c5 0xb6409d83490a3a) (w 0x4460778191031e 0x3bc1db838d0485 0x43408881c30282 0x3bc1de84aa81df)) (q (w 0x3be08681110282 0x1572086c18702ed 0xb9c1c84111861e 0x4e40e8412b85d6) (w 0x6740b78120825b 0x4fe0a98378827b 0x16020a1c0db04a9 0xb84064414981aa))) (q (q (w 0x15a406782fe8193 0x43c08b832482b7 0x942b8822e82bb 0x57e06d850d02ee) (w 0x5da0cbc0250ae5 0x5720b1c16302d2 0xa0c1b041a7804e 0x6ae07e84a88353)) (q (w 0x1c00580b702f9 0x139a0e4c107001a 0x46417a41cb807a 0x6000847683a3) (w 0x756289810f09f1 0x7520f2c2530015 0xefc26441d5877e 0x80e187830083d3)))) (q (q (q (w 0x48e07a81310245 0x222071c00b01c5 0x3ca102c00d0016 0x5da079c3bf0376) (w 0x1c005820b816e 0x8d41fe8574841f 0x8861358052843f 0x8a61f080e30345)) (q (w 0xefc07182050345 0xa2c12e8538840b 0x1c4256815302f6 0x63403680a5052a) (w 0x682036c44f08c6 0x14044418d81f2 0x41c06c40058006 0xf8410240898016))) (q (q (w 0xefc0dc818c81b3 0x8161c28394831b 0x82a107c3e1041d 0x624274420b8176) (w 0x7a40aa80b88313 0x12620f4c3bf033a 0x104a116c497065a 0x6ec20a42318706)) (q (w 0x8f615282488477 0x83a11fc10f01c5 0x32c0a3420f801a 0x10c00e4243818e) (w 0x127c0e781b3048f 0x28c22a4253889e 0x116c21884250066 0x94c055845708a6))))) (q (q (q (q (w 0x1b424f844f0a16 0xefc10380d88147 0x6bc055c1010782 0x9140ae40d9835a) (w 0x2940a580ab01f6 0x3640e683c1077e 0x614051844f0a16 0x622036c06d089a)) (q (w 0xb14226806d00e2 0xf042a484b280db 0xc3c07b80668147 0x6042ab40a581ae) (w 0x36618385848157 0x39407683090169 0xf8207dc183018e 0xbe4142415d89c2))) (q (q (w 0x1be0a5806e830b 0x5820c4c2f30821 0x19a0b0c00b000e 0xe7422440678312) (w 0x3405b810c8313 0x2de08b8146801b 0x81e06b80ed05f9 0x4fa122c55f00dd)) (q (w 0x21c0c6413f8742 0x7660ed81d8831b 0x7920edc3a10835 0xc3c05141e585d6) (w 0x30602b80c08147 0x65a0afc35302bd 0x61c05a41978782 0x6a628e81a8816b)))) (q (q (q (w 0x362089c11301c5 0x2c0064253851a 0x3ec003c15d000e 0x4540c384e1035a) (w 0x3441a784ca801b 0x9760a880ba81f7 0x113c0d681af05b1 0x7060e084ba84bf)) (q (w 0x782131c07f07a1 0x4d40af41e189fa 0x6fc26b42678306 0x5dc08d819c84d7) (w 0x38e07a80e284ff 0xaba13fc10704fd 0x5dc0af81510296 0x6e40cd428381b6))) (q (q (w 0x6840dd8088850b 0x3e4044428b873a 0x54405c40898516 0x14da07cc1a1033e) (w 0xe8427b428b80e6 0xa7e1ef8534851b 0x154203cc0b300f1 0xd4017402d805a)) (q (w 0x4dc0688120805f 0x94407c41378692 0x94620482b681f3 0x49409380eb01c5) (w 0xb9c174835e81c7 0x4962b081ce81d7 0x11ec241829f0af9 0xda413e429f88fa)))))) (q (q (q (q (q (w 0xefc0fb81ef0722 0xef4075828883df 0xa22075c399073e 0x11820fbc39f0732) (w 0xb5c0fb42a58742 0xeaa0fbc3a10902 0x1214196847909b6 0x9241f6841703ee)) (q (w 0x11ec2418487086a 0xe7c15082a508fa 0xa7a0fbc3990742 0x78c23e843500fe) (w 0xb6c119826104fa 0xefc15081f705ba 0x7de1d0839f0732 0xb720ecc1d9075d))) (q (q (w 0x2a423c41ef83de 0x7dc24083af03de 0x14d2054c3a1077e 0xefc26983ed0536) (w 0x9a428141ef83fa 0xe640758213056e 0x7bc28b40eb8152 0xd6c1a084ec83ef)) (q (w 0x11e41968405082e 0x8d40fb81ef0132 0x120c24380eb090a 0x2a423f847d08f6) (w 0xe841cf83990542 0x10dc04d842e8153 0x4e405380508137 0x120424e828880a3)))) (q (q (q (w 0xe841cc839f0152 0x7be1d0847881d7 0xcc22780510851 0x11fc10c85070062) (w 0x121414782bb056e 0x12740fe81ef01d6 0x120423e847b0906 0xa84054828704ca)) (q (w 0x1461d0839f0732 0xb8410b8409057d 0xe0415b40a98642 0x85c12840eb8426) (w 0xa220f7c32105c2 0x782075c12b01d6 0x160c1c841e182ca 0x7de15682b10256))) (q (q (w 0x2a40f782e9075d 0xf6a054c3210a96 0x14d4189826f03c6 0x107426984010792) (w 0x13b41968235082e 0xbb41ba41ef83fa 0x12dc2b742198722 0xd4c22342338322)) (q (w 0xa22124c3970a62 0xbea109c21303be 0xb94173816504ee 0x4ac2ac41658782) (w 0xa02128c37f0722 0x29c09642198432 0x64418780f6814f 0x13542c5824a81ef))))) (q (q (q (q (w 0x4b602882bb0582 0x53e0a780f507c1 0x155211bc2370a31 0x84c15b424b8356) (w 0x53c0cf421384ca 0xb04205414f8342 0x127407541a1868e 0x4b424081d90512)) (q (w 0x37c03a824c83b3 0x68410980ea81bf 0x21405e40eb83b2 0x9220d0c1ab0496) (w 0xdb41d7830d03ce 0xa3c0fb81e10256 0x4ae16082ad0562 0xc3c09380f50201))) (q (q (w 0x37414083010026 0x2f20ecc35303da 0x39c13d80fd00c2 0x14041cb830106de) (w 0x6e408080d5061e 0x7640d08093012a 0xc52030c35303b6 0x25624d8497045a)) (q (w 0x108c04a83190921 0x1f4078829d07e2 0x25616f819f033a 0x2540da81b90201) (w 0x95c1b9836d0a02 0x80a030c2a100c2 0x118a04ac35301aa 0x4040dc80f50096)))) (q (q (q (w 0x9b413881db012a 0x18623c858b00c2 0xd4c0f680dd0605 0x21405c819c81ab) (w 0x2160d5824b094a 0x6e411483530291 0x77c06a80850126 0x18420483eb056e)) (q (w 0x4b409580eb08f2 0x35c0bb406180a2 0x2a049c153017e 0x18422840bf831a) (w 0x28411b40618916 0x69405384290143 0x740fe835303de 0x120c243848508fe))) (q (q (w 0x70409240a788f6 0x2140b2814f0122 0x2160d8858b044a 0x4ac15080a7003a) (w 0x11f40428454814f 0x4b40288061014e 0x144054406181d6 0xa64128406180c2)) (q (w 0x1532042c0610902 0xad415980a78526 0x8f404f83e28153 0x120c23e82a1086a) (w 0x1840778485046a 0x11e41bf80a908f6 0x21423f848100c2 0x7ca042c0610192))))))) (q (q (q (q (q (q (w 0xb0425c800500ee 0x8640028076813f 0x16c04f82b904c2 0x63c0c98113008e) (w 0xa4c26283910a02 0x6cc03184c1042e 0xdfc042805108c6 0xad4053400580c2)) (q (w 0x6f426082b306fe 0x1840288085000a 0x7c4014804a800b 0x6ec04981008053) (w 0x37c05e8029036e 0xdfc09f825b0666 0x113c13383268053 0x13d40df805b8386))) (q (q (w 0x11e42688293042e 0x141bf80290902 0x2e2002c05100c2 0xa60be855b00e6) (w 0x724083852d02f1 0x39c0bd4051877e 0x1461e0805101a2 0x2e0f2853d0015)) (q (w 0x3442a080ed0049 0x23a005c3c10016 0x2b426140618026 0x5340ae40638782) (w 0x6042c3839480e7 0x23e1478584810b 0x57a049c0cf0605 0x8c1f4409f830e)))) (q (q (q (w 0x2a601e83e8814f 0x142056c39d0775 0x124407f84cd0286 0x2f624781fb03fa) (w 0x4c139800b0881 0x11442478051024e 0x118c008828b0782 0x62c0bd400b88f2)) (q (w 0xa403a814b07c2 0xa2c00580fd0172 0x114423c848f0022 0xa8c277400b88c6) (w 0x10ac05e80a10542 0x110401b811500ea 0x95403181270242 0xf041df84630516))) (q (q (w 0x2c07a82c50912 0x48a005c47908a2 0x440054037806a 0x25a005c48d0916) (w 0xb0400540118796 0xd6c1f282228017 0x12fc195823903c6 0x4a407684cd0856)) (q (w 0x3ec0188027006a 0x72c24480d107a6 0x11e407e81370926 0x482013c46308a2) (w 0x11e407e80d1040e 0x33c1a9846308a2 0x5ec03a8441004e 0x11e4068830900b2))))) (q (q (q (q (w 0x124a013c46308a2 0x69403f84e30106 0x5d424a8437038a 0x68c044803901f2) (w 0x3f40018463091e 0x10aa028c45108f2 0xf2c01780970066 0x10e404183f30926)) (q (w 0x18e228847901fa 0x125404bc1b70475 0x18e23c81a500c6 0x10ac019823904c5) (w 0x47c17781310926 0x18c0ce8175020e 0x8c04384370136 0x118c247805100fa))) (q (q (w 0x114423c80fd0012 0x118c038848b00d2 0x29c2314051804e 0x1f6228847901fa) (w 0x274249802f0855 0x10dc03f80630106 0x69425184150076 0x118c09381750336)) (q (w 0x1a4228847901fa 0x27400883f2805f 0x124a008c07f0872 0x18e094813307b2) (w 0x6e40cd81750242 0x4421b803b082a 0xbc01880350856 0xe7424a848b00fa)))) (q (q (q (w 0x9c2318051077a 0x1a4228847901fa 0x21c1428414805f 0x67201dc4790076) (w 0x14623c839d012e 0x41c09081a7024d 0xd3c1d180fd02ea 0x1f405381a280fb)) (q (w 0x123c01784910746 0x11e407e802708c6 0x1144231850d08a2 0x16403a8440804f) (w 0x9c017c46308f2 0x9e23184510a1a 0x11e401780fd0151 0x9c244846308a2))) (q (q (w 0x9e23184510a1a 0xbe23184bd08a1 0x38c1d180cf002d 0x5bc05d83530b16) (w 0xbc0a9814b02a2 0x118c2288479091e 0x92005c0270016 0xe40b781c506a6)) (q (w 0x22400181a301f2 0x9c22880fd0316 0x2c011848f08c6 0x18c2cd400388f2) (w 0xef41d1848b0922 0x105404484950006 0x122421581810316 0xc401e8023006a)))))) (q (q (q (q (q (w 0x2c0138463091e 0x118a001c45108f2 0x2c07e800307d2 0x1052001c45108f2) (w 0x204090800b822a 0xe8c07f852d033a 0x5c40b9845108f2 0x5e01384630006)) (q (w 0x10dc24480110855 0x114401d803d006a 0x14424a803100d2 0x9c231800302e2) (w 0x66c0b4800a8023 0x122c008844100aa 0x18404081270242 0x5c40b9845108f2))) (q (q (w 0x124401384630006 0x3f4014400b802e 0x5cc22884790016 0x9c231800302e2) (w 0xdd2001c45106a6 0x4cc1da400b8732 0x60c0f540118692 0x5c13f81cc802f)) (q (w 0x3340d6816b077e 0x6bc0978338802f 0x744008402581ea 0x46408b820c8023) (w 0x32c1c3833e804f 0x104c25a82d28053 0xc61a7806a805f 0x74a01ac0db058d)))) (q (q (q (w 0x360c38553001a 0x4f200bc17f002d 0x5ac09780f5035e 0x22a01cc3c1077e) (w 0xac08880ed01ae 0xee0c3810f047e 0x34a01ec2c50a49 0x62c01540518696)) (q (w 0x11c10a851e8057 0x12402080450046 0xf84289816b021e 0x52c0a984d10a86) (w 0x1160b884e10026 0x8c1e284fb00c9 0x5ac08780490082 0x52c0a983e10a26))) (q (q (w 0x5c4270801302ea 0x9d40ad4013808a 0x54c0228013061e 0x2b2009c00302ea) (w 0x103c05b80b10122 0x6ec07781d50aee 0x114400e85770092 0x1d412e404189c2)) (q (w 0x33c1a381f8808b 0xb4a02cc17502a6 0xcc401f820103ea 0x1141ce80590206) (w 0x54c017817109c2 0xfa2017c1710296 0x4e009804501fa 0xfe04681dd0039))))) (q (q (q (q (w 0xcc11c82630861 0x2640238425010e 0x15dc2a9803b0092 0x114034814b0366) (w 0xbc22e817109c2 0x54c067845108a6 0xa3c1ca403b88b6 0x5c400e803f00b3)) (q (w 0x1152017c451005e 0xee009802f0076 0x148c2af82c10161 0x1240d985530076) (w 0x1384022802f0aee 0x1c4009845102e2 0xbe14b82048027 0x54c06781750a41))) (q (q (w 0x4c1628013069a 0x52c01583e08027 0x134020402b8026 0xe403680c5030e) (w 0xc607f80308073 0xe40c384e10055 0x5c068820e8057 0x40c06080c2802f)) (q (w 0x83c26f81ad00de 0x61c2708017077e 0x131c0bc815501ae 0x61c015810d077e) (w 0xefc1668004802f 0x60c0cb40058782 0x27a015c13501a2 0x9cc0424039825e)))) (q (q (q (w 0x83a01dc59301b6 0xe40c384e10056 0x604118402b8076 0x93c12081fe8073) (w 0x3201dc45903ba 0x114a006c5530366 0x414121403f81b6 0x73c0e680db003a)) (q (w 0x42c0b98043035a 0xea020c1750006 0x36c00e84d90046 0xefc1de80b5061a) (w 0x8e085819d0096 0x7416c80e9011d 0xf0a01dc0030086 0x6bc01d83550056))) (q (q (w 0x15402080230332 0xfc001810b0086 0x97a011c01902ea 0x6b405a80e901b6) (w 0x42c011828d0336 0xea011c1750006 0xc0d681af0366 0x13c016403b81b6)) (q (w 0xd440a3820b03d2 0x46c08784530182 0xec0e781cd01ca 0x640ba81730046) (w 0xa00cc0030086 0x4c00c8023821a 0x1444147847e8033 0x154c14383050132)))))))) (q (q (q (q (q (q (w 0x58c04283930852 0xabc1b581290272 0x1204011857f00ae 0xd541e18043090a) (w 0x61c00c844f08f6 0x6422780db0006 0xc00c844f0056 0x119c1aa803c8033)) (q (w 0x8e22684610002 0x8c01a80198032 0xb0400b402d8006 0x91a01dc0230006) (w 0xbcc05a403d8312 0x11241de839d044e 0xf40ee81050482 0x5e428a814b0076))) (q (q (w 0x11640c3800d02f6 0x8c00c802d08a6 0xd4227402d8006 0xc00c8023005a) (w 0x8e1b580588033 0x165a016c28f0465 0x31c052403582da 0x59c209403b8306)) (q (w 0xe7400b8244807b 0x61c2708282807f 0x116009817a8083 0x5da024c187021a) (w 0x10c0014045808a 0x1361df81648087 0x2a027c39d09d5 0x9c018400b86fe)))) (q (q (q (w 0xc61ec8018804f 0x1ea02ac3070351 0x138400340598166 0xbc41cb4007830e) (w 0x131403340638a4a 0xb0414783970156 0x24a017c187005e 0x155c0a6827506a6)) (q (w 0x1960c3817b021a 0x74c08a8035000d 0xb60168553030e 0x184181831f0211) (w 0xf0c02b8022806b 0xb0428d850d06a6 0x144011c187089e 0xb4057842480a3))) (q (q (w 0x61c011804501b6 0x14a40d68006805b 0xc422a40578456 0x117c22e845b0066) (w 0xb402880570252 0x11400c80d701b6 0x18a011c1870046 0x2dc1dd82cf05aa)) (q (w 0xe7407280db015e 0x61c022800d0366 0xbc011400d8046 0x15dc02d400d801a) (w 0x34016c52904d6 0xb2006c1870046 0x1940034023830e 0x162406d802b0a8e))))) (q (q (q (q (w 0xb6227803b030e 0x45c148805d0309 0x6cc0258047000e 0xfc11f810b0026) (w 0x5c1ce83c3023a 0x11407284e1001a 0x4e0168023030e 0x5e009800d0039)) (q (w 0x8bc00a801b0069 0x146c28680490786 0xac0c380db06a6 0x87c2424015802e) (w 0x8410d82a108fe 0xc6c18e82110526 0x9d41828303019e 0x75c04283930132))) (q (q (w 0xabc1b580730aa6 0x4a409781c70272 0x57c1a982670786 0x1240bd80170056) (w 0x138400c821d021a 0x54004800d030e 0x2406d801c8013 0x91a004c00d0026)) (q (w 0x3600480ef0082 0x1642009c1d100a9 0xd1c06c803904ea 0x1c0c38179060e) (w 0x560048141028a 0x34227813b02bd 0x52006c1870012 0x61c270830704a6)))) (q (q (q (w 0x1c01e8009001a 0x240c38141028a 0x14a41a38012800f 0x61c00480ef000e) (w 0x11840278000800f 0x962004c003000e 0xe2c140400d877e 0xdc41ca401386ea)) (q (w 0x940ca801304da 0xf041df82fb01c2 0x1dc02680a307c2 0x200ac15702a6) (w 0x54c00a82770016 0x5e00f8078802b 0x9ec05f8221006e 0x1b417d852f094a))) (q (q (w 0xa541e084470582 0x6602680a307c2 0xdc110801f00b1 0x1b40b583c1017e) (w 0xa8c19d401b87c2 0x112c1ea832d046a 0x6c00784450886 0xdf400c8305071a)) (q (w 0x55c16283750016 0x9c14a83c1088e 0x13405183e10022 0xefc160801500da) (w 0xdc02980168017 0x9e42528025017e 0x111c14a83e10016 0x341e083bf0146)))))) (q (q (q (q (w 0xb0400a806d009a 0x2c0a9846a8017 0x35428a400b8582 0x3cc056400b8016) (w 0x5e4000400d8376 0x3a40b0800d071a 0x9e413b82fb0606 0xefc005837b06ee)) (q (w 0x2e02680050782 0xddc1c6817908c1 0xdec13b82fb04f2 0x3e1e0800b077e) (w 0x17c0b7826d0729 0x9dc12d81590606 0x461e0800b001e 0xc0c1c6827b02f5))) (q (q (w 0xe5a00ac3c105fa 0xbea00bc27105e6 0x5d40b780170026 0xefc1ba83c1002a) (w 0x2c2308011001e 0x2c1b780088017 0x1c000400f800a 0x3c00680018006)) (q (w 0x2e0058101000a 0xc006c00708c1 0x9c41cb400b8016 0x2a007c30f012a) (w 0x91a008c00301ee 0xc0088191001e 0x22005c2c10016 0x16002800b0706)))) (q (q (w 0x26001800708e9 0x6fc014400b8742 0xcdc1498556801f 0x3341ce800f0af2) (w 0xd94104400f831e 0x1600280088023 0xc0d982250021 0x142c54009873a)) (w 0x3c00440058016 0x1c00680010086 0x11340028007089a 0xc0038461000e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872411 : (runProg 5 (evenMask 217) (s1872411,get4 s1872411 0) p1872411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  intro h15 h31 h79 h95 h97 h107 h109 h115 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have u23 := (R u63 (R u31 (R u15 Z1573 15) 31) 63)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1888,Z3801,(R (R u1 Z18 1) u2 2)⟩,⟨Z625,(R (R u107 Z2220 107) u123 123),(R Z4058 u29 29),Z625⟩,⟨Z1065,(R (R u115 Z2645 115) u123 123),Z1065,Z1065⟩,⟨(R u124 Z1424 124),(R u124 Z2994 124),(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1982 u47 47) u55 55),Z3879,(R u65 Z221 65)⟩,⟨(R u15 Z786 15),Z2329,(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R Z1177 u95 95),Z2747,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z1497 u95 95),(R u127 Z3163 127),(R Z1497 u95 95),(R Z1497 u95 95)⟩⟩,⟨⟨(R Z347 u79 79),Z2039,(R Z3988 u32 32),(R Z347 u79 79)⟩,⟨(R u82 Z901 82),(R u127 (R u107 Z2414 107) 127),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1223,Z2804,Z1223,Z1223⟩,⟨Z1540,(R u127 Z3260 127),Z1540,Z1540⟩⟩,⟨⟨Z455,(R u98 Z2148 98),(R (R Z4034 u27 27) u29 29),Z455⟩,⟨Z964,(R u115 Z2525 115),Z964,Z964⟩,⟨(R u82 Z1316 82),(R Z2907 u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3620,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1903 u97 97) u109 109),Z3829,(R u65 Z28 65)⟩,⟨(R (R Z666 u79 79) u109 109),(R u107 Z2250 107),(R Z4067 u32 32),(R (R Z666 u79 79) u109 109)⟩,⟨Z1074,(R u115 Z2679 115),Z1074,Z1074⟩,⟨Z1428,Z3016,Z1428,Z1428⟩⟩,⟨⟨(R u65 Z237 65),Z2006,(R Z3902 u29 29),(R u65 Z237 65)⟩,⟨Z819,Z2345,Z819,Z819⟩,⟨Z1182,Z2752,Z1182,Z1182⟩,⟨Z1520,Z3195,Z1520,Z1520⟩⟩,⟨⟨Z353,Z2051,Z4010,Z353⟩,⟨(R u82 Z909 82),(R (R Z2458 u47 47) u64 64),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1235,(R u127 Z2841 127),Z1235,Z1235⟩,⟨Z1646,Z3335,Z1646,Z1646⟩⟩,⟨⟨Z512,(R u98 Z2160 98),(R (R Z4040 u27 27) u109 109),Z512⟩,⟨(R u82 Z1000 82),(R u98 (R u82 Z2586 82) 98),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),Z2944,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u115 (R u107 Z1789 107) 115),Z3683,(R u115 (R u107 Z1789 107) 115),(R u115 (R u107 Z1789 107) 115)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1937 98),Z3854,(R u1 Z101 1)⟩,⟨Z701,(R u107 Z2256 107),(R Z4074 u32 32),Z701⟩,⟨(R u82 Z1107 82),(R u124 Z2691 124),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u124 Z1438 124),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R u124 Z1438 124),(R u124 Z1438 124)⟩⟩,⟨⟨Z300,Z2010,(R Z3943 u23 23),Z300⟩,⟨(R Z825 u79 79),Z2370,(R Z825 u79 79),(R Z825 u79 79)⟩,⟨Z1211,Z2781,Z1211,Z1211⟩,⟨Z1529,(R (R Z3201 u61 61) u64 64),Z1529,Z1529⟩⟩,⟨⟨Z403,Z2060,(R (R Z4019 u23 23) u32 32),Z403⟩,⟨Z948,Z2468,Z948,Z948⟩,⟨Z1273,(R u127 (R u115 Z2849 115) 127),Z1273,Z1273⟩,⟨(R (R Z1656 u95 95) u128 128),Z3464,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u107 Z548 107),(R u107 Z2201 107),(R Z4045 u27 27),(R u107 Z548 107)⟩,⟨Z1023,(R u115 Z2627 115),Z1023,Z1023⟩,⟨Z1370,Z2948,Z1370,Z1370⟩,⟨(R u98 Z1827 98),Z3738,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1949 98),Z3874,(R u65 Z128 65)⟩,⟨Z777,(R u124 Z2266 124),Z4110,Z777⟩,⟨(R u82 Z1120 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1483,(R u127 Z3151 127),Z1483,Z1483⟩⟩,⟨⟨Z333,Z2021,(R Z3982 u23 23),Z333⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2377 u109 109),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1216,Z2788,Z1216,Z1216⟩,⟨Z1534,(R Z3226 u128 128),Z1534,Z1534⟩⟩,⟨⟨(R u65 Z447 65),(R u107 Z2093 107),(R Z4027 u23 23),(R u65 Z447 65)⟩,⟨Z960,(R Z2482 u128 128),Z960,Z960⟩,⟨Z1282,(R (R Z2881 u55 55) u64 64),Z1282,Z1282⟩,⟨(R u98 Z1736 98),Z3524,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z613,(R u107 Z2209 107),(R (R Z4050 u29 29) u32 32),Z613⟩,⟨Z1057,(R u115 Z2639 115),Z1057,Z1057⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2961 u123 123),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1839 98),Z3759,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1894,Z3806,(R u65 Z24 65)⟩,⟨Z627,(R (R u107 Z2221 107) u123 123),(R Z4060 u29 29),Z627⟩,⟨Z1069,(R (R u115 Z2646 115) u123 123),Z1069,Z1069⟩,⟨Z1425,(R u124 Z2995 124),Z1425,Z1425⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1983 u47 47) u55 55),Z3881,(R u65 Z231 65)⟩,⟨Z792,Z2332,Z792,Z792⟩,⟨(R Z1179 u95 95),Z2748,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z1499 u95 95),(R u127 Z3165 127),(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩,⟨⟨(R Z348 u79 79),Z2042,Z3994,(R Z348 u79 79)⟩,⟨(R u82 Z903 82),(R u127 Z2416 127),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1225,Z2805,Z1225,Z1225⟩,⟨Z1541,(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z1541,Z1541⟩⟩,⟨⟨Z460,(R u98 Z2151 98),(R (R Z4035 u27 27) u32 32),Z460⟩,⟨(R u18 Z983 18),(R Z2539 u97 97),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u82 Z1319 82),(R Z2910 u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1746,Z3641,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1904 u97 97) u109 109),Z3830,(R u65 Z29 65)⟩,⟨Z671,(R u124 (R u107 Z2252 107) 124),(R (R Z4069 u32 32) u109 109),Z671⟩,⟨(R u18 Z1077 18),(R u115 Z2680 115),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u124 Z1429 124),(R u124 Z3111 124),(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩,⟨⟨(R u65 Z238 65),Z2007,(R Z3903 u32 32),(R u65 Z238 65)⟩,⟨Z820,Z2367,Z820,Z820⟩,⟨Z1201,Z2753,Z1201,Z1201⟩,⟨(R (R Z1521 u29 29) u32 32),(R (R Z3198 u61 61) u64 64),(R (R Z1521 u29 29) u32 32),(R (R Z1521 u29 29) u32 32)⟩⟩,⟨⟨Z357,Z2052,Z4016,Z357⟩,⟨(R u82 Z910 82),(R (R Z2459 u47 47) u64 64),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1262,(R u127 (R u115 Z2843 115) 127),Z1262,Z1262⟩,⟨Z1649,Z3339,Z1649,Z1649⟩⟩,⟨⟨(R u15 Z517 15),(R u98 Z2163 98),(R Z4041 u27 27),(R u15 Z517 15)⟩,⟨(R u82 Z1007 82),(R u98 (R u82 Z2587 82) 98),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),Z2945,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u107 Z1790 107),Z3684,(R u107 Z1790 107),(R u107 Z1790 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1942 98),Z3861,(R u65 Z125 65)⟩,⟨Z707,(R u124 (R u107 Z2257 107) 124),(R Z4075 u32 32),Z707⟩,⟨(R u82 Z1109 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u124 Z1439 124),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R u124 Z1439 124),(R u124 Z1439 124)⟩⟩,⟨⟨(R u15 Z309 15),Z2011,(R Z3944 u27 27),(R u15 Z309 15)⟩,⟨(R Z827 u79 79),Z2374,(R Z827 u79 79),(R Z827 u79 79)⟩,⟨Z1212,Z2782,Z1212,Z1212⟩,⟨Z1530,Z3221,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z440 65),Z2061,(R Z4022 u23 23),(R u65 Z440 65)⟩,⟨Z949,Z2470,Z949,Z949⟩,⟨Z1274,(R u127 (R u115 Z2850 115) 127),Z1274,Z1274⟩,⟨(R (R Z1657 u95 95) u128 128),Z3467,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u107 Z554 107),(R u107 Z2203 107),(R Z4046 u27 27),(R u107 Z554 107)⟩,⟨(R (R Z1044 u23 23) u29 29),(R u115 Z2630 115),(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨Z1375,Z2958,Z1375,Z1375⟩,⟨(R u98 Z1828 98),Z3741,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1955,Z3875,(R u65 Z129 65)⟩,⟨(R u15 Z778 15),(R (R Z2297 u47 47) u61 61),Z4113,(R u15 Z778 15)⟩,⟨Z1156,Z2731,Z1156,Z1156⟩,⟨(R Z1494 u95 95),(R u127 Z3152 127),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨Z336,Z2027,(R Z3983 u27 27),Z336⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2378 u109 109),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1217,Z2789,Z1217,Z1217⟩,⟨Z1535,(R Z3227 u128 128),Z1535,Z1535⟩⟩,⟨⟨(R u65 Z449 65),(R u107 Z2106 107),(R Z4029 u23 23),(R u65 Z449 65)⟩,⟨(R u115 Z961 115),(R Z2484 u128 128),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1285,(R (R Z2883 u55 55) u64 64),Z1285,Z1285⟩,⟨(R u98 Z1737 98),Z3546,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z617,(R u107 Z2214 107),(R Z4053 u29 29),Z617⟩,⟨Z1058,(R (R u115 Z2641 115) u123 123),Z1058,Z1058⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2964 u123 123),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1852,Z3761,Z1852,Z1852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1899 u97 97) u109 109),Z3826,(R u65 Z25 65)⟩,⟨Z650,(R (R u107 Z2222 107) u123 123),(R Z4061 u29 29),Z650⟩,⟨Z1070,Z2647,Z1070,Z1070⟩,⟨Z1426,(R u124 Z3003 124),Z1426,Z1426⟩⟩,⟨⟨(R u65 Z232 65),Z1985,(R Z3900 u23 23),(R u65 Z232 65)⟩,⟨Z815,Z2333,Z815,Z815⟩,⟨(R Z1180 u95 95),Z2750,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1500,Z3177,Z1500,Z1500⟩⟩,⟨⟨(R Z350 u79 79),Z2045,(R Z3998 u109 109),(R Z350 u79 79)⟩,⟨(R u82 Z906 82),(R u127 (R u107 Z2425 107) 127),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1226,(R u127 Z2834 127),Z1226,Z1226⟩,⟨Z1552,Z3325,Z1552,Z1552⟩⟩,⟨⟨Z472,(R u98 Z2154 98),(R Z4036 u27 27),Z472⟩,⟨(R u82 Z997 82),(R u98 (R u82 Z2577 82) 98),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1322 82),Z2912,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u107 Z1777 107),Z3680,(R u107 Z1777 107),(R u107 Z1777 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1932 98),Z3831,(R u65 Z31 65)⟩,⟨Z694,(R u107 Z2254 107),(R Z4070 u32 32),Z694⟩,⟨(R u18 Z1087 18),(R u124 (R u115 Z2681 115) 124),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u124 Z1430 124),(R u124 Z3112 124),(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩,⟨⟨(R u65 Z239 65),Z2008,(R Z3923 u27 27),(R u65 Z239 65)⟩,⟨Z822,Z2368,Z822,Z822⟩,⟨(R (R Z1203 u23 23) u32 32),Z2755,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z1527,(R (R Z3199 u61 61) u64 64),Z1527,Z1527⟩⟩,⟨⟨Z388,Z2054,(R (R Z4017 u23 23) u27 27),Z388⟩,⟨(R u82 Z914 82),(R (R Z2460 u47 47) u64 64),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1265,(R u127 Z2846 127),Z1265,Z1265⟩,⟨(R (R Z1654 u95 95) u128 128),Z3458,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z541,(R u107 Z2197 107),(R Z4042 u27 27),Z541⟩,⟨(R u82 Z1009 82),(R u115 Z2623 115),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1332 82),Z2946,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u115 (R u107 Z1792 107) 115),Z3733,(R u115 (R u107 Z1792 107) 115),(R u115 (R u107 Z1792 107) 115)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1943 98),Z3868,(R u65 Z126 65)⟩,⟨Z716,(R u124 (R u107 Z2259 107) 124),(R Z4078 u32 32),Z716⟩,⟨(R u82 Z1113 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1441,(R (R u124 (R Z3120 u123 123) 124) u128 128),Z1441,Z1441⟩⟩,⟨⟨Z329,Z2019,(R Z3945 u29 29),Z329⟩,⟨(R u18 (R u1 Z836 1) 18),Z2375,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1213,Z2783,Z1213,Z1213⟩,⟨Z1532,(R Z3224 u128 128),Z1532,Z1532⟩⟩,⟨⟨(R u65 Z443 65),Z2062,(R (R Z4024 u23 23) u109 109),(R u65 Z443 65)⟩,⟨(R u115 Z950 115),Z2474,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1277,(R u127 Z2852 127),Z1277,Z1277⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3489,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u107 Z558 107),(R u107 Z2205 107),(R Z4047 u27 27),(R u107 Z558 107)⟩,⟨Z1051,(R u115 Z2632 115),Z1051,Z1051⟩,⟨Z1381,(R Z2959 u123 123),Z1381,Z1381⟩,⟨(R u98 Z1836 98),Z3756,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1958,Z3877,(R u65 Z130 65)⟩,⟨(R u15 Z779 15),(R (R Z2299 u47 47) u61 61),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨Z1162,Z2743,Z1162,Z1162⟩,⟨(R Z1495 u95 95),(R u127 Z3154 127),(R Z1495 u95 95),(R Z1495 u95 95)⟩⟩,⟨⟨Z342,Z2030,(R Z3984 u27 27),Z342⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2379 u109 109),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1218,Z2794,Z1218,Z1218⟩,⟨Z1536,(R u127 Z3254 127),Z1536,Z1536⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2115 u97 97) u109 109),(R Z4030 u23 23),(R u65 Z450 65)⟩,⟨(R u115 Z962 115),(R Z2486 u128 128),(R u115 Z962 115),(R u115 Z962 115)⟩,⟨Z1286,(R (R Z2884 u55 55) u64 64),Z1286,Z1286⟩,⟨(R u98 Z1739 98),Z3601,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z618,(R (R u107 Z2217 107) u123 123),(R (R Z4055 u29 29) u109 109),Z618⟩,⟨Z1063,(R (R u115 Z2642 115) u123 123),Z1063,Z1063⟩,⟨(R (R Z1393 u95 95) u123 123),Z2965,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1866,Z3762,Z1866,Z1866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1900 u97 97) u109 109),Z3827,(R u65 Z26 65)⟩,⟨Z652,Z2223,(R Z4064 u29 29),Z652⟩,⟨Z1072,(R u124 (R u115 Z2678 115) 124),Z1072,Z1072⟩,⟨(R u124 Z1427 124),(R u124 Z3004 124),(R u124 Z1427 124),(R u124 Z1427 124)⟩⟩,⟨⟨(R u65 Z233 65),Z2005,(R Z3901 u27 27),(R u65 Z233 65)⟩,⟨Z817,Z2339,Z817,Z817⟩,⟨(R Z1181 u95 95),Z2751,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1519,Z3194,Z1519,Z1519⟩⟩,⟨⟨(R Z351 u79 79),Z2047,Z4008,(R Z351 u79 79)⟩,⟨(R u82 Z907 82),(R (R Z2456 u47 47) u64 64),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1231,(R u127 (R u115 Z2837 115) 127),Z1231,Z1231⟩,⟨Z1643,Z3327,Z1643,Z1643⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z2157 98),(R Z4038 u27 27),(R Z510 u66 66)⟩,⟨(R u82 Z998 82),(R u98 (R u82 Z2583 82) 98),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u115 (R u107 Z1780 107) 115),Z3682,(R u115 (R u107 Z1780 107) 115),(R u115 (R u107 Z1780 107) 115)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1936 98),Z3837,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z695,(R u124 (R u107 Z2255 107) 124),(R Z4072 u32 32),Z695⟩,⟨(R u82 Z1103 82),(R u124 (R u115 Z2682 115) 124),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u124 Z1433 124),(R u124 Z3117 124),(R u124 Z1433 124),(R u124 Z1433 124)⟩⟩,⟨⟨Z249,Z2009,(R Z3925 u32 32),Z249⟩,⟨Z823,Z2369,Z823,Z823⟩,⟨Z1210,Z2768,Z1210,Z1210⟩,⟨Z1528,(R (R Z3200 u61 61) u64 64),Z1528,Z1528⟩⟩,⟨⟨Z399,Z2057,(R (R Z4018 u23 23) u29 29),Z399⟩,⟨(R u82 (R Z916 u66 66) 82),Z2465,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1268,(R u127 Z2847 127),Z1268,Z1268⟩,⟨(R (R Z1655 u95 95) u128 128),Z3460,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R u107 Z542 107),(R u107 Z2198 107),(R Z4043 u27 27),(R u107 Z542 107)⟩,⟨(R u82 Z1011 82),(R u115 Z2626 115),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1369,Z2947,Z1369,Z1369⟩,⟨(R u98 Z1826 98),Z3735,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1948 98),Z3873,(R u65 Z127 65)⟩,⟨(R (R u15 Z746 15) u47 47),(R u124 Z2261 124),Z4109,(R (R u15 Z746 15) u47 47)⟩,⟨(R u82 Z1115 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1478,(R (R u124 (R Z3122 u123 123) 124) u128 128),Z1478,Z1478⟩⟩,⟨⟨Z332,Z2020,(R Z3946 u32 32),Z332⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2376 u109 109),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1215,Z2787,Z1215,Z1215⟩,⟨Z1533,(R Z3225 u128 128),Z1533,Z1533⟩⟩,⟨⟨(R u65 Z446 65),Z2064,(R Z4025 u23 23),(R u65 Z446 65)⟩,⟨(R u115 Z952 115),Z2476,(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1280,(R (R Z2880 u55 55) u64 64),Z1280,Z1280⟩,⟨(R u98 Z1735 98),Z3491,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R Z559 u79 79),(R u107 Z2207 107),(R Z4049 u27 27),(R Z559 u79 79)⟩,⟨Z1053,(R u115 Z2636 115),Z1053,Z1053⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2960 u123 123),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1837 98),Z3758,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z1979 u47 47) u55 55),Z3878,(R Z190 u66 66)⟩,⟨(R u15 Z781 15),(R (R Z2300 u47 47) u61 61),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R Z1176 u95 95),Z2744,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z1496 u95 95),(R u127 Z3161 127),(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩,⟨⟨Z345,Z2031,(R Z3986 u29 29),Z345⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2380 u109 109),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1222,Z2802,Z1222,Z1222⟩,⟨Z1539,(R u127 Z3255 127),Z1539,Z1539⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2145 98),(R Z4033 u23 23),(R u65 Z452 65)⟩,⟨(R u115 Z963 115),Z2488,(R u115 Z963 115),(R u115 Z963 115)⟩,⟨(R u18 Z1306 18),(R Z2906 u128 128),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u98 Z1740 98),Z3613,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨(R u15 Z622 15),(R (R u107 Z2219 107) u123 123),(R Z4056 u29 29),(R u15 Z622 15)⟩,⟨Z1064,(R (R u115 Z2644 115) u123 123),Z1064,Z1064⟩,⟨Z1421,(R u124 Z2992 124),Z1421,Z1421⟩,⟨Z1882,Z3763,Z1882,Z1882⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872411 ok1872411)
