import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2394490 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1335354) (lf 90119) (lf 90119)) (lf 106113677910173) (lf 1876173) (lf 16712114357)) (node (node (lf 112711552868493) (lf 113262583201856) (lf 112711552868493) (lf 112711552868493)) (lf 11879653513) (lf 15906480269) (lf 3522841)) (node (node (lf 14161191059) (lf 131956831289446) (lf 14161191059) (lf 14161191059)) (lf 62126769446953) (lf 47834326425623) (lf 3162451)) (node (lf 7969822186296669536392) (lf 35737953443865) (lf 1892455) (lf 15369109520))) (node (node (node (lf 2617434119) (lf 16107462768) (lf 2617434119) (lf 2617434119)) (lf 1400995) (lf 963883583378350214) (lf 8121032761)) (node (node (lf 87420906365063) (lf 16107044931) (lf 87420906365063) (lf 87420906365063)) (lf 94569476931722) (lf 62128917192783) (lf 3162407)) (node (lf 117108525703317) (lf 132503030800529) (lf 53332287348761) (lf 3408225)) (node (lf 87421711769739) (lf 136902151184537) (lf 62129454243881) (lf 10201284632))) (node (node (node (lf 84122371432583) (lf 11677810734) (lf 84122371432583) (lf 84122371432583)) (lf 1876149) (lf 13490512009) (lf 16443613373)) (node (node (lf 1187857) (lf 15369683030) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 1080978823360118984) (lf 3473723)) (node (lf 100615985504407) (lf 4094074931) (lf 1117012018828214424) (lf 3309933)) (node (lf 1288047087694594070) (lf 106115557138589) (lf 1630362445917274154) (lf 117658213859356))) (node (node (node (lf 10403045515) (lf 12214747190) (lf 10403045515) (lf 10403045515)) (lf 8486285992611741450374) (lf 13691871370) (lf 3211529)) (node (node (lf 6493974569610265067656) (lf 15435874400) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 792729753094504590) (lf 6241820755) (lf 3260741)) (node (lf 1253401) (lf 3825655847) (lf 121510263619740) (lf 3219847)) (node (lf 53328528793625) (lf 106115490054304) (lf 1657386792259289136) (lf 113260301500446)))) (node (node (node (node (lf 9518817198302440800262) (lf 13825761358) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521223381137) (lf 56630151028807) (lf 991335)) (node (node (lf 43432789811215) (lf 15369502784) (lf 43432789811215) (lf 43432789811215)) (lf 15637749897) (lf 1504246261309063182) (lf 3359007)) (node (node (lf 12013756563) (lf 933994) (lf 12013756563) (lf 12013756563)) (lf 132503030849709) (lf 119311441748167) (lf 3539287)) (node (lf 17044376608787) (lf 106115288719541) (lf 6913024071) (lf 9664610320))) (node (node (node (lf 11208302727) (lf 16644333688) (lf 11208302727) (lf 11208302727)) (lf 434211) (lf 5973286983) (lf 136905641107641)) (node (node (lf 113810124972175) (lf 13825163342) (lf 113810124972175) (lf 113810124972175)) (lf 3020251149) (lf 53331750395921) (lf 3309867)) (node (lf 1237015) (lf 8855234388183685070992) (lf 53332287234073) (lf 3539297)) (node (lf 33537051025429) (lf 33539064422427) (lf 132506789404841) (lf 10201415704))) (node (node (node (lf 900812294115631238) (lf 12214288438) (lf 900812294115631238) (lf 900812294115631238)) (lf 56628003282983) (lf 15638143177) (lf 3195139)) (node (node (lf 82209907429036952849055752) (lf 14362230870) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707709976289488486540) (lf 50033618231379) (lf 3309885)) (node (lf 118209782161559) (lf 12416622771) (lf 1558296054712647706) (lf 3457393)) (node (lf 720663361889681550) (lf 12953559197) (lf 62129722712109) (lf 126454307012636))) (node (node (node (lf 13624369291) (lf 13825065018) (lf 13624369291) (lf 13624369291)) (lf 3288670247) (lf 6241755211) (lf 3326221)) (node (node (lf 7674638256168252850312) (lf 16643981408) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 14564368595) (lf 3211591)) (node (lf 48932092846089) (lf 101717107957927) (lf 1585320401323032608) (lf 85771570872336)) (node (lf 18143888220177) (lf 614467) (lf 132506990739664) (lf 10604027934)))) (node (node (node (node (lf 1204363) (lf 1335386) (lf 1204363) (lf 1204363)) (lf 725166411895472272) (lf 118211393167559) (lf 942167)) (node (node (lf 25840603750407) (lf 12885835840) (lf 25840603750407) (lf 25840603750407)) (lf 58827026571307) (lf 114363102478534) (lf 3490079)) (node (node (lf 29138736029715) (lf 16643981426) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783057) (lf 118761685926086) (lf 3359067)) (node (lf 50031738724379) (lf 136902151184567) (lf 128108608413863) (lf 10939990040))) (node (node (node (lf 13355835527) (lf 11677491246) (lf 13355835527) (lf 13355835527)) (lf 1384611) (lf 7047094345) (lf 136905573990584)) (node (node (lf 113811198697611) (lf 126457662455886) (lf 113811198697611) (lf 113811198697611)) (lf 7315365933) (lf 101553901283135817486237712) (lf 3457327)) (node (lf 30238650343447) (lf 1466419) (lf 119311441764505) (lf 3309929)) (node (lf 103914386186389) (lf 1414163272302936090) (lf 136905372803241) (lf 86871887822876))) (node (node (node (lf 2885804043) (lf 117659958689846) (lf 2885804043) (lf 2885804043)) (lf 100617059377319) (lf 50033081294923) (lf 3326211)) (node (node (lf 97317584773263) (lf 1876058) (lf 97317584773263) (lf 97317584773263)) (lf 1360113478899417102) (lf 50033618214931) (lf 3440961)) (node (lf 100615985488007) (lf 12685090997) (lf 53332555817045) (lf 3391859)) (node (lf 87421510402190) (lf 1581121) (lf 16175177901) (lf 136349911810076))) (node (node (node (lf 9887797121271134789642) (lf 827450) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3825606697) (lf 7315628109) (lf 3522833)) (node (node (lf 5570207763) (lf 1876074) (lf 5570207763) (lf 5570207763)) (lf 62125695688745) (lf 14832836821) (lf 3162443)) (node (lf 84628054252200188107210760) (lf 101167352135846) (lf 827491) (lf 100065222246416)) (node (lf 53328528777233) (lf 696387) (lf 1085497268139327664) (lf 131951999451166)))) (node (node (node (node (lf 2617319431) (lf 15435874339) (lf 2617319431) (lf 2617319431)) (lf 319523) (lf 127008023109831) (lf 712759)) (node (node (lf 81605370651179753903570950) (lf 737347) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 90067113590792198824411146) (lf 1712209) (lf 3227941)) (node (lf 10182981059645553156114) (lf 132504104607917) (lf 1777753) (lf 3539291)) (node (lf 50029859659787) (lf 106115288703129) (lf 127558852591782) (lf 105563317338136))) (node (node (node (lf 7305658333200028598407) (lf 11677728814) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482921) (lf 7047028745) (lf 2007261)) (node (node (lf 113811198828687) (lf 136353267253326) (lf 113811198828687) (lf 113811198828687)) (lf 11611234445) (lf 114912858284177) (lf 3309875)) (node (lf 87421443301523) (lf 100617462112403) (lf 136903762026649) (lf 3457387)) (node (lf 8117414157133615939724) (lf 35738222026797) (lf 59930565173291) (lf 10469457948))) (node (node (node (lf 9597722763) (lf 15369420854) (lf 9597722763) (lf 9597722763)) (lf 127005875364007) (lf 58829174300683) (lf 3514795)) (node (node (lf 97317584773257) (lf 933978) (lf 97317584773257) (lf 97317584773257)) (lf 97318524510351) (lf 117661972979858) (lf 3547567)) (node (lf 6715326495144419672198) (lf 16443154581) (lf 53332555702301) (lf 3277175)) (node (lf 35736342749213) (lf 106115557171377) (lf 1974385) (lf 100066161770526))) (node (node (node (lf 95118293049483) (lf 16107044922) (lf 95118293049483) (lf 95118293049483)) (lf 12416524455) (lf 14832771277) (lf 3211543)) (node (node (lf 82814444134824463330082835) (lf 1876082) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605713) (lf 16443416725) (lf 3457359)) (node (lf 119309428072601) (lf 1515577) (lf 1876195) (lf 113259361976336)) (node (lf 53330676293657) (lf 1679561) (lf 63228563054643) (lf 11678277678))))) (node (node (node (node (node (lf 155655) (lf 12886237248) (lf 155655) (lf 155655)) (lf 88521357598865) (lf 1876181) (lf 136905641074869)) (node (node (lf 112711552966797) (lf 117660629778496) (lf 112711552966797) (lf 112711552966797)) (lf 15637815465) (lf 8707854109071898132620) (lf 3277083)) (node (node (lf 10403111059) (lf 15435972710) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 5839151127) (lf 3359063)) (node (lf 7969822190145161576584) (lf 66524816023593) (lf 7047274595) (lf 126453501706256))) (node (node (node (lf 4764917767) (lf 933923) (lf 4764917767) (lf 4764917767)) (lf 1466531) (lf 1035941177416278150) (lf 8120901689)) (node (node (lf 96216999387271) (lf 933955) (lf 96216999387271) (lf 96216999387271)) (lf 95668988559498) (lf 53331750412305) (lf 3211559)) (node (lf 954848893111279762) (lf 132504104607889) (lf 66526426882073) (lf 3473761)) (node (lf 85772310036618) (lf 136901614182553) (lf 108807751456828358694338600) (lf 10201333784))) (node (node (node (lf 92918464454791) (lf 131953073193006) (lf 92918464454791) (lf 92918464454791)) (lf 1026919682631073954) (lf 14564335817) (lf 134156258083004)) (node (node (lf 82209907356971112272592904) (lf 126458199326806) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12684992653) (lf 941365585509941392) (lf 3506491)) (node (lf 118208171548823) (lf 4094107701) (lf 51133398212635) (lf 3342701)) (node (lf 1288047087694594062) (lf 12953559221) (lf 1630361895557480490) (lf 10469720092))) (node (node (node (lf 11476787339) (lf 136351656640566) (lf 11476787339) (lf 11476787339)) (lf 8486322021408760414342) (lf 13826089098) (lf 3293449)) (node (node (lf 7674566190327676371080) (lf 868448) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96768768688270) (lf 6241853525) (lf 3293509)) (node (lf 31337759301653) (lf 3825655831) (lf 1585320401323098192) (lf 3416479)) (node (lf 35736342749201) (lf 106115489988768) (lf 132507057856721) (lf 117658348077086)))) (node (node (node (node (lf 1138823) (lf 14362001443) (lf 1138823) (lf 1138823)) (lf 106113677893785) (lf 98530627489893313900199942) (lf 991319)) (node (node (lf 43433863553039) (lf 126456722931776) (lf 43433863553039) (lf 43433863553039)) (lf 8560118009301034123400) (lf 1504246261309030414) (lf 3408159)) (node (node (lf 14161240211) (lf 16643981418) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 119311441748119) (lf 3178841)) (node (lf 17044376608779) (lf 136901614297269) (lf 6913024039) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 100067235512366) (lf 13355786375) (lf 13355786375)) (lf 368681) (lf 7047028807) (lf 136904835801273)) (node (node (lf 113811198713999) (lf 13825212494) (lf 113811198713999) (lf 113811198713999)) (lf 7315234859) (lf 62128917192777) (lf 3359023)) (node (lf 17044108140563) (lf 8855301943827497320592) (lf 66526963769369) (lf 3359079)) (node (lf 51131384569883) (lf 32439015923739) (lf 136904835915977) (lf 131951596797976))) (node (node (node (lf 900812294652502150) (lf 105565330604086) (lf 900812294652502150) (lf 900812294652502150)) (lf 30239724199943) (lf 14564270217) (lf 3227907)) (node (node (lf 88520417992845) (lf 136353804124246) (lf 88520417992845) (lf 88520417992845)) (lf 1433647) (lf 47834460741651) (lf 3326269)) (node (lf 100615985488019) (lf 12685058227) (lf 1558296054712582170) (lf 3482023)) (node (lf 87971601793174) (lf 12685058205) (lf 13429720636300764741676) (lf 10469851164))) (node (node (node (lf 13624500363) (lf 14362001466) (lf 13624500363) (lf 13624500363)) (lf 3825541159) (lf 7315497035) (lf 3244303)) (node (node (lf 7674638256168252833928) (lf 15435874405) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622125) (lf 14832804051) (lf 3260743)) (node (lf 84626873552489231146975240) (lf 101717107957911) (lf 1585320401054597152) (lf 86871082516496)) (node (lf 35736342732825) (lf 680003) (lf 132506990739632) (lf 15369224222)))) (node (node (node (node (lf 1335435) (lf 786467) (lf 1335435) (lf 1335435)) (lf 864779649745649816) (lf 127007486189767) (lf 942135)) (node (node (lf 43432789794823) (lf 136352327729216) (lf 43432789794823) (lf 43432789794823)) (lf 32438747488267) (lf 114363102478478) (lf 3522847)) (node (lf 46730922074131) (lf 132504104607919) (lf 118761685926038) (lf 3391835)) (node (lf 32437673615379) (lf 101717107875993) (lf 127558852821190) (lf 95667712540696))) (node (node (node (lf 11208417415) (lf 113261375242286) (lf 11208417415) (lf 11208417415)) (lf 1417379) (lf 5436416009) (lf 1121530463204868280)) (node (node (lf 96217938911367) (lf 13825294414) (lf 96217938911367) (lf 96217938911367)) (lf 7315234829) (lf 132505178595533) (lf 3506479)) (node (lf 47830836387863) (lf 63225878470707) (lf 136903762043081) (lf 3342697)) (node (lf 6936696433977169445004) (lf 1414162721943142426) (lf 8855486620552901755048) (lf 10940022812))) (node (node (node (lf 2885902347) (lf 12214550582) (lf 2885902347) (lf 2885902347)) (lf 127005338443943) (lf 58829174317131) (lf 3350935)) (node (node (lf 114909770817679) (lf 15435874394) (lf 114909770817679) (lf 114909770817679)) (lf 1360113478899384334) (lf 63228026183699) (lf 3473729)) (node (lf 118208171532423) (lf 12416622741) (lf 53332555817037) (lf 3228021)) (node (lf 1318945) (lf 1441187618913452064) (lf 132507057627309) (lf 10603487262))) (node (node (node (lf 86321394720907) (lf 1876026) (lf 86321394720907) (lf 86321394720907)) (lf 7046897705) (lf 14027432139) (lf 3424531)) (node (node (lf 1812127763) (lf 16107044965) (lf 1812127763) (lf 1812127763)) (lf 35737416622097) (lf 16443449557) (lf 3244363)) (node (lf 84628054252200188107194376) (lf 101167352135830) (lf 860261) (lf 9664151568)) (node (lf 53330676293661) (lf 630857) (lf 7718330451) (lf 10604134430)))) (node (node (node (node (lf 4764803079) (lf 15436374118) (lf 4764803079) (lf 4764803079)) (lf 352291) (lf 118211393151111) (lf 13798705061769037660214)) (node (node (lf 87420906365067) (lf 786499) (lf 87420906365067) (lf 87420906365067)) (lf 96218878664843) (lf 53331750412365) (lf 3260709)) (node (lf 86321931657363) (lf 132503030833297) (lf 53332287348821) (lf 3244381)) (node (lf 50031738740763) (lf 136902151184565) (lf 127008761233574) (lf 10201096216))) (node (node (node (lf 40133852274697) (lf 11677769774) (lf 40133852274697) (lf 40133852274697)) (lf 1876137) (lf 14027399367) (lf 2007229)) (node (node (lf 6420178585566483398790) (lf 14362034262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906218155) (lf 132505178595473) (lf 3211577)) (node (lf 100615582834835) (lf 98968060313746) (lf 136903761928345) (lf 3506539)) (node (lf 8117414155484147122316) (lf 35738222026781) (lf 59930564976683) (lf 105563585773596))) (node (node (node (lf 10403029131) (lf 126456051843126) (lf 10403029131) (lf 10403029131)) (lf 127005338427527) (lf 99739700883462732043010058) (lf 3547567)) (node (node (lf 114909770817673) (lf 16643981402) (lf 114909770817673) (lf 114909770817673)) (lf 97318524477583) (lf 14228807826) (lf 3178821)) (node (lf 7895918115861830975622) (lf 9002857885867424759956) (lf 12839352759550854397980) (lf 3309943)) (node (lf 53328528793629) (lf 106115288670369) (lf 1657386792527921232) (lf 10603675678))) (node (node (node (lf 112710479093899) (lf 933946) (lf 112710479093899) (lf 112710479093899)) (lf 11342766217) (lf 15906513101) (lf 3277079)) (node (node (lf 10134659219) (lf 16643981413) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 1761367) (lf 3490127)) (node (lf 6789122479188201341064) (lf 35737953558581) (lf 1908965) (lf 117657408552976)) (node (lf 53330676293649) (lf 1745097) (lf 13651113095330339110962) (lf 12214255651))))) (node (node (node (node (node (lf 286727) (lf 1335363) (lf 286727) (lf 286727)) (lf 106113677910169) (lf 125358554317000) (lf 1117027413064843444)) (node (node (lf 1171471) (lf 12885639232) (lf 1171471) (lf 1171471)) (lf 12416524425) (lf 1695823) (lf 3391773)) (node (node (lf 12013723795) (lf 136354877866086) (lf 12013723795) (lf 12013723795)) (lf 106114751783085) (lf 5839052823) (lf 3424599)) (node (lf 7969822190145161560200) (lf 66524816023577) (lf 7047274567) (lf 9664544784))) (node (node (node (lf 4765048839) (lf 1335410) (lf 4765048839) (lf 4765048839)) (lf 1859747) (lf 1035945575462789254) (lf 136905641238745)) (node (node (lf 113809185431687) (lf 16643981379) (lf 113809185431687) (lf 113809185431687)) (lf 1417261) (lf 62127843434513) (lf 3309863)) (node (lf 954862087250813074) (lf 7084346957107568115856) (lf 53332287332377) (lf 3490145)) (node (lf 86871821664394) (lf 7084382990303170461848) (lf 136905372803303) (lf 15369175064))) (node (node (node (lf 92919001391241) (lf 11677876270) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 15638077641) (lf 3162371)) (node (node (lf 82209907429036952849072140) (lf 14362165334) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906349229) (lf 1080978823225868432) (lf 3522875)) (node (lf 100615582834823) (lf 3825639445) (lf 50033349713947) (lf 3285391)) (node (lf 1288047087694561294) (lf 106115557073053) (lf 1941613) (lf 10469769244))) (node (node (node (lf 13624270987) (lf 12885426234) (lf 13624270987) (lf 13624270987)) (lf 8486322024707295297670) (lf 1679437) (lf 3326217)) (node (node (lf 7674638247921714299016) (lf 16107044960) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 96768768655502) (lf 5973385237) (lf 3342661)) (node (lf 48932092846103) (lf 3691405335) (lf 12986944727638820388896) (lf 3383707)) (node (lf 53328528793617) (lf 106115221553312) (lf 132507057856689) (lf 10603937822)))) (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 106113677893777) (lf 98531217785703672605851654) (lf 991287)) (node (node (lf 25840603750411) (lf 12885770304) (lf 25840603750411) (lf 25840603750411)) (lf 1400875) (lf 1504245711217672206) (lf 3440927)) (node (node (lf 14161436819) (lf 16107061360) (lf 14161436819) (lf 14161436819)) (lf 97318524493969) (lf 119311441649815) (lf 3211609)) (node (lf 32437673631771) (lf 106115288719529) (lf 6912794663) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 11677417518) (lf 10134610055) (lf 10134610055)) (lf 434217) (lf 4899528713) (lf 136905574121688)) (node (node (lf 96217938911371) (lf 13825253454) (lf 96217938911371) (lf 96217938911371)) (lf 4094042157) (lf 53331750363153) (lf 3408175)) (node (lf 47830433718291) (lf 8855301943827497287824) (lf 103972048106303450790821912) (lf 3178857)) (node (lf 85837127663781805736280084) (lf 1414163272303001642) (lf 136904835915945) (lf 10201481240))) (node (node (node (lf 1138699) (lf 12214362166) (lf 1138699) (lf 1138699)) (lf 56628540203047) (lf 15638012041) (lf 3260675)) (node (node (lf 88520417992841) (lf 786522) (lf 88520417992841) (lf 88520417992841)) (lf 1360113478899417126) (lf 63228026200147) (lf 3350935)) (node (lf 118208171532435) (lf 12148170901) (lf 1558295504352788506) (lf 3506545)) (node (lf 87971601793166) (lf 12684992669) (lf 13429734148748914294828) (lf 131951865233436))) (node (node (node (lf 7453250302387237781643) (lf 737338) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 2751782921) (lf 6241787981) (lf 3293455)) (node (node (lf 1204243) (lf 15436914790) (lf 1204243) (lf 1204243)) (lf 62125695688749) (lf 16443416787) (lf 3293511)) (node (lf 84628054144109948558278664) (lf 101717107859607) (lf 1859683) (lf 10939924496)) (node (lf 53328528777241) (lf 811075) (lf 132506990543024) (lf 126454441230366)))) (node (node (node (node (lf 1335443) (lf 1335392) (lf 1335443) (lf 1335443)) (lf 864779649745617040) (lf 127008023060679) (lf 843863)) (node (node (lf 43433863536647) (lf 13825065027) (lf 43433863536647) (lf 43433863536647)) (lf 58827831894059) (lf 114363102445710) (lf 3178789)) (node (lf 46732801155093) (lf 132503030849681) (lf 118761685827734) (lf 3473755)) (node (lf 50029859659795) (lf 136901614297257) (lf 127558852821158) (lf 100065759117336))) (node (node (node (lf 13355901063) (lf 117659421818926) (lf 13355901063) (lf 13355901063)) (lf 1482915) (lf 7047159881) (lf 136904768684216)) (node (node (lf 113810124955783) (lf 131955220676686) (lf 113810124955783) (lf 113810124955783)) (lf 11879686315) (lf 114912858316945) (lf 3522863)) (node (lf 47830836371475) (lf 63225878437907) (lf 119311441666201) (lf 3359083)) (node (lf 8117288054694580748428) (lf 1548349) (lf 9150634525732254580904) (lf 95667980976156))) (node (node (node (lf 5033385995) (lf 12214599734) (lf 5033385995) (lf 5033385995)) (lf 127005875314855) (lf 58829979639883) (lf 3416479)) (node (node (lf 88520417976457) (lf 868442) (lf 88520417976457) (lf 88520417976457)) (lf 1360112928808026126) (lf 102158438002440724053245970) (lf 3506497)) (node (lf 118209782210711) (lf 16443187381) (lf 53332555816989) (lf 3162487)) (node (lf 18144022470681) (lf 1441187618913386528) (lf 15906480301) (lf 10940039198))) (node (node (node (lf 95117487743115) (lf 15435874362) (lf 95117487743115) (lf 95117487743115)) (lf 7046766601) (lf 14832738507) (lf 3277077)) (node (node (lf 3422773267) (lf 16108003440) (lf 3422773267) (lf 3422773267)) (lf 62126769446959) (lf 14564368533) (lf 3359055)) (node (lf 119307817394327) (lf 101167352037526) (lf 893029) (lf 105562780467216)) (node (lf 35736342700049) (lf 696397) (lf 7718330419) (lf 136350046027806)))) (node (node (node (node (lf 2617368583) (lf 1335402) (lf 2617368583) (lf 2617368583)) (lf 417827) (lf 127007486173319) (lf 2039929)) (node (node (lf 96216999387275) (lf 15435874371) (lf 96216999387275) (lf 96216999387275)) (lf 783720904639398026) (lf 62127843434573) (lf 3309861)) (node (lf 99516339626131) (lf 106114751733905) (lf 53332287348809) (lf 3318163)) (node (lf 85232590957988797898440714) (lf 136901614280857) (lf 1908841) (lf 113259898847256))) (node (node (node (lf 9740205152083120300038) (lf 15369355310) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1482925) (lf 14564270279) (lf 1941725)) (node (node (lf 7600842263877932630150) (lf 14362083414) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12685025453) (lf 132505178579089) (lf 3359035)) (node (lf 118207768879251) (lf 100067571941522) (lf 1117012018962530504) (lf 3539307)) (node (lf 8117414157133615890572) (lf 35738221912093) (lf 1630362445917470794) (lf 10469531676))) (node (node (node (lf 11476770955) (lf 12214681654) (lf 11476770955) (lf 11476770955)) (lf 127005875298439) (lf 99740291179273090748661770) (lf 3383707)) (node (node (lf 114910844559497) (lf 827488) (lf 114910844559497) (lf 114910844559497)) (lf 96218744414351) (lf 14363025554) (lf 3195205)) (node (lf 7896026202252887867526) (lf 1499191) (lf 14832803997) (lf 3449251)) (node (lf 18144022437905) (lf 869298094524989600) (lf 1657386792527921200) (lf 105563719991326))) (node (node (node (lf 95118293082253) (lf 16643981370) (lf 95118293082253) (lf 95118293082253)) (lf 15637749927) (lf 14027432077) (lf 3375385)) (node (node (lf 10403094675) (lf 16644874360) (lf 10403094675) (lf 10403094675)) (lf 62125695672337) (lf 5973401683) (lf 3539279)) (node (lf 7969714099905612644488) (lf 35737953558553) (lf 1941733) (lf 9664413712)) (node (lf 88521357631641) (lf 1876169) (lf 13724918087123332661300) (lf 12215148598))))) (node (node (node (node (node (lf 548871) (lf 13825064995) (lf 548871) (lf 548871)) (lf 106113677910161) (lf 1630279) (lf 991347)) (node (node (lf 25840603766799) (lf 12885688384) (lf 25840603766799) (lf 25840603766799)) (lf 15637881001) (lf 1504246261309063238) (lf 3522845)) (node (node (lf 14161207443) (lf 16107044970) (lf 14161207443) (lf 14161207443)) (lf 97318524526737) (lf 12617969311018801217558) (lf 3473751)) (node (lf 1269787) (lf 94300641405253634983526424) (lf 7047274535) (lf 131951059927056))) (node (node (node (lf 9597689991) (lf 16643981347) (lf 9597689991) (lf 9597689991)) (lf 368675) (lf 1646665) (lf 136905641238713)) (node (node (lf 96217938927759) (lf 117661569302606) (lf 96217938927759) (lf 96217938927759)) (lf 4094009387) (lf 62128917192781) (lf 3326247)) (node (lf 954862087519248530) (lf 8855301943827497320616) (lf 66526963769417) (lf 3514795)) (node (lf 1286173) (lf 9150449853405299277976) (lf 132506789404873) (lf 126454038577176))) (node (node (node (lf 110511187435657) (lf 136351119769646) (lf 110511187435657) (lf 110511187435657)) (lf 30239724216359) (lf 14027399305) (lf 3187075)) (node (node (lf 82209907429036952849072136) (lf 131955757547606) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218125) (lf 1728595) (lf 3277117)) (node (lf 118207768879239) (lf 4094074901) (lf 1558296054712647754) (lf 3375473)) (node (lf 88521357582479) (lf 12953559213) (lf 62129722712141) (lf 15369207836))) (node (node (node (lf 11476885643) (lf 548922) (lf 11476885643) (lf 11476885643)) (lf 1384489) (lf 5436448843) (lf 3293453)) (node (node (lf 7674638256168252850316) (lf 933984) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 96218677297294) (lf 6241820693) (lf 3162439)) (node (lf 48932092846101) (lf 3691307031) (lf 1585320401323098144) (lf 83572547584016)) (node (lf 53330676293663) (lf 581699) (lf 132506789224625) (lf 10603986974)))) (node (node (node (node (lf 1335431) (lf 737315) (lf 1335431) (lf 1335431)) (lf 106113677861009) (lf 98531217821732469624815622) (lf 942183)) (node (node (lf 43432789794827) (lf 131954281152576) (lf 43432789794827) (lf 43432789794827)) (lf 32438747504683) (lf 114912858267791) (lf 3473695)) (node (node (lf 1220629) (lf 136355548954736) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 118211661586583) (lf 3277145)) (node (lf 50029859676187) (lf 106115288719513) (lf 13208337187768711561254) (lf 86871619387416))) (node (node (node (lf 11208351879) (lf 105564793733166) (lf 11208351879) (lf 11208351879)) (lf 10773348927599370633250) (lf 5973352521) (lf 136905574121656)) (node (node (lf 113810124955787) (lf 15369617486) (lf 113810124955787) (lf 113810124955787)) (lf 3288702989) (lf 62128917192721) (lf 3440943)) (node (lf 17044108140551) (lf 8855301943827363070096) (lf 136903762043093) (lf 3211625)) (node (lf 85837127663781805736280076) (lf 1414163272303001626) (lf 136905372803273) (lf 136349643374616))) (node (node (node (lf 1812062219) (lf 113261912113206) (lf 1812062219) (lf 1812062219)) (lf 88859811120682653817520134) (lf 1663051) (lf 3293443)) (node (node (lf 97316511015049) (lf 827482) (lf 97316511015049) (lf 97316511015049)) (lf 11142049619144025096206) (lf 63228026216531) (lf 3375425)) (node (lf 118209782145171) (lf 16443154611) (lf 1810525) (lf 3539313)) (node (lf 87971601760398) (lf 864795044384964764) (lf 16175177933) (lf 10469916700))) (node (node (node (lf 1155085) (lf 786490) (lf 1155085) (lf 1155085)) (lf 7046766631) (lf 5436448781) (lf 3457297)) (node (node (lf 1812111379) (lf 868453) (lf 1812111379) (lf 1812111379)) (lf 35737416622121) (lf 14295916693) (lf 3342663)) (node (lf 84628054252200188107210772) (lf 100617327796375) (lf 15302680738) (lf 95667175669776)) (node (lf 35736342732817) (lf 630851) (lf 132506722107568) (lf 10604068894)))) (node (node (node (node (lf 89070240874630) (lf 1876131) (lf 89070240874630) (lf 89070240874630)) (lf 864779649611399312) (lf 118210990497927) (lf 843831)) (node (node (lf 43433863667727) (lf 14362001475) (lf 43433863667727) (lf 43433863667727)) (lf 58827026554891) (lf 113813011087502) (lf 3195173)) (node (lf 10182981059645284720658) (lf 106114751766673) (lf 118211594469526) (lf 3490139)) (node (lf 32437673615371) (lf 136901614297241) (lf 1044962122311188646) (lf 10201022488))) (node (node (node (lf 13356032135) (lf 11677679662) (lf 13356032135) (lf 13356032135)) (lf 1417385) (lf 5973286921) (lf 2007277)) (node (node (lf 113811198697607) (lf 13825359950) (lf 113811198697607) (lf 113811198697607)) (lf 12684992683) (lf 132505178595529) (lf 3162419)) (node (lf 84023517546404981246148614) (lf 92487031301390908245950482) (lf 136903762043033) (lf 3391851)) (node (lf 8117414157133615939732) (lf 35738222026805) (lf 9150666052578913616040) (lf 100066027552796))) (node (node (node (lf 5033517067) (lf 12214640694) (lf 5033517067) (lf 5033517067)) (lf 100617059360903) (lf 50033081278475) (lf 3482023)) (node (node (lf 114910844559501) (lf 16107044954) (lf 114910844559501) (lf 114910844559501)) (lf 97318524510375) (lf 118211795902611) (lf 3522881)) (node (lf 118209782145159) (lf 16443220149) (lf 53332555767837) (lf 3252619)) (node (lf 18144022470673) (lf 1441187618644951072) (lf 1080994217999302828) (lf 95668115193886))) (node (node (node (lf 112709673787531) (lf 868410) (lf 112709673787531) (lf 112709673787531)) (lf 11879653543) (lf 15906480331) (lf 3162391)) (node (node (lf 5570256915) (lf 933989) (lf 5570256915) (lf 5570256915)) (lf 62125695688721) (lf 14832803989) (lf 3408207)) (node (lf 119307817394325) (lf 100617260679318) (lf 958565) (lf 9664225296)) (node (lf 53328528744465) (lf 11953940565911115726914) (lf 7718199347) (lf 11677319203)))) (node (node (node (node (lf 4764852231) (lf 16107044899) (lf 4764852231) (lf 4764852231)) (lf 1368227) (lf 127008023044231) (lf 8121032793)) (node (node (lf 113809185431691) (lf 868419) (lf 113809185431691) (lf 113809185431691)) (lf 95669055742114) (lf 53331750412361) (lf 3326245)) (node (lf 99516339658901) (lf 132504104607913) (lf 66526963769431) (lf 3375457)) (node (lf 87421711769747) (lf 136902151184553) (lf 62129454243913) (lf 117657945423896))) (node (node (node (lf 9740205152083657170950) (lf 126455514972206) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1876141) (lf 15638012103) (lf 1941693)) (node (node (lf 7600842271574514024582) (lf 14362124374) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11879686285) (lf 132505178546321) (lf 3391803)) (node (lf 87421443301511) (lf 1482805) (lf 977398781112287384) (lf 3244397)) (node (lf 1302559) (lf 11658617006051033448476) (lf 1630362445917470762) (lf 113260167282716))) (node (node (node (lf 13624254603) (lf 131953610063926) (lf 13624254603) (lf 13624254603)) (lf 6715398561535624495238) (lf 113813212455051) (lf 3178761)) (node (node (lf 114910844690577) (lf 1876064) (lf 114910844690577) (lf 114910844690577)) (lf 96768768688294) (lf 1744981) (lf 3227973)) (node (lf 7896026205551422750854) (lf 3825655859) (lf 14832738461) (lf 3187075)) (node (lf 35736342749209) (lf 106115490054320) (lf 1657386792527724592) (lf 10603749406))) (node (node (node (lf 112710479126669) (lf 12885450816) (lf 112710479126669) (lf 112710479126669)) (lf 12416589993) (lf 15906611405) (lf 3424537)) (node (node (lf 12013707411) (lf 15435907174) (lf 12013707411) (lf 12013707411)) (lf 35737416572945) (lf 5973401623) (lf 3211601)) (node (lf 7969822190145161576596) (lf 35737953542169) (lf 2007269) (lf 9664462864)) (node (lf 88521357631633) (lf 1745101) (lf 16712114389) (lf 475171))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x244e3bf82f71071 0x20ba48ac5750b95 0x1dd248bc2f70606 0x245e48b876f05ea) (w 0x101248cc4a1090d 0x10ec249491b8886 0x1854465491d892e 0x1cae3b2872a923f)) (q (w 0x1b3c490c7650d11 0x24963b286ce9247 0x243c472852b0f55 0x2ac25a8492924f) (w 0x1b5e32d86d69253 0x196436a492b87ae 0x21ba496c69107ae 0x14d4202492f8336))) (q (q (w 0x24ce3b286aa9263 0x21d249ac1e70ad5 0x1c7a49bc8d30336 0x24ee0e289399242) (w 0x1c7c35ec7650d79 0x24042578782927b 0x1b8c38e869c927f 0x250e1fb8941845e)) (q (w 0xdca492c9250d55 0x9f42db494586f2 0x25260168494928f 0x12544a5c4731235) (w 0x253e3b28746929b 0x254625a84b90809 0x1cfa349c65b0d25 0xfdc2e586df0eae)))) (q (q (q (w 0x254e49987468b97 0x1f324aac2f507ad 0x1a3a4abc8d70aaa 0x1f324acc6b10e96) (w 0x101c24a495b8776 0x257e094837292bb 0x258625781f70ad5 0x230a4b1c1470a29)) (q (w 0x24124b2c6090c16 0x70a48fc965123e 0x259e0f389658336 0x216a4a6c94d092d) (w 0x24124b4c6090c1a 0x25a44b5c8630c2e 0x25b614a82d092d3 0x25be0f381e30efd))) (q (q (w 0x25c645d841911a5 0xcdc34a875f0d6d 0x5540e846b7845e 0x10fc2c885b492e7) (w 0x25de22f849092eb 0x25e62f7847b0bd5 0x1452014c0290095 0x9824bdc43b0886)) (q (w 0x10124bec037082a 0x25fe21d84230966 0x7124c0c9590385 0x1b3a4c1c1e10262) (w 0x16942f549858d7a 0x2626274894a930f 0x16944c5c2590b29 0x223c417884b1116))))) (q (q (q (q (w 0x14dc31a498d9126 0xf5449181c4931f 0x19d43a286e09247 0x50c0e7499187ee) (w 0x5040a188509327 0x203400b49958396 0x26663938724932f 0x26762b4899b8daa)) (q (w 0x1bea37cc74b0df1 0x267e35986fb8e4e 0x1c424d0c9390ad1 0x268e38f87118eca) (w 0x1afa4d2c6590d85 0x269438b49a78ec6 0x20464088016934b 0x5a4cec99d07a9))) (q (q (w 0x205400b48039006 0x20064008016902b 0x8bc33a87450d35 0x10642484117822e) (w 0x24c629889308ceb 0xb4c358c6570d61 0xb4a4d5c6d31353 0x5a32ec65d0d56)) (q (w 0x1c12355c405102e 0x1d9438147058eba 0x1a264a786888e07 0x205e2f0865b0e9d) (w 0x5ea3fec7fd002d 0x1ad20bdc38f0282 0xa6c17149ad8cb6 0x26c618283e2935f)))) (q (q (q (w 0x9641bb49b3878e 0x196632c8690936b 0x1a5a348c5370c61 0x26de11786bb0ec2) (w 0x90a4dcc0af0399 0x2e417149bb860a 0x23044068242937b 0x26fe36d83f6901b)) (q (w 0x194e11786530d3d 0x1a7e1fb83451281 0x72a4a0c0ad0399 0xc2c4dd49c18272) (w 0x5ee102817a9377 0xb4c4e1c9330e3d 0x271e4cd83d4938b 0xdda4e4c0af1005))) (q (q (w 0x17a24e5c21f0446 0x2b40e849cd8b9e 0x27264e48880939f 0x22424e8c0b903a1) (w 0x22424e9c8930c0e 0x239a4eac8830c22 0xf7a4ebc8bd0c22 0x26ac1ea49d98626)) (q (w 0x27763b286f493b7 0x1d8c38949df8e3e 0x278e20c849493c3 0x122c4f2c6f90d1d) (w 0x231c2d288c293cf 0xf1c18c83e293d3 0x87c111837093d7 0x124403280ba93db)))))) (q (q (q (q (q (w 0xd2c1b849ef892a 0x26ee4f682591376 0x1ac4f6c25905cd 0x2c424a8493084a) (w 0x21d41dd87c893e3 0x1f3c1dd887a93e7 0x27de49681c493eb 0x5a4dbc9b7070d)) (q (w 0x272c00b47f98ff2 0x202640480169397 0x27e616989590389 0x27ee2af83cd0375) (w 0x10144bf85d30bd1 0x27fe26b851293fb 0x87c1304a018a62 0x280e1a7833a84c3))) (q (q (w 0x281630a860f1191 0x21d43f6818d0f91 0x15ec2bf862e940f 0x110c22485ee9413) (w 0x283623984c49417 0x283e24a84970886 0x1312508c6570e91 0x1cd2509c3fb07fe)) (q (w 0x107424a47358eca 0x285617983d68ecb 0x177250bc9ab07ad 0x7f40e5495392a6) (w 0x9fc1924a198286 0xf4c4c283ae9437 0x287e3af8644943b 0x288611780090d2a)))) (q (q (q (w 0x1d42511c291052e 0xa5416a47518ec6 0xb4449283d4944b 0x191c3228008944f) (w 0x191e21d84248c8b 0x124a514c6b10599 0xa82323c4970c8e 0x1d8c3564a2b856a)) (q (w 0x26141d84a2d8d7e 0x21f414a8846930b 0x28c625b8404945f 0x73a32dc65b0d89) (w 0x253c37a46c5816a 0x1d2432b86d28deb 0x1d264a982d08caf 0x1ce24a7c4f30c09))) (q (q (w 0x9dc17147398e96 0x28ce14a85c092a7 0xec239bc7630e6d 0x195632a83b50d7e) (w 0x1afe36d875f0e01 0x1e1a378c75f0de1 0xbd4380c84305e6 0x245c3804a358596)) (q (w 0x28de20c84968e03 0x28e601980370a2d 0x124a51dc4f10809 0x2d44e44a3d8172) (w 0x19c17149c99102 0x26264c48514947f 0xe9a520c41b0a2d 0xa544324a43846e))))) (q (q (q (q (w 0x291e2758404948b 0xcae19682370655 0x16ca196c59d0c69 0x29263168631050e) (w 0x98235ac8170d69 0x205e1bb837304f2 0x292e0a581cb0212 0x38a3c8c791002d)) (q (w 0x26c073831d0096 0x2450f86da949b 0x8c400b46db87ee 0x287e04d81cc8463) (w 0x159a527c43d0841 0x12bc2b549c7938e 0x294e393874c94a3 0x18c24b1c93112c5))) (q (q (w 0x144a52ac62d050e 0x159a52bc517087a 0xdca52cc1c11272 0x1d8c3454a5b8672) (w 0x114422b86da94bb 0x111421d859888af 0x298618f85ea94bf 0x128424489df0ac5)) (q (w 0xac220804a94c7 0x17ba142c2850057 0x66c0e044418b4a 0x299e10583e094cb) (w 0x2994389ca5d0e25 0x1b6a52ec19b0a96 0x152a264c4d10992 0x90a268c455031e)))) (q (q (q (w 0x96c12980170536 0x29ae49c856a94d3 0x2242518a6d8386 0x29c60c681c094df) (w 0x29ce3b381d70f19 0xb9a53ac4190a2d 0xbc4f7495392a6 0x1842494a77892a)) (q (w 0x268c2b34a7980d2 0x73a53ec54914f7 0x1c9253fc0a90406 0x80c0e4472594a6) (w 0x277c2434a538136 0xf241f04a818ad6 0x29ae53581c09507 0x1652542c4a10bb5))) (q (q (w 0x982543c2550b52 0x1b941fb4a8984ee 0x2a2e2f1862c8dcb 0x144a546c9390381) (w 0x1242547c511006a 0x158a548c4930062 0x176a549c5db0e4a 0x128448c8a958dea)) (q (w 0x2a6618f83de952f 0x2a6e54784230a21 0x2a762488a910849 0x98254fc4a10bbd) (w 0x2a861b883730066 0xdd2551c9a30ad1 0x41c1b94aa584fe 0x165413c8634954f))))))) (q (q (q (q (q (q (w 0x9542ca4aa98b5a 0xfda556c5ad1557 0xdc21046df8dbe 0x166a557c5930b2a) (w 0x18b24a3c593128e 0x1c7c2b44ab18b4a 0x2ad60cd83b29567 0x152a55bc27d0b65)) (q (w 0x1b8c1fb4ab98336 0x1afe35f83f68dc7 0xeca38bc7270e2d 0x10642884727927a) (w 0x2aee2d285e8927b 0x70a55ec061039d 0x101c2454abf8112 0x2b0e1be83d69583))) (q (q (w 0x279e04489e70385 0xa2562c3910c61 0x88c19d402984f6 0x97e10f825e8677) (w 0x1812132c21f04c9 0x8942b746058afe 0xa76110829c8adf 0xa8214fc221053d)) (q (w 0x87c13142a18442 0xcf6111833c84c7 0xa8a4bac57b12e9 0x15f42eb42a38442) (w 0x16ce2bd85b28baf 0x16d22dbc57b0b6d 0x88c50145b58af6 0x1c061e887009407)))) (q (q (q (w 0x28aa4a7c57f129d 0x87c4be4a2b8442 0x103e1f3840e92fb 0x116a22ec3e908b9) (w 0x15cc2d1445b87d2 0x15de2bb85fc8b47 0x173219bc21d066d 0xfac26a45cd8aea)) (q (w 0xa6610d829889ab 0x1032127c219049d 0xf9c205440d87ce 0x17f609e8a008817) (w 0x1ada4fdc08313f5 0xf644dd46b7843a 0x28061108a689377 0x115a511c21b1445))) (q (q (w 0xfac264445787d2 0x27f611f89fc8993 0x22327c64f0011 0x192400446518ca2) (w 0x192e32580088c93 0x3e2004c64d0011 0x1a5411740f98ce6 0x19ce34b822e8c9b)) (q (w 0x8ba34ac699045d 0x1a7411746978d36 0x1a6636e83f6845f 0x186a1fbc6e107ed) (w 0x1d6c30d469b8eb2 0x186e3aa861a8d3b 0x19fa342c7630d09 0x1d7407c467f8eba))))) (q (q (q (q (w 0x19be3a5866e81f3 0x1a02338c6d90ce1 0x1b6434346818db2 0x1b663af86e68d0f) (w 0x1a8233bc75f0ced 0x1d7c30d46a18ebe 0x19263b086488c37 0x1a62339c7610ce5)) (q (w 0x1d5c3a946998ec2 0x192e3ab864a8dbb 0x1b7a34ac7570d29 0x1d1437546df8eae) (w 0x263a280088dc3 0xfda34bc7450d2d 0x1c7433143f78e8a 0x199e38e86668cc7))) (q (q (w 0x1bb2336c71d0cd9 0x1c7432746e78e3a 0x1b8e38e86e28c9f 0x19a2332c6cd0cc9) (w 0x1b3435346698d9a 0x1b2e36686ca8d4f 0x5a328c6cd0ca1 0x8d400b421f843e)) (q (w 0x8961128016846b 0x5a110c221002d 0x8cc00b42238446 0x1b3640280168467) (w 0x5a375c7d5002d 0x209400b46ed9036 0x1d1641080168e3b 0x5a3a5c7b3002d)))) (q (q (q (w 0x207400b47539052 0x5e3b680168eab 0x90a007c00f0485 0x5412140138026) (w 0x90e2bc856e802b 0x27c22b7c27d12e9 0x79453747578016 0x1d6e4f086f68eb3)) (q (w 0x88a3aec02f06ed 0xf4a3afc013001e 0x11fc2f647618776 0x3408388168ec7) (w 0xcdc32786b88edb 0x1ae61228374866f 0x12343d9c9e50385 0x201603284608fab))) (q (q (w 0xf8a40dc4950922 0x41c26c481d878a 0x5400787f89043 0x9142cc48258026) (w 0xcc44a248298b3a 0x53c0ab87f8928b 0x27c613b837092eb 0x115a534c41f0a2d)) (q (w 0x101c243445789a6 0x2b1e389854894df 0x1252564c1550fad 0x2b2e032800b084a) (w 0x1452566ca9d08c2 0xbc10f4acf8252 0x257e198895e95a3 0x73a569c6e30e61)))))) (q (q (q (q (q (w 0xaf41944ad58142 0x144a56bc3e507c2 0x195c2f04ad9898e 0x4343b64adb87ae) (w 0x2b761c78a668edb 0x6f40dc80fd0249 0x2b86018851695bf 0x2b8e2de82ab0b99)) (q (w 0x271a412c83d1049 0x1afc26a4ae583e6 0x1afe00f840e89ab 0x2b9e25084891232) (w 0x13c00f86510ddd 0x24642448ae709a6 0x2b9e25085470a96 0x1012574c1430a25))) (q (q (w 0x1bf22aec55d0abe 0x7e41e9455f8dae 0x101c263851095d7 0x181c4234aed8a8e) (w 0x144408384da95df 0x169c2c94af18a2a 0x90c2c94af3882a 0x2bde20a859295eb)) (q (w 0x2be621f843b0bd1 0x2bee2f684450bd5 0x1afe24486bf090d 0x145257ec3230bdd) (w 0x2bbc4224aff8292 0x11b423484869603 0x1b7c38d855a9607 0x1c6e0ab8a688ab7)))) (q (q (q (w 0x16f2534c4070a29 0x1cca582c47108d2 0x266c2b34b078ca6 0x2c2e022828a9613) (w 0x2c362cd843f0b29 0x1452587c3bb15c9 0x26840e04b11883e 0x2c5608483729627)) (q (w 0x2c5e1fd843b15e1 0x2c661fd841515e1 0x122258dc12915b1 0x2b1c0e04b1d93ca) (w 0x2c7e1bc83d2958f 0x2c42590c32307c9 0x2b4c2d14b2382a6 0x2c961c883de95a7))) (q (q (w 0x16542c9803704bd 0xdd41a4833a964f 0x54412e8b2986ee 0x105429985149657) (w 0x2cb61bc83d6882b 0x74428a80851581 0x2cbe2d784049583 0x2cc6299852f0809)) (q (w 0x2bda599c5ab0b25 0x55c5884af78b56 0x164c21e8aae966b 0x2cb636b8b2c966f) (w 0x14e629d85390809 0x246a59cc3a107c9 0x18d248dc4f108f2 0x1cc42d14b3b8742))))) (q (q (q (q (w 0x14542c88374967b 0xe5c59fc1490c6a 0x2d0e0f087931683 0x2d16300838b0c5d) (w 0x3925a3c64f0d49 0x101c48c4b49810a 0x151626385450a22 0x2d2e301838b0c61)) (q (w 0x18d25a6c5ff0c59 0x2d462d68b4f872a 0x20925a9c0450305 0xa625aac3cb079a) (w 0x175a14cc7d70336 0xffc3fc81bb00f2 0x2bc459a84ef09ae 0x17cc2a681870a22))) (q (q (w 0x1d1c38887350b7a 0x171454b85db080e 0x184441a884108aa 0x184c415860f107e) (w 0x2d5e42184a1108a 0xdd41b8814f1405 0x17fc3138af10b22 0x1ed45aa8b570c86)) (q (w 0x20d42ce854f0aaa 0x1694309882b0c22 0x2114307883f0b5a 0x27743888ae696af) (w 0x176c54987470852 0x2d662508455152e 0x131c5a18ac90a25 0x278439185470ad2)))) (q (q (q (w 0x151a564c6f70df2 0x2bc22a2c54b0a8a 0x1afc374869909be 0x278439085630852) (w 0x2b2448c84070a8a 0x12845ab8b590b8e 0x20fc41585a51086 0x18443078613106a)) (q (w 0x1fdc418883b0b3a 0x20dc4208455108a 0x29ba390cb011072 0x20ee2f485930932) (w 0x136c085810113f5 0x10142ca836d0a26 0x18045a888251632 0x20d441f882b0bfe))) (q (q (w 0x183c309862d0c6a 0x20f42aa87b50c22 0x20e41218837108a 0x2b22537c7211602) (w 0x17542f4883b0932 0x10143008b51104a 0x2d0e41e862d0bfe 0x2b2438f87110a89)) (q (w 0x2d0c42184a10ad2 0xe443c9882f03f2 0x20d44158b19072e 0x211431a86110c26) (w 0x20dc42084550486 0x29bc3908b011072 0x1c86307883e8a8b 0x115a2a2c8450a8a)))))))) (q (q (q (q (q (q (q (w 0x55414c4457899a 0x193c28b85c30d52 0x13c26384d30be6 0x152c2a38407003e) (w 0x27743888735090e 0x2a4c2b185c90e3e 0x20d43fb883114c6 0x1284309882b0c22)) (q (w 0x1dbc0e980e2803f 0x12244b0856b010a 0x166c4ee89990052 0x176c20387470e9a) (w 0x1714240847b152e 0x15543da8b550c86 0x2104121801f0a9e 0x16942d688430942))) (q (q (w 0x146441b859d0c4a 0x14cc41e8b311072 0x184441a85370f26 0xa662a28b01108a) (w 0x1c44243842b15cd 0x158c00f871f13ba 0x7e30887f71062 0x6f43eb819f0249)) (q (w 0x20c0e981e10372 0x101c4128b551502 0x2d143c98593155a 0x14642a785550f6a) (w 0x14dc297883d1662 0x27742e7883a8d53 0x158c00f871f1086 0x20ac2c085190d52)))) (q (q (q (w 0x184441a8b310c26 0x2734421401f907a 0x90c00f84990942 0x20e441b82991082) (w 0x211430888351662 0x7e41e8b010a8a 0x20dc00f84551081 0x17b200fc8450e42)) (q (w 0x2aa459342998932 0x2a40ff81cc8a8b 0xdcc08687f88d53 0x166c4ba825d14ea) (w 0x20fc415841912ee 0x164a390c60f0c26 0x17dc53e47d78832 0x1ed44168191075e))) (q (q (w 0xed45aa81f70cb6 0x158c321876f0e52 0x126448d84b508f6 0x20fc2d682430e42) (w 0x20e400f88330c1e 0x20f459888450a32 0x189431585370f26 0x20fc12187d68edf)) (q (w 0x1dbc3c9c8450c1e 0x20d23b7c01f1066 0x20dc422876f0c22 0x1fde121859a8edf) (w 0x1454276863106da 0x20ac49e841915e2 0x183c3098835107e 0x18c23fcc8450c22))))) (q (q (q (q (w 0x252428a482d8c06 0x17fc524483b8836 0x13b4202484187f6 0x26fc378845c9087) (w 0x16c42d2826088bb 0x25262ff84048de3 0x20ca17fc2ff0ca5 0x1dbe3b7801f0ff2)) (q (w 0x151631a83970a89 0x177a08ec11d06b5 0x104457849758e4a 0x18c249497787f6) (w 0x21143b78aee939b 0xbec18086528edf 0x29be10683e094c7 0x299a549c39107c1))) (q (q (w 0x11d451d4ac98742 0x2b9e3498a649477 0x144a577c43f0921 0x11dc2f44b01829e) (w 0x2d0e25985a50cea 0x1ca2518c4b31461 0x201424a492b9256 0x14f2402c4190cea)) (q (w 0x73229ec3f907fe 0xf8a5abc49700d2 0x11d45234b598402 0x2d6e4a48630948f) (w 0x176c5aec7250ad5 0x2d862d287d696bf 0x90c321847b0e41 0x18ac31285ad16aa)))) (q (q (q (w 0x20fc3fc87931662 0x20f4303860f108e 0x13a426d4721908a 0x24f23fcca750f27) (w 0x20f620c8515020e 0x20fe085810314e9 0x18c2423c47308c1 0x1c8441a4b5586da)) (q (w 0x1ed42a7801f1066 0x20e43b788370aaa 0x164c2248946803f 0x16b41d186348e43) (w 0x2114308801e8edf 0x1ed62098b32803f 0x178241bc27704bd 0x12bc52888398e4a))) (q (q (w 0x2d8e0a581ca9667 0xdc24d2c9a50761 0x10f440d4b658662 0x18943214b6787f2) (w 0x2dae300863096d3 0x2db6202847f0bd1 0x18d25b7c5a50b25 0x25d45284b71873e)) (q (w 0x5040e74975895e 0x2dd605481ce96e7 0x17825bbc1910a91 0x41c10f4b798b3a) (w 0x106c28a4b7b8066 0xd14078811696fb 0x9c4157816709ca 0xf540d781ad0a92)))))) (q (q (q (q (q (w 0x1b5c343871107a6 0x3c61dd87290e3e 0xabc23784e50d3d 0x45e0d781ad04e2) (w 0x21520b3c19f0ff9 0x6840b341af8942 0x9c649282d082cf 0xabe0c981970ca1)) (q (w 0xd1617582ef0c99 0x11be0ca81990c9d 0xf4a272c555161d 0x8ba34fc3b706fe) (w 0x18d2587c2eb05de 0x2dfe01582850512 0x216400a80130ff9 0xbc16d88369703))) (q (q (w 0x1b9417c82fe906f 0xbfe2aa8a7c85f3 0xb925c0c00f1701 0xc2417140a38146) (w 0x2e1605884969707 0x2e1e4a9826305cd 0x28ae1728a2b05cd 0xb925c4c2bb0541)) (q (w 0x94c2ca4b8b862a 0x2e3e05c8494971b 0x1222410c4e91041 0x21645c04b9193be) (w 0x207618b881c9703 0x2e025c9c3c107c1 0x6f25cac3c50782 0x98a5cbc1b901fa)))) (q (q (q (w 0x94c16f426384fa 0x2e6e15e85ec9733 0x18125cec18f0385 0x29424a4b9f89da) (w 0x2dec28a4ba18836 0x1ad41694ba38a22 0x2e96598862c8d6b 0x14524c2c98507a9)) (q (w 0x4141114ba78f26 0x211e42384949753 0x108a4c4c9890929 0x2eae28b8513087a) (w 0x15025d6c2a71441 0x9641ba4baf82f2 0x88410f82e69763 0x10640358b869767))) (q (q (w 0x2d5a5dac4950926 0x9f412f4b57815e 0x1e8212fc5930b36 0xa544714bb783f2) (w 0x2eee08d817e9773 0x106c52084e90a29 0x239425d877e8837 0x72a5dec2f505e6)) (q (w 0x10642cd4bbf829a 0x2f0e20c825e9783 0x8e413c833b06e5 0x136a5e2cb2904c2) (w 0x106e520841b001a 0xb325e3ca0911f9 0x1f5c4764bc9935a 0x2b0a5e5c5790af6))))) (q (q (q (q (w 0x262453a4bcd85ea 0xb324c4c419146e 0x10fc28a4925924a 0xbc5944bcf8892) (w 0x14645344bd1978a 0xbc018859a94d3 0x2f56086851297a7 0x1fda5ebc5410a25)) (q (w 0x52c4cb4bd98832 0x440ae4bdb82a2 0x2f6c0e8415d8016 0xeb41228b6497b7) (w 0x5445d44b65859a 0x16525eec37506e2 0x9141664bdf8b4a 0x2f8e23a846097c3))) (q (q (w 0x10925f2c43f0849 0x16bc2f44be7887a 0x1d2617a874897d3 0x2fae04580970ed5) (w 0x2fac3f080870ef1 0x2fb625285e097d7 0x15aa5afc4a116bd 0x2fbe2508b919722)) (q (w 0x221c3ee81e50ee9 0x1f840c687be97e3 0x6343e64bf390d2 0x1f125fac8790fe2) (w 0x2d7c43787e7031a 0x1f725facbf317ea 0x22425fbc881012e 0x1c725fcc7890622)))) (q (q (q (w 0x2fee47c8013001e 0x2ff61858305001d 0x2ffe18583050ebd 0x21cc009800f1001) (w 0x4fc05981ce9003 0x88410f82de9803 0x2b42601c013001e 0x2b4617182df00c2)) (q (w 0x136a601c0151805 0x4c3754c0589d6 0x1fac00a87eb001e 0x4c00a8802980f) (w 0x8d2604c889001e 0xe2605c0ad0166 0x2c342104039883a 0x9fc13c82de981b))) (q (q (w 0x30461018ad4981f 0xdda606cc0d0fed 0x12bc45a4c138212 0x21cc00a4c158946) (w 0x13a42a048019002 0x1f44295878c982f 0x236c29587a09833 0x16d65e785b49837)) (q (w 0x2caa60ec10d0675 0x95c5944b2b801a 0x30861218594983f 0x308e43785550f71) (w 0x1222612c455090d 0x67c5df4c2788aa 0x30a60aa89ca977f 0x1f5a615c25706ed))))))) (q (q (q (q (q (q (w 0x272a616c83d0c56 0x2860aa809b0142 0x2ea4617c0bd03a1 0xffc26d8bd69863) (w 0x13c42b04bd787f2 0x30ce04587708ac3 0x56261ac39f07c9 0xb9261bc513151e)) (q (w 0x2ada61cc02d0066 0x30ee31786310892 0xfe21b8019007d 0xaa401f8663045d) (w 0x18c201fc0c5018e 0xffc26142a98bfe 0x30f62508568886f 0x30fe17280630541))) (q (q (w 0x9fc13c8237181e 0x3106023817c981f 0x184c31a83950fb1 0x1f62621c5b10fe6) (w 0x2ac43f6838b0c2e 0x301c30086310c02 0x183c3f94c439886 0x311e2d28c458fda)) (q (w 0x246c624c63d0bd1 0x312e6238c430fd6 0x1654626c60f0fd9 0x313e13b87f30486) (w 0x31463f186110fe5 0x17ac629c5cf1662 0x310c60387eb189e 0xd443174c4f988e)))) (q (q (q (w 0x314c62ac6010c86 0x310c6238c4b189e 0x11542a547eb8fd6 0x311e25f84049887) (w 0x18ac14384490b6d 0xb4402783b09897 0x313e14a89330d7a 0x1652629c2950b7d)) (q (w 0x1a40d24c578b5a 0x109423a881a98b3 0xf343214c5b953a 0xe441b84c5d8aba) (w 0x2c01b8ba298bf 0x318e22285b698c3 0x1e8a632c3910c69 0x23a2291c51f0a46))) (q (q (w 0x148e29187af0a42 0x319e45e852b0f3d 0x2d8a634c38d07c9 0x3072609c14b1826) (w 0x179c1714c6b869e 0x232a636c4450b66 0x229a291c52318ce 0xdc2633c79d0a42)) (q (w 0x10fc54d4c6f869e 0x14843d44a9b8a22 0x148447347a991c6 0xf1c1ef4c718f5a) (w 0x18c16f4c73860a 0xdc4082833a98eb 0x175c3214c7786ea 0xf141e08c0698f3))))) (q (q (q (q (w 0x2ed60588bb498f7 0x301a63acc7505c9 0xb9263ec31f0632 0x2eca63fc28304fa) (w 0x31b424a4c81829a 0x118448e4be597ca 0x18d42914c8387f2 0x1c1274c858a32)) (q (w 0x1cb439786a10d32 0x1e2b9826f0b46 0x25bc3b581fb0fcd 0xc7c18c8b8092df) (w 0x217c250884e990f 0x322e30184049913 0x323618b831d1701 0x26761dd81f31339))) (q (q (w 0x323e09c813f0ff9 0x3012410c50b1041 0x15ec55b4c058216 0x25be4b78bf0956f) (w 0x1d7a5f8c141191d 0x4fc608475f802a 0x30ae0ab8c2a9823 0x2d9a58bc443162d)) (q (w 0x25cc5ed4b678886 0x13561f584d497b7 0x1172420c4031081 0x2c5da445d87d2) (w 0x30ee5048c3a976b 0x293262ec23f18b9 0x14cc4bb4a4d8016 0x29361038a4c92ef)))) (q (q (q (w 0x3c24a9c95317c9 0xaec2eb40f18322 0x323e034846097cb 0xf82570c02d15c1) (w 0xac44a14c918786 0x325631d862e9927 0x98e01b859104c5 0xf7a64bc9990acd)) (q (w 0x2e2264cc3890786 0x31d45c44c9b80d6 0xe241ef4b8985be 0xe341c48c02993b) (w 0x296e0a58a5a993f 0x1fdc21082431619 0xdca651c2591943 0xe244124ca58696))) (q (q (w 0x131c5d54ca7871a 0x32ae13e8c769953 0x32b619d800d04c1 0x32be2bd857d0bd5) (w 0x1452658c63f0bd5 0xb41ba4cb38846 0x30fe61f82de996b 0x30ea65bc19f16c5)) (q (w 0x320c2124cb984b2 0x320e65c8374884b 0x16da65dc1ed0f75 0x90c65ec595161a) (w 0x296e52d8014997f 0x33060a58b1516c5 0x2032661c1a10399 0x15543be4cc5878e)))))) (q (q (q (q (q (w 0x33260a081ca998f 0x168a541c2011505 0x9dc63b4b07960e 0x333627c81249997) (w 0x87a5c9c2011725 0x2eca667cbdd04ae 0x18ba668c14b02a2 0x12944554cd386ae)) (q (w 0x2ea41b84cd58efe 0x336619c837099af 0x336e317834f06e5 0x2eca66ec2591841) (w 0x2ff40098cdf802a 0x1d4a5fec3050616 0x33860078013002a 0x5445944ce391fa))) (q (q (w 0x2c560a58b1499cb 0x2e46678cd113a2 0x334622a854c999f 0x170a673ca130a7d) (w 0x85c0e74ce988aa 0x33b62ae81ba99d7 0x2c72677c4ed0a25 0x11340254b1d88aa)) (q (w 0x33ce2978ac499e3 0xdca67ac0ab01c9 0x541124cf78292 0x33e62bc800f0026) (w 0x4c67dc015043d 0x1e2425288b699fb 0x340634b86c699ff 0x2bbe2d9844515dd)))) (q (q (q (w 0x340e0c581890ca1 0x1782682c12f0ca1 0xc541714d079422 0x17fc27886309a13) (w 0xbe0178cb49a17 0x32d622284430c69 0x32f2686c2f70ed5 0x53c1b94d0f8506)) (q (w 0x344e12c83709a23 0x2ec268ac15706e9 0x5443c84d1782aa 0x543c84d198296) (w 0x1e9400787a50026 0x141628281c49a37 0x54009800f0ea9 0x3c110475591e2))) (q (q (w 0x3c4044d1d802a 0x202645780150026 0x347e38e860f0dd9 0x1dcc249808b10d1) (w 0xb341698295010a 0xccc0c883b29a43 0x21d43e48903052a 0x348435689a70c2e)) (q (w 0x2184307885a9a43 0x22c2690cd211a47 0x25b4042808b0926 0x6441d986c10d62) (w 0x240c4758a230666 0x21d43e4889d0f06 0x348c126824b048e 0x183c46942479a42))))) (q (q (q (q (w 0x91c511c8d90497 0x128c256845c848f 0x152c2b28293099a 0x27844cc83b316ee) (w 0x64435686b3134e 0x22c24988b28acb 0x9342b282d3010a 0x238c48488d50666)) (q (w 0x23fc477887710ba 0x91e12387cb0f0a 0x5de1ad81770245 0x93668f833d001e) (w 0x3b400a833f048d 0x7c28c81d3049a 0x543788cd8848f 0x514108424d801a))) (q (q (w 0x1f0a199cbdd06ea 0x70c4b28565831a 0x23bc4d4868e91df 0x348630788749353) (w 0x2fac4d48d2390f6 0x91401981d10fd6 0xba4548802f0666 0x347c0e983190646)) (q (w 0xba4123824d0346 0x28ec2d285e70a9e 0x16bc20284650aba 0x342c30e8bc70c5e) (w 0x7c54c83230632 0xf7c1f086430c62 0x554108424793b2 0x9365e281750a7e)))) (q (q (q (w 0x4c126833d02ed 0x1574123800b0022 0x18bc31885af0b4a 0x18743218d0b178e) (w 0xf7c191831907c2 0x18ba0bbc9d91532 0x5de1ef81770bca 0x2c9a123c371190d)) (q (w 0x184c123424d8b4a 0x4c0078bfb043e 0x15fc300875f002a 0xf7c18c8a9902ee) (w 0x543098bfa82ef 0xf1c30e8bc7048f 0x2e02199c1770786 0x3c10f833306e2))) (q (q (w 0x2f1c009875f002a 0x5dc1e183c70c3a 0x5dc2d88c948667 0x115446641778666) (w 0x66c2b243339156 0xe443098b808acb 0x4c00a800f0e3a 0xe7c1cd85d10afa)) (q (w 0x185c37649a982ee 0xe7c1c88b8113b3 0x2e0251dc1770736 0xe6c1cf83910c2e) (w 0x28ec00788ed02ee 0x28ee0bb839f0736 0x4c548c61711d9 0xe7c1c88b811476))))))))) (q (q (q (q (q (q (q (q (w 0x5251dc1770736 0xe6c5c08a3b1522 0x9340bb8391073e 0xe7c67c83910596) (w 0x300a51dc1770736 0x28ec4128313195e 0x20960bb839f0736 0x22da51dc28d05bd)) (q (w 0x185c4814a918116 0x184c42d4a9990c2 0x2a6654c8c878c1e 0x3256424829510b9) (w 0xe442f585a51531 0x26a4412831902ee 0x1c743038752904b 0xd540098015001e))) (q (q (w 0x17ac32183190afe 0x25aa3a9c82514c2 0x90c6708389164e 0x26a6593896892d7) (w 0x181c5fd4b278486 0x2c9c1c48ce1802a 0x1554408496b92d6 0x54007874b102a)) (q (w 0x184c4294b278026 0x349630988549a17 0x3c40a4d2791ce 0x25aa694c013002a) (w 0x34ae2be827f0626 0xe3413c859512d1 0x218a4b4c24312d6 0x2182431c9110c26)))) (q (q (q (w 0x218e43186070c1a 0x23a24b5c6070f59 0x34be4738d2d8c0e 0x15f44b48c9f10c5) (w 0x6440cd87b092d3 0x2174613884e993f 0x174469589689a63 0x32c23a9c8250ea6)) (q (w 0x7843bf43d987b2 0x181c46d496983ba 0x2592699c8d91a57 0x1e2a69ac2d112b2) (w 0x34d4043878119c2 0x209463e89691a66 0xa5468d832305d2 0x1e0618c88010eaa))) (q (q (w 0xff40458013002d 0x165432384c31012 0x52c0a8836d02aa 0x2140e681cf191e) (w 0x237c694496988f2 0x158c4e182d098fb 0x12642a7852b12d2 0xa543c08ce318fa)) (q (w 0x329c3aa88011a36 0x90c412838f0712 0xc8c1ed82e914c2 0x17a42f583190626) (w 0xf6e1ec87530c7a 0x4c00a800f0dd9 0xf6c4d4456391da 0x18f453085eb0626))))) (q (q (q (q (w 0x90c41283d90ea6 0xf6465883de87b3 0x1d4e00a8bfa87b7 0x1e06168899f0911) (w 0x34d2400c8251a5d 0x18444534969810e 0x5440aa8647116e 0x113c22a859506ea)) (q (w 0xb342a58085048a 0x1b0c358871712da 0x1aca4cfc2950d82 0x74c64282cd192e) (w 0xf840a08155048a 0xcc41da837306e2 0xa544cf83b30762 0x1f4430387ce933f))) (q (q (w 0x267e4cf85551387 0x26a44cf81911385 0x2424303890a933f 0xba41218825133e) (w 0xc4c400801f063e 0xc7e1ec8a8307b6 0x21ec1ecc60710f9 0x34cc412831f133f)) (q (w 0x7944b4431f904a 0x1e243f989a9852a 0x26a43fa49c39212 0x270c303890b0f16) (w 0x34cc4cf832305d2 0xc4c400801f063e 0x17ba18fc82507b6 0x1445d643db8976)))) (q (q (q (w 0xf8a028c2d3059a 0xbd41ea4801840e 0xdf40ef83d2933f 0x161c13785a29353) (w 0x2dc62d68b7094c3 0x27e25fdc0971155 0x21c4fb4c8f812e 0x22c3bf4ca785e6)) (q (w 0x33863da84049963 0x34a630986191191 0x34de2bf857b0c59 0x245e51a8917111d) (w 0x39c0718281064d 0x1e9c0ef87ec8503 0x34ee18883e29a73 0x290a69ec31707c5))) (q (q (w 0x26942a54a43847a 0x34fe2a781b8934b 0x26746a0c5551175 0x350e24c81b90f82) (w 0x153c4ce855d0f81 0x21c0e14d459182 0x25a26a4c19b1a8f 0xe145754d4b852a)) (q (w 0x7340d089969a9b 0xc1c186880c9a9f 0x354e1398b069aa3 0x343e4c582591a1d) (w 0xb34168801d049d 0x176c21a856a9aab 0x31fc65e45db8956 0x67c4e04c7f8b2a)))))) (q (q (q (q (q (w 0x19343508d549383 0x356605287649aaf 0xb8a2e5c4710b95 0x68450f4d5b8162) (w 0x35760cb8644943f 0x315a6afc5a50c5d 0xc244064c5784a6 0xc0c5f64d61861e)) (q (w 0x4e40cf81c89ac7 0xf041cc8a668393 0x359604986448733 0x359e1e583cd1019) (w 0x2dda6b4c71309a1 0x17444064b778aaa 0xf4c1af83ae9ad7 0x35ae6078d6a86bf))) (q (q (w 0x325e3618555192d 0x10126b6c4991575 0x11fe2f68a0b08fe 0xf820c9c1931ab9) (w 0x17fc5184d5d8736 0x33161e18cc49adf 0x193a6b8c2e905a5 0x168a6b9c091011a)) (q (w 0xac42ef85dd0862 0x34a44284d75855a 0x11fe278847e90a3 0x20326bbc95905a1) (w 0x1a6a6bcc38b072a 0x4bc1574d7b87ee 0x1a64386852c9afb 0x17bc2e98b2e8e1b)))) (q (q (q (w 0x12f46234b2f8bda 0xeb2623cb2f097b 0x16744c54d7f852a 0x31d461c8ba89b03) (w 0x30e612c8bb106e2 0x1af4532895f075d 0x66c1ea86cf1242 0x232c30388c892bf)) (q (w 0x26646a085689197 0x1f041dd83d30daa 0x2bec313849918ba 0x35846b585eb0bda) (w 0x21ac1bc838b1af2 0x28144f44d4190a2 0x21444638d61168a 0x358650288c293d3))) (q (q (w 0x232c6a089e91872 0x220c45e8851118e 0x303c12c8cbe93d3 0x27a42ec891f10a2) (w 0x90c6874c0f906a 0x247c42885d91872 0x247e41a89e9181e 0x90c5088d810bc1)) (q (w 0xf5c3bd86d3095e 0x303e42882e91aa2 0x1dec18184af1a89 0x189c60686430156) (w 0x90c4c58b0d17a6 0xb9416f8b89056e 0x35e46b08259181e 0x214443583790716))))) (q (q (q (q (w 0x16cc2248630981f 0xcb265fcb450c02 0x246c6a14d0f8a32 0x19c02e875701be) (w 0x18c45d480ab13da 0xd2c01a8421065e 0x2c342cd823d0c02 0xba41218c77155a)) (q (w 0x9645d88c3906e2 0x176448f8c0f1ac2 0x21ac460883513d2 0x20d644188bd10a2) (w 0x2c7a143c2871555 0x10c39e828b0dae 0x297c210856d18a6 0xf6c2ca85990b8a))) (q (q (w 0x16a412a85eb0bde 0x169c25f85ee8087 0xb341228c208517 0xa541ea86cf1266) (w 0x1744021880c8adb 0xba417989870ef6 0x16945a2886b0ada 0x3172021c8c510a2)) (q (w 0x2aec57c8aaf1ade 0x2ab42c9880d0ba2 0x10c1dd87c10486 0x23046b085a5168a) (w 0x116a021c85110d6 0x171c25087c10322 0x17742f08d670b86 0x1a742ce85ad0bea)))) (q (q (q (w 0x1bcc6b085810ada 0x7407a864f0c96 0x284416683b1075a 0x24cc35e8735189e) (w 0xf5451386cf0da6 0xd744058897076a 0xa5417a88510c3a 0x2d9248fc86b118a)) (q (w 0xf5436789330d7a 0x21ac462829505ea 0x229a4f4c8511af2 0x11ec23b80850926) (w 0x17142eb874916be 0x18c42ae85190c86 0x2d14300859d0b56 0x1f041218aad101a))) (q (q (w 0x23046bc89e90776 0x247c6b088c5052a 0x22f44288043118e 0x66c22d49e990d6) (w 0x1bcc2fa80990b86 0x193c325869d0cd6 0x3d42e384a1095e 0xeb42ee85e1003a)) (q (w 0x313c50882cd0762 0x167449986bd0e6a 0x289c2b686cf0da6 0x160414a82f507aa) (w 0x117c5cb899688b7 0x1dec24c84830412 0x29442b5855d0106 0x10f459b853f080a))))))) (q (q (q (q (q (q (w 0x18bc31a85ff0a32 0x266436783d706f2 0x97416686b31266 0x23042ca8593048a) (w 0x231c17a8851117a 0x34d43f1456d8086 0x1dec24a80850152 0x126425084af114e)) (q (w 0xb3449987470bc2 0x31dc45d82450b22 0x16742d58c5d0c4e 0xbd442888bd0ada) (w 0x21ac11e8043118e 0x17742ed8d528adb 0x2664367874707ae 0x31da2edc6b31266))) (q (q (w 0x16742ee874f165a 0x176c16682450b2a 0x1f04121856d0b8a 0xa9422d83bb076e) (w 0x35842c089e9047a 0xbd44628295123e 0x232c30e8043118e 0x202c45f8897106a)) (q (w 0x22f4428835d10d6 0x1844cb40439106 0x32dc4ca81cf1822 0x18d222dc14106ba) (w 0x14ee1cb85ab0a76 0x1f043cf845b0ef5 0x7cc0fc81fb0fc6 0x214402181d303ce)))) (q (q (q (w 0xdc2021c883117a 0x259222dc34b06a2 0x1154519456d812e 0x192e1288c768bb7) (w 0x19ae14a8be10b29 0xec22c1c5830bb9 0x1bce14a896d145a 0xe344068cc51a79)) (q (w 0x20d642880430712 0xf841f2831d1989 0x244241ac043106a 0x15aa45fc60b0c22) (w 0x16a41ed491f9276 0x7144ac82d4932b 0x28b625486e493d3 0x29f42b385031519))) (q (q (w 0x13f427f8ac68a07 0x34041df44fd8a06 0x28ce02e81ba8a07 0x101252fc0871245) (w 0xaf44c34a8d88ca 0xbcc52f4aab858a 0x216c2d2885e94bf 0x1de4250878690b7)) (q (w 0x63c52c4ac7982a 0x2be62d6859894b3 0x12ec2d883210bdd 0x2d961c0822e963f) (w 0xb925f0c0970389 0x3472607c30d04a2 0xe743184c158026 0xe8c0c04c218c02))))) (q (q (q (q (w 0x17442f64c4f808a 0xc6c190875e9a03 0x29662aa8a589a3b 0x1ca23a9c8f90ea5) (w 0x2a7a5e4c2451792 0x87c1b84a9f85ea 0x220404587749a83 0x2a7c3928c3c9a87)) (q (w 0x25c22a87d48e4b 0x354617a8bf69a8b 0x3f607e84f9024d 0x49e25088391879) (w 0x235a27cc4790985 0x25526a9c7cd031e 0x35a26b0cc3d1336 0x241c04b81c30aaa))) (q (q (w 0x1f343f88d5311ae 0x15642ab86e49aa7 0x35a630887ce9acf 0x35ae45481910f7d) (w 0xdd26bcc25518ed 0xf5c1228d8186f2 0x169431a4d8385a6 0x1f3c0c784fc9b0b)) (q (w 0x15543e744fd91b2 0x97401c4d8791b2 0xe60208145014a 0x261a6c4c07d0371) (w 0x322c3184d8b8576 0x36360cd88489917 0x6126c4c3cd1b11 0x2e5c62c41858a72)))) (q (q (q (w 0xbcc6a54c598906 0x35061118d409b1f 0x323a517ca2f1215 0x19721b0c36106c6) (w 0x22da32ec6cf06ce 0xe4c5a94d918c0e 0x19e633c813696a7 0x24844d386cf06bd)) (q (w 0xc844ca435f8d16 0x364e19f8b0e932b 0x1da262ccc590371 0x232a6cac1f303f6) (w 0x115c2a448cb917e 0x1d1c5bc44578a96 0x3c00a874a8a93 0x1844481454b8026))) (q (q (w 0x1f023a5ca051186 0x18243f648c39ad2 0x6845294b798fea 0x3c00a874494a7) (w 0x261c3a54d698026 0x36660ed87ba9b2f 0x1eea55ac2951569 0x173c55d4d9b8aaa)) (q (w 0x367e33b89be9b3b 0x3052268c55509a1 0x91c5c04da1856a 0x368e30987d8848f) (w 0x6340e14da58fe6 0x242a6d4c1db1b4f 0x36a26d5c907104a 0x22cc3f787cb012e)))))) (q (q (q (q (q (w 0x76c4774da990ee 0x22a43f287c3012e 0xa544854dad90da 0x26845ce4daf90fa) (w 0x7943b449a18aaa 0xf0c6714db183b6 0x34343f84db3878e 0x1a4c16981c31a1b)) (q (w 0xa544834db5935a 0x8f41944db790f2 0x83c5904db98472 0x181c4e1887a9643) (w 0x21a404b87da9387 0x36f630788fe9b77 0x29c26dfc4a11341 0x4ec10f4dc183b6))) (q (q (w 0x37166a5878a9b87 0x1e626e3c31907bd 0x1e3a6e4c1e703c2 0x1e3a6e5c1e703f2) (w 0x1e743d087970ada 0x2584043893a9b9b 0x1484308890d0f12 0x4c00788109277)) (q (w 0x29643e84dcf802a 0x76c3c64dd191b6 0x7b43d84dd383c2 0x8426eacdd30f1e) (w 0x375e1f083df0646 0x29b26b4c8f51ad1 0x1e5c04b84a1031a 0x37663c687ab0f3a)))) (q (q (q (w 0x376e3ce852b1171 0x1a4c6d684551b51 0x12845f7856b0e52 0x25c6df4d539aa6) (w 0x36b604b8d529b53 0x21f26dfc8d11b9d 0x37342b68dcf8a56 0x2daa6e6cc1b1bb6)) (q (w 0xc5c4004ddd8716 0x1e7c0fb877a9003 0x346c0f6854a9bbf 0x20061e388009bc3) (w 0x3926e7cdcf0f2d 0x83461a4de3858e 0xf40b64c35863a 0x376c25089269bcb))) (q (q (w 0x1e3a6f3c5670ad2 0x1f326f4c1e503ee 0x1f1a6f5c7ab03da 0x37866f08d1b03da) (w 0x93a6f6c45b18ed 0x13dc0924def84d2 0x14fa27bc1b30372 0x2f1c3af4df18c06)) (q (w 0x2fac563891e9be7 0x29be1e48a6e9beb 0x236449d8a591186 0x13ec0f0839102ee) (w 0x232c30881330a42 0xdc5d5413389f6 0x2fca49dc3750a2e 0x2fce0e281c1012e))))) (q (q (q (q (w 0x2b1431785330b65 0xafc0dd4df78722 0xf7a6fcc3c507be 0xb0e18b80e50586) (w 0x164a6fccdf90421 0x166a6fdc5110c4a 0x25e26fec36d0a1e 0x150420285150b22)) (q (w 0x37fe11f8af30632 0x201433a84770bd9 0x380e25d83231c03 0x6ea702c7210a29) (w 0x207203cc3c500f2 0x112c28a481d841a 0x1dca703c04b050a 0x704043877d0336))) (q (q (w 0xffc2a04e09838a 0x8441e08c9c9c17 0xca611e8ad70652 0x383630386091205) (w 0x1e2a707c60f1221 0x384e3c48e118c0e 0x385645b84a30f11 0x29dc28a84e91461)) (q (w 0x160453a84191796 0x21e44b288d694ef 0x1d7c26082c29c2f 0x25f42a0840307fe) (w 0x2fc28b85130056 0xdcc19d8011021a 0x25f604b8bee8587 0x381620c8bcb1c09)))) (q (q (q (w 0x2f2c3908b19128d 0x272a390c5810832 0x38124a3cb2904ba 0xdc5e24e058b02) (w 0x35e270cc76d1652 0x1db42894d798472 0x383c4824e1b978a 0x128448f49059c1a)) (q (w 0x231c453891f812e 0x38761c68d789c1f 0x243470fc607121d 0x388e6c888b89c43) (w 0x22da712c60f1201 0x2bc2713c8b10c1e 0x13b45784e298b22 0x1452715c419127a))) (q (q (w 0x36f44844e2d8832 0x371e1e38dc69c5f 0x29bc17489690f15 0x28bc46d8dd107be) (w 0x25a61658db310fa 0x29bc17489c31a65 0x270e4128dd707be 0x33ee009800f19f5)) (q (w 0x25a44e183c318ee 0x15ec70e88251b8e 0xa645354969863e 0x66c2e883190533) (w 0x209443e8ce311b6 0x11540cd87d49387 0x388c48488d9012e 0x3746303887b0c0e)))))))) (q (q (q (q (q (q (q (w 0x3744718cbc11195 0xdb42cd84071386 0x209409489690712 0x190a4b4ce1d0486) (w 0xd3c6eb85e50aba 0xdcc3af83c3193a 0xc7c2d3857b1b8e 0x1e2c25d88b89387)) (q (w 0x1ca43498d490ada 0xc642f684990ad6 0x21f467188db0ba2 0x13a46ff4e33904a) (w 0x166c28a85170ea6 0x374420388cb0c0e 0x380c53b4dd18486 0x37444658a779782))) (q (q (w 0x25a44e183891c66 0x90c41282cb1c3a 0x190c2f2831e92d3 0x270e1e18c9d069e) (w 0x78441289691209 0xba46e2496982c2 0x20946eb83df14de 0x101c37c8c249b8b)) (q (w 0x144449e8e230d1e 0x14460948dfd14ca 0x14546ed84071a89 0x17b424c851114ee) (w 0xe2467185d10632 0x36cc60d819b1b8a 0x148c28c82cb1c3a 0x241412188251216)))) (q (q (q (w 0x25a429588251b9e 0x1efa18cc1e102c2 0x255c25088a914b2 0x25a622a897c8a23) (w 0x25c6dd819b1151 0x2c9a53bc1c50382 0xb42593c3c9078e 0x26b435282d51bde)) (q (w 0x15ac22c87290c9e 0xa5404b84a112fa 0x2314453812b025e 0x225c4638e0f10d6) (w 0x36d222cc1e11016 0x1e4405c729030e 0x2b1c1088beb0ad6 0x236c6d487d080f3))) (q (q (w 0x1502453c8b9121e 0x25f62898517087a 0x338e1ef83c90421 0xdc4550827707bd) (w 0x36a62508e229a8b 0x1c7c2b385110ad5 0x37d45378bf31242 0x15aa5f9c1290a23)) (q (w 0x3884490871f1b52 0x2fcc1c88da994ee 0x2fce094831903c2 0x1f046a58a6f0ef5) (w 0x22ec5928a5905d2 0x36d643588c5198a 0x371626d88210551 0xca41ad8a6f0245))))) (q (q (q (q (w 0x10644a64dd18786 0x2c9459385669baf 0x27e449082e90e3e 0x37446eb8085038a) (w 0x371449e8dfb0a5e 0x53c5e0824506de 0x4a45048db50832 0x2c9e6bc82430596)) (q (w 0x90c59387211195 0xe341b68cbc964f 0x2fcc1218b270722 0xc6409981e102c2) (w 0x31ac67984da964f 0xc5c1084bf3821a 0x3fc5928a9313f6 0xcec3af863b0212))) (q (q (w 0x2cc42c88b450c5e 0x35e45f985130a2e 0x33ce504837506e6 0x4cc0b0835d08b2) (w 0x36d659383190b02 0xf0c2eb84eb0c85 0xcec5eb84db047a 0x31e22ebc10d18d6)) (q (w 0x2b5a63cc23d0786 0x1d7c16181091bf2 0x13d42788c790676 0x25f420183ff09e6) (w 0x9741b98d790a26 0xdcc6da85d706ea 0x116459381610596 0xd7409983190b02)))) (q (q (q (w 0x142462585928587 0x2146a98d9098f3 0x354e40e80e5114e 0xb1c16083e300f2) (w 0x13ac00983c70c86 0x136c260840309de 0x1d5203cc94717ae 0x20246df8d6912d2)) (q (w 0x27ec6d68e228eab 0x135c0858101080a 0x2e7c3aa823f00f2 0x9141c48c791632) (w 0xe4465e825d1c0e 0x6ea03cc38d0486 0x8445f5856b1016 0xb041f18d53158e))) (q (q (w 0x13c42608643058e 0x10f44a783ff09ea 0x1e4289851712fa 0x9747038755078e) (w 0xe241218cbd048a 0x1164161838d0722 0x4cc0f0816106ba 0x1e659385810632)) (q (w 0xa5436082e91451 0x231445d8ab5164a 0x35e4679886b198a 0xdd412283730662) (w 0x116670288ca8587 0x1162260c2430586 0x2c9c03c84c10722 0xc64121813302c2)))))) (q (q (q (q (q (w 0xba46478c6680f3 0x9142c88b2515e2 0xb0c63b863b0252 0x319431886010bfe) (w 0x35f40e142c38a32 0x114c32c86e5038a 0xba44b687810d66 0x242c04b84a107be)) (q (w 0x229441388fb145e 0x249c6e78ddb1b66 0x7840b08d790586 0x14ac29485250596) (w 0x306c58e8dcc8587 0x242c2508ddb012e 0xb0c1c889271bb6 0xb0e29581e102c2))) (q (q (w 0xba418b8d4b0ef5 0x231445d880d164a 0x1804715863b10d6 0x148a22ccd790c62) (w 0x90c22c84c18e42 0xe4426044598a32 0x90c03c82c308b2 0xc6409981e102c2)) (q (w 0xdcc5f9893a80f3 0x24ea099c5110252 0x36a409483730bae 0xe4448241338266) (w 0x4ce3a581330587 0x984550800d0675 0x18c43008c7704fa 0x24141c8827d98ca)))) (q (q (q (w 0x58416581330a32 0x4ce03c831903c2 0x2a846fb86010675 0x9dc31d8b2488b3) (w 0x144663b8c3b0983 0x11660a784590472 0x1f3c291cc971afd 0x234a2ebc87b11b2)) (q (w 0x183c43a87c90a46 0xed41e48e2f0bae 0x29041308277164a 0xdd41988c3b18d6) (w 0x7843a5845906e6 0x308c43644598596 0x116622c89048a47 0x116428c827d1209))) (q (q (w 0x33bc30244598596 0xb0c22c45d7929e 0x1e618c80790266 0x8345498c3518f5) (w 0x4ce6ea8de90ed6 0xca44b08bc918ed 0x5841658d0d0ed6 0x17dc39342c38fe2)) (q (w 0x327c2aa8a7d0ace 0x1f941618a6f0f62 0x1fbc14a81770266 0x35e403c87f30fb6) (w 0x31da099c39102c2 0x18042ff81779c52 0x148463286310fc6 0xe4403c81330a32))))) (q (q (q (q (w 0xb0e2aa87e48267 0x4ce03c81331889 0xc663fa86070fe5 0x317a03cc0790266) (w 0x1d7c0078015043e 0x4ce1cc83c50026 0xca601a850d149d 0x21c52882f71389)) (q (w 0x116630884fc8733 0x13f63dc818f10d9 0xf7a302c5a518c9 0x3524174868b0caa) (w 0x66c14a81e51a96 0x1dec45d886b0cab 0xd5c5924727918a 0xdc13047559b72))) (q (q (w 0x2a846568c769017 0x22ee29b8b3e901b 0x1e4493c96b0f5d 0x15246324969904a) (w 0xe6416985191266 0x12bc0438c77048a 0x152630387ae8733 0x1d9c6dc87ad0732)) (q (w 0xf7c53781d305d2 0x1eac3c782cb07c2 0x1e41e48add12d2 0x1ebe1c889268733) (w 0x1e41e48add0732 0x14bc6eb8dd88733 0x346c3008ac50a32 0xf7c10880d1062e)))) (q (q (q (w 0x1e3c6e987a507c2 0x18443cf89690732 0x1eb430787a71af2 0xf0c68d492780f2) (w 0x1e9c6bc8927078e 0x152403c87ad0c1e 0x1e43d780790f5a 0x152617b8b3280f3)) (q (w 0x152e1e1831d0a95 0x21f43c5865511b5 0x17644128b211b56 0x155446c4655871e) (w 0x116622c86110f5f 0x1164393820f1069 0x381445344599186 0xe3c22c81491176))) (q (q (w 0x1f0a22cc6550486 0x1e232aca7114ca 0x9f222cc39908b2 0xe3c482874b0a6e) (w 0xb2c03c845904fb 0x25c4c48e2288b3 0x1b0435882d5010a 0xdd419882450766)) (q (w 0x52467b8295031a 0x23e443d89090f9e 0xe6430e86071196 0x383422c8079071e) (w 0xf1c2a5445988b2 0x36c41f083e50f8e 0xe6422c81d303b6 0x31421ccc079071e))))))) (q (q (q (q (q (q (w 0xe6403c838f1176 0x1e413e83990632 0xa0c2ca40798596 0x2604168427d84aa) (w 0x116630887e28733 0x152e3d58521118d 0x26e2360c7a91189 0x148443547278342)) (q (w 0x9745ee47a98f2e 0x54456a47c79a82 0x2840aa81ce90d7 0x249e0578988914f) (w 0x18405e883f1395 0x341308c1292d3 0x39c223804a92d7 0x42c61740e181c2))) (q (q (w 0x144c5958947107a 0x25a40e7444782aa 0x73a4c0c1550396 0x25ae0aa896b17a2) (w 0x22e24dcc14b0465 0x1e22514c78b0116 0xa246784a419522 0x3f61ac80fc8513)) (q (w 0x346248bc2cb122d 0x7f40e44a4f8282 0x287e0ff8a1e8393 0x3292537c38b19b5) (w 0x15cc5834a9186a2 0x172e2ba85ca960f 0x329a52fc1e314bd 0x5444dc4b1d83c6)))) (q (q (q (w 0x2c861158d749373 0x311a593c23f165d 0x86c01f4b2f847e 0x264e1028992807f) (w 0x2cba23fccaf08fd 0x76c52c4b2f8636 0x26860ed89a094b3 0x10da59fc4a30911)) (q (w 0x52c110443787f6 0x4c3e34b9f82a2 0x2b840188ba69793 0x1df42aa876895c3) (w 0x2fce15d8c1497bb 0xbfa611c4af198d 0x25d43b942ff8322 0x35e42884c4790f2))) (q (q (w 0x144641283910472 0xb3a5e4ca5b1791 0x21a404584890b76 0x18d42ff853f0f6a) (w 0x16744d689dd0c5e 0x12bc2a487290e3e 0x21e43b98c4714a2 0x184446242cf90ee)) (q (w 0xb3416982951482 0x2b1c2b58729135a 0x1254506849690ef 0x18d42ff853e918b) (w 0x308c4ab4a0d8c5e 0x1acc4cc85670ad6 0x1644462808505a6 0x230c43b87b5141a))))) (q (q (q (q (w 0x8141038a83059e 0x31dc12288250486 0x2f241e383df05d2 0x28241658511101a) (w 0xb3e465839100f2 0x12bc3c486110ef5 0xb3449987470bc2 0x32142ce86c1052a)) (q (w 0xba416787a90a96 0x9145e483c707be 0xe445048c77101a 0x14444128205040e) (w 0xb3e16580791196 0x14461e18db91939 0x1e41658207059e 0x2032167c8cb104a))) (q (q (w 0xf1c63b82771792 0x282454983e50786 0x74c16746c18722 0x1e416588cb0d82) (w 0xc7618e8c68859f 0x30c2360c3891921 0x44084810d14ea 0x22c71147a98676)) (q (w 0x16744d687d705a6 0xbdc52885490e52 0xddc1228e211c26 0x5544828b2b0f52) (w 0x90c103851103a6 0x21de1658079059e 0x15545bb89a31bcd 0x131c70c84191836)))) (q (q (q (w 0x30646e785150a26 0x74c0aa88770a32 0x1e416782050402 0xe3465548778596) (w 0x24ea2dac5b50472 0xc7a461c373183a 0x196c1d745b58b6a 0x5542da8876941b)) (q (w 0x111a2dac2cf00f2 0x5544938a75182e 0x2f5c2b085149833 0x296c5e489c30ade) (w 0x5541b98dc706ea 0x15ec70e82050402 0x305c28b4561863e 0x1ea41bb856f0a2a))) (q (q (w 0x2cac5e785610712 0xb2c43b85b5063e 0x81410382cf02aa 0x1304406438980f2) (w 0xcec00687a91876 0x5541c8837506e6 0xe2410388250a22 0xe2603c82cf0596)) (q (w 0x25ac5e8838d1981 0x52260c155039e 0xc741c7897d0806 0x25a4660810b1002) (w 0x1b042608b2b128e 0x5540e581cf00c2 0x330401789ca8807 0x5540e581cf00c2)))))) (q (q (q (q (q (w 0x13041c884028983 0xb2c03c82cf0712 0xb3e66087c680f3 0x1da21c4c1510d89) (w 0x75c5ce440383ba 0x1e2446c87cf010e 0x29cc3c745618fe6 0x16d66bc87528adf)) (q (w 0x7562b781d50805 0x26c2201c2591979 0x101c56743c5878a 0x16842cf89428f53) (w 0xb8c14683b08f8f 0x192e11c864a9003 0x32dc0e581a11395 0x2b6243bcb2b02aa))) (q (q (w 0xc12749438a32 0x87433986b70d46 0x15c42ba8c528007 0xab41a082690006) (w 0x25b455a83b105aa 0x269c39b86b1052a 0xe0cd868b0d1e 0x2a8210ec38d0c95)) (q (w 0x7a43b5426993e2 0x7560ea856f0f62 0x243c463851f11c9 0x30f44d18c4283d3) (w 0x34ba156c1910aaa 0x15b21a0c01f00f2 0x34f2001c0970006 0x874201438d878e)))) (q (q (q (w 0x24141a0856f8486 0x43421b897c8ae3 0x123c210814f06ee 0xc4119838f01a6) (w 0xb9463b89eb1a02 0x3264601859b18ea 0x169c1a0831304b2 0xc7c70e82430af6)) (q (w 0x382069c9050ae2 0x1f72070c2e30572 0x84a189cdc91b96 0xd0607480e500e6) (w 0xb52210c1f70ee9 0x2d8a2b8c2cd1aa2 0x434594457583fe 0x128461245a786ee))) (q (q (w 0x1ade05382168d47 0x2552492c92507a9 0x2d742f049478dae 0x1ca4310894692d3) (w 0x188617a856b12d2 0x188c2f0865712a9 0x1e6232bc2f50c3e 0xf2c00a49478842)) (q (w 0x11c2ae8d89036e 0x10a4b5c11b008a 0x147e28c851f0a26 0x1e324becd990fb9) (w 0x22124d8c1a10282 0x79c3d849c39b36 0x1f824bec97d03e6 0x1fb24f5c88103ce))))) (q (q (q (q (w 0x147a4f8c88b03ce 0x79c3754a5b8b4e 0x196c40046eb9006 0xee41db87c69003) (w 0x25ca3e3c3d50bc2 0x28443e34a73815a 0x1f1e49086cf0d1e 0x32ca567c1fd1991)) (q (w 0x2b6626d83fb09d2 0x2d7614685c50b81 0x34224e6c06b1399 0x2b645d54bc9813a) (w 0x2a9e0868aa695b3 0x12425ebc76d1789 0xf2c3214c179462 0x1a403086469837))) (q (q (w 0x7ec0fc8766983b 0x1eec0f887749847 0x25141d74c319b2a 0x1b0e36a86c307a6) (w 0x2de12b80b71455 0x2eca4a2c00d15c1 0x26bc0094ae18172 0x4940dd49af97fa)) (q (w 0xddc0a083a6824b 0x8c410f82231a82 0x4244b94231846a 0x15ec2be85e8988f) (w 0x255417a89aa98a3 0x2e8c1128bc09357 0x35e2112c419107a 0x229c4c04c53850e)))) (q (q (q (w 0x28ee1748a3a9303 0x20122dcc5b90599 0x2b5223ac67508ea 0x30140e54ad582a6) (w 0x1e1c0fa87aa980b 0x1dc46b1885e98cf 0x169459b4c69909e 0x31ee230849698f3)) (q (w 0xc0c642c37d15b5 0xc401685149923 0x78c0ec87688063 0x1c445768c248ed3) (w 0x22aa576c45513ba 0x79c44649eb93d6 0x79c4424c9791c6 0x2ace5768ab2993b))) (q (q (w 0x22ac44081fb0ef1 0x329638b86c295db 0x1fba64ecc9d0fc9 0xf046ae4c97992e) (w 0x2ede5db88848783 0x2e4a561c3031585 0x7d43bf4ca78736 0x310a611cc230f46)) (q (w 0x32744664cab8e26 0x1d8e23c8762993b 0x1e0a5a7c5b1169d 0xe5c67b4cad8606) (w 0x292669b8a489967 0x32f60f38aa31571 0x235a453ccb7114d 0x2ae2662c8a90942)))))))))) (q (q (q (q (q (w 0x258a53dc1e714f6 0x7643f34417882e 0x258e4be88870f8a 0x5f24bec3150515) (w 0x221a55cc11b027a 0x34ea4a3cc23128e 0x26643614cc7841a 0x256e4ad888e99b7)) (q (w 0x70a051c25b0145 0x287c3c84cab9956 0x2be61298af899df 0x96e20f825b0b35) (w 0x33c60fc837d1ac1 0x224679c30313ed 0x340633f86d099ef 0x34363d881ef0ed5))) (q (q (w 0x346647481e70fe9 0x346e42a81e70fb1 0x1ade0e586b703a1 0x144a3b4c7691a19) (w 0x184c4884c05980a 0x53c1104d0d8c1a 0x2872615c3771856 0x2ec41bb83790662)) (q (w 0x13444734d3b84b2 0x17b2268c8d9116e 0x2434684831516ba 0x15542b48c3d0932) (w 0x1e2400f88e708aa 0x2e7455f8085012e 0x1c4434987390e3e 0x76426887190e2a)))) (q (q (q (w 0x134645b88d9031e 0x1d4a38ac8251219 0xe6c416473984fe 0x27d40c886f2905b) (w 0x2f8a379c7cf10f6 0x2a7662d8a9d0016 0x2b14550834f1019 0x300a302c3910c0a)) (q (w 0x2172550c39f0736 0x2240e24b5d88aa 0x177c1588b06973b 0x21c0e24be38bc2) (w 0x2c4c0c788d898b7 0x5646ac84991a7b 0x3694098883d0a2a 0x2a6469484190f5a))) (q (q (w 0x296446c483d86ba 0x3694098883d0a32 0x34f241ec7ad06ba 0x4c441e88b70942) (w 0x239c6d287cf0f5a 0xd74103820d041e 0x16ec484483d83a6 0x352e16885df1a7b)) (q (w 0x25126a8cb310449 0xcc3fb4945805a 0x2a6469484190836 0x4c46794d5386ba) (w 0x2e3c0558da50f12 0xdf4486824304be 0x1eb45a1808503f2 0x2cc44738dd71296))))) (q (q (q (w 0x343447c852f0a6e 0xd7454c8d290832 0xba41714cf39aa6 0x2b6c1bc86309ab3) (w 0x97c032806b1ab2 0x243412187d70b3a 0x12646868e2b1562 0xffc6a982251036)) (q (w 0x34a420c8cf315e2 0x1f3a6acc35d1532 0x35640e981d9036a 0x354c112805f00d2) (w 0x34344bb88f9148e 0x24f420c8af109de 0x34a41ae8a9919e6 0x74c1748c8480bf))) (q (w 0x50c4a082e30f5a 0x206c24c805f0fe6 0x38ac1ff8ab1121a 0x1ac28a8d0d15e2) (w 0x106412f806900ca 0x89412187d70b3a 0xd7454c8d5319e6 0x5f9a52)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,18943669410329915909079727572120764447),(3,297137347494770285183347638311),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(15,1425454),(20,109962371203209),(21,109412682498185),(23,101167351849095),(24,118761685377159),(28,8523328107792261324935),(31,24846642993039092099235815724867576661325478240270),(33,14362869846),(40,3367548648892260790728930442054176270729756678),(47,932356730946854967),(60,106115153797167),(80,7932924197847889485967),(81,1040428282691068039),(91,932345739924816007),(105,16644579511),(112,3570137421548684402711922130141318),(120,58654213782778251633642296189116481565),(124,127242468005662085500534803),(126,134700644655253),(139,212523165492200682788326650029407069528578917757329434),(142,73751411801025943633633427),(146,4462655056206179551408873255616652),(147,34155991763780352463994912),(153,616563055457131904160771580057),(174,963870386017198219),(179,6715331001493094449206),(187,576949881743031783260824199348),(189,7121267458605139001480),(194,616563055862937743138854437000),(201,117570471193471488694116358),(215,819717260024864822),(228,716158662683549838),(234,711654513233231905),(244,1117024663345430617),(270,106115154436265),(271,91819019944070),(272,94018043199622),(273,98416089710726),(274,8523368657784717525126),(279,14905419600110310195234),(280,74960485190077466081837190),(281,95117554827398),(282,99515601338502),(289,227),(291,1026920782679605416),(293,15435980890),(294,75264524642109965081100456),(295,10847144912192706764806),(301,1040455773166362759),(303,8523413684433464967302),(304,1035923583082487942),(305,128106460790951),(306,1035927981531652230),(308,8486331036855090684078),(312,1445681871819456526),(318,1040455771018895529),(320,4868293345967603203088656224075916),(322,109413823348873),(323,1040455771153162409),(324,128103306305670),(325,1085494517279621265),(332,4888645075374910399389384761884694),(334,95669055742090),(335,11678351531),(336,11544125578),(337,11678343306),(340,136903694917816),(342,279806791223248854758038175773),(343,123615100291544634567647238),(353,711622073679855645),(359,8523224525001301680266),(380,16617053857906804223007045228454756369),(383,29319808829438023770046493),(393,864778000075071521),(396,16644292638),(398,869295344739156113),(399,16175136961),(404,119310837670039),(405,1080969475564880016),(406,136903694680169),(409,113256879095883),(411,2312358119223893354409706884513798),(413,12081062034),(414,12215279762),(416,4219216619733198953004432920502408),(418,117269494144196338226946082),(431,86742825904327642453377050),(432,23878388113937700028153887),(452,932345738918355079),(454,106114483224721),(460,14508844018487257410519054),(480,1121502422235349149),(482,869290946961080477),(492,16643940410),(493,1085495067438088337),(507,14794739153262386675778),(513,74962256293718160435437736),(517,12027664488512367419398),(518,12027736546106405347334),(519,12027736550504451858438),(522,1121523315238314134),(523,8412683683695116361863),(525,118211392749703),(528,7084198295981418356761),(530,69521130766659259036942470),(539,117112015798416),(544,1121528813870252208),(547,571993588077029083073928626314),(555,57491443542417847953778846112267059206),(556,117658348314654),(557,103916131229862),(558,262473514573395310948597170186),(567,122407096840658888262115334),(570,1040453024387563727),(575,1085489020795486384),(606,1085492868750647441),(608,968375087236645023),(612,2028466291749516060052333485178886),(616,7600572027554089918493),(618,282280555275775397087943393298),(626,29319808829428677921341469),(635,465519862336850895076083253388),(636,995410430440046736),(638,85765799534619),(641,247606446115881701997610811420),(642,10551929462364255281166),(648,8855306450726129352848),(655,7748497284557959864409),(657,10469744698),(668,1121521666105114777),(669,1121523314298642585),(670,136354006221005),(674,75264192600716640590872729),(676,34155991763778151293124625),(677,8855401009271242760281),(685,247616118703174372530829410332),(686,125359158263965),(687,2744641),(688,10552249264674559639599),(689,1035926881885814886),(690,85765866643483),(694,86441553765684210439553055),(695,9150666051477053038767),(696,747778050492341194612722188326),(698,6752224489640446550161),(699,1675405039931916340),(705,13577312604388663779376),(721,13282196222757367775272),(723,116010759012502),(729,1080992019110232232),(730,8523224525002643964018),(731,1117024664621220008),(732,91277921253052160548397094),(741,32947139713123221101887532),(742,1639371844329504812),(747,1117027412192166038),(749,109411771653779054783848495),(766,118211795427475),(770,75264524574537828795793576),(781,14352107383980324208694),(784,299615645240530850851462701088),(802,14351864145614343323654),(803,8486466158039661658246),(804,14499438098204019736582),(805,101167352111273),(806,14315123789751604543522),(807,14942159955973048975366),(808,15089733908562725388294),(809,15089887040847405711394),(810,10552240204141474078742),(811,36574175408367542557073440),(812,3514655),(813,3547451),(814,11843057419692470886414),(817,3318025),(818,3350793),(819,3318029),(820,3350797),(821,747785909949320968928634470447),(822,3318031),(823,3481873),(824,3547409),(825,14499591230488700059682),(826,1040449725382910154),(827,3186967),(828,118477903405421912725274630),(831,3449113),(832,3547417),(834,3416349),(835,3547421),(836,3023135),(840,1121530462063755417),(841,3547423),(842,14647165183078376472610),(843,14794739135668052885538),(844,14499591248083033849922),(845,14757935753601934344246),(846,14905509706191610757174),(847,11806208973589042167833),(848,3186983),(849,100949475383920686996774982),(851,3350823),(852,932332544577454225),(853,7822338331537795268742),(856,3481903),(858,34155991687194967395319822),(859,58034896418086111723847830),(860,101167351906343),(862,3383611),(863,827042477460455760500823244872),(864,106115154485408),(865,1059731987518848873676346228762),(866,932333094467453063),(869,3350845),(870,80273610948675),(875,3547457),(876,3187015),(877,2028448957264014187361744988487686),(878,3252597),(879,14647165200672710262850),(880,3285319),(881,14942313105852063088706),(882,15052993570294320398402),(883,3318087),(885,58034269170230913495998497),(886,1035908187906162790),(888,9187564044322335940742),(889,386271750590910757777290158094),(890,3023183),(892,3481935),(893,3514703),(896,1080959577744744497),(897,3383639),(898,3449175),(902,2434136767347830231678982132613144),(904,3383643),(905,2842911),(906,136902150602864),(907,3514715),(909,1040449725516931207),(910,80273610948722),(912,9150666051479267893455),(914,279807093454708262015361998880),(915,932333094467510411),(917,3383655),(922,3383659),(923,3416427),(924,833264898989719666),(930,1080944184179867760),(932,34156139369243293977493518),(933,1884374),(936,3416435),(937,98967590600818),(938,616568195125877223662843969680),(939,64685206127272410331078795),(940,3579064710499651502097),(941,2842959),(942,824256598411174023),(943,1026919683100868776),(944,11806208973589243494429),(945,132505983885488),(946,1040445877024571527),(948,711654512695713825),(950,1035943925054292115),(951,1121523315305160857),(960,24181431311148993462222862),(968,684627416971264024),(969,14564352146),(980,118761684787223),(983,62678673104925),(985,1508723469435748366),(986,1121523315976560841),(995,26216945751939740300780551935304179265296927047712),(1002,23879015370781403396653070),(1003,1044962122311327951),(1013,1121528809910419486),(1019,15503769766),(1020,8523373161384344993938),(1022,819735405792378934),(1024,130872714015405558066536474),(1025,864771402066083904),(1026,1040449725382910156),(1028,927840490828922958),(1029,1035937327380496551),(1030,8486331036855224877224),(1032,80273610948698),(1034,80273610948704),(1035,8486326530506415587462),(1037,114363102494918),(1038,106114483200145),(1040,14564352151),(1042,16712081601),(1044,127006881423399),(1046,1121515068766822581),(1050,117658482778198),(1051,100067437764751),(1052,1589832797848731696),(1053,972895730972352647),(1054,58336611301082217870753847),(1055,1040449725315375251),(1056,1121528264047395029),(1057,1103507267192979656),(1059,932356736584630410),(1064,14362787926),(1069,9187527987483609186358),(1073,2031798),(1077,824246703410520199),(1083,8523364136589750165661),(1107,7932924198398517813393),(1117,9187518998431128805529),(1119,2031703),(1121,69521167655635563243274390),(1122,8855369510467901980814),(1125,2031830),(1143,10552240204141474078734),(1154,2031846),(1161,783705507583754289),(1162,1639370194860736556),(1163,1080969473349263407),(1164,12322934001327489499206),(1165,125359158403281),(1166,113813011112078),(1167,279803768576604364068803043350),(1168,3383583),(1169,19647258394216945615552526),(1170,19647258394225192691089440),(1171,69823878766430176404488331),(1172,932357836364963985),(1173,1589806406348177440),(1174,1292568830941724704),(1175,52782665293851),(1176,1026940026482163865),(1177,3383599),(1178,12986944725439260139551),(1179,126450682552347),(1180,2892063),(1181,69521167673662056447795350),(1182,1040450275608510671),(1183,8855473062466563088465),(1184,788217906391629963),(1185,118207567044691),(1186,14429577351),(1187,105563317993505),(1188,1121531012692148424),(1189,1026940026280878283),(1190,8412692695292820635790),(1191,136355885293748),(1192,1026937277300465809),(1193,576949579437753854169768378502),(1194,11806425149669892284448),(1195,1080949679992873053),(1196,2482463),(1197,8855301932278463569979),(1198,114363101986887),(1199,3732416480631746550397719739105311),(1200,12987016787981636935697),(1201,105563720744993),(1202,10551947470165694996494),(1203,86441775180659589822799886),(1204,34155991763778153507848224),(1205,564549020739889268130908872841),(1206,11142315338119512449038),(1207,105563720646689),(1208,932354531118497878),(1209,968374535870169230),(1210,34156139337730741036646417),(1211,136903627759817),(1212,132506722082992),(1213,118211527385238),(1214,1085494517279613073),(1215,72846267160992591470190726),(1216,571993284664942018605995933830),(1217,10551974489564368805902),(1218,19647258443765338347929626),(1219,1121528814205984944),(1220,8523422700980246069390),(1221,1044962122311065775),(1222,559606930624056423382736355374),(1223,1121523864993988761),(1224,10219946622982417875010),(1225,968380033428299918),(1226,1085494517682217105),(1227,963850593868234838),(1228,3514721),(1229,2892097),(1230,29319845686888028321480733),(1231,11806425149670160719904),(1232,3579078221848289452046),(1233,2892123),(1234,27808651491857247890653210),(1235,3416379),(1236,11806208974138932191257),(1237,34154552733070276633559054),(1238,3547439),(1239,68915892971990466314748043),(1240,55314223010125689078906904),(1241,106114617548960),(1242,1040432131183337622),(1243,2434136757675242939008448914014232),(1244,824253850236149898),(1245,69823878667341090608521391),(1246,932341891634380959),(1247,14315123807345938333762),(1248,720663362091032723),(1249,864776896872423488),(1250,1589797059895279630),(1251,29319845722916825407553568),(1252,7084265876919165763648),(1253,824241204979908742),(1254,114363102224523),(1255,788217356300238987),(1256,932341340804694166),(1257,16644571200),(1258,14362869824),(1259,1753184),(1260,1035908187906162743),(1261,19647258394225192422604814),(1262,3383631),(1263,2892111),(1264,3416411),(1265,1040449725382910094),(1266,2744607),(1267,24181431293125797785845777),(1268,14206428078128464511811598),(1269,927847086958428193),(1270,1040432130981970062),(1271,62871780463815627174445190),(1272,8486367051903113371681),(1273,1035913683047817277),(1274,85769557909565),(1275,19647110820264355939139598),(1276,14508844000472858901004302),(1277,923333041904107668),(1278,596757225119548087985425981574),(1279,972895731307430035),(1280,69823878608786598065922194),(1281,16443138194),(1282,1753191),(1283,1035914786183626779),(1284,16711983288),(1285,132505715417264),(1286,1950091627960090650),(1287,8855414550312466382990),(1288,3481969),(1289,131955691233424),(1290,11806208971939372072977),(1291,19647110820272602746191886),(1292,968361341596418201),(1293,7084382987553988771984),(1294,19647258443769736931311642),(1295,87421711687819),(1296,2028404384168011861222355525255174),(1297,1884250),(1298,11142315338119445266446),(1299,19647258394225192691040270),(1300,9150512881256066572303),(1301,96218408665226),(1302,1010189298781407367250458460177),(1303,136351119769643),(1304,1085492868750647503),(1305,66497856824778177679360139),(1306,1080943079768596527),(1307,1040449725315760270),(1308,118211594215559),(1309,96218407903275),(1310,936862535503962271),(1311,792729752087675019),(1312,927820695726317583),(1313,1116998273120706712),(1314,864749956622573611),(1316,9187577558973267247304),(1317,69519986919886462005698694),(1318,515043509754858294182025461899),(1319,824246153117777944),(1320,12987016787981636993041),(1321,5866771764703841624203),(1322,136905573990569),(1323,118211594494102),(1324,3579078226246335963158),(1325,58035191597513187718340697),(1326,27808651491856696322809878),(1327,2398346971400487747601),(1328,1621361843598065703),(1329,123616834470152191827386402),(1330,10551947470165694996502),(1331,869298094524833945),(1332,118207567044679),(1333,29319698112917294823981078),(1334,29319698112917294823981070),(1335,1121523862846480534),(1336,10551803340134145040406),(1337,7932924206644854997131),(1338,1040449725517127830),(1339,86445796872598936122286102),(1340,114363102093451),(1341,240188176272918688670088126495),(1342,29319845736440270149648410),(1343,932332544308986001),(1344,29319698112943136233275424),(1345,106115221414045),(1346,13577312604388730871887),(1347,1085494518957400233),(1348,1035925232752582790),(1349,9187577559523492823249),(1350,125358554284109),(1351,118761685926023),(1352,103916131229846),(1353,1121502422705299616),(1354,1508768004824694864),(1355,34156139369260888311283782),(1356,1884342),(1357,8597218685024632193230),(1358,8486497687085747134664),(1359,111225344855148633803726895),(1360,75264044855604722401665196),(1361,1562802403186180128),(1362,824256049930616982),(1363,116010826260627),(1364,1121523315976634537),(1365,1121528813870096557),(1366,1121523315976364201),(1367,8560329705974331457736),(1368,1121530463808970968),(1369,4381532820947998282513641844105248),(1370,94904624852840169098043423),(1371,1080992019110232231),(1372,65289927079803932852248712),(1373,1121528814205984976),(1374,720663361956790411),(1375,10551893412126692425745),(1376,827009236169709322316370542671),(1377,96718234826095206831693841),(1378,1121530462130938039),(1379,1080977169931051089),(1380,1121502422705086617),(1381,69521130771167260804972683),(1382,8486466158589753524424),(1383,824246153520562329),(1384,792729753094414482),(1385,2434149150677748508063339809095720),(1386,968361891486376071),(1387,72542670448848202592682128),(1388,8486470661086043586694),(1389,34155991687204313848217632),(1390,869298094457725081),(1391,544757697290793403921059741836),(1392,7637740263871517638790),(1393,901329760518984575619112189995),(1394,29319845722916825407553565),(1395,15975290227836303171606),(1396,972895731106177177),(1397,11806353092076122865689),(1398,927847086018904097),(1399,8855486620551492485288),(1400,118761685942470),(1401,1085494518957662409),(1402,15571148998),(1403,1121523315976626377),(1404,1121523314097250473),(1405,132506990485680),(1406,1085495067505336465),(1407,972895730301067417),(1408,972895731106373779),(1409,1504253408134668358),(1410,1630361895557636173),(1411,297137347494716228791800496162),(1412,1445708812874612768),(1413,70124486732194071539032209),(1414,127008761258150),(1415,122105197422654854925770786),(1416,1040450275608019079),(1417,29319845686869884500394006),(1418,828762947421692051),(1419,14430118089),(1420,127008090284233),(1421,118761684885527),(1422,2398328957001978265617),(1423,1121528812259319953),(1424,111234457600773039487164461),(1425,1040450275608092807),(1426,1121502422705299632),(1427,9187564032779745624237),(1428,100616455241874),(1429,127005875232903),(1430,1950160347839463456),(1431,1121528812594897041),(1432,1121521666105204940),(1433,34155991763778151360233489),(1434,1040450275608289415),(1435,8560329705974532849870),(1436,1121502421899804825),(1437,1121523865061171353),(1438,14905509701243808317480),(1439,12322861933837510909966),(1440,9187518998982964994201),(1441,9187564043225576104141),(1442,136904768413877),(1443,10883876259756947619846),(1444,7674638247921580048399),(1445,1121515068766740661),(1446,136904768684245),(1447,1121528812863414441),(1448,1121523315305275561),(1449,65288746528717261354746001),(1450,9187577545775973195927),(1451,932353985255563403),(1452,869298093987979421),(1453,9187505488183344824504),(1454,819705165262708790),(1455,34156139369260888915304480),(1456,9187564043226314367183),(1457,824246703410593939),(1458,1000285777286411091199117246489),(1459,14564319433),(1460,9187541526327286505660),(1461,136903694680245),(1462,72846340947973834312122568),(1463,1121528813870399686),(1464,1121523315305357481),(1465,824246703410585742),(1466,932333094467453073),(1467,12765583798204147130397),(1468,136354878177310),(1469,116009685147786),(1470,972895730904776839),(1471,1121515067826962569),(1472,819754099772031030),(1473,1085463729074946190),(1474,932356186829086859),(1475,8486322025257252274310),(1476,130303940485286),(1477,1085463728604979342),(1478,1044962122311000233),(1479,936862535235526815),(1480,29319698112943136232964110),(1481,869295895300268189),(1482,7121294492848293650486),(1483,8117414157133615882380),(1484,1040428282691272873),(1485,1085497266528559277),(1486,10551893412126692392977),(1487,824252750724522122),(1488,968388282986668167),(1489,972895730300936330),(1490,9187577554575086510284),(1491,968389931650171026),(1492,98416425255046),(1493,8486470663288824971398),(1494,16616688737389691836617105506075492358),(1495,9150562458240732831905),(1496,1040432681274695830),(1497,788210208669253766),(1498,7933036814229268979851),(1499,864774697849143329),(1500,52780517941291),(1501,65288783381671362860073107),(1502,7711671320714378879023),(1503,968361891486474387),(1504,1040455773166624934),(1505,69823804979453883109982342),(1506,8486326528305781686406),(1507,15369437304),(1508,1085463728873414795),(1509,125908511481958),(1510,96718234826095207838384153),(1511,128107534688406),(1512,8486326528305781686415),(1513,127008760782983),(1514,972895729025728659),(1515,8486452634044761030790),(1516,127008023109798),(1517,6752224487990373728342),(1518,702640713217318928),(1519,1121528813870399654),(1520,10551893420373096783894),(1521,500915584819723041118006952914951292125218),(1522,131957301805227),(1523,1035947225669755014),(1524,1121528814205796553),(1525,927828394320977935),(1526,13577312602188029493265),(1527,34155733468823776722681870),(1528,716156463526002742),(1529,1067478468093370536),(1530,4868288383930912223795388795322395),(1531,7600923336362504347663),(1532,797233348962942992),(1533,927794302950825999),(1534,8412584591307564245134),(1535,68915892971992665942253714),(1536,788217906391621767),(1537,8412526042313250930856),(1538,8154433776307372548246),(1539,810742502202261534),(1540,864790096045736000),(1541,815247750492995727),(1542,8523413693231168536710),(1543,824254950418817166),(1544,87421443252359),(1545,824250002012627091),(1546,1026919682631098536),(1547,8892357580805170086086),(1548,337598494068871011620261965120303181004944),(1549,1099008066215911581),(1550,8486466158036507517062),(1551,824254949143756935),(1552,136903694655641),(1553,83572547919905),(1554,12322906976431257542726),(1555,12322906976431257542670),(1556,7932924197847889428614),(1557,64986515114354248252702858),(1558,75264155684704447117074579),(1559,510083890325488161882828259462),(1560,864776900026572833),(1561,6715263404610951700495),(1562,1121502421430018193),(1563,65289927304997658451706002),(1564,1040432681274704047),(1565,9187577558973266985127),(1566,12987016787981905813536),(1567,96768768704678),(1568,65289410570967669760229521),(1569,12765628834750780792858),(1570,15436333086),(1571,7932924208843878195342),(1572,132506722214096),(1573,131957033476281),(1574,126454441336862),(1575,75263602025642968384438417),(1576,16175112400),(1577,127008761110697),(1578,1121526065158389941),(1579,1121523315976298665),(1580,4787193422950786419168146399404172),(1581,10551749296938616537105),(1582,1099008064873668765),(1583,1121502422369714342),(1584,118761685573767),(1585,1117024664621293736),(1586,1121523865061171383),(1587,8855121781696299016225),(1588,911196412064095052748571549750),(1589,16443400371),(1590,70428415436174596618125454),(1591,1103483076057931942),(1592,83570534850647),(1593,106115221545133),(1594,96768768655499),(1595,101167352152230),(1596,75264524642109967430238414),(1597,932357286340444298),(1598,98967590600800),(1599,74962256293718159898493070),(1600,64986219880867479893917830),(1601,75264635363083714307678358),(1603,15436529779),(1604,8855364996965891448886),(1605,75264044959197960802336949),(1606,7121262966551994310710),(1607,23878056036510077672480790),(1608,279805883901577738493769228305),(1609,18112759891526742782501747786997104674),(1610,100059182391339),(1611,105563720335393),(1612,106115154485424),(1613,15906463915),(1614,105563720204321),(1615,711654509138894875),(1616,1040449175492542598),(1617,8523359645636050149510),(1618,859185701154617269142688104474),(1619,1121502422235340957),(1620,8486470661086043488339),(1621,264946977058585738679398121486),(1622,8486150854381987700785),(1623,16175112368),(1624,648571128201469967),(1625,1121514516997619865),(1626,136903225057464),(1627,824246703410618515),(1628,75264635363083714307678375),(1629,7084252339176946802713),(1630,240188176272882659873069162527),(1631,75264487744095128357609640),(1632,828762947488833683),(1633,720663362090942603),(1634,1080977166776877137),(1635,869298093920854161),(1636,824246703410593945),(1637,828762948831158441),(1638,1103480874954039442),(1639,7637780809464249835658),(1640,12765628834200420999194),(1641,1121523863249158325),(1642,927820695659610193),(1643,6789226069126523469958),(1644,828762948898177171),(1645,874040981626041832441477595162),(1646,127558852468911),(1647,564555066033151200969620537478),(1648,75264155693717694021492940),(1649,58337459990947038502256784),(1650,824250001945411719),(1651,72543556027690973073178768),(1652,13355924648408021327914),(1653,58034306108762754844328078),(1654,68916151262426398723309708),(1655,48060594291948071934803992),(1656,279803768724178326555627741209),(1658,62871780364736984255660168),(1659,279798327561762279809043578897),(1660,124806650757288),(1661,1026919682631073959),(1662,8412526040113757872262),(1663,927820695726858321),(1664,2629913),(1665,123615100178952994481725446),(1666,1012654900665982928595003260938),(1667,1914091971019407408),(1668,1085463728873414798),(1669,12214755418),(1670,2031671),(1671,136901546549337),(1672,968375087236792467),(1673,1040432681274720431),(1674,968375087236694151),(1675,8523364137141049614495),(1676,1116979577060073505),(1677,819741997962543137),(1678,8892357563211104788625),(1679,126453636219014),(1680,15435980858),(1681,1884218),(1682,12214755424),(1683,1491040),(1684,1753143),(1685,16643940442),(1686,16643940448),(1687,2031712),(1688,100952906816085069752877070),(1689,2031706),(1690,225322920576877649162462814222),(1691,16711983320),(1692,8486213926217247629345),(1693,4685689757393953241241532473016346),(1694,62679478263851),(1695,6936696433977169379421),(1696,828762946549137542),(1697,7600923328665922953231),(1698,69520355917831526730317998),(1699,10551749296938616569873),(1700,86441553675605619815735313),(1701,7464674484386098269205422479368206),(1702,11806461196059701379097),(1703,529886699713699103678827380822),(1704,616563963442885807079188152454),(1705,13892640823),(1706,747804643539490373091471999016),(1707,411078048925814595148352666896638757109794),(1709,932341891634380939),(1710,1121502422705283232),(1711,1121530463808970936),(1713,13577312602188029632529),(1714,963141229284086599958348816394),(1715,123314123386407213708361757),(1716,1080962878159519856),(1717,927827290380263451),(1718,1121528814205984849),(1719,9187582063122516156623),(1720,1360184397399375886),(1721,122406174417886809864421391),(1723,1292559484488859662),(1724,127005942538409),(1725,19940732384038548716911702532657004598),(1727,11585037196439035723823),(1728,100616455241785),(1729,6491118844266153468700924303376398),(1730,1121528813870317752),(1731,85769558171741),(1733,9187564043222958579883),(1734,819705163584626715),(1735,264946673867810079443064709137),(1737,122108185952827929656680482),(1739,1121528814205845680),(1742,1121528813870252237),(1743,10293733599277256081474),(1744,1026919682966642856),(1745,100066162270238),(1746,12215107614),(1747,10551803340134145040398),(1751,136347495292971),(1755,131948911910955),(1756,1080963428250927248),(1757,927828388549615631),(1758,15435980906),(1759,98967590600794),(1760,10551974491763392094230),(1761,6752260516238240858246),(1764,864774697848676383),(1765,711652310518341665),(1771,69823878775441777262977166),(1774,136903694672053),(1775,7895891089862395871265),(1776,54408008319310178454085665),(1777,71636529450430093679771784),(1778,381160117260342301880228378392609048100870),(1781,8855139800492855271457),(1782,103916198355110),(1784,75264672153005564112576664),(1785,6789212565475876470904),(1792,8892371093253386789040),(1796,10552186154348875866134),(1797,1117012018358452376),(1798,1884281),(1800,136349106462736),(1802,927820695726727249),(1803,10552618535647231336462),(1804,8486452642841458229398),(1805,69521204589655556948672646),(1806,127006546518185),(1807,136355548913776),(1809,16644685902),(1810,131956831314032),(1811,15436726350),(1813,1103508916796055759),(1814,1040450275608486038),(1816,1117019716349190310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394490,get4 s2394490 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394490 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac16d8ce307c9 0x97c5e08c2d171e 0x14dc6eb894b0486 0x23e438e82250a5e) (w 0x20b44d741d98832 0x101412f8c57105b 0x117c03282431662 0x17c448897703b2)) (q (w 0x106468688f91aa6 0x17e1ae8a991a52 0x14dc26d815914e9 0x2ac426241d98a5e) (w 0x7645788e2b07fe 0x2c00880af013e 0x17c51b86750832 0x34344bb835d1532))) (q (q (w 0xc411241d99a52 0x25a441482d284bf 0x1fcc05c884505ee 0x1ca44d686931306) (w 0x24343c481f712c2 0x239c60b87ad096a 0x146429785371662 0x126420c8d0d11f2)) (q (w 0x17c51b80850cea 0x20a6694835d1532 0x28dc41481d904bd 0xd7454c8d2900be) (w 0x255432e89f680bf 0xd5c12341d985ea 0x19760f388e684bf 0x25c17a836103b1)))) (q (q (q (w 0x1d3c3498be083b3 0xd8635a85e106ce 0x25c3c48cff05ee 0x239a1b3c05f116e) (w 0x25c1b048298942 0xd5c1e3824686c3 0x20a41b082e907ba 0x22dc47c8367041e)) (q (w 0x16743188b7100be 0xe846c2890d1676 0xd7454c8d290a6e 0x33c59c43619a1a) (w 0x8144c9818315ae 0x33e1d085370286 0x2ce41f0831704bd 0x18c41ae8a9916e2))) (q (q (w 0x343469485370742 0x36941b081d311f2 0x36145b882cb019e 0x14dc1ae8a990742) (w 0x239a1b3cd291a1a 0xd841b3878903ca 0x2dc416580cf1b4a 0x34a429b83a11b0a)) (q (w 0x33e1ae8a991a1a 0x2ce41f0830504bd 0x18c41ae8a9916e2 0x343469485370742) (w 0x2244d088d884bf 0x33fc4738da50f9e 0x83c102820b0f12 0x2434067801f04be))))) (q (q (q (q (w 0x2a6447c83a11b0a 0x14dc02f88b706ba 0x602067cd0d1a52 0x7f4560804901fa) (w 0x2e743f98b230286 0x1d1c1b1869313ba 0xc0c6b18adb0e9e 0x17c45b878919fe)) (q (w 0x24340e980cf1122 0x2a6469485371b0a 0x70207ecd0d06ba 0x1b5c34983d50356) (w 0x49c56d874f06c6 0x3592105c4a10bc2 0x714326818b0312 0x62e1b1837b0382))) (q (q (w 0x62c12fc9f507a5 0x30f439486d70d26 0x82c17d83010f5e 0x8246d287cf11ce) (w 0x228c47b80fd0406 0x224402f88b71046 0x24343b781d3019e 0x16ac2ce86311b0a)) (q (w 0x343469485370c6a 0x287207ec35d1532 0xd7c538836506c6 0x21ec3e789f5031a) (w 0x82e3498b9c8317 0x22443d896511b1 0x1c32182c05f116e 0x15a4214846909c6)))) (q (q (q (w 0x1c7c2458489126a 0xc1434789210df2 0x1e2470a8da50112 0x23dc10481fd11ce) (w 0x1864306835d1146 0x22440b0805f116e 0x2242182c1d3019e 0x97a1afc0cf0316)) (q (w 0x1ebc2b487290dae 0x80c3c488e70946 0xc143e7835f0fe6 0x17c45b80fd06f2) (w 0x3f60e980cf1122 0x122a182c2430499 0x1cc0da435f8f52 0xd8e1218af686c3))) (q (q (w 0x34a4686835d1532 0x1fcc0a18c0486cb 0x224469485370316 0x157468680fd019e) (w 0xc121b2c8f906ca 0x10142ea89870612 0x2ac430085ff048e 0xd7454c8d0d11f2)) (q (w 0x70458d854c860b 0x1bf437b869313c2 0x101c0cd8455184a 0x34a4578887b11b2) (w 0x91a1b3c05f116e 0x23e462e8631073a 0x14dc1ae8a990ede 0x24221bdcd0d1a52)))))) (q (q (q (q (q (w 0x62c1bd85ff06ce 0x243425080cf1122 0xd7454c876f060a 0x34a4686853711ce) (w 0x62a1b3c05f116e 0x10142fe8ad10372 0x175416382c1058a 0x76400f836717e6)) (q (w 0x17c45b8305121a 0xd9407e80cf1122 0x2a643b78c21048e 0x3434694853706ba) (w 0xd7454c836311f2 0x1c720c5cd0d1a52 0x73c0e5810b00c2 0x2c8c0a18ae9058f))) (q (q (w 0x2a640c587f306c7 0x3434694853706ba 0x3f41b1418b81fa 0x34a41ae8a990a6e) (w 0x19746d240fd9a1a 0x33c448818b01fa 0x17fc55840cf86ba 0x11ec598840501fb)) (q (w 0xa2c0c5c9870bde 0x27dc3c485a505d2 0x76404b8b1d121a 0x2a646948d0d11f2) (w 0x4c402f88b706ba 0x33c3d681df06fa 0x25f418a818a83b3 0x34a468688f90b4a)))) (q (q (q (w 0x2a646d281d9003e 0x6ec3e7418b86ba 0x5bc1da810f0352 0x1ca436b86811352) (w 0x29ac2b5847d030e 0x23e428c8b311236 0xdf40988d291a1a 0x43e06787ad03be)) (q (w 0x194401e811102d5 0x14a4372866514c6 0x24d404780930a4a 0x248433f89991306) (w 0x4c436786d10daa 0xc0425081df06fa 0x149429486e48353 0xd1c0778a2086c7))) (q (q (w 0x260c0b7808f0126 0x15ac39486930d02 0x21ea1b2c13114d6 0xd8c1b3ca63076e) (w 0xc040d489a906ca 0x208c45188f705f6 0x33c3d681df06fa 0x17c45b88e70942)) (q (w 0x6542ad437b88ca 0x14a41b18d030ca2 0x70461e89350a4a 0x1b3c36a89211332) (w 0x27dc1eb808f0126 0x228c47b846506f6 0x77c1be81311046 0x239c25080cf0f5a))))) (q (q (q (q (w 0x2cf21bdc05f116e 0xe861d286e304ce 0xd5423885250a52 0x18b42ef8c3d126a) (w 0x167450889990c6a 0xf5c56d86d30daa 0xf7625081df07a2 0xd8c1b3c3671351)) (q (w 0x2cc41ee88230352 0x239c69488f906f6 0x22dc06787ad06fa 0x185c686860d00be) (w 0x6a647b88a306ba 0x284435f846b1509 0x128438f872313ba 0x11c454a86be89c7))) (q (q (w 0x168c2718c3d08d2 0x138e25086ef0e66 0x18640ef830106ce 0x23e459883dd1046) (w 0xdf4473890d1a52 0x17c45b80cf0f5a 0xd7430b8d0d0c1a 0x5aa1b3c8f71146)) (q (w 0x24c328803d01de 0x19fc4c181c1011e 0xd9c36786d11242 0x14a40d484e30cca) (w 0x77c09886191046 0xdec59883dd0602 0xdf44738d2911f2 0x17c45b80cf0f5a)))) (q (q (q (w 0xd7430b8d0d0c1a 0x5ae48688f71146 0xd9439486d71351 0xbec180816b0ad6) (w 0x12841bd8b3107ba 0x23e4060818b121a 0x185c41188a311ee 0x22dc3068d291a1a)) (q (w 0x1eb40ef837d00be 0xd746d288e7019e 0x62e1aa83a482d7 0x101c5588d8515f2) (w 0x1be42f7848b021e 0x243434782e90b4a 0x22467b8b9d13ee 0x7c0b587891c2a))) (q (q (w 0xdf40ef88e703b2 0x22dc54c8d0d07a2 0xd746d2813100be 0x3432087c0cf0f5a) (w 0x384550416b904a 0x7c5fc83e50146 0x224447c8085012e 0x361c47341a98f12)) (q (w 0x5ac486820d107a 0x24520ecc10f1122 0xbb42d18a850b76 0xbb664789e905e2) (w 0x2fe41f289b31541 0x103c01282ed003e 0x1a6439887410dd2 0x11a429285290dc6))))))) (q (q (q (q (q (q (w 0x122c2448c3d0ad6 0x248450886f90e3e 0x239c4c181e10d1e 0x2dc40ec88290352) (w 0x185c45188f711f2 0x2a6430c860d1a1a 0x1eb4098805f116e 0x22440b5890d019e)) (q (w 0x1e241ae8da5021e 0x8346c3883c804b 0x2fe417282530352 0x260c5f08085003e) (w 0x12842b587290d26 0x9428c88e703c2 0x22dc54c8d0d0f12 0x33c3d6813100be))) (q (q (w 0x43c448816b121a 0x1c2012c35d1b4a 0x6c06380c305fa 0x19a4374840f0002) (w 0x14a423486e50d32 0x15ac61e81a70a4a 0x228c47b88e70422 0x625280c10f5a)) (q (w 0x1f3c1e283c1048d 0x239c0008c3d0f5e 0x343430b88f915f2 0x1c7c3378a990c32) (w 0x122c20384891242 0x7740e2868f0df2 0x22406787ad0262 0x5ac4868025094a)))) (q (q (q (w 0xd746d2810f1122 0x352a000c05f116e 0x1224000884505ee 0x1a3c50886b10df2) (w 0x22425281dd038a 0x22440b5890d004a 0x4c402f88b7021e 0x33c3d6835d1b4a)) (q (w 0x54c0a6871c8003 0x6e1008cc3039e 0x287c10f814d039d 0x101c3e7859b03fe) (w 0x96c46c8c25055a 0x128443d82431212 0x1f3c156887a804b 0x53438e8a1f11b2))) (q (q (w 0x18d2061c1cf02a6 0x14642948c550742 0x167454f856b0b8a 0x155c2ac8a111332) (w 0x1b4c36a8adb0a9e 0xdf45e682f519e2 0x7fc10387cf1122 0x185c1ae88a311ee)) (q (w 0x406787ad0c1a 0x343402f88b70942 0x30e0618908821f 0x34a40128845021e) (w 0x22dc000835d1532 0x3244448402580be 0x1f3c2c9801b0b3a 0x236461282ad080e))))) (q (q (q (q (w 0x1e2443d82431212 0xd7454c84a1004a 0x33c3d6805f116e 0x239c0428d290002) (w 0x43e06188e6804b 0x239c3e787af1879 0x22dc694810f03fe 0x1c7c042800100be)) (q (w 0x43e3c4802513ba 0x21ec46c82ad11cd 0x224400d87cf1212 0x1bf436b810f1586) (w 0x17c45b8085004a 0x34a400080cf0f5a 0x23642aa88e68037 0x43e22a8908804b))) (q (q (w 0x30f438f89dd0912 0x236447384a10263 0x9400d805f116e 0x115414a8780804b) (w 0x33fc46c887b02d7 0x91c4d9838d108a 0x24245ac839f05d2 0x1f3c65383c91506)) (q (w 0x22dc1ae88f9004a 0x343400d800100be 0x22dc2aa8130804b 0x33fc10087cf0036) (w 0x94473805f040e 0x27d2012c8d90002 0x20a445b413183fe 0xacc2a885ca8353)))) (q (q (q (w 0x31461e842b08aa 0x266424584890bbe 0x2b6c4ee8a110cde 0xc0c36786d30daa) (w 0x2bc20ecc37d1586 0x15ac2038519169a 0x1b544ee89990916 0x6a400d88b70d9e)) (q (w 0x239c6868d2900be 0x29c09880c283bb 0xdf45e683d3003e 0x236447381d90f12) (w 0x6a400d80251122 0x33c3d68d290002 0x30e451805f116e 0x154429482fb0b95))) (q (q (w 0x30f42b58adb08aa 0x26642ce8489150a 0x1b540ee89dd1422 0x228c06186cf0da6) (w 0x22441be801b116e 0x236406787ad004a 0x6e473805f0352 0x91a012c1f911cd)) (q (w 0x1f3c6538c35103a 0x239c0fb81ed0f12 0x23e400d80251122 0x33c3d6835d1a1a) (w 0x343438a80018002 0x2a042e78d6c8037 0xc14012c5191662 0x2bcc5b78455080e)))))) (q (q (q (q (q (w 0x23e4121890911b2 0x22440fc805f116e 0x24341ae8a990036 0x1eb46948d0d0002) (w 0x101c01240c3819e 0x23645b78aa908aa 0x22dc47c82431212 0x6c44881f900be)) (q (w 0x4486835d1532 0x33c3d68d291a1a 0x173c4c340018186 0x600088e68037) (w 0x7a012cb4f0c09 0x30e174805f9872 0xbdc02f40cf86f2 0x27d44af405f85d2))) (q (q (w 0x443088d910f6 0x267c06783d28353 0xd0c4db40cf87aa 0xf541eb82b104d6) (w 0x1ac436785dd05a6 0xbd434789211422 0xef41c0865283b3 0x77649189f70686)) (q (w 0x101c3ea80570731 0x4ac28a8d030ca2 0x25c0ee8129025e 0x30ac0a78bd480af) (w 0x218463a82df0e3a 0x31bc31841dd8002 0x28c65042118716 0xc3461c40a3860e)))) (q (q (q (w 0x9640518753072a 0x31da051c00110c2 0x218465a8ab70c02 0x96e31a86310002) (w 0xe5c56d81f50f59 0xc0c000886106f2 0x211452086b485db 0xbb41ba8bb1048a)) (q (w 0x1e2400088610606 0x290416942ed99fe 0x21841228259108a 0x34f424442f18002) (w 0x177c45b8a4105a2 0x1b4c49989dd1422 0x1e241818cff0d9e 0xc1604f849485fb))) (q (q (w 0x24844ee835f0389 0x25c4f188b686cb 0x2cc46454367810a 0xa146f1875286f7) (w 0x13b4318838b072e 0x443085130a2a 0xd04416802486fb 0x55c0a782890e3a)) (q (w 0x10141be81550292 0x443088f91662 0x17bc2d885af0bda 0xa41a78cb2804b) (w 0xe7e1c582110c62 0x14dc14480291a29 0x3943a9838b073e 0x218401284810ba6))))) (q (q (q (q (w 0x16c42d785ed0002 0x6ec10940258bde 0x8d4592834d00c2 0x336422d837102aa) (w 0x344211ac02f06ea 0x27410f83a18672 0xbc3a982350de2 0x14dc23f862b165e)) (q (w 0x16c400088610a5e 0x87a11ac0cb0bde 0x1bc41a7809d1a22 0xf061c582110c62) (w 0x1d4a1e2c14f13fd 0xc41e083dd8ba2 0x17bc2d88025046a 0x8d600088610bda))) (q (q (w 0x218403c82f51121 0x6ea1e0c8e70002 0x18b43e7863b0c72 0x2f3c08581011342) (w 0x53c211851311b2 0x1c7412c8ba30942 0x2740ee87f3116e 0x32c01880a70156)) (q (w 0x239c0008861010a 0x1d4c15c80e48197 0xe2c1cb81dd850a 0x2e8c0a78513154e) (w 0xa1600088610e3a 0xe7c23fc44d0c69 0x1743a980e50716 0xb9463082850536)))) (q (q (q (w 0x21840658c0f05c6 0x32e11a890d0002 0x1d4c38e814f14dd 0x16cc072808100ee) (w 0xb9412c82570052 0x43c46c4285981e 0x21405588b717de 0x14dc5988533050a)) (q (w 0xf0400f80cb0a32 0x218447c8235121a 0x43e0e988e70002 0x1f6072807d0425) (w 0x232c63883971b09 0x284419685e0846b 0x21ea142c1c10d1e 0x794142839f8336))) (q (q (w 0x361448684af00be 0x239c0008861072e 0x11c413a8ad280bf 0x177c2f080c70ad2) (w 0x2484508866f0e3e 0x12bc0f281c50d1e 0x1e2402f88d884eb 0x514650405f8e96)) (q (w 0x25c00f82591762 0x1d2c0008861116e 0x12061088c76828b 0x1c7447c845f1291) (w 0x124c25a894889c7 0x23e4318853b09c6 0x44308039072e 0x31c427f805f0e96)))))))) (q (q (q (q (q (q (q (w 0x14643f984fb117e 0x299c18e81328073 0x79c0ed88910f9e 0xe5c47388f903a6) (w 0x7a099c00110c2 0x2a4c03c8b391376 0x267c06144e3841e 0x30843a940c387aa)) (q (w 0x30e4183830d0aaf 0x156e0008861072e 0x1c1a184a717c5 0x27e40ec895504de) (w 0x30c2ad88450782 0x1a3c4908a110d9e 0x243441188f7038a 0x224409983971b0a))) (q (q (w 0x443088e709c6 0xe40a240c391f2 0x146402f80c3010a 0x147430586150fe6) (w 0x13fc473851b0a42 0x31c41cb84fb0e96 0xe645f800110c2 0x1d1c2b484710bbd)) (q (w 0x2eea02fc4a70e3e 0x248453887cf0412 0x23432289bf00be 0x228c47b80c30122) (w 0xf0443d80ed1046 0x22440f38d85121a 0x4ec5d8884500f2 0x239c0008861072e)))) (q (q (q (w 0x1e2404382748187 0x2ec442283c10186 0x361448680390276 0x146c27f874b072e) (w 0x147445f8c710a42 0x23dc27d86150c16 0x239c00088611146 0x4da01cc7f30a32)) (q (w 0xb4c0e1802101e6 0x313c2d940c3838a 0x101427684ef0c66 0x25c3c488b70822) (w 0x248449980c3010e 0xfdc2c0846500be 0x1c2c38786770c36 0x52429685130a2a))) (q (q (w 0x23dc47c8161072e 0xe446485191146 0x218403c889103ce 0x176447387f30002) (w 0x55c5be41338c3a 0x76655b8634828b 0x26245eb426f86ea 0x21416588f90a26)) (q (w 0x1fcc04b88b7028a 0x236213ac00110c2 0x22440f3812914ca 0x239c000886100f2) (w 0x1fcc490827510f6 0xcb42ee42759192 0xdfc1c0822f0562 0x25544cf86e306f2))))) (q (q (q (q (w 0x23dc367874700be 0x1e444888231146 0xcb6473800110c2 0x1b4c53084a71a0d) (w 0x19141eb872d137e 0x4ac097816500a6 0x71416981c305a2 0xcb4490893304ea)) (q (w 0x23dc30e81330f5a 0xe428c88231146 0x218403c889103ce 0x4ce47387f30002) (w 0x1eb445b81491c59 0x244432b852b0942 0x232428c8133120a 0x1e444881e70072))) (q (q (w 0x239c3f9800110c2 0xd942338d9e8267 0x22dc04b848d0186 0x24cc4ee84070832) (w 0x52436785151242 0x14ac31187ad07ae 0x228c47b89051222 0x79c01c88c90a32)) (q (w 0x443080791122 0xfda061c8e70fe6 0x16bc38784ed151a 0x263c29686310a26) (w 0x14640b083970292 0x16bc42144718c3a 0x15a2271c6350c62 0x23642a9854708ce)))) (q (q (q (w 0x1b3c36a87111332 0x1194271837907ae 0x1e444881e711f2 0x131c473800110c2) (w 0x25c24544678a26 0x1b5c6c083d689ff 0x443085690e52 0x27f228dc8e703ce)) (q (w 0xf3432184ed0c4e 0xdd41c587530ba2 0x146c2a785550f9e 0x514130841111b2) (w 0xb2c4ee84ff116e 0x2d3c47380791122 0x1454203851310c2 0x119c371869d0b02))) (q (q (w 0x1fcc4648133121a 0x445188f70a32 0x146e061861d0072 0x194c30082a50ea5) (w 0xde41bf83810c62 0x147641188f707ae 0x126431385d10bd1 0x12c406085608a43)) (q (w 0x174462e87cf00ae 0x248441188a311ee 0x79c5a7851d0d9e 0x218403c88910fe6) (w 0x18b42d788e70002 0xe2c3a98521121a 0x1b3c28d880b06ea 0x1a7437f85810a3a)))))) (q (q (q (q (q (w 0x119c37186990dca 0x1e444881e70a2a 0x2d3c30e88e70fe6 0x30c23887ad0a32) (w 0x23241658133121a 0x228c00088610072 0x9202bc8f911ee 0x25c18d88b70976)) (q (w 0x27dc3a98789010a 0x79c1bc838b163a 0x443080791122 0x1d4a012c12911ce) (w 0x117c18d84050c06 0x22dc25d84930682 0x1fcc47c8085012e 0x1d4c18d834088cf))) (q (q (w 0x2a6c30184bb013e 0x1b9423284e3080a 0x71449086cf0a3a 0x228c47b88f908ce) (w 0x1fcc03c889103ce 0x44308b4f11ce 0x16bc3188d850f5a 0x147451644b18c6a)) (q (w 0x248433786cf018e 0x2c740e281690d1e 0xa242588789010e 0x53c38e80250c6a) (w 0x79c02b812902ae 0x239c3f980791122 0x11c43d68519169e 0x2324099890d0186)))) (q (q (q (w 0x228c00088610072 0x15a202bc8f911ee 0x14b2061c49b0aa6 0xfdc372870f0a3a) (w 0x187428c88a311ee 0xfde23289488267 0x18d431885af0266 0x146447c83d706f2)) (q (w 0x11c64b388d88267 0x24843f988e710f6 0x239c0f381330d9e 0x2242099c0390fe6) (w 0x296a099c133104a 0x1eb40a48375071e 0x241448882590a56 0xe446488e70266))) (q (q (w 0x44308057003e 0x17c64985de8267 0x24841bf83811422 0x7144fb89230d1e) (w 0x31cc3a9405f83ce 0x32cc258c34f071f 0xe444738079003e 0xdca28dc00110c2)) (q (w 0x239c03c801f0962 0x12c600088610722 0x1e245fc80cb07c9 0x28442f08499095e) (w 0x12c409481c50d1e 0x7c28d87ad03c2 0x2b141c888e700f2 0x21844488c650b3a))))) (q (q (q (q (w 0x964240451b8002 0x7c28d84818e96 0x22441c888e700f2 0x2cca28dc00110c2) (w 0x74c31785218b3a 0x26ec63b8a93069e 0x30e41b882e917f2 0x1e400f88f904b2)) (q (w 0x2184448839111ce 0x82c394452d8002 0xb6c5078961116e 0x2c9462f831117f2) (w 0x1e400f8357069e 0x176400088611122 0x14dc3d688e703c2 0xe3c28c852d0e96))) (q (q (w 0x4a40aa850d0fe6 0x14cc2d9862f0962 0x7c28c852d0e96 0xe442ec88e700f2) (w 0x82e00088611122 0x7c639864b0ea5 0x239c000886100f2 0xe3e00088610722)) (q (w 0x7c1ba82510961 0x21841c888e700f2 0x125445b44b18002 0x2fe416d851b0112) (w 0x2c9412d843f05d2 0x8441ab8259156e 0x5543f9838f0472 0x239c03c801f0962)))) (q (q (q (w 0x319456283910bb2 0x120400088611122 0xe444738079003e 0x96e00088611122) (w 0xe4412d864b0415 0x21844488079003e 0x2412105c8e70002 0x7c2ec820b0ade)) (q (w 0x4430889100f2 0x34c430420b91ce 0x243441288910002 0x230a105c8910416) (w 0x96e61c80b902aa 0x145c297848f164d 0xcec553893b0a26 0xb8c128875306e6))) (q (q (w 0x44308c390e96 0x1f3c66681b4871f 0x14642a787af0c62 0x385410a856b0ad2) (w 0x2f2405880590e3e 0x71410f8ad11242 0xe3c0948149029e 0x239c12d87f303ce)) (q (w 0x30e43a5820b07a2 0x2184171808504ae 0xbe4099425b8002 0x15a4204852508d2) (w 0x1c7c59f848b0ad6 0x1eb434789210df2 0x23dc0948149038a 0x443088231146))))))) (q (q (q (q (q (q (w 0x1d2c481820b11ce 0x6cc3e741338fe6 0x14dc3ac8215031a 0xd3443d86310a32) (w 0x4cc1b9834b069e 0x1e244b78e15116e 0x2f2405880590fe6 0x239c10f8ad11816)) (q (w 0x30e43a5820b07a2 0xb8c042825704a2 0x96c19f800110c2 0x30e43a5825b0742) (w 0x159a12dc00110c2 0x1ebc0c682f999b6 0x1d8c0dd87cf13ea 0xd3431885191662))) (q (q (w 0x23e41b7834b069e 0x79c43d800110c2 0xa621c7c8e70416 0x2cc446c819b0b9e) (w 0x82c0f3887b11f2 0x1d2c5b5812911ce 0xa6600088611872 0xdcc14c851916d5)) (q (w 0x19c4b987f3071e 0x1d2c1d0821f00ba 0x443082571872 0x2da214cc25b05ba) (w 0x53c55385131236 0xa6c2f685eb043e 0xa643a98bf3056e 0x23e4128825704b6)))) (q (q (q (w 0x44308c390e96 0xa660a7871c84b7 0xb9463a8375005e 0x218461c874b04b6) (w 0x5a42b5402f8002 0x33dc337871f018e 0x22dc34789210606 0x2c40e287891c2a)) (q (w 0x82c4738085013a 0x2c0c2c48b0484b7 0xd8c53187c685bb 0x1be438f856905ba) (w 0x1a2c34789210e6e 0x2a1216ec4a10a4a 0x1bec3a384870b0a 0x114c2e0873b0e6a))) (q (q (w 0x24c15786e50b8e 0x128416e81c50382 0x2d12157c5250a52 0x23dc15788b715de) (w 0x443088231146 0x2434481820b11ce 0xabe19f806b051a 0x2bbc16ec50d0c69)) (q (w 0x944171806b092e 0x1c74486825b18ea 0xf441898157029e 0x5243d688e70416) (w 0x4a43a581550fe6 0x44308c39005e 0x10260cd88d8871f 0xe3c45b84a114d6))))) (q (q (q (q (w 0x21ec4848753055e 0x31d412882e30536 0x55c0a7871d04b6 0x239c10583d10626) (w 0x5543f981490f5a 0x44308c390e96 0x96e017890d0252 0xcec157c34f1875)) (q (w 0x96c1b98375005e 0x4400088611872 0xc0c4fd81a8871f 0x2ac28987891662) (w 0x79c017890d11f2 0x3fc08488e70416 0x87c19c8753154e 0x1d2c1b98257071e))) (q (q (w 0x96c1ba82511872 0xce4461800110c2 0x95c1c7821f06e6 0x30e43a5825b06ea) (w 0x1d2a0d4c00110c2 0x114e00088611186 0x294424c8cf50f11 0xeca240c8e70ad6)) (q (w 0x1204394865b0812 0x145c28c85370056 0xa3415c84530a26 0x21ec3a981a905c6) (w 0xe3c10f8aa70672 0x243410588e703ce 0xdd412b8251005e 0x1d2c12d83730662)))) (q (q (q (w 0xbe00088611872 0x333c05c8a3f13a1 0x2eac5538ad88353 0x95c01787f30352) (w 0x30e43a5825b06ea 0x2672017c00110c2 0x29e43e784990aaa 0x1c7446c8ad90342)) (q (w 0x1d2c4b9887b162a 0xdd45d8825705b6 0x4430820b11ce 0x37c0e641a985d2) (w 0x303451e85a5065e 0x19c035898b18ae 0x2b41738243056a 0x5443a5871d04b2))) (q (q (w 0xf440d481550296 0xbc00088610416 0x37406f81848353 0x357c19787571252) (w 0xd3c1a68b0d02b6 0x35e419d8243146e 0x27b41b882b500d6 0x21841e888f904b2)) (q (w 0x82c0d4802f0002 0x37605880110016 0x125c1a7850d0c61 0xdc4173806b0676) (w 0xcba0c2c0b10022 0x1b424982bf01ae 0x2cc4420840481af 0x23e406b845f12ee)))))) (q (q (q (q (q (w 0x1d2c058820b07a2 0xb5c000886104a2 0x25dc1bd40d7805e 0xb7212dc8f908be) (w 0x96c249849718da 0x94405883090ea6 0x3743a5818505ae 0xcbe017800110c2)) (q (w 0x125c24c850d0509 0x35c0c3806914f2 0x1d2c0c2832f121a 0x443080b101ba) (w 0x1fcc0f3802f05d2 0x4a4473820b0352 0x3760ab829881af 0x2ea40c2c41d0fed))) (q (q (w 0x3743a5825906e2 0x35e000886101ae 0xdc45d480350fed 0x218406e874b04b2) (w 0x328c3a542998002 0xcbe005800110c2 0x90c2cd850d0421 0x4412c83710676)) (q (w 0x218406b8299065e 0x3bc6f2437b8002 0x8bc3278663071f 0xe0404982b10b3e) (w 0x2e742ef85e10686 0x28441ea83d7038a 0x1c8c36b86930d02 0x79c53589350e52)))) (q (q (q (w 0xd6431844098942 0x61c3e780730376 0xf540e083b50356 0xc1c36b86930ea6) (w 0x49c3c4874f0a9e 0x167414180890bc2 0x1494294863500be 0x23dc25084090a32)) (q (w 0xbc17488231146 0x239c10587f303ce 0x5243d6804d116e 0x4a406b8299065e) (w 0x240c00088610352 0xcfc099405f86f6 0x1e2470a87530112 0x243418a8309061e))) (q (q (w 0x35c45b837b00be 0x6a43f981e7005e 0x6f202fc8e70416 0xf544fa807b0aba) (w 0x124a03dc20b11f2 0x26642b58e1504b6 0x2cc410a807b0daa 0x179c31885190a6e)) (q (w 0xd2c1a6871d0b5e 0x1d4c1d08a6f069e 0xf4447c83150612 0x6a43f981e705d2) (w 0x9441b988e70416 0xbc1ba82db04ae 0x218402f8bb10e96 0xabc1ba407b8002))))) (q (q (q (q (w 0x218402f83731762 0x15aa06bc07b0002 0x28444cc85e11a1e 0xcea093c6d30daa) (w 0x17c06b83730022 0x1572099c00110c2 0x85429b818108fe 0x3fc4fa81b30376)) (q (w 0xf54099821f0212 0xafc3c484af024e 0x35c3a98307057a 0x95c3a5807b121a) (w 0xdd45d8837304a2 0x6a43f981e700be 0x239c47c802f05d2 0x4430820b07a2))) (q (q (w 0x23e45988512805f 0xbc1b583690b4e 0x28a02fc00110c2 0x2184017838b0156) (w 0x294203dc74b0002 0x1ec3c483031256 0x17c4648c711456 0xe5c3d681f906f2)) (q (w 0x21841b4820b11ce 0x144a02fc02f0002 0x17ac6cb80a38c56 0x236206bc3090ba2) (w 0x1b3c35e83af0322 0x27ec3e789f515d6 0x3fc06b890d00be 0xda419d85a70212)))) (q (q (q (w 0x82c473833106d6 0xe541c5875306f2 0x218401783970f5a 0x243202fc87b0002) (w 0xba418182df1b16 0x21403d89f70f12 0x1d2c4dc8a2b0fe6 0xde41bb812901ba)) (q (w 0x7e41ca838b0ea6 0x218401783970f5a 0x1ee10588e70002 0x18ac28a83c512fd) (w 0xc242e885ed0bd6 0x49e5e785b281af 0x1f3c4fa8ca516ed 0x10144e889fb193e))) (q (q (w 0xe2c3a988f90846 0xe5c3d681f9072a 0x96443d820b11ce 0x2184017836d04ae) (w 0xc0c3c441338002 0xd8c36b80cb0a3a 0x2a042a986fd036e 0x11545598c250f9e)) (q (w 0x104445b84a1055a 0x18b431c813312f6 0x101c263810b0202 0x23dc28a88410a26) (w 0xe5c3d681f91146 0x243443d820b11ce 0x35c09388d91212 0x23e41c5875304ae))))))))) (q (q (q (q (q (q (q (w 0xe5412c836d0e96 0x32e0008861005e 0x190c12f854f1611 0x1464299862918ba) (w 0xe2c3a983790196 0xe5c3d681f9072a 0x1d2c10588e7005e 0x4ce000886104b2)) (q (w 0x4cc2ea8b310195 0xe2c3a982590e96 0x4430802f072a 0x4040dd40cb91f2) (w 0x1ebc28987cf0216 0x15ac2b485190a9e 0x1e2436a84af1332 0xba418382bf07ae))) (q (q (w 0x1eb40fc83790196 0x243410588e7072e 0x95c1b6874b01ae 0xe541c5875304b2) (w 0x23e40008861005e 0x17c03d8257043e 0x49a02fc00110c2 0x146424c862d0bda)) (q (w 0x1ebc2b385690c76 0x1f3c16282bd03f2 0xe541c58753079a 0xed457586d51332) (w 0x443083970f5a 0x82c473802f06f2 0x17c12c836d0e96 0xb7c017800110c2)))) (q (q (q (w 0x1d4c02f82bd056e 0x218401783950716 0x13dc3e7405f8002 0x16470a82151342) (w 0xf444738085013a 0xbc1cb838b0416 0x1fcc008800110c2 0x144c42084da80f7)) (q (w 0x12bc4cc856b0a32 0xf5c48687890daa 0xba4184830706da 0x27b417182e70e96) (w 0xe541c5875306f2 0xbc1cb87ad03f2 0x82c473800110c2 0x184056807a8197))) (q (q (w 0x4446c80cb0162 0xe2c3a9805f0536 0x4430802f072a 0x2b426887f280f7) (w 0x82c06589090162 0xe2c3a9829b0022 0x4430802f072a 0x17c03d83cd0f9e)) (q (w 0xbc1ca838b0ea6 0x1942017c00110c2 0x9fc325405f8256 0x1eb41c289f680f7) (w 0x4a40a487f30626 0xf444738bb11a2e 0x21448888cb0416 0x96416f82e913da))))) (q (q (q (q (w 0x4430802f120a 0x1fcc18989f68197 0x218409481550292 0x82c1e888e70002) (w 0x187c4cc856a81af 0x12bc1eb8adb0daa 0xc1c486878903f6 0x9fc1a487530612)) (q (w 0x32c1bc80d706ee 0x27b416f808505d2 0x2444465820b11ce 0x2184017890504b2) (w 0xad439c40cb8002 0x2c3467689f4824f 0x90c1d680ff0212 0xae415b887b1652))) (q (q (w 0x32c146820b11f2 0x241412c83770662 0x4ce0008861005e 0x1d4c0d4c243050d) (w 0xd2436786bd0266 0x241412c837506ee 0x4ce0008861005e 0x241412c81a906e9)) (q (w 0x6a60008861005e 0x3fc0848b0d19d9 0xae459489f50486 0xf4c1da81a90ea6) (w 0x32c10588f90266 0xdd41bb834906f2 0x2184017890504b2 0x29c3c441338002)))) (q (q (q (w 0x4cc0f381fb0fe6 0xddc1a4812705ca 0x96410588e706ea 0x4430802f120a) (w 0xc543c441278196 0x27dc20188b70112 0x90c1748a37070a 0x1fcc3d6831300f6)) (q (w 0x5240318c7500d6 0x49c09480dd02aa 0x232c48882590196 0x4430802f120a) (w 0xbe10583d111ce 0x21c065cd770389 0xe2c6378d5e824f 0xad4017829e8267))) (q (q (w 0x2fcc4c3890c8353 0xde41c5839512aa 0x1d2c46583710d9e 0x71406e8ba91242) (w 0x23e40428063005a 0x2114105800110c2 0x31da0d9c129005e 0x261c46581491486)) (q (w 0x218447c875317e6 0x6de10583d10002 0x64295838502e1 0x1a840a4824f0f5a) (w 0x4cc32688cb1222 0x218441188f7067e 0x4a410588e70002 0x122c45b40198b02)))))) (q (q (q (q (q (w 0x6dc1218a868267 0x6a400088610032 0x17ac2e78b308033 0x24220dbc5b1169e) (w 0x87e14685c50b7e 0x17b424c84bb0265 0x240c2c6858b043e 0xbac3c4890d0032)) (q (w 0xb4417983c105de 0x1cdc33f86b10df2 0x27a4345868d0d1e 0xbc422820b038a) (w 0x660d4828d0252 0x211430a82750e3d 0x14a402b4133805e 0x137c099c1330ad6))) (q (q (w 0x143448684050782 0x125c24c84bb096a 0x1ac3d689cd123a 0x240c3a580dd0292) (w 0x239c000886111f2 0x25c45b80870f12 0x87e3f9802f108a 0x93e06e806b146d)) (q (w 0x126446c839f14d5 0x1fcc09488e7139a 0x218412788c90072 0xde466b425b8002) (w 0x1b5c2cc83d7006a 0x15ac4b487290b3a 0xe2c1ca81dc84bf 0x8845d4813b06e2)))) (q (q (q (w 0x93c46587f7006a 0x97a09dc00110c2 0x126425d890d0782 0x232401c825b0276) (w 0x1e2445b821f049e 0x6cc00c8087012e 0x239c00088610fe6 0x6a401788450416)) (q (w 0xdfc1de8d568033 0x25544cf82cd04d6 0x12ec3e7890d0782 0x441188f70d52) (w 0x4ee01788450416 0x355c0d4c3b910f5 0xf54166826b06fe 0x4ec3c482f3142a))) (q (q (w 0x15ac39486d7135a 0x208c47b89cd0932 0x211410588e70002 0x2814033828d005e) (w 0x1d2c5cf81511942 0x23240a08c710f5a 0x4430801902aa 0xb3417987888033)) (q (w 0x1ca436b89ad0276 0x239c4e684990ad6 0xa3401788450416 0x37c45f9413b80ce) (w 0x261c6af8d850516 0xbcc1e08789121a 0x211410588f905d2 0x6ce465874b005e))))) (q (q (q (q (w 0x169455d8b4517e5 0x15ac24c84a1121a 0x6cc16686b31332 0x31c412a813b116e) (w 0x28143a588cb0f5a 0x2e7c0aa81411192 0xbc42288e711f2 0x641b68245051a)) (q (w 0xa7209dc00110c2 0x4407d81bb0572 0x7744e6822083bb 0x6ac24c854f0f9e) (w 0x7042b58567030e 0x1acc1da86591332 0x82c47382cd124a 0x93c46480390066))) (q (q (w 0x21404b88b7043e 0x6412287f313d2 0xa34094802f108a 0x77609d800110c2) (w 0x7740d9825b1b85 0x87c45b824f04aa 0x1fcc4f48085012e 0x9141b680330276)) (q (w 0x211400088610032 0x661468129005e 0x4ee005801102b5 0x7e43f981410f59) (w 0x239c000886103ce 0xac46ab41b38416 0x620eec3430702 0x7741ea40198366)))) (q (q (q (w 0x77636b89ad07ae 0x159c3c48a1f1b0d 0x1a9210fc8e714a2 0x746aa80990cda) (w 0xb341688975153e 0xf5c1c089ad03ba 0x27d410540998dae 0xec03880c883bb)) (q (w 0x15242578b0707e6 0xec50f87888077 0x8bc33381dd034e 0xd0c1c08099054e) (w 0x19c450883d707aa 0x87c39487230dae 0x239c41188f70782 0x6cc01788450416))) (q (q (w 0x1c7402687ad140a 0x31c4305814b02a2 0x1fcc0a081551192 0x271a01dc00110c2) (w 0x239c3e781dd0f5e 0x232463881b30416 0x21843f981550282 0x90c13e40718002)) (q (w 0x17bc55d82c1064a 0xf4400088610932 0x2662d2802f0416 0x166416082550649) (w 0x282c221843d17d2 0x357c6c284f30a7e 0x1ca436b83d706f2 0x1c450f80990ad6))))))) (q (q (q (q (q (q (w 0xbc10583d111ce 0x52c0a8871d0366 0x16940a088c918e2 0x232c3a5803b121a) (w 0x443087f302aa 0x12ec1218aae80e3 0xbcc2f78789097e 0x24342d2807105d2)) (q (w 0x5543a588cb0076 0x82c00088610fe6 0x2f8201dc02f108a 0x126445b856b1272) (w 0x211447385ef07b6 0xec0d98129005e 0xc845a2875280e3 0x21842d280710636))) (q (q (w 0xe4465874b0002 0x1c601d81bf1192 0x10ac6b980f70a0d 0x9cc1588be3045e) (w 0x2661a189690bbe 0x35cc20684cb0a0d 0x54604886e70dc6 0x101c46c84c90a0d)) (q (w 0x26425584a7092a 0x7140428091011a 0x28441eb83d50382 0x1c8c36b86930e06) (w 0x228c47b87290e3e 0xf04305820b1046 0x6fc01c891f116e 0x211409481b30076)))) (q (q (q (w 0x1b6a0eec8e7005e 0x22da07bc4e101ee 0x65446c421f92ba 0x96e13582cc849f) (w 0x2c841df822f0752 0x19246b986c70e5e 0xd0c0d5824f0012 0x26b450883d707aa)) (q (w 0x141c38487070dae 0x24404680f7043e 0x23dc0e081c5010a 0x182c10588231146) (w 0x2114094891f0782 0x129c2558567005e 0x6fc01c81dd0ad6 0x3de47381b30076))) (q (q (w 0xa5446c8a59077d 0x9ac2ee82cd122a 0x1d04590822f04e6 0x23dc0a886c90e62) (w 0x247c30588231146 0x15ac25384ab0252 0xec0df803903ba 0x2844346870511ce)) (q (w 0xf5c1a1868f0d62 0x3dc49086cf07aa 0x6cc01788450782 0xa541df41518416) (w 0x1cfc2ee8d67122a 0x1a5458386530d8e 0x32c13582a70d2e 0xf541a1815113f2))))) (q (q (q (q (w 0x248450886cf07ae 0x12ac25380f70d1e 0x23dc0ee856b0ace 0x82c47388231146) (w 0xe430581b30252 0x21141e0803b037e 0x2640e240f7805e 0x1c0c50883d707aa)) (q (w 0x1c7c39186d70d26 0x12642b58a6b0e52 0x1c448683c101ee 0x2324502860b0072) (w 0x239c41188a311ee 0x4a401788450416 0x1c601d81bf0366 0xdb434e846f0509))) (q (q (w 0x1c845e0861d1662 0x23e42c088d90486 0x6cc09488231146 0x244000886109f6) (w 0xf0401d8097116e 0x2660178845121a 0x240c4828b310265 0x10141e084df0132)) (q (w 0x12ec25c84b5121a 0x6cc47388f90932 0x1c40a487ad037e 0x25c45b800110c2) (w 0x26601d802f108a 0x239c294852500ad 0x140a07bc02f108a 0x14415383a90312)))) (q (q (q (w 0xf5c1ea82cd0686 0x161c2d086d7135a 0x15ac53589690e52 0x198c1c78d728267) (w 0x6a411741518122 0x7041a1838102a2 0x1a4c34083d707aa 0x208c45188f70dae)) (q (w 0x4a401788450416 0x1eb407b80c10366 0x443080710292 0x16fa0c4c03b037e) (w 0x77614885c90b06 0x208c451846f11b1 0x139c07786da843f 0x2554680816e849f))) (q (q (w 0x97c1bf8b6484bf 0x228c47b821f049e 0x134094820b1046 0x1ca42b3809101ba) (w 0x21141e080f70312 0x1c40a487ad005e 0xec0df800110c2 0x5b2026c1b311ce)) (q (w 0x35cc371803d0226 0xdfc1c0822f0cc6 0x248433f86cf07ae 0x77402681c10d1a) (w 0x129c0c4873d0e9e 0xf0407b81330956 0x239c41188a311ee 0x6fc0d981290416)))))) (q (q (q (q (w 0x2440a487ad0182 0x443080711212 0x13601d802f108a 0x119c17480250c61) (w 0x25dc025850d0682 0x1344868b1f092a 0x82c1e88903120a 0x5240ab80dd037e)) (q (w 0x22dc042800110c2 0xec0178845012e 0x2641b3809900e2 0x1c401d802f108a) (w 0x24341e080f6804b 0x125424c84bb0ad6 0x2114473809f0832 0x1eb406e81bf005e))) (q (q (w 0x443080710292 0x940e289210e3e 0x13601d81b30252 0x14a404cc5251af5) (w 0x15ac2b484690a56 0x14ac04c40c18912 0x5bc1a38b0e8133 0xe146a680d70313)) (q (w 0x211410588230d3a 0x1b3c346867f005e 0x30424f849b0132 0x1a3c37c89210e3e) (w 0x9401d8129038a 0x160402688b70366 0x13ec43081490f5a 0x228c00088e700e2)))) (q (q (q (w 0x154446c421f91ee 0x159c10f86e3049f 0x30424f849b0132 0x23dc2c0804d116e) (w 0x1eb427d88e71146 0x443080710292 0x248438f868f0df2 0x6cc0948025038a)) (q (w 0x93c2b3404d8076 0x940e289210e3e 0x6cc473803b0252 0x248c15380ca8183) (w 0xdfc1c08b0f045e 0x35c0c483d2843f 0x82c41188f7043e 0x5243d6802f108a))) (w 0x19fc000886100e2 0x71449086cf0d1a 0xec0d98129004a 0x1af))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,933943),(1,18943669410329915909079727572120764447),(3,297137347494770285183347638311),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(12,11476852850),(13,1121528813870227632),(15,1425454),(18,83022859616271),(20,109962371203209),(21,109412682498185),(23,1433714),(24,118761685377159),(28,86869069733975),(29,10134372382),(31,24846642993039092099235815724867576661325478240270),(33,14362869846),(38,127003727634546),(40,3367548648892260790728930442054176270729756678),(43,47756776133293209335234607),(47,1012654900665982928595003195398),(56,117657878798450),(60,106115153797167),(61,100617193644201),(62,34563822548858899626935814964049461384),(76,155185709001375344651239419416296145993753),(80,7932924197847889485967),(81,9187528005632128393366),(91,932345739924816007),(96,680123265977090133),(97,12986944727088460570656),(101,14508844018487257410486286),(103,96722588789153246367678496),(105,16644579511),(107,1819537272317296728),(110,968374535333167218),(112,3570137421548684402711922130141318),(120,58654213782778251633642296189116481565),(123,711631419260403737),(124,127242468005662085500534803),(126,1121528813870317781),(135,616559127001561919935912755249),(139,212523165492200682788326650029407069528578917757329434),(142,73751411801025943633633427),(146,4462655056206179551408873255616652),(147,14508844018487257410486289),(152,5940567743797471486013),(153,692765067357194985727225994718841416508216738169269436422),(157,963857191877664907),(162,972895730905047175),(168,2482852305116529630772343909778045425966232907136488308751),(174,963870386017198219),(179,6715331001493094449206),(181,264946674421302480245042307086),(187,576949881743031783260824199348),(189,7121267458605139001480),(194,127007485902983),(197,9039769388963176186008),(201,117570471193471488694116358),(212,62676525359149),(215,819717260024864822),(217,10134372385),(219,75264524628593118952161449),(228,716158662683549838),(234,711654513233231905),(236,75264487744112721684529319),(238,911233280870161108712624087085),(244,1117024663345430617),(261,933952),(264,1121515066753458342),(270,106115154436265),(271,549912921612681632013194677307038004068366),(272,94018043199622),(273,98416089710726),(274,8523368657784717525126),(279,14905419600110310195234),(280,74960485190077466081837190),(281,95117554827398),(282,596756922371593348111965823063),(289,227),(291,1026920782679605416),(293,15435980890),(294,75264524642109965081100456),(295,62678673104981),(301,11142090152090762821673),(304,1035923583082487942),(305,128106460790951),(306,1035927981531652230),(308,8486331036855090684078),(311,616566683599771416039664312470),(312,1445681871819456526),(320,4868293345967603203088656224075916),(323,1040455771153162409),(324,128103306305670),(325,1085494517279621265),(335,11678351531),(336,11544125578),(337,11678343306),(340,136903694917816),(342,279806791223248854758038175773),(353,711622073679855645),(355,7785246662467051896946),(359,8523224525001301680266),(366,9187523502031762817175),(374,5050891981872630163206410416750657),(376,91282422704499898627014704),(380,30409133005208674505372812331022811162),(382,97023897731213385693405231),(383,29319808829438023770046493),(386,936862535235281035),(393,864778000075071521),(396,16644292638),(398,869295344739156113),(399,16175136961),(404,119310837670039),(405,1080969475564880016),(406,560826717288358152167157143720810510549017),(409,113256879095883),(411,2312358119223893354409706884513798),(413,12081062034),(414,12215279762),(416,4219216619733198953004432920502408),(418,117269494144196338226946082),(431,100953275899579284265820174),(432,66496823744058005491163275),(433,123314123386405014953541657),(434,1022603762376443580140264611854),(435,69823399119507927756693519),(446,2776765400794420762467401253819064590730903666),(452,932345738918355079),(454,106114483224721),(460,14508844018487257410519054),(464,968375087236817043),(480,62679746486319),(482,972895731307700371),(492,16643940410),(493,1085495067438088337),(494,1085497814405152882),(507,1121531012692115533),(513,74962256293718160435437736),(517,12027664488512367419398),(519,12027736550504451858438),(522,1121523315238314134),(523,8412683683695116361863),(525,118211392749703),(528,7084198295981418356761),(530,69521130766659259036942470),(539,117112015798416),(544,1121528813870252208),(547,571993588077029083073928626314),(555,57491443542417847953778846112267059206),(556,117658348314654),(557,103916131229862),(558,262473514573395310948597170186),(568,86442402396979693711777806),(570,1040453024387563727),(606,1085492868750647441),(608,968375087236645023),(618,282280555275775397087943393298),(625,75264524628593670587252920),(626,29319808829428677921341469),(636,995410430440046736),(638,85765799534619),(639,12322785372643577421855),(641,247606446115881701997610811420),(642,10551929462364255281166),(648,8855306450726129352848),(655,7748497284557959864409),(656,70424098393610353373347857),(657,10469744698),(668,1121521666105114777),(669,1121523314298642585),(670,136354006221005),(674,75264192600716640590872729),(676,34155991763778151293124625),(677,8855401009271242760281),(683,9187451420796144263282),(686,125359158263965),(687,2744641),(689,1035926881885814886),(690,85765866643483),(694,86441553765684210439553055),(696,747778050492341194612722188326),(698,6752224489640446550161),(699,1675405039931916340),(721,13282196222757367775272),(723,116010759012502),(729,1080992019110232232),(730,8523224525002643964018),(731,1117024664621220008),(732,91277921253052160548397094),(741,32947139713123221101887532),(742,1639371844329504812),(747,1117027412192166038),(749,109411771653779054783848495),(766,118211795427475),(784,299615645240530850851462701088),(802,14351864145614343323654),(803,8486466158039661658246),(804,14499438098204019736582),(805,101167352111273),(806,14315123789751604543522),(808,15089733908562725388294),(809,15089887040847405711394),(810,10552240204141474078742),(811,36574175408367542557073440),(812,3514655),(813,3547451),(817,3318025),(821,747785909949320968928634470447),(823,3481873),(824,3547409),(825,14499591230488700059682),(826,1040449725382910154),(828,118477903405421912725274630),(831,3449113),(832,3547417),(834,3416349),(835,3547421),(836,3023135),(840,1121530462063755417),(841,3547423),(842,14647165183078376472610),(843,14794739135668052885538),(844,14499591248083033849922),(845,14757935753601934344246),(847,11806208973589042167833),(849,100949475383920686996774982),(851,3350823),(852,932332544577454225),(853,7822338331537795268742),(856,3481903),(859,58034896418086111723847830),(860,101167351906343),(862,3383611),(863,827042477460455760500823244872),(864,106115154485408),(865,1059731987518848873676346228762),(866,932333094467453063),(869,3350845),(870,80273610948675),(875,3547457),(876,3187015),(878,3252597),(879,14647165200672710262850),(880,3285319),(881,14942313105852063088706),(882,15052993570294320398402),(885,58034269170230913495998497),(886,1035908187906162790),(888,9187564044322335940742),(889,386271750590910757777290158094),(890,3023183),(892,3481935),(896,1080959577744744497),(902,2434136767347830231678982132613144),(904,3383643),(905,2842911),(907,3514715),(909,1040449725516931207),(910,80273610948722),(912,9150666051479267893455),(914,279807093454708262015361998880),(915,932333094467510411),(917,3383655),(922,3383659),(923,3416427),(930,1080944184179867760),(932,34156139369243293977493518),(933,1884374),(936,3416435),(937,98967590600818),(938,616568195125877223662843969680),(941,2842959),(942,824256598411174023),(943,1026919683100868776),(944,11806208973589243494429),(946,1040445877024571527),(948,711654512695713825),(950,1035943925054292115),(951,1121523315305160857),(960,24181431311148993462222862),(968,684627416971264024),(969,14564352146),(985,1508723469435748366),(986,1121523315976560841),(1002,23879015370781403396653070),(1003,1044962122311327951),(1013,1121528809910419486),(1019,15503769766),(1020,8523373161384344993938),(1022,819735405792378934),(1024,130872714015405558066536474),(1025,864771402066083904),(1026,1040449725382910156),(1028,927840490828922958),(1029,1035937327380496551),(1030,8486331036855224877224),(1032,80273610948698),(1034,80273610948704),(1035,8486326530506415587462),(1037,114363102494918),(1040,14564352151),(1042,16712081601),(1050,117658482778198),(1051,100067437764751),(1052,1589832797848731696),(1053,972895730972352647),(1055,1040449725315375251),(1056,1121528264047395029),(1059,932356736584630410),(1064,14362787926),(1069,9187527987483609186358),(1073,2031798),(1077,824246703410520199),(1083,8523364136589750165661),(1107,7932924198398517813393),(1117,9187518998431128805529),(1122,8855369510467901980814),(1125,2031830),(1143,10552240204141474078734),(1154,2031846),(1161,783705507583754289),(1162,1639370194860736556),(1163,1080969473349263407),(1164,12322934001327489499206),(1165,125359158403281),(1168,3383583),(1170,19647258394225192691089440),(1171,69823878766430176404488331),(1172,932357836364963985),(1174,1292568830941724704),(1175,52782665293851),(1176,1026940026482163865),(1177,3383599),(1178,12986944725439260139551),(1179,126450682552347),(1182,1040450275608510671),(1183,8855473062466563088465),(1184,788217906391629963),(1185,118207567044691),(1186,14429577351),(1187,105563317993505),(1190,8412692695292820635790),(1191,136355885293748),(1192,1026937277300465809),(1193,576949579437753854169768378502),(1194,11806425149669892284448),(1195,1080949679992873053),(1196,2482463),(1197,8855301932278463569979),(1200,12987016787981636935697),(1201,105563720744993),(1202,10551947470165694996494),(1204,34155991763778153507848224),(1205,564549020739889268130908872841),(1206,11142315338119512449038),(1207,105563720646689),(1208,932354531118497878),(1209,968374535870169230),(1210,34156139337730741036646417),(1211,136903627759817),(1212,132506722082992),(1213,118211527385238),(1215,72846267160992591470190726),(1216,571993284664942018605995933830),(1218,19647258443765338347929626),(1219,1121528814205984944),(1220,8523422700980246069390),(1221,1044962122311065775),(1222,559606930624056423382736355374),(1223,1121523864993988761),(1224,10219946622982417875010),(1225,968380033428299918),(1226,1085494517682217105),(1227,963850593868234838),(1228,3514721),(1229,2892097),(1231,11806425149670160719904),(1232,3579078221848289452046),(1233,2892123),(1234,27808651491857247890653210),(1235,3416379),(1237,34154552733070276633559054),(1238,3547439),(1240,55314223010125689078906904),(1241,106114617548960),(1242,1040432131183337622),(1246,932341891634380959),(1247,14315123807345938333762),(1248,720663362091032723),(1249,864776896872423488),(1250,1589797059895279630),(1251,29319845722916825407553568),(1252,7084265876919165763648),(1253,824241204979908742),(1254,114363102224523),(1255,788217356300238987),(1256,932341340804694166),(1257,16644571200),(1258,14362869824),(1259,1753184),(1260,1035908187906162743),(1261,19647258394225192422604814),(1262,3383631),(1263,2892111),(1264,3416411),(1265,1040449725382910094),(1266,2744607),(1267,24181431293125797785845777),(1269,927847086958428193),(1270,1040432130981970062),(1271,62871780463815627174445190),(1272,8486367051903113371681),(1273,1035913683047817277),(1274,85769557909565),(1275,19647110820264355939139598),(1276,14508844000472858901004302),(1277,923333041904107668),(1280,69823878608786598065922194),(1281,16443138194),(1283,1035914786183626779),(1284,16711983288),(1286,1950091627960090650),(1287,8855414550312466382990),(1288,3481969),(1289,131955691233424),(1290,11806208971939372072977),(1291,19647110820272602746191886),(1292,968361341596418201),(1293,7084382987553988771984),(1295,87421711687819),(1297,1884250),(1298,11142315338119445266446),(1299,19647258394225192691040270),(1300,9150512881256066572303),(1301,96218408665226),(1303,136351119769643),(1304,1085492868750647503),(1305,66497856824778177679360139),(1306,1080943079768596527),(1307,1040449725315760270),(1308,118211594215559),(1309,96218407903275),(1312,927820695726317583),(1314,864749956622573611),(1316,9187577558973267247304),(1317,69519986919886462005698694),(1318,515043509754858294182025461899),(1319,824246153117777944),(1320,12987016787981636993041),(1321,5866771764703841624203),(1322,136905573990569),(1323,118211594494102),(1326,27808651491856696322809878),(1327,2398346971400487747601),(1329,123616834470152191827386402),(1330,10551947470165694996502),(1332,118207567044679),(1333,29319698112917294823981078),(1334,29319698112917294823981070),(1335,1121523862846480534),(1337,7932924206644854997131),(1338,1040449725517127830),(1339,86445796872598936122286102),(1340,114363102093451),(1341,240188176272918688670088126495),(1342,29319845736440270149648410),(1343,932332544308986001),(1344,29319698112943136233275424),(1346,13577312604388730871887),(1347,1085494518957400233),(1348,1035925232752582790),(1349,9187577559523492823249),(1351,118761685926023),(1352,103916131229846),(1353,1121502422705299616),(1355,34156139369260888311283782),(1356,1884342),(1358,8486497687085747134664),(1359,111225344855148633803726895),(1360,75264044855604722401665196),(1361,1562802403186180128),(1362,824256049930616982),(1363,116010826260627),(1364,1121523315976634537),(1365,1121528813870096557),(1366,1121523315976364201),(1367,8560329705974331457736),(1368,1121530463808970968),(1370,94904624852840169098043423),(1371,1080992019110232231),(1372,65289927079803932852248712),(1373,1121528814205984976),(1374,720663361956790411),(1375,10551893412126692425745),(1376,827009236169709322316370542671),(1378,1121530462130938039),(1379,1080977169931051089),(1380,1121502422705086617),(1381,69521130771167260804972683),(1382,8486466158589753524424),(1383,824246153520562329),(1386,968361891486376071),(1387,72542670448848202592682128),(1388,8486470661086043586694),(1389,34155991687204313848217632),(1390,869298094457725081),(1391,544757697290793403921059741836),(1392,7637740263871517638790),(1393,901329760518984575619112189995),(1394,29319845722916825407553565),(1395,15975290227836303171606),(1396,972895731106177177),(1398,927847086018904097),(1400,118761685942470),(1401,1085494518957662409),(1402,15571148998),(1403,1121523315976626377),(1405,132506990485680),(1406,1085495067505336465),(1407,972895730301067417),(1408,972895731106373779),(1411,297137347494716228791800496162),(1413,70124486732194071539032209),(1415,122105197422654854925770786),(1416,1040450275608019079),(1417,29319845686869884500394006),(1418,828762947421692051),(1419,14430118089),(1420,127008090284233),(1422,2398328957001978265617),(1423,1121528812259319953),(1425,1040450275608092807),(1426,1121502422705299632),(1427,9187564032779745624237),(1428,100616455241874),(1429,127005875232903),(1430,1950160347839463456),(1431,1121528812594897041),(1432,1121521666105204940),(1434,1040450275608289415),(1435,8560329705974532849870),(1440,9187518998982964994201),(1441,9187564043225576104141),(1442,136904768413877),(1443,10883876259756947619846),(1444,7674638247921580048399),(1445,1121515068766740661),(1447,1121528812863414441),(1448,1121523315305275561),(1449,65288746528717261354746001),(1450,9187577545775973195927),(1451,932353985255563403),(1453,9187505488183344824504),(1454,819705165262708790),(1455,34156139369260888915304480),(1456,9187564043226314367183),(1457,824246703410593939),(1459,14564319433),(1461,136903694680245),(1462,72846340947973834312122568),(1464,1121523315305357481),(1465,824246703410585742),(1466,932333094467453073),(1467,12765583798204147130397),(1468,136354878177310),(1469,116009685147786),(1471,1121515067826962569),(1472,819754099772031030),(1473,1085463729074946190),(1474,932356186829086859),(1475,8486322025257252274310),(1476,130303940485286),(1477,1085463728604979342),(1478,1044962122311000233),(1479,936862535235526815),(1480,29319698112943136232964110),(1481,869295895300268189),(1482,7121294492848293650486),(1483,8117414157133615882380),(1484,1040428282691272873),(1485,1085497266528559277),(1486,10551893412126692392977),(1488,968388282986668167),(1489,972895730300936330),(1490,9187577554575086510284),(1491,968389931650171026),(1492,98416425255046),(1493,8486470663288824971398),(1494,16616688737389691836617105506075492358),(1495,9150562458240732831905),(1496,1040432681274695830),(1497,788210208669253766),(1498,7933036814229268979851),(1499,864774697849143329),(1500,52780517941291),(1502,7711671320714378879023),(1503,968361891486474387),(1504,1040455773166624934),(1505,69823804979453883109982342),(1506,8486326528305781686406),(1507,15369437304),(1509,125908511481958),(1512,8486326528305781686415),(1513,127008760782983),(1514,972895729025728659),(1515,8486452634044761030790),(1516,127008023109798),(1517,6752224487990373728342),(1518,702640713217318928),(1519,1121528813870399654),(1520,10551893420373096783894),(1521,500915584819723041118006952914951292125218),(1522,131957301805227),(1523,1035947225669755014),(1525,927828394320977935),(1526,13577312602188029493265),(1528,716156463526002742),(1529,1067478468093370536),(1530,4868288383930912223795388795322395),(1531,7600923336362504347663),(1533,927794302950825999),(1534,8412584591307564245134),(1535,68915892971992665942253714),(1536,788217906391621767),(1537,8412526042313250930856),(1539,810742502202261534),(1540,864790096045736000),(1542,8523413693231168536710),(1543,824254950418817166),(1544,87421443252359),(1545,824250002012627091),(1546,1026919682631098536),(1548,337598494068871011620261965120303181004944),(1549,1099008066215911581),(1550,8486466158036507517062),(1551,824254949143756935),(1552,136903694655641),(1553,83572547919905),(1554,12322906976431257542726),(1555,12322906976431257542670),(1556,7932924197847889428614),(1557,64986515114354248252702858),(1558,75264155684704447117074579),(1559,510083890325488161882828259462),(1560,864776900026572833),(1561,6715263404610951700495),(1563,65289927304997658451706002),(1564,1040432681274704047),(1565,9187577558973266985127),(1566,12987016787981905813536),(1567,96768768704678),(1568,65289410570967669760229521),(1569,12765628834750780792858),(1570,15436333086),(1571,7932924208843878195342),(1572,132506722214096),(1573,131957033476281),(1574,126454441336862),(1576,16175112400),(1577,127008761110697),(1578,1121526065158389941),(1579,1121523315976298665),(1580,4787193422950786419168146399404172),(1581,10551749296938616537105),(1582,1099008064873668765),(1583,1121502422369714342),(1585,1117024664621293736),(1586,1121523865061171383),(1587,8855121781696299016225),(1588,911196412064095052748571549750),(1589,16443400371),(1592,83570534850647),(1593,106115221545133),(1594,96768768655499),(1595,101167352152230),(1596,75264524642109967430238414),(1597,932357286340444298),(1598,98967590600800),(1599,74962256293718159898493070),(1600,64986219880867479893917830),(1601,75264635363083714307678358),(1603,15436529779),(1604,8855364996965891448886),(1606,7121262966551994310710),(1610,100059182391339),(1611,105563720335393),(1612,106115154485424),(1613,15906463915),(1614,105563720204321),(1615,711654509138894875),(1620,8486470661086043488339),(1621,264946977058585738679398121486),(1622,8486150854381987700785),(1623,16175112368),(1624,648571128201469967),(1625,1121514516997619865),(1627,824246703410618515),(1628,75264635363083714307678375),(1629,7084252339176946802713),(1630,240188176272882659873069162527),(1631,75264487744095128357609640),(1632,828762947488833683),(1633,720663362090942603),(1634,1080977166776877137),(1635,869298093920854161),(1636,824246703410593945),(1637,828762948831158441),(1640,12765628834200420999194),(1641,1121523863249158325),(1642,927820695659610193),(1644,828762948898177171),(1646,127558852468911),(1647,564555066033151200969620537478),(1648,75264155693717694021492940),(1650,824250001945411719),(1651,72543556027690973073178768),(1652,13355924648408021327914),(1653,58034306108762754844328078),(1655,48060594291948071934803992),(1658,62871780364736984255660168),(1660,124806650757288),(1661,1026919682631073959),(1662,8412526040113757872262),(1666,1012654900665982928595003260938),(1668,1085463728873414798),(1669,12214755418),(1672,968375087236792467),(1673,1040432681274720431),(1675,8523364137141049614495),(1676,1116979577060073505),(1677,819741997962543137),(1678,8892357563211104788625),(1679,126453636219014),(1680,15435980858),(1681,1884218),(1682,12214755424),(1683,1491040),(1685,16643940442),(1686,16643940448),(1687,2031712),(1688,100952906816085069752877070),(1689,2031706),(1690,225322920576877649162462814222),(1691,16711983320),(1692,8486213926217247629345),(1693,4685689757393953241241532473016346),(1695,6936696433977169379421),(1696,828762946549137542),(1697,7600923328665922953231),(1698,69520355917831526730317998),(1699,10551749296938616569873),(1700,86441553675605619815735313),(1703,529886699713699103678827380822),(1704,616563963442885807079188152454),(1706,747804643539490373091471999016),(1707,411078048925814595148352666896638757109794),(1709,932341891634380939),(1710,1121502422705283232),(1711,1121530463808970936),(1713,13577312602188029632529),(1715,123314123386407213708361757),(1716,1080962878159519856),(1717,927827290380263451),(1719,9187582063122516156623),(1720,1360184397399375886),(1721,122406174417886809864421391),(1727,11585037196439035723823),(1728,100616455241785),(1729,6491118844266153468700924303376398),(1730,1121528813870317752),(1731,85769558171741),(1734,819705163584626715),(1735,264946673867810079443064709137),(1737,122108185952827929656680482),(1742,1121528813870252237),(1744,1026919682966642856),(1745,100066162270238),(1746,12215107614),(1747,10551803340134145040398),(1751,136347495292971),(1755,131948911910955),(1756,1080963428250927248),(1757,927828388549615631),(1758,15435980906),(1759,98967590600794),(1760,10551974491763392094230),(1764,864774697848676383),(1765,711652310518341665),(1771,69823878775441777262977166),(1774,136903694672053),(1775,7895891089862395871265),(1776,54408008319310178454085665),(1781,8855139800492855271457),(1782,103916198355110),(1785,6789212565475876470904),(1792,8892371093253386789040),(1796,10552186154348875866134),(1797,1117012018358452376),(1798,1884281),(1800,136349106462736),(1802,927820695726727249),(1803,10552618535647231336462),(1804,8486452642841458229398),(1805,69521204589655556948672646),(1806,127006546518185),(1807,136355548913776),(1809,16644685902),(1810,131956831314032),(1811,15436726350),(1814,1040450275608486038),(1816,1117019716349190310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394490 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1422f850d16b5 0x5c404f83790926 0x109c24f8433116e 0x11b406080d70dc6) (w 0x23e42b585670932 0x37447388a311ee 0x218403881490f5a 0x1c7c346867f0002)) (q (w 0x4a401281c51242 0x134482803b0366 0x1b8c2d783f68183 0xde410f86350c62) (w 0x208c45188f711f2 0x14640d98129004a 0x82c47385250a52 0x30407b83c1121a))) (q (q (w 0x218403881490f5a 0x211401d81bf0002 0x35e0268905005e 0x27c2f782890681) (w 0x239c24c849b116e 0x23620c4c20b07a2 0x239c0c485690aa6 0x248438f815701ba)) (q (w 0x6cc0948025038a 0x3dc1e0890d05d2 0x1c40a487ad0182 0xec0df800110c2) (w 0xb220c4c02f108a 0xcfc3a985d100ea 0xed40c483630ca6 0x24345a780d707a6)))) (q (q (q (w 0xba41e082ef05d6 0x2414060851901ee 0x71449086cf009a 0x3740a487ad004a) (w 0x208c45188f700e2 0x82c473800110c2 0x6cc094802f108a 0x6601d81bf0032)) (q (w 0x12b4012c24f0dc9 0x1eb407b856b0ace 0x443088a30292 0xd0c32981bf11ce) (w 0x208c58e89f904d6 0x297c1798127054e 0x248438f88f70416 0x643c48087038a))) (q (q (w 0x6cc094802f108a 0x104c29f404d8076 0x13cc0b08e1500e3 0x357c1c3856b0b32) (w 0x182c01c85a51b0a 0x134464874b1196 0xde40df88e70002 0x714490871f048a)) (q (w 0x9ac1a186730d76 0xa9c58e808713f2 0x297c0d982f3024e 0x82c01d80190f12) (w 0x208c01788450252 0x3dc01f404d91ee 0x239c47b8a51095e 0x297c1a18127037e))))) (q (q (q (q (w 0x2c7417989f904d6 0x1c7c347866f0416 0x1e2404381c51242 0x4a401788450032) (w 0x15aa01fc03b0366 0xfcc1fa84a900ae 0x1c7c01f890d009a 0xbcc04381c51242)) (q (w 0xec0df80190f12 0x82c47381290366 0x2eb200cc02f108a 0x3cc029802104d6) (w 0x7140e182d305a2 0xee1a18693135a 0x23241c389891c19 0x191435d81350256))) (q (q (w 0x23dc47c864d0ce6 0x6400088231146 0x13635c82cc807f 0x21140008861054e) (w 0x242202bc019005e 0xbc4228075852a 0x9ac166887b0183 0xf5c4d6802f108a)) (q (w 0x21ea06bc20b0dae 0x193453580dd8326 0x22dc02b80d7007e 0x2140488097011a) (w 0xf541bc83430076 0x208c45188f707ae 0x1b5c01788450416 0x239c2b58729135a)))) (q (q (q (w 0x232c2d283da824f 0x14e41be41359312 0x3a423b84050512 0x43c1ed85ed0822) (w 0x2e8458f8493092a 0x23e409a874b120a 0x1e2425d82e90032 0x82c017884505e6)) (q (w 0x43c0428470821f 0x4d610588e710f6 0xd1c0b9842d0079 0x19ec09b837f07a6) (w 0x1914004865f068a 0x3cc282802300aa 0x2f8427f84890386 0xbbc09a88b7012e))) (q (q (w 0x1a044ee812705e6 0x1ca438f86d70d26 0x208c45188f70ad6 0x211410588e70002) (w 0x202c1ba4023805e 0xdd443040558a2a 0x364a093c0190002 0x16a426f87530dc6)) (q (w 0x17bc2e885cf080a 0x23dc47c85ed0516 0x211410588231146 0x241409bc2e9005e) (w 0x2cc45a584048313 0x6ce2e885cf0ea6 0x17bc2d785b10bda 0x23e40c484410e96)))))) (q (q (q (q (q (w 0x385424c800110c2 0x8c45b849b093e 0x6ca0c4c2e911ce 0x16bc000886111f2) (w 0x194c01241b38b62 0xf5c1ea834311ce 0x23dc45188230416 0x244429c8c20843f)) (q (w 0xe041c187530f5a 0x93e10588f904ce 0xf5412781a9043d 0x6720d4c20b07ae) (w 0x1a0c3728d670aa2 0x14c004c0090ca2 0xb444b680f30042 0x24cc5f081c305a6))) (q (q (w 0x24240d486cf1242 0x228c47b85d10b9e 0x211404b88e71046 0x14c328419d805e) (w 0xb4c16880f30042 0x24844998be10386 0x127c0ce4021812e 0x239c01188b70936)) (q (w 0xce450140538312 0x190c2f683731a3a 0xf541bc83b501e7 0x443088f907ae) (w 0x6762a780190416 0x67436780210049 0x208c45188f700a6 0xbc4228e150932)))) (q (q (q (w 0x8c45b849b093e 0xf5a010c18911ce 0x271c39486d70076 0x25c0c480210ace) (w 0x208c45188f7116e 0xbc422820b11ce 0x193406e81c08043 0x24404680d7007e)) (q (w 0xd0c01d8057010a 0x4d44e383d706f2 0x1ca436b89ad0d26 0x208c45188f70ace) (w 0xbc422820b11ce 0x90c67040258042 0x357c6c284f30b9e 0xf5c1bc88f91576))) (q (q (w 0x3cc4f740538416 0x1eb449884770836 0x19d420c83850a2a 0x23e402988cb1222) (w 0x64017800110c2 0x153c01080230932 0xf5c1bc87f3004a 0x14e10583d5076a)) (q (w 0x190c312883b1c35 0x2cc431a40d78bd2 0x23e406b81b30b9e 0x64017800110c2) (w 0x14c06ec9050e96 0xf5c1ea8379076a 0x8401184990416 0x14e3f980250a9e))))) (q (q (q (q (w 0x35c1c5839507b9 0xbc000886101ba 0x35e482874b0032 0x1d4a06ec5d11735) (w 0x21842f485b11522 0x3ce06e80190002 0x6cc2e786411749 0x1d2c48280d701e6)) (q (w 0x1d4a06bc54f11f2 0x17445a28243155a 0x2f62079cabb0b4a 0x21141b382d3048a) (w 0x3cc4654135805e 0x1b3c49980d7026a 0x1264000886100a6 0x1fcc01280210046))) (q (q (w 0x110470088ca804b 0x49c3158e1a80a7 0x24140db85ef04c2 0x1e2405280530e96) (w 0x9417482f3021e 0x23e401184990042 0x2114105800110c2 0x863f98019005e)) (q (w 0x145428984191c31 0x64017800110c2 0x8401c88c90a32 0x9603e80e88047) (w 0x108c029c5af0bdd 0x1d4c5bf80250062 0x202c1ba838b072e 0x2d3c00c83d10a2a)))) (q (q (q (w 0xba40008861120a 0xbc42282f30f12 0x8c01c88c90416 0x152018c0210a32) (w 0xc407b87ad072e 0x44308905169e 0x232428c8019005e 0x2c2a018c0210072)) (q (w 0x15612a85a90726 0x242443d800311b1 0x160401188b70fe6 0x4018802f108a) (w 0x31746c385688007 0x2bec1b285d70e3e 0x146400c88e7130e 0x25c01080391192))) (q (q (w 0xbc4228023116e 0x8f400184990fe6 0xec37e40318ba2 0x1b3c27f83d707aa) (w 0x23dc28a8365080e 0x6410588231146 0x25c01c88c90a32 0x1f63f9802f108a)) (q (w 0x236458780c30dc5 0xd943a9871f067e 0x14ac29387ad00aa 0x23dc01880fd1222) (w 0x443088231146 0xe4464851911ce 0x137c17487f3012e 0x1f41798789097a))))))) (q (q (q (q (q (q (w 0x8401188b70932 0xc105802f108a 0x26843e7403191f2 0xe2c3a988d918ba) (w 0x239c2ff86311516 0x44308b4f0932 0x12fc25e8031120a 0x126403e82f30f12)) (q (w 0x8c45b80970006 0x23e43f980210a32 0xe01788450416 0x443082351191) (w 0x386428940218a32 0x1563a580318a2a 0x44308019005e 0x136c008844681af))) (q (q (w 0x23e407980fd097a 0x35c00c8513005e 0x1bca074c00110c2 0x7f43c48a4105e6) (w 0x244429587ad0406 0x106448488d901d2 0x2c8c28a8513058e 0x239c28c80d70042)) (q (w 0x6401788450416 0x7fc70a40218006 0x115417f8a810f9e 0x242446c88b710f6) (w 0xb1c2038419098e 0x239c59185150a26 0xc06b80210032 0x1ca436b8a1481d3)))) (q (q (q (w 0x12f41bc856b0f12 0x3cc6c280fd0932 0x23e406b80e91196 0x82c473800110c2) (w 0x35e010802f108a 0x3a655d82c10881 0x43e006876d1755 0x218400c802f1789)) (q (w 0x136c51c41278002 0x218400c81271652 0x35c482852f0002 0x18ac40641278e96) (w 0x28c419c85e90b62 0x49c006810f102e 0x24142978b310b9e 0x6401788f90e96))) (q (q (w 0x49e06b800110c2 0x5aa09ac4550f01 0x12f448488d91482 0x218447c80f30932) (w 0x22dc01788450002 0x14bc4bc8b4305d2 0x35c47c85a51662 0x290409a4189824e)) (q (w 0x7f460c88b71c2a 0x13943e7887703fe 0x218410588e711f2 0xbc42282950002) (w 0x126c09b413590f6 0x11545408499093e 0x29d428b88b7080e 0xbcc3c4801911ce))))) (q (q (q (q (w 0x23641218af3026a 0x49c43d81891212 0xbc42280030042 0x80c2a041378416) (w 0x1e2409b84e9058e 0x2364579813505e6 0x2cac0c482431212 0xbc422820b10f6)) (q (w 0x8400088610032 0xe001812701ae 0x26b41eb82f11b01 0x38542b587290dae) (w 0x4430801911ce 0x1e2417981270042 0x4d6105802f108a 0x4de465824318f1))) (q (q (w 0x26541ed831b0ea5 0x4de46585a5026e 0x13cc3948b2d1abd 0x3cc24c8a310ad6) (w 0x4dc3c4813505e6 0xc46585a514de 0x23e401080d7024e 0x82c473800110c2)) (q (w 0xe00c802f108a 0xfcc010c2951229 0x2c1c6ab887b0e7e 0xd0c13982b10d2a) (w 0x1b5c4d683d707aa 0x29442a489750e52 0x239c000882311ee 0xc48683c10416)))) (q (q (q (w 0x35e2c0802f108a 0xe5c1ba82550aad 0x64000886118e2 0x38b446440f38a32) (w 0x35c28c80f3024f 0x276a079c61d0032 0x7f40e889f5010a 0x82c19d8cc1162a)) (q (w 0x2114001890d0782 0xdd41228373005e 0xe5c00088610032 0x4430803918e2) (w 0xb2403780c8826b 0x355c5f1828d0872 0xf541a18273076a 0x26b43388a1107ae))) (q (q (w 0x1ca439185c50dae 0x12bc528854912ea 0x4d4093406f854a 0x3cc11e806f0a32) (w 0x441188f70c3a 0x24341e0801911ce 0xcac3c48581108a 0xbc001820b07a2)) (q (w 0x32632b862080df 0x9cc499874717c5 0xdd417682f1086a 0x6400088611046) (w 0xf5c1a183790b02 0x244403782fd07aa 0x239c3c484af0192 0x2114001890d0782)))))) (q (q (q (q (q (w 0x32406b820b005e 0x82c4738789095e 0xbc4228003121a 0x1d0c010887a80df) (w 0x355c5f1865307e6 0x177c1a182730562 0x26b450883d707aa 0x15ac39487230dae)) (q (w 0x441188f712d2 0x24341e0820b11ce 0x35e01788450006 0x1fca079c273160d) (w 0xcec55a81090d52 0xcc443d823d1212 0x49c30085b4824f 0x1714321837311b2))) (q (q (w 0xf5c1bc80f30bba 0x1ab449989a70d9e 0x82c00088611046 0xc48683c10032) (w 0x1bc2c0802f108a 0xa5402641279222 0x6400088611212 0x21ec01788450782)) (q (w 0x139c4c88118809b 0x5c40b988c9025a 0xb34042826d1312 0x242414a896d1aae) (w 0x25543d686d10cfe 0x49c0268379072e 0x208c45188f711f2 0xf0400c800110c2)))) (q (q (q (w 0x129c255802f108a 0x160406b84a1116e 0xed4001890d11ce 0xedc1dc83bb13ea) (w 0x153c488820b10f6 0x46612d8d5681af 0x1b5c4d683d700ea 0x208c47b80d70e9e)) (q (w 0xbc42283c10002 0xee4001890d0b02 0x35e105887b076e 0x26b41eb83790099) (w 0x35c2b387290dae 0xbc42283c10416 0x136001890d11ce 0x13c07a801d066d))) (q (q (w 0xec41d68925144e 0x441188a30182 0x267c36786bd0782 0x2114001890d0416) (w 0x745a340c1805e 0x289c6aa804f01ea 0x1d41d883ad124a 0x208c45180c1045a)) (q (w 0x1af449983c10002 0x2434105899f0d9e 0x21ec01788450006 0x1c8200ec581009a) (w 0x128445b804d8486 0x7430e86211196 0xc486820b11ce 0x22da00ec02f108a))))) (q (q (q (q (w 0x195c46584a11c5a 0x211410588e70c3a 0xc4868019005e 0x1afa027c01d0a32) (w 0x15644ee872508d6 0x14a42928099065a 0x7fc10187cf0f5a 0x1a6c28986e1058e)) (q (w 0x228c47b84fb1646 0x1bc2c080190416 0x1f402789110a32 0x7401788450782) (w 0xc48688e70942 0x2af466440758002 0x31c41cb8203059e 0x128403e80751192))) (q (q (w 0x64473800110c2 0x2114001890d0782 0x244400e806f005e 0x29fc638404f809e) (w 0x22dc71688c90072 0x1bc00e8519009e 0x1464018401d8032 0xbc00c800110c2)) (q (w 0x152018c01d0e96 0x44308019003a 0x161c4e24039805e 0x13e4b08549010e) (w 0x1b5c1eb803b07a9 0x64c32c81c08077 0xb34326803f0d66 0x228c47b82950772)))) (q (q (q (w 0x24341e0820b1046 0x15601788450006 0x12ac037c1510381 0x7742b5822f007e) (w 0x19fc32c89990e8e 0x1abc35989330e6e 0x208c45188f70d5a 0x240c018804f010a)) (q (w 0xc48683c1003a 0x2114046809111ce 0x82c1c0837f005e 0x159c0d5850280eb) (w 0x1a0449087290382 0xf4089816d0cfa 0x198c09984ab0dca 0x144329822f007e))) (q (q (w 0x91402a807500ae 0xde41bf838106ea 0x228c47b83d707aa 0x82c00088611046) (w 0x23404884650032 0xc43d6804f1212 0xc48683c11206 0x2cc4473802f108a)) (q (w 0x21448288f90072 0x1ba028c01d0e96 0xdfc1c0822f007e 0x82c41188a311ee) (w 0x240c018804f010a 0xc48683c1003a 0x2114046809111ce 0x4540b94055805e)))))))) (q (q (q (q (q (q (q (w 0x8bc33086e5007a 0x2446b986490ca2 0x3bc0e0403d811a 0x177202bc12b02de) (w 0x924205858f0b72 0x192401e86e90b42 0x15ac255805500ae 0x19fc508899903ba)) (q (w 0x2484499872b0e6a 0x1b3c36886d30daa 0x244046890900a2 0x208c45188f7009e) (w 0xc48683c111ce 0x240c30a802f108a 0x11943d68031090a 0x1d2c47c80391662))) (q (q (w 0x361a01ec01d120a 0x159c528878903fe 0xc4001890d11ce 0x2adc537833a809f) (w 0xde41ba8373162a 0x13c39486d707ae 0xf43f98973039e 0x82c0008861010a)) (q (w 0xc48683c10032 0xe4299802f108a 0xf600e89050e96 0x14636b89ad1b05) (w 0x1e24054804f039d 0xf4028872914a2 0xbc42280190782 0xc400088610416)))) (q (q (q (w 0x13e4738003121a 0xf041cc829510f5 0xbc4228003121a 0x4bc0cb803e80ab) (w 0x91436389f9077e 0xe040d583750d2e 0xf5c1ea837906fe 0x7743d6882311ee)) (q (w 0x242402a89030e7a 0x159c02787f3003a 0x1d3c47380310e52 0xc48683c100a2) (w 0x82c01788450032 0xfe01e800110c2 0x4bc09582970011 0x24cc0e282d112da))) (q (q (w 0x15401f86cf1242 0x208c45188f71212 0xe459884650f5a 0x74482874b11f2) (w 0x1ca42b584ab0ace 0x641e0803d00a2 0x2184105802f108a 0xc48680310002)) (q (w 0x2602787f311ce 0xa4c26a845d0a99 0x66c69a855100aa 0x1c74076887b11b2) (w 0x1fcc004809f014a 0x29442558789009e 0x1c64394856b0ace 0x2cc4232803d00a2))))) (q (q (q (q (w 0x218447b88f90072 0x6410588e70002 0x2114001890d0782 0x1854482874b005e) (w 0xc4242801d1206 0x1454208826e8013 0x21840048537072e 0x1d2c00180190002)) (q (w 0xdd2004c01d120a 0x145431a843f156e 0x15aa018c537072e 0x25c01d803d8e52) (w 0x228c47b87f301ee 0x21141e0820b1046 0x239c00488b70942 0x241401887ad121a))) (q (q (w 0x64001801d0e96 0x760008861005e 0x2145208131039d 0x1ca436b805107aa) (w 0x7401c85190ad6 0xf0400488b70942 0x44308003121a 0xbc422820b11ce)) (q (w 0x304438e40038032 0x1e245298acf033e 0x7ec3f987ad0f9e 0xc0f381f903e6) (w 0x2184473820b0032 0x319406940018002 0x26225804a8007 0x205a00cc2050395)))) (q (q (q (w 0x211c24b401d8eba 0xe612c859a805f 0x153201fc0df0989 0x3c66f404f8e26) (w 0x18e424140558026 0xb6c3fb405788be 0x1d64e682a080df 0x1f61d1839d1829)) (q (w 0x17bc2e785af1599 0x190a04cc5ed0882 0x16942f28627153a 0x2afa04cc0990b5e) (w 0x1222052c48913ca 0x90c55440c18f66 0x31742ff8b2e81af 0x13c4b240ef8ba2))) (q (q (w 0x2a2c32140f58336 0x44e08481d081ef 0x21a4121866b1165 0x20cc50a86cf1266) (w 0x1de457682e90612 0x20242e88b2f130e 0x35c2d280fd1102 0x36141bc8ab10c02)) (q (w 0x173c3da86aa822b 0x33e400a8013001e 0x45451880e91576 0x3f406b857f0c02) (w 0x18dc316400f9562 0x183c3a941158bd2 0x16c42e881278ac6 0x16c4093412d822a)))))) (q (q (q (q (q (w 0x13ac5744131822a 0x17fc3188643074a 0x2b2c22f8973080a 0x4ce0578a790926) (w 0x15e2ff80570809 0x1e0c50389211a8d 0xf5c30786cf0fda 0xde41cb81d50046)) (q (w 0x2a6402b863118ba 0x7c15f831b05d2 0x8cc09985ed0612 0x16c4096813101ba) (w 0x8e62881150b5e 0x15e445860f1121 0x2c0404c40238046 0x17b45448c770eda))) (q (q (w 0x45418480231532 0x4b42f6813101ba 0x8c41d874a8047 0x18c41c58a988047) (w 0x3c01180998c02 0x238430788e68047 0x1b544cc856901bb 0x4b61e98056822b)) (q (w 0x12ec4b78499022a 0x4c61da800f0046 0x28c2099c3cd024d 0x4cc1e7823f0552) (w 0x3c011813106f2 0x21bc3b087c48263 0x183c4f94133910e 0xde4096805713ea)))) (q (q (q (w 0x28c42ff8631022a 0x12ec4b78499047e 0x17fc07b4115824e 0x34dc25b8a310aba) (w 0x3c0118131022a 0x28c42ff8a54822b 0x26401181150476 0x15fc6b74099801e)) (q (w 0x5145c18816822b 0x1d2c09480850662 0x1af432a88ef075e 0x270a096c5651242) (w 0x4b2098c13307a6 0x1f9a096c2b7076a 0x1b3c09687b10586 0x49c1e685230262))) (q (q (w 0x12ec4b78a99169e 0x18c41a88379076a 0x2642a7811501ee 0x33aa04cc023001e) (w 0xb94601836d18ba 0x2c63d40f78172 0x4b63788037024f 0x30a2098c00d19c9)) (q (w 0x4ce2308647078a 0x55410b8c1d0399 0x440098bc518ba 0x2d3c09681310266) (w 0x18c41cb838b0c5a 0x4ce0aa874a825b 0x1d7c5258c5d042d 0x2d4099801d17a2))))) (q (q (q (q (w 0x12ec51880f7025a 0x2d3c69b84b3096e 0xe2c31685e71516 0x45454c8631072e) (w 0x7600780230132 0x2b6a007c00f1c4e 0x10ec2c9402385ea 0xc0c2ef40f7955e)) (q (w 0x4ce2038598825b 0x353a09ac1d31069 0x7943f181d30392 0x377c3bd81f10f82) (w 0x214209bc135117a 0x4dc4cb8061159e 0x1f040f287e31382 0x22f46ef877b03e2))) (q (q (w 0x2b7209bc1d3026a 0x9c428817b0362 0x4dc09f8019039e 0x79444187c10fc6) (w 0x22f40fd81f11bbe 0x9e09a877b03a6 0x17ba09ac6cf12a9 0x46c0da41378b52)) (q (w 0x1f9415687ee827f 0x1f843ed87e70fe2 0xd4466941518f62 0x18b40c5863482db) (w 0x255404b827082df 0x12bc2b4417185ea 0x5ee250856a82e7 0x212a0c4c8370929)))) (q (q (q (w 0x224052418b98d2 0xf8413f8da0814b 0x59c0e5419387c6 0x15ac3378722832f) (w 0x115405240c5818a 0x1e1c48388b5158e 0x6a65e989ec833b 0x6ae0a781570e89)) (q (w 0x6c646b819b10f1 0xb8a0d9cdc9110d 0x1f5c51b85e700d6 0x6de0568155176a) (w 0x227a0e4c2f50599 0x7561f483ed0b7a 0x31020eec60f0001 0x2edc46641e58412))) (q (q (w 0x604066817e840b 0x82e04b848c819b 0x1d7a10fc1e318b5 0x77c0d9422d8612) (w 0x6ce18987a30fce 0x56a11ac6110001 0x239211ecb310a72 0x13b426d42498a96)) (q (w 0x2b1c66a88e4849f 0x97e1c88c7284b7 0x238c133c4550181 0x9b6252848a84d7) (w 0x2f9a137c43101e5 0x31cc6f942718a1a 0xdcc6418251069e 0x34c1c8861d06ea))))))) (q (q (q (q (q (q (w 0x97e12f80d284eb 0x94465c86011011 0x94612f80d30722 0x18bc22487f70b65) (w 0x2ffc108834f0652 0x4141c88a090616 0xf7a12fc0d318be 0xe44128825f1bda)) (q (w 0x32e2128c27501a6 0xe441ef8ded0c76 0x339c4e6425f81a6 0x283c01a84190442) (w 0x56a13ec17505ce 0x2f0413e80350172 0x5d422485b30b36 0x4145498211168a))) (q (q (w 0xe4462f8ded18ee 0x2ff20adc24301a6 0x56c65c82db0c02 0xc4406983911412) (w 0x9d4128825f0616 0x125c239849482b7 0x18bc2c88a0e84a3 0x97e0698391158a)) (q (w 0x13cc5078dd700e1 0x1644462407182ea 0x97c03880030b56 0x33f415e83171526) (w 0xe44504826904ee 0xe1b7803301a6 0x282412a83c719f9 0xe4400183df0066)))) (q (q (q (w 0x18ec61d407181a6 0xc1ef807102eb 0x97a001c0d30722 0x22f2038c0d30eaa) (w 0x16444a682350a5e 0xe445048ac50c5e 0x25444f188bc84bf 0x282412f8603046a)) (q (w 0x1c403c80d30722 0x7c001823904c2 0x5d46a240038066 0x1f9a038c36f0722) (w 0x71c472891313f2 0xe4412a8ad703a6 0x1c404282450252 0x275a038c01f00f2))) (q (q (w 0x27c03c8815029e 0x34c019800300e2 0x27c5d44003803e 0xe4463b4071805a) (w 0x4ec6eb85b282eb 0x18bc10783f907fe 0x8441a78a93047a 0x2ea40ba823908b6)) (q (w 0x1c408283911412 0x37b4549413b98be 0x71e1c8820702eb 0x3720bac39102e9) (w 0x37b459280df0eca 0x1c40e3813b02ea 0x34c62f80790722 0x2c946dc8c7680e3))))) (q (q (q (q (w 0xc03880d30722 0x34c1c88ded003e 0xaf46f940038006 0xf9413b8ad680e3) (w 0xecc0c888cc81bf 0xa5416686ad134e 0x4ee03c87c511c6 0x91406f89130402)) (q (w 0xc1b9833106ea 0x239443780d30722 0x2dd20bac01f00f2 0x5d60018175040e) (w 0xf9418e834b00e1 0x1c61c8861d1526 0x71e13b83171be5 0x83e1b983c71be5))) (q (q (w 0xf7c107825501b9 0xdcc1ba861d038e 0x1e406983910006 0xba409d41c7803e) (w 0x8340e3834b164a 0xcc41ba824500e2 0x34c1c8800306e6 0x1c600f807910de)) (q (w 0x1acc32c8d491199 0x244c0e9808705a6 0x1f9c03880df0efe 0x91443788e502ea) (w 0x34c1c8800306ea 0x1e4455801f00f2 0x48a001c15b003e 0x2dac1ad84f501f6)))) (q (q (q (w 0x2c92038c6010786 0x236a06fc3c7062e 0x209406940fb8322 0x164455b40038006) (w 0x7dc52786c48247 0x74c005877512de 0x1214598801c8277 0x56e2be8bf2803b)) (q (w 0x1dd20bac2f51b6d 0x1da43dd87dd03ae 0x3e412800e838f 0x293a0ebc19f0ae9) (w 0xfe420b420d9362 0x8f60df8a76841f 0x38212fc00d1495 0xaac01040e1846e))) (q (q (w 0x1c61cd80708043 0x83a130c03504e1 0x4145ea420f87fa 0x9c61c58cbe84d3) (w 0x382087c14f021d 0x52401840e1860e 0x9d628c817a8063 0x10640058dd71745)) (q (w 0x9f65e18bc117a6 0x33a2142c1910f89 0x34fa145c54d0bf2 0xa462a68547030e) (w 0x332a149cc731019 0xa5e11c80d30722 0x2f1c6f98cfb06e1 0xa6606983910c3a)))))) (q (q (q (q (q (w 0x7a091c43f0245 0xc63980df1962 0xa6214ec0d30722 0x22c3c3421d843a) (w 0xaa619487f6854f 0x34c1c88c730439 0x2dac1548270843b 0xdd400184850472)) (q (w 0xa62154c0d30722 0xe4414b82710526 0x1e406e429381a6 0xf1c14c8e1d003e) (w 0x8740698c99164a 0xaa414c421d9932 0x34c1c88c7304b2 0xa4e10e8293052e))) (q (q (w 0x233404b8bb91a69 0x14440e982070fce 0xc10e82e90d82 0xa4c00f807910de) (w 0xa740b588cc8553 0xa6406f88e319aa 0x1e4472886f0552 0x121414b8293003e)) (q (w 0x87417480d30006 0xccc0cd80a48007 0xa03cc485119a 0x1dfa001c0d3104a) (w 0x53c119407980f2 0x58c0d640d382ae 0x2e341418b9881bf 0x22a40cd886882c7)))) (q (q (q (w 0x66c66841ad8fc2 0x23bc27e81c2843b 0xa4e13b8aa48507 0x21ba14bc0610349) (w 0x1f9c45588e300f2 0x74c0dc896280f3 0xa7668c88928533 0xaa62b68689153d)) (q (w 0x1f9c466826b1155 0xabe24c80e884d7 0x1f9a15acae70e79 0x25c45a42b797f6) (w 0xc3c11642b98fe2 0xaf60ff886a845b 0x32dc4e48cc31005 0x25bc0e9813b090a))) (q (q (w 0x221c3ba81f10f76 0x13c448d8b6c8277 0x10c001885083e3 0x221c0f7877e8087) (w 0x22020f7cc310f8a 0x60215fc88f0942 0x10bc08b42c3889a 0xb1e082833c822f)) (q (w 0xb363f7816b0fc9 0x21b40c78c9f0f71 0xeec440418f8aca 0xa5445942cf8f7e) (w 0xbb66c6885285d7 0x177a096c4a50259 0x19411242ef85ea 0xbc641d8675092a))))) (q (q (q (q (w 0xf4c2b481170acd 0x1a14367871f07aa 0x45e1dd868b1242 0x1e343d181f30f31) (w 0xc2e0f587c485fb 0x2f7c4c382770499 0x1e5456487b68627 0x11544d243178006)) (q (w 0x61612e8184863b 0x307a05bc00b016d 0x8d4021425d801a 0x1d2c0ab841a8657) (w 0xbd44b44185830a 0x1dc4e6806c865b 0x1b604f8a7908be 0x5ea03bc1f90419))) (q (q (w 0x2622106c9551336 0x28bc18e432f8152 0x218ec87d1216 0xc0c44643338c26) (w 0x33e45ef43378f0a 0x179c0c4433d99f6 0x62620c87d71782 0x375a19fc2510809)) (q (w 0x9f21a2cbcb0172 0x32040e7427d9796 0xd1e05381ff143e 0xcfe20c8bcb067d) (w 0xd2e12c8b2b1819 0xd362c9832902dd 0x21416d81330915 0xd3e37a8bec8267)))) (q (q (q (w 0x1f421a8c8390ad1 0x35740c940fb81f6 0xd6e0d089408327 0x3da1b2c39706e5) (w 0x26d21b3c0e90b4a 0x5045d8436b8692 0x125c035802e86df 0xdee4208af086e3)) (q (w 0x275202fc05f06c5 0x2ea408689d30146 0x2f4c61c82a10466 0x90c4c582d900c6) (w 0x3772119c003105e 0x275216cc0390652 0x90c16c837d9782 0x274c001882f04b2))) (q (q (w 0x28ac6d080111652 0x2224629823305ca 0xc417824304b2 0xb6600189d28467) (w 0x368463a8c2b13a9 0xa1c12c88890716 0x20bc12182331a26 0x2752119c2d90006)) (q (w 0x9b20a7c003029e 0x22043ba826d869e 0x53c40180b1013a 0xd7416c861d131a) (w 0x101c4c5859d0b02 0x21412181a90072 0x8cc16f82e913da 0x53e001882f04b2))))))))) (q (q (q (q (q (q (q (q (w 0x1dd4136837d1101 0x30241168307111e 0x53c5d889b50692 0xb7c0b1808505d2) (w 0x1674203823313da 0x2224121898b0072 0x53e001882f04b2 0x2e720b1c41905e1)) (q (w 0x26fa0d4c08906be 0x1e42116c5510aa6 0x8ce50f8ad5177e 0x9b64358cb719dd) (w 0x1e5411986190f3d 0xbf46e581d304da 0x8ce61187a307a2 0x1e6400183330f29))) (q (q (w 0x224427426d8466 0x22445c42878ee2 0x1bf424542d98f16 0xbf6635851285e3) (w 0x30ca1a4c39b16d5 0xd3e001884f191a 0x164c24a85e718c5 0xdf6119879886bf)) (q (w 0x77e3b581df0ecd 0x77c0fa81e30f1d 0x78e1438d3083bf 0x25a20fac2a71169) (w 0x146424c885503da 0x18c42ce8449149a 0x1ff41ab816d00b6 0x73c1f087950206)))) (q (q (q (w 0x1edc42f81cd15aa 0x2e4c19182071326 0x25c1cd87711b4a 0x2144427834f0116) (w 0x443182350c26 0x40e04282e90006 0x7620e6c95b10f1 0xda419c815b0bda)) (q (w 0x36c06682e304b2 0x3413d804901b2 0xda407f817f0302 0x18dc16440cd820a) (w 0x28243188cfb0c76 0x33415183690672 0x9ec02480d901aa 0x44006817f0302))) (q (q (w 0x1261b4810501fe 0x235c46a82950391 0x22ec01840cd90da 0x14dc17e40d5872e) (w 0xe5c3488cb30292 0x12407f82c281b3 0xe5c6ee86350676 0x36e0fc84208093)) (q (w 0x20540a58bb101b9 0xdda082c0b3015a 0x372089c14b0226 0x2cc2089c11304b2) (w 0x22f428986b713f6 0x42408680ff0c22 0x52c06e89b50002 0xe541c580150006))))) (q (q (q (q (w 0x44c082839711be 0x440068d50820b 0x2a40cf81ee8227 0x5fe0e981cf0396) (w 0xa2a0c0c0b91311 0x189457841d988aa 0xa2e61487fc84f7 0x273a151c4990ad1)) (q (w 0x200439442a78342 0xb0e4e3856705d2 0x28dc570806b1379 0x2c5c01f42c98172) (w 0x94416481b716ae 0x2f2c20c8927171e 0x2b4008800b0b02 0xd1c3db40ad8486))) (q (q (w 0x1d1c1ea818b0776 0x74c1e8800b0d9e 0x6de53988491282 0x217c42781af0bc1) (w 0x1afc214856a835f 0xd1c12d8855184a 0xeec32687b70db2 0x1a7c1ea83810772)) (q (w 0x1d3436b899907ae 0x6dc4ee81af0e9e 0xd34429859d08aa 0x213c121885d18ae) (w 0x215c42480ad0f2a 0x13ec30988630ff6 0xf4453985810016 0x273c0a1894103a6)))) (q (q (q (w 0x6be0338a32815b 0x17020dbc23510a1 0x1fb422a8d39056a 0x183c469888b10ea) (w 0xad40948ad8856b 0x2c008806714e6 0x389c150829f01b2 0x24143a58003051a)) (q (w 0x36f42e282bb190e 0x17941088402851b 0xb94594850d02b6 0x9644c5803918a6) (w 0xa7c03180110486 0x17942ca42b58576 0x96443142e39712 0xa7c12182e305fb))) (q (q (w 0x3da191c28d0576 0x16942208ab11662 0x173c17182d70646 0xa7c14682430afa) (w 0xa1a171c6370576 0xc8e03c8a6d0c26 0x258c12d815117ea 0x14340d780e5139e)) (q (w 0x2a841a985190012 0x164c317862d00fa 0x19c00585c50afa 0x18dc31f806300ba) (w 0x9641218c5702b6 0xaec14f82d7051a 0xb8c5f2847b0c7a 0x216c5af88548013)))))) (q (q (q (q (q (w 0x74c1a3c613109e 0x146429b81591282 0x241318af10a2e 0x19c00585810b8a) (w 0xb8c5f283ff09b6 0xa7c14682590022 0x184402140098576 0xd1a004c00904c7)) (q (w 0x64c1a481d30a32 0x18fc2c085c50afa 0x2460682b50b2a 0x90c62b815b0016) (w 0x64e15d829f051a 0xd1c28c8c21186d 0x2b442543478532 0xad40c983470c26))) (q (q (w 0x2e242ca8c0d05d2 0x171462b815b0012 0x2c14685810486 0xaec14f805d00ce) (w 0xffc26d863d0c7e 0x2600882e317ca 0xb8c00482fd18fd 0xa7c031828d0486)) (q (w 0x2a8443140098576 0x262c31f857d07be 0xa34121859505ae 0xc8a056c2bb053e) (w 0xa640a8825b031e 0x273c2e7847b0682 0x2cdc194802b1662 0x218c316807d0a32)))) (q (q (q (w 0x18c02e8353035e 0x2e342c986370c7a 0x2b4008857d1402 0xa344c5859505ae) (w 0xaec14f863f0486 0xae004859d00ce 0x262c015862f10c5 0xa7c31b80090b3a)) (q (w 0xa8414682430576 0x131c10e40098576 0x2600480008057 0x18c0008a3704c5) (w 0xaec15080091936 0x19e30787c880bb 0x174323801d1209 0x18c4e685e3063e))) (q (q (w 0x173c1508c9b0016 0x17600482bb0afa 0x1745f2847b00e9 0x321a004c2bb0012) (w 0x176000890501b2 0x6e2031c0d51209 0x7a03acb97034a 0xc12c8885019a)) (q (w 0x9bc2ee407d848a 0x145c02140ad8bbe 0x4a426384070a02 0x56e11c8270819b) (w 0x30ac40880d317a9 0x2b6a0c7c2df18ea 0x63c174830704b6 0x107c4b88c4b0b3a))))) (q (q (q (q (w 0x8142ca86110086 0x34cc1c58dbf072e 0xc442837918a6 0x166c46b833310a6) (w 0x77446980010486 0x5542d38512831f 0x7c14a81710fca 0x10c4b888a9031e)) (q (w 0x16542cd8c4b0c22 0x221446b886d11aa 0x90c0ee88d306f2 0xc1cb82050002) (w 0x5c6699833310a6 0x9644998135003d 0xe5c102817100fa 0x221469988d706f2))) (q (q (w 0x234c19988530006 0x48c13d413583ba 0x14640bd88cc82e3 0x5c43eb86351152) (w 0x17142ae86430bfe 0xee41dd80ad0f86 0x25544cf869f076a 0x2bdc06c87a1040a)) (q (w 0x1d1c17a86110086 0x24cc00f89990d9e 0x90c03e82590d66 0x235c40788d10002) (w 0x2214699861d10da 0x234c19988530006 0xcaa03ec13503ba 0xdd463b82110a1a)))) (q (q (q (w 0x234c09a807d0b36 0x34cc199885303ba 0x2a44b9407d8486 0x4246098bab042e) (w 0x2ca42d385d518ba 0x554202856306ee 0xc0ad83950262 0x43078c8711da)) (q (w 0xcac29785370a66 0x175462e41318c52 0x5c60fc8232826b 0x7c3c1844f1251) (w 0xbd418188b114f6 0x1f2427282ad0aaa 0x56c1ca8563026a 0x1fb44708405190e))) (q (q (w 0x23b447f88751202 0x41e881b303ba 0x14dc299851900fa 0x4c419586290a5e) (w 0x63e0018c868263 0x4c40c9c60f1116 0x56c63b41318002 0x4c60008131190e)) (q (w 0x11540d2c4a11501 0x6e63098848835f 0x1284540861316b9 0x816199885f109e) (w 0x4692807d0002 0xf246f08c7c8467 0x74c1f083c3078e 0x184c42542338466))))))) (q (q (q (q (q (q (w 0x8e60008d2502e2 0x8cc11c82051a4d 0x312c203832906ea 0x16542cd8bc10b5a) (w 0x146419585370262 0x4c603e80010486 0x217442f86a3109d 0x7b430987b6840b)) (q (w 0x8ce001800104da 0x144c11cc53710c5 0x6403081a30216 0x8cc00189930286) (w 0x1edc0ed87d90656 0x287c56a87fc83b7 0x7dc3ec8771177e 0x218a0f0c1d303c2))) (q (q (w 0x7de1e481a7062e 0x76c0fb81e104c5 0x2fc40cb41db8002 0x1dc43db8a1f1822) (w 0x7ec0b881f31a36 0x65e0e981db1096 0x90c2e78313190d 0x139442941db90c6)) (q (w 0x14640ed885f05ea 0x215400f88490f6e 0x1edc2aa885283b7 0x63406f8dc083c3) (w 0x213c156807c81bf 0x217c06f87d9068a 0x1a4c343801b07a6 0x321c30782e90dae)))) (q (q (q (w 0x7842b38ae50e52 0x7cc43185370f2a 0x21243db83bb0a32 0x76c42a885d07fe) (w 0x2164598886281bf 0xfe470540df81be 0x1c46398c02831b 0xb1c62585ad00de)) (q (w 0x10643eb8dd704fa 0xab4263884f14ea 0x209442f885305fe 0x212428c885d0486) (w 0x1edc42a81ed02c2 0x212c431852f10b2 0x1be3078c8701be 0x6dc03782390f29))) (q (q (w 0x1c60cb885480df 0x14a06fc16b10b9 0x27740d44053862a 0x16940c541979242) (w 0xc6c2f841a98b3a 0x6840e541b7897e 0x3bc2d781b683b7 0xc2412640ef8ba2)) (q (w 0x23320dbc237130e 0x12cc2f641e1850a 0x184c03841ed8b9e 0x8ce199807083ef) (w 0xc0fb42398006 0x9b6308802683ef 0x2efc50f8ad51005 0x6cc1be888701b6))))) (q (q (q (q (w 0x1c206dc26d03a6 0x36c6118613114e 0x74c13682390366 0x9b60fc830a81b7) (w 0xdf41368cbb110d 0x36e0fb80db04db 0x18444318b3110a1 0xd0c28141f790b2)) (q (w 0x267c19682b104e6 0x1b5c2508a9f12aa 0x5ec3918a110e52 0x9c6308885084df) (w 0x22c2b589df1a61 0x160413e884f0946 0x20ac0388243190e 0x2aec643427387fe))) (q (q (w 0x2154250885f0b9e 0x321a13dc49903ee 0xffc121860f04fa 0x9ec42781f704fb) (w 0xa4213dc27110c6 0x17d42f98d7f076a 0x217464a845519d2 0x213c2b68da303fe)) (q (w 0x196c388873504fa 0x15ac394871f0d26 0x9cc3b8807f04f6 0x1c428c884910a6) (w 0x7dc037882b10aa 0xc5400d427384e2 0x153406681a484f7 0x2d740bd871f0e22)))) (q (q (q (w 0x217c2508a6b00e2 0x375c427828704f6 0xffc42c8071010a 0x21241388c870336) (w 0x146442a81f70fb2 0x2ac6eb40cd84e6 0x1284257884f0ee2 0x29b424c8d9d10be)) (q (w 0x14640cd8c87019a 0xffc42a885900e2 0x21243ec827303ee 0x2ae431885304e2) (w 0x28640fe8c0102cd 0x321a066c53d031a 0x54c3c98517083e 0x2bd20c6c0ab001a))) (q (q (w 0x3ca0d2c1d10a1a 0x10ac1eb80c50566 0x217c0c58303025a 0x214099848b0036) (w 0x284434f81a9034a 0x1c7c39186d713ba 0x213c251856b0e52 0x14643078c87068a)) (q (w 0xffc42a80710ff6 0x14dc3ca88490c3a 0x59c0fb8273019a 0x212c0ff8771031a) (w 0x316055806f0402 0x3141ad8bbf0515 0x9cc055806f031a 0x18a44a7406f84e2)))))) (q (q (q (q (q (w 0x20540fd88028157 0xbfc3e64017802e 0xd5419e40c590f2 0xc3c1848d851562) (w 0x4b606b816e819b 0x1e9412281f91249 0x2f1c47683970b2a 0x181c307885911fa)) (q (w 0xa5465782e90c26 0x15ec2bc801f11e2 0x8fc120823b1812 0x2f2c460413391be) (w 0xc5426186110c1e 0xff409985e9195e 0x4ce2be857b0802 0x22bc20384551501))) (q (q (w 0x2f2c2c9851901b6 0x23044768ab1072e 0x183c42c88fd178e 0x15e430986070c22) (w 0x234424c857b0afe 0xed43218c4911e2 0x15f42bd857f0266 0x36e439800111be)) (q (w 0x6ba099c15704b9 0x22bc28c8171080e 0x2f2c69b83970b26 0x216447e8bc711da) (w 0x15e430986070c1e 0x90411d8c090af6 0x36c47a88df047e 0x1f447886111182)))) (q (q (q (w 0x263a06dc0db0002 0xccc42c4157872e 0x205206dc0db0006 0x41c26e41718dd6) (w 0x6365aa8bd88317 0x183c30387ed0fea 0x6360c68a48834b 0x142c00084ed0349)) (q (w 0x69608384db0316 0x27c0d7c2251a3d 0x142c0a28107092e 0x7e62858af083ef) (w 0x221444389a10f75 0x138c5e0890483f7 0x7ec4fb83790486 0x126410a84c5036a))) (q (q (w 0x27e412281490006 0x13bc275806100b2 0x7dc0fc83fb07fe 0x2e1400f81290a16) (w 0x124406d8085034a 0x74c0da81c68477 0xbcc5ee8568838f 0x12640da81fb177a)) (q (w 0x248438f8491042a 0x7c0e381c50476 0x4a45c2806100b2 0x6940fb81490006) (w 0x7e427584ef010a 0xde417489f6838f 0x77c0fccd4105be 0x2dec11088030176))))) (q (q (q (q (w 0x41c0948085038e 0x52428581450006 0x71e24b81a503ee 0x3824027c19b009d) (w 0x113c0efc77d0ee6 0x183c4b6887483ef 0x1a3c35880011b7a 0x7dc1798087043e)) (q (w 0x3d443241f7898e 0x7ee3ba8087110a 0x113c00184c703ee 0x113c26381fa83ef) (w 0x71c0d2800312de 0xbcc04389f883f7 0x7ec5ec824503be 0x25bc22784c703ee))) (q (q (w 0x4a40d281c70006 0x13e0278a64810f 0xc4b784c71a46 0x2ecc03589ed1446) (w 0x7c083850b028a 0x6940e3844f010e 0x7e405d40878252 0x1945bd82211006)) (q (w 0x4a44b78087010a 0x5140d28003020e 0x6ba032c1c70a16 0x21e083850b028a) (w 0x2f640d7c8411209 0x142c24a89510976 0x21c032809f06da 0x13c43a408781b6)))) (q (q (q (w 0x4a45ec860f11a6 0x24120efc001098e 0x1c820fbcab70c66 0x142c0ef81f7031a) (w 0x12e40d9824309da 0xc24a89510976 0x21c2278149034a 0x36c0e38065013e)) (q (w 0x142c0a280871a82 0xd82032c18b020e 0x143c0c540878412 0x49a032c065028b) (w 0x1940af802d006a 0xb608384d907fe 0xd626c83ff08c1 0x3692093c37105cd))) (q (q (w 0x13c424415f80ca 0xdc46ad418b90a6 0x90c5e181890162 0x2c41b88b868313) (w 0x6265d1818904ca 0x9920c5c6130315 0xc446ad418d9786 0x21c0c6818b12c6)) (q (w 0x125c227806b00d2 0x206c0c48a13013e 0x4a45d1803302b2 0x41c0af8065098e) (w 0x13ac27783ff0486 0xb4285850f15e2 0xcc5e08c868067 0x40328243005a)))))))) (q (q (q (q (q (w 0x41c0aa84dc805b 0x27643fe4033805a 0xfc4a04065844a 0x1f5c5e184450592) (w 0x41c0ae8034807f 0x143c57840358066 0x1ff2043c0350a16 0x2ac401f409f8666)) (q (w 0x1a4643886302c6 0x13b400084610486 0xcc083808707fe 0xd4285802d02a6) (w 0xd40a184dc806b 0x19201ac107005a 0x13740a98497015e 0x41c01a8821028a))) (q (q (w 0x136a016c033005a 0x36c202403387fe 0xfe06d897e806b 0x52032c0db1261) (w 0x36c009401581b6 0x1a606d8b308027 0x1572043c0db0a71 0x36c4c4410781b6)) (q (w 0x56606d875e828b 0x91a0aec0db1805 0x36c493415f81b6 0x62606d84bc82c7) (w 0x368202ac0db00a9 0x36c4a8418b81b6 0x69606d8cfa831b 0x7c200ec0db0039)))) (q (q (q (w 0x36c19e41c781b6 0x7c606d832e83bf 0x602089c0db0225 0x36c4b5418181b6) (w 0x33606d80cc83ef 0x1cdc2e1829510cd 0x36e1f683e90d5a 0x36e06d896d10cd)) (q (w 0xb649e802d1c59 0x5a41eb41f980d2 0xc43f8303018e 0x19c436b8333109a) (w 0xfa41f3848d0dfa 0x1b742bb85fa818f 0x219c39f869f0756 0x7542e182ab0b9a))) (q (q (w 0xfb41f488990a9a 0x21fc1f883eb07de 0x4199884d0006 0x1bf436b80c7113e) (w 0x1bdc3a8873713c2 0x2a041f483e7091a 0x74c0ff87770946 0x28640e580850f36)) (q (w 0x5541f483e712e6 0x2e9a063c333109a 0x1b3401bca39006e 0x5540d0819f1652) (w 0x2a020b4c333109a 0xf9c06384a30a56 0x74c50c879b07d2 0x5a40e581ff0eee))))) (q (q (w 0x31e199884d02aa 0x14645a18a511141 0x2274452802d0226 0x144394860f0c0e) (w 0x2d441886cd05e6 0x31c44a80b9015e 0x214000800310fe 0x7fc3bb81d312e6)) (w 0x21340aa81690396 0xaf8666 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,114),(1,1581239),(3,297137347494770285183347638311),(4,1941675),(7,136905372663886),(9,98967590600843),(10,98967590600851),(11,7084207329024163233825),(12,869282149592932502),(13,1121528813870227632),(14,9187564034428946186432),(15,1425454),(16,13429720619805338624043),(17,34155991687204313848209440),(18,4219216619733752382352090463322248),(19,14362001441),(20,109962371203209),(21,104579868404599722252656671),(22,127008090284239),(23,113812742193290),(24,9187559539076192723097),(25,14161649810),(26,14228750536),(27,968365739173101703),(28,1040455772025577647),(29,71946493676246668789299004826024402958),(30,1945608371244236832),(31,8892366588004559020166),(33,1753174),(36,75263602088707657959678102),(38,1117024664487125199),(39,27506087995559712257204246),(40,1072111387911702669827462397966),(41,9187564030580252598417),(42,810744151738220686),(43,15436611648),(46,15436800153),(47,136129065463146919049809389030130734678022),(49,1080990368836018329),(50,119311441690777),(51,126454307119132),(52,136903762043084),(54,936862535705043083),(55,119309226369078),(56,12214255649),(58,66497856775239131735359626),(59,453134114898949621847144275996),(60,7600770206280740110368),(61,100617193644201),(62,1966170),(67,136903761952921),(76,75264524574545525981036622),(79,100065357152390),(80,7932924197847889485967),(81,9187528005632128393366),(82,24181431311140196295327761),(85,134704738541748),(86,61146921975065661993044060364001869858),(87,968361341595951171),(91,113811735830663),(96,24181431311140196295327758),(97,12986944727088460570656),(98,594258371096455074197872984096),(100,36574175444396339576037408),(101,14508844018487257410486286),(102,9187564043225642967215),(103,96722588789153246367678496),(105,968374536809668746),(106,1121528263040491673),(107,136904701575337),(108,136903627563161),(109,481921996989784078),(110,1884256),(111,3691623877133185199966729028362254),(112,52896887902249042893193350),(116,1121528813870252205),(119,1121528809977520273),(120,58654213782778251633642296189116481565),(121,297137347494716231541116469282),(122,27506087995559712257204238),(123,8560329705974331482318),(124,127242468005662085500534803),(125,1116978477548396571),(126,1121528813870317781),(129,927847637989056527),(130,9187302803657104449632),(131,14832697501),(135,8486470661088258408595),(137,9187518998432672481427),(138,1121531013564604623),(139,390660774542806199975480254115423709274138),(140,411078048925822023393198867443441444667426),(142,73751411801025943633633427),(145,131957033328807),(146,4462655056206179551408873255616652),(147,932353986262253710),(150,75264192600711141422186648),(152,136905305563302),(153,118209782341767),(154,1098991022443438237),(155,1085494517749383337),(157,7637816838259187646497),(159,66496823744058005826723980),(162,1040449725315334286),(167,127005874454574),(168,8855364983775710937118),(171,1121523864993980569),(172,98968060395688),(173,1121528264047124661),(174,810744701695393960),(175,100067639132328),(177,8523364149783822516363),(179,6715331001493094449206),(181,264946674421302480245042307086),(182,136904768463029),(183,75264192533143952200892568),(184,7084261373319203307553),(185,12987016787981905428497),(186,1080899647985541163),(187,576949881743031783260824199348),(189,12987016787981637378080),(191,7637816825065451446305),(192,8523364149784896331926),(194,13893034119),(196,132505379938449),(197,98967926169768),(198,116562259992721),(199,15436619891),(201,15435980864),(203,1022603762376443580140264611857),(206,4868288379698048492118953758547994),(210,98967590600871),(212,7464543298711831151550780046180406),(213,8855405529915917942896),(214,113260301500443),(215,131956832141525),(216,131948911779867),(217,105563720712225),(219,75264524664630714949877933),(220,12214755386),(227,1085495068377948360),(228,11142342363015744405542),(230,1080969474155085885),(234,24294293571),(235,824246153520504977),(236,7343088965789655503642497999257626),(237,720663362091008139),(238,103),(239,9187564043223227007144),(240,85768349900827),(241,827006212637607588244878704671),(242,65289410557456870878118033),(244,1117024663345430617),(246,132505044361392),(247,105563586428961),(248,8523364149783822516369),(250,8855364976076176875535),(251,48362825755862776908226697),(252,1121523315238363340),(258,827016489392689168216035475510),(261,12322780866295170981919),(262,279803768576604373966018437152),(263,118210990121095),(264,1121515066753458342),(270,104576031409769848825667615),(273,98416089710726),(278,117269494288334069109948482),(279,14905419600110310195234),(280,74960485190077466081837190),(281,1490977),(282,87),(284,1581089),(286,10552465377525772836886),(289,227),(292,1080981568514555993),(293,15435980890),(294,75264524642109965081100456),(295,16443400338),(296,113813212414094),(301,131955220938833),(303,8486326528306452881555),(304,126458401448087),(305,1753203),(307,264946674421302465400494309390),(308,118761685672083),(309,62265509313670241556054030),(310,105563586494497),(311,153824247165823129813666153551805991354396),(312,14362787955),(314,12987485171139580911648),(320,4868293345967603203088656224075916),(321,1288115257482665998),(324,128103306305670),(325,7932816104309470052406),(328,856711332602670283501880361034),(329,100617193595030),(331,86871821664399),(332,66498004475292510776819745),(334,1116998271308333089),(337,1585381974309830688),(339,788217356501565579),(340,18777536180887004683810397234389057567),(342,279806791223248854758038175773),(343,1121528813869965393),(347,927828391099752463),(348,8855364983772758269967),(350,824246153520488583),(351,8855365002463449587776),(353,29079742750146929419105613692732178458),(358,391213233845423761867174821902),(359,7600923335263932358715),(364,9150512881256066441231),(366,9187523502031762817175),(373,927784408151613483),(374,100059182260251),(375,13577312604387119996975),(376,1945599024791339022),(380,30409133005208674505372812331022811162),(386,936862535235281035),(396,16644292638),(398,614070852186334811608156962842),(406,279805884528870633537433624608),(409,55),(411,864770300876505137),(413,12081062034),(415,69823399137573463825432678),(420,136903694753973),(421,69823804974949733793915039),(424,34155991763780352531103776),(431,614088083290492036487918715022),(433,123314123386405014953541657),(434,1121496924475826326),(435,75264524642109967228846253),(437,8523229028602338467990),(439,8523224525002308313241),(445,9187559539076260094150),(452,932345738918355079),(454,106114483224721),(460,14508844018487257410519054),(464,968375087236817043),(492,16643940410),(513,74962256293718160435437736),(519,12027736550504451858438),(522,1121523315238314134),(530,69521130766659259036942470),(539,117112015798416),(544,1121528813870252208),(555,57491443542417847953778846112267059206),(556,117658348314654),(570,1040453024387563727),(608,968375087236645023),(626,29319808829428677921341469),(636,995410430440046736),(639,12322785372643577421855),(655,7748497284557959864409),(656,70424098393610353373347857),(669,1121523314298642585),(674,75264192600716640590872729),(687,2744641),(689,1035926881885814886),(694,86441553765684210439553055),(696,747778050492341194612722188326),(721,13282196222757367775272),(723,116010759012502),(731,1117024664621220008),(741,32947139713123221101887532),(749,109411771653779054783848495),(766,118211795427475),(802,14351864145614343323654),(803,8486466158039661658246),(804,14499438098204019736582),(805,101167352111273),(808,15089733908562725388294),(809,15089887040847405711394),(812,3514655),(828,118477903405421912725274630),(836,3023135),(841,3547423),(842,14647165183078376472610),(844,14499591248083033849922),(851,3350823),(852,932332544577454225),(856,3481903),(859,58034896418086111723847830),(862,3383611),(863,827042477460455760500823244872),(865,1059731987518848873676346228762),(869,3350845),(870,80273610948675),(875,3547457),(876,3187015),(879,14647165200672710262850),(881,14942313105852063088706),(882,15052993570294320398402),(886,1035908187906162790),(892,3481935),(896,1080959577744744497),(902,2434136767347830231678982132613144),(904,3383643),(907,3514715),(909,1040449725516931207),(912,9150666051479267893455),(915,932333094467510411),(922,3383659),(923,3416427),(930,1080944184179867760),(932,34156139369243293977493518),(933,1884374),(941,2842959),(944,11806208973589243494429),(951,1121523315305160857),(960,24181431311148993462222862),(969,14564352146),(986,1121523315976560841),(1002,23879015370781403396653070),(1003,1044962122311327951),(1013,1121528809910419486),(1020,8523373161384344993938),(1022,819735405792378934),(1025,864771402066083904),(1026,1040449725382910156),(1028,927840490828922958),(1034,80273610948704),(1035,8486326530506415587462),(1042,16712081601),(1055,1040449725315375251),(1056,1121528264047395029),(1073,2031798),(1107,7932924198398517813393),(1125,2031830),(1154,2031846),(1163,1080969473349263407),(1164,12322934001327489499206),(1168,3383583),(1170,19647258394225192691089440),(1174,1292568830941724704),(1175,52782665293851),(1177,3383599),(1178,12986944725439260139551),(1179,126450682552347),(1183,8855473062466563088465),(1185,118207567044691),(1186,14429577351),(1187,105563317993505),(1193,576949579437753854169768378502),(1194,11806425149669892284448),(1195,1080949679992873053),(1196,2482463),(1197,8855301932278463569979),(1201,105563720744993),(1202,10551947470165694996494),(1204,34155991763778153507848224),(1207,105563720646689),(1209,968374535870169230),(1211,136903627759817),(1212,132506722082992),(1213,118211527385238),(1216,571993284664942018605995933830),(1218,19647258443765338347929626),(1219,1121528814205984944),(1221,1044962122311065775),(1228,3514721),(1231,11806425149670160719904),(1232,3579078221848289452046),(1233,2892123),(1235,3416379),(1237,34154552733070276633559054),(1238,3547439),(1241,106114617548960),(1242,1040432131183337622),(1247,14315123807345938333762),(1251,29319845722916825407553568),(1253,824241204979908742),(1256,932341340804694166),(1257,16644571200),(1258,14362869824),(1261,19647258394225192422604814),(1262,3383631),(1264,3416411),(1267,24181431293125797785845777),(1269,927847086958428193),(1270,1040432130981970062),(1272,8486367051903113371681),(1273,1035913683047817277),(1275,19647110820264355939139598),(1277,923333041904107668),(1283,1035914786183626779),(1286,1950091627960090650),(1288,3481969),(1291,19647110820272602746191886),(1292,968361341596418201),(1293,7084382987553988771984),(1295,87421711687819),(1298,11142315338119445266446),(1300,9150512881256066572303),(1301,96218408665226),(1303,136351119769643),(1306,1080943079768596527),(1309,96218407903275),(1314,864749956622573611),(1323,118211594494102),(1326,27808651491856696322809878),(1329,123616834470152191827386402),(1330,10551947470165694996502),(1332,118207567044679),(1333,29319698112917294823981078),(1334,29319698112917294823981070),(1335,1121523862846480534),(1338,1040449725517127830),(1341,240188176272918688670088126495),(1342,29319845736440270149648410),(1346,13577312604388730871887),(1347,1085494518957400233),(1351,118761685926023),(1355,34156139369260888311283782),(1356,1884342),(1359,111225344855148633803726895),(1361,1562802403186180128),(1363,116010826260627),(1365,1121528813870096557),(1366,1121523315976364201),(1370,94904624852840169098043423),(1372,65289927079803932852248712),(1376,827009236169709322316370542671),(1383,824246153520562329),(1386,968361891486376071),(1388,8486470661086043586694),(1389,34155991687204313848217632),(1391,544757697290793403921059741836),(1392,7637740263871517638790),(1393,901329760518984575619112189995),(1394,29319845722916825407553565),(1396,972895731106177177),(1400,118761685942470),(1401,1085494518957662409),(1403,1121523315976626377),(1406,1085495067505336465),(1407,972895730301067417),(1416,1040450275608019079),(1417,29319845686869884500394006),(1418,828762947421692051),(1420,127008090284233),(1423,1121528812259319953),(1425,1040450275608092807),(1427,9187564032779745624237),(1428,100616455241874),(1429,127005875232903),(1431,1121528812594897041),(1434,1040450275608289415),(1440,9187518998982964994201),(1442,136904768413877),(1444,7674638247921580048399),(1448,1121523315305275561),(1449,65288746528717261354746001),(1454,819705165262708790),(1456,9187564043226314367183),(1457,824246703410593939),(1459,14564319433),(1461,136903694680245),(1464,1121523315305357481),(1465,824246703410585742),(1466,932333094467453073),(1467,12765583798204147130397),(1468,136354878177310),(1472,819754099772031030),(1473,1085463729074946190),(1476,130303940485286),(1477,1085463728604979342),(1480,29319698112943136232964110),(1482,7121294492848293650486),(1493,8486470663288824971398),(1495,9150562458240732831905),(1496,1040432681274695830),(1500,52780517941291),(1503,968361891486474387),(1504,1040455773166624934),(1506,8486326528305781686406),(1515,8486452634044761030790),(1517,6752224487990373728342),(1519,1121528813870399654),(1523,1035947225669755014),(1525,927828394320977935),(1531,7600923336362504347663),(1539,810742502202261534),(1543,824254950418817166),(1545,824250002012627091),(1549,1099008066215911581),(1552,136903694655641),(1554,12322906976431257542726),(1555,12322906976431257542670),(1556,7932924197847889428614),(1558,75264155684704447117074579),(1559,510083890325488161882828259462),(1566,12987016787981905813536),(1567,96768768704678),(1569,12765628834750780792858),(1570,15436333086),(1571,7932924208843878195342),(1574,126454441336862),(1577,127008761110697),(1578,1121526065158389941),(1579,1121523315976298665),(1580,4787193422950786419168146399404172),(1582,1099008064873668765),(1587,8855121781696299016225),(1595,101167352152230),(1596,75264524642109967430238414),(1598,98967590600800),(1603,15436529779),(1604,8855364996965891448886),(1610,100059182391339),(1611,105563720335393),(1614,105563720204321),(1620,8486470661086043488339),(1621,264946977058585738679398121486),(1622,8486150854381987700785),(1627,824246703410618515),(1628,75264635363083714307678375),(1630,240188176272882659873069162527),(1632,828762947488833683),(1634,1080977166776877137),(1635,869298093920854161),(1636,824246703410593945),(1640,12765628834200420999194),(1644,828762948898177171),(1646,127558852468911),(1652,13355924648408021327914),(1658,62871780364736984255660168),(1666,1012654900665982928595003260938),(1668,1085463728873414798),(1669,12214755418),(1672,968375087236792467),(1675,8523364137141049614495),(1680,15435980858),(1682,12214755424),(1685,16643940442),(1686,16643940448),(1687,2031712),(1688,100952906816085069752877070),(1690,225322920576877649162462814222),(1693,4685689757393953241241532473016346),(1696,828762946549137542),(1697,7600923328665922953231),(1706,747804643539490373091471999016),(1711,1121530463808970936),(1713,13577312602188029632529),(1716,1080962878159519856),(1717,927827290380263451),(1720,1360184397399375886),(1721,122406174417886809864421391),(1730,1121528813870317752),(1735,264946673867810079443064709137),(1742,1121528813870252237),(1747,10551803340134145040398),(1751,136347495292971),(1757,927828388549615631),(1758,15435980906),(1759,98967590600794),(1774,136903694672053),(1781,8855139800492855271457),(1792,8892371093253386789040),(1798,1884281),(1800,136349106462736),(1803,10552618535647231336462),(1807,136355548913776),(1809,16644685902),(1810,131956831314032),(1811,15436726350),(1814,1040450275608486038),(1816,1117019716349190310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394490 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc05ac611112d 0x6a057c89b0002 0x1adc03480bd01a2 0x42428989730396) (w 0x29bc19d8011021a 0x2bc00185a501b2 0xccc4268b2b02aa 0x24642af80ce818f)) (q (w 0x219c1dd80c71142 0x225c1f483e7112a 0x2294307889d046a 0x2bc3de81f30c0e) (w 0xccc426800310fe 0x1b32063c0011136 0x61453a8163021a 0x4307889d018e))) (q (q (w 0x213411a889702aa 0xbcc50b40c78666 0x7c441880850eee 0xc43f89b5028a) (w 0xddc122837306f2 0x436199884d02aa 0x4340b1c60f1139 0xabc450410d8002)) (q (w 0x1b3c4ee8919090e 0xe2c0d288670ec2 0x77444e8607114a 0xde413c810d112a) (w 0x554063837306ee 0xfa41f38235112e 0x2bc3de81f30002 0xccc426800310fe)))) (q (q (q (w 0x58c00040af9136 0x22640278866818f 0x79c1f583e90252 0xc43f80af0fbe) (w 0x436199884d1136 0xc43f82f501b5 0x229206dc333109a 0x36c4508b610c0e)) (q (w 0x31c44f8145010a 0x43405a80010486 0x35c44c340b58002 0x7545ef85c5048a) (w 0x22944d687371142 0x181c37e86f701b6 0x2d444a820b012e 0xfa41f3889f0486))) (q (q (w 0x31c05787df0002 0x170c51d85e0815f 0x1bdc4ee87370e8e 0x228444a89190942) (w 0x229444b8bdf0832 0xfa41f386070c22 0xe412c889b07da 0x4121898b0b3a)) (q (w 0x2bc4188333109a 0x70a057c89f018e 0x341205ac08f0332 0x200a063c0af0256) (w 0x36e0eb82bd143e 0x229a086c92d0385 0x75c617416383fe 0x52c0cf8011001a))))) (q (q (q (q (w 0x666094814482d3 0x31da0eac3950c95 0xb2c40b41e799b2 0x26d41b2890483f7) (w 0x82e30c885e8413 0x87e45a8c27120d 0x2b92110c33310bd 0x223c28c8225839a)) (q (w 0x18a11dc9570f9a 0x18e472823b1c5a 0xe5c19c804918ed 0x7a4112404986ca) (w 0x23944ab87cd111e 0x146426780c483d3 0x231c0f480490002 0x235c4e8870100c6))) (q (q (w 0x74c09c8019111e 0x23945678b630406 0xcc450640498442 0x82439481cd0322) (w 0x96c05e856910f2 0x23943e689570092 0x2b3c0e9820303a2 0x3400c822116c6)) (q (w 0x6609c88d70022 0x255c0f9851f05f1 0x73444787cd10f2 0xd94472890f0006) (w 0x42c08481870272 0x661108019033e 0x1264ab8deb0acd 0x3892031c61310bd)))) (q (q (q (w 0x91450b40c58302 0x319c380808506f2 0x7c40a28aa70b4e 0x31400f8e2514ea) (w 0x640318003111e 0x74c5df40c58002 0x51611a88c68273 0x92402440c5818a)) (q (w 0x52c105418191ca 0x316062814d118e 0x35a403480ab0269 0x169c1c583950a26) (w 0x389420a82591a2e 0x52c0b480011c3e 0x514062833310be 0x1244a18b768157))) (q (q (w 0x1f3446b88e50302 0x7ac36187171332 0xc0a5888f039a 0x1f340c880190f56) (w 0x21e411088d70156 0x11545718ce88033 0x2ae05786508093 0x1b8a062c0af0dbd)) (q (w 0x2bc4df4145815e 0x60605786e4829b 0x19120e6c0af0d31 0x2bc32441e9815e) (w 0x80e0578d7283d7 0xea104c0af0b95 0x2bc1b1403b815e 0x886057870c8417)))))) (q (q (q (q (q (w 0x8b208bc0af022d 0x2bc02f4225815e 0x2be0018b9480bf 0x7206dc00301b5) (w 0xc118401d904a 0x8c63fc802c845b 0x8d6537838b05b9 0x8ee179808b05a1)) (q (w 0x2c4211fca451119 0x83c0a385b70a6e 0xd0c21a80f28483 0x1c7c1ea83d702f6) (w 0x24840e040f38d9e 0x9261b58bb0848f 0xde44f680850219 0x1ec1748c770316))) (q (q (w 0x12ac112407b84b2 0xbd422088b484bb 0xc8409b426585d2 0x9ce29780fc826f) (w 0x17c3658229077d 0x8a609785530416 0x103c22886d90299 0x1c7c4ee848b0912)) (q (w 0xf4c17d82290ad2 0x714097816507ae 0x1b5c34980b512ca 0x12844d085290a4a) (w 0x168c1048a84825f 0x3ca114c30105f6 0xf542f085df0562 0x248400286cf0452)))) (q (q (q (w 0x1b6439781c3081e 0x15a40a681cd0a86 0x122c2448c270186 0x4bc37e87290e9e) (w 0x1625085290a4a 0x1d3c61282090bbd 0x29941df40c38dfa 0xf541eb837f02ca)) (q (w 0x30e06186d70d26 0x6542f086890381 0x8ac06380ab0b46 0x1cbc20780c3044e) (w 0x82c0e686d90d96 0x14942aa8553044a 0x24c04784a10a52 0x268c22b40ab800a))) (q (q (w 0x3e434640c38ad2 0x31c0e040f98222 0x14a410440b5816a 0x5ec2b48a9f0a4a) (w 0xbd401d87290e9e 0x2192088c4a1012e 0x19e2097c8850336 0x14dc610414d83d6)) (q (w 0x14543c98516832b 0x74c4a281ce8383 0x28ac00f415382a6 0x7ae4f888e0839b) (w 0x54c104c23912dd 0x89c02081b2844f 0x62a020c1530472 0x62e17282e704fe))))) (q (q (q (q (w 0x83c54780330069 0x51c0be8121001a 0x258c0d9804103a6 0x7aa019c23902a6) (w 0x14dc20f829d0c12 0x8e40a981b30066 0x6cc0a385168083 0x1043c9823902a6)) (q (w 0x1f42006c033001a 0x14dc30389d303e6 0x9b40d1810b15d2 0x2019c0010472) (w 0x14dc69740418c0e 0x68c085803315d2 0x74c0e5823904da 0xce11c826d0286))) (q (q (w 0x73a0a3c5cf0501 0x7bc0a180330136 0xce11c81d304da 0x26e01981630465) (w 0x5a0a9ca570069 0x76c11c800d0272 0x8e44a3814303a6 0x136a019c0330136)) (q (w 0xffc23c847d027e 0x2ae408581f68137 0xf341e580128273 0x1bdc4f08291027f) (w 0x1cc64b8c2508aa 0x14245a9813902e2 0x258c24c81d3098e 0x101c4f58c9d12de)))) (q (q (q (w 0xcc0d98149001a 0x10414e41398472 0x4e428980418a6e 0xcc11c81b30292) (w 0x26c08584da8273 0x4e609c82328137 0x258c0e9809b0a2d 0x8e40d980650a62)) (q (w 0x52430680708137 0x14dc14e81390136 0x26e11c80330366 0x4e404d8aff0465) (w 0x26e11c80330366 0xb40c684bb035d 0x6cc4b784b500ca 0x19611c80330136))) (q (q (w 0xa5c0718045027d 0x7aa04dc1b5037a 0xcc11c81398c1e 0x14d40f241438002) (w 0x26d405f814682fb 0x74c162861300e2 0x120a05fc239001a 0x20fc00080bf08c6)) (q (w 0x1fc0da81bd0212 0x74c0be8035020e 0x4f400880650066 0x25bc08d81430bfa) (w 0x8e44b180330472 0x2c6408340bf8066 0xcc0a1823912c6 0x1940e9809a8237))))))) (q (q (q (q (q (q (w 0x3405f817100e6 0x8e4019896f12c6 0x524119409b8236 0x3ac13f8182827b) (w 0x74c09e813f008a 0x2fc0b8807300ca 0x8e44b1896f001a 0xb0462c40eb8066)) (q (w 0x1140238013006a 0xa6414b80e301ce 0x26c08f812101d6 0x25bc0b880730236) (w 0x3411c81d312c6 0x10405f80650066 0xcc0d982390066 0x58c04f400d8472))) (q (q (w 0x287c0ff8ad5177e 0xce15b826a8027 0xce40ac810913f5 0x2172020c22301fe) (w 0x7a022c0030666 0xee41ea40478612 0x1ce1748c3e80cb 0x7a04dc59d0659)) (q (w 0x24bc466409f9706 0x38e6298402817f 0x39e10d821905a9 0x34ec3678129048d) (w 0x1f1447283bb019e 0x46e1cb836e81d7 0x47e16a817505a5 0x4860428b8b05b1)))) (q (q (q (w 0xe422a84070fa9 0x96409082431216 0x2ad2090c19b090a 0x66c4858a2f03b2) (w 0x278439b801f10fa 0x7c2b6868b134e 0x236c14e887d0242 0x4860df860710c6)) (q (w 0x1bc42e802b0a25 0x48609080008057 0x232c53280850331 0x66c2aa81171b4e) (w 0x4860908e22827b 0x1d209fc2591c61 0xd7c182807f01a2 0x10644028e0108ea))) (q (q (w 0xba44c240758976 0x12ec03a8e01076a 0x4f43e88d8f1c22 0x209c474890b145e) (w 0x6fc30388cb11f6 0x274c0cd801f0486 0x48409f8a8707b2 0x34ac00088630486)) (q (w 0x3446540758002 0x38a03ac07501a3 0xaac07941218486 0x284435885e105a2) (w 0x209c25082f50552 0x181c70f868f1242 0x48400f80970ada 0x34ac6968e230b02))))) (q (q (q (q (w 0x486431807507b2 0x48403a804d1195 0x1d60168042809b 0x44e980d10099) (w 0x128407985e0809b 0x8bc2a8814481e7 0x3ce3a380f28243 0x3ca071c0e3003d)) (q (w 0x7a032c6cf00ca 0x143c2d340f38072 0x4fe0f38d40827b 0x7a0a1c5530301) (w 0x1344824127824e 0x12bc1818ada809b 0x2174668884e828b 0x2dc00f414790a6))) (q (q (w 0x45e08b81c2816f 0x3f603480fd0069 0x2b7c16989590505 0x55c00f821517d6) (w 0x6940db8aab0612 0x11f4174827718aa 0x6c6ce85cf08f2 0x6fc57b80fd07fe)) (q (w 0x1345ef82450b4a 0x36140668a1a8037 0x3dc1b38c790882 0x90c00d80fd8b4a) (w 0x2d14126401b809a 0x110409b81df062a 0x3da09bc5a501d2 0x169409b818904e6)))) (q (q (q (w 0x134121801b01ef 0x1c8c50881a88037 0x1d1a09bc5690c26 0x6a43b8884f032e) (w 0x6c40ce88d68293 0x184c63b814882b3 0x17fc0268af10b22 0x5c6026863116d6)) (q (w 0x5d66ee82590315 0x2140ba86130291 0x1de422a819b0182 0x1c0419b87730efa) (w 0x5c41bc8adb028a 0x1342ce86110086 0x4f4289414582b2 0x26ac4fb82450252))) (q (q (w 0x262c00f870117d6 0x279a0a4c379037e 0x184c3b8884f05da 0x90c57884070292) (w 0x18d431685ff04c6 0x6fc03c8159028a 0x516026801b04b6 0x5264b481b114d9)) (q (w 0x239401d874f1ac5 0x204c46e88ab0efe 0x7c3808beb0292 0x4c20a4c25b037e) (w 0x524309806f1972 0x6c2ce86250c56 0x5660a28519009a 0x39e4d680e70075)))))) (q (q (q (q (q (w 0x39a0b8c61300dd 0x5243948beb0ae6 0x262c49a801f0e02 0x184c037824300f2) (w 0x6fc0a2851902b2 0x202203cc01b04b6 0x144c0d580d30942 0xe40ba813d013a)) (q (w 0x377412c824318ee 0x269c2fb8ab48073 0x15b422a868b01ea 0x22d443c89070572) (w 0x189c0bb40f5837e 0x941608c5d0bfe 0xe644c28085059e 0x6b440488b3052a))) (q (q (w 0x6fc25082f510d2 0xa2400f85ab0932 0x2d042d68039166a 0x1e43098c891bba) (w 0x7c07a804d0036 0x33143098c890072 0x1342d680790036 0x2e243138c5c804b)) (q (w 0x964075807b18ee 0x16b463e886f0b56 0x1a5439f802080f7 0xe041bf85dd01d7) (w 0xe6401d810d0e9e 0x1ec00f82b705ea 0x2d0463e87a3054a 0x16b42ce81bf1bba)))) (q (q (q (w 0x2fc46e881310de 0x239424e8d2511ca 0x6c02680251156 0x964098402584c6) (w 0x331425080f48077 0xa245a4839880f7 0x1e4c459871b052a 0x1fc19388090742)) (q (w 0x1a427287bf026a 0x1ec43481ad04ca 0x16ac24c81bf198a 0x18ac31285190b5a) (w 0x13401d801f0a6e 0xdfc07580ac80f7 0x434508828f0702 0x127417a868f0732))) (q (q (w 0x2fc47287a312ca 0x204c46e88ab119a 0x1ec056c2b710de 0x18740df803b003e) (w 0x14dc03c801b0b02 0x940b88025009a 0x3d4662402584c6 0x7a4112856680f7)) (q (w 0x2664532812b00be 0x1b5404680911242 0x6b43ce810d0d9e 0x25544568869100e) (w 0x6fc25084ab05ea 0xe400f807b01d7 0x1345a88b41198a 0xadc17a810c8073))))) (q (q (q (q (w 0x2fc4728cdd003e 0x1e400d81bf0072 0xd4232863506f2 0x9431685ff1632) (w 0x184c6444025809a 0x9600d80251a4a 0x26144e3828f0241 0x13342a88a7c8073)) (q (w 0xe41dc86530302 0x1e74075838106fe 0x22b44348807035a 0x128425384ab05ea) (w 0x1464662807b037e 0x6fc01d801f015a 0x14dc00d85810c3a 0x940b8804d004a))) (q (q (w 0x1cc4fb402584c6 0x274289812901a6 0x166c09e8379010a 0x9641218c770316) (w 0x1e5c002826e8073 0x25c43887ff10f2 0xde4011821e80e7 0x101c57885ff0c62)) (q (w 0x15b434786f90916 0x160430e89a100e6 0x1ce04b8b4109f6 0x4440b282950195) (w 0xa94196802305ea 0x233c6df87a111ae 0x25c039886d101e 0x1ce5a08ddd16a2)))) (q (q (q (w 0xdfc1a886530285 0xa9429485250702 0x2024196802305ea 0x22b445a88070f3a) (w 0x37745a880731152 0x255470b40739682 0x13fc37e86d70d26 0x17c49a407b812e)) (q (w 0x2444908999047a 0x43436786d5011a 0x6b43ce82f512aa 0x119403d88b5100e) (w 0x17fc5788035080e 0x167431a862d06f2 0x2c640df80730ae6 0x2fc01940739682))) (q (q (w 0xe400f80730067 0x29b201cc1bf1bba 0x1ce0df81b10572 0x31c08c87430041) (w 0x25c04688070f3a 0xd0c15880e71b76 0x25544cf82ef0ae6 0x119403982f5065a)) (q (w 0x1a4c508823d00d2 0x1ca439186d7135a 0x14dc28c81bf126a 0xe401d801f0066) (w 0x98c1ae8581037e 0xce30982ec8043 0x298c269833501f1 0x60402f81e9016a)))))))) (q (q (q (q (q (q (q (w 0x30c0558553044a 0x14292808f0126 0x2d7406040058a52 0x88421482048073) (w 0x1a3c2a885530df2 0xb82039ca651626 0x3b42c887fd0536 0x1cc094814d0a2a)) (q (w 0xe4042808f0126 0x654120815f060e 0x184c3fd80050f2a 0x16b427d85810c3a) (w 0x276309885680f7 0x1c7c09487110055 0x1ec49a8a6b0c26 0x6e40198d0b013a))) (q (q (w 0xc3461f402b8042 0x6e203dc23704a6 0x3b412740ab8042 0x13ec094814d0a26) (w 0x2b40398a6a815b 0x58401c808f0126 0x18b427d861d02de 0x1ec30987fb10a6)) (q (w 0xac0558033013a 0x1e4012802100c6 0x213a015c01b009a 0x8401580338c26) (w 0x13400d8079004a 0x214c06f88488057 0xbd401980970c26 0x18c692802b003e)))) (q (q (q (w 0x6c03c80250042 0x940108171009a 0x98c026801b00f2 0x122010c0010037) (w 0x17cc39b80c50e7e 0x2974027868b0aa2 0x108a012c45514ca 0x7c28a80530266)) (q (w 0x32ac53d80970a32 0x122015c4550336 0x278439b821d0be6 0x2d406c87a68067) (w 0x60439f80330d16 0x4a40158551018a 0x23ac40c8783004a 0x1764307874b1b7a))) (q (q (w 0x126c24f84a30336 0x180460d40258932 0x303c684815d0012 0x1f24077801f062a) (w 0x15543c18085012e 0x32f405280c10a9e 0x66c3078dbd08aa 0x1346908e27004a)) (q (w 0x961c583a08013 0x2601080090001 0x400480210495 0x206417a80648013) (w 0x15b4490860f1c4a 0x8740948ca88057 0xce490871114ca 0x884213842306f5))))) (q (q (q (q (w 0x1c7c0bd8519000a 0x32f42a885530066 0x23ac40c84a108aa 0x18743078e251b7a) (w 0x134690819b09f6 0x389a002c1331c4e 0x3484002801f0056 0x2402680210c3a)) (q (w 0x8412580210e96 0x1601080dd0002 0x40028021190d 0x90c07b80fc800b) (w 0x8609e859a8013 0x20643e48a07022d 0x3da015c1bf11d6 0x17445c040338486))) (q (q (w 0x3340b7839d130e 0x169403780d71b0a 0x12600188628073 0x214c0a3875b0409) (w 0x14542638407104a 0x13e001806f0a26 0x128c2d28afd0ee1 0xc42784991912)) (q (w 0xc66381e280a7 0x7c04b8d3080c7 0x15543db80af00c6 0x1a3c37c80531626) (w 0x10c027812914ca 0x1bc0248b710c22 0x214c42782ed1092 0xc000833310aa)))) (q (q (q (w 0xb4297833e8093 0xc138404f8b02 0xc024806f005a 0xc11980010c26) (w 0x1d2024c001031e 0x2a62029c06f0c22 0x14c00040638006 0xccc001806300e7)) (q (w 0x1d636c86be80c7 0xbdc081816b00f9 0x26cc3b883e3003e 0x2dc45c0838d078e) (w 0x322464388630692 0x213c42a884910be 0x1e6001806f008a 0xccc03c882510c5))) (q (q (w 0x1e6000800300c6 0x7a03dc977009d 0x2cc00f408f84ae 0x25e16580bc8127) (w 0xc9204ec2cb0175 0x96400f40a58596 0x29e053801e8157 0x7a056c2db003d)) (q (w 0x2e400f40af8162 0x2ce183801e8163 0x2f1205ac2cb0a89 0x274400f40b98596) (w 0x2f667a801e8177 0x7a060c953003d 0x345c00f40c39316 0x31e1658bd6818b)))))) (q (q (q (q (q (w 0x7a065c2cb04bd 0xb2c4c040cd81c2 0x35e35b801e81a7 0x43a06ecc57003d) (w 0x15400f40df8596 0x386165831c80ab 0x7a073c34b003d 0x41400f40eb8586)) (q (w 0x3be570801e81db 0x5a207ac2a7003d 0x46c00f40f78596 0x3f6124801e81f3) (w 0x7a01dc03b003d 0x75400f410399ba 0x436099801e820b 0x9a00fc039003d))) (q (q (w 0x2a8c621400d801a 0x128c42981910aaa 0x1dc40228063109e 0x1e410082070f6e) (w 0x212403887d910aa 0xe02480030666 0xd2013c0050fb5 0xd64bb80691082)) (q (w 0x9e001802710c9 0x36143b7839d03bd 0xc00d4039810e 0x11600180048037) (w 0x2c9a024c5370059 0x23c0e64047808e 0x2ec058819f01de 0xc0268b7880c7)))) (q (q (q (w 0x18e07a806280d3 0x241412180e310c5 0x63405980bc80f3 0x41c0418adf042a) (w 0xd406c804b07fe 0x4140c2800312ee 0x5ca041c3cd02b6 0x334075878301e2)) (q (w 0x1f242aa802b010a 0x158c041821313e6 0x23ac47087ed126e 0x17443a888b1032) (w 0x1f4712874b0c1e 0x4140c2800302b6 0x2f2015c079190e 0x85c059818d0102))) (q (q (w 0x73c03183ff0096 0x55401a80d912ee 0x56c02a81850006 0xac13181050162) (w 0xae0008079190e 0x98a025c33300a6 0x12c05582431782 0x32015c0010056)) (q (w 0xac000800d8c22 0xbe212802e8057 0x14a025c06f001d 0x1760008a990666) (w 0x27c0608b450349 0xbc5f3806b024e 0xbe01580b70c8e 0x15422f80251395))))) (q (q (q (q (w 0x944023849304c2 0xbc00e852f0966 0x1d2a017c0b70056 0x156034802b003a) (w 0x17a4056862b027d 0x1542e781ed0966 0x41405b802f015e 0xac001809900ba)) (q (w 0x3a02ac48500d2 0x2c44828105005e 0x174015848500aa 0x2ac1218e30805f) (w 0x2f7a02ac02f00ba 0x2ac01580550486 0x2e2015c05d005e 0x5544b981fb0212))) (q (q (w 0x156001823e805f 0xe2440a814b02fd 0x13418c406383a6 0x14c482404d8006) (w 0x2d8a029c0010666 0x2a9c26b810b175e 0x1c8457985170462 0x232c20c802d02aa)) (q (w 0x13402989050486 0x36c5b9826c80a7 0x1a60e9813b0152 0x7bc136814116e9) (w 0x1214025406b83a6 0x12e19980530002 0x15aa040c60f1115 0x17dc0f48a7d04ba)))) (q (q (q (w 0x299455a812b00be 0x1b5449086bd1332 0xcd455a405f8d9e 0x8bc3568203134e) (w 0x17c4aa83810232 0x24404683b70772 0x34d43d38465130a 0x23ac47088d3126e)) (q (w 0xa5401880351032 0x36f43a5860f05ea 0x17402983331c4a 0x31340c98d210056) (w 0x256451240318002 0x21409782450386 0x90c4ea807b1782 0x223443280530056))) (q (q (w 0x6ea01ac0310006 0xed404e854f00fe 0x7e400881010ace 0x6c414180bf019e) (w 0x61c094823114ea 0x266436781c3038a 0x47c35989330cb2 0x13c28c8245010a)) (q (w 0x1ed4021802d1782 0x14c0c282430c22 0x17401880350056 0x11d432140358002) (w 0x1d241da84990b8a 0x1894042892512d2 0x1ec122859d0a32 0x11645e087d7005a))))))) (q (q (q (q (q (q (w 0xa5400082f50486 0x1f743f887e70fde 0xc01880350fb6 0x4006802b00a6) (w 0x27cc19c811c805b 0x18943768563076a 0x1b459789850c56 0x1e0c17485e9163e)) (q (w 0x363c0f684b30b9e 0x234c14a801d0a5e 0x36f43a589371116 0xc04c8d210c1e) (w 0xac02e8185090a 0x190a00ec053005a 0x17440748aab022a 0x2f7c5568031834a))) (q (q (w 0x2d145b381c70486 0xd62d284850132 0x1740298003003a 0x46268001005a) (w 0x1740298003006a 0x7740f5401d805a 0x1fc0b681bc806b 0x71c01c81df06b2)) (q (w 0x3a429d8d851abe 0x12ec58f80350b4a 0x6cc4b1896f072e 0x14c016805d0006) (w 0xf200ec01d03a6 0x9a4028893f0a32 0x2e40fd80850152 0x222c17a8155005e)))) (q (q (q (w 0x183c712874b11c2 0x61400e802b0006 0x1ca016c001190e 0x8c201ac02d0666) (w 0x4308804302aa 0xe600e8035005a 0x34442608041042d 0x12408981f1185a)) (q (w 0x2ab40a58011030a 0xc000824304c6 0xe401a8053005a 0xd6025802d803a) (w 0x85c4fd82930149 0x32c07f810903da 0x7ec06381530152 0x364297802f0172))) (q (q (w 0x614015800302aa 0x740298485001e 0xae01680350e96 0x2ab45a281c70061) (w 0x90c01585a517be 0xb4242800f16ce 0x1aa2007c053006a 0x5c0318b7500ee)) (q (w 0x1a40d38cb70e4e 0x1c40e9838900d6 0xccc001801d001e 0x212c00287d8801f) (w 0x5e00783330006 0xc00ec14f0101 0x4bc13388848057 0xb6001800f1102))))) (q (q (q (q (w 0x223415f802b17ee 0x5c00187dd110e 0x38c706402b801e 0x171462e402f8fea) (w 0x11540a88627152e 0x1f42038c0718ee 0xec57b82110b3a 0x1fb4055810301e6)) (q (w 0x1fbc3f887e10c1e 0x143f3802f020a 0x5c001800f0056 0xac00284590486) (w 0x3552017c003001e 0x1c35380230702 0xccc29285290416 0x171c2cb809b05ea))) (q (q (w 0x1f9461285db080e 0x1cd43c78571048a 0x19406a893313ba 0x1fd430784590fda) (w 0xbc14a80c905ea 0x1fc43f387ef0942 0x143e987e90fc2 0x90c00b80270056)) (q (w 0x16000800f0006 0xccc001801d1095 0x23c04981cc800f 0x277403a400b8016) (w 0x14a409b8065044a 0x1dc43ca816f0606 0x1edc00981671432 0x187400182ad08aa)))) (q (q (q (w 0x213c42b87fb1092 0x1bc59184fb001e 0xc0c29040178666 0x59c50c877102de) (w 0xab400b87b70026 0x183c59180dd00fa 0x212403c8003190e 0x2174121884f00de)) (q (w 0x1c42f800f1912 0x5e1318333000a 0x27740b18cad00c9 0xab440c8c2500ce) (w 0x745348b90803b 0x11540858973010a 0x5545d588d315b2 0x389c3078dbd10ea))) (q (q (w 0x42c4b980a704b6 0x18740038bab15b2 0x554086800f00f2 0x28a003c017000a) (w 0x2ac06280c30042 0x5c0028155000e 0x1e131824300f2 0x55459480ab15b1)) (q (w 0x389200ec00f021a 0x90c0734021800e 0x1c00c801d0042 0x1e002800f002e) (w 0x215400e80ed1a59 0x1c00282630666 0x1edc1568852800f 0x217411d87710026)))))) (q (q (q (q (q (w 0x183c0328933192a 0x213c00287fb1092 0x1c64480c905ea 0x217c001884b001e) (w 0xdda00bc2630666 0x9140428b29188e 0x24cc6d781c905a2 0x21f441382f500ca)) (q (w 0x388c30389d30c1e 0x55400780070006 0x1e02010c017000a 0x1eec06d89171a86) (w 0x15444282ad08aa 0xafc4408865111a 0x140038003001e 0xdc5944023802e))) (q (q (w 0x55400780df0172 0x3c1758868804f 0x30942aa87ca8057 0x68401584a1187a) (w 0x27744cc89730392 0x1b3c36a80851266 0xdcc1bc89551356 0x48c11a833b00fa)) (q (w 0xa2c0e08245080e 0x2cac0aa83331652 0xac1678984805f 0x3c00188691ad6) (w 0x144c28c820c8057 0x55458a810b06f2 0x1ca413a8ac08063 0x25cc04280510dfa)))) (q (q (q (w 0x3dc01584a10062 0xbd40aa800f005e 0xbe02882f08057 0x84011802b004d) (w 0x98c0028017000e 0x2e2011ce1f0043 0x5545948007006e 0x1400b80210032)) (q (w 0x3944cc82a28057 0x255c0c3805b0d86 0x2840b1897312b6 0x6444782e9146a) (w 0x7d4017403182aa 0x115a01ac8b504b6 0x139404a87170a52 0x255c0c389db0d86))) (q (q (w 0x58c4b9895b0f9a 0xa401880350142 0x101c09181570f56 0x10543a288d70382) (w 0x2ca4122802b1656 0x23cc40f800702aa 0x6443c8003111e 0x8400788b5000a)) (q (w 0x5e13180170046 0x96c3bf808b005d 0x6647282f51156 0x7841dd8bb91309) (w 0x101c00c40218f8a 0x8407b81630382 0x2154007886f02aa 0x221c17a80050666))))) (q (q (q (q (w 0x1c00b88e50006 0xb2002c00104c6 0x22043ba888d0112 0x1e00780030fba) (w 0x8b200bc0270e95 0x1200cc1d7143e 0x3502002c001001a 0x33245b98cc100c2)) (q (w 0x3c022400d872e 0x8400180568043 0x40c00f4021988a 0x142d283330006) (w 0x1dd42518006803f 0x221c44080050066 0x1340108003001e 0x84007801a800f))) (q (q (w 0xb32003c001000e 0x1dac5f5849905e6 0x143f5803301d2 0x1f8400187dd0fb6) (w 0x134010801f001e 0x4e4003c001000e 0x3c019401b8006 0x4002801b009a)) (q (w 0xe9a003c0070412 0x144c07e8c1302f2 0x55400e80c5027a 0x90c543859b01ce) (w 0x3c00188630156 0x6e0028905000e 0x382010c00313a5 0x3ec3e883bb0aaa)))) (q (q (q (w 0x181c711887d11b6 0x6c0108023801e 0x24144318b2b0032 0xba00ccd2d000e) (w 0x128c07b81c1080e 0x8c514815505e6 0x181c4658e231c22 0x218c00d800f0042)) (q (w 0x3446968019000e 0x6e00f8c868033 0x1d2a006c1fd0019 0x6c00f8cb7003a) (w 0x25e2010c0070032 0x25ec26185150c56 0x2f6c0568047007e 0x2a9c26b85a7002a))) (q (q (w 0x3d45d58025033e 0x3c27d8155003a 0x6c0058105003e 0x840ff8019000a) (w 0x6400f874b000e 0x169412180b4802b 0x4b4002833300de 0xc64385a50043)) (q (w 0x1bc0028019002a 0x13e409240238666 0x77c0748aab086e 0x9540e88a6f00b2) (w 0x2ca40d085a5082a 0x4c0aa8c290172 0x98c00780f7000a 0x1c0118019001a))))))))) (q (q (q (w 0x2cac00b400d802a 0x1c00a8023001a 0x36407c874a801b 0x4e00380190036) (w 0x745d5810b01ad 0x2c007800302aa 0x1c006801b0e96 0x6400f80130032)) (q (w 0x1c64380170017 0xc03780208027 0x5600285a50666 0x34c0e78011012d) (w 0x5540078003042e 0x2cac00780d90066 0x2c0098015000a 0x1e0038019001a))) (w 0x1400780030011 0x400c8013000e 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h95 h97 h112 h125 h126
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2394490 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3986 u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,Z806,(R u98 Z1740 98),(R u126 Z3004 126)⟩,⟨⟨Z289,Z4067,Z289,Z289⟩,(R u82 Z1008 82),(R u98 Z1950 98),Z3439⟩,⟨⟨(R u65 Z441 65),Z4154,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1200,Z2185,Z3697⟩,⟨Z615,Z1411,Z2594,Z3911⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4010,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z862 65) 82),(R Z1794 u97 97),(R u59 Z3080 59)⟩,⟨⟨Z331,Z4095,Z331,Z331⟩,(R (R Z1074 u93 93) u117 117),Z2019,Z3498⟩,⟨Z498,Z1227,Z2230,Z3759⟩,⟨Z646,Z1439,Z2654,(R Z3930 u109 109)⟩⟩,⟨⟨⟨Z172,(R Z4029 u117 117),Z172,Z172⟩,(R u82 Z914 82),(R u98 Z1829 98),(R u126 Z3221 126)⟩,⟨⟨Z353,Z4117,Z353,Z353⟩,(R u82 Z1115 82),(R Z2058 u112 112),Z3594⟩,⟨Z544,(R u18 Z1293 18),(R Z2275 u112 112),Z3816⟩,⟨(R (R Z747 u31 31) u47 47),Z1538,(R (R Z2724 u55 55) u61 61),Z3950⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4047 u121 121),(R u65 Z231 65),(R u65 Z231 65)⟩,Z966,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3352⟩,⟨⟨Z400,(R Z4135 u112 112),Z400,Z400⟩,(R Z1178 u119 119),(R u34 Z2122 34),Z3637⟩,⟨Z565,(R u59 Z1350 59),(R (R Z2377 u109 109) u112 112),Z3868⟩,⟨Z784,(R (R Z1655 u95 95) u128 128),(R (R Z2884 u55 55) u64 64),Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3994,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z814,Z1752,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z309,Z4072,Z309,Z309⟩,(R u82 Z1012 82),(R (R Z1982 u47 47) u55 55),Z3460⟩,⟨⟨(R u65 Z449 65),(R (R Z4159 u117 117) u121 121),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1212,Z2198,Z3724⟩,⟨Z619,Z1421,(R u59 Z2608 59),(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4014,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z887 18),(R u34 Z1801 34),Z3113⟩,⟨⟨Z335,(R Z4104 u109 109),Z335,Z335⟩,(R u18 Z1082 18),Z2026,Z3524⟩,⟨Z512,Z1231,Z2241,Z3764⟩,⟨Z677,Z1455,Z2680,(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4034 u93 93),(R Z190 u66 66),(R Z190 u66 66)⟩,Z924,(R u98 Z1839 98),Z3319⟩,⟨⟨Z379,(R Z4121 u121 121),Z379,Z379⟩,Z1126,Z2065,Z3603⟩,⟨Z548,(R u82 Z1316 82),(R (R Z2299 u47 47) u61 61),Z3829⟩,⟨(R Z771 u95 95),(R u126 Z1542 126),Z2757,Z3955⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4053 u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z971 18),(R u34 Z1910 34),Z3380⟩,⟨⟨Z404,(R Z4139 u112 112),Z404,Z404⟩,Z1182,(R u98 Z2145 98),Z3644⟩,⟨Z585,Z1369,(R (R Z2459 u47 47) u64 64),Z3896⟩,⟨Z788,(R u34 (R u1 Z1666 1) 34),(R (R Z2906 u119 119) u128 128),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3998 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z825 u112 112),Z1777,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z317,(R Z4076 u121 121),Z317,Z317⟩,Z1027,(R (R Z2005 u111 111) u119 119),Z3465⟩,⟨⟨Z462,(R Z4165 u121 121),Z462,Z462⟩,Z1216,(R (R Z2217 u111 111) u123 123),Z3733⟩,⟨Z628,Z1427,Z2630,Z3921⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4020,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z901 82),(R u34 Z1811 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z342,Z4108,Z342,Z342⟩,(R u18 Z1094 18),Z2034,Z3540⟩,⟨Z518,Z1235,Z2253,Z3799⟩,⟨Z703,(R (R Z1471 u31 31) u61 61),Z2691,Z3940⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4039,(R u1 Z206 1),(R u1 Z206 1)⟩,Z948,Z1854,Z3327⟩,⟨⟨Z387,(R Z4126 u109 109),Z387,Z387⟩,(R (R Z1153 u31 31) u55 55),Z2077,Z3616⟩,⟨Z555,(R u82 Z1325 82),Z2330,Z3835⟩,⟨(R (R Z776 u95 95) u111 111),Z1606,(R u126 Z2794 126),Z3959⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4057 u93 93),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z981 18),(R u34 Z1922 34),Z3399⟩,⟨⟨(R u1 Z415 1),(R Z4144 u117 117),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1189,(R u98 Z2154 98),Z3661⟩,⟨Z590,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨Z792,(R u34 Z1716 34),(R Z2911 u128 128),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4005,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 (R u1 Z833 1) 18),Z1789,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z322,(R Z4083 u109 109),Z322,Z322⟩,Z1044,Z2011,Z3491⟩,⟨(R Z484 u2 2),Z1223,Z2223,Z3741⟩,⟨Z633,Z1432,(R (R Z2645 u119 119) u123 123),Z3925⟩⟩,⟨⟨⟨Z139,(R Z4025 u112 112),Z139,Z139⟩,(R u82 Z907 82),(R u34 Z1815 34),(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨Z346,Z4112,Z346,Z346⟩,(R u82 Z1108 82),Z2044,Z3560⟩,⟨Z539,Z1264,Z2265,Z3806⟩,⟨Z721,Z1502,Z2707,(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4043,(R u65 Z221 65),(R u65 Z221 65)⟩,Z961,Z1868,Z3337⟩,⟨⟨Z396,(R (R Z4130 u109 109) u121 121),Z396,Z396⟩,Z1158,(R (R Z2112 u97 97) u109 109),Z3620⟩,⟨Z559,(R u82 Z1334 82),Z2344,Z3855⟩,⟨Z780,Z1643,Z2859,Z3964⟩⟩,⟨⟨⟨Z281,(R Z4061 u93 93),Z281,Z281⟩,(R u82 Z998 82),(R u98 Z1942 98),Z3424⟩,⟨⟨Z429,(R Z4148 u121 121),Z429,Z429⟩,Z1196,(R u98 Z2163 98),Z3684⟩,⟨Z610,Z1394,(R u98 (R u82 Z2577 82) 98),Z3906⟩,⟨Z796,(R u98 Z1735 98),Z2932,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3988,(R u1 Z9 1),(R u1 Z9 1)⟩,Z808,(R u98 Z1742 98),Z3007⟩,⟨⟨Z293,Z4068,Z293,Z293⟩,(R u82 Z1009 82),Z1955,Z3446⟩,⟨⟨(R u65 Z443 65),(R Z4155 u121 121),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1202,(R u59 Z2186 59),Z3716⟩,⟨Z616,Z1412,(R u59 Z2596 59),Z3912⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4011 u121 121),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z864 65) 82),(R Z1795 u97 97),(R u59 Z3081 59)⟩,⟨⟨Z332,(R Z4097 u121 121),Z332,Z332⟩,(R (R Z1075 u93 93) u117 117),Z2020,Z3500⟩,⟨(R Z507 u66 66),Z1228,Z2233,Z3761⟩,⟨(R (R Z669 u93 93) u109 109),Z1440,Z2671,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z173,Z4030,Z173,Z173⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1836 98),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z375,Z4118,Z375,Z375⟩,(R u82 Z1119 82),(R Z2059 u112 112),Z3595⟩,⟨Z545,(R u18 Z1299 18),Z2285,Z3817⟩,⟨(R (R Z748 u31 31) u47 47),(R u126 Z1539 126),(R (R Z2726 u55 55) u61 61),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4048,(R u65 Z232 65),(R u65 Z232 65)⟩,Z967,(R (R (R Z1904 u97 97) u109 109) u117 117),Z3357⟩,⟨⟨Z401,(R (R Z4136 u112 112) u117 117),Z401,Z401⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2128 34),Z3639⟩,⟨Z568,(R u59 Z1351 59),(R (R Z2456 u47 47) u64 64),Z3875⟩,⟨Z785,(R (R Z1656 u95 95) u128 128),Z2897,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3995,(R u65 Z24 65),(R u65 Z24 65)⟩,Z815,Z1768,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z310,Z4073,Z310,Z310⟩,Z1021,(R (R Z1983 u47 47) u55 55),Z3462⟩,⟨⟨(R u65 Z450 65),(R Z4160 u117 117),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1213,Z2200,Z3725⟩,⟨Z620,Z1424,(R u59 Z2609 59),Z3916⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4017,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z890 18),(R u34 Z1802 34),Z3117⟩,⟨⟨Z336,(R Z4105 u112 112),Z336,Z336⟩,(R u18 Z1083 18),Z2028,Z3536⟩,⟨Z513,Z1232,Z2242,Z3784⟩,⟨Z681,Z1464,Z2681,Z3936⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4035,(R Z191 u66 66),(R Z191 u66 66)⟩,Z934,(R u98 Z1840 98),Z3321⟩,⟨⟨Z381,Z4122,Z381,Z381⟩,Z1129,Z2068,Z3604⟩,⟨Z550,(R u82 Z1319 82),(R (R Z2300 u47 47) u61 61),Z3830⟩,⟨(R (R Z773 u95 95) u111 111),(R u126 Z1545 126),(R Z2778 u62 62),(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4054 u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z972 18),(R u34 Z1911 34),Z3385⟩,⟨⟨Z405,Z4141,Z405,Z405⟩,Z1184,(R u98 Z2148 98),Z3647⟩,⟨Z586,Z1370,(R (R Z2460 u47 47) u64 64),Z3897⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),(R (R Z2907 u119 119) u128 128),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3999 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z826 u112 112),Z1778,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z318,Z4077,Z318,Z318⟩,Z1037,(R (R Z2008 u111 111) u119 119),Z3467⟩,⟨Z463,Z1217,(R (R Z2219 u111 111) u123 123),Z3735⟩,⟨Z630,Z1428,(R (R Z2641 u119 119) u123 123),Z3922⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4022,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z902 82),(R u34 Z1812 34),(R Z3121 u123 123)⟩,⟨⟨Z343,(R Z4109 u117 117),Z343,Z343⟩,(R u18 Z1095 18),Z2040,Z3542⟩,⟨Z519,Z1248,Z2257,Z3800⟩,⟨Z718,(R (R Z1473 u31 31) u61 61),Z2696,Z3942⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4040 u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,Z950,Z1855,Z3328⟩,⟨⟨Z388,(R Z4127 u109 109),Z388,Z388⟩,(R (R Z1154 u31 31) u55 55),Z2083,Z3617⟩,⟨Z556,(R u82 Z1328 82),Z2331,Z3845⟩,⟨Z777,(R (R Z1629 u31 31) u64 64),Z2795,Z3961⟩⟩,⟨⟨⟨Z275,(R Z4058 u93 93),Z275,Z275⟩,(R u18 Z985 18),(R u98 Z1932 98),Z3405⟩,⟨⟨(R u1 Z417 1),Z4145,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1190,(R u98 Z2157 98),Z3665⟩,⟨Z591,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),(R Z3902 u93 93)⟩,⟨Z793,(R u34 Z1719 34),(R u59 Z2926 59),(R Z3978 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4006,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 (R u1 Z836 1) 18),Z1790,(R u59 Z3042 59)⟩,⟨⟨Z328,(R Z4085 u112 112),Z328,Z328⟩,Z1052,Z2013,Z3493⟩,⟨Z486,Z1224,Z2224,Z3745⟩,⟨Z634,Z1433,(R (R Z2646 u119 119) u123 123),Z3926⟩⟩,⟨⟨⟨Z159,Z4026,Z159,Z159⟩,(R u82 Z909 82),(R u98 Z1826 98),(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨Z347,(R Z4114 u109 109),Z347,Z347⟩,(R u82 Z1109 82),Z2047,Z3582⟩,⟨Z541,(R (R Z1286 u93 93) u121 121),Z2269,Z3808⟩,⟨Z722,Z1503,Z2710,Z3946⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4044,(R u65 Z225 65),(R u65 Z225 65)⟩,Z962,Z1874,Z3339⟩,⟨⟨Z397,(R Z4131 u109 109),Z397,Z397⟩,Z1161,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3632⟩,⟨Z560,Z1337,(R Z2354 u62 62),Z3856⟩,⟨Z781,Z1649,(R (R Z2880 u55 55) u64 64),(R Z3965 u93 93)⟩⟩,⟨⟨⟨Z282,(R (R Z4062 u93 93) u121 121),Z282,Z282⟩,(R u82 Z999 82),(R u98 Z1943 98),Z3427⟩,⟨⟨(R u65 Z434 65),Z4149,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1197,Z2170,Z3686⟩,⟨Z612,Z1395,(R u98 (R u82 Z2583 82) 98),Z3907⟩,⟨Z797,(R u98 Z1736 98),(R Z2937 u61 61),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3991,(R u1 Z10 1),(R u1 Z10 1)⟩,Z809,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3015 u121 121)⟩,⟨⟨Z300,(R Z4069 u109 109),Z300,Z300⟩,(R u82 Z1010 82),Z1958,Z3452⟩,⟨⟨(R u65 Z446 65),Z4156,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1210,(R u59 Z2190 59),Z3719⟩,⟨Z617,Z1413,(R u59 Z2602 59),(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4012 u121 121),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 (R u65 Z866 65) 82),(R Z1796 u97 97),Z3111⟩,⟨⟨Z333,Z4099,Z333,Z333⟩,Z1076,Z2021,Z3505⟩,⟨(R Z509 u66 66),Z1229,Z2236,Z3762⟩,⟨(R (R Z670 u93 93) u109 109),Z1441,Z2678,Z3933⟩⟩,⟨⟨⟨Z184,(R Z4031 u121 121),Z184,Z184⟩,Z917,(R u98 Z1837 98),Z3317⟩,⟨⟨Z377,(R Z4119 u117 117),Z377,Z377⟩,(R u82 Z1120 82),(R Z2063 u112 112),Z3596⟩,⟨Z546,(R u18 Z1302 18),Z2294,Z3823⟩,⟨(R (R Z749 u31 31) u47 47),Z1540,Z2753,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4050 u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,Z969,Z1905,Z3359⟩,⟨⟨Z402,(R Z4137 u112 112),Z402,Z402⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2132 34),Z3641⟩,⟨Z575,(R u59 Z1357 59),(R Z2457 u47 47),Z3881⟩,⟨Z786,(R (R Z1657 u95 95) u128 128),Z2898,(R Z3971 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,Z817,Z1769,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z314,(R Z4074 u117 117),Z314,Z314⟩,Z1023,(R (R Z1984 u47 47) u55 55),Z3463⟩,⟨⟨(R u65 Z452 65),(R Z4162 u121 121),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1214,Z2205,Z3726⟩,⟨Z621,Z1425,(R u59 Z2614 59),Z3918⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4018 u93 93),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z891 18),(R u34 Z1803 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z340,Z4106,Z340,Z340⟩,(R u18 Z1087 18),Z2029,Z3538⟩,⟨Z516,Z1233,Z2247,Z3793⟩,⟨Z694,(R (R Z1469 u31 31) u61 61),Z2682,(R Z3937 u121 121)⟩⟩,⟨⟨⟨Z194,Z4036,Z194,Z194⟩,Z935,(R u98 Z1841 98),Z3323⟩,⟨⟨Z384,(R (R Z4124 u109 109) u112 112),Z384,Z384⟩,(R (R Z1151 u31 31) u55 55),Z2070,Z3613⟩,⟨Z551,(R u82 Z1322 82),(R (R Z2302 u47 47) u61 61),Z3831⟩,⟨(R (R Z774 u95 95) u111 111),(R u126 Z1546 126),(R Z2779 u62 62),Z3957⟩⟩,⟨⟨⟨Z244,(R (R Z4055 u93 93) u109 109),Z244,Z244⟩,(R u18 Z973 18),(R u34 Z1916 34),Z3388⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,Z1186,(R u98 Z2151 98),Z3649⟩,⟨Z587,Z1375,Z2488,Z3899⟩,⟨Z790,(R u34 (R u1 Z1669 1) 34),(R (R Z2909 u119 119) u128 128),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4000 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z828 u112 112),Z1780,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z319,Z4079,Z319,Z319⟩,Z1038,(R (R Z2009 u111 111) u119 119),Z3488⟩,⟨Z475,Z1218,(R (R Z2221 u111 111) u123 123),Z3738⟩,⟨Z631,Z1429,(R (R Z2642 u119 119) u123 123),Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4023,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z903 82),(R u34 Z1813 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z344,Z4110,Z344,Z344⟩,(R u82 Z1103 82),Z2041,Z3543⟩,⟨Z525,Z1254,Z2258,Z3801⟩,⟨Z719,Z1500,Z2697,Z3943⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4041 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,Z952,Z1866,Z3331⟩,⟨⟨Z390,(R (R Z4128 u109 109) u117 117),Z390,Z390⟩,(R (R Z1155 u31 31) u55 55),Z2088,Z3618⟩,⟨Z557,(R u82 Z1329 82),Z2333,Z3850⟩,⟨Z778,(R (R Z1630 u31 31) u64 64),(R u126 Z2799 126),Z3962⟩⟩,⟨⟨⟨Z276,(R Z4059 u93 93),Z276,Z276⟩,(R u18 Z986 18),(R u98 Z1936 98),Z3417⟩,⟨⟨(R u1 Z423 1),Z4146,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1191,(R u98 Z2158 98),Z3680⟩,⟨Z598,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3903⟩,⟨Z794,(R u34 Z1723 34),(R u59 Z2927 59),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4008 u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z838 1) 18),Z1791,Z3071⟩,⟨⟨Z329,Z4091,Z329,Z329⟩,(R Z1070 u93 93),Z2014,Z3495⟩,⟨Z491,Z1225,Z2228,Z3756⟩,⟨Z643,Z1436,Z2647,Z3928⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4027,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z910 82),(R u98 Z1827 98),(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨Z349,(R Z4115 u112 112),Z349,Z349⟩,(R u82 Z1113 82),Z2053,Z3589⟩,⟨Z542,(R (R Z1287 u93 93) u121 121),(R Z2270 u112 112),Z3809⟩,⟨Z723,Z1514,(R (R Z2721 u55 55) u61 61),Z3947⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4045 u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,Z963,Z1875,Z3341⟩,⟨⟨Z398,(R Z4133 u112 112),Z398,Z398⟩,Z1167,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3633⟩,⟨Z562,Z1341,(R u126 Z2374 126),Z3861⟩,⟨Z782,(R Z1653 u95 95),(R (R Z2881 u55 55) u64 64),Z3966⟩⟩,⟨⟨⟨Z287,(R Z4063 u93 93),Z287,Z287⟩,(R u82 Z1000 82),(R u98 Z1944 98),Z3432⟩,⟨⟨(R u65 Z437 65),Z4150,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1198,(R u59 Z2173 59),Z3688⟩,⟨Z613,Z1400,(R u98 (R u82 Z2586 82) 98),(R Z3908 u109 109)⟩,⟨Z804,(R u98 Z1737 98),(R Z2991 u62 62),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3993,(R u1 Z11 1),(R u1 Z11 1)⟩,Z811,Z1746,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z308,(R Z4070 u112 112),Z308,Z308⟩,(R u82 Z1011 82),(R (R Z1979 u47 47) u55 55),Z3458⟩,⟨⟨(R u65 Z447 65),(R Z4158 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1211,(R Z2192 u47 47),Z3721⟩,⟨Z618,Z1418,(R u59 Z2603 59),Z3914⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4013,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z886 18),Z1799,Z3112⟩,⟨⟨Z334,Z4103,Z334,Z334⟩,(R u18 Z1081 18),Z2025,Z3506⟩,⟨(R Z510 u66 66),Z1230,Z2240,Z3763⟩,⟨Z671,Z1446,Z2679,Z3934⟩⟩,⟨⟨⟨Z185,Z4032,Z185,Z185⟩,Z922,(R u98 Z1838 98),Z3318⟩,⟨⟨Z378,Z4120,Z378,Z378⟩,(R u82 Z1121 82),Z2064,Z3602⟩,⟨Z547,(R u18 Z1305 18),(R (R Z2297 u47 47) u61 61),Z3826⟩,⟨Z755,(R u126 Z1541 126),Z2756,Z3954⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4051 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,Z970,(R u34 Z1906 34),Z3378⟩,⟨⟨Z403,(R (R Z4138 u112 112) u121 121),Z403,Z403⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2135 34),Z3642⟩,⟨Z581,(R u59 Z1361 59),(R (R Z2458 u47 47) u64 64),Z3895⟩,⟨Z787,(R u34 (R u1 Z1663 1) 34),Z2904,(R Z3972 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3997 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,Z820,Z1770,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z315,Z4075,Z315,Z315⟩,Z1025,Z1991,Z3464⟩,⟨⟨Z459,Z4163,Z459,Z459⟩,Z1215,Z2211,Z3729⟩,⟨Z622,Z1426,(R Z2617 u55 55),Z3919⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4019,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z341,Z4107,Z341,Z341⟩,(R u18 Z1088 18),Z2031,Z3539⟩,⟨Z517,Z1234,Z2252,Z3794⟩,⟨Z695,(R (R Z1470 u31 31) u61 61),Z2690,Z3938⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4038,(R u1 Z205 1),(R u1 Z205 1)⟩,Z941,Z1852,Z3325⟩,⟨⟨Z385,(R Z4125 u109 109),Z385,Z385⟩,(R Z1152 u55 55),Z2076,Z3614⟩,⟨Z554,(R u82 Z1323 82),Z2329,Z3832⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1547 u93 93),(R u126 Z2793 126),(R Z3958 u121 121)⟩⟩,⟨⟨⟨Z247,(R (R Z4056 u93 93) u112 112),Z247,Z247⟩,(R u18 Z974 18),(R u34 Z1918 34),Z3395⟩,⟨⟨(R u1 Z411 1),(R Z4143 u117 117),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1187,(R u98 Z2152 98),Z3651⟩,⟨Z588,Z1381,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3900⟩,⟨Z791,(R u34 Z1715 34),(R (R Z2910 u119 119) u128 128),(R Z3976 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4004,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z829 u112 112),Z1781,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z320,Z4081,Z320,Z320⟩,Z1039,(R (R Z2010 u111 111) u119 119),Z3489⟩,⟨(R Z483 u2 2),Z1222,(R (R Z2222 u111 111) u123 123),Z3739⟩,⟨Z632,Z1430,(R Z2644 u123 123),(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4024 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z906 82),(R u34 Z1814 34),(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨Z345,(R Z4111 u121 121),Z345,Z345⟩,(R u82 Z1107 82),Z2043,Z3553⟩,⟨Z536,Z1259,Z2259,Z3803⟩,⟨Z720,Z1501,Z2699,Z3944⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4042,(R u1 Z213 1),(R u1 Z213 1)⟩,Z960,Z1867,Z3335⟩,⟨⟨Z395,(R Z4129 u109 109),Z395,Z395⟩,Z1156,Z2094,Z3619⟩,⟨Z558,(R u82 Z1332 82),Z2342,Z3854⟩,⟨Z779,(R (R Z1631 u31 31) u64 64),(R Z2802 u117 117),Z3963⟩⟩,⟨⟨⟨Z277,(R (R Z4060 u93 93) u117 117),Z277,Z277⟩,(R u82 Z997 82),(R u98 Z1937 98),Z3422⟩,⟨⟨(R u1 Z424 1),(R Z4147 u121 121),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1192,(R u98 Z2161 98),Z3682⟩,⟨Z604,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3904⟩,⟨Z795,(R u34 (R Z1729 u2 2) 34),(R u59 Z2928 59),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4009,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z859 65) 82),Z1792,(R u59 Z3079 59)⟩,⟨⟨Z330,(R Z4093 u117 117),Z330,Z330⟩,(R (R Z1071 u93 93) u117 117),Z2016,Z3496⟩,⟨Z497,Z1226,Z2229,Z3758⟩,⟨Z645,Z1438,Z2653,Z3929⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4028,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z912 82),(R u98 Z1828 98),(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨Z352,Z4116,Z352,Z352⟩,(R u82 Z1114 82),Z2056,Z3591⟩,⟨Z543,Z1288,(R Z2271 u112 112),Z3813⟩,⟨Z724,(R Z1525 u62 62),(R (R Z2722 u55 55) u61 61),Z3949⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4046,(R u65 Z227 65),(R u65 Z227 65)⟩,Z964,Z1882,Z3351⟩,⟨⟨Z399,(R Z4134 u112 112),Z399,Z399⟩,(R (R Z1177 u95 95) u119 119),Z2117,Z3635⟩,⟨Z564,(R u59 Z1345 59),(R u126 Z2375 126),Z3866⟩,⟨Z783,(R (R Z1654 u95 95) u128 128),(R (R Z2883 u55 55) u64 64),Z3967⟩⟩,⟨⟨⟨Z288,Z4065,Z288,Z288⟩,(R u82 Z1007 82),(R u98 Z1948 98),Z3434⟩,⟨⟨(R u65 Z440 65),(R Z4153 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1199,(R u59 Z2180 59),Z3690⟩,⟨Z614,Z1406,(R u98 (R u82 Z2587 82) 98),(R Z3909 u112 112)⟩,⟨Z805,(R u98 Z1739 98),(R u126 Z3003 126),(R Z3985 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
