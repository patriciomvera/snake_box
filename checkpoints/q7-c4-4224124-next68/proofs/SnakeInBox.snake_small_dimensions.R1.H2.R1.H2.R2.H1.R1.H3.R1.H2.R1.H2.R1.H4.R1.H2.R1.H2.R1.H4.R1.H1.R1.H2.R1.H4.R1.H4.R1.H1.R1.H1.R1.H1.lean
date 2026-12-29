import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s1091628 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1679437) (lf 3514795) (lf 141838208024582)) (node (lf 118209782210711) (lf 1777877) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416589993) (lf 15638257865) (lf 12416589993) (lf 12416589993)) (node (lf 12416524441) (lf 16779215036) (lf 12416524441) (lf 12416524441))) (node (node (lf 10403029131) (lf 8781650092016033906830) (lf 3416479) (lf 10403029131)) (node (lf 120407194820747) (lf 51133398294557) (lf 120407194820747) (lf 120407194820747)) (node (lf 12684992653) (lf 16040911023) (lf 12684992653) (lf 12684992653)) (node (lf 12685058205) (lf 3482023) (lf 12685058205) (lf 12685058205))) (node (node (lf 113810124955787) (lf 133605092925651) (lf 128657491050586) (lf 113810124955787)) (node (lf 1318945) (lf 1827023) (lf 1318945) (lf 1318945)) (node (lf 63225610018867) (lf 2023655) (lf 63225610018867) (lf 63225610018867)) (node (lf 127008023060679) (lf 3522863) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 14161436819) (lf 1540279456911474710) (lf 14161436819) (lf 14161436819)) (node (lf 1368103) (lf 1859683) (lf 1368103) (lf 1368103)) (node (lf 16443220149) (lf 135256306548920) (lf 16443220149) (lf 16443220149)) (node (lf 15638012041) (lf 3440975) (lf 15638012041) (lf 15638012041)))) (node (node (node (lf 9799024774) (lf 1695823) (lf 3391851) (lf 9799024774)) (node (lf 101715631349909) (lf 14564270233) (lf 101715631349909) (lf 101715631349909)) (node (lf 58827026571307) (lf 1925227) (lf 58827026571307) (lf 58827026571307)) (node (lf 1414163272303001626) (lf 2056439) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 11476885643) (lf 14027432081) (lf 1277980) (lf 11476885643)) (node (lf 51129237069837) (lf 1810651) (lf 51129237069837) (lf 51129237069837)) (node (lf 166029410254862) (lf 1666395641519685682) (lf 166029410254862) (lf 166029410254862)) (node (lf 1679561) (lf 3244315) (lf 1679561) (lf 1679561))) (node (node (lf 7600842263877932630150) (lf 133605092909203) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 10805829789) (lf 14967038159) (lf 10805829789) (lf 10805829789)) (node (lf 133603213615283) (lf 16577880279) (lf 133603213615283) (lf 133603213615283)) (node (lf 1035945575865450695) (lf 3506487) (lf 1035945575865450695) (lf 1035945575865450695))) (node (node (lf 1237015) (lf 118211661586583) (lf 1237015) (lf 1237015)) (node (lf 127005338443943) (lf 16242229475) (lf 127005338443943) (lf 127005338443943)) (node (lf 101717107957927) (lf 2056427) (lf 101717107957927) (lf 101717107957927)) (node (lf 58829979639883) (lf 3408215) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 13355835527) (lf 1504245711217672206) (lf 3391859) (lf 13355835527)) (node (lf 50029725442059) (lf 1558296054712582170) (lf 50029725442059) (lf 50029725442059)) (node (lf 129205167038635) (lf 1126030764498763946) (lf 129205167038635) (lf 129205167038635)) (node (lf 1126003273486450858) (lf 2023647) (lf 1126003273486450858) (lf 1126003273486450858))) (node (node (lf 918820095555379338) (lf 50033618231379) (lf 1490998) (lf 918820095555379338)) (node (lf 1288047087694594070) (lf 14832803997) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 1071953480082866342) (lf 9224480056519836713138) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1630279) (lf 3490079) (lf 1630279) (lf 1630279))) (node (node (lf 7674638256168252833928) (lf 1089990970819895442) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 10805813393) (lf 14967087313) (lf 10805813393) (lf 10805813393)) (node (lf 1089971177462849682) (lf 16577650871) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1646665) (lf 3506491) (lf 1646665) (lf 1646665))) (node (node (lf 47830433718279) (lf 9076798002144061472918) (lf 47830433718279) (lf 47830433718279)) (node (lf 127005875298439) (lf 196819494387750) (lf 127005875298439) (lf 127005875298439)) (node (lf 1107986675685277846) (lf 16846315707) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 113813212455051) (lf 3539287) (lf 113813212455051) (lf 113813212455051)))) (node (node (node (lf 13745036271623) (lf 8191291231262545068174) (lf 3539315) (lf 13745036271623)) (node (lf 85231410240267290920763402) (lf 9224371956933029675162) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1053944579064422538) (lf 16040943847) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1548349) (lf 3227907) (lf 1548349) (lf 1548349))) (node (node (lf 43433863553039) (lf 50033618214931) (lf 1785946) (lf 43433863553039)) (node (lf 88521357615247) (lf 14832803997) (lf 88521357615247) (lf 88521357615247)) (node (lf 97318457409680) (lf 16443662549) (lf 97318457409680) (lf 97318457409680)) (node (lf 56630151012359) (lf 3408175) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 12013723795) (lf 9003002018649834406036) (lf 12013723795) (lf 12013723795)) (node (lf 1417385) (lf 122060556402848) (lf 1417385) (lf 1417385)) (node (lf 12685058227) (lf 16443449529) (lf 12685058227) (lf 12685058227)) (node (lf 14564335817) (lf 3178821) (lf 14564335817) (lf 14564335817))) (node (node (lf 118209782161559) (lf 48934106505241) (lf 118209782161559) (lf 118209782161559)) (node (lf 1384489) (lf 9076870068535266394278) (lf 1384489) (lf 1384489)) (node (lf 12416639157) (lf 16846332125) (lf 12416639157) (lf 12416639157)) (node (lf 1053962173398221003) (lf 3490139) (lf 1053962173398221003) (lf 1053962173398221003))))) (node (node (node (node (lf 1138823) (lf 14027432139) (lf 3408231) (lf 1138823)) (node (lf 118209782145159) (lf 14564368537) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416524425) (lf 15638257833) (lf 12416524425) (lf 12416524425)) (node (lf 833265998702641304) (lf 137455329837244) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 13624254603) (lf 14027448525) (lf 1179664) (lf 13624254603)) (node (lf 120409073901723) (lf 1567303803253391388) (lf 120409073901723) (lf 120409073901723)) (node (lf 846773498580123788) (lf 16040714415) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12684992669) (lf 3514795) (lf 12684992669) (lf 12684992669))) (node (node (lf 96217938911367) (lf 118211795902611) (lf 96217938911367) (lf 96217938911367)) (node (lf 18144022470681) (lf 1826975) (lf 18144022470681) (lf 18144022470681)) (node (lf 63225878470707) (lf 2023639) (lf 63225878470707) (lf 63225878470707)) (node (lf 127008023109831) (lf 3408183) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 7748434236364146507923) (lf 1540279456911376406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 56628003282983) (lf 63229100089443) (lf 56628003282983) (lf 56628003282983)) (node (lf 1396146674501828630) (lf 135255501242552) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 8560262142083443769480) (lf 3457359) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 4764917767) (lf 183623744045126) (lf 3457387) (lf 4764917767)) (node (lf 1269787) (lf 1794139) (lf 1269787) (lf 1269787)) (node (lf 58827831894059) (lf 1630361895557480490) (lf 58827831894059) (lf 58827831894059)) (node (lf 1414163272302936090) (lf 2056431) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 13624369291) (lf 14027399313) (lf 128653330300956) (lf 13624369291)) (node (lf 103914654638235) (lf 14832853205) (lf 103914654638235) (lf 103914654638235)) (node (lf 166029410222094) (lf 1666395090623021106) (lf 166029410222094) (lf 166029410222094)) (node (lf 1745097) (lf 3408159) (lf 1745097) (lf 1745097))) (node (node (lf 1224996691971784716) (lf 1089990970954121427) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 10805829785) (lf 14967038111) (lf 10805829785) (lf 10805829785)) (node (lf 102816619585683) (lf 16577880247) (lf 102816619585683) (lf 102816619585683)) (node (lf 963883583378350214) (lf 3522871) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 47830433718291) (lf 9076798002144061571270) (lf 47830433718291) (lf 47830433718291)) (node (lf 127005875314855) (lf 16242262243) (lf 127005875314855) (lf 127005875314855)) (node (lf 101717107957911) (lf 2056411) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033081278475) (lf 3424599) (lf 50033081278475) (lf 50033081278475)))) (node (node (node (lf 13355901063) (lf 114912858300559) (lf 3424627) (lf 13355901063)) (node (lf 50031738724379) (lf 1558295504352788506) (lf 50031738724379) (lf 50031738724379)) (node (lf 129205167055019) (lf 1126030764498567338) (lf 129205167055019) (lf 129205167055019)) (node (lf 1126003273486450842) (lf 1958111) (lf 1126003273486450842) (lf 1126003273486450842))) (node (node (lf 1171471) (lf 63227757764691) (lf 1523770) (lf 1171471)) (node (lf 1288047087694594062) (lf 1810637) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 1071953480082866318) (lf 2007157) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 47834058006599) (lf 3522847) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 3422773267) (lf 1089990970954113170) (lf 3422773267) (lf 3422773267)) (node (lf 10805780625) (lf 14967087265) (lf 10805780625) (lf 10805780625)) (node (lf 1089973376486105234) (lf 16577896665) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14027399367) (lf 3522875) (lf 14027399367) (lf 14027399367))) (node (node (lf 47832447000599) (lf 9076798001593970114710) (lf 47832447000599) (lf 47832447000599)) (node (lf 819750800968704134) (lf 196819494158374) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1107986675685179542) (lf 16846250203) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 129207314784459) (lf 3391835) (lf 129207314784459) (lf 129207314784459)))) (node (node (node (lf 900812294652559497) (lf 8781587041621250719886) (lf 3252619) (lf 900812294652559497)) (node (lf 120407060603019) (lf 9224371956933029609626) (lf 120407060603019) (lf 120407060603019)) (node (lf 368683) (lf 16040943823) (lf 368683) (lf 368683)) (node (lf 12685107381) (lf 3293443) (lf 12685107381) (lf 12685107381))) (node (node (lf 43432789794823) (lf 63227757748243) (lf 1884262) (lf 43432789794823)) (node (lf 88521357582479) (lf 14832738461) (lf 88521357582479) (lf 88521357582479)) (node (lf 97318457376912) (lf 2007253) (lf 97318457376912) (lf 97318457376912)) (node (lf 118211393167559) (lf 3440943) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 14161207443) (lf 1761367) (lf 14161207443) (lf 14161207443)) (node (lf 1482921) (lf 122060556337312) (lf 1482921) (lf 1482921)) (node (lf 16443154611) (lf 15638143161) (lf 16443154611) (lf 16443154611)) (node (lf 15638077641) (lf 3227973) (lf 15638077641) (lf 15638077641))) (node (node (lf 100615985488019) (lf 1777879) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879653543) (lf 9076843046387410583718) (lf 11879653543) (lf 11879653543)) (node (lf 12416639145) (lf 16846135485) (lf 12416639145) (lf 12416639145)) (node (lf 981897982156300426) (lf 3539291) (lf 981897982156300426) (lf 981897982156300426))))) (node (node (node (node (lf 1204359) (lf 14832738507) (lf 3424615) (lf 1204359)) (node (lf 7896026202252887867526) (lf 1777865) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15637881001) (lf 15638012073) (lf 15637881001) (lf 15637881001)) (node (lf 32439015923739) (lf 16779018428) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 11476787339) (lf 14027448521) (lf 1245208) (lf 11476787339)) (node (lf 120409073868939) (lf 14832853205) (lf 120409073868939) (lf 120409073868939)) (node (lf 25841409253391) (lf 1990771) (lf 25841409253391) (lf 25841409253391)) (node (lf 851282596235411612) (lf 3547567) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 113810124955783) (lf 133605361377491) (lf 113810124955783) (lf 113810124955783)) (node (lf 18144022470673) (lf 14967070927) (lf 18144022470673) (lf 18144022470673)) (node (lf 63225610002451) (lf 2023607) (lf 63225610002451) (lf 63225610002451)) (node (lf 118211393151111) (lf 3424567) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 810733705035423890) (lf 1540278906820018198) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 56628540203047) (lf 133606435250403) (lf 56628540203047) (lf 56628540203047)) (node (lf 1396146674501730326) (lf 134155989614776) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 1663051) (lf 3490127) (lf 1663051) (lf 1663051)))) (node (node (node (lf 10134610055) (lf 183623744045070) (lf 3539307) (lf 10134610055)) (node (lf 50029859676187) (lf 1558296054712647754) (lf 50029859676187) (lf 50029859676187)) (node (lf 58827026554891) (lf 129207851638955) (lf 58827026554891) (lf 58827026554891)) (node (lf 1414162721943142426) (lf 2056415) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 13624500363) (lf 941365585509941392) (lf 1294366) (lf 13624500363)) (node (lf 1302559) (lf 14832853197) (lf 1302559) (lf 1302559)) (node (lf 131403384938639) (lf 9224480056519836844242) (lf 131403384938639) (lf 131403384938639)) (node (lf 1745101) (lf 3440927) (lf 1745101) (lf 1745101))) (node (node (lf 1224996691971784712) (lf 981902380739747986) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 10805829777) (lf 14966972575) (lf 10805829777) (lf 10805829777)) (node (lf 133603213631667) (lf 16577781975) (lf 133603213631667) (lf 133603213631667)) (node (lf 1035941177416278150) (lf 3391803) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 30238650343447) (lf 8191327264458147414166) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617059360903) (lf 1892455) (lf 100617059360903) (lf 100617059360903)) (node (lf 101717107859607) (lf 2056379) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410416455883) (lf 3473751) (lf 120410416455883) (lf 120410416455883)))) (node (node (node (lf 13356032135) (lf 113813078204559) (lf 3473779) (lf 13356032135)) (node (lf 50029859659795) (lf 120410684874907) (lf 50029859659795) (lf 50029859659795)) (node (lf 1053937981860438154) (lf 1126029114627145898) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1126003273486385306) (lf 137455464202462) (lf 1126003273486385306) (lf 1126003273486385306))) (node (node (lf 25840603766799) (lf 63228026200147) (lf 1687630) (lf 25840603766799)) (node (lf 1288047087694561294) (lf 14832738461) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 1071953480082833550) (lf 2007283) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 56630687948871) (lf 3178789) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 10403094675) (lf 14564368595) (lf 10403094675) (lf 10403094675)) (node (lf 725166411895472272) (lf 14832836769) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 7852171315) (lf 16443580633) (lf 7852171315) (lf 7852171315)) (node (lf 14564270279) (lf 3350935) (lf 14564270279) (lf 14564270279))) (node (node (lf 47832447049751) (lf 1777753) (lf 47832447049751) (lf 47832447049751)) (node (lf 1035923583082487942) (lf 131407277777095) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1107986125593821334) (lf 16846250171) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 120410282221707) (lf 3440987) (lf 120410282221707) (lf 120410282221707)))) (node (node (node (lf 2885902347) (lf 8781650092566125297806) (lf 3449251) (lf 2885902347)) (node (lf 120409073885339) (lf 9224371956382669815962) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992683) (lf 16040943791) (lf 12684992683) (lf 12684992683)) (node (lf 12685107373) (lf 3326211) (lf 12685107373) (lf 12685107373))) (node (node (lf 43433863667727) (lf 63228026183699) (lf 1917034) (lf 43433863667727)) (node (lf 999887088878043278) (lf 1827035) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 97318323159184) (lf 2007221) (lf 97318323159184) (lf 97318323159184)) (node (lf 127007486189767) (lf 3457327) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 12013756563) (lf 48934106587207) (lf 12013756563) (lf 12013756563)) (node (lf 1482925) (lf 122060287901856) (lf 1482925) (lf 1482925)) (node (lf 12685090997) (lf 135256306680024) (lf 12685090997) (lf 12685090997)) (node (lf 14027399305) (lf 3342661) (lf 14027399305) (lf 14027399305))) (node (node (lf 118208171532435) (lf 14564384921) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416524455) (lf 9076870068535266164902) (lf 12416524455) (lf 12416524455)) (node (lf 12416639129) (lf 16443482301) (lf 12416639129) (lf 12416639129)) (node (lf 1053955576194228362) (lf 3244381) (lf 1053955576194228362) (lf 1053955576194228362))))) (node (node (node (node (lf 1204363) (lf 14027432077) (lf 3457383) (lf 1204363)) (node (lf 101715631349911) (lf 1777817) (lf 101715631349911) (lf 101715631349911)) (node (lf 1400875) (lf 128108541313192) (lf 1400875) (lf 1400875)) (node (lf 1414163272303001642) (lf 16376365244) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 13624270987) (lf 14027448465) (lf 86871887822876) (lf 13624270987)) (node (lf 1286173) (lf 14832853197) (lf 1286173) (lf 1286173)) (node (lf 166029410254886) (lf 1666395641519816786) (lf 166029410254886) (lf 166029410254886)) (node (lf 178126521466952) (lf 3522833) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 113811198828687) (lf 120410953375891) (lf 113811198828687) (lf 113811198828687)) (node (lf 18144022437905) (lf 14967070879) (lf 18144022437905) (lf 18144022437905)) (node (lf 100617462112403) (lf 16577880295) (lf 100617462112403) (lf 100617462112403)) (node (lf 127008023044231) (lf 3473719) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 954862087519273109) (lf 119311441748119) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 56628003266567) (lf 15705358563) (lf 56628003266567) (lf 56628003266567)) (node (lf 1396146124410372118) (lf 2056435) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 50033081294923) (lf 3539279) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 11208351879) (lf 183623744012302) (lf 3482023) (lf 11208351879)) (node (lf 50029725442067) (lf 1558296054712647706) (lf 50029725442067) (lf 50029725442067)) (node (lf 10994520702001000833034) (lf 1126030764498763978) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 103916399648923) (lf 2023663) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 7453250302387237781643) (lf 1728595) (lf 1425454) (lf 7453250302387237781643)) (node (lf 10551681742394114621454) (lf 1810645) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 792729753094504590) (lf 9224480056519836844210) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14228750536) (lf 3473695) (lf 14228750536) (lf 14228750536))) (node (node (lf 114910844690577) (lf 1089988771796639890) (lf 114910844690577) (lf 114910844690577)) (node (lf 10805813401) (lf 14967087321) (lf 10805813401) (lf 10805813401)) (node (lf 1089973376620331187) (lf 16577781943) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1035945575462789254) (lf 3473723) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 47830836387863) (lf 9076798002144061571222) (lf 47830836387863) (lf 47830836387863)) (node (lf 127005875364007) (lf 196819494387782) (lf 127005875364007) (lf 127005875364007)) (node (lf 1107986675685277862) (lf 16846315739) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 129206509478091) (lf 3490135) (lf 129206509478091) (lf 129206509478091)))) (node (node (node (lf 7305658333200028598407) (lf 8781650092566125297862) (lf 3506547) (lf 7305658333200028598407)) (node (lf 50031738740763) (lf 9224371956933029675210) (lf 50031738740763) (lf 50031738740763)) (node (lf 1053944578930204810) (lf 9224444022773874507946) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1126002723126591642) (lf 3162371) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 43432789811215) (lf 63228026216531) (lf 1753174) (lf 43432789811215)) (node (lf 88521357615255) (lf 1810589) (lf 88521357615255) (lf 88521357615255)) (node (lf 1071952929991475342) (lf 16443662517) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 47834057990151) (lf 3309867) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 10403111059) (lf 14832836821) (lf 10403111059) (lf 10403111059)) (node (lf 160532187676712) (lf 122060556402896) (lf 160532187676712) (lf 160532187676712)) (node (lf 12416622771) (lf 16443580601) (lf 12416622771) (lf 12416622771)) (node (lf 15638012103) (lf 3547567) (lf 15638012103) (lf 15638012103))) (node (node (lf 118207768879239) (lf 48934106603545) (lf 118207768879239) (lf 118207768879239)) (node (lf 1035927981128999046) (lf 9076870068535266394310) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1515577) (lf 16846119099) (lf 1515577) (lf 1515577)) (node (lf 129207314768011) (lf 3473755) (lf 129207314768011) (lf 129207314768011)))) (node (node (node (lf 9597722763) (lf 8781650092566125265038) (lf 3187075) (lf 9597722763)) (node (lf 120407194820755) (lf 1810525) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685025453) (lf 16040911055) (lf 12685025453) (lf 12685025453)) (node (lf 12685107357) (lf 3449251) (lf 12685107357) (lf 12685107357))) (node (node (lf 96217938911371) (lf 120410953392339) (lf 1982578) (lf 96217938911371)) (node (lf 999886538786652302) (lf 1827031) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466419) (lf 2023667) (lf 1466419) (lf 1466419)) (node (lf 113812943986823) (lf 3506479) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 14161240211) (lf 1540279456911474758) (lf 14161240211) (lf 14161240211)) (node (lf 12081004712) (lf 120960776274080) (lf 12081004712) (lf 12081004712)) (node (lf 16443187381) (lf 135256306679992) (lf 16443187381) (lf 16443187381)) (node (lf 15638143177) (lf 3408207) (lf 15638143177) (lf 15638143177))) (node (node (lf 100615985488007) (lf 14564384969) (lf 100615985488007) (lf 100615985488007)) (node (lf 15637749927) (lf 9076870067985174806694) (lf 15637749927) (lf 15637749927)) (node (lf 12416622745) (lf 16779215068) (lf 12416622745) (lf 12416622745)) (node (lf 1053962173263995018) (lf 3318163) (lf 1053962173263995018) (lf 1053962173263995018))))))
set_option maxRecDepth 65536 in
private def p1091628 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbda221c1d9035d 0xe8420342e585ca 0x36006821e880f 0x87c221c2030885) (w 0xece1d283b2888b 0x111e1de840f075d 0x882224c0970165 0x42c0944445888a)) (q (w 0x113604080be8897 0x113e0e981d904e1 0x10e2228c11d0701 0x3bc17c44538552) (w 0x115e0cf843288ab 0xf8a22cc34d0729 0x10041f243e3881e 0xe7c1e243e5877e))) (q (q (w 0xf161d183d0873f 0xeac1e8c4210799 0xf161e283f888b7 0xacc1578225035d) (w 0x6ba22ec2d905ba 0xa6a22fc2b3055e 0x11861b582ad03da 0x10ba1d0c3a10779)) (q (w 0x6ba1dec4350646 0x119621a84638446 0xeb41f5c41d07d5 0xeb2131c26308cf) (w 0xe941e0439f873e 0x11a61f583e08783 0xec2156c2ad035d 0x11c09943a38746)))) (q (q (q (w 0x11ae19a83608763 0x11b621a80410011 0xdd61ba81130625 0x11be02382cd017d) (w 0x59c0c483d10785 0x11c6160839482cf 0xfa4239c42107e5 0xcfc19a835c88eb)) (q (w 0x11e61f183ae88ef 0x101c1f6447b841e 0x11fe13180b488fb 0x4da240c41d07c1) (w 0x474189448381de 0x104e20e8412890b 0xf0e20884210785 0xed41cbc41f072d))) (q (q (w 0x43406bc0d70002 0x108420841098212 0x10442108402876b 0x8740e981ce8807) (w 0x10841dc44118442 0x28c14c43cd879a 0x121e0728164883f 0xdfa1d2c3a507a5)) (q (w 0xcfc17443d38666 0xaac15644898682 0xab61e983268557 0xdfa1e9c40f0815) (w 0x4ca0b0c38502c2 0x50c0c440fb81f6 0x102621084088917 0x119220ec41d0809))))) (q (q (q (q (w 0x6ba232c435044a 0xc8c10e425784ae 0x114236448d808e 0x32416d4045886a) (w 0x80c0e981ae88db 0x6ba247c2d704e2 0x42c2194491850a 0x4ec06c81388927)) (q (w 0x4ee171843c8273 0xc1a24ac1570305 0x125e1ae8361020a 0x3d2231c22508c5) (w 0x12660ba817101fa 0x69c000839707b1 0xf660a68174872f 0x126e1c7830506b9))) (q (q (w 0x11aa24ec1d50395 0x4141b0446b867e 0x81414c449f86ba 0x1bc058429d853a) (w 0x51e0a381708943 0xe5a210c4210755 0x7f2251c1e703d6 0x129614c82970056)) (q (w 0xb5c16c80d10459 0xcaa253c1ad0356 0x2c20c2c30b030a 0x10841f944a9812e) (w 0x25c14884a907e7 0x8e411883968843 0x8e614084908463 0xa34205840f07ed)))) (q (q (q (w 0xd9c1bf43f78616 0xc8c07d81368817 0x103e0a6832e81f7 0x2d21cfc39f02c5) (w 0x2c2248c26108ce 0xf740d3426384c6 0xfbe20083ee87bb 0x9ba1e5c3d70795)) (q (w 0x85a255c26b0026 0x9aa256c21d0022 0x73a257c4ab039a 0x2c2258c217095a) (w 0xc6c25844b380ea 0xbe407e8362896b 0xf6c0d344b78606 0xbe400a81ca834f))) (q (q (w 0xcd420543db85ee 0x118c0f784b08973 0xa5a25dc1af0636 0xa4225ec1f3054e) (w 0x9ec25744bf812e 0xfe620083f88983 0xc44187802d03f5 0x101624084048803)) (q (w 0xce619c82af0815 0x82a205c45f0815 0x70c1354481836a 0x131601b80b28987) (w 0x131e01b847b0165 0x1232230c2c508c1 0xd2c1ec448d859a 0x1176160845c87b3)))))) (q (q (q (q (q (w 0x129a25bc341096d 0xe6c00042b18562 0xe761ce80008737 0xe9a000c3990001) (w 0x106c000439987ae 0x69e20d81a68003 0xe721cdc3ff0735 0x7a4240439d87aa)) (q (w 0xf5623983de874f 0xf5e002805b0931 0x8421ffc1ed0961 0x234259421188d2) (w 0x120623c80b28837 0x7fa24cc4750525 0x129e10f8217004e 0x932264c0d105bd))) (q (q (w 0x18412644cb80b6 0x8a406882da849b 0x9408a42b5856a 0xdc240820c899b) (w 0x133e04684a08903 0x128a268c0c5098d 0xf54146423d847a 0x13561f9828e89a7)) (q (w 0x9c00181cf043d 0x136606384a089af 0x136e160831b0729 0xf5a26ec33b06fd) (w 0x104c1fa43d780c2 0xae415d81ae89bf 0x9ac02d82508573 0xc6417244e184e2)))) (q (q (q (w 0x65c0ce811485cb 0xd340e3827089c7 0x13960ac8150838f 0x139e14d805f049d) (w 0x6b415381f3097a 0x6d412f41f3857a 0xb961a382e4854f 0xd1e0d581d309c1)) (q (w 0x6ac1a681c109c1 0x17c0fe829a8383 0x1296252824f000e 0xab225ec4790419) (w 0xab61b58299045e 0x5d40b9815702a5 0x13ae03f80f109d3 0xd04276c3190729))) (q (q (w 0x13c618082f689df 0xf6e17b81d507b5 0xe12273c4e7052d 0x66c1c144f3890a) (w 0x1740a844f5867a 0xba227bc191032a 0xdcc0f944f98632 0xdce0a5817483e7)) (q (w 0x13ee1b481a30709 0xd04181817b06c5 0x8d611a823c89fb 0x12e211ec237054d) (w 0x1b405842a78556 0xaae0a6819280db 0x52619b81490661 0x936196824d065d))))) (q (q (q (q (w 0xcde10b81d50961 0x360e2800d04e1 0x7160d5833b092d 0x872258c4dd035d) (w 0x1d405a44dd804a 0x14060d882ee89ff 0x85a12bc20504ad 0x7bc25a450383ae)) (q (w 0xc041ae44b58352 0x141e19983288a0b 0xd04181818106c5 0xc7c0de84f08a13) (w 0x142e11b826089e3 0x1242286c23704bd 0x992248c06f046e 0x62a287c28d08ea))) (q (q (w 0xa1422f43c5878a 0xe9a288c2dd05b6 0x592289c1e909a6 0x88c11c45158796) (w 0x146615482d68a2f 0x894152836b0961 0xa9628c822308c6 0xd8a28cc093051d)) (q (w 0x9f4138451b868a 0x3ec07b813684fb 0xa6c02f829681f7 0x11fe037847e826f) (w 0xe4428ec047043d 0x954265451f871e 0x132e10181fe84ab 0x8460da82110479)))) (q (q (q (w 0x126611b84990479 0x1486149847504bd 0xc9a291c08d0165 0xf0c0b244038806) (w 0xd8c1998177064e 0x16400443c386ba 0x132e265821e8a4b 0x9cc13781d50399)) (q (w 0x149e077817284e7 0xbdc17f80ff01e5 0x3fe072812a81e7 0x36c07e815302e1) (w 0xe5207ac4e901ea 0x38c06b452986d2 0x50c19440d781ce 0x50c1da832881c7))) (q (q (w 0x14ae18d852881cf 0x77e0ef81d704e1 0xd8424f815d0305 0x3c00882fe8a5b) (w 0x27c02d80be801f 0x64e27181928a5f 0x21600180070109 0xcc2271c1d7043d)) (q (w 0x6f422f453186ce 0x14d60eb81ce8a67 0x136a0e7c1d5039d 0xcd420741d586d2) (w 0xd141ca440f86da 0x10d401e842c89b7 0x43c1cd83b68a6f 0xe6e1ea820c821f))))))) (q (q (q (q (q (q (w 0xfe01f80430011 0xede21d81b5086d 0x13da1eac1910865 0xe2c1c04539833a) (w 0xdde1bb829a8a77 0x40608080fd025d 0x3da097c0ef0091 0x4cc098804301fa)) (q (w 0x3f60f4820a81ef 0x2fa099c49f0305 0xe02292c5250092 0x79c118453d866a) (w 0x57c1c041eb83d6 0x8a411581ae8463 0x97c234820a8a7f 0x9f615f827c84bf))) (q (q (w 0xfc2242c1e50909 0xafc26045418782 0x101620282ee8983 0xbe2201c40305dd) (w 0xa7c1c242f98606 0x8641c9821a8a87 0xae40d183868433 0xae611b850e8437)) (q (w 0xc1a2a2c2370a31 0x6b4116454783b6 0x56c0b741ab8356 0x9ac0eb84ae835b) (w 0x9601281308a93 0x5cc0b7805902a5 0x4c6157838680b3 0x4d2294c31d0a51)))) (q (q (q (w 0x30c0364025804a 0x9ac0eb836280db 0xd9c29e41358686 0x95613382548a7b) (w 0xdd2133c36d09e9 0xd042784375863a 0xb2e165844c89e3 0x103a226c2c90985)) (q (w 0xb1c297440f8696 0xd1e0ec8346858f 0x13ca006c2c90019 0x30c26744c386d2) (w 0x4d613f8134899f 0x13aa13fc3430981 0xc8c07d44c1800a 0x12ee16084ba81f7))) (q (q (w 0x11320d4c1a907fd 0xd3c260434d869a 0x6a616281a887ff 0x120a162c2bf091d) (w 0x1ec0a3444d8642 0x56c02e8152828f 0x10420a9c0bf02e2 0xd3c293415b805a)) (q (w 0xa7c2a284528823 0x123e0f482928907 0x12f2260c1e90615 0xe0a057c0af03d2) (w 0xdc40c844eb86da 0x13ce01881228323 0x13d618381db0a05 0xa6a22cc32108b1))))) (q (q (q (q (w 0xd2c198409d813a 0xc4c27c83148697 0x6460a681908627 0xd8a118c3890461) (w 0xd920ecc1db03b2 0x11c216ac37d05aa 0x5ec06f4315863e 0xdac1c1417b82f2)) (q (w 0x13e61b5837e88e3 0x109a08cc11909e5 0x1122213c093012e 0x832223c129088e) (w 0x13ce094844987ca 0x64201ac035088d 0x8dc07141118222 0xd2e0a6834a81c7))) (q (q (w 0xa42223c1b5041d 0x42c01a43c5878a 0x3a607482f8806b 0x6a217cc08b017d) (w 0xa0c29f41a98446 0xe0a141c2d905b6 0xd8a281c367066a 0x117c16c45278602)) (q (w 0x61e08581868a5f 0x57e0af815d0701 0x146a2a2c1e50431 0xa260be83010512) (w 0x5660ac815d02dd 0x62a141c0d30505 0xf36085844b079a 0xe7e03a839f0965)))) (q (q (q (w 0x2d22a5c37d06c1 0xd822a6c06f007a 0x9322a7c33d02fe 0xe4211424d866a) (w 0x154e0958551886a 0xe122aac17706c5 0xaee0d1838d0576 0x155e00083a90131)) (q (w 0x8d61488235051d 0xa460d181a101bd 0x12022acc4570851 0x62a2adc1e9011a) (w 0x56402c455d8332 0x5b413482fe80b3 0x13a400a80f482b3 0x70c13840f587ae))) (q (q (w 0x70e1b484ee82db 0xdfa134c36909d9 0xb8c15643d78712 0x13b60138048855b) (w 0x14721a5c3710695 0xc8422a42cd859a 0x5261b8814888ab 0x64a118c15d0461)) (q (w 0x3142ad419386da 0xb3619182cc86e3 0x52222ac34f08a9 0x24c2154149867e) (w 0x13be1d281888857 0x139a28ec29f0505 0x2ba221c2db0886 0xdbc14b40af811a)))))) (q (q (q (q (q (w 0x1842744245848a 0xe3c0b9436f82ea 0x886191822082e7 0x10f421c848f0869) (w 0x137601684dc891f 0x10ec21f82ad0879 0x156e1db8434855b 0x13e20b9c06902e5)) (q (w 0x8e22afc3350552 0x28c165456183da 0x14076804309d2 0x64a021c08306a2) (w 0xdcc1b740ed8296 0xd1426d8299025a 0x4b604f807b017e 0x2960fa80a50535))) (q (q (w 0xe2c19084ed0535 0xb2c09781748297 0x64e1ad8410825f 0xc7c1a7815906c1) (w 0x6ec22f4159869a 0xdce043846a86a3 0xcba042c085017d 0xcfc1b0849f092a)) (q (w 0xcd429685028823 0x13a610281f8892b 0xfcc276c097051d 0x30c21645038952) (w 0x13ca061c429084a 0xc741ca40398072 0x158e19082f6863b 0x159611580d305b9)))) (q (q (q (w 0xdcc197816b0821 0x76c0ef82e70a22 0xd74235845f0602 0xd9c0b5c349066a) (w 0x2040af8182865f 0x10e4281842c8823 0x1a41b980c10822 0x117c0ed81df0a22)) (q (w 0xcd424f835d053e 0x1524117846b0692 0xd741b3832f0386 0xcbe15f8349066a) (w 0xcba208c4270311 0x7a401c432f84f6 0xf6201cc43d0846 0x3a2078c0f10106))) (q (q (w 0x3ac0b740e98642 0x10ca075c14d02f6 0x33416e416f865e 0x14b429e432f8456) (w 0x76c0ef851106e6 0xd2413d845f06ba 0xa320efc2bf066a 0x6421cdc1e90736)) (q (w 0x442014c2ab0052 0x3ac06f4111833a 0x24014819b033a 0xd2c124834901e2) (w 0x9540b84029866a 0xb9c088817b08d6 0x103c0a6834b0052 0x77c0b783350692))))) (q (q (q (q (w 0x1bc131402986ce 0x3c616184da81d7 0xb5a088c46704c9 0xdc05a414d8a96) (w 0x6461b6853882df 0x66e0f4810b09e5 0x6b60bc81ad06c1 0xdda0b6c2c902d9)) (q (w 0xdd421e40a38146 0x794051843903d2 0x132c11041df8586 0x9261a782fe8443) (w 0x83212ac4df0525 0x1c41cb42ab8aa2 0x142c1508091011e 0x11cc1f5828d0526))) (q (q (w 0x23e11b83df07c2 0x24622384690479 0x6c42ad80ef0491 0x10041598384847b) (w 0xb0415e8393071a 0xa860a1839e8493 0xe440d882f7076d 0x12dc2ad42c98726)) (q (w 0xfac193826505c2 0xe4c1d583ad076a 0xe4424f83330582 0x10e415f8437046e) (w 0x14fc2114349857a 0x31e06080c705be 0x5bc211853f0991 0x133c21482b7018e)))) (q (q (q (w 0xcec19a843f0692 0xaf421c8391093e 0x10dc03782c1086a 0x31e161842d057e) (w 0x142c1a4c4b9087d 0xafc21b83ad07d6 0xdfa1a7c2bd0872 0x25c0c54375871a)) (q (w 0x924083819908ae 0x10ec171843d0622 0xd5419382e107b6 0xe941da83750666) (w 0x8dc28583f107d2 0x133c21484b9087e 0x31c13a82cf069e 0xe4c1c8838d00de))) (q (q (w 0xafc21b82c3085a 0x31e16082bd0872 0x10a4211808d098d 0xb7c06080cf01a6) (w 0xb8c21e830f0406 0x117c0d782370806 0xcd4182843f05d2 0x10ec2ad81c50666)) (q (w 0x604284849f06c6 0xe340638425050e 0xb0c21683930722 0xaf421c82bf086e) (w 0x1562063c2c1086a 0xdfa124c097011a 0xb7e1c682cf06aa 0xcf41b0815d0705)))))))) (q (q (q (q (q (q (q (w 0xd821bac391071a 0xe441c6833d02be 0x47c090805082bf 0x100409d840280a3) (w 0xccc21f82e9046e 0x108c02883810a7a 0x23421d855b09a2 0xb44214830103c2)) (q (w 0xadc22f82b305a6 0xb0c2168393071a 0xaf421c82bf086e 0x57c06f82c1086a) (w 0xa4a028c0c705be 0x48621c848f090a 0x994085823d085d 0x5c41888069087a))) (q (q (w 0xc9c218813f05c2 0x104c24584110316 0xfec1fa83a507d6 0x10fc21982370242) (w 0x474124833306ae 0x12e40cc819d0346 0x37c028838506fe 0xe4c1c8838d02be)) (q (w 0x10dc161842d0582 0x31c15e8439057e 0xecc267405185be 0xc9c0be8419084a) (w 0xd741e183330862 0xb3c1ac837e8277 0xb0c216838d0276 0xb8415e8439086e)))) (q (q (q (w 0xbf407084350592 0x156c1c880510362 0x4ee1c982bf0582 0x9d41fa83eb04c1) (w 0xcd4172835d091e 0xaf41c8813b087e 0x156c0d88051086e 0x60a09dc2bf0582)) (q (w 0xd740ab8169050e 0x8dc21f83350662 0x156c17e813b045e 0xe4c1c8838d0362) (w 0x10e415f84370582 0x4ee02880c7057a 0x9d414380c304c5 0xafc21b82c3085a))) (q (q (w 0xa3c090854282bf 0x8dc13283e908e6 0xcf419a80df087e 0xe3409d815f06ba) (w 0x10dc16083930722 0x31c15e8439057e 0x10c2090c42900a2 0x1d409dc42502fa)) (q (w 0x10b4090815f80de 0x48615f84370586 0xb241328475091d 0x10dc21f82eb046e) (w 0x10d415e8439057e 0x133a0b4c0510582 0xa1c212806f069e 0x4841b18275059e))))) (q (q (q (q (w 0xb0c21683910852 0xaf421c82bf086e 0xaec06f412180a2 0xd8c1af8239067a) (w 0x57406f41718722 0xaec11ec38303c3 0xadc1c6823906b2 0x13ec0af816884c7)) (q (w 0xd741ba833501be 0x10b41c8817104c6 0x31c15f84370586 0x14609082b700a2) (w 0x10a415b82910709 0x10e40638051011a 0xaf4161838d085a 0x31e1f9829280a3))) (q (q (w 0x93a090c2b50845 0x8140fd415f858e 0x82c23c84b282d3 0xa5c14c81e50116) (w 0x6e406b810e82e3 0x7408d805302aa 0xcac17782f1030a 0x107414984c1064e)) (q (w 0xf842398409076a 0x760f482e307be 0x14e01b847b02dd 0x87c10b80270011) (w 0x9ac138805b001a 0x5ac270400d80a2 0xaa4006838b0636 0x36028846305ae)))) (q (q (q (w 0x14423182d706a2 0x43e296813081af 0xd3412082eb02b2 0x117419d8361010e) (w 0x14429581c502da 0x35e1a1827b01ae 0x37a08dc3230271 0xd840ae849f023a)) (q (w 0xabc25883870712 0x89411184650676 0xc0ad41318412 0x35208ac115099a) (w 0x45406f848d0302 0xd941c4823108a2 0xb5c15b82dd06ba 0x114a08ac05101ae))) (q (q (w 0x100a0aac437046e 0x55421e843b05c6 0x11dc21f81150666 0x7fc0d884ad0a6a) (w 0xb5c15984dd094e 0x45602880d70262 0x4a401985010431 0x106420a83c1080e)) (q (w 0xe040f0836082b3 0xc9c199849b08a2 0xb8c1fb81e502b2 0x10f421d845308be) (w 0x14416b829f020e 0xc8c217838f0716 0x56e02882d702aa 0xe3c0ad824d087d)))))) (q (q (q (q (q (w 0xabc17381150716 0x14406b813105ae 0xc7c29984a6822b 0x4c416b82b3022a) (w 0xc3410b411580a2 0xc6c22f81bd09e2 0x1cc287413185ae 0xa7c22984250862)) (q (w 0x147c24681b103ca 0x1d4281415b8196 0x114c21684330862 0x10dc0ad816b853e) (w 0x992089c0c10226 0x32c0d8842500e6 0x106c0f2842d042e 0x11cc1f583a3051a))) (q (q (w 0x49c1dc83bb077e 0x10a4229843101ca 0xa7c02884370876 0x44c21780c1056e) (w 0xd1419f843f02aa 0xb5c16e813103aa 0xc6c08380d700a2 0xabc1bf4113822a)) (q (w 0x82408984650676 0x10c2089c11506d2 0x86208ac43f0542 0xc00f80230a6a) (w 0xde40918119062a 0xacc1b0814d06c6 0x872098c2d7056e 0x48c08c801f0046)))) (q (q (q (w 0x129c22f81d705aa 0xacc16e8131071e 0xc200fc2d7056e 0x6740ca81230042) (w 0x35c09c801f06da 0xb5c15b82b30226 0x11c0b5401f80a2 0x146c0c880fb086e)) (q (w 0x117c0df84f103ae 0x44c00f8323094e 0x55416e80c10566 0x35c02882d7087e) (w 0xba200fc46b05d6 0xc4422f84890a4e 0x44c00f831b06d2 0x7e235805105ae))) (q (q (w 0x10cc07184df0a31 0xe2419984f70862 0xd8c1b2851b05aa 0x10e4214845f060a) (w 0x44c00f80df086e 0x55415b829f05ba 0x14416b846b087e 0x3fc217401f81ae)) (q (w 0xecc20d842d0762 0x10ec14683fb0782 0x10dc21c84290862 0x75c10f803301ae) (w 0xd0427a830703ca 0xd841b2838f068a 0x36c06e833d027a 0x11ac21f8155003e))))) (q (q (q (q (w 0xadc14f811301ae 0x14416e80c105ae 0x10bc1e58486803f 0x794132848d07e2) (w 0x10fc15c843b02aa 0x11dc03981b1037a 0x41406a842503c6 0xa7c16e81810206)) (q (w 0x10dc00f8177056e 0xb5c22f843901ae 0x120c1ea404780a2 0x11dc1ae843f0712) (w 0x138a06dc2b70852 0xfe409580db0066 0x5941e383c90742 0x10ec07b842f01ca))) (q (q (w 0x10dc00f81770226 0x14416b845f01ae 0xd0428240db8862 0x1094039853b01b6) (w 0x55c0ae817f01aa 0x11c06f813d067a 0x7c15b82dd0862 0xb5c22f80d7086e)) (q (w 0x11e00f817b00a2 0xd740eb853b094d 0x14429582d70566 0x5640ca849281b7) (w 0xc419380230042 0xef421d812305c6 0xe5418a81550236 0xccc19a8379087e)))) (q (q (q (w 0x44c06b820901b6 0x10f4023845f0566 0xd1416b82b70a56 0xcc2a2402180a2) (w 0x24c08583cd078a 0xe5421981d7077a 0xdf41bd819d06ba 0x14ac21e80210332)) (q (w 0x10e414f8209068a 0x11c22f82b70852 0x14c2010c05105ae 0x55421f8335067e) (w 0x11cc09f828f045e 0x106c04683ab073e 0x10c40c180cb085a 0x10dc21c84290042))) (q (q (w 0xb5c15b829f01ae 0x5dc02882dd0182 0x11c06c80dd003e 0xcec1a0810e803f) (w 0x8e0e280cf0043 0x8c0bc821b01bd 0x117419d849f06c2 0x82400f822508ca)) (q (w 0x122c22d84b28047 0x10fc0cc824908ae 0xd1419f83830862 0x32421680230712) (w 0x117406082af0676 0x10dc104801f08ca 0x106a011c43901ae 0xf5a018c08d018e))))))) (q (q (q (q (q (q (w 0x7c23282af0676 0x32c01040478412 0x3042188031085a 0x42c2ae4031838a) (w 0xdb421e8433070e 0x35421780f10a56 0xe94018817d089a 0x44c028829307f6)) (q (w 0x35c21b845d055e 0xd8401184290872 0xcec02381c5063e 0x84c0f2820908ca) (w 0xce421f4031803e 0x130c11e40c7846e 0xcc1e640db86d2 0x154078c42f017e))) (q (q (w 0x14b403283b100f6 0x44c028808901aa 0x664219843d08ba 0xdb40ae81a5023e) (w 0x31c01880db0962 0xc7c06b84370872 0x11c24f8361038a 0x88c23282af0676)) (q (w 0x8c00f82250412 0x35407780f080ab 0x196028817d06de 0x8408a80cb0859) (w 0x6641c340218182 0x94c02f805b00ca 0x1541c3405b81ae 0x10cc010805b04b2)))) (q (q (q (w 0x36c258843d06da 0x117415780310672 0x5dc18f849f0046 0x11c0e280c706c2) (w 0xcec06b84370872 0x88c104822508ca 0xdb418a4021803e 0x71401080930866)) (q (w 0x10e40118429008e 0x7e104801f08ca 0x7e00f80510549 0x158400f4021850a) (w 0xa0415384e68047 0x7c06b80510552 0x8e011836b0042 0xcb2018c46704c1))) (q (q (w 0x982023c33f06ce 0x39403982f108fa 0x16e159837e80ab 0x2e4022804101d9) (w 0x6c421684310432 0x1434219806f00e6 0x5641f7810b0a16 0x16c1998327082e)) (q (w 0x93421f823705c6 0xc8c1de843d05ce 0x12ec21d838b071e 0x144413a8209066e) (w 0xa040d7805108c6 0x10e406b84370042 0x7c14384250046 0x112c2a0850c8083))))) (q (q (q (q (w 0xdb41b38433087e 0x10bc2958315087a 0xcc23f842d091a 0xc7c10b821d0362) (w 0x10e421280410682 0x8c13a80d7086e 0x118c28880c1050e 0x10600f828100a2)) (q (w 0xbc428580e102e5 0x15420383ef0862 0xb8c1938415082e 0x109421d843d046e) (w 0xccc1ac84370872 0x6bc21f820506fe 0xb9c1408287049a 0xe3c191831b085e))) (q (q (w 0x7c13a80d70716 0x11602080230042 0x2a417881250095 0x1bc035800b0aae) (w 0xa4c146810b021a 0xfe4185850b0a1a 0xe6420383d307de 0x8dc20c8415082e)) (q (w 0x24c0c5400b85c6 0x103406483a50852 0x42c01a830b085a 0xe1c1b681990866) (w 0x2c193833306fe 0x12e421f823705c6 0x145c16d84250182 0x79413a8051050e)))) (q (q (q (w 0x10e421180d7086e 0x7c02082570046 0x6ba005c43b0042 0x8400f81ef0502) (w 0x22c23740358082 0x6c40e785210026 0x1402009c275059a 0xcc1f68221080e)) (q (w 0x10b4037849104c2 0x10fc11b82e30026 0x109426b80c10972 0x144143851705b6) (w 0x10dc02281e504ea 0x10ec011843901ae 0x8400f804104ae 0xd421e800b085e))) (q (q (w 0x4e140801e8017 0x3541d8814701e5 0x3740d08117027a 0xd9c175836d063e) (w 0x61c215403586d2 0xf440c381890882 0x18c09f812b0772 0xec405c80bb085e)) (q (w 0x68c08f80d500ce 0x66401a80df023a 0xc0c0708009070e 0xbdc17f835506b6) (w 0xc7c0198215001e 0xda417582870682 0x8c00983670496 0x8e421981f101ae)))))) (q (q (q (q (q (w 0xdb40058041003e 0x8dc0498520801f 0x25c236842c806b 0x8dc01a85210852) (w 0x3c22281b10872 0x7c13a843f0866 0xc7c02081e50046 0x10dc1b380130016)) (q (w 0x14416d80d706da 0x7e0098462801f 0xc52011c2b3035d 0xd0400f8023001e) (w 0x2e010800b0026 0x22c04684610871 0x12e4248843e801f 0x11140f680330872))) (q (q (w 0x10dc07581b1042e 0x10a42168425001e 0x9d413d82810472 0x34406680c105ae) (w 0xc7c00582db01a6 0x8dc21f401380a2 0x6a421c84b9003f 0x12841d683eb04c2)) (q (w 0x344214800f0182 0x1bc1428281035e 0x33421680d3084a 0x9d413d84370016) (w 0x10e4126801e8043 0x158414b4023886e 0x8bc010838f0046 0xb9c1d683eb04c2)))) (q (q (q (w 0x12d4007806f0942 0x10a42168425086e 0x9ec1428281035e 0x33406880d30026) (w 0xb5c16d82750182 0x2a007c00b00a2 0xd2c0994035844e 0xcd4235833f0292)) (q (w 0xa3c1178155087e 0x10dc25083ab08e6 0x1062128439053e 0xa141a181bb0019) (w 0x3c15782b3035e 0xc6c173400d806a 0x11c24f830109ea 0x10fc19a833f08ee))) (q (q (w 0x1084117815503ca 0x10403784330a06 0x10b4046800d086e 0x159419780c1084a) (w 0x10a421c82850a22 0xabc15982b7035e 0x144007829f0552 0x82005c0350016)) (q (w 0x6bc15985110026 0x2c1c582850502 0x129a006c051006a 0xacc22f835d03ae) (w 0xe2400682d706f2 0x2c1c5836b06d2 0x10d4005c051006a 0x10940398430801b))))) (q (q (q (q (w 0x67c29280d4801f 0x53c002800700ba 0x4e005805109ca 0xa040d782b30971) (w 0xa442754021850a 0x133c25484290866 0xa1c212827b086e 0xa1414081af0566)) (q (w 0xdb40498432806b 0x10b406483950852 0xd602880c1006a 0x2f421980970859) (w 0x8341bf803306da 0x3a41ed8355006a 0x2c02883410642 0xa040d782b304f6))) (q (q (w 0x97a01ac08b050a 0x10dc13a800b0ab6 0xa4c01a81e904f6 0xfa41d983e308e6) (w 0x9d413083f107da 0x10fc11b830905d6 0x9ec21b81e90042 0x126401982f8806b)) (q (w 0x64c1ed40458422 0x10ec1a08321001e 0x1a4037842d008a 0x8421f82eb006a) (w 0x10dc13a800b00a2 0xc24143842504f6 0x14fc16d402183d2 0x2641494035819a)))) (q (q (q (w 0xf7c0d98473011e 0x4106825f0752 0xe42a8810b021a 0xc2410082750016) (w 0x8dc010842f03d2 0x10b401a807100d6 0x109413d843700de 0xa140d782b3050e)) (q (w 0xaaa000c0510502 0x654124842d006a 0x41c085843306da 0x6bc159800b00a2) (w 0x8421782850502 0xa4c04583ed07c6 0x413083e908e6 0x9ec21b823704ea))) (q (q (w 0xd429b404583d2 0x2c0288039041a 0xa1414081af0566 0x9841f683e3008a) (w 0x10dc13a82370002 0x10bc0f4830904f6 0x6bc15983490042 0x49a000c2850502)) (q (w 0xc84070842f021a 0xbdc17d83a1073a 0x6cc2ad83af07ba 0x3ac05881b1036e) (w 0x109413a800b00de 0xc241758201050e 0xd4c1aa84430182 0x10e41b5805106fe))))))))) (q (q (q (q (q (q (q (w 0xa040d782b30002 0x10fc119823b050a 0x82a010c27b086e 0x3841f180170362) (w 0x122c00d8167079e 0x3c21880d90286 0x54c21981a50012 0x2dc05c841f013e)) (q (w 0x10fc21b8287006a 0x58427381f503ca 0x6641bf835306b2 0x110c14e80ab0116) (w 0xacc028827b070a 0xdac1428281035e 0x2c401080308037 0x22c00d842d00de))) (q (q (w 0x109421b8275053a 0xacc22180c1050e 0xa040288285035e 0x9ec000843906d6) (w 0xab42b1842e8037 0xfa41d983b50a9a 0x9d4037826107e2 0xbac1438425086e)) (q (w 0xd4c1aa84430182 0xdac028827b06fe 0xa1414081af0566 0xbdc0a5815e8043) (w 0x10b401a825f0ab6 0x93c002849d0042 0xd4c00d822f052a 0x139c0f2837f06aa)))) (q (q (q (w 0x9d4005805105d6 0x6bc159827b086e 0xdac18482850502 0xacc25c80010872) (w 0x61428281035e 0x154404882690875 0x14418e8035085e 0x10fc21b82750016)) (q (w 0x10e41b4837f06a6 0x9ec15984b903e6 0x10f41428281035e 0x10a200dc00d0002) (w 0xecc26784d90242 0x1bc124850b07e2 0x7cc21c801b085a 0xda425c8385087e))) (q (q (w 0xacc0068001087a 0xa0421b8425035e 0x9d4142827b050e 0x34416c400180a2) (w 0x1474147400d856e 0xecc23984cf084a 0x8dc28583f107d2 0x3aa00dc08d00a2)) (q (w 0xc0421280c30ab6 0x96c056800b0aca 0x102c0288001001a 0x6c21f8477066a) (w 0x1440068429011a 0x7ac106401b8002 0x6cc1f583e304c2 0x14c1d683af036e))))) (q (q (q (q (w 0x10a2010c037016a 0x30406282d9056e 0x14400d84230042 0xc64261401b8002) (w 0x33c2148371087a 0x37c16b82d90406 0xa24284845f035e 0x14401b80910876)) (q (w 0xcec235843f0a9e 0x1bc212817d06c2 0x1d421883450002 0x159422f40218036) (w 0x109401084230506 0x4028801b00de 0x8601d820e8037 0x12fc27681eb04ba))) (q (q (w 0xebc219847307c6 0x30c26780410756 0x117c0e88565084a 0x96c14580ad053e) (w 0x34214808d0036 0x36a018c0510002 0xc6401ac361093e 0x79421d83410077)) (q (w 0x2bc1068447087a 0x14fc19d82d90182 0xebc1f1806f05ae 0xc41418425099e) (w 0x144000800d0852 0xa4c0f280da8083 0xc841b0849f091e 0x40058341018e)))) (q (q (q (w 0x992022c33b0516 0x7142ad833f003e 0x10401e842f008a 0xeac1d6847307d6) (w 0x14fc212806f099e 0x23401882d70506 0x2c028800d0852 0x37a006c25b0002)) (q (w 0xd0428484c30a9e 0x10f42ad81e50632 0xdc426880d50902 0x2b400580a7011a) (w 0x304006842304b6 0x7e028800105b2 0x2541fe82a3051d 0x8340f384a3034e))) (q (q (w 0x9740db847307c6 0x2d402983ab075e 0x1094037827904ee 0x30400f8429019e) (w 0x6c000805105b2 0x7e0068423006e 0x1344291825d09a9 0xadc21480c5011a)) (q (w 0x108c01b801f053e 0x10f2006c01b001a 0xf4171842f0a52 0xecc20980b3064e) (w 0x14414783fb07ea 0x8411a401b811a 0xeac1d7847307c6 0x8bc13780690162)))))) (q (q (q (q (q (w 0x3041ae83330036 0x10ec0d881d7011a 0x1384214843f0a22 0xa40e883470382) (w 0xa7c22f82af056e 0xa2c000800b00a2 0x6e00684370686 0xcec21e81e50075)) (q (w 0xf8c29f80fd0416 0x2c426883af0846 0x1a40d881d3039a 0x2c137826b0956) (w 0xb5c00684370686 0x400d82d90182 0xd200fc08d00a2 0x142406a40218002))) (q (q (w 0xcf419d80df0a7e 0xb5c18c84c30042 0x86028800105b2 0x6c4270837304f9) (w 0x14fc21180d509a2 0x10dc1a1828b015a 0x6c16c82d7001a 0x23405380510002)) (q (w 0xa4c0f280208063 0x86145800b091e 0x3bc17a80250011 0x10c413881c7085e) (w 0x2cc0368069007a 0x841fd83b30162 0xd7402780d3084a 0xcec0d581c50486)))) (q (q (q (w 0x23400f822f0062 0xd0c056800b014e 0x30416b800d086e 0x144000801b05b2) (w 0x70c0828546803f 0x10f4270846b08ee 0x120426381e90362 0x3421b83430516)) (q (w 0x2c15880c105ae 0x7c21480d10846 0x144000801b05b2 0x10cc1b68384801b) (w 0x6c00680970492 0xdc25e816e801b 0x14fc162842300d2 0xb6406082d7047e))) (q (q (w 0xa6c0f282990002 0x4ea00dc05106d6 0xecc0b784ff00de 0x76401b820d07ce) (w 0x30429f81af0846 0xb5c10181e505b2 0x4028800d08a6 0x7c19d84f8803f)) (q (w 0x114c14d801b086e 0x144006843906d6 0x8623482648037 0x156c21b80750416) (w 0xd141a083430862 0xa6c11781e50036 0x10e41b5800b0532 0x6e028800d08a6))))) (q (q (q (q (w 0x5c4259822f0221 0x10c42ad843700ea 0x2c1a283410686 0xb64060843906d6) (w 0x144000800d08a6 0x12c2012c01b0116 0x14416b822b0452 0x70c0e240318002)) (q (w 0xac101801f03fa 0x3422982d70016 0x9400d800100a2 0x93c19a84f8803f) (w 0xa5c09b80310356 0x10e41b5800b003e 0x4006845305ae 0x2200fc43700a2))) (q (q (w 0x1e404180d50136 0x11c40a185068063 0xb6404e80ab0866 0x14414b822f0002) (w 0x50c219403586d6 0x6bc0528329006f 0xd840ec80090666 0xd406a808700ee)) (q (w 0xed413880310862 0x131426383ab0362 0x8fc21f853f0846 0xa5c09b8245045e) (w 0xb5c21c836b015a 0x3422982d90182 0x6c04580510002 0x22018c01f004a)))) (q (q (q (w 0xa5413784ab00ae 0x9400f80310056 0x14400684390036 0x2c2a9400d8002) (w 0xf8420e82f28037 0x38421d855b0416 0x7f413680170386 0x28405b82950012)) (q (w 0x7740f280b9013e 0x334101822d03a6 0x2c006842d05b2 0x402882a905ae) (w 0x60c0168100802f 0xfc19e808103fa 0x7641ae8271063a 0x2c0288343048e))) (q (q (w 0x76c101836b0002 0x84106401f83a6 0x4b4019855b001e 0x1294127815f0386) (w 0x6ac065801f086e 0x8b40ed847703ca 0x10b416c80cd0406 0x416b800b001a)) (q (w 0x14400b8299045e 0x57a00fc36b0552 0x93c0fb80050092 0x11dc0d5836b094a) (w 0xb5c101822d03b6 0xaa416c80cd0016 0x10c2010c0510002 0xca40a88197006e))))))) (q (q (q (q (q (q (w 0x9c4199833d0102 0x841a1824706ba 0x83408383df076a 0x7c217855109e6) (w 0x10fc00b8299045e 0x8b40ed81d308ee 0xdac00581e50406 0xaa416c80cd05ae)) (q (w 0x3421680510002 0xccc07383de802f 0x3d424b820f0862 0x9c4227843f0362) (w 0xb5c1a18245038e 0x10cc05b8297045e 0xa6c05080090146 0x15441b58017026e))) (q (q (w 0xb64066800b085e 0x10b402880010552 0x13bc20c401f801a 0x50c1c283270332) (w 0x10f4218833305c6 0xc7421d8043092e 0xd0c0e3801f089e 0x242af843f09ce)) (q (w 0x22c05080b70866 0xa6c09b80a3045e 0x3340d58017052e 0xdac15482d705b2) (w 0x10b4000800b00a2 0x3f421e4017801a 0x4741e7831307c6 0xe140cc81a50312)))) (q (q (q (w 0xbc004401f82c2 0x12ac03e80bb016e 0xa4c083822f04de 0xf7c1d28473031a) (w 0x10f40f480fd07ce 0x24c0a1801f06d2 0x32421484390866 0x81c27081b1087e)) (q (w 0xd0c00b8347035e 0x10b416c80cd0356 0x14416b800b001a 0x15540b140098002) (w 0x9bc257806905ea 0xf2c1da8329045e 0x7e1a183e707be 0x10f42a8831d085d))) (q (q (w 0x2c02880fd041e 0x41c2a881288043 0x14418e8313085e 0x6402640258016) (w 0x10bc2a880390212 0x108c00b84390016 0x141284019887a 0x6422c827f039a)) (q (w 0xe640a28141004a 0x841f3801f0782 0xccc0ce80df01f2 0x99c1bf8385072a) (w 0x13840d8800906da 0x12540d5843f068e 0x30406580cd084a 0x2c02882d705b2))))) (q (q (q (q (w 0x10e4006842d0002 0x262188343002e 0x9421e82e305dd 0xf9c1f083c1083a) (w 0x75c1ae83790042 0x10fc270843b0362 0xabc01481c1065e 0x4005805108be)) (q (w 0x5c21c800d085a 0x4bc0e640198686 0x14003806100be 0x113c13784b904a2) (w 0x33404081ab04e2 0x6416b82d90012 0x400580510686 0x1600b800d085a))) (q (q (w 0x5d41b6818f0709 0x4400a83ff017e 0x74c0e581c900fe 0xd5c0ce80588013) (w 0xe2c06f837f070a 0x13f417d82ff035a 0x1440e182eb0002 0x1544224801a8023)) (q (w 0x4407080ef085e 0x1440e1843d03d2 0xf9401040118016 0xe9a00ac369004a) (w 0x156c00a843d003a 0x10fc11b800b0876 0x5c21c8005086e 0xb5c0048010802b)))) (q (q (q (w 0x10e4000800b00a2 0x26006842d002e 0xc042a88455085d 0x2414f845f0736) (w 0x1440e1843d05d6 0x10dc21f82370016 0x10ba004c0170872 0x10f4190839b0aa2)) (q (w 0x2c02881c3072a 0x117c180835d06f2 0x10e411b8001053e 0x22c2474011802e) (w 0xf7c2198473032e 0xe4106819b020e 0xc8421780130aa2 0x32c0058385072a))) (q (q (w 0x34216800105b2 0x1440e1843d03d2 0x38a009c0170872 0xdb4219809304aa) (w 0x8dc199833d0026 0x416c80c90852 0x440e1843d03d2 0x34216843f0862)) (q (w 0x4e00b843900a2 0x32c009852d070d 0x54004801105b2 0x34216800100a2) (w 0x2621f8005086e 0x93401082e10809 0x2c0e2843b0ab6 0x41b380170872)))))) (q (q (q (q (w 0x44180840a8023 0x40048477066a 0xcbc2974009800a 0x50c0c64013819a) (w 0x77c08384330126 0x154421e842f062e 0xf8c223820b01fa 0x9941f883ed074a)) (q (w 0x3240658429001e 0x12241c7838905b2 0x156c21d83450862 0x10fc11b800b0682) (w 0x10b40098009067e 0x10dc0288001001a 0x3e00b8439000a 0xa7c289830f0879))) (q (q (w 0x10ec21f8237001e 0xe3c1a08489067e 0x1421b80090712 0x10b400980170872) (w 0x160288001001a 0x6d411b84d30415 0x39428a83e68013 0x10c40bb842f0416)) (q (w 0x4d418e81b100d2 0xd0c27082730596 0xc941288009086e 0x4006842d0872) (w 0x117c14f81e500a2 0xc2748369055e 0x5a40158027000e 0xbb4002800b002e)))) (q (q (q (w 0xcfc01480108007 0x2c1768003087e 0x342168013002e 0x10ea001c0510002) (w 0x2c27480030386 0xe0028051002e 0xfac05f806904c9 0x156c011820b07c2)) (q (w 0x9c0f28347086e 0x70c17483690056 0x11dc00b81f903f6 0x1410181af03b6) (w 0x10b4009800b0356 0x14400182d7001a 0xd0c04240078002 0x9c0158007068a))) (w 0xb6410180cb03f6 0x5c002800305ae 0x2c028800d085a 0x584350002))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1091628 : (runProg 5 (evenMask 217) (s1091628,get4 s1091628 0) p1091628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  intro h24 h40 h52 h55 h56 h95 h96 h184
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := negOk (f:=f) (i:=184) (fun eq => h184 ((endpointIff z 55 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u54 := (R (R u56 (R (R (R (R Z2882 u24 24) u40 40) u52 52) u55 55) 56) u184 184)
  have u64 := (R (R u56 (R (R (R (R Z2884 u24 24) u40 40) u52 52) u55 55) 56) u184 184)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u64 (R u63 Z3232 63) 64)
  have u59 := (R u64 (R u63 Z3233 63) 64)
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u31 := (R u64 (R u63 Z3236 63) 64)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u56 Z3266 56) 63) 64)
  have u60 := (R u64 (R u63 (R u56 Z3269 56) 63) 64)
  have u48 := (R u64 (R u63 (R u56 Z3272 56) 63) 64)
  have u32 := (R u64 (R u63 (R u56 Z3273 56) 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u112 := (R (R (R Z4070 u32 32) u48 48) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u124 := (R (R (R Z4077 u32 32) u60 60) u96 96)
  have u126 := (R (R (R Z4078 u32 32) u62 62) u96 96)
  have u118 := (R u54 Z2753 54)
  have good : Claims4 f s1091628 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1905,Z3763,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z557,(R u124 (R u112 Z2261 112) 124),Z557,Z557⟩,⟨(R u82 Z1007 82),(R u124 Z2681 124),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u124 Z1440 124),(R (R u126 (R Z3225 u118 118) 126) u128 128),(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩,⟨⟨(R u65 Z225 65),Z2010,Z3875,(R u65 Z225 65)⟩,⟨Z659,Z2336,Z659,Z659⟩,⟨(R u82 Z1119 82),(R u127 Z2850 127),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u126 Z1545 126),Z3335,(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩,⟨⟨Z341,Z2093,Z4128,Z341⟩,⟨Z777,(R u127 (R u112 Z2416 112) 127),Z777,Z777⟩,⟨Z1239,(R u127 (R u124 Z3049 124) 127),Z1239,Z1239⟩,⟨Z1780,Z3543,Z1780,Z1780⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2193 u47 47) u59 59),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z917,Z2488,Z917,Z917⟩,⟨(R u82 Z1332 82),(R (R u124 Z3120 124) u128 128),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1841 98),Z3683,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1958,Z3803,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z603,(R u124 Z2269 124),Z603,Z603⟩,⟨Z1027,Z2700,Z1027,Z1027⟩,⟨(R (R Z1470 u31 31) u61 61),(R u127 Z3253 127),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z237 65),(R u112 Z2052 112),(R (R Z3946 u32 32) u96 96),(R u65 Z237 65)⟩,⟨Z680,(R u126 (R u112 Z2358 112) 126),Z680,Z680⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),(R (R Z2935 u59 59) u61 61),(R (R (R Z1153 u24 24) u31 31) u55 55),(R (R (R Z1153 u24 24) u31 31) u55 55)⟩,⟨(R u98 Z1735 98),Z3445,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z349,Z2106,Z349,Z349⟩,⟨(R u112 Z807 112),(R u127 Z2425 127),(R u112 Z807 112),(R u112 Z807 112)⟩,⟨Z1268,(R u127 Z3056 127),Z1268,Z1268⟩,⟨(R Z1793 u97 97),Z3578,(R Z1793 u97 97),(R Z1793 u97 97)⟩⟩,⟨⟨Z512,Z2211,Z512,Z512⟩,⟨Z950,(R (R (R Z2538 u81 81) u97 97) u114 114),Z950,Z950⟩,⟨Z1369,(R u127 (R u126 Z3152 126) 127),Z1369,Z1369⟩,⟨Z1866,Z3718,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1984 u47 47) u55 55),Z3835,(R u65 Z127 65)⟩,⟨Z627,(R (R Z2300 u47 47) u61 61),Z627,Z627⟩,⟨Z1058,(R Z2748 u118 118),Z1058,Z1058⟩,⟨(R Z1495 u95 95),(R u127 Z3258 127),(R Z1495 u95 95),(R Z1495 u95 95)⟩⟩,⟨⟨(R Z295 u66 66),Z2065,(R (R Z4035 u32 32) u96 96),(R Z295 u66 66)⟩,⟨(R (R Z747 u31 31) u47 47),(R u112 Z2368 112),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R Z1177 u95 95),Z2961,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1746,Z3465,Z1746,Z1746⟩⟩,⟨⟨Z405,(R Z2115 u97 97),Z405,Z405⟩,⟨(R u112 Z818 112),(R u112 Z2463 112),(R u112 Z818 112),(R u112 Z818 112)⟩,⟨(R Z1285 u81 81),(R u127 Z3063 127),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z1799,Z3595,Z1799,Z1799⟩⟩,⟨⟨Z521,Z2221,Z521,Z521⟩,⟨Z963,(R (R (R Z2616 u52 52) u55 55) u59 59),Z963,Z963⟩,⟨(R Z1390 u95 95),(R u127 Z3163 127),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z1882,Z3724,Z1882,Z1882⟩⟩⟩,⟨⟨⟨Z146,Z2006,Z3841,Z146⟩,⟨Z639,Z2325,Z639,Z639⟩,⟨(R Z1075 u81 81),(R u127 Z2843 127),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1500,Z3321,Z1500,Z1500⟩⟩,⟨⟨Z310,Z2077,(R (R Z4069 u32 32) u96 96),Z310⟩,⟨Z752,(R u126 Z2374 126),Z752,Z752⟩,⟨(R (R Z1232 u96 96) u120 120),(R u126 Z2997 126),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1765,Z3538,Z1765,Z1765⟩⟩,⟨⟨(R u65 Z446 65),Z2166,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 Z906 82),(R (R u112 Z2484 112) u128 128),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1319 82),(R u124 Z3113 124),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1836 98),Z3632,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z548,Z2232,Z548,Z548⟩,⟨Z970,Z2642,Z970,Z970⟩,⟨(R u124 Z1424 124),(R u126 Z3209 126),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z1899 u97 97),Z3739,(R Z1899 u97 97),(R Z1899 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1932 98),Z3786,(R u65 Z24 65)⟩,⟨Z558,(R u112 Z2262 112),Z558,Z558⟩,⟨(R u82 Z1010 82),(R u124 Z2682 124),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z1441 u96 96),(R (R u126 Z3226 126) u128 128),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨(R u65 Z227 65),(R u112 Z2039 112),(R (R Z3903 u32 32) u96 96),(R u65 Z227 65)⟩,⟨Z660,(R (R Z2355 u48 48) u62 62),Z660,Z660⟩,⟨(R Z1126 u118 118),(R u127 Z2852 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u126 Z1546 126),Z3337,(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨Z343,Z2094,Z343,Z343⟩,⟨Z778,(R u127 (R u112 Z2418 112) 127),Z778,Z778⟩,⟨Z1248,(R u127 (R u124 Z3050 124) 127),Z1248,Z1248⟩,⟨Z1789,Z3574,Z1789,Z1789⟩⟩,⟨⟨Z455,(R (R Z2195 u47 47) u59 59),Z455,Z455⟩,⟨Z924,Z2499,Z924,Z924⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R u124 Z3122 124) u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z1850,Z3684,Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1979 u40 40) u47 47) u55 55),Z3806,(R u1 Z103 1)⟩,⟨Z618,Z2276,Z618,Z618⟩,⟨Z1038,(R (R Z2726 u55 55) u61 61),Z1038,Z1038⟩,⟨(R (R Z1471 u31 31) u61 61),(R u127 Z3254 127),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z238 65),(R u112 Z2055 112),Z3956,(R u65 Z238 65)⟩,⟨Z700,(R u126 Z2361 126),Z700,Z700⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),(R (R Z2938 u59 59) u61 61),(R (R (R Z1154 u24 24) u31 31) u55 55),(R (R (R Z1154 u24 24) u31 31) u55 55)⟩,⟨(R u98 Z1736 98),Z3462,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z2111 u97 97),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u112 Z810 112),(R u127 Z2427 127),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1273,(R u127 Z3057 127),Z1273,Z1273⟩,⟨(R Z1794 u97 97),Z3579,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨Z516,Z2217,Z516,Z516⟩,⟨Z952,(R (R (R Z2539 u81 81) u97 97) u114 114),Z952,Z952⟩,⟨Z1370,(R u127 (R u126 Z3153 126) 127),Z1370,Z1370⟩,⟨Z1867,Z3719,Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1988,Z3837,(R u65 Z129 65)⟩,⟨Z628,(R (R Z2302 u47 47) u61 61),Z628,Z628⟩,⟨Z1064,(R Z2750 u118 118),Z1064,Z1064⟩,⟨(R Z1496 u95 95),(R u127 Z3260 127),(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩,⟨⟨Z300,Z2067,(R (R Z4050 u32 32) u96 96),Z300⟩,⟨(R (R Z748 u31 31) u47 47),(R u126 (R u112 Z2369 112) 126),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨(R Z1179 u95 95),Z2965,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1751,Z3467,Z1751,Z1751⟩⟩,⟨⟨(R u1 Z423 1),(R Z2116 u97 97),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u112 Z821 112),(R u112 Z2465 112),(R u112 Z821 112),(R u112 Z821 112)⟩,⟨(R Z1286 u81 81),(R u124 Z3100 124),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u98 Z1826 98),Z3596,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z522,Z2222,Z522,Z522⟩,⟨(R Z964 u81 81),(R (R (R Z2619 u52 52) u55 55) u59 59),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1392 u95 95),(R u127 Z3164 127),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z1886,Z3735,Z1886,Z1886⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z2007,Z3854,(R Z193 u66 66)⟩,⟨Z653,Z2326,Z653,Z653⟩,⟨(R u54 (R u18 Z1083 18) 54),(R u127 Z2846 127),(R u54 (R u18 Z1083 18) 54),(R u54 (R u18 Z1083 18) 54)⟩,⟨(R u126 Z1533 126),Z3325,(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨Z318,Z2080,(R (R Z4073 u32 32) u96 96),Z318⟩,⟨Z755,(R u126 Z2375 126),Z755,Z755⟩,⟨(R (R Z1233 u96 96) u120 120),(R u126 (R u124 Z3003 124) 126),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z1777,Z3539,Z1777,Z1777⟩⟩,⟨⟨(R u65 Z447 65),Z2170,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 Z907 82),(R (R u112 Z2485 112) u128 128),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1323 82),(R u124 Z3117 124),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1837 98),Z3635,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z550,(R u124 (R u112 Z2255 112) 124),Z550,Z550⟩,⟨(R u82 Z997 82),Z2644,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u124 Z1429 124),(R u126 Z3213 126),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z1900 u97 97),Z3741,(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1936 98),Z3787,(R u65 Z25 65)⟩,⟨Z562,(R u124 (R u112 Z2266 112) 124),Z562,Z562⟩,⟨(R u82 Z1011 82),(R u124 Z2693 124),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1464,(R (R u126 (R Z3227 u118 118) 126) u128 128),Z1464,Z1464⟩⟩,⟨⟨(R u65 Z232 65),(R u112 Z2042 112),(R (R Z3925 u32 32) u96 96),(R u65 Z232 65)⟩,⟨Z664,(R u112 Z2356 112),Z664,Z664⟩,⟨Z1141,Z2912,Z1141,Z1141⟩,⟨(R Z1547 u96 96),Z3339,(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩,⟨⟨Z344,Z2102,Z344,Z344⟩,⟨Z779,(R u127 Z2422 127),Z779,Z779⟩,⟨Z1251,(R u127 (R u124 Z3051 124) 127),Z1251,Z1251⟩,⟨Z1790,Z3575,Z1790,Z1790⟩⟩,⟨⟨(R Z506 u66 66),(R (R Z2196 u47 47) u59 59),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z935,Z2525,Z935,Z935⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R u124 Z3123 124) u128 128),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨Z1852,Z3686,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z1982 u40 40) u47 47) u55 55),Z3809,(R u65 Z125 65)⟩,⟨Z622,(R (R Z2297 u47 47) u61 61),Z622,Z622⟩,⟨Z1039,Z2745,Z1039,Z1039⟩,⟨(R (R Z1473 u31 31) u61 61),(R u127 Z3255 127),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z239 65),(R Z2060 u120 120),(R (R Z3966 u32 32) u96 96),(R u65 Z239 65)⟩,⟨Z724,(R u126 Z2363 126),Z724,Z724⟩,⟨Z1174,Z2959,Z1174,Z1174⟩,⟨(R u98 Z1739 98),Z3463,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z2112 u97 97),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u112 Z812 112),(R u127 Z2428 127),(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1274,(R u127 Z3061 127),Z1274,Z1274⟩,⟨(R Z1795 u97 97),Z3591,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨Z518,Z2218,Z518,Z518⟩,⟨Z960,Z2594,Z960,Z960⟩,⟨Z1375,(R u127 (R u126 Z3154 126) 127),Z1375,Z1375⟩,⟨Z1880,Z3721,Z1880,Z1880⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1997,Z3839,(R u65 Z130 65)⟩,⟨Z631,Z2320,Z631,Z631⟩,⟨(R Z1072 u81 81),(R Z2751 u118 118),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z1497 u95 95),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z1497 u95 95),(R Z1497 u95 95)⟩⟩,⟨⟨Z308,Z2070,(R (R Z4067 u32 32) u96 96),Z308⟩,⟨(R (R Z749 u31 31) u47 47),(R u112 Z2370 112),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨(R Z1180 u95 95),(R u126 (R u124 Z2992 124) 126),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1763,Z3488,Z1763,Z1763⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z2145 98),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z824 u96 96),(R u112 Z2474 112),(R Z824 u96 96),(R Z824 u96 96)⟩,⟨(R u18 Z1297 18),(R u124 Z3111 124),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u98 Z1827 98),Z3613,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z531,Z2223,Z531,Z531⟩,⟨(R Z966 u81 81),Z2626,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1393 u95 95),(R u127 Z3165 127),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z1887,Z3737,Z1887,Z1887⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z2008,Z3861,(R u1 Z211 1)⟩,⟨Z654,Z2328,Z654,Z654⟩,⟨(R u82 Z1107 82),(R u127 Z2847 127),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u126 Z1535 126),Z3327,(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨Z320,Z2083,(R (R Z4074 u32 32) u96 96),Z320⟩,⟨(R Z774 u95 95),(R u127 (R u112 Z2411 112) 127),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u126 (R u124 Z3004 124) 126),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z1778,Z3540,Z1778,Z1778⟩⟩,⟨⟨(R u65 Z449 65),Z2172,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u82 Z910 82),(R (R u112 Z2486 112) u128 128),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1325 82),(R (R u124 Z3118 124) u128 128),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1838 98),Z3641,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨Z551,(R u112 Z2256 112),Z551,Z551⟩,⟨(R u82 Z998 82),Z2645,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u124 Z1430 124),(R u126 Z3222 126),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z1901 u97 97),Z3745,(R Z1901 u97 97),(R Z1901 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1944 98),Z3789,(R u65 Z28 65)⟩,⟨Z597,(R u124 (R u112 Z2268 112) 124),Z597,Z597⟩,⟨Z1023,(R (R Z2696 u114 114) u120 120),Z1023,Z1023⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R u126 (R Z3229 u118 118) 126) u128 128),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z233 65),(R u112 Z2046 112),Z3940,(R u65 Z233 65)⟩,⟨Z671,(R u112 Z2357 112),Z671,Z671⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R Z2933 u59 59) u61 61),(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3399,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z346,Z2103,Z346,Z346⟩,⟨Z782,(R u127 Z2424 127),Z782,Z782⟩,⟨Z1264,(R u127 Z3055 127),Z1264,Z1264⟩,⟨Z1792,Z3577,Z1792,Z1792⟩⟩,⟨⟨(R Z511 u66 66),Z2200,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z936,(R (R (R Z2537 u81 81) u97 97) u114 114),Z936,Z936⟩,⟨(R (R Z1367 u31 31) u59 59),(R u127 (R u126 Z3151 126) 127),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1854,Z3688,Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1983 u40 40) u47 47) u55 55),Z3830,(R u65 Z126 65)⟩,⟨Z625,(R (R Z2299 u47 47) u61 61),Z625,Z625⟩,⟨(R Z1044 u17 17),(R Z2747 u118 118),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1479,(R u127 Z3257 127),Z1479,Z1479⟩⟩,⟨⟨Z244,Z2064,(R (R Z4019 u32 32) u96 96),Z244⟩,⟨(R Z746 u47 47),(R u126 (R u112 Z2367 112) 126),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R Z1176 u95 95),Z2960,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3464,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z399,(R Z2114 u97 97),Z399,Z399⟩,⟨(R u112 Z816 112),(R u112 Z2462 112),(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R Z1283 u81 81),(R u127 Z3062 127),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z1796 u97 97),Z3594,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨Z519,Z2219,Z519,Z519⟩,⟨Z961,(R (R (R Z2615 u52 52) u55 55) u59 59),Z961,Z961⟩,⟨(R Z1389 u95 95),(R u127 Z3162 127),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z1881,Z3722,Z1881,Z1881⟩⟩⟩,⟨⟨⟨Z139,Z2005,Z3840,Z139⟩,⟨Z634,Z2323,Z634,Z634⟩,⟨(R Z1074 u81 81),Z2752,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z1499 u95 95),Z3317,(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩,⟨⟨Z309,Z2076,(R (R Z4068 u32 32) u96 96),Z309⟩,⟨Z751,(R u126 (R u112 Z2371 112) 126),Z751,Z751⟩,⟨(R Z1181 u95 95),(R u124 Z2995 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1764,Z3524,Z1764,Z1764⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2154 98),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u112 Z2482 112) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1316 82),(R u124 Z3112 124),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1828 98),Z3620,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z547,Z2227,Z547,Z547⟩,⟨(R Z967 u81 81),Z2641,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1394,(R u127 Z3166 127),Z1394,Z1394⟩,⟨Z1898,Z3738,Z1898,Z1898⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z2009,Z3866,(R u65 Z221 65)⟩,⟨Z657,Z2329,Z657,Z657⟩,⟨(R u82 Z1113 82),(R u127 Z2849 127),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u126 Z1536 126),Z3333,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨Z340,Z2091,(R (R Z4076 u32 32) u96 96),Z340⟩,⟨(R Z776 u95 95),(R u127 (R u112 Z2414 112) 127),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1235,(R u127 (R u124 Z3045 124) 127),Z1235,Z1235⟩,⟨Z1779,Z3542,Z1779,Z1779⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2191 u47 47) u59 59),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u112 Z2487 112) u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1329 82),(R (R u124 Z3119 124) u128 128),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1839 98),Z3682,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z555,(R u124 Z2257 124),Z555,Z555⟩,⟨(R u82 Z1000 82),Z2646,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u124 Z1436 124),(R (R u126 (R Z3224 u118 118) 126) u128 128),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z1903 u97 97),Z3756,(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1091628 ok1091628)
