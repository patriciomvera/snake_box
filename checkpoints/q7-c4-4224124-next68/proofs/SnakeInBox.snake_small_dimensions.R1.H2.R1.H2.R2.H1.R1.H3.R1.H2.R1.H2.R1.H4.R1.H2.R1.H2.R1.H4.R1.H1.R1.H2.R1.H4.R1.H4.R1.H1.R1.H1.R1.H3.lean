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
private def s1640671 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8633913990596238000266) (lf 123709622509721) (lf 3318163)) (node (lf 113811198697607) (lf 12282290327) (lf 123709890961569) (lf 15033663516)) (node (lf 50031738724379) (lf 1745101) (lf 135806129692851) (lf 16912924726)) (node (lf 123705863905425) (lf 8781650092566125297862) (lf 2023647) (lf 128658296356966))) (node (node (lf 11208351879) (lf 792729753094504590) (lf 122610379350227) (lf 3449251)) (node (lf 1204243) (lf 1414163272303001626) (lf 1908965) (lf 15369224222)) (node (lf 8043618172539944263818) (lf 127008023109831) (lf 139104664576213) (lf 14631329882)) (node (lf 1482925) (lf 63228026200147) (lf 3424531) (lf 1482925))) (node (node (lf 11476770955) (lf 32439284424723) (lf 123709890977949) (lf 126453501706256)) (node (lf 99516339626131) (lf 12685107373) (lf 9076870068535266164902) (lf 16241279011)) (node (lf 1302559) (lf 15638143177) (lf 16577781943) (lf 15369617486)) (node (lf 127005875298439) (lf 14564368595) (lf 3506479) (lf 127005875298439))) (node (node (lf 25839664226311) (lf 4094074931) (lf 15101321435) (lf 15033630744)) (node (lf 118208171532423) (lf 12617908384) (lf 1126029114627145898) (lf 128654538260526)) (node (lf 18144022470681) (lf 8634058123378647646346) (lf 16846315739) (lf 126458467762266)) (node (lf 58827831877675) (lf 119311441748167) (lf 3342661) (lf 58827831877675)))) (node (node (node (lf 1597575) (lf 11611234445) (lf 123709622493337) (lf 3457383)) (node (lf 7600842263877932630150) (lf 1499305) (lf 1013431976714764448) (lf 133051376877596)) (node (lf 102815008792731) (lf 1630279) (lf 134706483585203) (lf 117660227125306)) (node (lf 352291) (lf 8781650092566125265038) (lf 3187075) (lf 133056611369066))) (node (node (lf 13356032135) (lf 1071952929991475342) (lf 121510733439131) (lf 85771570872336)) (node (lf 12013707411) (lf 138001394393267) (lf 196819494387782) (lf 16644292638)) (node (lf 51129237020685) (lf 7896134315035445444742) (lf 9298276040563618513076) (lf 15436636262)) (node (lf 1368103) (lf 120410953392339) (lf 3391773) (lf 1368103))) (node (node (lf 11476885643) (lf 102816619602099) (lf 139103322218709) (lf 16912613392)) (node (lf 1237015) (lf 139100906021037) (lf 136904835670185) (lf 2064419)) (node (lf 1288047087694561294) (lf 50033081294923) (lf 16712130805) (lf 16644685902)) (node (lf 1384489) (lf 16443449557) (lf 3473719) (lf 1384489))) (node (node (lf 43433863553039) (lf 16443154611) (lf 14967070935) (lf 133051108442136)) (node (lf 7896026205551489900690) (lf 811075) (lf 16040943791) (lf 102266795671606)) (node (lf 10805829789) (lf 14832771277) (lf 16846119099) (lf 16913219674)) (node (lf 58827831861259) (lf 9076798002144061571270) (lf 3490127) (lf 58827831861259)))) (node (node (node (lf 1335443) (lf 846773498580123788) (lf 9150562459341049888920) (lf 3285391)) (node (lf 1224996691971784712) (lf 2039989) (lf 1859683) (lf 95668115193886)) (node (lf 102815008776339) (lf 56630151012359) (lf 9076897096180008894642) (lf 126456320278586)) (node (lf 1400995) (lf 123709085573321) (lf 3514795) (lf 16913416306))) (node (node (lf 40133852274697) (lf 11879686289) (lf 9224371956933029609626) (lf 100065222246416)) (node (lf 12013756563) (lf 1126003273486450858) (lf 128108608643271) (lf 12483584058)) (node (lf 121506572230805) (lf 5973286921) (lf 16712130803) (lf 16241942642)) (node (lf 30239724199943) (lf 133605361377491) (lf 3490079) (lf 30239724199943))) (node (node (lf 24740957921293) (lf 102816619585683) (lf 139103322218653) (lf 95667712540696)) (node (lf 47832447000599) (lf 12684992669) (lf 7181262891) (lf 11677491246)) (node (lf 122606352326811) (lf 58829174300683) (lf 16712114393) (lf 15369683030)) (node (lf 15637749927) (lf 9003002018649834406036) (lf 3440955) (lf 15637749927))) (node (node (lf 87420906365067) (lf 16443220149) (lf 14967038111) (lf 10940022812)) (node (lf 1253401) (lf 1859779) (lf 1076488969238724782) (lf 117659958689846)) (node (lf 10805829777) (lf 1695823) (lf 139105000128700) (lf 16242180210)) (node (lf 102815948431499) (lf 9076798001593970114710) (lf 3473751) (lf 102815948431499)))) (node (node (node (lf 79187223900077411688054791) (lf 166029410222094) (lf 1558296054712647754) (lf 3473779)) (node (lf 7674638247921714299016) (lf 2039961) (lf 8634112179769926238370) (lf 113260301500446)) (node (lf 120409073868947) (lf 113812943986823) (lf 204517015191604) (lf 16912957498)) (node (lf 1417379) (lf 123709085524113) (lf 3457291) (lf 1417379))) (node (node (lf 900812294652502150) (lf 32439284441139) (lf 51133398229021) (lf 117657408552976)) (node (lf 1220629) (lf 1548349) (lf 127008828350631) (lf 14631067738)) (node (lf 8117288054694580748428) (lf 13490512009) (lf 16577880295) (lf 2064579)) (node (lf 127005338443943) (lf 8929188018558074372242) (lf 3326245) (lf 127005338443943))) (node (node (lf 918820095555379338) (lf 6863008549520194945170) (lf 8265136760400524181660) (lf 13087473688)) (node (lf 118208171548823) (lf 1548465) (lf 1126030764498763978) (lf 119858445107246)) (node (lf 999887088878043278) (lf 129207314800843) (lf 16980599019) (lf 16644751446)) (node (lf 1908905) (lf 1540279456911474710) (lf 3547567) (lf 1908905))) (node (node (lf 113810124955787) (lf 170427993702422) (lf 123710025212113) (lf 13087506460)) (node (lf 7969714099905612644488) (lf 1745091) (lf 1666395641519816754) (lf 126456051843126)) (node (lf 10805813393) (lf 1504245711217672206) (lf 2056439) (lf 15705350250)) (node (lf 129204361715851) (lf 136903762043093) (lf 3440987) (lf 129204361715851))))) (node (node (node (node (lf 1138823) (lf 1417261) (lf 136903762043081) (lf 3514795)) (node (lf 113811198828687) (lf 1107986125593821334) (lf 123709890896033) (lf 15369207836)) (node (lf 50031738740763) (lf 1876173) (lf 138005152948435) (lf 12482797626)) (node (lf 15100813465) (lf 8191291231262545068174) (lf 1958111) (lf 133056342933606))) (node (node (lf 13355835527) (lf 1071953480082866342) (lf 122610379350219) (lf 3187075)) (node (lf 82814444134824463330082835) (lf 1414163272302936090) (lf 2007269) (lf 126454441230366)) (node (lf 8043618171440365453450) (lf 118211393151111) (lf 139104664576181) (lf 1835075)) (node (lf 1876141) (lf 63228026216531) (lf 3408153) (lf 1876141))) (node (node (lf 10403045515) (lf 63225878470707) (lf 139103053766869) (lf 128652524994576)) (node (lf 954862087250813074) (lf 12685107357) (lf 9076870067985174806694) (lf 16241680498)) (node (lf 10551681742394114621454) (lf 14564270217) (lf 16577650871) (lf 126457662455886)) (node (lf 6715398561535624495238) (lf 14832804051) (lf 3522863) (lf 6715398561535624495238))) (node (node (lf 43431850270727) (lf 7852171315) (lf 15101321431) (lf 15369175064)) (node (lf 118209782210711) (lf 581699) (lf 9224444022773874507946) (lf 133052584837166)) (node (lf 18144022470673) (lf 1679437) (lf 16846315707) (lf 128657491050586)) (node (lf 32438747488267) (lf 119311441748119) (lf 3408207) (lf 32438747488267)))) (node (node (node (lf 1204363) (lf 12685025453) (lf 136904298930377) (lf 3506535)) (node (lf 7600842271574514024582) (lf 1499289) (lf 1013431976714698912) (lf 16644276252)) (node (lf 120407194837147) (lf 56630687899719) (lf 9224480056519836844242) (lf 119859250413626)) (node (lf 417827) (lf 8781650092016033906830) (lf 3350935) (lf 16644915306))) (node (node (lf 7305658333200028598407) (lf 11879702701) (lf 121510733373595) (lf 86871082516496)) (node (lf 10403111059) (lf 102816351084699) (lf 196819494387750) (lf 16912728094)) (node (lf 85837127663781805736280084) (lf 8486430125394151096454) (lf 9150688575524852891828) (lf 15704342595)) (node (lf 30239724216359) (lf 133605092925651) (lf 3408159) (lf 30239724216359))) (node (node (lf 13624369291) (lf 133602945179827) (lf 123709890928797) (lf 85772107743256)) (node (lf 17044108140563) (lf 139100906021021) (lf 1049465172316979368) (lf 2064547)) (node (lf 1288046537603203086) (lf 58829979623499) (lf 16712130777) (lf 16913121358)) (node (lf 2751782921) (lf 14564368533) (lf 3506487) (lf 2751782921))) (node (node (lf 43432789794827) (lf 1548469) (lf 14967070927) (lf 16644243480)) (node (lf 7896026202252887867526) (lf 1630403) (lf 16040911055) (lf 12214362166)) (node (lf 123705863954589) (lf 14027432077) (lf 139105067245789) (lf 1876192)) (node (lf 102816082665643) (lf 9076798002144061571222) (lf 3539279) (lf 102816082665643)))) (node (node (node (lf 1597587) (lf 1433647) (lf 9150593986187708924056) (lf 3482023)) (node (lf 88520417992845) (lf 16711590041) (lf 63229100089443) (lf 100066161770526)) (node (lf 120407194820755) (lf 56630687883271) (lf 9224471048769685307570) (lf 128655343566906)) (node (lf 1466531) (lf 114912858284177) (lf 3547567) (lf 2064632))) (node (node (lf 110511187435657) (lf 11879653521) (lf 9224371956382669815962) (lf 102264245534736)) (node (lf 14161240211) (lf 1126003273486450842) (lf 131407277777095) (lf 1597603)) (node (lf 121506840682637) (lf 14027399367) (lf 16712130791) (lf 2031683)) (node (lf 56628540203047) (lf 133605092909203) (lf 3522847) (lf 56628540203047))) (node (node (lf 42333143965709) (lf 133603213631667) (lf 139103053717661) (lf 100065759117336)) (node (lf 47832447049751) (lf 16980091053) (lf 58830516477995) (lf 13087653934)) (node (lf 88521357582479) (lf 58829979607051) (lf 16712016089) (lf 126458199326806)) (node (lf 1450153) (lf 1761367) (lf 3473723) (lf 1450153))) (node (node (lf 96216999387275) (lf 1499191) (lf 14966972575) (lf 95667980976156)) (node (lf 10330573015638421454868) (lf 1459212463857270850) (lf 1990771) (lf 119858981978166)) (node (lf 123705863954577) (lf 183623744045126) (lf 1139548161054572732) (lf 2031840)) (node (lf 129205167038635) (lf 1777753) (lf 3490135) (lf 129205167038635)))) (node (node (node (lf 9597689991) (lf 1360112928808026126) (lf 1558296054712647706) (lf 3506547)) (node (lf 7674638256168252850316) (lf 1116992775226982552) (lf 8929260084949279064226) (lf 117658348077086)) (node (lf 6862900449933387776138) (lf 127008023060679) (lf 139104933028083) (lf 13826023502)) (node (lf 1417385) (lf 941365585509941392) (lf 3457297) (lf 1417385))) (node (node (lf 5033385995) (lf 63225610018867) (lf 123709890978005) (lf 119856431841296)) (node (lf 15944596496403) (lf 33539064504349) (lf 9076870068535266394310) (lf 1835171)) (node (lf 8117414157133615939732) (lf 14564335817) (lf 16577880279) (lf 117661569302606)) (node (lf 100616656707719) (lf 8929206032956583854226) (lf 3408175) (lf 100616656707719))) (node (node (lf 918828891648401546) (lf 8929061901273753084066) (lf 9298167940976811344028) (lf 113259898847256)) (node (lf 118207768879239) (lf 1548449) (lf 1126030764498763946) (lf 15033810990)) (node (lf 999887088878010510) (lf 129207314768011) (lf 16980599003) (lf 16913186902)) (node (lf 1400875) (lf 1540279456911376406) (lf 3178821) (lf 1400875))) (node (node (lf 113811198697611) (lf 170427993604118) (lf 123710025212065) (lf 113260167282716)) (node (lf 1269787) (lf 1679561) (lf 1666395641519685682) (lf 128655075131446)) (node (lf 123705863938193) (lf 131405666967755) (lf 2056431) (lf 16242221170)) (node (lf 129205167022219) (lf 119311441764505) (lf 3473755) (lf 129205167022219))))) (node (node (node (node (lf 1204359) (lf 11879686315) (lf 119311441666201) (lf 3162467)) (node (lf 6420178585566483398790) (lf 1499317) (lf 123709622460577) (lf 126454307012636)) (node (lf 87421711769747) (lf 1876181) (lf 134706483716307) (lf 13087752250)) (node (lf 15100813457) (lf 8781587041621250719886) (lf 137455464202462) (lf 16644882534))) (node (node (lf 11208417415) (lf 1071953480082866318) (lf 122610379350171) (lf 3416479)) (node (lf 10134659219) (lf 1414162721943142426) (lf 1892455) (lf 128653464518686)) (node (lf 1286173) (lf 127007486173319) (lf 139104933028053) (lf 1835203)) (node (lf 1876149) (lf 50033618214931) (lf 3424537) (lf 1876149))) (node (node (lf 11476787339) (lf 63225610002451) (lf 139103053766861) (lf 133050571571216)) (node (lf 954862087519248530) (lf 16980091067) (lf 136904835915977) (lf 2031651)) (node (lf 1288047087694594070) (lf 8560262142083443769480) (lf 9150697582724241866934) (lf 128656685744206)) (node (lf 8486285992611741450374) (lf 16443416787) (lf 3408183) (lf 8486285992611741450374))) (node (node (lf 25840603766799) (lf 1482931) (lf 15101321423) (lf 126454038577176)) (node (lf 118209782145159) (lf 614467) (lf 16040943847) (lf 16644423726)) (node (lf 18144022437905) (lf 14027432139) (lf 16846250203) (lf 133055537627226)) (node (lf 58827831894059) (lf 119311441649815) (lf 3440975) (lf 58827831894059)))) (node (node (node (lf 1335435) (lf 11879686285) (lf 123709622395033) (lf 3391851)) (node (lf 1187857) (lf 2039991) (lf 1013431976446263456) (lf 16912711708)) (node (lf 102814874558611) (lf 56630687948871) (lf 9224480056519836844210) (lf 15033909306)) (node (lf 811043) (lf 123709085573325) (lf 3449251) (lf 16913350762))) (node (node (lf 13745036271623) (lf 11879702697) (lf 9224371956933029675210) (lf 10939924496)) (node (lf 12013723795) (lf 138001260109979) (lf 196819494158374) (lf 11678277678)) (node (lf 85837127663781805736280076) (lf 8486466154191170060422) (lf 9298262528114529304756) (lf 15705071722)) (node (lf 56628003282983) (lf 118211795902611) (lf 3440927) (lf 56628003282983))) (node (node (lf 13624500363) (lf 102816485367955) (lf 139103322218701) (lf 86871619387416)) (node (lf 30238650343447) (lf 12685058205) (lf 1117020815994978472) (lf 100067235512366)) (node (lf 88521357615255) (lf 58829979639883) (lf 136905641238745) (lf 119861129461846)) (node (lf 11879653543) (lf 16443482325) (lf 3522871) (lf 11879653543))) (node (node (lf 43432789794823) (lf 2007221) (lf 14967070879) (lf 16912678936)) (node (lf 7896026205551489900678) (lf 1663171) (lf 16040911023) (lf 13087719478)) (node (lf 10805829785) (lf 14832738445) (lf 139104664395965) (lf 15436873830)) (node (lf 96218878664843) (lf 9076770979996205891734) (lf 3408215) (lf 96218878664843)))) (node (node (node (lf 873787397950750854) (lf 166029410254886) (lf 1794139) (lf 3391859)) (node (lf 88520417992841) (lf 1384601) (lf 13060808272824643371042) (lf 102265185058846)) (node (lf 102815008776331) (lf 118211393167559) (lf 9224480055968940048562) (lf 133053390143546)) (node (lf 1859747) (lf 123709085573265) (lf 3424519) (lf 1859747))) (node (node (lf 110512261177481) (lf 797232803100295312) (lf 1810525) (lf 13087408144)) (node (lf 14161436819) (lf 1126003273486385306) (lf 128108608413863) (lf 13825761358)) (node (lf 121508719763613) (lf 14564270279) (lf 16712130775) (lf 2031811)) (node (lf 56628003266567) (lf 8929206034056162730178) (lf 3178789) (lf 56628003266567))) (node (node (lf 95117487743115) (lf 133602945163411) (lf 139103053652125) (lf 102264782405656)) (node (lf 87421443301523) (lf 16980091037) (lf 1630361895557480490) (lf 113261375242286)) (node (lf 122606352326799) (lf 120410416455883) (lf 1121531563521933528) (lf 128657222615126)) (node (lf 15637815465) (lf 47834326425623) (lf 3506491) (lf 15637815465))) (node (node (lf 96217938927759) (lf 30239992635415) (lf 8265145767599913156766) (lf 100066027552796)) (node (lf 10330573015638421454856) (lf 1646787) (lf 63228563054643) (lf 15033876534)) (node (lf 15100813471) (lf 183623744045070) (lf 139104999932092) (lf 2064608)) (node (lf 102816082649227) (lf 48934106505241) (lf 3539287) (lf 102816082649227)))) (node (node (node (lf 13355786375) (lf 131403384971407) (lf 1558296054712582170) (lf 3539315)) (node (lf 7674638256168252850312) (lf 1531963) (lf 8929278099347788546210) (lf 119857371365406)) (node (lf 8043492070650799079562) (lf 118210990497927) (lf 136905641320661) (lf 14362001475)) (node (lf 1482921) (lf 1728595) (lf 3490065) (lf 1482921))) (node (node (lf 80396297311661228071944203) (lf 63225878454323) (lf 123709890977997) (lf 15033565200)) (node (lf 29139004497941) (lf 33539064438813) (lf 9076870068535266394278) (lf 15436374118)) (node (lf 8117414157133615939724) (lf 15638077641) (lf 16577880247) (lf 119860592590926)) (node (lf 127005875364007) (lf 1744981) (lf 3440943) (lf 127005875364007))) (node (node (lf 918828892453707914) (lf 8929043885775664726162) (lf 9298167940976811278492) (lf 117657945423896)) (node (lf 118208171532435) (lf 12685025441) (lf 1071985919098699946) (lf 15369355310)) (node (lf 999886538786652302) (lf 8043708269824413548682) (lf 16980598971) (lf 15034171482)) (node (lf 32438747504683) (lf 1540278906820018198) (lf 3260741) (lf 32438747504683))) (node (node (lf 96217938911367) (lf 1396146124410372118) (lf 123710025179297) (lf 117658213859356)) (node (lf 32437673631771) (lf 1745097) (lf 1666395090623021106) (lf 133053121708086)) (node (lf 15100813469) (lf 114912858300559) (lf 2056415) (lf 2031845)) (node (lf 6862972516324592599178) (lf 123709622509769) (lf 3490139) (lf 6862972516324592599178))))) (node (node (node (node (lf 1335431) (lf 12684992683) (lf 136904298930389) (lf 3424615)) (node (lf 7600770206283894702214) (lf 16711606453) (lf 1013431976714764496) (lf 128653330300956)) (node (lf 87421711769739) (lf 1026937276964864194) (lf 134706483716275) (lf 113262180548666)) (node (lf 319523) (lf 8781650092566125297806) (lf 3162371) (lf 16913317990))) (node (node (lf 13355901063) (lf 1071953480082833550) (lf 121510733439179) (lf 83572547584016)) (node (lf 10403094675) (lf 103916399648939) (lf 56631493189671) (lf 133051511095326)) (node (lf 33537051025421) (lf 8486466157489772093634) (lf 139104933028021) (lf 1876163)) (node (lf 1026919682631073954) (lf 63228026183699) (lf 3490073) (lf 1026919682631073954))) (node (node (lf 13624270987) (lf 63225878437907) (lf 139103053766813) (lf 16644177936)) (node (lf 954862087519273109) (lf 139100906021045) (lf 136904835915945) (lf 2031779)) (node (lf 1288047087694594062) (lf 1663051) (lf 136905775554777) (lf 133054732320846)) (node (lf 8486322021408760414342) (lf 14832836821) (lf 3424567) (lf 8486322021408760414342))) (node (node (lf 43432789811215) (lf 12685058227) (lf 15101321375) (lf 128653061865496)) (node (lf 6715326495144419672198) (lf 680003) (lf 16040943823) (lf 16912859182)) (node (lf 18143888220177) (lf 14832738507) (lf 16846250171) (lf 16644784218)) (node (lf 58827026554891) (lf 122609976631495) (lf 3457359) (lf 58827026554891)))) (node (node (node (lf 1597579) (lf 12684992653) (lf 136904298930329) (lf 3457387)) (node (lf 1224996691971784716) (lf 1482905) (lf 1013430876934635680) (lf 10940039198)) (node (lf 102814874558603) (lf 47834057990151) (lf 9224480056519836713138) (lf 15369453626)) (node (lf 1368227) (lf 114912858316945) (lf 3482023) (lf 16644980850))) (node (node (lf 22541666230281) (lf 11879702673) (lf 9224371956933029675162) (lf 95667175669776)) (node (lf 14161207443) (lf 846779546229620890) (lf 1612345298024710182) (lf 12215148598)) (node (lf 121506840682651) (lf 1646665) (lf 9298276040562678857908) (lf 16241279043)) (node (lf 56628540153895) (lf 133604958691475) (lf 3473695) (lf 56628540153895))) (node (node (lf 15944059559947) (lf 133603213615283) (lf 123709890863261) (lf 10939990040)) (node (lf 47830836387863) (lf 16980091061) (lf 1925227) (lf 102266258800686)) (node (lf 88521357615247) (lf 50033081278475) (lf 16712114409) (lf 15034138710)) (node (lf 1384615) (lf 14832803989) (lf 3391803) (lf 1384615))) (node (node (lf 43433863667727) (lf 12685058197) (lf 14967038159) (lf 86871887822876)) (node (lf 7896026205551422750854) (lf 1728707) (lf 16040714415) (lf 113261912113206)) (node (lf 123705863954585) (lf 990906280989769868) (lf 139105000128732) (lf 15705309290)) (node (lf 129204361732267) (lf 9076798002144061472918) (lf 3424599) (lf 129204361732267)))) (node (node (node (lf 4764803079) (lf 166029410254862) (lf 50033349713947) (lf 3424627)) (node (lf 6493974569610265067656) (lf 2039977) (lf 133606435250403) (lf 13087522846)) (node (lf 120409073901723) (lf 127007486189767) (lf 2007157) (lf 16644522042)) (node (lf 1315079681447624738) (lf 123709085556881) (lf 3391755) (lf 1315079681447624738))) (node (node (lf 756688309946753158) (lf 1466419) (lf 51133398294557) (lf 113259361976336)) (node (lf 7748434236364146507923) (lf 1126002723126591642) (lf 131407143526599) (lf 14362632278)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 16712130743) (lf 2064451)) (node (lf 56628540137479) (lf 8043744303020015894674) (lf 3309861) (lf 56628540137479))) (node (node (lf 774704907479523466) (lf 133603213598867) (lf 9298167940976811344076) (lf 10201096216)) (node (lf 87421443301511) (lf 9298010295745849426076) (lf 131407411962027) (lf 117659421818926)) (node (lf 999887088878043286) (lf 129206509478091) (lf 16980599027) (lf 133055269191766)) (node (lf 1384585) (lf 1540279456911474758) (lf 3522875) (lf 1384585))) (node (node (lf 96217938911371) (lf 170427993702438) (lf 123710025212121) (lf 102265050841116)) (node (lf 10805780617) (lf 1679555) (lf 1666395641519816786) (lf 15369420854)) (node (lf 10805813401) (lf 183623744012302) (lf 139104597278908) (lf 15436914790)) (node (lf 129205167055019) (lf 123709622509781) (lf 3391835) (lf 129205167055019)))) (node (node (node (lf 10134610055) (lf 131403384938639) (lf 1558295504352788506) (lf 3277173)) (node (lf 7674638256168252833928) (lf 1414163272303001642) (lf 1876195) (lf 15033679902)) (node (lf 8043618172539944263826) (lf 127007083520135) (lf 136905641320629) (lf 14362894422)) (node (lf 1876137) (lf 50033618231379) (lf 3391763) (lf 1876137))) (node (node (lf 9597722763) (lf 63225475784723) (lf 139103322218715) (lf 15369109520)) (node (lf 46731190542357) (lf 12685107381) (lf 9076843046387410583718) (lf 15704809578)) (node (lf 8117414157133615890572) (lf 14027399305) (lf 16577781975) (lf 15034073166)) (node (lf 127005338427527) (lf 5704933397) (lf 3457327) (lf 127005338427527))) (node (node (lf 1171471) (lf 1482805) (lf 9298154428528259072156) (lf 119856968712216)) (node (lf 118209782145171) (lf 1450145) (lf 1126030764498567338) (lf 126455514972206)) (node (lf 1318945) (lf 8634004080183119200394) (lf 16846315755) (lf 15369715802)) (node (lf 58827026571307) (lf 122610110882003) (lf 3293509) (lf 58827026571307))) (node (node (lf 113810124955783) (lf 12282388631) (lf 123709890961617) (lf 119857237147676)) (node (lf 50029859676187) (lf 1876169) (lf 135806129692899) (lf 16644489270)) (node (lf 10805780625) (lf 114912858267791) (lf 2023663) (lf 2064613)) (node (lf 8633859947400709554314) (lf 136904298930391) (lf 3539291) (lf 8633859947400709554314))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe1a3cac33b060d 0x85a3cbc38b0666 0x18842de479980ca 0xe1a3cec6070f37) (w 0x1014183479f871e 0x18262c78608880b 0x1e523d0c3590859 0x1e961c487a386ca)) (q (w 0xe3e1c78393060d 0x16721c9c5930b65 0x6cc10a459d8c06 0x16fc30985ae8b67) (w 0xbb417884d88f4f 0x36e06d83ee8f53 0xe2a3d5c103028d 0x79410b47a58f4a))) (q (q (w 0x64c12b80148f5b 0xccc19d83ee8f5f 0x89402384de8f63 0x1ed613282588f67) (w 0x56a3dbc2070ae1 0x1e8a3dcc46702ea 0x10bc244848b0782 0x60c3ddc4610862)) (q (w 0x146c28747bd887e 0x1f0614781a68f7f 0x16123e1c40d0919 0x1adc00a47c58a7e) (w 0x184c2f347c78e3e 0x1f2e14c877c8f93 0x17042f4c6030bd1 0x1f3e2c685c68f9b)))) (q (q (q (w 0x173a3e8c5910ba9 0x1f562d587d38c4a 0x523e8c7d10bf9 0x5235cc7210d72) (w 0x523ebc6cb0e72 0x5235dc6bb0e4a 0x1782358c7050d62 0x162e2dc82f30b16)) (q (w 0x11242dcc391060d 0x1786244848d089a 0x16e23ecc3210701 0xe3424545b9887a) (w 0x10342048307089a 0xc1a3edc4650bc2 0x15d23eec44d0892 0xa543e047df85a6))) (q (q (w 0xfee1fd84048f83 0xfa2202c2430d25 0x1eea3f0c3b10a76 0x16fa3f1c55b087e) (w 0x1f9610c85bf8b1e 0x1f9e39f80830db5 0x47e090800b023d 0x10b2090c38d060d)) (q (w 0x172a3f4c2ed05de 0x16c413d87eb8b22 0x1fbe251856e8fdb 0x16b43f8c6210bdd) (w 0x16b23fac3db0fe7 0x1fac13e47f78f9e 0x523fcc2430b62 0x170a357c6ed0d5e))))) (q (q (q (q (w 0x1fee10c85c38b26 0x1fc42f247fd8bea 0xddc400c3db0fff 0x201611582e09007) (w 0x1114183480785a6 0x16462c885b09013 0xb143bf86cb0f81 0x20c11245b18582)) (q (w 0x1d4435b81a69017 0x6440c982b08d6f 0x203e2518570901b 0x1f062ae880d0f82) (w 0x1b2e3bf86cb034d 0x203614782950f82 0x562408c53d0b09 0x3540ab481380ee))) (q (q (w 0xb1415940d58222 0xacc02482b0902b 0x63c0c98282902f 0x206e03b815c9033) (w 0x207617582ef07e1 0x207e2b381f709bd 0xa84410c7d30b89 0x146c286482384fa)) (q (w 0x209e24b84da904b 0x1612414c55b0b09 0x18942fb482b88ca 0x15522f6c5ed105b) (w 0x16ba417c5310a36 0x20ce1bb88318f92 0x8642e3c79b0b8d 0x20d61b3848a8f37)))) (q (q (q (w 0x1a6241bc2eb0659 0x1d82401c69b1006 0x1cea41cc7830746 0x17bc2f383db06ee) (w 0x16b42d7858d0b1e 0x522c6c8030292 0x522c7c6ad0da6 0x179e2a1881d1032)) (q (w 0x29c1e781310189 0x1c6c35a8014814f 0x17be249876e8263 0x1ab624f84a30a15) (w 0x1ad610c87a70291 0x1a120e2c18f0389 0x200e38886a301fa 0xa6a40cc20709bd))) (q (q (w 0x1c3241dc19b0342 0x188430b483d8566 0x171241fc5d10c2f 0x210e30a88418c4a) (w 0x21160ed82370561 0x211e29f853b0f05 0x211c3a985390ead 0x99413582b2908f)) (q (w 0x86c2e382769093 0x21362e3821a9097 0x16d4427c6230b0d 0x79c428c1970002) (w 0x189430a41df83be 0x214e42182788c2b 0x21563c2853f0eb1 0x215429985350ea5)))))) (q (q (q (q (q (w 0x14c429a875690ab 0x1e3c29d875890af 0x161c000485990ae 0x81410045878b12) (w 0x173c31285ba8b13 0x1c5c0f286e48b9f 0x164e2c985d690b7 0x126a257c1b3095d)) (q (w 0x15ca2ebc195093e 0x9da42ec5170572 0x1140ac485f9042 0x14c424d48618092) (w 0x110c40448638a66 0x202605781568887 0x183a432c3c90a55 0x90c15048678c26))) (q (q (w 0x1836312860c90d3 0x55a435c3cd0ae9 0x10ec2dc486d82ea 0x1fc041858e8b73) (w 0xd0e1a1809e90df 0x15ca438c2c50ae5 0x21ce2bc82c50a4a 0xfac18a83f7060d)) (q (w 0xc541f7487587e2 0x1884303487787fa 0x1f6627587d88c0f 0xc1a43cc43d060d) (w 0x1ec41f5887b878e 0x13bc1c3487d86d2 0x2ac1f5487f8106 0xfdc1fe83069103)))) (q (q (q (w 0x221619183f09107 0x17da443c40b060d 0xf0c18348419082 0x1554136852c9113) (w 0x21e621d88789117 0x22362aa81d90995 0x482447c35b0865 0x20c1c541218722)) (q (w 0x73c0e2489189de 0x52449c283038b 0xb82327c6590c9e 0x68411a889584d6) (w 0x213c2ed4897833a 0xb4000c2f30002 0x3d405f80bb0062 0x126205fc16701e6))) (q (q (w 0x21422edc4ed09d2 0x14ba427c2390482 0x117a44cc56d04e2 0xa6a44dc2c50586) (w 0x222a44ec2e103a6 0xa0a44fc5550946 0xda424448a184a6 0xc0420888a3891a)) (q (w 0xf242b748a585f6 0x22a62bd8307114f 0x139c1b0837b1069 0x56405587b8906b) (w 0x22b616082b49157 0x162c0cb48af8af6 0x122c19d84888b17 0x1d34080867c9163))))) (q (q (q (q (w 0x1c40b981589167 0x126624f849882e7 0xd60cf8035060d 0x116e22d830108b9) (w 0x11761d8853b07d5 0x142a06dc3fb01b5 0x10fc2b948b5879a 0x13242018554916f)) (q (w 0x22ee0ec85549173 0x22f636680650c61 0x10ba413c4e5104d 0x51245fc43306ce) (w 0x18942d548c1819e 0x6141cb848a9187 0x14ec29f849a918b 0x106c42082788937))) (q (q (w 0x2420c3a30486 0xa8a463c349069e 0xffc1f548c98faa 0x10b4025835e9197) (w 0x1fdc0a448cd885e 0x142429548cf84f2 0xce401c48d184d2 0x51200ec1d7003a)) (q (w 0x230c2fb48d38206 0x40c20e88d30bef 0xe941cf80009187 0x10342048306873f) (w 0x221e2038886874b 0x23561a680ff0839 0x183e30786130bf5 0x235e1a684d50832)))) (q (q (q (w 0x236613482710561 0x161246dc0fd0289 0x58c32548dd8ac6 0x155c2b748df8c4e) (w 0x26c00d803891c3 0x94c28648e3813e 0x1fae3f585f291cb 0x1fdc13c48e784f2)) (q (w 0x522475c14511d3 0x512476c3d90fe6 0x23be06987f58fea 0x17ca478c1830fb5) (w 0x17642e645f38c06 0xfa401383ea8b9b 0xe1c01183808bb3 0x176419583e891e7))) (q (q (w 0xe04479832c91eb 0x23de1ff888c865b 0x138a47cc0d30289 0xa419448fb868e) (w 0x238247ec4bb097a 0x40c15248ff8a36 0x1b6c3ee88fe9203 0x240e36986dd0dce)) (q (w 0x1072482c1d10995 0x177c17949078206 0x1454134852e8bbf 0x5d4451452f8a16) (w 0x240e48186e49213 0x17f2485c3ff11e9 0x34c13c45fd8c06 0xfde1fb88f4921b))))))) (q (q (q (q (q (q (w 0x136c26c804d06b9 0x148422488e0921f 0x122c1e3848c9223 0x24563ee88e09227) (w 0xfa248bc30d06e5 0x10c0ad49198642 0x51a48dc58302ae 0xc241bb491d80ce)) (q (w 0x19c4198146923f 0x175e17885d69243 0x70a24cc1950931 0xbbc1db41c3831e) (w 0x14ae251852a876f 0x1272296c4a30a59 0xbac193449d832a 0xca61758328864f))) (q (q (w 0xeea12ec19304b9 0x6440fe43bb85de 0x8060c8820083fb 0xd720ffc19103fd) (w 0xbbc1da435d85da 0xee617783b8876b 0xcaa0e3c18f038d 0x128c294432b85d6)) (q (w 0x96e0c9825a8a53 0xd8212cc19304b1 0xbb41af436185da 0x1e8e17687a286bf) (w 0x1332265c4a10995 0x64c3da44cd8942 0x21fe239887e8f6b 0x21ba3ecc46f0fb1)))) (q (q (q (w 0x128c432486f80f2 0x218e0ca886290cb 0x22422c4c1910b11 0x6542ed489188e6) (w 0x234625188d08bb7 0x2262413c55f104d 0x65424d4899879a 0x242623389088937)) (q (w 0x1252450c53d1141 0x11bc442418d831a 0x21de2318876892b 0x5ca442c5351171) (w 0x156c45b417388ce 0x22e629e88dc916f 0x20323d0c46b0f41 0x11942f045b18b62))) (q (q (w 0x203640e887c8bc3 0x21d241ac5831069 0x6240ef4875903a 0x21f617288c683bf) (w 0x234a1cfc2e7073d 0x165400c48c782ca 0x16562cc803c8033 0x28a01ec5970079)) (q (w 0x168405145978b3e 0x16662da81968147 0xbca0cbc5b7032d 0x18942d442f38bba) (w 0xf6312803c8b3f 0x16922cbc6250b2d 0x188400c45a18c42 0x28e31080a28033))))) (q (q (q (q (w 0x16522cdc6130b35 0x180c2d345958c26 0x169e31186048b4b 0x177a179c61105e5) (w 0x63c00a45a98c02 0x6560ca8014831f 0x520c8c1910029 0x66400a41938326)) (q (w 0x16d634780148333 0x522dbc6bd0029 0x19c400a45dd8d86 0x180636380148bbf) (w 0x52301c6bf0029 0x1c0d340158c5a 0x3600681a6800f 0x69a008c011034d))) (q (q (w 0xba40c641a78d66 0xba61788498831b 0x218a24ec49f0939 0x127c2ed460585e2) (w 0x18461e288d08bb7 0x126a309c4a31131 0xbc40ca449b85e2 0x69e39381a6832b)) (q (w 0x16d2310c5650f41 0x1ca42db45b58d2e 0x177639885dc8b6f 0x18022efc6790bbd) (w 0x1cb430146018e6a 0x5631a80148c07 0x20d2311c2c50f81 0x118c43a462585da)))) (q (q (q (w 0x19c61a689168c5b 0x1ed2347c82d0bc5 0x1c0c946b384fe 0x1240ff46bd801a) (w 0x1405788928d7f 0xacc024811c8d87 0xacc10381fe8d8f 0x2c0598727856e)) (q (w 0x1f062fb81468f43 0x23e241ac7ff06f1 0xf0c45a486381fe 0x14341e2851490eb) (w 0x22d641881469133 0x17b420f48d186f2 0x245e023836091bb 0xb82491c3890702))) (q (q (w 0x2d41db492585a2 0x29413780c2924f 0x2960ab8139027a 0x113c1cb817b0915) (w 0x44003858e8273 0x22d41ba426f801a 0x22d600281228b1f 0x23022c7c0670b1d)) (q (w 0x1944339892981fe 0x24ae0af818302fa 0x15d2496c1650b1d 0x58c490492f858a) (w 0x18c18883769263 0xc461d3887c80c7 0x23da499c68f0831 0x17f430548f78a6a)))))) (q (q (q (q (q (w 0xd3418684a90832 0xa4414b826e8c17 0x17dc20d49358dba 0x194407f88c1126f) (w 0x57c0ba81830d22 0x23ae12188ea9273 0x24ae0ba892b0d21 0xf6249dc021031d)) (q (w 0x594460493d819e 0x17c064815a9183 0x1f243f8837507b2 0x161249fc5fb0bf2) (w 0x15ba4a0c46509ce 0x2d436149438a4a 0x9c6138852a8d87 0xfc24a2c6170bf1))) (q (q (w 0x9c42ba49478046 0x1b7413742718ade 0x25261a6841884df 0x114e2298455060d) (w 0x115613883c7114d 0xfbc1f480af0775 0x252e18d84ba914f 0x13624a6c0d907dd)) (q (w 0x2546272894f892e 0x155c29083ab0a15 0x148c28649538a76 0x255e18d83e892ab) (w 0x256626183370979 0x136a4adc2c50569 0xd9c487495d89fe 0x9e24a7c497129e)))) (q (q (q (w 0x43c15a495f846e 0xee24b1c1fb12c3 0xf5a4b2c4310166 0x2d43d043d7861a) (w 0xacc10286be8f43 0xbf419988a692cf 0x14fc18d88a692d3 0xd7c218496b85fa)) (q (w 0x23341dc800b0166 0x233641883748773 0x70a4b6c31d07dd 0x25be25e84bb0052) (w 0x14cc4b8c4e50b09 0xfbc02f891e92e7 0xfe4183491f82ba 0x13144a549758806))) (q (q (w 0xcd447e494b8a66 0xf3444549778976 0xf1c1b4879492f3 0x25964b2842c8f2b) (w 0x70a40cc8190ae9 0x12fc01281cf0502 0xb242ba428187de 0xad4058825c92f7)) (q (w 0x13942eb497d8562 0xbf419e888a92ff 0x94612882829303 0x14b6265819d0a59) (w 0x14d44c1c463114d 0xc2418686d7130b 0xc461d08310930f 0xf5a1d0c5670b09))))) (q (q (q (q (w 0xcdc1f443d78746 0x7cc15849899206 0x263606681449317 0x14324c7c2530565) (w 0x12ea493c50b124e 0x25924c8c4eb0642 0x1494446435586aa 0xf0c4a1499385fa)) (q (w 0x156448c8321114e 0x13f41318518932b 0xf14310426389ee 0x250c1834519879a) (w 0x265e18083548c43 0xaca4ccc33d0aa9 0x1564138499b815a 0xbf418a88a684e3))) (q (q (w 0xb4c167826e933b 0x267e17e845884df 0x12a24d0c0d30291 0x840e149a38612) (w 0x21ea4d3c28d134b 0xcdc1c049a986ce 0xecc06f83ea9357 0x26be28e850a935b)) (q (w 0xfaa1abc3570f3d 0x245c1c4479f8766 0x56248bc3210fb2 0x9624d8c38b0096) (w 0x5a417049b384ce 0x26de2fb814a936b 0x22224dcc103083a 0x1f0420d49bb86ce)))) (q (q (q (w 0xc96192838a8f83 0x11bc1f780af1231 0xf624dec3210a7e 0xfec4a649bf8746) (w 0xc541d983e887f7 0x27063d782b2929b 0x23b606783a311d9 0x10644e1c5ed07b9)) (q (w 0x271e3e882a2938b 0x221c1ff843d12c9 0x9c63ee82709393 0x26724e5c3351245) (w 0x21bc34849cd8a6a 0x106c1a380ff0706 0x25341f4839d0832 0x149c2b8486f862a))) (q (q (w 0x24e61d18938929b 0x273e06881011081 0x19cc31780ff1259 0x5f40c286510d22) (w 0x1f724e8c18302ea 0x123424589d38816 0x1534240856e93ab 0x14c44c4454d8ab2)) (q (w 0x1b7c18689870dae 0x1f7420d84c5073a 0x153424384350892 0x1b6c4ea86d50db2) (w 0x15a2a6c6d30dba 0xdbc40c84df0082 0x15e2ac88870902 0x14cc4c4c9870dbd)))))))) (q (q (q (q (q (q (q (w 0x121c22485850a62 0x1b84490855900ae 0x18bc1a3834d01fe 0x6144e886910ce6) (w 0x27540af817502fa 0x1b5436c86dd0da6 0x15e37286e70db6 0x1b7c1eb87ff0ce1)) (q (w 0x1564370849d11fa 0x1b5c36a86d30af2 0x19c47649d78dc6 0x15bc2a3858493b3) (w 0x1e54481855313ae 0x1b4c1f9833b07fe 0x18142c249d78dba 0xd34370855909b2))) (q (q (w 0x1f7424489d1068e 0x275c36a86dd0da6 0x274424449db8dca 0x1554370856b069a) (w 0x277637285790ab2 0x1b7c36b830d1241 0x19cc299853501fe 0x5d40be85850d22)) (q (w 0x33446749df82be 0xd34499867093c3 0x24cc48786e09267 0x1b8c36f86d70746) (w 0x14c429985350c0a 0x277c24484350b0a 0xcf41cc862f13ba 0x15c4eb89db05f6)))) (q (q (q (w 0x1b6436e86d30dca 0x15e37386db0daa 0x15c2487c5230ae5 0x276434849338a46) (w 0x57c0c281750c5e 0x240c36b86510dc6 0x275420583ff081e 0xfcc37386dd0da6)) (q (w 0x1b6436a86db0dca 0x146c2a6855493af 0x24842d58987105a 0x19c07f86df028e) (w 0x1b84317869109ca 0x27441a6818502ea 0x1124246815f0afe 0x275c24384510ce6))) (q (q (w 0x1b5436d80570dce 0xa8a2a6c6e50db2 0x13842fa81db0b26 0x139436f85d707ae) (w 0x1a424ebc6e30af6 0xd34496841f127e 0x19cc08089d70dc2 0xae416282d50d9e)) (q (w 0x19442ba862f0746 0x103c1b283970dae 0x1b8c372888707fe 0xcec3ca84851206) (w 0x15ec36e86d307e6 0x146c4cc493f8dce 0x250c4c449d79206 0x3fc49086e109ca))))) (q (q (q (q (w 0x1a44339834d0c5e 0x5d40be89d1030a 0x275c2bd848902be 0x1b6436a86e7127e) (w 0x1b6c02b857f0a9a 0x13841a389c49287 0x139436f85d7130e 0x1b6437183a30af6)) (q (w 0x26262e6827a930f 0x12fc20c81a90bfe 0x1b8424e84f1069a 0x1b3410280d1130e) (w 0x24d432883a305c2 0xa6436b856d051a 0xccc19e89690aaa 0x10d422487dd0906))) (q (q (w 0x1b4c4eb86e31286 0x24fc373857f0dba 0x1b5436d80570a9a 0x210202bc6e50db2) (w 0x24e4339454d81a2 0x1fc449e46e182fa 0x24ac0ba85ad0d22 0x1b8c24583a31273)) (q (w 0x1f741c686d70ca2 0x221c1ff840f1206 0x1b6436e86d30816 0xfcc37386db00ae) (w 0x1b8436b493d8dca 0x155c371899d127f 0x24f42f086d90af2 0x1b9c3ee843500ae)))) (q (q (q (w 0x250e36d86d30dba 0x1b6437189cd127d 0x10d402b893d0bc2 0x1b4c36e86e70fba) (w 0x17dc437493f8db6 0x12640668927028a 0x155414684c50d9a 0x24fc298851b1282)) (q (w 0x194434880ff1286 0x57c36c818302ea 0x112421a80570bc2 0x19cc36986dd0fba) (w 0x1b6c49e848708a2 0x39a437c6e50dce 0x12741f784c3004a 0x26544de8321051a))) (q (q (w 0x1b7436985351326 0x22ec4d384c2927f 0x208a4a1c5251326 0x1b3c15c84a70486) (w 0x21cc2b986df0d9a 0x250c2bc85330a6e 0x187c1c582630922 0xf7417983470612)) (q (w 0x18543f883f5083e 0x16b421c8939105a 0x1b8406783a30b56 0x1b4449f86d71256) (w 0x240c37183bd0906 0x48437285250722 0x1a4407f81830ca2 0x5f433986d902ea)))))) (q (q (q (q (q (w 0x1b7449e85e110de 0x1b6c02b86d30dce 0x98c2bd862084c7 0xe341c884830dca) (w 0x1b9c49e85e110de 0x1b7436980570db6 0x1b3c07e892c80af 0xb1434886730c5e)) (q (w 0x19440ba817d030a 0x25941a38575081e 0x102c1ff84071206 0x1b9c21f848b0ab6) (w 0x1b9436d80570daa 0x101c1b2896484c7 0x240c372888707fe 0x10fc2ad82630676))) (q (q (w 0x1b7436986db0dce 0x240c1aa426380ae 0x221c1ff8407087e 0x1b9c2ad86db0816) (w 0x98c02b86dd0da6 0xbce1c6888684c7 0x222a131c2630dc9 0x15d21aac5790ac2)) (q (w 0x10fc244855b05b6 0x1b6c13180570dce 0x98e3ef893480af 0x1b6c23b857d0dce) (w 0x98a253c6e500ae 0x98e37380570afa 0x9bc30fc54f0ae1 0x24dc47c426f8992)))) (q (q (q (w 0x1b8c36681610746 0xa6428d828d0ca2 0x19cc07f826f0aaa 0x98c21a87dd08a2) (w 0x118436b86910db2 0x1b9c36d846308ce 0x16042be86dd0da6 0x15e37284a700ae)) (q (w 0x1394131c5390b09 0x754266426f8abe 0x40420d44a78682 0x188628384e08993) (w 0x18be01280af031d 0x138a328c0490321 0x8bc1134673892e 0xfbc1e087a48d23))) (q (q (w 0xc1a191c4950646 0x1aba24ac44f0896 0x1abe37b8011001a 0x1aba366c4490ae9) (w 0xf0428546af800e 0x1b4624b86cf8792 0x1b42369c07b0715 0x162411446d18a72)) (q (w 0x2cc2164589844e 0x5ac0ac46d58862 0x20da36cc4670212 0xf5a013c335004e) (w 0xf5a36ec30d106a 0x1aba1ebc3a311ba 0xe5424546af8dee 0x1b9611889248dc3))))) (q (q (q (q (w 0x71a373c2570565 0x147c28647a583a2 0x6e4111451f849e 0xad405882b0906b) (w 0x21ce07f814690df 0x223246ec9790aa9 0x972296c88b0a5a 0x210c13d488b84d2)) (q (w 0x210e2aa851709ee 0x18be1f4862f07dd 0x2496056801f0325 0x24ae06e811302b9) (w 0x161249ac0ad0325 0x9a412c49398aca 0xcaa49ec5150a16 0xfc41f5893f866a))) (q (q (w 0x25e61d885149287 0x261e0c8818f0451 0x224617582ed1121 0x70a4cac0791361) (w 0x269e25d84c303a2 0xc924d8c1e50edd 0x26c4386432580fe 0x217e42f82a09363)) (q (w 0x130a4e2c1d30469 0xc844d349cd8642 0x275e1ac84e293a3 0x16124ecc5570b09) (w 0x6b442849db8ab2 0x90c27d41ad836a 0x277e27383a093bb 0x13ea49cc4e71271)))) (q (q (q (w 0x139c4ed49e38c2a 0x9de121827693cb 0xfc41f58023127d 0xacc3088570927f) (w 0x8401184c293cf 0x27ae2b482b493d3 0xeb61d683c707d5 0x27b6001800b01d5)) (q (w 0x2fa4f7c1b30ed9 0xc5c3ee49f18b4a 0x13c028885093e7 0x13841538258809f) (w 0x23842b8836704ce 0x109c15384e093eb 0x249c3da88e10ae2 0x2d44fa82ef12ea))) (q (q (w 0x1b3c28d850d0a16 0xb142b842a78a62 0xa9c0d282590d9f 0x14c4286850b016a) (w 0xb242b842a78a36 0x1ed413284a10d7a 0x2d415388bb0aaa 0x146c286850b05de)) (q (w 0x1bc31542a78a62 0x19431b497580d2 0x1bd24bac9750d32 0xffc3ba49ef93de) (w 0x1a6407e867a93eb 0x34c46749f78e0e 0x24be2ae892e93f3 0x1dec00680070bb9))))))) (q (q (q (q (q (q (w 0x8b4115800693f7 0x3400386b093fb 0x13b40e346b18e1e 0xdd24ffc2250442) (w 0x63c1114a018d1e 0x69c00680070322 0x88c021893a9407 0x44358493b844a)) (q (w 0xabc2b1825c8d63 0x21bc49d4a05856a 0x280e0088a02940f 0xeea503ca070569) (w 0x16d2504c4290786 0x443508007001a 0xf3429545b58d42 0x25641944a0b8ae2))) (q (q (w 0x283e24b84bc941b 0x88a508c26b0561 0x25ea509c1d3039e 0x282e16485591416) (w 0x25f250ac3090985 0xf0c1db4a178592 0x21ae435852a9433 0x136a50dc57b0ae1)) (q (w 0x28762ac84e903de 0x882508c2651421 0x14a250fc1d3039e 0x176c286452990d6) (w 0xb4027486b8af6 0x288e1a683729443 0x2762512c34d06e9 0xdac09f49d98a76)))) (q (q (q (w 0x802513c44f0916 0x287e0ac8a1f0092 0xd7a4a1c3b31285 0x1a1afc433117e) (w 0x136a219c291052e 0x27aa45fc4e90ace 0x139426049eb822e 0x28ae12e82b29453)) (q (w 0x28b649a808902b9 0x1b9a515c8491455 0x11415a46e78ac6 0x117a517c11502b2) (w 0xaca518c4891146 0x15c2492c159124a 0x2b45024a338a36 0xdac02e4a35855e))) (q (q (w 0x249251bc097013a 0x9b42b84925945e 0x28ee11681a69473 0x4dc09d836d00b5) (w 0x4ee0fb88be80b7 0x2c236880906bd 0xbec17e845e86db 0x126245fc8b11013)) (q (w 0x144c28781f70a72 0x1b9c2b180b310de 0x157451c44998026 0x286251fc2bf147b) (w 0x1434289853b0852 0xfac2ec80e69433 0x27a40df82269483 0x158c24e84bc837f))))) (q (q (q (q (w 0xc1a521c5790ace 0x1162522c3970732 0x114c1b487dd0886 0x157c2eb4a47879a) (w 0x802524c4df09ba 0x284c525c227008a 0x29360e981cf0336 0x3e2527c5070bad)) (q (w 0x15d2019c17f0066 0x15c2523c571148e 0x29462ae8527058e 0x294e293826b0aed) (w 0x1a7252ac5c30be9 0xd3420e4a57869a 0x12241e68a3094b3 0x118c4854a5b8afa))) (q (q (w 0x229c002832a9217 0xd042664a5d8776 0x297e2a981d90683 0xc1a530c7cd0431) (w 0xbc2c54a63898a 0x13ac2c2458b8062 0xe0c2c1838494cb 0x5e4020805c8707)) (q (w 0xbec19c809d0132 0x20dc1b389228673 0xe162bd857d065a 0x132a412c5571049) (w 0x5d4246483789d6 0x1332534c58114cf 0xcf42654a6b867a 0xbf4180839a94db)))) (q (q (q (w 0x29c61a6878c94df 0x15da539c0450445 0x13a44ed4a758892 0x7e60fc87b293b7) (w 0x16d23d9ca73044d 0x89a539c2970522 0x1e5a53bc1d503a2 0x145253cc2fb06c2)) (q (w 0x14ec4bc4a7b8a62 0x26360b0898c92f3 0x10cc00680110c05 0x29f614b82910ef2) (w 0x98a53fc5571465 0x11043dd4a8189da 0x2a16441848c9507 0x1272543ca450469))) (q (q (w 0x127c302449d85e2 0x176e17885da8c0b 0x282224dc49f0935 0x12844824a098166) (w 0x25462af8950920b 0x26423f0c4690fc1 0x13a440f49918a7e 0x1b462af86d0903f)) (q (w 0x20924d4c2ed1351 0xbbc4dd48258a62 0x25e62b089789377 0x2462544c55d0b09) (w 0x159c4b1491988de 0x26b62a189ac92c7 0x1af2495c4711255 0x158c28f46bd8022)))))) (q (q (q (q (q (w 0xa9e2ab82a68a3f 0x20d249cc46b1271 0x15ec521483589da 0x21ae2bf886a9487) (w 0x25a24e6c4eb1399 0x11bc4ce49698676 0x20662ac8818933b 0x2652494c1611251)) (q (w 0x684505499588e6 0x7e627481f89417 0x14ba06dc00901b5 0x14d4485452f8d5a) (w 0x264e18289929217 0x224a48bc46f122d 0x11c41fd48938a86 0x274627589d087f7))) (q (q (w 0xa021b6c11306d9 0x157c4a742818a7e 0xc8e0048322929f 0x6b24f3c55913cd) (w 0x1fa41dc41ad830e 0x272620389c88773 0x3b248fc471123d 0xd72074c0e9000a)) (q (w 0x3b626c84db009a 0x1af248cc53f1231 0x14c428f46bd834e 0x256e2ae895a8a3f) (w 0x12624e6c53f1399 0x13ac48b425784ae 0xd562ad83548933 0x253a48bc53f13a1)))) (q (q (q (w 0x11bc191494f89ca 0x272623089c88647 0x2746025842b06c1 0x251a358c70f0d61) (w 0x1408d4947803e 0x10fc36a4a8b8006 0x22ae23388aa951b 0xb34060810500b5)) (q (w 0x124c255405b8016 0x22d600188b48183 0xa601484b50f49 0x12d614482851405) (w 0x1e1a3d2c30301d9 0x24ea547c74b061a 0x2564266493b8092 0x119c4364a91897a))) (q (q (w 0x2a4e083815890db 0x2a5623685610b09 0xc041e1839b090d 0x1340fe4a9785fa) (w 0x7f254cc4db09b2 0x209c4a8804d040a 0x2a76185839e9537 0x27f40068011130d)) (q (w 0x261e115822d034e 0x1c00680110c01 0xa141468a9f8efa 0x130a550c1d30456) (w 0x157c1744a0d941a 0xd3420f4aa38a1e 0x25562ab8954954b 0x23321e2c3c507d5))))) (q (q (q (q (w 0x10c2466c143069a 0x10fc4974aa788c2 0x2aae2b182b09553 0x12d2307c60f09a9) (w 0x440ca44b59542 0x2a8624f8007001a 0x63a124c2490d79 0x12c08e418f8022)) (q (w 0x14b2556c86f056a 0xcf44d5452d879a 0x13bc41549ab8996 0x7dc2748a06955f) (w 0x2f40274ab18ace 0x4ae096812b0176 0x143a096c4ed0f89 0x25fc2704ab38a7a))) (q (q (w 0x2ad61a3897f89be 0x15c2555c2531555 0x15e451c4ab78aba 0x2aee2948ab69573) (w 0x18463088a090ae5 0xfc440e833510f5 0x2aac50543f187d6 0xa6a43dc2c103e6)) (q (w 0xeda505c1d9147a 0x157455d4a3d8852 0x10ae2158aac9577 0x182a271c4e909c5) (w 0xc3434c460b8746 0x14ec2348584957b 0x14ec2378584957f 0x20ae275882a9583)))) (q (q (q (w 0x2a82561c24304f1 0x2b1e14b8ac58522 0x198c00680110c9d 0x15ca327c663000e) (w 0x1c3014ac98ab6 0x180e3bc8011001a 0x642565c1eb10dd 0x4c2566c011000e)) (q (w 0x1d04008800d000e 0x2b3e07e867e8263 0x182a568c1470f56 0x1574158460b8926) (w 0x1cfc1a6875c95a7 0x2b3e0818ace95ab 0x2b4a461c34d1185 0xb1455b4ad3858a))) (q (q (w 0x2444485d895af 0x2b6e4fc86f495b3 0x197256ec0690e8d 0x1bea56fc0d3019a) (w 0x1aea570c6e903ca 0x1aee0068011000e 0x2b8e08081030cdd 0x2b8c13b87f71319)) (q (w 0x2b9607f86768fef 0x195434a80cf0e11 0x194c06786f095cf 0x28943774ae995be) (w 0x59431e4aeb8df6 0x85c3d387aa95db 0x2bc6006801495df 0x179235dc76b0d75))))))))) (q (q (q (q (q (q (q (q (w 0x1c2db45e58f9e 0x2bce3bb800d0022 0x6cc10a85c704ed 0x27ee00889fa8b8f) (w 0x18a432081b30fed 0x2bbc03286270c8a 0x1a8c2e386a68fef 0x6cc35a45c78fee)) (q (w 0x33457ac0650fef 0x195431987110d2a 0x85c3e6837495ef 0x91c1d385968f9b) (w 0x2bba57cc0bb0196 0x6cc3c24aef80ca 0xcec3f04afb8dfe 0x34c13d4afd8666))) (q (q (w 0x2c0607e898c95ff 0x2552581c17105c1 0x7cc5554b05849e 0x2c26037873e960f) (w 0x15524eec3a313b9 0x15e4585c4a30942 0x12242b58a5a961b 0x8bc1704a5b8afa)) (q (w 0xbbc17c852e961f 0x94c559452f85e2 0x2c4605683ea9567 0xb82589c3c90821) (w 0xc341bb4b158462 0x2c6629c882a962f 0xe223e1c16f0f85 0x1fc18c83830c4a)))) (q (q (q (w 0x107218cc4670242 0x2ba44754625938e 0x1940a349c78de2 0x56258ec1031637) (w 0x2bba58fc46702ea 0x19434d4aef83ca 0x249649281569643 0x241a591c10d0f8d)) (q (w 0x1ec1124b25868e 0x2c9e4f48a0c80f7 0x2ca623283950919 0xeda595c0fb02b9) (w 0x1ada44cc5151132 0xa5435b4b2d85a2 0x1eea597c2e105a2 0x3f433e844102fa))) (q (q (w 0x2cc638f875101f6 0x2cbe0bb828f165d 0xb8444a82971659 0x2cc43a64b2d82fa) (w 0x29142464b318206 0x2cd610681369667 0x121a59bc3f3091d 0x11842174b398242)) (q (w 0xf2e1e5813e9677 0x122424584091489 0x155c28d85728813 0x8ac52986b6967b) (w 0x16445804b3f845a 0xb4c14b86b69683 0x1d645a2c2cf1687 0x271c3ab4b478eb6))))) (q (q (q (q (w 0xb8459e829902be 0x19f434d80fd168e 0x1d6459f874f165a 0x1ada596c7090eb6) (w 0x2d0c1704b4785a6 0x1d3c5968175112a 0x2cb63ac875b167e 0x146c28585db0b09)) (q (w 0x11ec3ab88570aae 0x1adc11582e1138e 0x20b4264839d0522 0x19740b08b010b56) (w 0x22cc5a282970532 0x114421f867d0e9a 0x1bc4384869b0e9e 0x2cb421a87590eb6))) (q (q (w 0x8ac14886b69167 0x2d140ba829705c2 0x1d6c3ac88b30e9e 0x19ce2af86729167) (w 0x213a3aac1e50ea9 0x7740f181b10356 0xd5c4438b28938f 0x18e423284e7030a)) (q (w 0x17c03780650e76 0x12321abc71f0ea2 0x113c0908b29910e 0x113c4434b2d8896) (w 0x21b259fc48b091a 0x21a413e80fb0192 0x16ec2de87d30f9e 0xb3c5a34b438486)))) (q (q (q (w 0x2d26574869a968f 0x2862370c1850dc1 0x1d32289c5130166 0x286659881030ab6) (w 0x3ec58f805f0431 0x2cc6378885f1686 0x1d6c14b8b4714fd 0xd5c3aa4b438eb2)) (q (w 0x16443e9814b054a 0x2ba456185cb0b8a 0x90c34d8a190532 0x154424443578de2) (w 0x156c4b247558aee 0x28a424e84be9433 0x1f7419e83331453 0x1d4c42a8b450eaa))) (q (q (w 0x90c59881a90366 0x1c7c3a8846713aa 0x1d5c378835702ea 0x1e6e3cd82769663) (w 0x6cc3a988551451 0x1cec034879b0352 0xe4419e83330c72 0x1d5435b87dd0462)) (q (w 0xae41708291052e 0x1d4423389d51662 0x1bc41ab81750e3e 0x1c243ac8b430eae) (w 0x1d3c3ad88b30dae 0x1bc63d3821686af 0x15c2384c20509bd 0x2156136879b84d6)))))) (q (q (q (q (q (w 0x2552459c49309f9 0x2042125c53d0496 0x221c24448118aae 0xe5e245839712ab) (w 0x27541cb83990fb9 0x10260c084089663 0x7943d685cf0545 0x1adc5a38b148b9f)) (q (w 0x2d0e1ab82850512 0x86a4b0c1f512c1 0x89a5a2c1490f4e 0xb9c1ee40818102) (w 0x23a447c42e785c6 0xc3425748e981a6 0xe8c4f185aa895f 0x15f440b49e390e6))) (q (q (w 0x4d409782b2902f 0x34432641358afa 0x5225a3c3d315d2 0x345664b4b80de) (w 0x128c55b4acd834e 0x2d3e2be8574969b 0x4725a8c5811615 0x25ba5a9c011001a)) (q (w 0x7fc4374b55839a 0x10941594b578016 0x27ea212c57d0aea 0x11643f749fb8ef6) (w 0x2d662be8303060a 0xada5adc0430239 0xfb25aec6bd159a 0x2d4c15b432b8656)))) (q (q (q (w 0x2c5a15bc57d159a 0x1bca530c1b314c2 0x12ea3a6c74d01a6 0x2c8a5afc2f105d6) (w 0x1408e4b23821e 0x1af415b4b618006 0x1c0088af0856f 0xb1c1648b5c95e3)) (q (w 0x216c3c542c78afa 0x2417589a690b7 0xb8c17288d096bb 0x2136426827c96c7) (w 0x2c9e2c18581164d 0x2d962c1857d09b5 0x106a5b3c57d12f9 0x177a5b4c41d0622))) (q (q (w 0x2dae00680070022 0x2db612183a309f9 0x142c28680b50f69 0x2dc605982b296df) (w 0x15d250ac1a91429 0x2a741ed44238846 0x20fc1524a9d87b2 0x7944804b7389fa)) (q (w 0x79430789069203 0x2dd61028acc8c1f 0x1dca5bbc1b30181 0x105c27e4b798532) (w 0x3fc2c7441789aa 0x2c743214b7b869a 0x2a825bec7130d4a 0x2a7a5bfc2d3059e))))) (q (q (q (q (w 0xfb25c0c2d3059e 0x1af444c4b838a0a 0xadc23486b69133 0x2e1e2df8216970b) (w 0x1dca5c4c6f1028d 0x2e361628b8b94fe 0x2e3e0ce81a10469 0x2e461a381db09bd)) (q (w 0x160c2be87a5056d 0x1e9456642b79542 0x2a842c1857d16ca 0x8643d3814a8f4b) (w 0x2dca3d3c06f01fa 0x2df43b14b658926 0x2e4e1608b1496fb 0x205e15988170239))) (q (q (w 0x22660088aa11131 0x4400680070d71 0x8c458146b98ebe 0x2e5e5668ad2972b) (w 0x2bc2124cb4d0492 0xb4c5ca4af18c7e 0x2e6e03788729733 0x2e7639e80690c75)) (q (w 0x4dc09e83cf0185 0x2e7e35e8824826f 0xe825d0c2c1160d 0x29921d0c54109ca) (w 0x1bc4fb4a658a82 0x2cd24fbc149028a 0x1b9259ac2d105be 0x3940ca46e582f2)))) (q (q (q (w 0x7943c64ba381be 0x14dc3ac4ba58e32 0xc841f74ba78a86 0x1af400388929753) (w 0x69c003818e9127 0xb4c2b8418f801a 0x2eb62ac89729757 0x2eaa4b8c55912e1)) (q (w 0x2ebe2ac82d30a52 0xf1643283c50a55 0x135c12582891599 0x2aac5a684f11742) (w 0xa24449424b858a 0x2ec62b289729127 0x1c2a5d9c5790add 0x234c33f4bb581fe))) (q (q (w 0x1a0c5b54bb791b6 0x7f643081fc96d7 0x25c04d833f0071 0x191c0348748812f) (w 0x218656e86448137 0x2aca4e8c36713a1 0x13943394ab38ac6 0x2b761398b468ce7)) (q (w 0xd525a3c5591755 0x158c4724355961a 0x1f0e23387c291cb 0x2ae255fc561157d) (w 0x11943704ab984d6 0x2ebe0d08bae8dc3 0x260202dc1a100b5 0xccc19c498185fe))))))) (q (q (q (q (q (q (w 0xf061e08a968673 0x2dea4e3c18b138d 0x11945964a9782c6 0x213e0c5884e965b) (w 0x287a215c42b0569 0xbf418c4a1f8336 0x4ae0b3812a8633 0x22aa472c53d11c9)) (q (w 0x5a402d48ab82ea 0x260619d898080b7 0x2e5a18cc0030631 0x15044b84b7b8d7a) (w 0x2ee610281fe972f 0x224a1f8ca0907e1 0x15c2449c2c5169a 0x48c2848bbb85aa))) (q (q (w 0x251c01083b10506 0x56c02185430bce 0xa0e2ab80e302ae 0x1a8a2f3c4eb0979) (w 0x10fc4934947957a 0x121c28c8a6e924f 0x10fc45b88650a56 0x2af606788da8a33)) (q (w 0x142a5dec7c9162d 0x244c2084bbf85de 0x22941cd8913891a 0x136c273835c9783) (w 0xb045ca4bc392fe 0x2f1e080868c978b 0x1222021c0430111 0x197a1e5c44b0796)))) (q (q (q (w 0x2f2634e863b02ca 0x21ca5e5c1650c51 0x2f3e0328bcd82c6 0x1aac32487690d1a) (w 0x1d945e7868897a3 0x19325e7c6a70c8a 0x58434648df91be 0x1e8c4b24bd38d56)) (q (w 0x58446d49658916 0x2f561d2848c91b7 0x2f2e46f81611795 0x10e3dc804310d9) (w 0x2f5e24488650aed 0x229424689cb1225 0x1c76173871c914b 0xd0e246834311c5))) (q (q (w 0x2aac17082050491 0x1d82124c285058a 0x122a471c6850202 0x249c3f74913887e) (w 0xc162ab84a3060a 0x15040de84ed1521 0x1a1455e86a2837b 0x15063a987110cca)) (q (w 0x19b2402c2d11009 0x584340492797a6 0x233607f88cc9397 0x246e0ab891b0245) (w 0x2f4e33481610d11 0x1d2c3248a970ed1 0x2f663c6868d0d56 0xe2a4abc957060d))))) (q (q (q (q (w 0xbac00782ed010a 0x8dc48040858012 0x19bc0b3862a97b7 0x16d2315cbcb11be) (w 0x8c43278b6b02c2 0x292c11148df8c56 0x2b8c567869c9497 0x2aec14482489797)) (q (w 0x10b2124c285058a 0xb545eb4bdd887e 0xb4c58a4bd788a2 0x114416a8574962b) (w 0x2f860f58acc97bf 0x24920e2c1c51141 0x139c26c4be38212 0x111c217435986b2))) (q (q (w 0x2f962ac84e2885f 0x1d1a347c68f1445 0xe8c4594be7861a 0xf6c5f387829167) (w 0x1b0c28a4be7937e 0x1452361c53d04aa 0xd725f4c0b10166 0x156c217437d86fa)) (q (w 0x2fae1b180be885f 0x2f821bdc37b090d 0x2fb6113822903a6 0x23da48ac2fb1229) (w 0xecc28a4bef8a3a 0xe0212ac53d04aa 0xfa25f8c2eb05da 0x11525f9c2ef05d6)))) (q (q (q (w 0xe6a5fac43f0ab6 0x6544e64bf79302 0x18be19089bd0c5e 0x19ba4dec3ff08a9) (w 0x1942da4bf9819a 0x20fe41f84fc97f7 0x2fca56ecadd1691 0xd9c24c4b4987fe)) (q (w 0x14b444644998fb2 0x1f6608b89248a5b 0x1e7a03cc0790c01 0x2f42c5460181ba) (w 0x144205ec0f301ea 0x14c428e83ab0f6a 0x162e16d8b3c81eb 0x14461e183cd0a21))) (q (q (w 0xf0c1e6891911ed 0x1e7e29a83ff1616 0x24962bc853112f9 0x24f2085c10b0279) (w 0x4f617882ef0026 0x21a25fec9690fb9 0x299a410cac31042 0x3741d64bff8afa)) (q (w 0x29621d6ca310246 0x1c2c38387130d1e 0x1d2c52c87689803 0x155c3c94c038f1a) (w 0x155428183e8980b 0x15f429d833d0666 0x12c407180f48a07 0x1554005880d07d2)))))) (q (q (q (q (q (w 0x296c1d683c317de 0x2c2c2818495060e 0x2ffc2418369180a 0x158c2ab857d0a76) (w 0x24d40ca851081eb 0x55c51880dd01c2 0x5d42ab857d0a76 0x3843eb43ad81ea)) (q (w 0xeb40b5815701ba 0xeb607a85570afa 0xe6a406cbc70ed1 0x20240ba848d1146) (w 0xeb40b985570afa 0x140c3c9493581ea 0x5ac227848d0736 0x3d41d68173126a))) (q (q (w 0x2f6207ac5570afa 0x157c2ab8173830a 0x1a3c60143ad81ea 0x1e343a58769101a) (w 0xfa4184855f086a 0xeb4518853b0786 0x3002281c57d0aae 0x1a54385867701fe)) (q (w 0xf0c1f483090a06 0x14ec21a83ad1462 0x158c2af85570afa 0x40c20d43ad81ea) (w 0x5ec2c786488a07 0x19c324468f82be 0x1a3c2468a4506ea 0x40c20e85fb0f92)))) (q (q (q (w 0x1e343a58769069a 0x15f421a877f0d56 0xeb4225855f0aae 0x158c2ab871901ea) (w 0x234c2fb850281eb 0x1984576869e875b 0x180629d86008d1f 0x3d62ab80f50ee9)) (q (w 0x1dd449ac3ff0f25 0x1f3207ac0f50aae 0x1ce407a4a5b80d2 0x17dc52c40f58aae) (w 0x14ec356895695db 0x2f661cc848c92af 0x16125ffc3b304b1 0x298c2aa4c0189d2))) (q (q (w 0x298e225844f1616 0x23dc0b58999167d 0x2b4359499988e2 0x3243d8848c8d67) (w 0x2232602c14b02be 0x1414140488d9616 0x298c4ab84c50636 0x301e225844f092a)) (q (w 0x30262aa84b10a15 0x12442c98bdb0a19 0xd3452c860f0bfe 0xa445ff460f8206) (w 0x14ec146850b0a1a 0x302e037805697b7 0xcf4606c17d167d 0x2c2c47b85551012))))) (q (q (q (q (w 0x2c2c60348f788c6 0x301e2318a810a76 0xf0c1e68c0907d1 0x252a604c4630a76) (w 0x2f42140c28109da 0xc1c5188909030a 0x219c26a849110ea 0xd342ff85fb0726)) (q (w 0x20343c68c03174a 0x1dfc21a8809129e 0x2a0402b87690e96 0x301c3c94867853a) (w 0x1dd407a853b10ce 0x1aac48e864890cf 0x24240af81850726 0x13241838a310bfe))) (q (q (w 0x203447a839d0786 0x1dfc21a88090d1a 0x1e4a4a5c7690e96 0x11c27085051332) (w 0x204c549804509e2 0x3842c287d7020e 0xfa41d987b101ea 0x12540be848d0666)) (q (w 0x140a022c53b0efe 0x1aac0818067136e 0xfa4064839d008a 0x291419987b10c92) (w 0x112c0be8495091a 0x1dfc29d84351296 0x1dd443387690e96 0x3862318774808b)))) (q (q (q (w 0x25243524045808a 0x1dd449a8044820f 0x1f0c19983fa808b 0xe640c0848c87f7) (w 0xc7618e80da8303 0x127c0cf84a112dd 0x24f405685148f87 0x41a409c53b07d6)) (q (w 0x1fb40a241078a06 0x1ab41f384ba90cf 0x160c29d849f0942 0x252617d899e87cf) (w 0x1f724a5c0e512d9 0x1143b9896d8efa 0x235e0f288d69333 0x15c3a4878b0ece))) (q (q (w 0xe74286886b0922 0xccc07183e904b2 0x5d44ec848d1236 0x1e6c29d829d0c02) (w 0x21ac5ff850a84b3 0x14ec54089d905d2 0x1d9c30786a8933f 0x267c02b87490f16)) (q (w 0x183e3cd853b053a 0x142c4dbc95705d1 0x2a4e17e82fb0a76 0x164c15082b90ae1) (w 0x10d457181070bfe 0x124446b805697a3 0x2f4246bc50d10d6 0xe743b388d7046e)))))))) (q (q (q (q (q (q (q (w 0x20443a4878b1526 0x26644a482590c1e 0x14ec07a8045086a 0x96607a80451776) (w 0x36648d80d91139 0x128c307c7dd0ee5 0x36246bc04504b2 0x25240ba891b01c6)) (q (w 0xa7430089d911ae 0x11412c85230c26 0x18064db881281b3 0x1ec424681850c8d) (w 0x204e461891d0192 0x2dac00ac1630029 0x201c06d8295001a 0x302c0af853b113a))) (q (q (w 0x1234522833306ea 0x1f24354881302be 0x2b8c2ff85fb0726 0x1e2c3b38107069a) (w 0x18041ce83b30e92 0x36e17d853b053a 0x12341458a450c55 0x17fc1c9881302be)) (q (w 0x1aa41a68ae3120e 0x36c3a4878b0ece 0x10d406c88d71292 0x148425180f50a76) (w 0x11412c85230c26 0x36e228877281b3 0x17fa06cc04501b2 0x2bec04d84c90ff6)))) (q (q (q (w 0xfa41ce87670d16 0x15c2468a450666 0x10d44a78c0102ea 0x25b417f84490a76) (w 0x41e07a804501b2 0x52a12cc18517b1 0x32418487fb9066 0x204e29d83eb07d2)) (q (w 0x17fc1c98c050f55 0x2b8c409839d0a06 0x25d43a487670d52 0x10d44b6810704b2) (w 0x36429d89db00ae 0x11406d8773008a 0x2b8c4ba87fa820f 0x32407183090d52))) (q (q (w 0x1d2429d83eb07d2 0xa0e0ba828281c7 0xe4c3d5828b0c55 0x1aa44ba85030bfe) (w 0x964071839d0506 0x1dcc3b3845112da 0x276c02b8107135a 0xa7429d843501b2)) (q (w 0x118c3b940d9808a 0x29fa06cc0d901c7 0x146c45d8bdb16fe 0xa7407a853b01b2) (w 0xff43ee40d9808a 0x1dcc1fe896c820f 0x2a02141c04501b2 0x209428782e907be))))) (q (q (q (q (w 0x164c02b82a1046e 0x296431285ff03ca 0x1dbc3408ad50202 0x146c1ff853b0e7e) (w 0x1e6c146899e87bf 0x10d41ef47fb8a36 0x11428d85710572 0x1d7407a80d90506)) (q (w 0xf7e14180d907fe 0x1141ef876b08a5 0x364141840307fe 0x114e14b86ba87bf) (w 0xffc167851b168e 0x11428d80f50ae2 0x1161ef80d90506 0x14bc22b84631691))) (q (q (w 0x36617b82f90a76 0x142c06c851b0e69 0x11406cc2f105de 0xfda022c0f50a76) (w 0x1c62141c4630786 0x3fc4c643df808a 0x1a2c35486ff07ef 0xd3452d452f8cd6)) (q (w 0x2c2c6048bee9027 0x5ca46bc53b07fe 0x235c22f8a311212 0xffc231880901ea) (w 0x18c20b9c45b0f26 0x2e2246bc6410366 0x1da434686ab01fe 0x240c484818512ea)))) (q (q (q (w 0x136427084e903b6 0x28c40af888d0a0a 0x242c14189bb08be 0xffc5858173129e) (w 0x202422d84630f26 0x1af20b9c0f50a76 0x2902141c24f03d6 0x25844e0445b9622)) (q (w 0xad414182b29207 0x242e57681468507 0x2282393c7af0e4d 0x6420e0c1c101ca) (w 0x2aac4c78049021a 0xb0c0b48be2923b 0x131418d828092db 0x255c5858505092a))) (q (q (w 0x112c22783ff14c6 0xac2140c53b08c6 0x4363d7810d0322 0x2472481c9611206) (w 0x204c31e41c18382 0x43c08648138ede 0x10ca087c727021b 0xf9c141812f100a)) (q (w 0xb0c54082971206 0x5e4409873e87cf 0x76c020824f026e 0x43c15a86e70566) (w 0x1b6c14c82c3021a 0xad40ed88128083 0x436161812f02f2 0xad434780fb1215)))))) (q (q (q (q (q (w 0xb8421982050dca 0x1dbc34f806f021a 0xa6416184350ed6 0x10636d80410e7e) (w 0x106020847112d9 0x1d74140871907ce 0x11407a87930502 0x5ac5f1410d82e6)) (q (w 0x13c44fe8902821f 0xb0c0be858505c2 0x14ec23183ff1616 0x1140b987190a3e) (w 0x434174879301ea 0xa0c09782e0826f 0xb0c481829713fa 0x4dc22b83030082))) (q (q (w 0x5cc02287190a3e 0x14ec08682e910ea 0x1063b4879301ea 0x14ec086c4630b09) (w 0x4de02084e901ea 0x23d20b5c367103d 0x2aca1f3c3c3078e 0xac222bc3c3079a)) (q (w 0xd7410284e1149e 0xb8459f88f7150e 0xb0c0be829712c6 0x118c02083df026e) (w 0x5cc140844f0896 0x14ec1ff8b0b01ea 0x2232020c7750f26 0x1a41ba4137879a)))) (q (q (q (w 0x1c5a0b9c63300ae 0x1f2412c81730ff6 0xe741a684190bf6 0x1c2c21a86010e26) (w 0x1f74224844d08c6 0x1c5a0b9c70f020e 0x2d1c5624281808a 0xa0428d82a7110a)) (q (w 0x10407a87dd02e6 0x1c3402287070e1e 0x1fb45a54045808a 0xf7e037890a82e7) (w 0x112e29d845b0a29 0x113e3428b9b0d45 0xacc0fa8b610321 0xb141d9850915a6))) (q (q (w 0xb14407860e8a3f 0x180607a8041008a 0xfec307c8971139 0xaca373c2fb02ea) (w 0x1b3c073850916c2 0x141425f4727858a 0x12340e18571067a 0x1c9c0c1831d052a)) (q (w 0x255c1f783b30dce 0xbf429d831b025a 0x203c17d888304b2 0xfec44e431d858a) (w 0x2b4a1fdc2fb02ea 0x112a25fc2c50d8e 0xa0a282c6cf0a3e 0x60c14a880716a6))))) (q (q (q (q (w 0x2c141fd84f10a0a 0x2524441831d05d2 0x203c29d860105f6 0x1144ec80f5058a) (w 0x141c56b42838082 0x1aa218ec4d715a6 0x279c07d87670f82 0xb14315844b073a)) (q (w 0x15c4ba89d9063a 0x13821fdc53b13b6 0xb8411a81f3155a 0x1b9c1fd8183052a) (w 0x10d43ee810704b2 0x276c07a82c5101e 0x2764141831d0a76 0x12fa141c041008a))) (q (q (w 0x1dca18ec3b30a12 0x36e02080db0506 0x36a141ca570d49 0xd9c26c40db81c6) (w 0x2272071c95308b2 0x2a845cf43fb90aa 0x146c56b80448897 0x1942022c04101b6)) (q (w 0x41c4c78aab1296 0x239425186130fba 0x106206dc53b04aa 0x2aaa26bc34d1402) (w 0x2c1a024c98f0092 0x6ec0e244e18592 0x7ec5c28ba31142 0xd9c0b58a49147e)))) (q (q (q (w 0x2d64071894f08b2 0x138422b80f507a6 0x118c2c18041008a 0x2e8c5c140e388e2) (w 0x36c08382e9096e 0x2a2450d87730a76 0x203c02280490a76 0x3d40208281058a)) (q (w 0x12e420983ec8093 0x954128828b05d2 0x252425f831d01be 0x115c129853b0ae2) (w 0x4d412440db858a 0x124231847101b6 0xa04129804101ea 0xe841254049808a))) (q (q (w 0x94c56981f71512 0xa14072889281b7 0x36c07181c1123a 0x2b4c0248ba103ee) (w 0x14ec1408253058a 0xa34022804101ea 0x14ec07a80d9008a 0x23d41f38a5c8083)) (q (w 0x3fc43340458082 0x36643c80448093 0x2efa06dcbed00ad 0x2b7434940df85e2) (w 0x239c1ec40e395d2 0x3d657b86e881cb 0xf6a09ac1b31099 0x5ae06881b30ffa))))))) (q (q (q (q (q (q (w 0xf720ddc1010c49 0x6c1a241c18fe6 0x27e434c40238046 0x1be20e2c73b0dde) (w 0x7ee3a986a313f2 0x92e32689f90ca5 0x522128c0d101c9 0x840e342539062)) (q (w 0x1ecc04382268043 0xa4450141c7838e 0x14d42c24255852e 0x5144698ae48503) (w 0xe861ff83e8863b 0x1b2a1f6cb210c71 0x25f2209c2970522 0x115e2ae82c50522))) (q (q (w 0x12438044b78826 0x15a43b4868d0d56 0x12dc0d082c112fa 0x57c11181a908ae) (w 0x60c0ba80e302fa 0xb1440782548093 0x1240f584130aba 0x19c1298b168093)) (q (w 0x19143ab87470f06 0xa445f042538d4e 0x1d0425bc29708ae 0x7ac35b44b98e96) (w 0x1d6c14b84570522 0x1a745ee86aa89c3 0x2c5c1b98067068e 0xdce186857b0b06)))) (q (q (q (w 0xdcc31d8aa90c91 0xc341ee839d0746 0x16b43f8818502ea 0x12da282c5af0f92) (w 0x2f8225bc7870eee 0xa5c22b8291101e 0x19c0a44507858a 0x141432486ab0a3f)) (q (w 0x94c25c84e1096e 0x60c07184ef09da 0x141c0af8175030a 0xdca024c0490af6) (w 0x1924355878d152e 0xe74285851b0d1a 0x16bc3f887c907ba 0xdce18685310b5a))) (q (q (w 0x95c45b83c1076d 0x2abc28d82c50a16 0x176c2c185630a62 0x147c1b9878684af) (w 0x1924355874b0eb6 0x176c27684e904ae 0x38c0c2817d02be 0x14c4557818302ea)) (q (w 0x19ca12bc0490ac6 0x1e341a38a8f03ee 0x3fc54b858f1242 0x19243ad874b0ed2) (w 0x11ec2c586ab0d1a 0x2abc12b858508c2 0x57c02485310ac6 0xb7c0c2817d02ea))))) (q (q (q (q (w 0x95e2ae8a168093 0x4b21b9c43f12d1 0x7943e643c18aba 0x1e7c09044b7869a) (w 0xdfc24344b98722 0x218410c450594be 0x194607e81468c03 0x194339c6f10291)) (q (w 0x1b3e2378ba88d8f 0x1b9e14a828f13f5 0x1bc624482590929 0x4e437888870f1d) (w 0x1dc40af87310ef6 0x1cc459f878e8de3 0x1c9e0af87710ef6 0x1e3a3a0c29713f5))) (q (q (w 0xb443a0475387fe 0x29408280c3144e 0xa44443840706d6 0x594353877102be) (w 0x1cc439387950cd2 0x1e3c37886450ef6 0x12242288790814b 0x2963b8815f014a)) (q (w 0x1dec3c78b310f21 0x19143b8815f0e62 0x19a4052868902ce 0x4161078342814b) (w 0x3e21b5c9c70431 0x1e3a053c489014e 0x29605286f18532 0xdf2393c00b1275)))) (q (q (q (w 0x82c211437d86ca 0x2da211c5830e12 0x139c4e8476b818e 0x120c1c1c3890706) (w 0x1fee0e0814a8fe7 0x1fc413e8a1507b9 0x1ff62c185810f9e 0x160c02f806f01b5)) (q (w 0x204e07e88e881b7 0x15f42b7481f8486 0x21d61d1841e9063 0x15f4293826b0ae5) (w 0x22162be885484d7 0xe7a449c5510add 0x107a450c41f03d2 0xd9c1ae48e58bee))) (q (q (w 0x19c419851e91ef 0x240e29885549067 0x24765f889f31245 0x132249dca1112f9) (w 0x218a4a5c9dd128a 0x942431c0ff11ca 0x155c28542518746 0x10fc1dc48e58a62)) (q (w 0x39612180e48773 0x1b741eb805f1655 0x1b76016809087af 0x20ca4a7c2430549) (w 0x31407c4953819e 0x255e5f9871e81f3 0xed429a8a5d0769 0x11245d98554876b)))))) (q (q (q (q (q (w 0x251420d49618a4a 0xad411b80fb09f6 0x2d7c47e49638562 0x255c29a871e91fb) (w 0x25b6186895292af 0x2b22453c535114d 0xc7438549998886 0x11943a4499f976e)) (q (w 0x2c9c53b84bc935b 0x26de2c185811522 0xa443a587df0261 0x34c4208435052e) (w 0x15f43a3828d0dde 0x40c4d684630e76 0x1cf423386990e0e 0x2eaa39dc46108ca))) (q (q (w 0xa443a581310a36 0x26b4232857d052e 0x24ba39dc73b1377 0x24ec10282e108f6) (w 0xa5c14682910262 0x11942be874b058a 0x1cee39d89ad1376 0xb8210ac1a90429)) (q (w 0xa3412449ad82fa 0x1cb446a85de8493 0x263a4ddc009001e 0xa3c32e498f8ac6) (w 0x2d0c3ad49c182ce 0x15a43ec49e782be 0x27ce14887588fb3 0xb844fec2c50eb5)))) (q (q (q (w 0x2e4c4f986b70466 0x1d624f3c15f13ce 0x7c0ab49f38532 0x1b6623381090db2) (w 0xd5c50ac28d0eb1 0x1d3c0b2869b0db2 0x19740b3867d02be 0x1b664f3863913e6)) (q (w 0x15745ba8a7f12f9 0x1d443ac875b0522 0x55a50bc1d306ae 0x19f434d8109146a) (w 0x19745ba816702ca 0x18e43a882990522 0x74c50a835713ce 0x2812513c15f05c2))) (q (q (w 0x57c06a87c7022a 0x281206ac3570db2 0x2c8c1578b350152 0x35434d81630cfa) (w 0x1d4444e86b716ea 0xd5c36c89e70c72 0x57c17081d3142a 0x16c07540d5944e)) (q (w 0x594591869b02ae 0xa3c4e0865d0cfa 0x279c31c815f01aa 0x27f450a83570db2) (w 0xad202dca1506ae 0x2c8c0e980d596ea 0xabe2be87510586 0x2cbc157828b06ad))))) (q (q (q (q (w 0x59433e865d051e 0x16c233869b02c6 0x1b643a789e70c72 0x3161e780c480b7) (w 0x3e617e833b01f1 0x43a157c2c30569 0x8ac503410f88ce 0xd5a31cc1eb0582)) (q (w 0x5d43a7465d93fa 0x158c519875a8db3 0x19763ac865d06ae 0x8611280210445) (w 0x9720b7c16f0fb5 0x10340c04751816a 0xb820c0c4090fba 0x10361ab82c5142e))) (q (q (w 0x103620681850e9d 0x19cc32e81db1275 0xd5c162855d00b6 0xfb636b814107da) (w 0x10341f689f301c5 0x29fc49d43ed8282 0x1b5e2ae8205081b 0x1adc36b86d905c1)) (q (w 0x1a6c3ac82970522 0xfb61ab82c507da 0x290c24e81cf12dd 0x1a6e2bc857b0ace) (w 0x265a1f6c3ed0eb5 0x13843ac46b788d6 0xd5e279835707da 0xd5e1ab865d0ead)))) (q (q (q (w 0xfb62ae88551575 0x138615986bf0561 0xacc28a8be91479 0x2cc1db465d8ac6) (w 0x2a921dbc3c30852 0x1bbc37d84298746 0x1a9a35fc6fd0de6 0x1a6434e86a50852)) (q (w 0x1e4c5ef87728853 0x15e42c08a8c8db3 0x1f1e23189d88e9f 0x215617081d316e9) (w 0x120c3ee84810689 0x17c65de85f0932f 0x160c245838302b1 0x5d424680270707))) (q (q (w 0x9e27584730f72 0x1ee401383e50705 0x9e2398175091a 0xe1c1c483351351) (w 0xe1e1a9839e8707 0x98a1f2c5630d35 0x18845a342638aae 0x1a6e06787fa8c43)) (q (w 0xd542aa856b1011 0x6dc00c435585fa 0x159c4b94019805a 0x6c07b80368ff7) (w 0x13041c481cf012a 0x131418b848d068a 0x13ac23285330816 0x2562fe88748037)))))))))) (q (q (q (q (q (w 0x1bf207bc34d07ad 0x268218bc6a711de 0xd1637e86a7014a 0x15242bc85710ee9) (w 0xb4c3ba43898ee6 0x170c10b43898712 0x130629c8a0e87af 0x20261ed87eb1585)) (q (w 0x15d227fc4ff15ad 0xfc02e48ef8572 0xd7a01fc09d013e 0xd7e00581190f42) (w 0x27ea3d0c0ab1335 0x266e17081d304da 0x1b3a4b8c53f12e1 0x212442a46cf8a7e))) (q (q (w 0x42416582b502d2 0x27060328b888597 0x120c52289c505c1 0x2c45ad49c58892) (w 0xdf6023837c93cf 0x1ad21bcc06f06f1 0x7044d049f380ca 0x19431e41c181a6)) (q (w 0x17be2f7876c93fb 0x1d2a4f1c06513c5 0x28163368649125a 0x2552507c43f0ae9) (w 0x4e624a813902f6 0x5ee04c820903fd 0x7fe2f082f313a9 0x255609082f31325)))) (q (q (q (w 0x285621f844d06c1 0x11344bdc55d12f5 0xd961b2897e942f 0x19020ffc46503fd) (w 0x25a513c6a30d8e 0x1dca02ac00300aa 0x2b040204a3d851a 0x290e2c1857d157e)) (q (w 0x1c6434686510d55 0x293e06781489493 0x50431e868f13e5 0x29764ba86b494af) (w 0x2cca52fc2cf1299 0x21245664a639616 0x1945274a77839e 0x19bc314864b0cfa))) (q (q (w 0x5d452e86988c53 0xa1458a8a9e949f 0x1dcc3c981850512 0x2a262f784f894bb) (w 0x1cfa546c28d14b9 0x1e62527c15f149e 0x1b62548c05710b6 0x19443b3868b0ab6)) (q (w 0x19ac2c88165163a 0x2a4403288f10b82 0x1c5c3be86470e6a 0x1e4c4f2877300ae) (w 0x5f41428bd68db3 0x2a4e4038a9e9523 0x72c5104aad850a 0x91c048808f0956))))) (q (q (q (q (w 0x124c15182a504c2 0x9860d484aa8397 0x124c277822b0446 0x1b742c34a218f1e) (w 0x2422c3c1650b32 0x2be42c346dd805e 0x78454f825f0dba 0x72c0ed81e91442)) (q (w 0x16bc3e986070b36 0x1b143d585ab0b5a 0x20443c781030e66 0xe2a0e5c16509de) (w 0x183426a83471346 0x7862d686070b56 0x7840ed82610451 0x124c27785ad0c0e))) (q (q (w 0xa141e2857683c3 0x21dc3ee8b811022 0x2edc49480c90eb2 0x1a2c0e5805f03c2) (w 0x1e3c478866b02ca 0x1c5c3be86470e6a 0x6f43c287670f16 0x204454889e5093a)) (q (w 0x1b6427788290ee6 0x41c45241bd8f26 0x2044432857708fe 0x1f6c14289e51052) (w 0xc6403c41078bc2 0x1f7443286c3004e 0x15c4174847f087e 0x17842bd84eb0fbe)))) (q (q (w 0x1cd45568a9f020e 0x5d4142877d1702 0x1dcc4f281bd0d52 0x33c1d640798f26) (w 0x22941d181750d52 0x112421f81210ece 0x1cd4478866b086a 0x15d43be87930ee6)) (q (w 0x150c2bf8579175e 0x59c3c78ba70e2e 0x1df439a88f10cd6 0x1e4c29e8a910d16) (w 0xcf8ee6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207996898847144967019859886086),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,44131105699797611298676765),(12,8539149479943677134524627072172039),(13,9187519003930297753801),(14,13355909257),(16,71939572589096243238879400),(17,8560262142083443318919),(19,8818557091512426160270),(20,128106460790951),(25,7969898747490334834833),(26,7822338328240803946633),(30,126033247002113479417102347),(31,515044718053547161499015979144),(32,1094496220117393614),(33,68009678195595015816872070),(34,40878426374307181613985437156732633282),(36,75263934269716972233416865),(39,1338767791695608632886698029719558),(42,435807186068978857755702050955),(43,1425454),(45,14362001441),(49,1504258905692315655),(60,614092616614741632160980336784),(61,8781582520977380950155),(64,8781582520977380917383),(66,71939277553791499863572624),(74,15827824379233561034778),(75,435805674616520401644369838214),(77,1117005966949605391),(81,127242468005662085500534803),(82,133055806062625),(83,4564091871487704361947860422541448),(94,3122224121145878992447018482683466069817081873),(95,46524764892704011400541212780789899274),(96,1612351895698726950),(98,995394484165582994),(103,5030649191188042030432150246236177),(106,619038935351226215125556199578),(108,334876068980028794133103298337750535176386),(109,564568062428469943695556468751),(111,1126035163149394115),(112,16913260759),(113,963870386419859479),(114,34759864332735813171732502),(116,963870386419859607),(118,75566645434563581043130572),(122,4665414777546453007189362027651104),(123,36889302157575168439673209163392671823),(124,4239521313466557384883049461858440),(130,37389040591422954177981804497723392145),(133,66499000599473590939918476),(134,1126035162746593495),(135,75566165634549187070910621),(143,981886983952629915),(144,8412728724089973891266),(149,386576056282925219763169146799176911298566),(150,1126026915335561391),(152,927840490828922958),(154,31131869222130632009891854),(155,75264709105044356052197576),(156,616563056637872153013479776401),(157,129207784399023),(158,9224480055966859477174),(181,255042247670868609510165127182),(183,76472970819346635487961241),(185,23878314290927109606203414),(189,4746598883509989897574609851596936),(192,76472970819354881825120401),(198,194621209395299),(199,1026919682631073959),(200,873792345753075846),(201,873796743799586950),(202,124804368777350),(203,1819482839713120290),(204,873793445264703622),(211,107214464712872),(214,255035597287485055050755227658),(221,27808651491857247890653213),(223,74357719596934550540116103),(224,26297162157928485549760526),(225,819750800968704134),(226,529900603209179365515033051150),(227,39549198338896395907497043047157465222),(239,264939117601768096700259516422),(252,1126029111271481483),(253,569517102317950776764293971982),(254,67102245961128243788775583),(255,76473745596118426648592544),(256,1053944578930204810),(266,166037463359530),(292,139100771770528),(293,450657932477955236980905410574),(296,34759975017706603567005721),(297,4908912641186907637110631202816022),(298,9187550530774809043116),(299,76473487157030168680571050),(300,1013431976446206097),(301,1089973376620331187),(302,1089971177462849682),(305,1139544312361312478),(309,1139547609889472693),(311,133606435250398),(312,5132063721132041249219137427275970),(315,1396179110363324454),(320,1126036812014010583),(321,8634058098081557733406),(339,9335174031210683580598),(343,1126002722589614234),(347,39050595893327641797082851960861999260),(355,76472970810329540158881946),(357,9335178526560751968413),(371,188022327369750),(372,15705358563),(377,75264044999737504878420162),(386,76473634983210179100418262),(392,284753715160549037883389132806),(395,4908793782014780249806556933390362),(398,86445058993852977741291542),(401,609138438827357851027225297031),(402,71939609662745419994882183),(403,1035945575865450695),(404,963883583378350214),(405,4990042280206309504228332823298182),(406,4827783005190447967763901791666370),(412,60755865032504556324528270),(416,136355079987368),(417,4564091869069705184797558127599756),(418,708174850674498313035660845070),(426,621521164430374949554667200668),(427,14362787926),(428,1126029114627285199),(430,981897982156300426),(431,619040749994478363563965923475),(432,1053962173263995018),(434,9224462037171243163818),(437,747735733181356854138387128334),(438,75566497788542398319812755),(441,5132058769371515145792767053668553),(444,12322780866295170981919),(445,72241619756727340539437259),(446,119860794843279),(449,589328375662908828270603133070),(450,341682380973000370338112190130754772549766),(451,2170443158975077753021616061956102),(452,16577724589),(455,8412670175645416308881),(457,3547423),(459,616563056637872164008596078737),(463,225331384349017657608356577286),(464,75264709082526907604025542),(466,8412728726838417309849),(470,27808651527885493341773846),(474,41377130281449111746390438578101010632),(475,121510397894811),(476,344407298607780551678321841353069277331660),(477,1089990970819895442),(480,9335092954871176323247),(485,68010268667061703579771020),(491,238047421874190),(495,264946977058585746925802479642),(498,75868655510506361046089902),(499,4990042282019919617101007930589378),(502,1139547061408465083),(504,4990071994394288116160393831997590),(507,10551947467966604615705),(509,76473782579658223971991704),(514,6715326474797279764510),(516,68917073752787108832157841),(518,76473782584161823935086762),(521,16913473708),(523,7505387856700126030734667175772187),(529,76473782521130672752828589),(530,9335056924423077978290),(532,7018312956572696246439134701535258),(533,619036820284448719183235235996),(535,9335052420824926757018),(537,136904499888263),(545,9335079443522806939842),(549,76473745663674068514472104),(551,5801338646820774734521412318781472),(553,136904231518380),(554,9335178537559559733465),(555,9335174030657706180778),(557,4990022473165680938130738888556696),(558,8966117539351138853014),(586,8412728729037172129949),(588,70730683838633239379574991),(589,16577749207),(590,16242262243),(595,136355079987377),(599,108202661326189092844003375),(602,1071982067922100396),(603,3948013102774603866126),(604,616563056637867657661196656834),(607,626473225785751020557198131346),(608,8966189605742343676070),(612,12765561280206010277917),(613,128108541313192),(614,136355079848104),(619,3948017612972844769294),(624,75566497648920365718945964),(625,9224430507025579237546),(639,1139546511720079547),(641,12765561280206010277919),(642,70428231027305396173332623),(643,76473782584191510749036719),(648,9076892583234197168306),(649,75566866831521262777811099),(652,42041866003513681802909202410590601360),(655,10551893412126692392977),(660,9224489064268779978932),(661,1117027414004367540),(662,5111783788617652232596250208960712),(663,86447346507248549999345755),(672,5801338663746843266007961497813024),(678,284754017687187866719820660761),(708,71939720181062681064751242),(709,1139547611231649953),(710,529900602323420393603804086286),(711,2914918847612801204241),(712,3514655),(713,3547451),(714,128451098641342737766514699),(715,126033542186047456325828627),(716,1747425245675192354),(717,3481873),(718,3514641),(719,3416349),(720,3449113),(722,3514649),(723,3187043),(724,1824004033674281026),(728,12550766745),(729,1360143716006092842),(730,810742502202261534),(731,1035908187906162790),(732,68917073748282960456048834),(735,3481903),(737,3547439),(739,2698703255055190012539762995900508433216258080),(742,3547447),(743,3947873480190233624590),(747,16242229475),(748,9076798002144061571207),(749,16040878255),(750,1089951383434608754),(751,702641815480746012),(754,2744631),(755,9076843046387410657446),(756,3514703),(758,2842967),(759,1053968771675218019),(760,1544791302876028942),(761,3514711),(763,2842911),(766,3514715),(768,91282828532856873839616038),(769,1053941280395296874),(770,16712130787),(771,3449191),(772,3481959),(773,34760565381073707878506575),(774,3416427),(775,74960337611629524054900880),(776,626473226892803381103231918235),(777,136355885326525),(778,3416435),(779,3449203),(783,1139548161390223548),(784,626473226708304410220338454698),(785,139100771680409),(786,27808651491857247890653210),(788,5801299032739517827561731825860636),(789,711654513233231905),(790,609135416402128351665124376726),(791,4990044757899813720417521292624006),(796,9224444000231268671661),(807,810742502202212376),(808,10551803340134145040398),(814,4990074469669866852098633891274930),(824,12322906983029065572431),(825,1734183111707314012174),(839,1008893188151312417),(840,1071952929722867854),(845,26297162157915291007524878),(854,1126035163082170578),(855,819754099772031030),(856,837768498281513018),(857,12483715223),(858,1734165097308804530190),(859,75566792940958327749861581),(860,981883686357368922),(861,123157383315624),(862,1026919683100868776),(863,7018312956572696246452328841265178),(865,75566829879486317652721811),(867,1734183111707314012177),(869,138550546104488),(870,1139548159779446972),(871,1040450275608486038),(872,1094503917571219669),(873,71939277553795349765021835),(874,9224371956933029609619),(875,76473745415953549154984109),(880,123709823770769),(882,11611119761),(883,133052450938994),(888,16241598578),(900,9224444022772263690413),(910,188030850195478),(915,8781523974182225010827),(925,15101321294),(928,1121529360203219058),(934,8043744286519219970071),(935,9335165014114750251155),(936,1089987120515678387),(937,1089994819446169714),(938,76473745582605979371405472),(949,4300390825198883615787042833875091),(970,1026942225639678146),(971,8781650092016033931406),(972,1360112928807968785),(973,139105000128693),(974,2941231),(975,75263934301257564868436168),(976,1126003273486229651),(977,1026940026280878283),(978,71032620132114319019442344),(979,23878461864879699215491094),(980,137454927306947),(982,1360145915297783822),(983,8965991420966902775942),(984,9076798001593903030422),(985,1071953480082833547),(986,102266796662930),(987,1139548161054187691),(988,123705729663118),(989,619038936716433916809383772314),(990,626473226154857061359633514649),(991,76473782584193713530618034),(992,27808651527870649867649038),(993,9076870067985376002222),(994,1126030764230295767),(995,1139544312361263319),(996,3481935),(997,1876121),(998,355825055646957582),(999,3449143),(1000,2842939),(1001,3416379),(1002,2580767),(1003,138548264124550),(1004,67103463536317898333356191),(1005,76472970819346635487969433),(1006,9335079445721964413122),(1007,139104999932077),(1008,1094495120471548102),(1009,76472970819353232557736090),(1010,233649375330318),(1011,1008893737302605870),(1012,1126021967399051459),(1013,2810167),(1014,157783609884694),(1015,139105000005852),(1016,3449175),(1017,557140121215802970188746547342),(1018,26599578080260235488083990),(1019,31131869208611586052374542),(1020,10588949044705714552854),(1021,1121525515335483579),(1022,8539466439748039542110470267093014),(1023,2810191),(1024,1508754259519782934),(1025,8486340030308973068315),(1026,96218878574749),(1027,139099966382240),(1028,34759864332729216101965846),(1029,8781582520977380950175),(1030,1135026963334258715),(1031,139105000005820),(1033,26296313540144351720759325),(1034,1139548157229023386),(1035,5071154588063832872629420101435538),(1036,9335124487215729164461),(1037,8191142586083341156491),(1038,1108007568553828502),(1039,34759827313132030967144477),(1040,4243021385370123321366),(1041,18136064257745605194104854),(1042,1139547611231699122),(1043,133606435250346),(1044,1139545961628680411),(1045,1126035162276831439),(1046,3416411),(1047,1139547611231748312),(1048,139104597303516),(1049,2914900833214291689489),(1050,1040428282691272873),(1051,1076488417939357864),(1052,8929260079443331440723),(1053,136351657074840),(1054,9224380946537346449466),(1055,1418697111117643826),(1056,284754017687187866719820660758),(1057,41377211416037469320923458104017076246),(1058,1126003273485410347),(1059,135797337276502),(1060,137451504312474),(1061,2029367053930761338894),(1062,16624574905800796888285198),(1063,163425918870881067947998134278),(1064,163423802844818827630396653574),(1065,203963098349590),(1066,1026924081214480544),(1067,136905774481494),(1068,16576823382),(1069,1117021362932006955),(1070,1139548159443116093),(1071,2213875031463086571546),(1072,8929151952371149299727),(1073,225331384312115152915699851293),(1074,1117027414004408500),(1075,2029313002488157388822),(1076,11585073225236054728730),(1077,9003105614084372316335),(1078,123705729695894),(1079,1126003273486385299),(1080,1139548161054572731),(1081,10551947455322220896270),(1082,12765664862997775466522),(1084,8412728729038447247554),(1085,9335169523209788121261),(1086,225330477507074490447171829766),(1087,936862535503962271),(1088,74357129233564152391491731),(1089,8412728726839155589314),(1090,16980369589),(1091,9187505493132019597506),(1092,8412710709141372993730),(1093,1103514961828012178),(1094,9187586568371545243848),(1095,75566534695548494802010251),(1096,113812541137055),(1097,1139548161390117081),(1098,12148146336),(1099,99517480566928),(1100,5071211540862902251870775701504168),(1101,8154442781860312883387),(1102,9150431837357522288792),(1103,76171514222288910174322900),(1104,3858174575320573175026231090745391117251067910),(1105,1013431976446238880),(1107,616567287767542334172327215302),(1108,626469901608830602032426057922),(1109,123705729638542),(1110,1126002722791047322),(1111,1076463126889971866),(1112,1013431976714641568),(1113,111829881547431942942285874),(1114,981886983818403975),(1115,1139544861244612796),(1116,1094505566234435767),(1117,1121531563521802409),(1118,6715398548333900587023),(1119,76170628670473784838586524),(1120,10551929440373620023313),(1121,264946977058585753522872246294),(1122,1013431976714674321),(1123,86441553675596823252877329),(1124,1292566082363932698),(1125,75264709082526907604025494),(1126,264946674384197307520698728462),(1127,2029367045683685801998),(1128,23879015370781403396653070),(1129,10551947470165694996502),(1130,104576031414278396255133725),(1131,8486322008206566809616),(1132,1126034609567867050),(1133,10551803339584254976022),(1134,623997044508990752148858577112),(1135,54408192786752015330115617),(1136,139104597467356),(1137,8486484144393913065499),(1138,9335174031760976265426),(1139,188569935560726),(1140,3209981194294905790490),(1141,34758794277436860271902742),(1142,284753715345052483775252078606),(1143,139104999931965),(1144,9335079445721024839833),(1145,8781650092566125297799),(1146,4990042282019735149658621567631554),(1147,995415378242396298),(1148,10551929453568162258970),(1149,9224444022773874245707),(1150,609138438975003871660595593416),(1151,139104933011676),(1152,94904624852840169098043423),(1153,1121530463943196888),(1154,128108541313191),(1155,12765561280205473407007),(1156,123709555318943),(1157,264946977058585738679398121486),(1158,1396163716932059167),(1159,9335178534809304006837),(1160,139104530211029),(1161,9335065933273680707744),(1162,76473561196233334439125186),(1163,69823804979453883109982342),(1164,1040450275608510671),(1165,4848045606543512018621520267100306),(1166,2821368255312037238717386495257093452586410188),(1167,827018303150502124510780768335),(1168,2914900833214291722257),(1169,589330189051624734467613622470),(1170,75264745809362625142096042),(1171,1134993977986187297),(1172,10551947485558790660121),(1173,986406526565638286),(1174,2914918847062709837841),(1175,16980345019),(1176,2914900832664401690641),(1177,1139548160987201717),(1178,138553566372055),(1179,1292583676697788442),(1180,135255702593743),(1181,9224462011331243327658),(1182,619044377546731985943639015570),(1183,609136020754357694537386868879),(1184,1126035162545266895),(1185,4990074470878829569701709027106950),(1186,3039579),(1187,8486430102296889712670),(1188,1008927827197239452),(1189,2353044268041280957057245622231069),(1190,1139548161389854901),(1191,11585073224686030372890),(1192,133606435250378),(1193,26297051477451398841573393),(1194,5132066198220861172153579103445186),(1195,1121518367503048790),(1196,9076870067985174831270),(1197,139100771664026),(1198,75566977521002251280015530),(1199,170436315242518),(1200,9335174025162698457301),(1201,5071067922891243391419934925611090),(1202,340322580692757486922289767791000758681760),(1203,619040748739955635969806680235),(1204,74357867130350348141207753),(1205,73148535482366097423524041),(1206,31133049944347491539558417),(1207,609138438975003871658447847592),(1208,1139539913844965591),(1209,1126036811812757726),(1210,927828394320977935),(1211,4990062092083231716645248905625794),(1212,1094498968963571890),(1213,139102986395821),(1214,75566792796825545340256426),(1215,1126032963521822890),(1216,9298280544713001541833),(1217,609139647642510516965189779654),(1218,616567287878222798614584524998),(1219,8781677098768713244814),(1220,238047958712342),(1221,9224430486133851701421),(1222,10551785325185745502233),(1223,1094478076094898330),(1224,1044962122311327951),(1225,9335174032859615396053),(1226,8781582533071002132619),(1227,5132024102819174781977622345949320),(1228,76473561128674390548431036),(1229,9039994570593140998258),(1230,74357867112334850120081609),(1231,86446239720617418101612566),(1232,10551929453568162258958),(1233,196825936879714),(1234,819750800968704143),(1235,609138438938087850119729102982),(1236,1026942225639629000),(1237,71939683485758758525157544),(1238,123707676033181),(1239,75567051312482144940105938),(1240,1053965470589640747),(1241,851282596369686674),(1242,103365905473693),(1243,614088083290564102879995879590),(1244,27808651491856696255627278),(1245,7018293137742753272594700620652575),(1246,76473782552656969723486423),(1247,12618090910408166268950),(1248,1734183111707314044945),(1249,1562796904956870678),(1250,5132014198392018506226466641264812),(1251,19949452987168099316097063),(1252,5071218968200906540776716456509634),(1253,1008892080652804121),(1254,1040455773166624934),(1255,284754017687187866719820685337),(1256,128657693171867),(1257,76473745596118427588305090),(1258,626472923923402159352547131552),(1259,75566645434563581110247594),(1260,1139544312361238743),(1261,1139545961427353775),(1262,111829918476942290041921591),(1263,1108014715849269435),(1264,2029367045683685826574),(1265,19276138641317083230605878671861587985),(1266,1139545961427353807),(1267,8043586647342552670351),(1268,9076870067985174356103),(1269,986391685037899935),(1270,963870386017198219),(1271,1035951071811723303),(1272,71281636314198069533374619278511317002),(1273,1734165097308804530193),(1274,138555176984791),(1275,5801279234161443803717103689916438),(1276,3209981194294905790478),(1277,1089970077414260850),(1278,1008885484522561551),(1279,55012618834602977764950150),(1280,190770569625614),(1281,71939498793112749145948328),(1282,76169927378906319505580058),(1283,619041957887140688030858600618),(1284,133055739748507),(1285,76473708725127935058952344),(1286,609138438938087858917432672390),(1287,1139548159779496124),(1288,137451504312490),(1289,130853629149353),(1290,9335106467319728660618),(1291,1139534414541709485),(1292,626470808081834385219975282890),(1293,139104597434556),(1294,1139539913509036205),(1295,579423040631523598846200635534),(1297,1504261105521385542),(1298,1504261105521385486),(1299,569500175954271390537682780182),(1300,9076888082933775646886),(1301,75566792796825545340043410),(1302,36890255539784608810526375036708798598),(1303,75566054927062595481624715),(1304,623989790068521253647527706780),(1305,1139548161390305468),(1306,56826413423925238221193367),(1307,435806883542358030672054009992),(1308,139104999669941),(1309,878300895263449260),(1310,1835191),(1311,16980074677),(1312,4990022473165680938130737479221394),(1313,133605629862103),(1314,8412728724089973784721),(1315,76473782489597777504911548),(1316,86447494099215538184257550),(1317,71939720181063231424790694),(1318,1071985366658310313),(1319,62265620210306367422251030),(1320,139104932552885),(1321,139104932823221),(1322,2810159),(1323,67705454357161828902232086),(1324,12765628834750780792858),(1325,355825055646957585),(1326,16644497553),(1327,139105000169653),(1328,3800421135786149535758),(1329,5050929125818863023243814822477969),(1330,1126026915335495863),(1331,1013431976446263455),(1332,1112512817515856031),(1333,136355079921832),(1334,128108541386920),(1335,117112015798416),(1336,1135035755065368651),(1337,136900741677086),(1338,1139544861244563644),(1339,75566276283479634769928346),(1340,589330189051624733917454647434),(1341,9224493566767822160050),(1342,136904902541418),(1343,139104933011644),(1344,1126033513009365167),(1345,619038936716429399463579328666),(1346,564568668182809485254904529056),(1347,4624946526731039330177480918401192),(1348,111834272426530762113572914),(1349,837756402579759239),(1350,1499281),(1351,1135033563759697991),(1352,76473708765680675019219101),(1353,9335169492972412928160),(1354,1108019114969620639),(1355,3948013102772724670481),(1356,75566645434563578895384748),(1357,8966176092741350858926),(1358,56826586133326016416737911357667622918),(1359,136351522848936),(1360,124806650757288),(1361,74357941011908833029275826),(1362,12765628834200420999194),(1363,9224385467731911721114),(1364,139103322202299),(1365,1094478076094898346),(1366,9335169494621680369824),(1367,1126035161874030767),(1368,8670843516337842946223),(1370,1126032963521560651),(1371,139104597016763),(1372,16980566197),(1373,9335169527058145960116),(1374,86441406101644783734988825),(1377,1396179110363324438),(1379,16711966892),(1381,9224218816400804126867),(1382,1026919682631098536),(1383,981870484633411611),(1384,86446239585456102966550542),(1385,139100771729578),(1386,1008926177123721291),(1387,16980541627),(1388,4990037330259762480084607338872967),(1389,67706560905102721579999246),(1391,963853886832238615),(1392,8633913996085943459883),(1393,711654509138894875),(1395,7896044219949998620695),(1396,963870386016215063),(1397,100953939941889617061920782),(1399,32342123247850964247633937),(1400,810742502202146832),(1401,1035926881885814886),(1402,31131869208611586052374545),(1403,4665414770292676692496626244509728),(1405,1117019163639275559),(1406,1094495120404390089),(1407,1396163716931960863),(1408,10551803352778528759833),(1409,103365905473681),(1410,9335160520411197169845),(1412,1008919569383022607),(1413,136905708314840),(1414,138005421269208),(1415,103365838373009),(1417,9150688561780017922200),(1418,139099832058001),(1419,1504258906229694478),(1420,1126033513009389775),(1421,10551749296938616569873),(1423,123705729695886),(1426,12766061180315008196639),(1427,69823805015486530030190735),(1428,616563056637872157412197679264),(1430,616563056637867653262143127709),(1432,626472923923402159351607328913),(1434,797232252337733780),(1435,1013430876397371481),(1436,564568668182832007651624870082),(1437,9224385467731911786650),(1438,1139547611231649980),(1439,616563056637872157411526312093),(1440,15827572157859460522009),(1442,14206428078128464511811598),(1443,139104597401773),(1446,139103590383803),(1447,139103187992764),(1448,136904567415000),(1450,4990062092083231716626004968849575),(1451,75566497648920365450494099),(1454,74357719596934551815241902),(1455,1108016365787996355),(1456,981871590655615111),(1457,2914887322415409610766),(1458,284758551601710761349782781978),(1459,73148240181321486027882666),(1460,7017998476881165118530817162952710),(1461,810742502202245148),(1462,111829881506892948957519927),(1463,75566940623010503427834038),(1464,9224322399742794809491),(1465,34760233245086644238106650),(1467,13208386729563971313711),(1468,1835161),(1469,9335079424828491792552),(1470,5801348568476083368658189708288032),(1471,139103456174248),(1472,139104865460392),(1475,233649375363086),(1476,1734183111707314044942),(1477,139104530202812),(1478,139104530202811),(1479,99517682008208),(1480,1126030764497526827),(1481,102815948341393),(1482,103365704147089),(1483,1139539913844965559),(1484,139099832049809),(1486,8043708236831480209423),(1490,1135035761440448555),(1494,1139547610694869214),(1495,1139547061408850093),(1496,1121525515335483611),(1498,8043618117555973234715),(1500,1053939631262097546),(1504,5030594721826571809189574948880528),(1505,619043168325764470534365855882),(1506,102815948333201),(1507,1134992874111721499),(1508,8043492068451037167649),(1509,981871590654828571),(1510,10551947454772330766350),(1511,708174850526816272957429399599),(1513,8928926776787827171359),(1514,564568668182777957857818312857),(1515,626472622208456089757241573533),(1519,139104999973021),(1522,9335110971467836547242),(1523,846824135369716858559388114966),(1525,46527137964338199588829941206769344522),(1528,1071978771065200835),(1529,1108007568621101251),(1530,9335169527060629250265),(1531,623997044508990739502998323344),(1532,5829873719072537124887),(1533,54408008319311270918627343),(1534,344406633993767803939913973895638827016386),(1537,104581381609640746623402010),(1542,75264044999740253590274205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1640671,get4 s1640671 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1640671 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191c0678285153d 0x1d243c980791702 0x1e61468289151a 0x191a067c6510c51) (w 0x33c573410780ca 0x3f44e040cf8292 0x72e57786a6837b 0x1cec51e41e18f12)) (q (w 0x18e425a407980f2 0x13bc2ae877d0e6a 0x1e414687490f26 0xb1445c8aba8453) (w 0x1b0c21f811c84bf 0x7c41f68575131e 0xe8c34d42618aba 0x19ac3c7875900ca))) (q (q (w 0x1aa43f983090c8e 0x1d6218cc0fb02ea 0x191c345878f13c6 0x279c18c88710a2e) (w 0x57c3c9855d0ece 0x8dc0ba86a902fa 0x2fd41bd842c8633 0x18443168319087e)) (q (w 0x2b4c555895b04fe 0x15c0be817504c2 0x285c14582c5169a 0x1574532887b05d2) (w 0xa2454f825f0afe 0x9243c98a5d050a 0x1cec03c87490f26 0x1e61468229147a)))) (q (q (q (w 0x95a114c4450d6d 0x26f44b242498342 0x21c212bc4890792 0x146c472425f8aba) (w 0x9fe277880a84c3 0x130200dc3910035 0x58455e431989ca 0xf1627786d286f7)) (q (w 0x1c9a1e4c57d0845 0x11b43ec4423801e 0xb2e2ae82ca885b 0x8a2222c4611225) (w 0x127c18242298ab6 0xc0e1818914860b 0x258225ac2fd0f3d 0x14dc49244c1880e))) (q (q (w 0x1560cd80548a6f 0xcb229ecbf311e9 0x2d7c4bb432d97e2 0x161e58588dc8a87) (w 0x27da2f0c80f148d 0x11bc31746118282 0x12fe2ae84be8c53 0xf9a316c5831235)) (q (w 0x5944b643e785fa 0x1a6e2ae8a108c5f 0xd5235bc4631509 0x15a41af43558af2) (w 0x1b0e00989ba86bf 0x1b5a07cc33f01f1 0x2fcc02246d38416 0x1976288865c808b))))) (q (q (q (q (w 0x14b236bc17d17ad 0x156c1dc452d9616 0x3665f980d88773 0x1462164c2c91575) (w 0x59c05e451988c2 0x171e31585c6817b 0xc0a209c4130f25 0x15941ac42f785ee)) (q (w 0xd6629f86288607 0x141a17cc2f907cd 0x11841dc43e78aba 0x36623180d88773) (w 0xf72164c1a10591 0x19c0e046298612 0x118454041c1861a 0x1b7629887be8db3))) (q (q (w 0x144c1db84ff0a1d 0x97e16282b304be 0x2152208c2fb0821 0x12220bbc28f02ee) (w 0x10fc3c944ff82fa 0x5f452445138ee6 0x1a2c07e87168e4f 0xa245c085748efb)) (q (w 0x144e3c9855b0a26 0x1aa23cfc289153d 0x16a23d5c77302ea 0x1d8a2d4c439086e) (w 0x18bc3ac47bf8f5a 0x25442ba87850082 0xd1c0c1866b06e2 0x156407f815f0b1e)))) (q (q (q (w 0x1d9c03c8a970f16 0x1eac0c286470a26 0x1e4c3b9817d0d16 0x8fc2cb47d985b6) (w 0x16a443e81970196 0xc445b484370252 0x5c018802f00a2 0x1f643c78091011e)) (q (w 0x1ccc03c858f1262 0x191c0c1866b0d8a 0x16ac41680ff030a 0x1a2c43985af0b36) (w 0x144c3b3877302fa 0x243a00bc15f0f56 0x19c323402f859e 0x1e40c287ab002e))) (q (q (w 0xa2454940178ee6 0x1e4c034828500ae 0x5c03c8a5d0c8e 0x2bc403385b48063) (w 0x4a6500841c80a3 0x65e1628b4d16f5 0x21545558abb0f25 0x5c14281a30582)) (q (w 0x18ec0b1867e847f 0xa1411f879e8623 0x10de2958570847f 0x14ae3ef82d30892) (w 0x1df42c781630d15 0x191c354878b069a 0x8fc2898a5d0ece 0x165e03c877308ce)))))) (q (q (q (q (q (w 0x16a62c78b911711 0x16a4399cacf1769 0x165c11f803102c6 0x15f403c85830a26) (w 0x1e7e0ed88fa8b2f 0x119c35485970d15 0x165e52e86470ee6 0x15c1448aad0f25)) (q (w 0x2f7a2cbc0170b2e 0x165c3c987ab8afa 0x1f7c54f45978ee6 0x2a44170855703a6) (w 0xa143b982d508a2 0x1f6600b85970f26 0x86420d81b5073d 0x17ac2f185c3105a))) (q (q (w 0xcbc3628759162e 0x4a45e0834f0692 0x1e142ba84350082 0x1e2c5cb8559175e) (w 0x201c1458057096e 0x4041448a9f05a6 0xa143ec87170d16 0x165c52e87670f26)) (q (w 0x144c00b8031047e 0xa3403c83710ee6 0x2a3c4008b16802f 0x19243ad878700d2) (w 0x158436c403186e2 0x6d61158a3a80f3 0x1ea11fc3a3126d 0x272c330407b89de)))) (q (q (q (w 0x197c06686f2850b 0xa2e0818aa48513 0xa3656788c915a1 0x21521a4c0cd10cd) (w 0x68c2be88ad0582 0x165e53887688a27 0x205a36cca4311fd 0x36c4f047598afa)) (q (w 0x36e39f86f50cc2 0x1d7439f83df0edd 0x5ce066817287bf 0x1dca3adcb090d3d) (w 0x38623180e10db2 0x1b6613e87eb07b9 0x1f6637c80d30d45 0x4da3f5c01706ad))) (q (q (w 0x87415a4137878e 0xe6409c43c78af6 0x2b8c4204139967e 0x1a5c3ee86aa8fe7) (w 0x14d408648018d42 0x204629885849017 0x177a40bc5f71251 0x3c0098697002a)) (q (w 0x58c34140158012 0x543ed86a10c7e 0x1f2c33145df8c56 0x1144350868302c2) (w 0x69c2c181808c7f 0x201c11782951406 0x172350cb0f059e 0x75c04e809f00e6))))) (q (q (q (q (w 0x1a8432c864f148a 0x2c3c1178807059e 0x584226844908a2 0xa5c345405d8c7e) (w 0x2c3c40382cf16d6 0x1aa202ec45100ba 0x174403807394e6 0x2bc40b18b6a80bb)) (q (w 0xa5404ec28f0b6a 0x114402e862b100e 0x27604e862a80bb 0x1adc4b485790a55) (w 0x10fc22684630082 0x27e0d187dd0342 0x18c43208a610c6d 0x1a2c0b186a88c6f))) (q (q (w 0x18de4ba80170c6e 0x27414c809f00b6 0x542ef8057052a 0x5602e84510c56) (w 0x2bca02dc06914c1 0xa5c170889505a6 0xd5455a812880bb 0x11443b0843511c6)) (q (w 0x1d8419e84b70f02 0x1d5421f87dd08fe 0x29fc12480690e22 0x201c16982050dbe) (w 0x7fc3a1805d002e 0x5d4233872913aa 0x273c4ab405d8eee 0x221437687050cb2)))) (q (q (q (w 0x17741438a510526 0x1c840d3867904c2 0x24177800f0026 0x114421f87dd05e2) (w 0xb642bb409d886a 0x754250809d0a9e 0x2a5c37d409d898a 0x1222143c6750c62)) (q (w 0x82c2ba857d05be 0x128608386a88527 0x177e38f846312ad 0xe6a31fc57d0c3d) (w 0x201c11889a709d6 0xb7c31f848d002e 0x1314183800905d6 0x113422481a30a66))) (q (q (w 0x82c53f849d0526 0xbd617a84ca8013 0x7941d6840516e5 0x38c12480f515c6) (w 0x60c0c2822b00ae 0xf4c102801702ea 0x289a202c15f0746 0x6143ec80f503ca)) (q (w 0x5c4b181750306 0x15c28b815f0746 0x248c2bd84ef0ae2 0x123420284930e86) (w 0x10d4102820b0e76 0xa4c21f844d08a2 0x8ac2278056880b 0x1232227c15f02ea))))))) (q (q (q (q (q (q (w 0x17fc1c9844f0c7e 0x10141a6860b0832 0x1f7419b8a6d08a2 0x66c21a800905ea) (w 0x82c53f81a30526 0x157415a44058746 0x113e07d81010e26 0x15c1c9824916f9)) (q (w 0x17fc0ba81850456 0x57c227841b002e 0x1014343863f091a 0x29b422882050746) (w 0x10fc1058a7f0012 0x1016149819b086a 0x18ec5e48af500ad 0x8ac14c86f30e9a))) (q (q (w 0xf4c34e80170462 0x113c2338a66889f 0x243b0819b14da 0x1016149843f080a) (w 0x5c08082490e29 0x19c2227c5fb083a 0x8141a6844f0f92 0x1a2421f8765086a)) (q (w 0x3d2227c29308a2 0xa6412486a715de 0x8c4322801702ea 0x29449184ef00ae) (w 0x113c39d8747091a 0x10fc3b2844d040a 0x29fc3c187890526 0xcdc53684050416)))) (q (q (q (w 0x66c00482f50fba 0x1d5a202c1a30526 0x1faa227c8591306 0x1f7419b8405130a) (w 0x68c0cd800905ea 0x10fc1058a7f0892 0xe8c4a540098526 0x1cf4383867b0dde)) (q (w 0x242ac861e85eb 0xe4c5e740098416 0x10742ff81750462 0x10163b286890202) (w 0xd1c1a6897f0f11 0x6cc11886008c17 0x180411580568c03 0x182c20e85ff0b86))) (q (q (w 0x170e080820506e2 0xd1c0ba897f03c1 0x1b8c11884050c8a 0x11940ff80a50456) (w 0x1d9421a82050e8e 0x1cc43ee8355087e 0xa4c00484510346 0x1bf20f0c20b14fe)) (q (w 0x7842e18405802e 0x1a2421f8765086a 0x68c39887dd06aa 0x1e0c149800908a2) (w 0x9220f0c20b14fe 0x78438a85c3802e 0x7861058a7f040a 0x82c53f82050b85))))) (q (q (q (q (w 0x1b8c03481288c03 0x404118822b0c8a 0x1d1c30586010e2a 0x1f741aa81e10036) (w 0x68c39887650d12 0x10fc2288435040a 0x82c53f80090526 0x25bc2728aea83c3)) (q (w 0x13dc318849100d2 0x17e43e4861713ba 0x15c1d184c90bf6 0x16fc5d687be89ef) (w 0x9e434e85c908ce 0x90c0b380d11026 0x1bcc5ce863b0cbe 0x277227bc05709ee))) (q (q (w 0x19d4068824310a6 0x2c5a300c64b0cfe 0x277437c863100d2 0x17ec2fc87c90c2e) (w 0x29822fdc3a30992 0x17ec3b086f3173a 0x273c32c45fb86e2 0x17ea305c7210dda)) (q (w 0x182c0ff82f509ee 0x15c2aa85170c02 0x15242b844f7853a 0xb7c27b85fb8af2) (w 0x10d40d1819b0532 0x24149843f08a2 0x8ac11880170416 0x1bcc40f869c89ef)))) (q (q (q (w 0x1fcc1d686928c3f 0x1806300861f0746 0x155227bc4f703c1 0x19da30fc5710af2) (w 0x1394389463f8492 0x1a402d84d700ba 0x7fc2a482f50b0a 0x145c0d1846702ea)) (q (w 0x17637487050746 0x1a5407f80650f81 0x15c32a816700ba 0x8c411582990c66) (w 0x187c2b5843f086a 0x2431f83a30da6 0x814149845114fe 0x1c2a004c0170416))) (q (q (w 0x13dc00b80090492 0x82c53f820503c2 0x263f58293087e 0x1f7419982df0919) (w 0xf4c23185df114e 0x82c0d18a7f0012 0x26149843f0892 0x14ac2bc8bf317f9)) (q (w 0x123421f81a30342 0x2fcc3ed405d88c6 0x20ec02e80410a76 0x10fc0d1801705be) (w 0x17623180090526 0x7862bc853b086d 0x1d62105c57d0fbd 0xb1c06a42938f42)))))) (q (q (q (q (q (w 0x3fc57186771092 0x3560e9857d01f6 0xa4a023c04711ed 0x2b8c33b42938afa) (w 0x19e43ee42c781fe 0x1b0a17ac4510d06 0x1c143ee443789b2 0x2c5432344f78e1e)) (q (w 0x3bc06280328c7f 0x18fc0088af1000e 0x242c3014033802e 0x1e9409880510d72) (w 0xd1c384878a80a3 0xb844ba81291216 0xb4c02b873b0ece 0xcc0468051100e))) (q (q (w 0x119c2c1857d0532 0x10d4230846308ca 0xa54147847708a2 0x1c2a019c7dd08f6) (w 0x65a028cacf058e 0x31607d80510a26 0xcc0d18b51153d 0x11842338295018a)) (q (w 0xa3c23b847b08a2 0x16ac41684368067 0x1c6c37680ff11f2 0xbc417687210cf2) (w 0x11942c1857d0066 0xd5c228843508c2 0x2a7a019c463002e 0x10de14782950532)))) (q (q (q (w 0x144e32181630d0d 0x144c188834d0251 0x25d42b88529104e 0x1cec00a829910aa) (w 0x201c58a82d300ae 0xa5406284370346 0x1194233857d0066 0x11ec228843508c2)) (q (w 0xa643544015851e 0x5623380150067 0xb4c17080091139 0x14ba062c0170342) (w 0xd5c21a878f047e 0x69406a8291002e 0x11dc00a80c500e6 0x114423d889508c6))) (q (q (w 0x5841d640d588ce 0x1a2c33587170253 0x143c12f839d047f 0x10d42c0857d01aa) (w 0x54062807301c6 0x994233845108ee 0x118c23d829104da 0x11841488767002e)) (q (w 0x1ae414b876681ab 0x8cc01a803e8623 0x4ac1878376806b 0x1b14345866b00ce) (w 0x1fc43e486470e3a 0x16ac2d685af0b3e 0x1cec01a862b133e 0x15b444d80df058e))))) (q (q (q (q (w 0x72414b889d0572 0xd5c21a83051132 0x354188801701c6 0x54062847900e6) (w 0x1124226847b08ee 0x119c231846108a2 0x8fa01fc57d0b02 0x227444d878f0746)) (q (w 0x38c1ab8435052e 0x1cc06a8311002e 0x11ec23b8015018a 0x11842288449089a) (w 0x4ae01f846708c6 0x27ec35883a30251 0x4ac0cb864f16d6 0x1cc06a8311007e))) (q (q (w 0x5c1ab80e3018a 0x10d4230846308ce 0x5423b847b08a2 0xfe49b8144802b) (w 0x22ea039c4c50fb9 0xcc07140d58a36 0x10a424e85f90ffa 0x118434e83a308ca)) (q (w 0x1a9c12184630fd6 0x5c23386930d2a 0x82c14a87a48067 0x11842328129851e) (w 0x1e7c20f412b802a 0x1ff42e885f9054a 0x160c2be812b01c6 0x1fac1d1801708ce)))) (q (q (q (w 0xa82095c24308c6 0x2db430e859311de 0x15f4019812b0922 0x1fac230869d002a) (w 0x1a54353824308c6 0xce00b84670d26 0xe8c07188e707b9 0x118c3f584610d3a)) (q (w 0x119c34986950486 0x1a9c00b80150252 0x1a545718033128e 0x118c3f584610d3a) (w 0x22ca094c46708ca 0x1a743528429128a 0x1a8c094812b8d4e 0x119435382430066))) (q (q (w 0x5c34984630fd6 0x118434e869515c6 0x119c354403388ce 0x5401988310a36) (w 0x15f400a85748067 0x1c5c25b878a8253 0xc16037823f8ece 0xc6432386370b51)) (q (w 0x75402b806f060a 0x1fac1168233039a 0x19c58b41cd80a2 0x26da0eac7850c8e) (w 0x15f424b8a990372 0x2cdc3fa43058b06 0x7541868185148a 0x267c2d787c90f0a)))))))) (q (q (q (q (q (q (q (w 0x104401a41d580a2 0x57c3158a45091e 0x79441a80568623 0x1c5c3c582a303b6) (w 0x7542d583050fa6 0xa540718311133e 0xb4c44c873b039a 0x146c29081290572)) (q (w 0x1fac3f784650b06 0x1184019805108c6 0x5c2c0813d08ce 0x15bc2be8015005e) (w 0x2b0a017c57d002a 0x7362d681298f9e 0x1c5a0eac0170dfe 0xdec3454305852e))) (q (q (w 0x38c3f5829703aa 0x118c2338017052a 0xc4614b878e83ab 0xc4414b81d50cd5) (w 0xbc0198295060a 0x22cc4a2828a83ab 0x16dc12183058746 0x1ac435c8603141a)) (q (w 0x3400880070d5e 0x63c55081310f4a 0x1604147820b13f6 0x543f784650b06) (w 0x5c23187eb0afa 0x754230802f0066 0xc660e688da8417 0xc1433f837b8cbe)))) (q (q (q (w 0x38c3f584610066 0x1cec2318467002e 0xa2a182c2430416 0x1d84342898d0bee) (w 0xe7a145c6651072 0x10e41fa806b00da 0x230c3fa88d110c6 0x1b043448bd3069a)) (q (w 0xc3418286690eca 0xbc230803300a2 0x119c00b80e30fd6 0x1ae105873b08c6) (w 0xde4121834d0ec9 0x16bc3e987c9054a 0x1bc0f2814b0b56 0xc184858900ae))) (q (q (w 0xa2c5938a0d0986 0x11942c1858100d6 0x118401980510fd6 0x118c233801701c6) (w 0xbc24e820b0e76 0xf7418687808007 0xe8c2d687f10ffa 0x1a1c3b1898d0486)) (q (w 0x14400186670f12 0x38c3f584610066 0x1cec2318467002e 0xe017849d0416) (w 0x1bcc33a88170d7d 0x1fac23280030ca6 0xcc028801708c6 0x82c017846708c2))))) (q (q (q (q (w 0x206413587a48007 0x20b420f83470dfe 0x19d449483a30b56 0x160c32986fd0de6) (w 0x21a442e89dc80d7 0x27ea036c6150fa6 0x1b45a782cf05a6 0x15a145c57d0b56)) (q (w 0x18ac02f806f0d22 0xc16028899f0296 0xa2c3b288ef10d1 0x11942be800300d6) (w 0xbc02887eb002a 0xc142d587d303aa 0x118c00b80e30e76 0x119c23080330416))) (q (q (w 0x206438940038b06 0x9ac1a3834d0d62 0x5841d1871710c6 0x1c2c38a86770dd2) (w 0x542c180030caa 0x118401780330fd6 0x1cec231801703aa 0x58443340038416)) (q (w 0x195433b86e904d7 0x38c230803300a2 0x82c2318467002e 0x9f2182c0030352) (w 0xde6121806d0b8a 0x19a4344828b11b5 0x1442be801506f2 0x1fac01784610066)))) (q (q (q (w 0x119c00b80e303aa 0xc0d4820b08c6 0x1fe446d428b860a 0xa2c33f865f0eca) (w 0x38c017803308c2 0x118c23380170416 0xe18280030352 0x1ac46d85f70d7d)) (q (w 0xc1400186530cea 0xbc0ea820b01c6 0x119400b803300a2 0x118c3f5801508c2) (w 0xb5444e400388ce 0x1eac001402f802e 0xce06a844a8007 0x560018015125d))) (q (q (w 0x1232017c17d005d 0x2db2035c34114d6 0x7344cf40d589a6 0x1a24337855b03ab) (w 0x1322105c6770aae 0xa2e1d189bf0bda 0xc1600280e11285 0xacc15a824f10a9)) (q (w 0x14c45b742b38ac6 0x1a2458086a686f3 0x1bd4474869e8823 0x8dc3da82b501f6) (w 0x2782214c3570af6 0x15e44eb443780be 0x2ee40bd44398afe 0x12344c084ca82f7)))))) (q (q (q (q (q (w 0x11e627789228897 0x12fa0c0c0150301 0x11ee2ae82c516e2 0x19fc072c3a301c9) (w 0x23fc33b86891432 0xfcc4ea87a3125e 0x103c32580d1080e 0xffc33e80170cea)) (q (w 0x1a2c443844d002a 0xc8a247c6790d06 0x273448b89a5004a 0x125e05689b28647) (w 0x662269c0cd11a5 0x53c4f489a51036 0x1c40b880548a1f 0xb34168801080ab))) (q (q (w 0x1c627287c48023 0x82166c53b0609 0x1552182c57f0a66 0x144e2448a31079a) (w 0x3440ae847106ad 0xefc079415d8192 0xa443c743bf817a 0x162616a89ac8a43)) (q (w 0x15dc136855110c9 0x5422884ff05aa 0x136e27484da8b3f 0x1dc22d4c55d1029) (w 0x99412e45b790da 0x16da2fbc0170bdb 0x16de2fb8111015a 0xaba2fbc0cd0d8d)))) (q (q (q (w 0x15f433482c302ee 0x58c05281650d12 0x278437e41778ef6 0x1bc433442af802e) (w 0x19140328177055e 0x16dc35382370dc6 0x2e4c37341778162 0x10dc51b42af82fe)) (q (w 0x227221bc66917a6 0xa5c0eb84370586 0x5c37e89fb0466 0x6143b844379726) (w 0x5dc15784370bf3 0x1a9c11b800b049a 0x5de00b85ed0b6e 0x6cc3c78bb10f05))) (q (q (w 0x26342d687cf04fa 0x93600b86fd019a 0x2152157c1631635 0x17dc32244378522) (w 0x10dc0ba81850d4e 0x1e4456982c503b6 0x1bf43bd878f0ee2 0x1bc43348177002e)) (q (w 0x543c841778dc6 0x5dc05285b78ee2 0x1dc40ff879082ef 0x17b6398877b0f1e) (w 0x3140ba83490d4d 0xa6433480170dfa 0x221c34481010e82 0x15d4293844d08a2))))) (q (q (q (q (w 0x1c54398877b0ae2 0x25cc3c181b3014a 0x1b8c2ac81770006 0x1e9a31bc0170dfa) (w 0x1bf40ba86a7019a 0xb3c3a04679802e 0x18de31b867b85a6 0x6140ba81cb0c89)) (q (w 0x1d1c43084b68397 0x27ec0e585ed162a 0x18dc3c482970522 0x1e4400180a50f1e) (w 0x5dc38a86e30ee2 0x28643c840038eca 0x122453784010f46 0x60c230848b0812))) (q (q (w 0x1e420e5c77b0e62 0x72e1b881cb087e 0x156c21f82570add 0x1dc43c884610ef6) (w 0x9343c442578006 0x19e43cc87ad138e 0x191400b86fd0e5e 0x19442d785bf01fa)) (q (w 0x118405281750d4e 0x614430817d0d12 0xdac0de424d86e2 0xdae32885af0b7e) (w 0x72c334824d04ad 0x5dc38a86e30ee2 0x1eb43c441cb8006 0x18143c7424d80ca)))) (q (q (q (w 0x16fc3cc81db0872 0x29403281490b5e 0x93449c80cd08d6 0x1940a485af0b7e) (w 0x5c37e86e3019a 0x11ac05281770e2a 0x5de00181cb0e8e 0x1a9c3b881750bd9)) (q (w 0x5de0e5874702ee 0x1b82126c5f90bd9 0x19143b88791087e 0x72c3a3800302ee) (w 0x1dc447887908007 0x1cc43bd80030cd2 0x15c2001c1cb0e8e 0x157416288071336))) (q (q (w 0x5de001879102ea 0x1e442ae85070f1d 0x12320e5c003002e 0x292a12bc4650706) (w 0x27ea0e8c19b03a2 0xc116822b0a42 0x1d943a788288707 0x17742ca834706a6)) (q (w 0x204427804f00be 0x6dc0d78789044e 0x9ec0f781ed0352 0x90414b82550042) (w 0xa8c15282bd0576 0x16b42d787d30f9e 0x19a40668b010b56 0x191400a86890d4e))))))) (q (q (q (q (q (q (w 0x1bf40be81750306 0x17b412687710f1e 0x1cbc36084ef002e 0xe0c3c880030ef6) (w 0x6bc427424d8f06 0x9ec3c4840986a2 0x33450e8063125a 0x27ec32286a7057a)) (q (w 0x6140ba86890cd2 0xa5c2c482990522 0xae43b886fd05c2 0x1f3c3e482a3002e) (w 0x16ac2d685af0fa6 0xaf63a380030e5e 0x5f40ba84110cd1 0x19ec17087710532))) (q (q (w 0xaf400b84118dfa 0x9343c185d70706 0x164420842bd8f22 0xaf415285d5002e) (w 0x170a15ec3830f22 0x22544fd441183d6 0x25ac04e84cc8873 0x129a04ec55b00ba)) (q (w 0x1a9a04ec09d07fe 0x6140ba8645152e 0x129e3b885b70912 0x167c3ee86890ea6) (w 0x264425d87470636 0x127427687310ef6 0x1d5c096855b0eca 0x129442389db0f12)))) (q (q (q (w 0xc6e2db80030ee2 0x1a221a0c3ff0681 0x1e243a3859f094e 0x156c4b587dd0eca) (w 0xd043bd8731025a 0x13b41c183c103a2 0xc252884713b6 0x16dc3b887570636)) (q (w 0x1ec02683c4825b 0xd04096832106b2 0xf04398831b03a2 0x276c24e81bf0eae) (w 0x211c27685b70ee2 0x1e441c18003094a 0x1e3c5d68790809b 0x22c45e0407b8b6e))) (q (q (w 0x7461be84dc825b 0x1ecc10381cb0401 0xb8403d84ed0446 0x806001877102ea) (w 0x6e44fd88070f21 0xc0ba88950402 0x15a453b42018ee2 0x3fc38a876503d6)) (q (w 0x3ec001877b01fa 0x5f440284388637 0x17c112831b0d12 0x219c2e58591068a) (w 0x2940d481b915fe 0x1dc400184ed0b6e 0x13410086a701a6 0x1e3a0dcc0170dfa))))) (q (q (q (q (w 0xc276877b04aa 0x28343ee85048403 0x6fc4ac84c3097a 0x1e440c1883b0a66) (w 0x1dec100820705c2 0x1341e985b70e62 0x1dc400b807b093a 0x13b40dc8223044e)) (q (w 0x1243c7404d8006 0x1361c1804c8093 0x1263b880490005 0x1e443ee8a530f1d) (w 0x1dec116822b13f6 0x1ee3b880030e62 0x108c073857f07dd 0x1b54218811b1516))) (q (q (w 0x1d941a383090ab6 0x23341ba88330eae 0x294001862f00ce 0x1e4402687830b6e) (w 0x1c5446d85af0f92 0x46e34486a70cd2 0x88c3c789050981 0x13bc090824d03b6)) (q (w 0x1c5407e811b0e8e 0x19140668791125e 0x121434486a70cd2 0x5d40c181850906) (w 0xc398877b02fa 0x1e24139804d0ee2 0xc444fd41b980f6 0x1e440018895100e)))) (q (q (q (w 0x1e4203dc07b0372 0x1dec24381b98fba 0x1ec3b885b70e62 0x1cc43bd81b88403) (w 0xc4c45041b98ee2 0xaf41a3882d0616 0x1ccc19685ab062e 0x1c542778765133e)) (q (w 0x12412983630452 0x1e3c1ff88870eae 0x19a434480cd0f22 0x60c0c2817d0d4e) (w 0x1cc43bd86c102ea 0x1343c180a50006 0x8041f9878904e6 0x1dc403d81b90916))) (q (q (w 0x60c5ea40498b6e 0x1d94338844e80f7 0x6e602687830ee2 0x17c3ab8019073d) (w 0xe043cb8309062a 0xd1c1a9834b09de 0x20b446a841d0e8e 0x3fc2d585ad007e)) (q (w 0x1a9c32280cd07ee 0xc3608175030a 0x1e0c3b885b7014a 0x1e3a00cc32f009a) (w 0x16dc398877b13aa 0x2f9a100c7710f22 0xff419a875708f2 0x16b424387f107e6)))))) (q (q (q (q (q (w 0x105400c83f7086a 0x1a243c4804d0006 0x5d435380cd02fa 0x1dc417d807b0cd2) (w 0x663bd87310b6e 0x102c1dc8545155d 0x156c21f848707fa 0xc10080190eca)) (q (w 0xbec139804d0b6e 0x663b8879105fa 0x33416f81cb0235 0x120c0ba817d0d4e) (w 0x1d1c19d878904e6 0x19a41cc86450722 0x12400c878f0532 0x40438a411b8ee2))) (q (q (w 0x1a9c416817714b2 0x1d940dc8a970bc6 0x10d4228843f0d12 0x1d1c322811b1162) (w 0xe441cc833b0666 0x12417e87910032 0x663b885b70f12 0x5d4458843f01d9)) (q (w 0xc3433489530d4e 0x276c3c788570532 0x16dc05287910ab2 0x13a402685d70f06) (w 0xe443a382fb0006 0x643b883990c8a 0x175c09d80028093 0x1d92052c019009a)))) (q (q (q (w 0x10d421f8be5164a 0x221c15e848703b6 0x3f42d5882d0f1e 0x1a9c33486891602) (w 0x1c540ba818302fa 0x1cc43bd8791014a 0x175c3b885b70006 0x12417d8019009a)) (q (w 0x294594878e814b 0x1cc43bd82fb0092 0x136a024c7710b6e 0x3f435340a58ab2) (w 0x13fc244868902ea 0x15ba076c7710b6e 0x1c5415e80ed0a8e 0x1f7405281db03ee))) (q (q (w 0x1e3c3c8855913b6 0x1cc43bd80190092 0x175c3b885b70006 0x147a001c405009a) (w 0xffc335401982ca 0xf0c55185108093 0x1cc417404d879a 0x2bf443c407391fe)) (q (w 0x11743598978814b 0x2902076c4630082 0x1a6c0cb411b8776 0xb1421b8297018a) (w 0x196c18489308277 0x3fc29a899d114e 0x29fa0bbc64d0cbe 0x5dc31341b9858a))))) (q (q (q (q (w 0x10fc22481b9030a 0x5d4325892f0fba 0x1964331813b02fa 0x5de335804908c6) (w 0x19b2052c0a50081 0x162c336417782ee 0x196433180a50912 0x39a0dcc04908c6)) (q (w 0x2bc2ad8aa71516 0x19b41f783e9114e 0x24842c78309068e 0x189c537864d01fa) (w 0x57c0c281750c96 0x124231848909fe 0x5c0dc865b0a6a 0xe6a0e5c1770caa))) (q (q (w 0x14d42318bf706e6 0x1f7433641f786d2 0x6e40e581f704b2 0x12423186590cc6) (w 0x197c21f866c8373 0x20b41f4839d0a06 0x194449085ab0612 0x189c326806701fa)) (q (w 0x57c0c281750c96 0x121c2468c0d086a 0x1964331865b0372 0x14d432a804908c6) (w 0x10fc4ce41b982ee 0x6e429a866d0fba 0x198c32c8049090e 0x2d1c17441cb88c6)))) (q (q (q (w 0x1cc28d803306f2 0x1ce14880170aae 0x196433181cb0cda 0x72e0bb85350092) (w 0x72c29a89550cd9 0x80633186590372 0xeac4cf81cd0005 0x1b3c48c80c90752)) (q (w 0x57c0ba864d0402 0x12e4090848909fe 0x196433181b90396 0x5c329804908c6) (w 0x12633581770caa 0x53c03e87af0b51 0x6dc1a583868373 0x219c3b38785083a))) (q (q (w 0xcbc1ee86ff0d8a 0x10d44cb87dd0612 0x2a043c5892f1552 0x75c5058773002a) (w 0x2ac455b826d0536 0x157431c825506ae 0x1fc42d5882d169a 0xb840af81430b5a)) (q (w 0x38c02f80fb058a 0x6143b94143802e 0x9540a186a88397 0xb142ae8639169a) (w 0x80607089d88287 0x278437f41438286 0x92c5a682550453 0x57c1008357046e))))))))) (q (q (q (q (q (q (q (q (w 0x1aa400b82c505c2 0x95402f81430b52 0xb145a6855d0c72 0x65c291825e8287) (w 0x157453b81cf0556 0x50a126c2c5169a 0x7d412682270372 0x157431c8a070402)) (q (w 0x1aa20a1c2c505c2 0x53c11b824b0452 0x17c10e83c70562 0x24ba0dcc15f06ae) (w 0x93616282ab0cba 0x8a61ab82290495 0x8a432380670e91 0xce4354801702be))) (q (q (w 0x8dc3d7802b064e 0xb84074824d0b52 0x2adc28d85b1002e 0x2c140cb81d7039e) (w 0x1dca015c2c50afe 0x8840fa802b02ea 0x65c28d81cf0372 0xb842ae85b1156e)) (q (w 0x15fc58284ef058a 0xae00b84ed0bb6 0x6e659e83b704c1 0x20ec0c1816d0851) (w 0x2b2c45782b10372 0x5c2ed802b03d6 0xb14170815f0aba 0x18e42d881428057)))) (q (q (q (w 0x1cd2015c55d0056 0xac17882ef04c2 0x8ac49981968057 0xb142ae802b045a) (w 0x5c1f383ec8057 0x1a7a015c02b058a 0x2d341af80db81b6 0x50e0158017058a)) (q (w 0xf5c0e285eb06ed 0xca4199809912ea 0x13c45148309003a 0x22c0a184750b0a) (w 0x5c02b80050aba 0x295c34f401d8056 0x1a4a04cc05713de 0x17c56d81fb026a))) (q (q (w 0xe3c4a4803902f6 0x76c1ab809902f2 0x5c02b80e302be 0x171430a8a888073) (w 0x5c04cc6f504f2 0xc27580988287 0x5c07185a9046e 0x161423580388133)) (q (w 0x76c00e809912de 0x7cc24e820903e2 0x2d3442a815f0a2e 0x15242a7892f079a) (w 0x68455d82990f6e 0x70c00985a9046e 0x9241028a2b000a 0xac00b855d058a))))) (q (q (q (q (w 0x344330401d8336 0x13ac01cc6f50286 0xc00b84730b0a 0x25bc00b80388133) (w 0x2f1404c8a2d0b06 0x8dc0028013003a 0xc0cd85a91456 0x145c24e81f106ae)) (q (w 0x2aec14c85490a9e 0x7cc3db82c50342 0x157401580170492 0x10940a88474803b) (w 0x6441758a288073 0x2b5452d40998386 0x15c3b7863d0e7e 0xac5e281170287))) (q (q (w 0x92400e81f303b6 0xc7c04c417b802e 0x6a408c84431452 0x1a7c3928b4507be) (w 0x3ec21a81db0eb6 0x13c40bd80e300ae 0x7c40cd80390b0a 0x21540af81f30056)) (q (w 0x15242a7892f169a 0x2aec14c855d0f6e 0x7415582c50342 0x27ba01cc0170492) (w 0x1a7c43381a90bce 0x26600b80e30dea 0x17bc06883a31085 0x1bd4330875d13de)))) (q (q (q (w 0x5442c284eb002e 0xe402b8099022e 0xd5c001801d01f6 0x57c0f9849d0056) (w 0x15442a78b4d10aa 0xa642ae87b70a92 0x5c12481a11576 0x1b1c31d401d858a)) (q (w 0x270c20d40398d3a 0x4c01b89970612 0x10d407d811d16c2 0x17cc3144099887e) (w 0x13ec01b861b132e 0x28ac11b80050026 0xe41d180990b52 0x5d421f805701c6))) (q (q (w 0xa6400e817d030a 0x24bc55d815f0a9e 0x7c43db88550a2e 0xd5c001824903b6) (w 0xb145a6855d002e 0x760cd81a10056 0x5c3db851b1075 0x2c6457d40378aba)) (q (w 0x296403287490432 0x1e2c323882d0b7e 0x1aa40a285ab0b5e 0x2b5c21a80e30a36) (w 0x3ec00b8057030a 0x7401b88ad0056 0x1b4c44e40998aba 0x684162801705c2)))))) (q (q (q (q (q (w 0x1bcc474869c822f 0x3ec00b83570132 0xdc1588237115a 0x45c497815f058a) (w 0x188204cc55d003a 0x10fc09780990856 0x22b41588117125e 0x74162855d006e)) (q (w 0xe9419f80a68133 0x3c077807b0fba 0x10fc437811d16c2 0xacc3ef885508a2) (w 0x2d342ae80170306 0x5400e81a1058a 0x3e2007c099142e 0x1cd43d787dd01ae))) (q (q (w 0x1cd403d40998222 0x45c36982b10132 0xb8451782b310aa 0x3c0ba82cb0fbe) (w 0x157400b8015142e 0x740d082c5169a 0x3c5c6801c801f 0x149c14b8196801f)) (q (w 0x12f200ec00f15ae 0x16c39f407b8a66 0x1b6c3b686f50c7a 0x157400b893a8133) (w 0x5c30740a7858a 0x19cc42288ce81af 0x41c57d86b481df 0x15c07180170d52)))) (q (q (q (w 0xb1406b815f02ea 0x35e00b801d0056 0x5c06b818507f5 0x35e00e82c50aba) (w 0x35e06b801d0ee5 0x3e600b801d0dfd 0x2472083c01d0395 0x1aa208cc43f002a)) (q (w 0x7411b84a1119e 0x15c07c810702be 0x5c0ba80e30056 0x9bc00e83ec81f3) (w 0x54015800f09c2 0x157416280f901ae 0x741fd801d0ee6 0x76162855d002e))) (q (q (w 0x35e05885011115 0x3e00786230039 0x1bec37481e50379 0x7602b86750c62) (w 0x18f207cc9b100ad 0x3e602b80f90d8e 0x16bc2df81ab0431 0x6144ea878a820f)) (q (w 0x1943a28643072a 0x543bc872d00de 0x1574162840c823b 0x27820a8c017028b) (w 0x190c352811d06d6 0x6140ba86670d0e 0x1bec0af818302fa 0x544389872b002e))))) (q (q (q (q (w 0x76c3b7878b0f1a 0x31423f8754823b 0x4744ea8a7d05a6 0x54396878b0ef2) (w 0x1e2c14c876f0f1a 0x27b400f8088823b 0x7e00b886d163e 0x22d402180ab01d5)) (q (w 0x216a021c017003e 0xe8c26b40eb8426 0x229c034800306ae 0xcf41998633105e) (w 0x1f7423f870b148a 0x5421a843f0892 0x26fa0bdc70f0e0a 0x28643858a250ffe))) (q (q (w 0x195447f80d10006 0x103c3d1806906ae 0x18cc53783f307fe 0x1c1c0bd83970912) (w 0x1c3c07581ff13aa 0x79400b8ae10e0a 0x172075c015023a 0x65c08b805d8802)) (q (w 0xb8449d824f03a6 0x1574162800f15a6 0x3ae0ed801701d6 0x1fc454e417b926a) (w 0x5ac10c83130b7a 0x1aaa0b5c1b301a2 0x5ac02f8065004e 0x1e1c018874b065a)))) (q (q (q (w 0x1c041ab80d10c92 0x20b42d1416b802e 0x3ec3a580bf14b2 0x1a341b1882b0c92) (w 0xf945c988ad01a2 0x19b43b48b3f110e 0x1dfc39c87010d96 0x10d41f980170e6e)) (q (w 0x154c207847f08ee 0x624109854b052e 0x5c1ab811d03ce 0x76c075817b0f26) (w 0x221c1b1816a817f 0x19b43b48b931352 0x2fc365877f0e72 0xfcc08e81e70312))) (q (q (w 0x102c207847f08ee 0x3ac0bd8793052e 0xedc3568878817f 0x15a449d82b501be) (w 0x102c00b82d9017e 0x5ec3c9854b0aa2 0x104a05fc1db01d6 0x2fc17080df8582)) (q (w 0x3ac3c9829101d6 0x5ae0d08412817f 0x1cec245873905e5 0x34433641b98e96) (w 0xd5c0188701038b 0x27c43464031802e 0x30c13c813f0b96 0xd8c158886f046e))))))) (q (q (q (q (q (q (w 0x192444383e501a2 0x1cdc39c87010cda 0xb8410681b90062 0x1b2c0d182c11726) (w 0x103c2038553052e 0x79c0c482130f26 0x2fc0b583f3023a 0x3ac00b817b06ae)) (q (w 0x2e4c20940bf83b6 0x12e4052813f97ee 0x123445184891616 0xd5c2ef84630a6a) (w 0x1e4a0bdc793002e 0x14da09fc369027e 0x104c0e5c1a10582 0xb045b341d78f26))) (q (q (w 0x4fc1488413091a 0x4fe3c9801703ae 0x7c614b82c10d95 0x5c244816b16ce) (w 0x8ec0ef416b8f26 0x9e40d581b1048a 0x14c00041df84f6 0x2440478331005a)) (q (w 0x28d4436400182ce 0x17f42688418805b 0x3441d181df0b96 0x14e39b866d0ed2) (w 0x14a048c0170e01 0x112c14c882b0ad2 0x4fc14b858708ca 0xc0b5843503ae)))) (q (q (q (w 0x2440bd879303b6 0x204441b8a6e80a7 0x28c445f8513091a 0x1aac087842d08ce) (w 0x9e42e585911182 0x5ec39c866d01a2 0xb0414c85630122 0xa5c3658b930c92)) (q (w 0x8dc3c982910a62 0xb0445682b101f6 0x158c14882970d96 0x76c05f879300a6) (w 0x3ac5d280eb023a 0x1dd40a2877280a7 0x5c02989b1017f 0x5c05f405383b6))) (q (q (w 0x3bc2b18002817f 0x5242d687cf03be 0x1aac33680cd00ca 0x3ae32480910e6e) (w 0x3be07180cd02ed 0x43e03287f70f0d 0x4740a882db01d5 0x5d40c2818302be)) (q (w 0x3ae02981db017e 0x24ba0a2c0170dfd 0x974284845b0902 0x256c06b886f11b2) (w 0x1574162800f15a6 0x3ac3c98ad7002a 0x5c05f818302ea 0x221a06bc05303b6))))) (q (q (q (q (w 0xc03983f317d6 0x16b42d087cf03be 0x2bdc03281490a66 0x18cc34a8ba5019a) (w 0x6140ba86550cee 0x26c438b818302fa 0x2b84382870f0e06 0x7940c4801701ae)) (q (w 0x14c0af811d03ce 0x16cc3ce8b7680a7 0x3ae066804881af 0x1f3c486827906ae) (w 0x5c03282170b7a 0x20ac156802c823b 0x54600b81cb026e 0x1acc3da80b110d9))) (q (q (w 0x5c016416b802e 0x5de0908026805b 0x16140d1807f02a2 0x64c23381cb055a) (w 0x54601680b1022a 0x85c2dd882d1805 0x10d40a8874b00d2 0x42445f80fb0e72)) (q (w 0x5ac4f58265005a 0x4743558467040a 0xa6420982310c92 0x14c11b80910f26) (w 0x165c3e641098eea 0x12240dc806902a3 0x119c0b589eb0212 0x8c4324811d0d56)))) (q (q (q (w 0x8dc20981a3040a 0x1dd402982990122 0x3bc32a41098f26 0x192436381bd019a) (w 0x5d40c2868d0d56 0xa64084815f02fa 0x5c3ba87930122 0xa4412d410980a6)) (q (w 0x62600b8a7f02f7 0x61434581bd0c8d 0x6f20c9c15f02fa 0x18fc34581bd82c6) (w 0x2c40548a9f166a 0x64c3da826503a6 0x5c0c487170d52 0x188a054c10900a6))) (q (q (w 0x3c00b889d00ba 0x3bc363864680bb 0x1740af8183030a 0x62600b86a9028a) (w 0xffc0c9c75108b5 0x62453f82990a6a 0x1574007857104d2 0x5402980170152)) (q (w 0xffc09d40a98212 0x1740078b4d0532 0x2a40ba826502d6 0x2c5dc405d8212) (w 0x15c44a6897d1116 0x5ec53f80170aba 0x5c02e877314fe 0x2d5a02ec1090426)))))) (q (q (q (q (q (w 0x96c164825d0aba 0x36a054c265002e 0x15441f5847108de 0x1e8429a87b70386) (w 0x2d3422b8197000a 0x9743a8855d001e 0xa5c14c8b8b04b6 0x8dc10980170ee6)) (q (w 0x17413282e102be 0x1e8429a88ca81b7 0x1d44054855d001e 0x99400b825b04ba) (w 0x47432340a9802a 0x14c53f86a9028a 0x4260c281750306 0x278435181b31095))) (q (q (w 0x36c08480a88277 0x17411b821305c2 0x1aac08e86488153 0x60c0ba81850122) (w 0x14c170877501b7 0x176054805d046e 0x19cc066804901c5 0x24400b815f0306)) (q (w 0x58c33940a98d56 0x103c1a141098c92 0xd20bdca63148a 0xd6522848b089a) (w 0x1a2c38b81630519 0x208a0c4c6a90c8e 0xd5c3c280d30366 0x1aa40a287170efa)))) (q (q (q (w 0x20443e3826310da 0x96c05680b10aae 0x5c16282d51366 0x70e13382b9046e) (w 0x20440efc0df04b5 0x70c3c98267002e 0xe5453c838483cb 0x1943a586490dc2)) (q (w 0x1e1c09a805f00de 0x4d639c809100a6 0x4e4493805111d1 0x1ce40488793030a) (w 0x4434641e78d56 0x19240328109052e 0x2ba409a87c303ce 0x232c14c86ab06ae))) (q (q (w 0x2c405a856110da 0x96c002800b015a 0x7942bc82a91366 0x84c00b81c30f26) (w 0x174133823700a6 0x1a343568010826b 0x26cc08480b5052e 0x463558793002e)) (q (w 0x2c14c808b012d 0x460548011000a 0x66c160820f1366 0x5c1ab80d30826) (w 0x1bc04887930426 0x15fc415874b0d56 0x12cc481408b8af6 0x15fc46583ef0a12))))) (q (q (q (q (w 0xb0424b410987fe 0x5c14b86cb0212 0x5aa084c79304ce 0x99c14b86cb0582) (w 0x424045416b8f26 0x7c412d408b82d6 0x1e4c13380170116 0x99c00b81de8117)) (q (w 0x19240c2817a8213 0xb5c032819b041e 0x4840698c0d109a 0x232c35689af06ae) (w 0x37c4d980ad016a 0x1e1c27881b30212 0x5ac355808b05d2 0x5c3c980910e72))) (q (q (w 0x99c11b80530426 0x4d42bf857b00ba 0xa7c3ea8b1a8117 0x70e16d805c8213) (w 0x1df4323862b0211 0xa5c01a86a90e2e 0x1ab435e82950386 0x2c405a891110da)) (q (w 0x26cc12d8013015a 0x22c16282d505a6 0x5c09a857b0afe 0x99c15c823700a6) (w 0x22e02e82d900ba 0x83c4d9801104b5 0xb6414b86cb0582 0x24435580d300de)))) (q (q (q (w 0x1cec23383570f26 0x1604231801508ca 0x84c00b808b0afa 0x4602e826700a6) (w 0x22e0af8183019d 0x2e22056c43f1675 0x982058c06502c6 0x26cc12d80b5158e)) (q (w 0x1dcc3ba82c505a6 0x1740088267002e 0x174c2df85b28023 0x2d6121829f00bb) (w 0x198434780cd0d69 0x3f44648b00819f 0x58c46486508213 0x195209ac06501fa))) (q (q (w 0x9ec34a81c3819a 0x145400141df84ee 0x157416284e083cb 0x157441d84e083cf) (w 0x7d6100800e83e3 0xa6a0fdc5571265 0x8a600b82e10306 0x1c3a11dc17505c1)) (q (w 0x10fc3f44245969a 0xd4401e4249802a 0x1aa40de8646807b 0x2f7c11d81850d16) (w 0xa5c27087730e2e 0x4402982130336 0x2e22125c2e10af6 0x93e029824d80a2)))))))) (q (q (q (q (w 0x16a425f847b1101 0x94e2bf8583001e 0x15d421f8481049a 0x2f7c0af801100a6) (w 0x936170823b0af6 0x2e2400e80fb0b51 0x440298213002e 0x2aa42a88252803b)) (q (w 0x2b4c27087b71076 0x9762bd8bdf002e 0x253a12fc57b141d 0x29fc2dd80030fa6) (w 0x1aa43378101042e 0x93434a869d0d26 0x8ec0c1825d04be 0x14c109801717be))) (q (q (w 0x936170857b0022 0x14c34f80cd0ce5 0x198400b86f502be 0xa94093829e84c3) (w 0xdd41a8808f109e 0x6c44f784eb0e7e 0x5c37a876f0356 0x16ec3e9863d0e46)) (q (w 0x85c2e085e90b3a 0x28cc001412780a6 0x16f43e7812704ee 0x1c343408203042e) (w 0x1bd40af80530d76 0xa641308b03002e 0x9342bd8773129a 0x3e2093c2e10496)))) (q (q (q (w 0x5a40bc869f019a 0xb840af8213024e 0xa6433080170dea 0x39a07cc24d0ee6) (w 0xfac2ec814d0f42 0xdc2ba85511412 0x2b4c2d484e10f6e 0x1dcc14c80f9001e)) (q (w 0x84c00b82e1049a 0x15fc2bd85830022 0x39e4b38ad2806f 0x1f3c13c40f98af6) (w 0x85c00b86f50b7a 0xb7c0ab412780a6 0x92e06480fb0b06 0x3f43ae842f0d01))) (q (q (w 0x49c125869f1202 0xa9427d80fb073a 0x29fc001870d0486 0x5c3b787730dea) (w 0x15ec2b885170b06 0x85c2dd86150fa6 0x4401b80f900a6 0x334561424b8426)) (q (w 0xa6453f864b0006 0x1a2c33b86750cde 0x283c34e424d802e 0x9862bd8ae301fa) (w 0x90c132ca7f0005 0x52c133c6930d52 0x2f7c00b8261054a 0x2698af6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,370242004575319980506103104027675794194442),(1,1982578),(3,1026919682631073927),(4,9335174021313803460781),(6,1026919682631073931),(7,16980295867),(8,15704940591),(10,16980386015),(11,183),(12,10551893411576533925905),(13,1121523315909451977),(14,5132029032815678045711294078902286),(15,557137702810612778490460831888),(16,71939572589096243238879400),(17,8560262142083443318919),(19,8818557091512426160270),(20,128106460790951),(21,139102583742639),(22,68009014171366703643222170),(23,9335169517711760007320),(24,623991300930350589588496048175),(25,626472924587566014098455298220),(26,344403642885961465406607966440355114746001),(27,76473376688238207175090190),(28,539789615011368220744575352854),(30,1032474334444456569721342492683),(31,27808651527870649867649046),(32,1094496220117393614),(33,37388959476644958346397414307247882384),(34,4990042282019919630613456684171464),(35,995415378242396303),(36,123709487775768),(38,9076892585433220423858),(39,1338767791695608632886698029719558),(40,8043618172539943247899),(41,15703859243),(42,6494033124102673408139),(43,1425454),(45,3800421135786149535761),(46,1418690511161909290),(49,1504258905692315655),(53,9150634522983072596128),(54,69291141348954978553658156077862543386),(56,1126029114962854103),(57,5132066198221340787499496021442746),(60,1094501718145327279),(61,9187550532977523703974),(64,8781582520977380917383),(66,71939277553791499863572624),(69,389320416635831270502191715919313829617678),(72,2064438),(74,15827824379233561034778),(75,435805674616520401644369838214),(76,69521499697027789899300951),(77,1117005966949605391),(78,42041926850741888516385108272233193640),(79,5132063715993589948465657842868384),(81,127242468005662085500534803),(82,601707776166443094362407157954),(83,139104462790826),(84,76170628395721211884421134),(86,9335178524913632428186),(88,1734183111157424013329),(90,34760417613448189867057194),(94,381130874163315306695192685872797005824017),(95,15033917610),(96,1612351895698726950),(98,9335065929972058423448),(103,4543650986214882410504009980043278),(106,7504776311902277068290858563330091),(107,4243233078741865717802),(108,4990042283833455947498789004755144),(109,9298172411579814240298),(111,16912982203),(112,16309280983),(113,963870386419859479),(114,34759975017706603835482134),(115,626473226376051339464675827886),(116,963870386419859607),(117,8302003190655757836311),(118,601707171703533287597978271930),(119,557129541675814602756499693591),(122,4665414777546453007189362027651104),(123,36889302157575168439673209163392671823),(124,626469901830047399234445385902),(130,37389040591422954177981804497723392145),(131,1292563332779548686),(132,18136064257741206677856281),(133,66499000599473590939918476),(134,1126035162746593495),(135,623991295063813034611507904529),(139,1139513521673076888),(140,42041663159609395842513240252510494924),(141,334878062700310680910842527797436910600338),(142,557118958888933533544006017041),(143,981886983952629915),(144,8412728724089973891266),(147,8634085060303546138638),(148,1896078669001449494),(149,40213893496145082283990366374745849882),(150,5030594721826793206150555017347216),(152,927840490828922958),(154,18136064221712409658892305),(155,9187586560674359845064),(156,616563056637872149712663191697),(157,4665345414516873283475532404695054),(158,9224480055966859477174),(159,5111766451109466857982010959675552),(161,70730425570698808741986346),(162,2031670),(168,76170960693776286707171342),(174,55011991550713478718365719),(181,1135030813840531615),(183,76472970819346635487961241),(185,23878314290927109606203417),(187,591804255852119515367514300558),(189,2776777652953674756309626558440167121852965004),(192,9335079445720152088721),(196,5030577379783623176787033913114638),(198,194621209395299),(199,1026919682631073959),(200,873792345753075846),(201,40878669763220914165922400164426006680),(202,124804368777350),(203,1139513522142937256),(204,873793445264703622),(211,107214464712872),(214,255035597287485055050755227658),(218,107214464753839),(220,623997043844831397703840956494),(221,27808651491857247890653213),(222,2176927492972038299665),(223,74357719596934550540116103),(224,255041945254986797511415685137),(225,6862873374452841963543),(226,1134990674819997719),(227,39549198338896395907497043047157465222),(229,1121532109452058794),(230,1292596318933803030),(232,71939757254718455964582031),(234,4422025854443028295732870997336086),(235,138555042521258),(239,93698613920581492719149094),(240,76473708788193174926885044),(242,9224480046622017208434),(243,9335106446426121814188),(248,5132063718712455431375723875909784),(250,139104530317499),(251,616567287878236308863308120208),(252,1126029111271481483),(253,139104529907893),(254,67102245961128243788775583),(255,76473745596118426648592544),(256,139104530317527),(261,5132071131844474363955983365144598),(266,166037463359530),(276,9150598473842270011560),(285,123707676033183),(287,74962034874220483552075790),(290,139103590383674),(292,1139548159779496131),(293,76473376688257999189696526),(294,93701085919414053204361244),(295,4746623645332499790798444202024974),(296,34759975017706603567005721),(297,626469901239877689665305952412),(298,9187550530774809043116),(299,589328375773589287764990623886),(300,1013431976446206097),(301,1089973376620331187),(302,42041683442017184629543555931613413528),(303,1139542112465543356),(304,5132041433071665069779169216536603),(305,1139544312361312478),(306,139104932561010),(307,76471494886139007651438622),(308,3501606321238748806546390120550790411436867598),(309,16624132111878286190256150),(311,133606435250398),(312,5132063721132041249219137427275970),(315,1396179110363324454),(319,932341891634380959),(320,1126036812014010583),(321,8634058098081557733406),(322,1008892088638775327),(323,579410950266383153657041829919),(324,8043600154838469697559),(325,284754017687192385712879280150),(329,552187150915266642607279931543),(339,9335174031210683580598),(343,10551749296388726538257),(347,39050595893327641797082851960861999260),(355,6862900449929091866651),(358,8966153565948462940307),(371,188022327369750),(372,15705358563),(377,75264044999737504878420162),(378,1139534415615557660),(379,1139544862452621517),(380,74357424408494228379443406),(385,129207784661199),(386,75264745782334979594076328),(396,34758794277436310381862934),(398,86445058993852977741291542),(401,40878588655869047449813396464051011752),(402,71939609662745419994882183),(405,4990042280206309504228332823298182),(417,4564091869069705184797558127599756),(420,2029313002488157388825),(426,75869282704323312151503004),(427,14362787926),(430,981897982156300426),(432,1053962173263995018),(434,9224462037171243163818),(437,10967327763580991259741413057170120718),(438,75566497788542398319812755),(445,4421941662127944901620543271444502),(446,119860794843279),(452,16577724589),(457,3547423),(459,616563056637872164008596078737),(463,225331384349017657608356577286),(464,75264709082526907604025542),(470,27808651527885493341773846),(474,41377130281449111746390438578101010632),(479,3122224120979725492973903998570490187282038801),(484,9335110969819709972653),(485,68010268667061703579771020),(498,75868655510506361046089902),(499,9335174030657706180783),(504,4990071994394288116160393831997590),(507,10551947467966604615705),(516,145657968455103462798015726197864738906118),(520,1139543759182487725),(521,2064556),(523,7505387856700126030734667175772187),(530,9335056924423077978290),(534,8080547705979137163423),(537,136904499888263),(539,1121521664158687392),(545,9335079443522806939842),(546,1139534415481405600),(553,136904231518380),(554,9335178537559559733465),(555,9335174030657706180778),(583,9335065930520941789212),(586,8412728729037172129949),(588,70730683838633239379574991),(589,16577749207),(590,16242262243),(592,1116979578670538767),(599,108202661326189092844003375),(602,9187491980133980086479),(603,3948013102774603866126),(604,616563056637867657661196656834),(612,12765561280206010277917),(613,128108541313192),(617,86441553675610017862246425),(624,75566497648920365718945964),(625,9224430507025579237546),(635,9335065932722649645114),(639,1013431976714764445),(641,12765561280206010277919),(647,1508153726058503406505938241433638685208316806819700949135),(648,9076892583234197168306),(652,5132063721132041235705038399504528),(660,9224489064268779978932),(661,76473782579687913671786669),(662,623997044508990751048877146312),(663,86447346507248549999345755),(670,609136020754362200886062203080),(672,5801338663746843266007961497813024),(673,609138438975003871660796985550),(678,284754017687187866719820660761),(707,76171514222288910174363864),(710,529900602323420393603804086286),(711,2914918847612801204241),(712,3514655),(713,3547451),(714,128451098641342737766514699),(715,1135035763588194379),(716,1747425245675192354),(717,3481873),(718,3514641),(720,3449113),(722,3514649),(723,3187043),(724,139100771729562),(729,1360143716006092842),(730,810742502202261534),(732,68917073748282960456048834),(735,3481903),(739,329431549689354249577607787585511283351594),(742,3547447),(743,3947873480190233624590),(747,16242229475),(748,9076798002144061571207),(749,16040878255),(752,9335178516116264206524),(754,2744631),(756,3514703),(760,1544791302876028942),(761,3514711),(763,16624464202812858466246673),(765,139104933044412),(766,3514715),(768,2431028978458373714647887813559150710177923094),(769,1053941280395296874),(770,16712130787),(771,3449191),(772,3481959),(773,4422048145223118571356287113060381),(774,3416427),(776,708163969013839053447290413078),(777,136355885326525),(778,3416435),(779,3449203),(783,9335174031760237985980),(786,27808651491857247890653210),(789,711654513233231905),(790,591801232098490227473779966098),(799,1139547056777723920),(807,810742502202212376),(808,10551803340134145040398),(825,1734183111707314012174),(839,1008893188151312417),(855,819754099772031030),(856,837768498281513018),(857,12483715223),(859,68917073721255315042222240),(860,981883686357368922),(861,123157383315624),(867,1734183111707314012177),(869,138550546104488),(870,1139548159779446972),(872,1094503917571219669),(875,76473708765680675019194525),(876,26297162157928486757777430),(878,9335178538109382574258),(880,123709823770769),(882,11611119761),(915,708177873099745830101584183310),(925,15101321294),(938,76473745582605979371405472),(941,1008919576832237583),(949,4300390825198883615787042833875091),(958,1116994972638502939),(970,1026942225639678146),(972,1360112928807968785),(973,139105000128693),(975,9224444022773873467435),(977,1026940026280878283),(980,137454927306947),(984,9076798001593903030422),(985,1071953480082833547),(986,102266796662930),(987,1139548161054187691),(988,123705729663118),(989,619038936716433916809383772314),(990,626473226154857061359633514649),(992,27808651527870649867649038),(993,9076870067985376002222),(995,1139544312361263319),(996,3481935),(997,1876121),(998,355825055646957582),(999,3449143),(1000,2842939),(1001,3416379),(1003,138548264124550),(1006,9335079445721964413122),(1007,139104999932077),(1008,1094495120471548102),(1009,76472970819353232557736090),(1010,233649375330318),(1011,1008893737302605870),(1014,157783609884694),(1015,139105000005852),(1016,3449175),(1021,1121525515335483579),(1024,1013431425616298014),(1025,8486340030308973068315),(1026,96218878574749),(1027,139099966382240),(1028,34759864332729216101965846),(1029,1126036812014035159),(1030,1135026963334258715),(1031,139105000005820),(1032,1126036812349685982),(1033,26296313540144351720759325),(1038,1108007568553828502),(1039,34759827313132030967144477),(1040,4243021385370123321366),(1041,18136064257745605194104854),(1042,1139547611231699122),(1043,133606435250346),(1044,1139545961628680411),(1045,1126035162276831439),(1046,3416411),(1054,9224380946537346449466),(1055,1418697111117643826),(1056,284754017687187866719820660758),(1060,137451504312474),(1063,163425918870881067947998134278),(1064,163423802844818827630396653574),(1066,1026924081214480544),(1071,2213875031463086571546),(1073,225331384312115152915699851293),(1075,2029313002488157388822),(1076,11585073225236054728730),(1077,9003105614084372316335),(1078,123705729695894),(1082,12765664862997775466522),(1084,8412728729038447247554),(1087,936862535503962271),(1089,8412728726839155589314),(1091,9187505493132019597506),(1092,8412710709141372993730),(1094,9187586568371545243848),(1095,75566534695548494802010251),(1096,113812541137055),(1097,1139548161390117081),(1098,12148146336),(1099,99517480566928),(1102,9150431837357522288792),(1103,76171514222288910174322900),(1105,1013431976446238880),(1107,616567287767542334172327215302),(1108,626469901608830602032426057922),(1109,123705729638542),(1112,1013431976714641568),(1115,1139544861244612796),(1118,6715398548333900587023),(1119,76170628670473784838586524),(1122,1013431976714674321),(1123,86441553675596823252877329),(1125,75264709082526907604025494),(1127,2029367045683685801998),(1131,8486322008206566809616),(1133,10551803339584254976022),(1135,54408192786752015330115617),(1136,139104597467356),(1140,3209981194294905790490),(1141,34758794277436860271902742),(1142,284753715345052483775252078606),(1144,9335079445721024839833),(1145,8781650092566125297799),(1147,995415378242396298),(1150,609138438975003871660595593416),(1151,139104933011676),(1153,1121530463943196888),(1155,12765561280205473407007),(1156,123709555318943),(1160,139104530211029),(1167,827018303150502124510780768335),(1171,1134993977986187297),(1173,986406526565638286),(1174,2914918847062709837841),(1175,16980345019),(1176,2914900832664401690641),(1180,135255702593743),(1181,9224462011331243327658),(1182,619044377546731985943639015570),(1183,609136020754357694537386868879),(1184,1126035162545266895),(1187,8486430102296889712670),(1188,1008927827197239452),(1195,1121518367503048790),(1198,75566977521002251280015530),(1199,170436315242518),(1204,74357867130350348141207753),(1207,609138438975003871658447847592),(1208,1139539913844965591),(1209,1126036811812757726),(1210,927828394320977935),(1212,1094498968963571890),(1213,139102986395821),(1215,1126032963521822890),(1216,9298280544713001541833),(1219,8781677098768713244814),(1220,238047958712342),(1221,9224430486133851701421),(1225,9335174032859615396053),(1226,8781582533071002132619),(1228,76473561128674390548431036),(1231,86446239720617418101612566),(1232,10551929453568162258958),(1233,196825936879714),(1236,1026942225639629000),(1237,71939683485758758525157544),(1242,103365905473693),(1244,27808651491856696255627278),(1247,12618090910408166268950),(1250,5132014198392018506226466641264812),(1251,19949452987168099316097063),(1252,5071218968200906540776716456509634),(1256,128657693171867),(1257,76473745596118427588305090),(1258,626472923923402159352547131552),(1261,1139545961427353775),(1262,111829918476942290041921591),(1263,1108014715849269435),(1266,1139545961427353807),(1271,1035951071811723303),(1273,1734165097308804530193),(1274,138555176984791),(1276,3209981194294905790478),(1278,1008885484522561551),(1279,55012618834602977764950150),(1281,71939498793112749145948328),(1282,76169927378906319505580058),(1284,133055739748507),(1286,609138438938087858917432672390),(1287,1139548159779496124),(1289,130853629149353),(1290,9335106467319728660618),(1292,626470808081834385219975282890),(1293,139104597434556),(1295,579423040631523598846200635534),(1297,1504261105521385542),(1299,569500175954271390537682780182),(1304,623989790068521253647527706780),(1308,139104999669941),(1311,16980074677),(1312,4990022473165680938130737479221394),(1318,1071985366658310313),(1319,62265620210306367422251030),(1322,2810159),(1324,12765628834750780792858),(1327,139105000169653),(1328,3800421135786149535758),(1332,1112512817515856031),(1335,117112015798416),(1337,136900741677086),(1338,1139544861244563644),(1341,9224493566767822160050),(1343,139104933011644),(1344,1126033513009365167),(1345,619038936716429399463579328666),(1347,4624946526731039330177480918401192),(1351,1135033563759697991),(1354,1108019114969620639),(1355,3948013102772724670481),(1357,8966176092741350858926),(1359,136351522848936),(1360,124806650757288),(1367,1126035161874030767),(1370,1126032963521560651),(1372,16980566197),(1377,1396179110363324438),(1379,16711966892),(1382,1026919682631098536),(1385,139100771729578),(1386,1008926177123721291),(1388,4990037330259762480084607338872967),(1391,963853886832238615),(1400,810742502202146832),(1401,1035926881885814886),(1407,1396163716931960863),(1408,10551803352778528759833),(1413,136905708314840),(1414,138005421269208),(1417,9150688561780017922200),(1418,139099832058001),(1419,1504258906229694478),(1423,123705729695886),(1428,616563056637872157412197679264),(1430,616563056637867653262143127709),(1432,626472923923402159351607328913),(1434,797232252337733780),(1436,564568668182832007651624870082),(1438,1139547611231649980),(1439,616563056637872157411526312093),(1440,15827572157859460522009),(1442,14206428078128464511811598),(1443,139104597401773),(1450,4990062092083231716626004968849575),(1454,74357719596934551815241902),(1456,981871590655615111),(1457,2914887322415409610766),(1458,284758551601710761349782781978),(1461,810742502202245148),(1462,111829881506892948957519927),(1468,1835161),(1471,139103456174248),(1472,139104865460392),(1475,233649375363086),(1479,99517682008208),(1481,102815948341393),(1482,103365704147089),(1484,139099832049809),(1494,1139547610694869214),(1495,1139547061408850093),(1496,1121525515335483611),(1504,5030594721826571809189574948880528),(1505,619043168325764470534365855882),(1507,1134992874111721499),(1509,981871590654828571),(1510,10551947454772330766350),(1519,139104999973021),(1531,623997044508990739502998323344),(1532,5829873719072537124887),(1533,54408008319311270918627343),(1537,104581381609640746623402010)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1640671 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa640a481610ca9 0x58613487170d2a 0x1ba434a82990385 0x2a7a0e1c0170e2e) (w 0x9b446f82990c7e 0x19440de815f03a6 0x14c10b85c10b22 0x70c13082a504ce)) (q (w 0x15c400b824d02c2 0x16f43e785bb0fa6 0x14c10b85c10b22 0x84c008803701f2) (w 0x5862bd824b17be 0x10fc0b7823f0e91 0xa6c29587df027a 0x15fc2bd8017153e))) (q (q (w 0x69c543416f83a6 0x14942a8848d0012 0x5d40e9826d02de 0x15c407c824b02c2) (w 0x44109880f006e 0x1c9a01bc57b0b06 0x5863ba815f02ea 0x6ac01d884f0ca9)) (q (w 0x47457f814b02ca 0x24435580e31342 0x16442de87cf0eea 0xd5c02982170b82) (w 0x6ac13d403b802e 0x1c6406882a5109e 0x7c07d83510cda 0xd5c171830f0076)))) (q (q (q (w 0x1d2c05283770f9a 0x12241e685870242 0x128c2a8854f091a 0x15fc2c18213002e) (w 0x1e4c14c87390122 0x16ec3e9878d0eea 0x80c2f485bd0f9e 0xac40b082310c92)) (q (w 0x15ec0088413040a 0x14c10b85c10b22 0x6ac427403b806e 0x476187827b04f2) (w 0x123424487e103ed 0x5be3ba879307fe 0x5bc1ab80d10239 0x19b438c85970612))) (q (q (w 0x24400b82e506ee 0x1e341ba835106e2 0x6cc0608002823b 0x13ac17487870a1a) (w 0x58401d811d0e96 0x80c10282310562 0x181c2c885e90826 0x85c2de85c10f9e)) (q (w 0x15ec2c1801100a6 0x1e4c14c80910afe 0x58201dc0370f1a 0x2d142e080ef0b22) (w 0x24402980170436 0x306355815f0eea 0x36c06082750ce5 0xb8411d815f0d56))))) (q (q (q (q (w 0x2443ba82990076 0xde02980370f26 0x1b2a01dc84f053d 0x1c6416082bf052e) (w 0x2a0c16b40db8f26 0x58407d8203112e 0x36c14e82a30076 0x17041a885970b22)) (q (w 0x1cdc3bf82170f9a 0xae402982130fa6 0x6ac3c68739006e 0x1e1c415874b0362) (w 0x15fc3ba80910366 0x16ec10b403b8af6 0xda01dc0530076 0x10ec0a840db85b2))) (q (q (w 0x68c107839702f6 0x61406d82970826 0x1e1c415874b0076 0x15ec2c180530366) (w 0x2443c980370afe 0x30201dc7750e72 0xa060c77502ea 0xe7424884f514f6)) (q (w 0x3be0e2809081b7 0x12341ff835704f6 0x2443c98583002e 0x86c2de87cf0eea) (w 0x47601d80c100a6 0x22220a8c27b0121 0x1ec424488a31616 0x3bc1ab83ff1196)))) (q (q (q (w 0x30408e81510192 0xec10d85bd0f9e 0x15fc2c18053002e 0xa643ba87390f26) (w 0x2e1c2e9403b8f26 0xa7a08ec0530183 0x30600182430182 0xb3c0a8c2d308a5)) (q (w 0x1abc41280c082c3 0x5c14b86b116fe 0xb1415c801100a6 0xdc01d82cf05a6) (w 0x191c09a86a88183 0x1dcc029818502ea 0x10fc12487ba826b 0x1dcc07d81010ece))) (q (q (w 0x7142e7878a838b 0xb4c54f819f026a 0x15ec16a868b059e 0xae401d82c50e2e) (w 0x26a01bc0c1006e 0xee3b988c5071a 0xec454813d08a9 0x1fbc45884890916)) (q (w 0x15fc2bd8583002e 0xee3b98793006e 0x1e141ce80b503c9 0x17f4275841b05d2) (w 0xa8c1a685d50e92 0x10fc3b381010376 0x1c5c09a803b086a 0x5142bf801100a6)))))) (q (q (q (q (q (w 0x1dcc5ef868b0f16 0x8a201dc57b0f26 0x138407c81a10336 0x1aa204dc57b058a) (w 0x19409e874902ee 0x191c366852900d2 0x66c11485710462 0x17c2bf80170342)) (q (w 0xec15c880f006e 0x84c00887730136 0x2a7a060c7930af6 0x61425040f984da) (w 0x3e40e982e10476 0xec15c80c10ae2 0x84c3c987730136 0xee01b857b0022))) (q (q (w 0x26e355869703fd 0x194324863503fd 0x1aaa04dc9750136 0xea060c64900ca) (w 0x2fec5784177852e 0x6140ba80c114be 0x5dc01d80370af6 0x203c15c80b48377)) (q (w 0x4c427581ff15e6 0x16d4412806f0006 0x1ac435781a71542 0x14c00b8a5f032e) (w 0xec01b857b0022 0x2d620981bb02ee 0x4a615281290ba1 0x2a8441280030486)))) (q (q (q (w 0x297c0cb86b10d5e 0x1ee407d80c90826 0x5c0bb80b5163e 0x17c2bd801100a6) (w 0x15c205ac03b006e 0xb4c06281778aa2 0x4dc24440c58532 0x9c1c8812105e6)) (q (w 0x5d42bf858309d6 0x48c21d817a804f 0x2e541188055041e 0x19241cb81391726) (w 0x1ce4013874b00d2 0x22ac58f8299018a 0x15fc2bd858302ea 0x66c01d803700be))) (q (q (w 0x412013c0b50346 0x1d2c1708299072a 0x30403781850462 0x26a062c19b0d56) (w 0xd22082c1a3162a 0x194028862711ae 0x1461098017117a 0x1a4c34a85c70d39)) (q (w 0x5c12e825f00a2 0x15ec5ef80530426 0x20940af82d30532 0x6144ba84eb05d2) (w 0x9c0628011020a 0x160c01b803b016a 0x1464fe869e804f 0x2d611882330d75))))) (q (q (q (q (w 0x219c07d80fd1079 0x5e43308681019a 0x1bd4170815f02fe 0x13ac4f78151002e) (w 0x1a7c00b80110eb6 0x297c01b8051016a 0x9c2bd803b0eea 0x1dd45cc8452818b)) (q (w 0xb8416986ba820b 0xa09bc775052e 0xba43b6882501ae 0x18f4034873f09d6) (w 0x1dbc01b801100a6 0x31408280170dea 0x9c2bd877514be 0x157407340278076))) (q (q (w 0x14cc5aa807a806f 0x185420b82a48077 0x20a2062c7d30c1a 0x3f43ae869f08da) (w 0x32409340e78202 0x5a40ac815700be 0x156c3ae81030d3e 0x1a042a785710afa)) (q (w 0x90c01380fb01ce 0x84c00880370e1a 0x142093ca7f0006 0x9e405a80c902b6) (w 0x15f402f82df0522 0xdc38682430ae2 0x84c53f80030022 0x566191814282a3)))) (q (q (q (w 0x20a43ae89dd06ae 0x14cc3e1849d0006 0x50a0adc517002e 0x1440ad847308da) (w 0x85c0a88527016a 0x17442df87cf0c2e 0x131c09382a50ba6 0x35c3b685330076)) (q (w 0x14c00b870d0486 0x29fc24e8003004e 0x49e1098011006e 0x13da0a1c4810aed) (w 0x123c44383570c16 0x10fc22883ff0816 0x68c0048435089a 0xb7c0e982350eaa))) (q (q (w 0xc004c015002e 0x4401b8a7f02a3 0x56e09382990426 0x63c0ff809d1419) (w 0x1f0c01d85850866 0x69c06b8af30a66 0x61411882330522 0x1274093801502b6)) (q (w 0x84c00b8a7f0006 0x25d204ec02700a6 0x23a412783570646 0x90c279849d01fa) (w 0x5c10980270f86 0x56e4008576824f 0x2fe41054127824e 0x13142a781270c96))))))) (q (q (q (q (q (q (w 0x14cc4b785851052 0xa5c0138213002e 0x13cc24e80150532 0x14c06b86a2824f) (w 0x17545a0804882f7 0x3f447482a506ae 0x35c342417f802e 0x90c093817b02fe)) (q (w 0x8ec14c815f00a6 0x274170817d030a 0x1a540e186c6824f 0x20420bdc0530c66) (w 0x5ea0ddc0150aae 0x61411d815f024e 0x6ec001809d05c2 0x202c0074127804e))) (q (q (w 0x49e01381270aba 0xa4c4a48b610655 0x153c0978a0912de 0x11bc212897b0aa2) (w 0xa043db849d08e2 0x2b4c0fa85a90a6a 0xa5c00b855d001e 0x3340e684d2825f)) (q (w 0x11a434f875d02f7 0x5643b641c388e2 0x17443e782770366 0x5c434080e7054a) (w 0x1d740bd869f02d2 0x127412181c31052 0x5c29a82010006 0x57c01380530426)))) (q (q (q (w 0x1aec0d182990cc2 0x39a0acc291052e 0x17143e982a50712 0x5c606882431586) (w 0x7960b4868104ca 0x10d421083ad0eb9 0x1b7459e8585073a 0x142105c5570a62)) (q (w 0x5c4467868102f2 0x1a7c10580030486 0x5641ab80d103ca 0x1aec330812f0e1a) (w 0xa5c1488299024e 0x5c04e82e102be 0x9c00880530426 0x276223857480a3))) (q (q (w 0x4f459e89d300e5 0xffc4ab4127802e 0xdc004412f86ae 0x17dc352823b02b3) (w 0x1a1c12c864302ce 0x113422887dd110e 0x1cb400880530426 0xa6433380150ef2)) (q (w 0x1443b781bb0006 0xe5c0ac4179804e 0xa6400a81750476 0x82e0b286c682b3) (w 0x82c3218185072d 0x5e40ac86a5019a 0xa640dd86670006 0x1cb43bc876f002a))))) (q (q (q (q (w 0x44029821300a2 0x6145984051804e 0x2f3433a4159802a 0x5c21f84510de6) (w 0x4940b1801c82f3 0x84c00b88bd0c62 0xb840078008803b 0x5f427f840f07fe)) (q (w 0x2cf4001801d0cea 0x1e642e0859102f2 0x540298213117a 0x1bb437a81590c62) (w 0x5e602880170dee 0xa640dd803702a1 0x5640bc86930476 0x14437b86ed0dea))) (q (q (w 0x9c0088213002e 0x1bcc07d87e2806f 0x1bbc03484b70b9e 0x18c4349817503fe) (w 0x1ba433a8159003a 0x1bdc37686f50df6 0xb5416282b9002e 0x2864021401d806e)) (q (w 0x122420783ff0f46 0xa640214051802a 0x6ec028843f03ee 0x275453782d5058a) (w 0xa0a028c1ff002a 0x173c3e680fb0fc6 0x1a9434a809b0d32 0x14c10981ff00a2)))) (q (q (q (w 0xdc16282b9004e 0x54616d803680a3 0x35c3bb85330f85 0x127c3bc88250006) (w 0x440298213002e 0xa7a0bcc01d004e 0x14c0018243023a 0x8ce56388248417)) (q (w 0x82e0a089750415 0x82c04282db03fd 0x7415c80270426 0xdc16981790466) (w 0x2160a080150022 0x3ec32a855b0f79 0x2c40b185f7049e 0x1c1433b863300ca))) (q (q (w 0x7416a82c500a6 0x2140a0803702f2 0x14414b81a6810b 0xb3c0bc808502a2) (w 0x1ea028c03705a6 0x9c02984c7042a 0x1dbc02980d70eda 0x90c14f85d30b7e)) (q (w 0x1274028870d0d76 0x4402982330006 0xb1416782d30572 0xda028c01d006e) (w 0x35c394407b82c2 0x1dda042c0530e5a 0x2140ac877901ae 0x1ec028801d00a6)))))) (q (q (q (q (q (w 0x1f0c5ae8158803b 0x13cc24e801d0a66 0x1440138213002e 0x8cc001401d80f6) (w 0x4401b82d3003a 0x67c0d18a9e803b 0x1741514037834a 0x14c09a81c500a3)) (q (w 0x9c0fa8717006e 0x1dcc2ab8bdf0d16 0x740a285390f0a 0x1ee57f814480bb) (w 0x1ec35481d30475 0xae42d985bd0f9e 0x1e141ab81b300ba 0x14c00b85390a76))) (q (q (w 0x161400e8773028a 0xc3b98557002a 0x1e6a02ec01d004e 0x12b203dc5570a46) (w 0x181c20d827b07aa 0x16ec2de882d0f9e 0x1e143b381b30b66 0x98c21a843f06ae)) (q (w 0x5c0e287df0402 0x155c00a814500a6 0x7d403d8a9f0e2e 0x743b98037004e) (w 0x1ec5ef868a80f7 0x1ee00e85570ee6 0x1a2c354877d0161 0x6140be81750c8e)))) (q (q (q (w 0x7d43b9805300f6 0x174001801d004e 0x12440e818080bb 0x34c3c283570a7e) (w 0x86c0a581b30192 0x540a28053002e 0x1ee00e80370ee6 0x1d241ca82570dc1)) (q (w 0x61403d805f00de 0x164458082af0c8e 0xa942e985d50b7e 0x1dcc01380530efa) (w 0x17438b8243006e 0x1be00e868b028a 0x1ee407d80c90251 0x90c029805f163e))) (q (q (w 0x440cd81e70e2e 0x1dcc0a2805d0426 0x1d9a03dc11d003a 0x2160e281010ab6) (w 0x1aa40ba807b054a 0x1dcc029868b00de 0x79c38b8243006e 0x17410980110336)) (q (w 0x67436b801d028a 0x13cc00e8773002a 0x16ec2d9407b80ba 0x1e141218493018a) (w 0x156c4b787170ece 0x84c00b85790aba 0x1e2c0a2802700a6 0x1ac02e84f3093a))))) (q (q (q (q (w 0x1ec00e8773002a 0x3e4136852a80d7 0x13cc03585710ee6 0x7403d8b8100ba) (w 0x1aa40f8806e80bb 0x1740c1817d02ea 0x743b9807b1702 0x760088213002e)) (q (w 0x5d406080530151 0x17600e8775030a 0x1a3433681090e31 0x1b2c15c82d10582) (w 0x225414b829905c2 0x74048879300a6 0x8c4209406b80ba 0x1ee0b285f680df))) (q (q (w 0x192403d82990cd9 0x1e4c029806b00de 0x42a035c01d0122 0x1a43e685970882) (w 0x8341e581210e96 0x68c1688b3f05c2 0x1ce43c980530826 0x1ac355846700ba)) (q (w 0x127203dc01d0eea 0x1f3401d8597152a 0x14c10980170062 0xee00e8793004e) (w 0x2a5424e88fd0061 0xec11d82c10086 0x154c17981b900d2 0x122c1f983ff0a96)))) (q (q (q (w 0x9c10988b10912 0x1aac233805d0e72 0x1ec046877500d6 0x104c0d187930532) (w 0x295410b403b803a 0x95c184805f07b6 0x21e407780430702 0x102c23f89a906ae)) (q (w 0x84c00b83f307fe 0x1ce43c9802700a6 0x743ba846700ba 0x17542d280bc8153) (w 0x1da415186250696 0x1b2439b8719101a 0xe7c2fe84c88163 0xd4c1fa85d500c2))) (q (q (w 0xa8c2e786250696 0x1c6440687690162 0x12d41ab80ef0d92 0x22fc518839b077a) (w 0x1a343c68053002e 0xae433684350406 0xb04054848d1212 0xa6420981a30076)) (q (w 0x174046807b0f26 0x1dd403586ab08ce 0x14cc3c34061803a 0xd541ab858514c2) (w 0xccc19e806902de 0x2c62dc88790e96 0xb04054848d00c2 0x1ce40488027002e)))))))) (q (q (q (q (q (q (q (w 0x1ac355846700ba 0xa6403d808d0eea 0x7420981a30f26 0x5c05840618076) (w 0x1ce40488793004e 0x104c0d1807b011a 0x119c02e848d0076 0x743ba806b0d56)) (q (w 0x6ac0d8804e8163 0x1f3c2ce827b011e 0x16f42e082bb0142 0x1fc10b85cf032a) (w 0x26541b0838b00be 0x240c02685110962 0x3bc42080030a62 0x1c64406876906ae))) (q (q (w 0x12d41e686c90e6e 0x2c445f8a310736 0x5c0548909091a 0x244013801100a6) (w 0x1ac35584670f1a 0x104c0d1808d0eea 0x19b40b3803b086a 0x1ec34687930532)) (q (w 0x14b2026c05d003a 0x119c3c9813f064a 0xc43a5407f8eea 0x11fc2a988f307ca) (w 0x66403f83f307fe 0x158c45f89d1022a 0xb415881cb0222 0x18421b804d085a)))) (q (q (q (w 0xa4414c81a30076 0x4410980170826 0x17439c8793004e 0x1dd403586ab08ce) (w 0x4603d808d003a 0x6940cf81a30d95 0xb602f87cc804f 0x2c7a018c01d0825)) (q (w 0x165c01688ab0246 0xe641ca88790e96 0xa6410780550686 0xc45ca82311726) (w 0x9c09c839700a6 0x119c39c80110c92 0x1e4c02e806b0d56 0x1e4c14b801d0eea))) (q (q (w 0xe8c36c4011803a 0x1c8409780d1061a 0x1c6c12482430366 0x139c39c80030e52) (w 0x136453d858309ca 0xbc400887050f6a 0x1bb4176801305de 0x14d41d04013802e)) (q (w 0x4c39c8015001e 0x1ce2009c2eb05de 0x4432c80130ab2 0x12c40e880968027) (w 0xb841f48207041e 0xc1c56c82310786 0x260420984cb03ee 0x123414b85870972))))) (q (q (q (q (w 0x9c1ff84891146 0xae440682a0803b 0x8c42e282e10fa6 0xe6c209849504f2) (w 0x1224451848d1302 0xc0488243004e 0xc60728090805b 0x10d45968bc71081)) (q (w 0x2440018489005a 0xc201dc769004e 0x3bc3b4803b07e6 0xc38c801d06ae) (w 0x159c2b285590abe 0x5c2be85790af6 0x25fa00ec0130022 0x21d4152834703b6))) (q (q (w 0x1222018c24309e6 0x1b94233801f165a 0x404081868d0d56 0x17f43e9803101f6) (w 0x104c13c85cb0b8a 0x84c12180e507e6 0x9c04880130022 0x7a018c0ef07a6)) (q (w 0x40c34686ab0dca 0x1e1a00fc0fb0202 0xb840348a9b14c2 0x84c37282d10c92) (w 0x165201dc0910022 0x271c427804f069e 0x61c0d882410472 0x204c5b185af020e)))) (q (q (q (w 0x1a4355814702e6 0x84c324804302ce 0xf4c14e87690122 0xf72021c68d0e96) (w 0x18242f984af01b6 0x208c2e485cb046e 0x1e1c0d9830d04f6 0xb8415c8207104e)) (q (w 0x7c01d80430462 0x24410984130406 0x1d2c07783d3053a 0xc400185311282) (w 0x7e00e80110ed2 0x364052833d113d 0x1224246894105f2 0x118c29a83ff12e6))) (q (q (w 0x75c0f984128063 0x26242fa403b9282 0xec3a5830d07ba 0x44013803106ae) (w 0x1e1c04881b3002e 0xd5c00183a301de 0x4400980270062 0x10dc49d403b802e)) (q (w 0xb0415b404d802e 0x119c02682c3057e 0x1fec299882b052e 0x1da401380110076) (w 0x17240d987e48077 0x1a441382790f0e 0x1bc1588649046e 0x1d2c06f82e1086e)))))) (q (q (q (q (q (w 0x1c6401d85311282 0xc41ab80ef003e 0x4400b8091004e 0xca00fc01d0026) (w 0x2d1c47089d508fe 0x14c428d8291093e 0xce00a8017054e 0xe42c688ed128d)) (q (w 0x7f4071809b0c56 0x17841b282d503b6 0x102c4438357001e 0x84c00b83f307fe) (w 0x740198003175a 0x27540ff81590022 0xe6009801f002a 0x228c0068acd1785))) (q (q (w 0xcc2eb8039052e 0x5444b8011175a 0x7c0098159003a 0x2417040398426) (w 0x84c01c82d3022e 0x56400880330006 0x217a004c01f0026 0x6cc15c82430202)) (q (w 0x1ddc17a81970d62 0x1bdc3f7880f0ebe 0x69417f819f0346 0x2eb401980030012) (w 0x4400b801f002a 0x15ba004c01d0026 0x7e2518027087e 0x122453787a31391)))) (q (q (q (w 0x10fc222815903fe 0xe600f84610066 0x19241ed80690be1 0x6e41cb83f3061a) (w 0x16c3a5403b8912 0x96459486490242 0x21e421e843b0816 0xc41ab80ef0076)) (q (w 0x7c01c80910f0e 0x5c00484611762 0x2600e80130022 0x1994313805b0cb5) (w 0x545d6815903fe 0x194c02483570cda 0x5c00980090cc6 0xdac13c40098022))) (q (q (w 0x3c2d686550f9e 0xd5c07180651342 0x189c325864d0cda 0x5c32986570092) (w 0x5d40be818502be 0x2eb400840138012 0xc5618718803b 0x1f3c066826f0ff6)) (q (w 0x1aac06681490b5a 0x57c008801d0182 0x4c0048175030a 0x1aac066810e803b) (w 0x1040c940318c92 0x277c497843f04a6 0x14d41ff880b0522 0x5d40be8017001e))))) (q (q (q (q (w 0xee00885590012 0x2f0a024c01701e9 0x2ac056813b03b6 0x14f452082fb0016) (w 0x15fc2ac80171196 0x175c00884e712ea 0xc401d80490486 0x6140ba801d0026)) (q (w 0xffc001800902be 0x25fc0ed813a809b 0x46c17d800b06ba 0x90c4ba8017076a) (w 0x264c27380030092 0x203c093804d07fe 0xc400885590076 0x6140ba8013003a))) (q (q (w 0x283c2bf800902be 0x7401880110ab2 0x57c0c281750026 0x1564507404d8012) (w 0x1562ac857480a7 0x145c300405b8022 0x14c02d84350ae2 0xc026835701c6)) (q (w 0x5f400b880f024e 0xc401d80490ab2 0x15fc0af801d0026 0x240ba81850022) (w 0x1a8c401892c809b 0x132029c7430c82 0x293a026c00905b6 0x14a02dc1b314c2)))) (q (q (q (w 0x5f402d8a270f3e 0x181400b880b06ae 0x57c01885590b0a 0x5d40c289750022) (w 0x156400b880b01c6 0xc401d804d0022 0x6140ba801d0026 0x172a029c00902be)) (q (w 0x267c13e869d012a 0x2f2c0e685410366 0x14c18184d9068e 0x38c30280030486) (w 0x202c2c281bb06ae 0x15640be8017009a 0xc401d80490022 0x6140ba801d0026))) (q (q (w 0x24b200ec00902be 0x175c18186ef156a 0x6f40ed80fd0022 0x5c37486930c62) (w 0x221c29880728063 0x28a024c51b05ee 0x32c12380bb074e 0x8f4150404d81fa)) (q (w 0x13437940538576 0x1bac25281ad0062 0x1ba40de81e303ba 0x84c45e86310432) (w 0xc600180170d26 0x14c0188bad0df1 0x1f4c2df80490006 0x3f42d585ad0b5e))))))) (q (q (q (q (q (q (w 0x156401d86e90ca2 0x24433a8693117a 0x5c00e86f70dda 0x6140af80110426) (w 0x4c004817502fa 0x10c4c58718803b 0x104c4fc8203046e 0x4c0af801105b6)) (q (w 0x118c1ab84650afa 0x6140608091002e 0x1a34230876901fe 0x7400a86ab02fa) (w 0x1e4a004c00902ea 0x27ca009c009002a 0x1e4a00ec0cd02ca 0x9ac34540318012))) (q (q (w 0x1d9c22880cd0206 0x9b445b8573028a 0xee16780110ab2 0x3ec0af83490289) (w 0xec38b8849112a 0x1aa201dc0110ab2 0xec33540438476 0xee16780090086)) (q (w 0xa024c0090cd5 0x34438b828b03f6 0x1adc1f98357001e 0x1d9c543868b04b2) (w 0x10fc22484510fba 0x4c00b8435089a 0x12416781a50342 0x2e3c0c28009028a)))) (q (q (q (w 0x136018803b0426 0x22c42bb88831625 0x240268489118a 0x61416781a50026) (w 0xc401d8213171e 0x3a01dc0090e6a 0x14ba026c55900e2 0x17fc1f9839314d2)) (q (w 0xe8c34584c90516 0x10d422889c501a2 0x15cc00183570ece 0x98c2c28071116e) (w 0x1cd4109801701f2 0x15645c081a50342 0x13438b84e50092 0xec0a281b30f0a))) (q (q (w 0x2400880130f26 0xee00b80090536 0x44018801312e1 0x1f0421a806c8093) (w 0x14643b381030746 0xd5c13785590006 0x5940a485ab0092 0x1c5c0ce8017019a)) (q (w 0x1940468013009a 0x2401d80310086 0x61417040438022 0x51433580430c8e) (w 0x10e01d81d30012 0x1260a280851041 0x1aa403281cd0115 0xc068804902ea))))) (q (q (q (q (w 0x5c4b8826f06ae 0x4c0268717033e 0x1a2c15c81450cd6 0x24323804305aa) (w 0x14e008803b0062 0xd5c00180d10091 0x112424488830da2 0x14c0c280350602)) (q (w 0x10c15c82d50d16 0x13438b866b028a 0x2439a8013002e 0xec0cf819b0022) (w 0x63425540438062 0x4426785990b4e 0x90c11c818b0366 0x172430481dd028a))) (q (q (w 0x5140d981c904f6 0x1e140d9882300a2 0x21415c81450086 0x5c44e82c50e2e) (w 0x67c0ce802f0d16 0x14601880090076 0x24fc16683b10c59 0x14e3e3853b09ce)) (q (w 0xc43487e50ba5 0xd5c3dc805f00a6 0x32406680d10d52 0xb1438b808500a2) (w 0x4400b889d0572 0x1e140d9819f0026 0xbc34581450086 0x2401d819d0062)))) (q (q (q (w 0x191c00e86a88027 0x6cc009818502ea 0x10c00481450f0a 0xa54004c0090cd6) (w 0x2e040c182e08027 0x27c1ab401d8f26 0x5c11a8a610aea 0x4c5c082e10426)) (q (w 0x15640a281830f0a 0x23c43a4864700d2 0x2401b87930302 0x2eba009c0110e6a) (w 0x84c00e82351536 0x1cd400480370302 0x1e4c00a8013009a 0xa6400482950022))) (q (q (w 0xa4435d40098012 0x25d4067869e8027 0x25240b486e5003b 0x4dc2ba8551008a) (w 0x15640d082d3168e 0x1db40d9853513ca 0x1bd4008877512e2 0xbe07880170012)) (q (w 0xbc009c2970025 0x10447f402f8012 0xbc14c86608063 0x24009402f8012) (w 0xa640618b348077 0xd9c005804b08b2 0x15d4292897f11ee 0x6841698b47040a)))))) (q (q (q (q (q (w 0x279401780310076 0x14d400887750ab2 0x241c386400b8012 0x25fc053882d068e) (w 0x19cc0a481db0b56 0x10d405a89750d1e 0x15642b885750a4e 0x1a7c06680110eea)) (q (w 0x2433080170dea 0x2de43ae877502c2 0x11bc23880e10012 0x734386402f8016) (w 0xb5416282850c22 0x1bd434f80cd0eea 0xc60048661002e 0x1c3401dc1f308ad))) (q (q (w 0xb84009815f0386 0x1984001802f0062 0x2de4070847108de 0x5c37a80110016) (w 0xea005c0090eea 0xbe5a3851b002e 0x3740a6888f0331 0x1a7c1ce85d907d6)) (q (w 0x164430a8b0109f6 0x90c13b85cb0b8a 0x111c340802f0e1a 0x146c2a885750006) (w 0x4c3308b470a2e 0x156439282e10532 0x1db40d985350eea 0x2c23480111762)))) (q (q (q (w 0xbe00b80090dea 0xc600481610ee9 0x66414c892b0039 0x109c1ad85d90112) (w 0x100c009820512fe 0x29fc2938443016a 0x203c01785710aea 0x24e43b681b30062)) (q (w 0x14d400584691762 0x1c9400b86f50426 0x4400487750ab2 0x84c11880988017) (w 0x5c00583570012 0x1a7c0828098803b 0x74170815f103e 0x1bd410985d70606))) (q (q (w 0x3c386801706ae 0x146c00181a10016 0x15d42238681168e 0x1dd416980110ab2) (w 0x57c40f401d8012 0xf2423682e10d3e 0x111c340801d175a 0x1c3400b83570dea)) (q (w 0x15642ba800b001e 0x2d1c28d800305a6 0x7600487750022 0xd1c4da820512fd) (w 0x132420c869f0d02 0x277430d85fd0a06 0x10d400e875d0746 0x145c28d85750006))))) (q (q (q (q (w 0x156437a82d3168e 0x1c3400b83570022 0x243ba800b001e 0x243b980090026) (w 0x2e2bd85748013 0x15c11480551499 0x2c49787730012 0x2c13685768017)) (q (w 0x2dc01181908017 0x7ec11480c703b2 0x1f1c07487350fba 0x5c11387b30446) (w 0xdc24184490902 0x6a421a803f073a 0x8dc0af80ff10ce 0x1c5c1218003023e))) (q (q (w 0xfdc2d687cf04f2 0x1a2c005843f0ece 0x60c33580cd02fa 0x1aa4004805705c2) (w 0x460a287730476 0x442bf85db0a29 0x1c5c12180030aae 0x3fc21a803f073a)) (q (w 0x1f3c13c823702be 0x10fc3b383f70b5a 0x3340be868b0016 0x15c17081830cd6) (w 0x8ec35481450012 0x2ae40f040118ee6 0xac2ae8253021a 0x1f3c13c82370022)))) (q (q (q (w 0x1d9c06683f70b5a 0x51433586a90d16 0x2c2408449087e 0xb8411d818302fa) (w 0x2e3b9800900ae 0x8ac1168a3f153d 0x4600480570016 0x8b454f857b1471)) (q (w 0x2402b800b0456 0x8b455c8a9e803b 0x742c2800b0456 0x1dcc00a800900ae) (w 0x21fc4488120803b 0x15c1a3834d0e92 0xd5a011c0370012 0x324068815707e2))) (q (q (w 0x10742ff85cd1586 0x114434581010046 0x29d42bb8435089a 0x5400b817504da) (w 0xa3c3358037028a 0x1dcc115822d153e 0x1e2c2bc80110e2e 0x1d9c2ab80030ab2)) (q (w 0x15c005801d0ab6 0x73446340238012 0x1d9c01186a9019a 0x742ab855b0006) (w 0xa3c33580110e2e 0x8bc0a28647153e 0x15c005822d0456 0x10540ea400b8012))))))))) (q (q (q (q (q (q (q (w 0xa740a081250c56 0x760758ade8023 0xfcc1ff89bf06ad 0xa440cb86b08047) (w 0x8bc11582970022 0xa6400e8a7f0006 0x4600480570016 0xa445b5845109fd)) (q (w 0xae00a800b052e 0x193c57888c70d61 0x3c2fa83930522 0x4401583ff0046) (w 0x8ac14b8017003a 0xa6453f8003045e 0x3e00480570016 0xa5c00b82910d5d))) (q (q (w 0x2402b800b0456 0x15c1158013001e 0x1c32007c00b0012 0x15c279817b07ce) (w 0x4600b86f50012 0xe743e7895f0db9 0x1c3426983ad0b5a 0x2cf43db8435017e)) (q (w 0x4400185570a36 0x1aec37a8661019a 0xa641488297002e 0x3c170815f0016) (w 0xbe53f800a8023 0x15c3db8549155d 0x149459c40318012 0x26aa01dc0150ad6)))) (q (q (q (w 0x11342418119142a 0xc401d85770c3e 0x1c1c27782230f66 0x1c143198023152e) (w 0x1c4c33b82450d62 0x16b40e681a90fe2 0xa5c00e831d10ce 0x540af82990522)) (q (w 0xf9c1638003030a 0x5f40058017005e 0x15c00782e10022 0x1552011c1410012) (w 0x120c08c8a151356 0x7b42bb844d0902 0x13bc00a800b052e 0x15da020c00900ae))) (q (q (w 0x104010801b0fba 0xa4435786ed0dee 0xa1c37784ef052e 0xb84008817d030a) (w 0x8c00b800b001e 0xea00dc00900ae 0x1bdc2bc801b0aa2 0x61414386ef0dda)) (q (w 0x3c170801102fa 0x6e01180170016 0x6c55780310609 0x8c35782870dde) (w 0xa44008818502fa 0xa5c00b800f05c2 0x3e005800900ae 0x2402b85fb155d))))) (q (q (q (q (w 0x17ec00540118016 0xa241bd870a8037 0x8e00b86f30cfe 0xbc1f38003141e) (w 0x2c14c800f002e 0xc6004805717be 0x8a021c2910015 0x10c35c880702fa)) (q (w 0x155c2ae855b0006 0x2c14b82990062 0x8e007800900ae 0x1c3458081cd04c9) (w 0x1bd414c8661019a 0xc600b800b0046 0x2402b81eb017d 0xc404e86808087))) (q (q (w 0x156c52f86bb0086 0xa5c00780230eba 0x8ac35d400f8016 0x15c14b8291136a) (w 0x247c3f340238012 0x6a41ab8221029e 0x2b0c13b80c901a2 0x187430c85cd0f92)) (q (w 0x5b433080170dea 0x662018c00900ae 0x1dc0a78153016e 0x1db427681bf044a) (w 0x13e427d8493073a 0x14942a880c70062 0x5b40d087250a2e 0x2402b822b100e)))) (q (q (q (w 0xc600b86f50486 0x9dc0d48a1b0445 0x5c37a861d0b9a 0x11600480570456) (w 0x1daa025c30d0e7d 0x55428783f907c2 0x150c25d814f02a6 0x286c1118021044a)) (q (w 0x68401187250aa6 0xc1413f880702da 0x8ac0058017052e 0x21d2026c00900ae) (w 0x1d742fe817101aa 0xfbc4cc85cb06ae 0x13140a9815504ee 0x8411281a90052))) (q (q (w 0x1c9437a80e70446 0x68c01186810ede 0x114403816d0cc2 0xc142aa800f0d3e) (w 0x15c1158017052e 0x12a2014c00b0012 0x2b0c2e486090096 0xe741f4835701a2)) (q (w 0x132c249833709fa 0xa42c184ed0eda 0xc4022804d0aaa 0xc24e825b0486) (w 0x1c34011876f0dea 0x201c0b686610342 0xc14007869f04fe 0x8ac0058017052e)))))) (q (q (q (q (q (w 0x2c53f800900ae 0x17f456a841c8053 0xa944d485d510fe 0x10d43ca875d1292) (w 0x286c2bb855b01ce 0x1c942a8854b0f6e 0x68c01186810ede 0x90c0ed800f0d3e)) (q (w 0x2402b8a7f0006 0xc600b800b0dea 0xe740418ad5083d 0x3240d483eb044e) (w 0x17f43e78ac304ee 0xa943ae85d50ba2 0x14d40e180e71052 0x1a043b781e506ae))) (q (q (w 0x19840af822b0046 0x2402b880702da 0x1bd4121800f0d3e 0x572011c0170016) (w 0x164c56182a501f6 0x124c27c861d0b9a 0x286c10e876d0a2e 0x90c018802309da)) (q (w 0xa40ed8a7f0006 0x15c403816d0cc2 0x1dbc00b86f50012 0x2c386800f0d3e) (w 0x1aea011c00b0026 0x8c2ae8a5f0086 0xd5a011c00b052e 0x2f2c0958337114e)))) (q (q (q (w 0x5f445b8555111a 0xc20886950486 0x4400b8693005e 0x5d40bb89930d46) (w 0x13b4005800f100e 0x6c01180150b0a 0xfba008c00900ae 0x2b0c06480e31346)) (q (w 0x187430c85cd0c12 0x5dc008851709f2 0x161427686a30926 0x2c14c80150036) (w 0x104434a82430d4a 0x5d4349802f0006 0x8c0048057100e 0xd5a008c017001e))) (q (q (w 0x71c09580050236 0x2402b80170d46 0x77c2f28a22800b 0x12f425d81a90612) (w 0x153c01d8699000a 0xa6400a82970a4a 0x61411581a30016 0x90c24e86970d4a)) (q (w 0x15e400b86930006 0x104434a8bcb0af6 0x156c34e817d005e 0x201c0ba800f0022) (w 0x6e011800900ae 0x5d400784c502b5 0x8c0048057100e 0x442bc801b0aaa))))) (q (q (q (q (w 0x10400240298016 0x6c01480211326 0x2c14c8015052e 0x90c0c2822b0346) (w 0x15e400b86930006 0x442ad8bcb0af6 0x3c01784110d2a 0x15c403817d02ea)) (q (w 0x50a002c0230012 0x15c40380050aa2 0x16011800b0012 0x14005800f14e5) (w 0x10d414582f4801f 0x22dc2bb80d10d72 0xffc205855106ae 0x1f72008c6af07e6))) (q (q (w 0xd5c29a89691616 0x10fc35c81010a9a 0xac244848d086a 0x69c35786b10022) (w 0xa44001864f032e 0x14007817514fe 0x5c01180150532 0xdf2002c00b052e)) (q (w 0x5427189d50072 0x69c4c38acd05be 0xa4412a80131542 0x15c274800b052e) (w 0x142ac880f0012 0x24c1b380588017 0x7e426f85750266 0x8ac0f782250422)))) (q (q (q (w 0x13a42ac800b100e 0x160048057000a 0x622005c43f0ee5 0x2402b80470106) (w 0x1416282d50572 0xb6c002400f80be 0x4042a683568023 0x1ae4327880b0006)) (q (w 0xcc5b586af0d62 0xa5c14c80130072 0xb3c16a82d3002e 0x143d48435058a) (w 0x15c00884e90ab2 0x14e43c2401b8012 0x2db43a48003162e 0x1f2430b808306ae))) (q (q (w 0x17440c484910936 0xa8c02f84d90ba6 0x21411381db001e 0x1d9c0e78a13006a) (w 0xae401b8b810d16 0x4416282d505a6 0x156400287a90016 0x276c37f844909d2)) (q (w 0x6c0048057002a 0x141628717002e 0x2e00d87730036 0x76c2ac895d0add) (w 0x7343e980030546 0x33458080fd0b56 0x1bfc15c81750d52 0x1a2c00b801513b6))))))) (q (q (q (q (q (q (w 0x19ac162871705aa 0x1fbc5018773052a 0xb4c27485590016 0x2402b8005059e) (w 0x2f0429d8270801f 0x1aa4041807514de 0xa8c2ea85911602 0x73c509822703b6)) (q (w 0x3c458848b010a 0x1bfc34587170cd6 0x1dcc00a829513b6 0xb5415c80170e6a) (w 0x2c3f78a03058a 0x15c16984e90ab2 0x95400282cf0012 0x14169800b0fde))) (q (q (w 0x1564004805709d2 0x21a43e888748017 0xc1a383570202 0xcc26c880b0d72) (w 0x1abc35886bb0072 0x6d45c08b7f16d6 0x1564005822d05ba 0x2402b801709d2)) (q (w 0xb3c16a82d30572 0x12005c005058a 0x224c244400f85b2 0x8dc4354011802a) (w 0x21a415080030037 0x40452c85ff0b26 0x10d42b6843f0d72 0x69c16a8b6b0572)))) (q (q (q (w 0x13bc098800b0c06 0xb4c167800900ae 0x5d40084023800a 0x1c0ac8221010e) (w 0x1fbc566818f001a 0x15c2bd84ef0046 0xb4c0d3800f0012 0x2d92003c005059e)) (q (w 0x2bcc0ed83a30202 0x14cc18283570d72 0x5c2c28281003e 0x180c16a8b6b002a) (w 0xb3c1698a030016 0x15c0dd8003000a 0x9441ab400d8012 0x2c3435c83f307fe))) (q (q (w 0x198c121800d0ab6 0x6ec50180030f96 0x2402b8017000e 0x3c00282cf05a6) (w 0x7043a44007852e 0x363c286470d52 0x1aa2007cb810009 0x1d9c316834d0b1e)) (q (w 0x22c45e0897907c6 0x1ed443586130912 0x2a0417482c5002e 0xb6c1778557002a) (w 0x13bc3a4800b0f16 0x191c0b3800900ae 0x19ac00282d50d16 0x21b400683568023))))) (q (q (q (q (w 0x4405780b30766 0x21401a864702ce 0x1a2c488866b09de 0xbbc1ce82db149a) (w 0xb1416a82d3002e 0xa540cf800b000a 0x15c5408007001e 0x362ab80150012)) (q (w 0x184c35982cd0259 0x142c28a893d006a 0x24442bf84ef027a 0xb4c00b82db149a) (w 0x67c00282c505aa 0x2402b8a8105d2 0x340058557002a 0x36003800f052a))) (q (q (w 0x1aa400e80fd11d5 0xb540af81750d16 0x1c0078295000a 0x287a008c00d0006) (w 0x3443548357127e 0x13bc02480c9003a 0x1a2c335857f09da 0xae400b8011149a)) (q (w 0x2c00282c505aa 0x3c14a819f002a 0xc0048057000e 0x124c41f4011801a) (w 0x13b4042878510d2 0xb6c526868b0f16 0xb5415c800900ae 0x67c0058005058a)))) (q (q (q (w 0xc1218007001e 0x1e008839d001a 0xb4c00380130ee6 0xa5c0a24007800a) (w 0x1c16782d30d5e 0x1ac2003c005002e 0x1c16782d3052e 0x1c38b8005058a)) (q (w 0x1e4c002c005058a 0x104a005c299000f 0x2402b800d8456 0x943dc400f800a) (w 0xa5c00b822113fe 0x46003800900ae 0xf641b186c9077d 0x1dd400383f3110e))) (q (q (w 0x59c00280270e72 0x4e2f982e70b4a 0x2fdc5378a9508bd 0x4c451848d0912) (w 0x6a410f827b0b96 0x119c0ba8091000e 0x1d4324868d0eea 0x4e002800900ae)) (q (w 0xc3401683f31011 0x14543c3836d0006 0x15ec27684e90bb6 0x3741ab80130446) (w 0x119c04880c9015e 0xc1413f874b02d6 0x80c0038017052e 0x8ec1608719100a)))))) (q (q (q (q (w 0x4403e80770332 0x15c3ba81750826 0x5600287390012 0xc01683f301ed) (w 0x176c28a87870f1a 0x88c2bd84ed09d2 0x232c1ab80d10026 0x21b408980b30ed2)) (q (w 0x1f403b8199002a 0x201416087190022 0x1d2c20983050406 0x8ec0b5827f052e) (w 0x244355817508ce 0x5c3ba87390cda 0x1c002800900ae 0x2142005c00f0016))) (q (q (w 0x6bc0db81e916c6 0x17c3c3878d0e96 0x90427684e909de 0xa8411182210472) (w 0x1f4c0d481870546 0x2c0407e85ab10ce 0xb0434689270e32 0x19b400e8203100a)) (q (w 0xb8414c84130572 0x504003800900ae 0x1404887750016 0x13c0f4803c8023) (w 0x8e41208b63109e 0x6bc0db871901fa 0x62c11b827b0562 0x16ac2d688cf0f9e)))) (q (q (w 0x1e343a5801900ce 0x842bd84e909de 0x104c14b82db0406 0x57c0048057002e) (w 0x2c0c1801d0cda 0x1c0be868d0122 0x1dd400881850c92 0x522009c0050f0e)) (q (w 0x8940d4805f0fda 0x7400984ed0446 0x15c008815f0306 0x2443ba800b0012) (w 0x2402b800d000a 0xb800a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,370242004575319980506103104027675794194442),(1,1982578),(2,253),(3,248),(4,47),(5,170),(6,16912883887),(7,177),(11,183),(13,9003105614084372291635),(14,1013393482733314071),(19,2064613),(31,27808651527870649867649046),(43,1425454),(49,1504258905692315655),(60,1094501718145327279),(64,8781582520977380917383),(72,2064438),(116,963870386419859607),(118,601707171703533287597978271930),(119,138548666359831),(143,981886983952629915),(144,8412728724089973891266),(191,4563918512427253807358662511157277),(285,123707676033183),(372,15705358563),(396,34758794277436310381862934),(427,14362787926),(479,3122224120979725492973903998570490187282038801),(516,145657968455103462798015726197864738906118),(521,2064556),(539,1121521664158687392),(588,70730683838633239379574991),(715,1135035763588194379),(717,3481873),(720,3449113),(742,3547447),(774,3416427),(925,15101321294),(996,3481935),(1003,138548264124550),(1032,1126036812349685982),(1039,34759827313132030967144477),(1046,3416411),(1063,163425918870881067947998134278),(1066,1026924081214480544),(1073,225331384312115152915699851293),(1075,2029313002488157388822),(1091,9187505493132019597506),(1094,9187586568371545243848),(1133,10551803339584254976022),(1176,2914900832664401690641),(1244,27808651491856696255627278),(1274,138555176984791),(1282,76169927378906319505580058),(1344,1126033513009365167),(1351,1135033563759697991),(1355,3948013102772724670481),(1367,1126035161874030767),(1408,10551803352778528759833),(1537,104581381609640746623402010)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1640671 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x2c008c2070825 0xd4c0004013800a 0x124405c84d501e6 0x22341d784c307a2) (w 0x2041de851d0fae 0x1d2c090839106fe 0x89c3b4805f152e 0x192439c857b0ac2)) (q (w 0x62c0f682df030a 0x1684306817f0482 0x6a42d7859b0b5a 0xc298815f10ce) (w 0x236c2d587370632 0x24414c801d0cda 0x1e340ba86ab01fa 0x5f434681db03de))) (q (q (w 0x1c0138013086e 0x104c0f587190eea 0x1400480570016 0x1e1c03184088003) (w 0x2abc540874b140a 0x61432484870002 0x57c433817f0406 0xc29885af0f92)) (q (w 0x19b446d87370632 0x3f40488299003a 0x7bc3c681750d56 0x10dc0be868d03b6) (w 0x1dd400380270026 0x2c20981eb0e32 0x6002800900ae 0x119439d85971409)))) (q (q (q (w 0x56002877508c2 0x2a3c17480ed06ad 0x1d2c601893100f2 0xc4168649002e) (w 0x5400084350632 0x7433688db0b56 0x7ac38c80fd0122 0x104c0f7817d0d1a)) (q (w 0x10dc0c281750d56 0x4c14c800b004e 0x15c00380050eea 0x6dc42740198012) (w 0xf3c063401f835e 0x1e1c24c80e9016e 0xfc1a9839d003e 0x17c3b4811f1372))) (q (q (w 0x2abc11387d70ac2 0x120c00c84ef0102 0x1cdc00a8001086a 0xc11b81a90a62) (w 0x3f418c817f10ce 0x7b40f787190f1a 0xa4416f820303d6 0x5d4355801d0826)) (q (w 0x57c0be81850d1a 0x4c14c84370cda 0x5c3ba8091004e 0x1c002800900ae) (w 0x8ea000c00b03b6 0x2c00287750022 0x1cdc2d083be8023 0x62c2d6876910c6))))) (q (q (q (w 0x5fc5808561068e 0x1a34324881106de 0x61423e8481090a 0x215438c815f02fa) (w 0x80c10381eb0412 0xd8c33684130522 0x1aac443840f003a 0x1dd439c8091004e)) (q (w 0x1c002800900ae 0x41f9800b03b6 0x46008801706ae 0x17342a8801b04f1) (w 0x103c07783db0bea 0x1dd439c8091061a 0x13b427787870e96 0x5c1ab800f0022))) (q (q (w 0x1c002800900ae 0x144fa800107e6 0x1a32007c001000e 0x57c0be86ab103e) (w 0x7ac42a823b0e32 0xd5c2098291040e 0x1dd4048802707fe 0x140048057002e)) (w 0xc000800b000e 0x2402b800d001e 0xa 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h40 h52 h55 h56 h92 h95 h96 h184
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u184 := negOk (f:=f) (i:=184) (fun eq => h184 ((endpointIff z 55 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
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
  have u2 := Z3893
  have u66 := Z3894
  have u50 := (R u54 (R u34 (R u18 Z2560 18) 34) 54)
  have u118 := (R u54 Z2753 54)
  have good : Claims4 f s1640671 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1074,Z2256,Z3756⟩,⟨Z345,(R u92 Z1375 92),Z2474,(R Z3952 u48 48)⟩,⟨Z628,(R u98 Z1739 98),Z2942,(R Z4049 u62 62)⟩,⟨Z821,Z2005,(R u127 Z3258 127),Z4153⟩⟩,⟨⟨(R u65 Z126 65),(R Z1176 u95 95),Z2303,Z3861⟩,⟨Z406,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3974⟩,⟨Z668,Z1789,Z2997,Z4084⟩,⟨(R u82 Z910 82),Z2070,Z3405,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1247,Z2359,Z3912⟩,⟨Z491,(R u96 Z1528 96),Z2645,Z4011⟩,⟨Z724,(R u98 Z1839 98),(R u127 Z3062 127),Z4107⟩,⟨Z963,(R u98 Z2145 98),Z3542,Z963⟩⟩,⟨⟨Z306,(R u18 Z1293 18),(R u127 Z2411 127),(R Z3931 u48 48)⟩,⟨Z556,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z2751 u118 118),Z4029⟩,⟨Z778,Z1903,(R u127 Z3162 127),Z4127⟩,⟨Z1032,Z2198,Z3641,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1108 82),Z2262,Z3789⟩,⟨Z349,(R u96 (R u92 Z1425 92) 96),(R Z2484 u128 128),Z3958⟩,⟨Z647,Z1746,Z2948,Z4054⟩,⟨(R u18 (R u1 Z836 1) 18),Z2009,Z3318,Z4159⟩⟩,⟨⟨(R u65 Z130 65),(R Z1181 u95 95),Z2309,Z3896⟩,⟨(R u65 Z440 65),Z1480,(R (R (R Z2615 u52 52) u55 55) u59 59),(R Z3979 u60 60)⟩,⟨Z689,Z1794,Z3013,Z4092⟩,⟨Z917,Z2091,Z3452,Z917⟩⟩,⟨⟨(R u65 Z237 65),Z1262,Z2367,(R Z3917 u62 62)⟩,⟨Z512,Z1535,Z2693,(R Z4015 u62 62)⟩,⟨(R (R Z749 u31 31) u47 47),Z1854,(R u92 Z3101 92),(R Z4112 u60 60)⟩,⟨Z970,(R u98 Z2157 98),Z3577,Z970⟩⟩,⟨⟨Z310,(R u82 Z1323 82),(R u127 Z2420 127),Z3937⟩,⟨Z561,(R u34 (R u1 Z1669 1) 34),(R u127 Z2847 127),Z4034⟩,⟨(R u96 Z806 96),(R u98 Z1942 98),(R u127 Z3166 127),(R Z4132 u62 62)⟩,⟨Z1043,Z2217,Z3686,Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1126 u118 118),Z2273,Z3823⟩,⟨(R (R Z378 u24 24) u40 40),(R u96 (R u92 Z1433 92) 96),Z2488,Z3963⟩,⟨Z656,Z1765,Z2962,Z4059⟩,⟨(R u82 (R u65 Z862 65) 82),Z2042,Z3337,(R Z4166 u62 62)⟩⟩,⟨⟨Z159,(R u96 Z1222 96),Z2326,Z3901⟩,⟨(R u65 Z449 65),(R Z1495 u95 95),Z2623,Z3986⟩,⟨Z704,(R u34 Z1814 34),(R u127 Z3045 127),Z4098⟩,⟨Z934,Z2102,Z3465,Z934⟩⟩,⟨⟨Z261,Z1273,Z2371,Z3922⟩,⟨Z522,(R u96 Z1540 96),(R u54 Z2710 54),Z4020⟩,⟨Z754,Z1868,(R u92 Z3113 92),Z4117⟩,⟨(R u82 Z1000 82),Z2166,Z3593,(R u82 Z1000 82)⟩⟩,⟨⟨Z328,(R u82 Z1332 82),(R u127 Z2427 127),Z3942⟩,⟨Z565,(R u98 (R u65 Z1695 65) 98),(R Z2855 u120 120),Z4039⟩,⟨(R u96 Z811 96),Z1958,(R (R Z3225 u118 118) u128 128),(R Z4138 u48 48)⟩,⟨Z1057,Z2222,Z3721,Z1057⟩⟩⟩,⟨⟨⟨Z113,(R (R (R Z1154 u24 24) u31 31) u55 55),(R (R Z2297 u47 47) u61 61),Z3839⟩,⟨Z402,(R u96 (R u92 Z1439 92) 96),Z2537,Z3969⟩,⟨Z663,Z1779,(R (R (R Z2991 u50 50) u60 60) u62 62),(R Z4064 u62 62)⟩,⟨(R u82 Z902 82),Z2055,Z3366,(R u82 Z902 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1236,Z2338,Z3907⟩,⟨Z459,Z1500,Z2636,Z3998⟩,⟨Z719,(R u98 Z1829 98),(R u127 Z3055 127),(R Z4102 u62 62)⟩,⟨Z950,Z2114,Z3496,Z950⟩⟩,⟨⟨(R Z295 u66 66),Z1282,Z2377,Z3927⟩,⟨Z545,(R u96 (R u92 Z1643 92) 96),(R Z2747 u118 118),Z4024⟩,⟨(R Z774 u95 95),Z1892,(R u127 Z3152 127),(R Z4122 u60 60)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R Z2193 u47 47) u59 59),Z3620,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨Z341,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2463,Z3948⟩,⟨Z613,(R u98 Z1732 98),(R (R Z2934 u59 59) u61 61),Z4044⟩,⟨(R u96 Z817 96),(R (R Z1984 u47 47) u55 55),(R u127 Z3253 127),Z4144⟩,⟨Z1065,Z2252,Z3737,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1076,Z2257,Z3763⟩,⟨Z346,(R Z1393 u95 95),Z2476,Z3954⟩,⟨Z634,(R u98 Z1740 98),Z2944,Z4051⟩,⟨(R u96 Z822 96),Z2006,(R u127 Z3260 127),Z4155⟩⟩,⟨⟨(R u65 Z127 65),(R Z1177 u95 95),Z2304,Z3866⟩,⟨Z429,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3975⟩,⟨Z669,Z1790,Z2998,(R Z4085 u48 48)⟩,⟨(R u82 Z912 82),Z2076,Z3433,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1248,Z2361,Z3913⟩,⟨(R Z509 u66 66),(R u96 Z1529 96),Z2646,Z4012⟩,⟨(R Z746 u47 47),(R u98 Z1840 98),(R u127 Z3063 127),Z4108⟩,⟨Z964,(R u98 Z2148 98),Z3543,Z964⟩⟩,⟨⟨Z307,(R u18 Z1297 18),(R u127 Z2414 127),Z3933⟩,⟨Z557,(R u34 (R u1 Z1663 1) 34),Z2752,Z4031⟩,⟨Z779,Z1905,(R u127 Z3163 127),Z4128⟩,⟨Z1037,Z2200,Z3682,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1113 82),Z2266,Z3791⟩,⟨Z352,(R u96 (R u92 Z1426 92) 96),(R Z2485 u128 128),(R Z3959 u60 60)⟩,⟨Z648,Z1754,Z2959,Z4055⟩,⟨(R u18 (R u1 Z838 1) 18),Z2010,Z3328,(R Z4160 u60 60)⟩⟩,⟨⟨Z139,(R u96 Z1210 96),Z2311,Z3897⟩,⟨(R u65 Z443 65),Z1490,(R (R (R Z2616 u52 52) u55 55) u59 59),(R Z3980 u62 62)⟩,⟨Z694,Z1795,Z3015,Z4093⟩,⟨Z922,Z2093,Z3462,Z922⟩⟩,⟨⟨(R u65 Z238 65),Z1265,Z2368,Z3918⟩,⟨Z513,Z1536,(R Z2696 u120 120),(R Z4016 u62 62)⟩,⟨(R (R Z750 u31 31) u47 47),Z1860,(R u92 Z3107 92),(R Z4113 u62 62)⟩,⟨(R u18 Z973 18),(R u98 Z2158 98),Z3578,(R u18 Z973 18)⟩⟩,⟨⟨Z315,(R u92 (R u82 Z1325 82) 92),(R u127 Z2422 127),(R Z3938 u60 60)⟩,⟨Z562,(R u98 (R u65 Z1689 65) 98),(R u127 Z2849 127),Z4036⟩,⟨Z807,(R u98 Z1944 98),Z3209,(R Z4134 u48 48)⟩,⟨Z1051,Z2219,Z3688,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1129,Z2275,Z3830⟩,⟨Z381,(R u92 Z1436 92),Z2499,Z3964⟩,⟨Z657,Z1766,Z2963,Z4060⟩,⟨(R u82 (R u65 Z864 65) 82),Z2044,Z3339,(R (R Z4167 u60 60) u62 62)⟩⟩,⟨⟨Z185,(R u96 Z1225 96),Z2328,Z3902⟩,⟨(R u65 Z450 65),(R Z1496 u95 95),Z2626,Z3992⟩,⟨Z712,(R u98 Z1826 98),(R u127 Z3049 127),(R Z4099 u60 60)⟩,⟨Z935,Z2106,Z3467,Z935⟩⟩,⟨⟨Z262,Z1274,Z2374,Z3923⟩,⟨Z531,(R u96 Z1541 96),Z2719,Z4021⟩,⟨Z755,Z1872,(R u92 Z3117 92),Z4118⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2170,Z3594,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨Z329,Z1341,(R u127 Z2428 127),Z3943⟩,⟨(R Z588 u28 28),(R (R u34 (R Z1729 u2 2) 34) u50 50),Z2912,Z4040⟩,⟨Z812,(R (R (R Z1979 u40 40) u47 47) u55 55),(R Z3226 u128 128),(R (R Z4139 u48 48) u60 60)⟩,⟨Z1058,Z2223,Z3722,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1155 u31 31) u55 55),(R (R Z2299 u47 47) u61 61),Z3840⟩,⟨Z403,(R u92 Z1444 92),Z2538,Z3970⟩,⟨Z665,Z1780,Z2992,Z4080⟩,⟨(R u82 Z906 82),(R Z2060 u120 120),Z3395,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1239,Z2356,Z3908⟩,⟨Z460,Z1506,Z2641,(R Z4000 u48 48)⟩,⟨Z720,(R u98 Z1836 98),(R u127 Z3056 127),Z4103⟩,⟨Z951,Z2115,Z3538,Z951⟩⟩,⟨⟨(R Z296 u66 66),Z1283,Z2378,Z3928⟩,⟨Z547,(R u96 (R u92 Z1644 92) 96),(R Z2748 u118 118),(R Z4025 u48 48)⟩,⟨(R Z775 u95 95),Z1898,(R u127 Z3153 127),(R Z4123 u62 62)⟩,⟨Z1023,(R (R Z2195 u47 47) u59 59),Z3632,Z1023⟩⟩,⟨⟨Z342,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2465,Z3949⟩,⟨Z618,(R u98 Z1735 98),(R (R Z2935 u59 59) u61 61),Z4045⟩,⟨Z818,Z1987,(R u127 Z3254 127),Z4148⟩,⟨Z1069,Z2253,Z3738,Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1103 82),Z2258,Z3765⟩,⟨Z347,(R u96 (R u92 Z1421 92) 96),Z2479,Z3955⟩,⟨Z645,(R u98 Z1742 98),Z2946,Z4052⟩,⟨(R u96 Z823 96),Z2007,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z4156 u60 60)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1179 u95 95),Z2306,Z3875⟩,⟨(R u65 Z434 65),(R (R Z1473 u31 31) u61 61),Z2594,Z3976⟩,⟨Z671,Z1791,Z3003,(R Z4086 u48 48)⟩,⟨(R u82 Z914 82),Z2077,Z3434,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1251,Z2363,Z3915⟩,⟨(R Z510 u66 66),(R u96 Z1530 96),Z2681,(R Z4013 u60 60)⟩,⟨(R (R Z747 u31 31) u47 47),Z1850,Z3068,Z4109⟩,⟨Z966,(R u98 Z2151 98),Z3574,Z966⟩⟩,⟨⟨Z308,(R u92 (R u82 Z1316 82) 92),(R u127 Z2416 127),Z3934⟩,⟨Z558,(R u34 (R u1 Z1666 1) 34),(R u127 Z2843 127),(R Z4032 u60 60)⟩,⟨Z782,(R u98 Z1932 98),(R u127 Z3164 127),Z4130⟩,⟨Z1038,Z2205,Z3683,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1114 82),Z2267,Z3803⟩,⟨Z353,(R u96 (R u92 Z1427 92) 96),(R Z2486 u128 128),(R Z3960 u62 62)⟩,⟨Z650,Z1763,Z2960,(R Z4056 u48 48)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2039,Z3333,(R Z4161 u62 62)⟩⟩,⟨⟨Z146,(R u96 Z1213 96),Z2323,Z3899⟩,⟨(R u65 Z446 65),Z1492,(R (R (R Z2619 u52 52) u55 55) u59 59),Z3982⟩,⟨Z695,Z1796,Z3016,Z4094⟩,⟨Z924,Z2094,Z3463,Z924⟩⟩,⟨⟨(R u65 Z239 65),Z1267,Z2369,Z3919⟩,⟨Z518,(R u96 Z1538 96),(R Z2699 u120 120),Z4017⟩,⟨Z751,Z1866,Z3111,Z4114⟩,⟨(R u82 Z997 82),(R u98 Z2160 98),Z3579,(R u82 Z997 82)⟩⟩,⟨⟨Z318,(R u92 (R u82 Z1329 82) 92),(R u127 Z2424 127),(R Z3939 u62 62)⟩,⟨Z563,(R u98 (R u65 Z1692 65) 98),(R u127 Z2850 127),Z4037⟩,⟨(R u96 Z809 96),(R u98 Z1949 98),Z3222,(R Z4135 u48 48)⟩,⟨Z1052,Z2220,Z3718,Z1052⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R Z1151 u24 24) u31 31) u55 55),Z2276,Z3835⟩,⟨Z384,(R u96 (R u92 Z1437 92) 96),(R Z2513 u50 50),Z3965⟩,⟨Z658,Z1777,Z2964,Z4062⟩,⟨(R u82 (R u65 Z866 65) 82),Z2046,Z3343,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z186,(R Z1231 u120 120),Z2329,Z3905⟩,⟨(R u65 Z452 65),(R Z1497 u95 95),Z2630,Z3994⟩,⟨Z713,(R u98 Z1827 98),(R u127 Z3050 127),(R Z4100 u60 60)⟩,⟨Z936,Z2111,Z3488,Z936⟩⟩,⟨⟨Z276,Z1277,Z2375,Z3924⟩,⟨Z539,(R u96 Z1542 96),(R (R Z2726 u55 55) u61 61),Z4022⟩,⟨Z759,Z1880,(R Z3118 u128 128),Z4119⟩,⟨(R u82 Z1009 82),Z2185,Z3595,(R u82 Z1009 82)⟩⟩,⟨⟨Z334,Z1355,Z2430,Z3944⟩,⟨(R Z590 u28 28),(R u98 Z1730 98),Z2932,(R Z4041 u48 48)⟩,⟨(R u96 Z813 96),(R (R (R Z1982 u40 40) u47 47) u55 55),(R (R Z3227 u118 118) u128 128),(R (R Z4140 u48 48) u62 62)⟩,⟨Z1063,Z2232,Z3724,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1171,(R (R Z2300 u47 47) u61 61),Z3841⟩,⟨Z404,Z1447,Z2539,Z3971⟩,⟨Z666,Z1781,Z2994,Z4081⟩,⟨(R u82 Z907 82),Z2064,Z3397,(R u82 Z907 82)⟩⟩,⟨⟨Z218,Z1242,Z2357,(R Z3909 u48 48)⟩,⟨Z471,Z1508,Z2642,Z4006⟩,⟨Z721,(R u98 Z1837 98),(R u127 Z3057 127),Z4104⟩,⟨Z961,Z2117,Z3539,Z961⟩⟩,⟨⟨(R Z298 u66 66),Z1285,Z2379,Z3929⟩,⟨Z551,(R u96 Z1646 96),(R Z2749 u118 118),Z4027⟩,⟨(R Z776 u95 95),Z1900,(R u127 Z3154 127),(R Z4124 u48 48)⟩,⟨Z1025,(R (R Z2196 u47 47) u59 59),Z3637,Z1025⟩⟩,⟨⟨Z343,(R (R Z1367 u31 31) u59 59),Z2468,Z3950⟩,⟨Z621,(R u98 Z1736 98),(R (R Z2938 u59 59) u61 61),Z4047⟩,⟨(R u96 Z819 96),Z1988,(R u127 Z3255 127),(R Z4150 u60 60)⟩,⟨Z1070,Z2254,Z3739,Z1070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1107 82),Z2261,Z3787⟩,⟨Z348,(R u92 Z1424 92),(R Z2482 u128 128),Z3956⟩,⟨Z646,(R u98 (R Z1745 u66 66) 98),Z2947,Z4053⟩,⟨(R u18 (R u1 Z833 1) 18),Z2008,Z3317,(R Z4157 u62 62)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1180 u95 95),Z2307,Z3895⟩,⟨(R u65 Z437 65),Z1478,Z2610,Z3978⟩,⟨Z679,Z1793,Z3004,Z4090⟩,⟨(R u82 (R Z916 u66 66) 82),Z2083,Z3437,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1254,Z2365,(R Z3916 u60 60)⟩,⟨(R Z511 u66 66),Z1533,Z2682,(R Z4014 u60 60)⟩,⟨(R (R Z748 u31 31) u47 47),Z1852,Z3100,Z4111⟩,⟨Z967,(R u98 Z2154 98),Z3575,Z967⟩⟩,⟨⟨Z309,(R u82 Z1319 82),(R u127 Z2418 127),Z3935⟩,⟨Z559,(R u34 (R u1 Z1668 1) 34),(R u127 Z2846 127),(R Z4033 u62 62)⟩,⟨Z788,(R u98 Z1936 98),(R u127 Z3165 127),(R Z4131 u60 60)⟩,⟨Z1039,Z2207,Z3684,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1119 82),Z2268,Z3806⟩,⟨(R (R Z377 u24 24) u40 40),(R u96 (R u92 Z1432 92) 96),(R Z2487 u128 128),Z3962⟩,⟨Z652,Z1764,Z2961,Z4058⟩,⟨(R u82 (R u65 Z859 65) 82),Z2041,Z3335,(R Z4165 u60 60)⟩⟩,⟨⟨Z158,(R u96 Z1216 96),Z2325,Z3900⟩,⟨(R u65 Z447 65),(R Z1494 u95 95),(R (R Z2620 u55 55) u59 59),Z3984⟩,⟨Z701,Z1799,Z3017,Z4097⟩,⟨Z926,Z2100,Z3464,Z926⟩⟩,⟨⟨Z249,Z1268,Z2370,Z3921⟩,⟨Z519,(R u96 Z1539 96),Z2700,Z4018⟩,⟨Z752,Z1867,(R u92 Z3112 92),(R Z4115 u48 48)⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z2161 98),Z3591,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨Z320,(R u82 Z1331 82),(R u127 Z2425 127),Z3940⟩,⟨Z564,(R u98 (R u65 Z1694 65) 98),(R u127 Z2852 127),Z4038⟩,⟨Z810,(R Z1955 u118 118),(R (R Z3224 u118 118) u128 128),(R Z4136 u48 48)⟩,⟨Z1053,Z2221,Z3719,Z1053⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z1153 u24 24) u31 31) u55 55),Z2294,Z3837⟩,⟨Z400,(R u96 (R u92 Z1438 92) 96),Z2525,Z3968⟩,⟨Z660,Z1778,Z2965,(R Z4063 u60 60)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u50 50),Z2052,Z3363,(R (R u18 (R Z900 u2 2) 18) u50 50)⟩⟩,⟨⟨(R Z188 u66 66),Z1235,Z2336,Z3906⟩,⟨Z455,(R Z1499 u95 95),Z2632,Z3996⟩,⟨Z718,(R u98 Z1828 98),(R u127 Z3051 127),(R Z4101 u62 62)⟩,⟨Z937,Z2112,Z3495,Z937⟩⟩,⟨⟨(R Z294 u66 66),Z1280,Z2376,Z3926⟩,⟨Z543,Z1551,Z2739,Z4023⟩,⟨(R Z773 u95 95),Z1881,(R u127 Z3151 127),Z4121⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R Z2191 u47 47) u59 59),Z3596,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨Z340,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2462,Z3945⟩,⟨(R u92 Z608 92),(R u98 Z1731 98),(R (R Z2933 u59 59) u61 61),Z4043⟩,⟨(R u96 Z815 96),(R (R (R Z1983 u40 40) u47 47) u55 55),(R (R Z3229 u118 118) u128 128),Z4142⟩,⟨Z1064,Z2250,Z3735,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1174,(R (R Z2302 u47 47) u61 61),Z3847⟩,⟨Z405,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),(R Z3972 u48 48)⟩,⟨Z667,Z1782,Z2995,Z4082⟩,⟨(R u82 Z909 82),Z2065,Z3403,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1245,Z2358,Z3911⟩,⟨Z472,(R u96 Z1527 96),Z2644,Z4008⟩,⟨Z723,(R u98 Z1838 98),(R u127 Z3061 127),(R Z4105 u48 48)⟩,⟨Z962,(R u34 Z2126 34),Z3540,Z962⟩⟩,⟨⟨Z300,Z1288,Z2380,Z3930⟩,⟨Z554,(R u96 (R u92 Z1649 92) 96),(R Z2750 u118 118),Z4028⟩,⟨Z777,Z1901,(R u127 Z3161 127),Z4126⟩,⟨Z1027,Z2197,Z3639,Z1027⟩⟩,⟨⟨Z344,(R u92 Z1370 92),Z2472,Z3951⟩,⟨Z622,(R u98 Z1737 98),Z2940,(R Z4048 u60 60)⟩,⟨(R u96 Z820 96),Z1991,(R u127 Z3257 127),(R Z4152 u62 62)⟩,⟨Z1072,Z2255,Z3741,Z1072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
