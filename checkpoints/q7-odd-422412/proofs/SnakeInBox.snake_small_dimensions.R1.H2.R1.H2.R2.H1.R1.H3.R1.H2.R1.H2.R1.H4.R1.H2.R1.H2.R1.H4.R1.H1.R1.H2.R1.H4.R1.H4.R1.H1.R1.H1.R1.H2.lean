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
private def s1640690 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 95668115193886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15100813457) (lf 50033081278475) (lf 16040911023)) (node (node (lf 25840603766799) (lf 113262180548666) (lf 25840603766799) (lf 25840603766799)) (lf 129205167055019) (lf 133605092925651) (lf 16980598971)) (node (node (lf 30238650343447) (lf 16913317990) (lf 30238650343447) (lf 30238650343447)) (lf 8929061900174174208146) (lf 51133398278219) (lf 3457327)) (node (lf 120409073901723) (lf 16980091053) (lf 123709622460577) (lf 3309941))) (node (node (node (lf 79187223900077411688054791) (lf 12214255651) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1876137) (lf 8634058124478159274122) (lf 134706483716275)) (node (node (lf 113811198828687) (lf 1876163) (lf 113811198828687) (lf 113811198828687)) (lf 846773498580123788) (lf 14564368595) (lf 2056439)) (node (lf 118209782210711) (lf 31339772796967) (lf 9224371956933029675210) (lf 3350935)) (node (lf 103914386186389) (lf 1459212463857270850) (lf 2007269) (lf 113259361976336))) (node (node (node (lf 110512261177481) (lf 2031779) (lf 110512261177481) (lf 110512261177481)) (lf 127005338443943) (lf 131405666967755) (lf 136905641320629)) (node (node (lf 7674566190327676371080) (lf 133054732320846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1071953480082866318) (lf 122610110881991) (lf 3547567)) (node (lf 84628054252200188107210760) (lf 1414163272303001642) (lf 139103322218709) (lf 3424599)) (node (lf 88521357615255) (lf 47834057990151) (lf 9076870068535266394310) (lf 102264782405656))) (node (node (node (lf 11476885643) (lf 16912859182) (lf 11476885643) (lf 11476885643)) (lf 15637815465) (lf 123709085573265) (lf 16577880247)) (node (node (lf 14161240211) (lf 16644784218) (lf 14161240211) (lf 14161240211)) (lf 32439284424723) (lf 123709622509769) (lf 3359007)) (node (lf 32437673615379) (lf 1548349) (lf 14967070935) (lf 3457383)) (node (lf 18144022437905) (lf 5973286983) (lf 131407411962027) (lf 95667980976156)))) (node (node (node (node (lf 1597575) (lf 13087522846) (lf 1597575) (lf 1597575)) (lf 417827) (lf 120410416455883) (lf 63228563054643)) (node (node (lf 43432789794823) (lf 15369453626) (lf 43432789794823) (lf 43432789794823)) (lf 8633913991695816810658) (lf 133605092909203) (lf 16846250203)) (node (node (lf 47832447049751) (lf 16644980850) (lf 47832447049751) (lf 47832447049751)) (lf 4094074931) (lf 1558296054712582170) (lf 3424567)) (node (lf 8043492070650799079562) (lf 1540272) (lf 1013431976446263456) (lf 3187075))) (node (node (node (lf 10134610055) (lf 13825761358) (lf 10134610055) (lf 10134610055)) (lf 1026919682631073954) (lf 14027432139) (lf 138005018599603)) (node (node (lf 7600842271574581174410) (lf 16241279043) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 166029410254862) (lf 14832836821) (lf 2023647)) (node (lf 7896026205551489900690) (lf 1396146124410372118) (lf 9224371956382669815962) (lf 3293509)) (node (lf 121508719763613) (lf 1679561) (lf 196819494387750) (lf 15369109520))) (node (node (node (lf 900812294652502150) (lf 102266258800686) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875364007) (lf 113813078204559) (lf 139104933028021)) (node (node (lf 7674638256168252833928) (lf 15034138710) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702697) (lf 135804116066455) (lf 3457297)) (node (lf 7969714099905612644488) (lf 103916399648939) (lf 139103322218653) (lf 3359067)) (node (lf 122606352326807) (lf 127007486189767) (lf 9076870068535266164902) (lf 117657945423896))) (node (node (node (lf 1155085) (lf 113261912113206) (lf 1155085) (lf 1155085)) (lf 58827026571307) (lf 1008921229322190992) (lf 9150697582724241866934)) (node (node (lf 15944596496403) (lf 15705309290) (lf 15944596496403) (lf 15944596496403)) (lf 102816619602099) (lf 119311441666201) (lf 3490079)) (node (lf 50031738707979) (lf 1423171020843745308) (lf 14967038111) (lf 3441003)) (node (lf 10805829785) (lf 15638012103) (lf 1126030764498763978) (lf 113260167282716)))) (node (node (node (node (lf 1335443) (lf 15033679902) (lf 1335443) (lf 1335443)) (lf 1466531) (lf 120410282221707) (lf 1666395090623021106)) (node (node (lf 113809185431687) (lf 16644522042) (lf 113809185431687) (lf 113809185431687)) (lf 4094009387) (lf 8929188018558074372242) (lf 139105067245757)) (node (lf 100615582834823) (lf 7852171285) (lf 121510733439179) (lf 3359035)) (node (lf 1286173) (lf 581699) (lf 13060772241828601151522) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 1835043) (lf 13355901063) (lf 13355901063)) (lf 56628540153895) (lf 14832738445) (lf 9076897096180008894642)) (node (node (lf 10035172900632860393480) (lf 2064451) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 97318524510351) (lf 14832803989) (lf 3187075)) (node (lf 1253401) (lf 135252212596886) (lf 1567303803656110156) (lf 3342667)) (node (lf 8117414155484147122316) (lf 1876173) (lf 128108608643271) (lf 16644177936))) (node (node (node (lf 1812062219) (lf 117659421818926) (lf 1812062219) (lf 1812062219)) (lf 8486322021408760414342) (lf 8191291231262545068174) (lf 9298262528114529304756)) (node (node (lf 82814444134824463330082835) (lf 133055269191766) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879653521) (lf 9076798002144061472918) (lf 3424531)) (node (lf 1269787) (lf 138001394393259) (lf 8265136760400524181660) (lf 3490139)) (node (lf 720663361889681550) (lf 127008023109831) (lf 136904835670185) (lf 126454038577176))) (node (node (node (lf 9887797121271134789642) (lf 15369420854) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 58827026554891) (lf 50033618231379) (lf 1121531563521933528)) (node (node (lf 954862087250813074) (lf 15436914790) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213615283) (lf 136903762026649) (lf 3227941)) (node (lf 120407194837147) (lf 16980091067) (lf 123710025212113) (lf 3482023)) (node (lf 15100813471) (lf 14027399305) (lf 1126029114627145898) (lf 15369207836)))) (node (node (node (node (lf 2617319431) (lf 133051511095326) (lf 2617319431) (lf 2617319431)) (lf 1417379) (lf 129207314768011) (lf 138005152948451)) (node (node (lf 113811198697611) (lf 14362894422) (lf 113811198697611) (lf 113811198697611)) (lf 12684992683) (lf 7852433491) (lf 139105000128700)) (node (lf 118208171532435) (lf 12685058197) (lf 121510733373595) (lf 3506491)) (node (lf 85835946946058649289785356) (lf 1630403) (lf 8929260084949279064226) (lf 95667175669776))) (node (node (node (lf 22541666230281) (lf 15704809578) (lf 22541666230281) (lf 22541666230281)) (lf 56628540137479) (lf 183623744045070) (lf 64329148440629)) (node (node (lf 88520417992845) (lf 15034073166) (lf 88520417992845) (lf 88520417992845)) (lf 131403519221903) (lf 1540279456911376406) (lf 3350935)) (node (lf 31337759285257) (lf 31339772715033) (lf 123709890977949) (lf 3457359)) (node (lf 1288047087694594070) (lf 47834058006599) (lf 131407143526599) (lf 10200834072))) (node (node (node (lf 11476770955) (lf 126455514972206) (lf 11476770955) (lf 11476770955)) (lf 11879653543) (lf 8781650092016033906830) (lf 16712130775)) (node (node (lf 10403111059) (lf 15369715802) (lf 10403111059) (lf 10403111059)) (lf 63225610018867) (lf 48934106505241) (lf 3375389)) (node (lf 50029859676187) (lf 1126003273486450858) (lf 15101321435) (lf 3514795)) (node (lf 999886538786652302) (lf 7896134315035445444742) (lf 1925227) (lf 16912678936))) (node (node (node (lf 1171471) (lf 16644489270) (lf 1171471) (lf 1171471)) (lf 129204361732267) (lf 63228026216531) (lf 136905574121688)) (node (node (lf 17044108140563) (lf 2064613) (lf 17044108140563) (lf 17044108140563)) (lf 133603213598867) (lf 136903761928345) (lf 3162407)) (node (lf 102815008776339) (lf 139100906021021) (lf 123710025113761) (lf 3506547)) (node (lf 15100813469) (lf 1663051) (lf 16040943847) (lf 16644276252))))) (node (node (node (node (node (lf 1138823) (lf 100066161770526) (lf 1138823) (lf 1138823)) (lf 8264866511433774596240) (lf 58829174300683) (lf 16040714415)) (node (node (lf 43432789811215) (lf 117660227125306) (lf 43432789811215) (lf 43432789811215)) (lf 129204361715851) (lf 120410819158163) (lf 16846315755)) (node (node (lf 47830836387863) (lf 133056611369066) (lf 47830836387863) (lf 47830836387863)) (lf 8929061901273685835922) (lf 50033349713947) (lf 3506479)) (node (lf 120409073868947) (lf 16980091037) (lf 1013431976714764496) (lf 3342709))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 9597689991) (lf 9597689991)) (lf 1482925) (lf 1679437) (lf 134706483585203)) (node (node (lf 6420178585566483398790) (lf 15436636262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1433647) (lf 14832804051) (lf 2056431)) (node (lf 118209782145159) (lf 1396146674501828646) (lf 8191345281055680184474) (lf 3547567)) (node (lf 121508719730843) (lf 1646787) (lf 1892455) (lf 117657408552976))) (node (node (node (lf 110512261243017) (lf 2064419) (lf 110512261243017) (lf 110512261243017)) (lf 100616656707719) (lf 114912858300559) (lf 139104664576213)) (node (node (lf 7674638247921714299016) (lf 16644685902) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1071953480082833550) (lf 122610110881943) (lf 3424519)) (node (lf 119307817394327) (lf 1414163272303001626) (lf 123709890928797) (lf 3473751)) (node (lf 88521357615247) (lf 56630687883271) (lf 9076870068535266394278) (lf 10201096216))) (node (node (node (lf 13624369291) (lf 102266795671606) (lf 13624369291) (lf 13624369291)) (lf 1044931881915957384) (lf 123709085556881) (lf 16577781975)) (node (node (lf 14161436819) (lf 16913219674) (lf 14161436819) (lf 14161436819)) (lf 63225878470707) (lf 136904298930391) (lf 3408159)) (node (lf 32437673615371) (lf 33539064504349) (lf 14967070927) (lf 3506535)) (node (lf 18143888220177) (lf 4899528713) (lf 131407411765419) (lf 100066027552796)))) (node (node (node (node (lf 1204363) (lf 113260301500446) (lf 1204363) (lf 1204363)) (lf 811043) (lf 129206509478091) (lf 1666395641519816786)) (node (node (lf 43433863667727) (lf 126456320278586) (lf 43433863667727) (lf 43433863667727)) (lf 8633859947400709554314) (lf 133605361344659) (lf 16846250171)) (node (node (lf 100615582834835) (lf 16913416306) (lf 100615582834835) (lf 100615582834835)) (lf 7852171315) (lf 1558295504352788506) (lf 3506487)) (node (lf 8043618172539944263826) (lf 1540256) (lf 1013430876934635680) (lf 3219847))) (node (node (node (lf 11208351879) (lf 14362001443) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 14832738507) (lf 9224480056519836844242)) (node (node (lf 7600842271574581174406) (lf 16241942642) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 166029410222094) (lf 16443449557) (lf 1958111)) (node (lf 7896026202252887867526) (lf 100617327796375) (lf 1810525) (lf 3342661)) (node (lf 121508719730837) (lf 1745097) (lf 196819494158374) (lf 126453501706256))) (node (node (node (lf 1138699) (lf 11677491246) (lf 1138699) (lf 1138699)) (lf 127005875298439) (lf 122609439694991) (lf 136905641074869)) (node (node (lf 1204243) (lf 15369683030) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 9076798002144061571270) (lf 3490065)) (node (lf 972865490711134356) (lf 103916399648923) (lf 139103053717661) (lf 3391835)) (node (lf 122606352326799) (lf 113812943986823) (lf 9076870067985174806694) (lf 119856968712216))) (node (node (node (lf 15944059559947) (lf 117659958689846) (lf 15944059559947) (lf 15944059559947)) (lf 58827831877675) (lf 1008921229322158224) (lf 136905775554777)) (node (node (lf 29139004497941) (lf 16242180210) (lf 29139004497941) (lf 29139004497941)) (lf 100617462112403) (lf 136903762043033) (lf 3522847)) (node (lf 87421711769747) (lf 12685107381) (lf 14966972575) (lf 3457387)) (node (lf 123705863954585) (lf 13490512009) (lf 1126030764498763946) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 15369224222) (lf 1597587) (lf 1597587)) (lf 1859747) (lf 129207314800843) (lf 135806129692899)) (node (node (lf 113810124972175) (lf 16912957498) (lf 113810124972175) (lf 113810124972175)) (lf 3020251149) (lf 8929206032956583854226) (lf 139105067049149)) (node (lf 118207768879239) (lf 12685058227) (lf 138003542139091) (lf 3391803)) (node (lf 51129237020685) (lf 614467) (lf 13060808272824643371042) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 1835171) (lf 13356032135) (lf 13356032135)) (lf 30239724199943) (lf 990906280989769868) (lf 9224471048769685307570)) (node (node (lf 10035172900632860393480) (lf 2064579) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 131403519221931) (lf 1761367) (lf 3227907)) (node (lf 31337759301653) (lf 135252212498582) (lf 123709890978005) (lf 3359055)) (node (lf 8117414157133615890572) (lf 1876181) (lf 128108608643239) (lf 16912613392))) (node (node (node (lf 2885804043) (lf 119858445107246) (lf 2885804043) (lf 2885804043)) (lf 1384489) (lf 8781587041621250719886) (lf 9298276040562678857908)) (node (node (lf 10134659219) (lf 16644751446) (lf 10134659219) (lf 10134659219)) (lf 797232803100295312) (lf 9076798001593970114710) (lf 3375385)) (node (lf 17044376608787) (lf 138001394393243) (lf 9298167940976811344028) (lf 3539291)) (node (lf 999887088878043286) (lf 118211393151111) (lf 1117020816129425576) (lf 128653061865496))) (node (node (node (lf 774704907479523466) (lf 126456051843126) (lf 774704907479523466) (lf 774704907479523466)) (lf 58827831861259) (lf 63227757764691) (lf 136905708437736)) (node (node (lf 954862087519248530) (lf 15705350250) (lf 954862087519248530) (lf 954862087519248530)) (lf 102816619585683) (lf 136904298930377) (lf 3260709)) (node (lf 102814874558611) (lf 139100906021045) (lf 123710025212065) (lf 3391859)) (node (lf 10805813401) (lf 15638143177) (lf 9224444022773874507946) (lf 126454307012636)))) (node (node (node (node (lf 4764803079) (lf 16644292638) (lf 4764803079) (lf 4764803079)) (lf 1482915) (lf 8043708269824413548682) (lf 138005152948435)) (node (node (lf 96217938911367) (lf 14631329882) (lf 96217938911367) (lf 96217938911367)) (lf 12685025453) (lf 6241853525) (lf 1139548161054572732)) (node (lf 118209782145171) (lf 16443220149) (lf 138003542139035) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 1663171) (lf 8929278099347788546210) (lf 100065222246416))) (node (node (node (lf 40133852274697) (lf 16241279011) (lf 40133852274697) (lf 40133852274697)) (lf 88859811084653856798556166) (lf 183623744012302) (lf 204517015191604)) (node (node (lf 97317584773263) (lf 15369617486) (lf 97317584773263) (lf 97317584773263)) (lf 96218744414351) (lf 1540278906820018198) (lf 3449251)) (node (lf 84626873552489231146975240) (lf 1405154423445291048) (lf 139103053766869) (lf 3490127)) (node (lf 1288047087694594062) (lf 56630151028807) (lf 135805190037671) (lf 10939990040))) (node (node (node (lf 10403045515) (lf 128654538260526) (lf 10403045515) (lf 10403045515)) (lf 11342766217) (lf 123709085573325) (lf 16712130743)) (node (node (lf 12013723795) (lf 126458467762266) (lf 12013723795) (lf 12013723795)) (lf 32439150206995) (lf 123709622509781) (lf 3391773)) (node (lf 32437539397651) (lf 1126003273486450842) (lf 15101321431) (lf 3162467)) (node (lf 1318945) (lf 8486430125394151096454) (lf 7181262891) (lf 86871887822876))) (node (node (node (lf 17043571204107) (lf 16912924726) (lf 17043571204107) (lf 17043571204107)) (lf 102815948431499) (lf 50033618214931) (lf 16980599027)) (node (node (lf 30238247673875) (lf 128658296356966) (lf 30238247673875) (lf 30238247673875)) (lf 6863008549520194945170) (lf 8265118743802991411352) (lf 3326251)) (node (lf 120407194820755) (lf 12685058205) (lf 123709890961617) (lf 3539315)) (node (lf 10805780625) (lf 50033081294923) (lf 16040943823) (lf 16912711708))))) (node (node (node (node (node (lf 1204359) (lf 102265185058846) (lf 1204359) (lf 1204359)) (lf 319523) (lf 58829979607051) (lf 1076488969238724782)) (node (node (lf 43433863553039) (lf 119859250413626) (lf 43433863553039) (lf 43433863553039)) (lf 129205167022219) (lf 133605361377491) (lf 16846315739)) (node (node (lf 30238247673863) (lf 16644915306) (lf 30238247673863) (lf 30238247673863)) (lf 1482805) (lf 1558296054712647754) (lf 3522863)) (node (lf 120409073868939) (lf 9298010295745849426076) (lf 1013431976714764448) (lf 3252619))) (node (node (node (lf 10134560903) (lf 12483584058) (lf 10134560903) (lf 10134560903)) (lf 1876141) (lf 6241755211) (lf 135805995344051)) (node (node (lf 7600770206283894702214) (lf 15704342595) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 25841409253391) (lf 16443416787) (lf 2056415)) (node (lf 6715326495144419672198) (lf 1396146674501828630) (lf 9224371956933029675162) (lf 3178821)) (node (lf 103914654638221) (lf 1679555) (lf 56631493189671) (lf 119856431841296))) (node (node (node (lf 756688309946753158) (lf 2064547) (lf 756688309946753158) (lf 756688309946753158)) (lf 127005875314855) (lf 131405666967751) (lf 139104664576181)) (node (node (lf 7674638256168252850316) (lf 16913121358) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1071952929991475342) (lf 119311441649815) (lf 3244301)) (node (lf 119307817394325) (lf 1414163272302936090) (lf 139103322218701) (lf 3490135)) (node (lf 122606352326811) (lf 98531217821732469624815622) (lf 8781695141208057757862) (lf 13087473688))) (node (node (node (lf 13624500363) (lf 12214362166) (lf 13624500363) (lf 13624500363)) (lf 1400875) (lf 123709085524113) (lf 16577781943)) (node (node (lf 7748434236364146507923) (lf 1876192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225610002451) (lf 123709622509721) (lf 3440927)) (node (lf 50031738740763) (lf 33539064438813) (lf 14967070879) (lf 3539303)) (node (lf 10805829789) (lf 14027399367) (lf 138004481728683) (lf 102265050841116)))) (node (node (node (node (lf 1335435) (lf 117658348077086) (lf 1335435) (lf 1335435)) (lf 1368227) (lf 113813212455051) (lf 1666395641519816754)) (node (node (lf 87420906365067) (lf 128655343566906) (lf 87420906365067) (lf 87420906365067)) (lf 8633913990596238000266) (lf 8929206034056162730178) (lf 16846119099)) (node (node (lf 87421443301511) (lf 2064632) (lf 87421443301511) (lf 87421443301511)) (lf 4094107701) (lf 122610379350219) (lf 3522871)) (node (lf 8043618172539944263818) (lf 12617908384) (lf 1859683) (lf 3416479))) (node (node (node (lf 13355835527) (lf 14362632278) (lf 13355835527) (lf 13355835527)) (lf 30239724216359) (lf 14832771277) (lf 9224480056519836844210)) (node (node (lf 7600842271574514024582) (lf 2031683) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1360112928808026126) (lf 14564368533) (lf 137455464202462)) (node (lf 7896026205551489900678) (lf 100617260679318) (lf 51133398294557) (lf 3342663)) (node (lf 8117288054694580748428) (lf 1876169) (lf 1612345298024710182) (lf 128652524994576))) (node (node (node (lf 2885787659) (lf 13087653934) (lf 2885787659) (lf 2885787659)) (lf 6715398561535624495238) (lf 131405532684431) (lf 9298276040563618513076)) (node (node (lf 3422773267) (lf 126458199326806) (lf 3422773267) (lf 3422773267)) (lf 11879702673) (lf 9076798002144061571222) (lf 3522833)) (node (lf 972865490711134344) (lf 138001394393267) (lf 139103053652125) (lf 3440987)) (node (lf 87421577519247) (lf 127008023060679) (lf 136904835915977) (lf 15033630744))) (node (node (node (lf 24740957921293) (lf 119858981978166) (lf 24740957921293) (lf 24740957921293)) (lf 32438747488267) (lf 1008921229187940496) (lf 136905775456473)) (node (node (lf 46731190542357) (lf 2031840) (lf 46731190542357) (lf 46731190542357)) (lf 133602945179827) (lf 136904298930389) (lf 3178789)) (node (lf 87421711769739) (lf 12685107373) (lf 8265145767599913156766) (lf 3539307)) (node (lf 10805829777) (lf 14564335817) (lf 1071985919098699946) (lf 119857237147676)))) (node (node (node (node (lf 873787397950750854) (lf 126454441230366) (lf 873787397950750854) (lf 873787397950750854)) (lf 1315079681447624738) (lf 120410416439435) (lf 135806129692883)) (node (node (lf 96217938911371) (lf 13826023502) (lf 96217938911371) (lf 96217938911371)) (lf 368683) (lf 1744981) (lf 139104664395965)) (node (lf 118209782161559) (lf 12148170901) (lf 121510733439131) (lf 3440955)) (node (lf 51131384569877) (lf 680003) (lf 133606435250403) (lf 86871082516496))) (node (node (node (lf 7305658333200028598407) (lf 1876131) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540203047) (lf 1695823) (lf 9224480055968940048562)) (node (node (lf 1224996691971784716) (lf 117661569302606) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 97318524477583) (lf 1540279456911474758) (lf 3293443)) (node (lf 31338296188951) (lf 1107986125593821334) (lf 123709890977997) (lf 3408207)) (node (lf 1302559) (lf 1026937276964864194) (lf 131407277777063) (lf 85772107743256))) (node (node (node (lf 5033517067) (lf 15033810990) (lf 5033517067) (lf 5033517067)) (lf 3825541159) (lf 8781650092566125297806) (lf 16712130803)) (node (node (lf 10403094675) (lf 16913186902) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 1777753) (lf 3424537)) (node (lf 17044376608779) (lf 102816351084699) (lf 9298167940976811278492) (lf 3293533)) (node (lf 999887088878043278) (lf 127007486173319) (lf 1049465172316979368) (lf 133051108442136))) (node (node (node (lf 918820095555379338) (lf 128655075131446) (lf 918820095555379338) (lf 918820095555379338)) (lf 90068884478223274941366282) (lf 47834460741651) (lf 136905708437720)) (node (node (lf 954862087519273109) (lf 16242221170) (lf 954862087519273109) (lf 954862087519273109)) (lf 133603213631667) (lf 123709622395033) (lf 3309861)) (node (lf 102814874558603) (lf 103916399599773) (lf 123710025179345) (lf 3424627)) (node (lf 10805813393) (lf 14564270217) (lf 876621) (lf 128653330300956)))) (node (node (node (node (lf 2617368583) (lf 16912728094) (lf 2617368583) (lf 2617368583)) (lf 1417385) (lf 8634004080183119200394) (lf 138005152948403)) (node (node (lf 113810124955783) (lf 1835075) (lf 113810124955783) (lf 113810124955783)) (lf 11879686285) (lf 7852466261) (lf 139104999932092)) (node (lf 100615985488007) (lf 1098981675319574676) (lf 122610245066955) (lf 3244349)) (node (lf 85837127663781805736280076) (lf 1728707) (lf 1876195) (lf 102264245534736))) (node (node (node (lf 92919001325703) (lf 16241680498) (lf 92919001325703) (lf 92919001325703)) (lf 100617059377319) (lf 1504245711217672206) (lf 139104933028083)) (node (node (lf 114910844559497) (lf 126457662455886) (lf 114910844559497) (lf 114910844559497)) (lf 792729753094504590) (lf 122610110882003) (lf 3482023)) (node (lf 84628054144109948558278664) (lf 1405154423310975000) (lf 139103053766861) (lf 3539279)) (node (lf 1288047087694561294) (lf 56630687899719) (lf 131407143297191) (lf 95667712540696))) (node (node (node (lf 11476787339) (lf 133052584837166) (lf 11476787339) (lf 11476787339)) (lf 15637749927) (lf 114912858316945) (lf 16577880295)) (node (node (lf 14161207443) (lf 128657491050586) (lf 14161207443) (lf 14161207443)) (lf 63225878454323) (lf 136903762043093) (lf 3490077)) (node (lf 32437539397643) (lf 1126003273486385306) (lf 15101321423) (lf 3342691)) (node (lf 18144022470681) (lf 8486466154191170060422) (lf 58830516477995) (lf 10469269532))) (node (node (node (lf 25839664226311) (lf 12482797626) (lf 25839664226311) (lf 25839664226311)) (lf 129205167038635) (lf 63227757748243) (lf 16980599019)) (node (node (lf 47830433718291) (lf 133056342933606) (lf 47830433718291) (lf 47830433718291)) (lf 8929061901273753084066) (lf 9150562459341049888920) (lf 3408175)) (node (lf 102815008776331) (lf 16980091061) (lf 123709890961569) (lf 3178869)) (node (lf 123705863905425) (lf 58829979623499) (lf 16040943791) (lf 10603487262))))) (node (node (node (node (node (lf 1335431) (lf 10603749406) (lf 1335431) (lf 1335431)) (lf 352291) (lf 99740291179273090748661770) (lf 1990771)) (node (node (lf 43432789794827) (lf 15033909306) (lf 43432789794827) (lf 43432789794827)) (lf 6862972516324592599178) (lf 120410953375891) (lf 16846315707)) (node (node (lf 47832447000599) (lf 16913350762) (lf 47832447000599) (lf 47832447000599)) (lf 3825639475) (lf 1558296054712647706) (lf 3408183)) (node (lf 6862900449933387776138) (lf 12685025441) (lf 1013431976714698912) (lf 3449251))) (node (node (node (lf 11208302727) (lf 1597603) (lf 11208302727) (lf 11208302727)) (lf 1876149) (lf 5167996941) (lf 135805995212979)) (node (node (lf 7600842263877932630150) (lf 15705071722) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 166029410254886) (lf 14295916693) (lf 2023663)) (node (lf 7895918115861830975622) (lf 1396146674501730326) (lf 9224371956933029609626) (lf 3260741)) (node (lf 121506840682637) (lf 1745091) (lf 196819494387782) (lf 15033565200))) (node (node (node (lf 900812294115631238) (lf 100067235512366) (lf 900812294115631238) (lf 900812294115631238)) (lf 100617059360903) (lf 131405666967695) (lf 139104933028053)) (node (node (lf 7674638256168252850312) (lf 119861129461846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702701) (lf 122609976631495) (lf 3375377)) (node (lf 720660063086346376) (lf 1414162721943142426) (lf 123709890863261) (lf 3539287)) (node (lf 88521357582479) (lf 118211393167559) (lf 9076843046387410583718) (lf 113259898847256))) (node (node (node (lf 7453250302387237781643) (lf 13087719478) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32438747504683) (lf 941365585509941392) (lf 16577650871)) (node (node (lf 1220629) (lf 15436873830) (lf 1220629) (lf 1220629)) (lf 63225878437907) (lf 136903762043081) (lf 3473695)) (node (lf 50031738707987) (lf 1423171021246464044) (lf 14967038159) (lf 3391851)) (node (lf 123705863954589) (lf 14564270279) (lf 129207851638955) (lf 13087506460)))) (node (node (node (node (lf 1597579) (lf 119857371365406) (lf 1597579) (lf 1597579)) (lf 1400995) (lf 129207314784459) (lf 1666395641519685682)) (node (node (lf 113809185431691) (lf 133053390143546) (lf 113809185431691) (lf 113809185431691)) (lf 1417261) (lf 8043744303020015894674) (lf 139105067245789)) (node (lf 100615985504407) (lf 7852204085) (lf 122610379350171) (lf 3211577)) (node (lf 8043618171440365453450) (lf 1441952) (lf 63229100089443) (lf 3383707))) (node (node (node (lf 11208417415) (lf 14631067738) (lf 11208417415) (lf 11208417415)) (lf 56628003282983) (lf 14027432077) (lf 9224480056519836713138)) (node (node (lf 1187857) (lf 2031811) (lf 1187857) (lf 1187857)) (lf 97318524510375) (lf 16443482325) (lf 3162371)) (node (lf 7896026205551422750854) (lf 135252212596902) (lf 51133398229021) (lf 3162443)) (node (lf 8117414157133615939724) (lf 1745101) (lf 131407277777123) (lf 133050571571216))) (node (node (node (lf 5033271307) (lf 113261375242286) (lf 5033271307) (lf 5033271307)) (lf 8486285992611741450374) (lf 8781650092566125297862) (lf 9150688575524852891828)) (node (node (lf 5570256915) (lf 128657222615126) (lf 5570256915) (lf 5570256915)) (lf 11879686289) (lf 9076770979996205891734) (lf 3391763)) (node (lf 972865490711117960) (lf 103916399583387) (lf 9298167940976811344076) (lf 3473755)) (node (lf 122606218043535) (lf 118210990497927) (lf 136904835915945) (lf 15369175064))) (node (node (node (lf 42333143965709) (lf 15033876534) (lf 42333143965709) (lf 42333143965709)) (lf 58827831894059) (lf 1728595) (lf 136905641238745)) (node (node (lf 954848893111279762) (lf 2064608) (lf 954848893111279762) (lf 954848893111279762)) (lf 102816485367955) (lf 123709622493337) (lf 3195173)) (node (lf 102815008792731) (lf 12685107357) (lf 123710025212121) (lf 3285391)) (node (lf 123705863954577) (lf 15638077641) (lf 1126030764498567338) (lf 15033663516)))) (node (node (node (node (lf 1105927) (lf 128653464518686) (lf 1105927) (lf 1105927)) (lf 1384611) (lf 129206509461643) (lf 135806129692851)) (node (node (lf 113810124955787) (lf 14362001475) (lf 113810124955787) (lf 113810124955787)) (lf 11879686315) (lf 6241820755) (lf 139105000128732)) (node (lf 100615985488019) (lf 16443154611) (lf 138003542139083) (lf 3473723)) (node (lf 51131384569869) (lf 811075) (lf 8634112179769926238370) (lf 10939924496))) (node (node (node (lf 13745036271623) (lf 15436374118) (lf 13745036271623) (lf 13745036271623)) (lf 56628003266567) (lf 183623744045126) (lf 2007157)) (node (node (lf 1224996691971784712) (lf 119860592590926) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 131403519221927) (lf 1540279456911474710) (lf 3326211)) (node (lf 31337759301641) (lf 31339772813337) (lf 139103322218715) (lf 3440975)) (node (lf 10551681742394114621454) (lf 1630279) (lf 128108608413863) (lf 86871619387416))) (node (node (node (lf 9597722763) (lf 15369355310) (lf 9597722763) (lf 9597722763)) (lf 2751782921) (lf 8781650092566125265038) (lf 16712130791)) (node (node (lf 12013707411) (lf 15034171482) (lf 12013707411) (lf 12013707411)) (lf 32439284441139) (lf 48934106603545) (lf 3490073)) (node (lf 32437673631771) (lf 846779546229620890) (lf 9298154428528259072156) (lf 3318163)) (node (lf 999887088878010510) (lf 8486466157489772093634) (lf 1117020815994978472) (lf 16644243480))) (node (node (node (lf 918828892453707914) (lf 133053121708086) (lf 918828892453707914) (lf 918828892453707914)) (lf 102816082665643) (lf 63228026200147) (lf 136905708339416)) (node (node (lf 1237015) (lf 2031845) (lf 1237015) (lf 1237015)) (lf 133602945163411) (lf 136904298930329) (lf 3326245)) (node (lf 120409073885339) (lf 139100906021037) (lf 123710025179297) (lf 3473779)) (node (lf 123705863938193) (lf 8560262142083443769480) (lf 876589) (lf 133051376877596)))) (node (node (node (node (lf 4765048839) (lf 11678277678) (lf 4765048839) (lf 4765048839)) (lf 1482921) (lf 8634058123378647646346) (lf 134706483716307)) (node (node (lf 113811198697607) (lf 1835203) (lf 113811198697607) (lf 113811198697607)) (lf 12684992653) (lf 7852499029) (lf 139104597278908)) (node (lf 118208171532423) (lf 1499191) (lf 122610245001371) (lf 3277117)) (node (lf 121506840682651) (lf 1859779) (lf 1908965) (lf 13087408144))) (node (node (node (lf 110511187435657) (lf 2031651) (lf 110511187435657) (lf 110511187435657)) (lf 96218610196615) (lf 114912858300615) (lf 136905641320661)) (node (node (lf 114910844690577) (lf 128656685744206) (lf 114910844690577) (lf 114910844690577)) (lf 1071953480082866342) (lf 119311441748119) (lf 3514795)) (node (lf 84628054252200188107210772) (lf 1531963) (lf 139103053766813) (lf 3408215)) (node (lf 1288046537603203086) (lf 56630687948871) (lf 135805189808295) (lf 100065759117336))) (node (node (node (lf 13624270987) (lf 16644423726) (lf 13624270987) (lf 13624270987)) (lf 11879653513) (lf 123709085573321) (lf 16577880279)) (node (node (lf 12013756563) (lf 133055537627226) (lf 12013756563) (lf 12013756563)) (lf 63225475784723) (lf 119311441764505) (lf 3522845)) (node (lf 50031738724379) (lf 1126002723126591642) (lf 15101321375) (lf 3424615)) (node (lf 18144022470673) (lf 1646665) (lf 1630361895557480490) (lf 10940022812))) (node (node (node (lf 43431850270727) (lf 13087752250) (lf 43431850270727) (lf 43431850270727)) (lf 102816082649227) (lf 63228026183699) (lf 16980599003)) (node (node (lf 17044108140551) (lf 16644882534) (lf 17044108140551) (lf 17044108140551)) (lf 8929043885775664726162) (lf 1794139) (lf 3440943)) (node (lf 120407194820747) (lf 12684992669) (lf 123709890896033) (lf 3277173)) (node (lf 15100813465) (lf 58829979639883) (lf 16040911055) (lf 10940039198))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1152487c3ed0769 0xaa2488c45907ca 0x1e3c37049138102 0x24563c386fe8dc3) (w 0x17405149178ebe 0x117622e84549233 0x1c42274c4e90769 0x1af43b047118f1e)) (q (w 0x246e04087aa8ec3 0x243a48ec4130a41 0x248622b891f8852 0x1b2a375c6c10dd5) (w 0xa0416246cb8eb2 0x249611a82a69247 0x249e38087710dcd 0x24a61cd839f0bd1))) (q (q (w 0x6ea089c11309a1 0x248422c492b82ca 0x24b613782a89243 0x1eaa497c801100a) (w 0x52498c7a307a2 0x762499c21105f2 0x9c02449358242 0xf941f684d0926f)) (q (w 0xb0402f85ee9273 0x1ab42de84d09277 0x24f614c86988b7b 0x24fe2af81f103ad) (w 0x1fb43f484130fe9 0x161c250891e9283 0x156429385250b0a 0x251629b81ff1287)))) (q (q (q (w 0x224a4a3c4eb0ced 0x1ab24a4c38306de 0x20b400a494b8cc6 0x25400a494d9132) (w 0x253e42288b310c2 0x19e24a8c7710e71 0x167c2d088f709ee 0x1cee3ac873a92a7)) (q (w 0x1aec38449558e06 0x1d263c7874892af 0x25662a483830365 0x1c4a4adc6bf0e31) (w 0x257e371895d8f1a 0x524adc95b0ea1 0x52417c89b105e 0x524b0c8451166))) (q (q (w 0x52419c833113e 0x2562412c87f104a 0xa6c1c2495983f2 0x1caa4b1c38b071e) (w 0x259637b83a10d72 0x15142a0845f0769 0x113a4b3c5850b12 0x116c2c3496987a2)) (q (w 0x13d427783b50a8a 0xed24b5c55d12ce 0x1a724b6c5450a82 0x1024293496f8702) (w 0x13a24b8c67f0a7a 0xb8c40144df89be 0x121432f84ca89d3 0x19fc29b894292e7))))) (q (q (q (q (w 0x1c0635e870092eb 0x2c0c549778556 0x116c1da418b831a 0x3c0098186831b) (w 0x20d641a801492f3 0x25ee1cd839d0a41 0x1c2a4bec6670661 0x168434b497f8d7e)) (q (w 0x161c290891f1303 0x260e2ac867f0a6e 0x1b944c2c7870e81 0x1b924c4c4b9130f) (w 0x193c34b498b92ae 0x1ba44bf8328931b 0x208c00a498f85c6 0x43c0a3482390ce))) (q (q (w 0x1c1636087049323 0x26563a389938556 0x12e44cbc9850e6d 0xe324cdc43b1333) (w 0x267e1c0899d858e 0x1ba24d0c53d0769 0x13ac33a46bf8d7e 0x268e12e82288dd3)) (q (w 0x1bba4d2c2610ce5 0x269e10a870f0f16 0x21844d4c2c70451 0xb024d5c8f9108a) (w 0xb2443049ad8142 0x20b411449ab9356 0x1c941d0482d9196 0x26c62d08698935f)))) (q (q (q (w 0x211647c88450451 0x1ae610a86b90ded 0x149237bc6610d59 0x2540ea49b381ba) (w 0x26de31e8674936b 0xd624d4c2c91351 0x26e61b68389052e 0x19dc2d086411345)) (q (w 0x18b24d1c20d0cea 0xd6a4ddc59d0b42 0x1841ac49bd86e2 0x84419a49bf86b6) (w 0xe7426949c1841a 0x15ac0ec49c38732 0x257438349c58142 0x27261948343138f))) (q (q (w 0x17aa4e5c63d0c59 0x19fc35649cd8b2a 0x27462ae86ac939f 0x1d2a399c78f0e65) (w 0x274e39f878f8f1a 0x19c24eac3d108ad 0x1b9a4ebc6550c7a 0x276e21d89d992a2)) (q (w 0x1c224eec7610e85 0x9841144709922a 0xa6c33a86770636 0x277e2158586922b) (w 0x19da4f0c4e30ced 0x84419749e38cb2 0x254c48a89e5841a 0xe2c1c784f70cb6)))))) (q (q (q (q (q (w 0x6ac079491583fe 0x6f20d5c3190962 0x254e400884f13b6 0xed24f3c39907b9) (w 0x161c227839b0856 0x27ae189832e93d3 0x27a24f6c9890379 0x34c0d549ef88b6)) (q (w 0x53c0a6858513e3 0x20344cd880a93e7 0x9244f589a89337 0x68407949e593ca) (w 0x74c256831901aa 0x157c087899113e6 0xb120d0c1ff0716 0x11e446d49918492))) (q (q (w 0xe7c2e549f391fa 0x10ec45a49f58732 0x1af43a087390972 0x6f437286e70d76) (w 0x213400a46bb9336 0x270400a46bd903e 0x5239cc6671386 0x205a3a0c8951052)) (q (w 0x23a240fc8190b1e 0xc5407948298b1e 0x1fbc0ac88d69337 0x16742d0862a9383) (w 0xaac49381bc93ef 0x93e106824e93f3 0x27ee11e82c90585 0x222c40a81570fe5)))) (q (q (q (w 0xdac174835893fb 0x167c2d0867293ff 0x42c17983309403 0xfb4214846c9407) (w 0x17ba502c45708b2 0xebc2364a078532 0xf5422b4a098756 0xfe423785289417)) (q (w 0x283e3c38774941b 0x5dc1014a118e2a 0x99416a83589427 0x285e38482ac942b) (w 0x1bb450cc7890d5d 0x9c450dc2150002 0x1e343b94a1d84d2 0x287e25680f28ee7))) (q (q (w 0x288647f866311a5 0x288432b86591199 0x195432c88d09443 0x242432f88d29447) (w 0x1abc0004a259446 0xf944f346af8d62 0x289e0f281d48d63 0x28a619482e31449)) (q (w 0x762515c03108ad 0x1aa4350817b1366 0xd044e383289367 0x1ac422a4a2d85c6) (w 0xa5c14646b188b2 0x1c4c3c686fc945f 0xb1451782c29463 0x83410782c49467))))) (q (q (q (q (w 0x1a9c5194a358d4e 0xe141c44a33946a 0x2244137885e946f 0x1b06360871a9473) (w 0x1c6e109859d0b31 0x1a5a51dc41308b1 0x12bc2a84a3d8c6e 0x18dc1b0869a947f)) (q (w 0x271e4e383229483 0x21aa521c65b11d9 0x752522c65b0cb2 0x1662523c06100ba) (w 0x1662524c6570caa 0x26822ccc6610cca 0x12ac327453b8a76 0x28f651e860a9343))) (q (q (w 0x292e29586370d35 0x1a5a526c7710ed5 0xb02527c69d0636 0x1a74528c2990536) (w 0xb02529c6a70d42 0xbc1284a5584b2 0x1a9c16082c504b2 0x2966171834294af)) (q (w 0x12423b3c78d0ecd 0x163c5124a5b894a 0x1e1c3b44a5d9442 0x1a723b4c5df0eea) (w 0xe742944775895e 0x1e243974a5f8736 0x29860f881d28e5f 0x1a8422a857f0a4d)))) (q (q (q (w 0x322531c6a90d4e 0x191c34d4a6587ea 0x98a533c6a106e2 0x13421f5c3eb07d2) (w 0x14a2534c4e1078e 0x1d7a535c685090a 0xf4422c475f8f0e 0x17fc4b44a6d8bfe)) (q (w 0x29be29a83b492d3 0x29c6017803309a5 0x1332539c4a90769 0x13841da4a7581b2) (w 0xf4c2694a7789b6 0x1c2638482a694f3 0x149253dc4f30769 0xed253ec35f01c6))) (q (q (w 0x14cc5374a7f8946 0x1c4c3c6873494df 0x2a0613086768e27 0x11620c6c45f0319) (w 0x17a2541c6030142 0x1eec00a4a858d16 0x111426547bb8f8a 0x88c169838e888b)) (q (w 0x28643924a87843e 0xdc392c3a10002 0x50407680e90076 0xe2a076c1e3027e) (w 0x17f42cb41418626 0xb8450d4a198c02 0xc6c32942e185ae 0x28643164a898d2a))))))) (q (q (q (q (q (q (w 0x1a9c3518a870626 0xdc41b785569517 0x85e10b8014951b 0x2a3e2c4842d0b09) (w 0x2a461d483af09fa 0xed4549c4ab0d2d 0x11044ef4a958d46 0x24fa220c5fb083e)) (q (w 0x16124efc1d501b2 0xd7254bc587123e 0x2a6e3518a9986da 0xe2a4b2c9650429) (w 0x161254ec38f0536 0xb4a54fc58707da 0xfbc2c44aa184c2 0x231c0af87ea9547))) (q (q (w 0x1c263848328954b 0x165a1f5c3eb07b9 0x1041da45978b3a 0x37409540418442) (w 0x2aa61f383d8954f 0x154e2a983af0aa9 0x149a2aac06308b1 0x44a555c53d081e)) (q (w 0x12bc315411389be 0x2ab632a89b689bf 0x1a6a557c413089d 0x2043cd4ab18a6e) (w 0x17e44e64ab3908e 0x14a42158524939b 0x2ade08181b8956b 0x2ae634382f50c69)))) (q (q (q (w 0x26a435082eb0661 0x2aee3c686e29353 0x2af610084630b0d 0xfee1fd84010e49) (w 0x2adc55fc95f0689 0x138c2664ac182ae 0x1484031841c9587 0x262c0de4ac58a4a)) (q (w 0x188c3274ac7864a 0x6041ad4ac9862e 0x2b360b281b89597 0x1d2a567c1f30715) (w 0x1424566874b9576 0x1aac54b4abb82ca 0x11ec2388724952f 0x2b4632b867288e3))) (q (q (w 0x2b4e27a84ef0769 0x142253dc4ed14f5 0x1d3a56ac3ff02b2 0x14143b5c76b0ee2) (w 0x17b256bc3ff0bbe 0xc6c1ac4ad9923e 0x55c0dc4adb862e 0x1e440ef87b495bb)) (q (w 0x2b8633d869695bf 0x32406280230091 0x159c1e884d28047 0x180c52a82c48093) (w 0x295617a862c818b 0xc944bfc97f0e89 0x262e4c5832495c7 0x2b9625b89870379))))) (q (q (q (q (w 0x4244c4c9890371 0x2ba6168838e95cf 0x74604681ed03a1 0xe2a575c259049d) (w 0xde43f04aed8706 0x2bc6121833295df 0xe82579c36f159d 0xe0c567472b8e56)) (q (w 0x2bde0ff896a95eb 0x1c323a2c7590e89 0xc4266470d8e46 0xb42274af98996) (w 0x7fc1c54afb88aa 0x2be41ed84ca95fb 0x113c57d83dc95ff 0x2bee271867487bb))) (q (q (w 0x93a580c4e30b05 0x2c0e1978331005e 0xcc2582c1090371 0xfe42f94b0781ba) (w 0x173c12285c29613 0x1904176862c9617 0x170c01983d8961b 0x18f45704b0f8b82)) (q (w 0x2c4e0b283469623 0x218442a896d1621 0xf7258ac84d10ae 0xed42fd818d0816) (w 0x103c29a8520962f 0x2c6e12e85d49633 0xe8258ec1650a11 0xc5c32947298e52)))) (q (q (q (w 0x2a3a329c62b0c6a 0x2c5442f4b1f83e2 0x2c862718afe962b 0x2122591c5770715) (w 0x2bbe0b2815915de 0x14a23a8c7590ea1 0x4241924b25830a 0x136e26d8afe964f)) (q (w 0x17ac2f480650835 0x190c2a08ae09653 0x2cb61b083889657 0x2cbe2c384a90b11) (w 0x10da598c96d15c1 0xf442654b33877e 0x74c02d81d6966b 0x20c0dd4b378d56))) (q (q (w 0xcc4017832e9673 0x20c4ed81ba9677 0x1c6e1cf871a967b 0x266a49bc25b126d) (w 0x84c2cb499b81ae 0xc0610883008b2f 0x123a126c20d0499 0x1684327448f873a)) (q (w 0x19462d086508c9f 0xf5a2cdc2130b35 0xe641ec43d78732 0xbfe10882fe87b3) (w 0xa1a249c39d0925 0x83c1444287841e 0xa36107828c8513 0x106a145c20f0515)))))) (q (q (q (q (q (w 0xe74246441b8736 0x12461ce8490891b 0xc0a128c20d04a1 0xe641ed43038422) (w 0x19362d0864c87b7 0xbea17ec21105f9 0xe6c20f42fb8422 0x10761cd841c883f)) (q (w 0x247a210c39b0841 0x167c2e9491f8736 0x17562cf85d48ba7 0x25c22ebc59f0bad) (w 0x158453549718ac6 0x25a62b3896894d7 0x268252dc39d14b5 0x84c52449a18b42))) (q (q (w 0x28be1078a2e9493 0x2a0a2ccc2130b31 0x84c50c4a838ad6 0x2aa61cc8aa89433) (w 0x2b2255cc6611571 0x1a0c4e64ac98b42 0x2a262578a88939b 0x2c7a024c6630091)) (q (w 0x156c5804b1f8abe 0x9d610382749603 0x101a1e2c3910789 0x81411d44078726) (w 0x164610585908477 0x29e22c9c20b0b25 0x156c5344a798ace 0x2aae33e8aaa94d3)))) (q (q (q (w 0x2bc2558c67f1561 0x196c5854af18222 0x24762b1891c9617 0x268a4b3c55d12cd) (w 0x28d452b49a38caa 0x295e1cd8a96946b 0x11021f5c39907d5 0x444d444418d56)) (q (w 0x16f633185bc9353 0xfea50ec2071439 0xe5423843fb8726 0x27a62ae89e888e3) (w 0x26324f7c3a913dd 0x86c545498d9302 0x2a5e0f08acc9517 0x235ac6b50001))) (q (q (w 0x1acc00046b78d6e 0x8636180208003 0x342359c6cf01a1 0x1bb410a40d18da2) (w 0x1b3e37782148d87 0x852368c6f10429 0x1bd410a46ed8de6 0xe8639383a0842b)) (q (w 0x1aca36dc78d0db5 0x1e1c36a46b38f1a 0x863c380208dab 0x1b22068c78701a1) (w 0x1d6436b46c98ee2 0x1b763ac86dc8daf 0x1b7a366c7230d99 0x1e243ad46df8e46))))) (q (q (q (q (w 0x1bc63c486f88ddf 0x2367c78b0d9d 0x1e1436840018f0a 0x1bb63b786ec8da3) (w 0x1d521d0c76f0741 0x1d5c35a46f38eae 0x1bd63ab87288d6b 0x1ada37cc7210df5)) (q (w 0x83400a46b78e42 0x86e10d8014841b 0x52109c2130029 0x84400a420f841e) (w 0x86610c80148423 0x5237dc7ff0029 0x20f400a4721906e 0x1c9e3ef80148e47))) (q (q (w 0x52394c8410029 0x1e5c00a47559072 0x1e0038228802b 0x8a2006c00d0451) (w 0x209c11440118022 0x16461cb85908453 0x20d22c9c3970b25 0xe7c2cb47579142)) (q (w 0x166e2ce859a8eb3 0x16623adc39f1491 0x167450c4599873e 0x1dc62528ac88edf) (w 0x84a3c2c5a11511 0x22841144213873e 0x1e1e344891c8453 0x1c8237dc8090df5)))) (q (q (q (w 0x22ac39147219146 0x1c9e3f387268e47 0x1d52394c8af0e51 0x1e7c00a4755914e) (w 0x1e2633289e4802b 0x2b02220c39b0881 0xec44f7478b83ba 0x1e5e18d8a8a8f1b)) (q (w 0x2cca3efc3b7089d 0x1e3c39a47ff87fe 0x340038210904f 0x20de030828a906b) (w 0x20e61ad80610311 0xd7c1ad82990515 0x21063a581ba907b 0x2c12450c40907b9))) (q (q (w 0x128c26f491d82b2 0x18b4252863489bf 0x27be4ec81ba93cb 0x17c20f4a19887a) (w 0x2a2622b844f1493 0x2aa4016803103ad 0x2b061bf838c9517 0x123a564c0dd091d)) (q (w 0xc640784b3381c6 0x74c0d681af01a6 0x118c0fb8586967f 0x1c35e4b418a8e) (w 0x18ba5a1c00d0022 0x10e25a2c2d508de 0x140c749ef93de 0x2d2604189ee968f)))))))) (q (q (q (q (q (q (q (w 0x1f845a5c159156d 0x76c0ff81f90f7a 0x2d3e0f08b48969b 0xcba5a8c3710d39) (w 0x77c59e4b5384b2 0x2d5e23f83fa96ab 0x2bea5acc8270a09 0x1d443b14afb8cb2)) (q (w 0xffc1df85a70a0a 0x2d6e3a585068ec7 0x20043de8159156e 0x2d760ed81f103fe) (w 0x17c00189e708ad 0x2d344004b5f883e 0xac1064b4d83e2 0x2d8e31b860a96c3))) (q (q (w 0x12da5b2c7730c15 0x4dc05b4b678206 0x2da60f08ab6826f 0x12dc03c80f703ad) (w 0x1d344a889850872 0xa6c1694b6b8e9e 0x1ab25b6c38f0716 0x1a5a5b7c55d0bf6)) (q (w 0x5442924b718c8e 0x2c1e0718b0696e7 0x1d325bac31b0c9d 0xb42694b77941e) (w 0x1a5c5ba869c96f3 0x2d0e42b8b4296eb 0xed25bdc3ff0a09 0x2a4a2a5c54b0a9a)))) (q (q (q (w 0x2df65ba8a938952 0x134426580dd0925 0x2e062ca85e896ff 0x12043154b838bf2) (w 0x120632f867b0c86 0xcca5c2c6450c59 0xf342654b87848a 0x172c1f485c29713)) (q (w 0x2e361b8835c9717 0x2ca25c7c6130bd5 0x2e062ca8b810856 0xd745c8c31305fd) (w 0x5d41ae4b9386be 0x12425cbc285172b 0x2c645ccc52701c2 0x15641d78535081e))) (q (q (w 0x2e6e06f83309633 0x20da5cec3bf0969 0x53a5cfc35b052e 0x27c61c5814d13e2) (w 0xdb45d0c27d06b9 0xeac1f28b7e9747 0x198c1e68b7e974b 0x11bc3074ba78756)) (q (w 0x2eae20e85269753 0x2b14248800b01c2 0x198417a832e975b 0x53c06980f2975f) (w 0x276421c4bb1829a 0x2ed61e784d09767 0x28f25dbc0330499 0x28f633f852508de))))) (q (q (q (q (w 0x2ede2e18bb70b81 0x2ee608e824b0665 0x1ab25ddc4d50ce9 0x2efe32b8bbd8bf2) (w 0xed25e0c4a1123d 0xa1a26ec4e709ba 0x17342e04bc380c2 0x17041f38b0e978b)) (q (w 0x13e427883b4978f 0x12a4216890e9793 0x2f2e3288674921f 0x1a725cccb990a41) (w 0x19243394bcd940e 0x2f4620785e8979f 0x1a6a5e9c3770d39 0x17c25eac64906e6))) (q (q (w 0x103c555869d069e 0xd7406f82fe97af 0x1aac5eb4bd986b2 0x17e438d4bd797a2) (w 0x2f761f7867697b7 0x194258cc6891631 0x173c33b4bdf8636 0x10ac5804be18cae)) (q (w 0x87c3284be38852 0x156c5bf4be58baa 0x21445f4c65917cf 0x2d5a5f5c3b7077e) (w 0x1a2c3564b5788ee 0x2e7623c8b9c97db 0x2fbe58a83e90995 0x2fc632a86410ce9)))) (q (q (q (w 0x6e25f9c53b1621 0x14f45884bf58202 0x2fe621683b497ef 0x18ba5fdc2f506b5) (w 0x13725fec64105e2 0x2ccc3164bf797ee 0xdb41c44b338c56 0x300617a8b0297ff)) (q (w 0x17523efc3f90fbd 0xf442e04c0384c2 0xf9c1ee4c058bfe 0x10245cc4c07889e) (w 0x302e20583b49813 0x19d2606c64b0ce9 0x1cbc2034c0f8c8e 0xc2c31d472f935e))) (q (q (w 0xed24d7c60b0c22 0x12943c34c118c8e 0x2dc41da4787895e 0x30561d78c089827) (w 0xd6a60bc3ef0ce1 0x2d8c33c4c1981b6 0x2dd633e8b7496c7 0x306e1d583c716fd)) (q (w 0x2d0a60ec05d08a9 0x154260fc38106fa 0x4240de4c218756 0x30961db85a69847) (w 0xe2a613c02b0499 0x10ac5394c2983ea 0x30b61f4844e9857 0x30be244811b0999)))))) (q (q (q (q (q (w 0x1172618c63f0c55 0x128427d445d8816 0x30d624484cc9867 0xf444b48a4908ad) (w 0x30de0848acc9493 0xe3261cc31305f5 0x1d2c0df4c3b83ca 0x30fe2158a7e987b)) (q (w 0x124a420c8410a0d 0x1d143bc4c418942 0x311631b860e9887 0xf262ff83c91789) (w 0x12da5e2c2590499 0x11e425a4c4788f2 0x312e499835a9893 0x2b96081847915c9))) (q (q (w 0x12ea626c11703a5 0x31462828c4f93a6 0x2e62629c95b0689 0x315653d84e30a6a) (w 0x2a225bac96d16e9 0xb541974c5787ce 0x316e32c8c1a98b3 0x1a6262ec6490ce9)) (q (w 0x11e45ae4c5f8c92 0x318632b86ac96bb 0x1f843cc8159169d 0x7e410087bd1002) (w 0x25b2631c1ff03e2 0x31962c4858709e6 0x19f4337857d0d2d 0x214432a8bee98cf)))) (q (q (q (w 0x11bc42c83bf17d6 0x15044b685070b9a 0x214c63385830a56 0x215c42a8c65109e) (w 0x1640394bef909a 0x15f42198bcd0bde 0x2162633c67d14f6 0x195432b8c6997d6)) (q (w 0x319c2c185410d5a 0x56442d8b3d0cfa 0x1f843cc83f907fe 0x7e41008c631002) (w 0x213463281db03e2 0x2154427885310ae 0xe3a633c85f10c2 0x1a7c60f8c6b84c2))) (q (q (w 0x265c3ff4c6d8cde 0x166c5878859173a 0x2134350867d10b6 0x31be42e8851109e) (w 0x1ab2638c08315c9 0x31b463786970cd6 0x138c4878581162a 0x215c42684d507da)) (q (w 0x17a43ad86ac98db 0xfe41ff885b0cfa 0x21344b6858518c6 0x217c636884f10ae) (w 0xffc631858498df 0x19f4338885b0d1e 0x2cf2639c85f0d42 0x56442c8851077e))))) (q (q (q (q (w 0x20043f086570cb2 0x76c0f881f90d5a 0x31de0808ac698eb 0x2d661ff8b590ffd) (w 0x11e45ac8b2910b5 0x1d6c42e885910a2 0x1ab432a86570cb2 0x31cc63a85850a56)) (q (w 0xea41f784650f32 0x217c6338c6d18de 0x213c4298857109a 0x1a6a594c86110aa) (w 0x191434c4b598c8a 0x1e64638880098cf 0x21740ed820103e2 0x13dc58a88510f7a))) (q (q (w 0x213463284f309c6 0x217c26a886110ae 0x31b6429884f10aa 0x1e3c31e8bef0ce1) (w 0x6ec59e86e317d6 0x17e4041815910b2 0x7c442d87991002 0x1a9c63183ff0402)) (q (w 0x1f842a0858903b6 0x218463685830a92 0x214c42788551652 0x1b041a24beb90be) (w 0x2e742f8874704ca 0x1a8c2fc88590e36 0x2dac4004b9d90ba 0x216c1ff8b4f0a16)))) (q (q (q (w 0x21243f0815f173a 0x11e41b083710706 0x21443de869d0f32 0x138c27b842908c6) (w 0x2c5442e885f14f6 0x13541f6890f0b02 0x21843518857109a 0x2c5431e8c1696d7)) (q (w 0x17e45b88c68973b 0x1e640ac8b3d10b6 0x80440087e107fe 0x76c0f881f918c6) (w 0x2dac5ce86a30b0a 0x2fac429884f10c2 0x2fbe42a8b290d4e 0x21345f78bdd12d9))) (q (q (w 0x2dac43086a710ae 0x213c42a8b2917d6 0x2d0a594c85f10a6 0x2d743f04b4398ba) (w 0x26145b34b5d83f2 0x2d340f886e51002 0x21742c3847916cf 0x25b422d88510f7a)) (q (w 0x29ec27184f7162a 0x214c42b884d09e6 0x135443088551652 0x2d744284b6b90be) (w 0x259c429885d18b6 0x25b42958b2916d6 0x2154426885710c2 0x21545b58583155a))))))) (q (q (q (q (q (q (w 0x303a5f5c85f10c2 0xb8c4e44bef8cb2 0x21241b085a5182f 0x299c34d8859108e) (w 0x303c35086570cb6 0x12ec1d0877f135e 0x2d9c3b9898509b2 0x11e437186e50a5e)) (q (w 0x21445a68b5d0206 0x12542bf884b17de 0x191c22f8b1510ba 0x7fc3de818d10be) (w 0x214c0f8880102b2 0x259c5f581f90fc2 0x2134430885716d6 0x2d3a1d0c8551652))) (q (q (w 0x1f843cc884902ae 0x7e410083711002 0x1a7427b87bd03e2 0x13b458a8b9907f2) (w 0x161c33f84f309c6 0xe8442788610a6e 0x2e6224ac85f10aa 0x29ec27184ed0852)) (q (w 0xfb458a885f0eff 0x218429b867f092a 0xe8442b884d10aa 0x14dc58a8c08892b) (w 0x13cc53d84e309da 0x2134430867f10aa 0x125624a83a110ae 0x217a3f0c45b14f5)))) (q (q (q (w 0x1a8433b4495892a 0x160c29b8860908f 0x12541d0884990aa 0x40c1df89529097) (w 0x17c24a9c801109e 0x61c38d860500c2 0xdc424385cf0d5a 0x2e642938521183e)) (q (w 0x119c1d784290d3a 0x7c40fc867f07de 0x2e7429b85850402 0xe84430884b0cee) (w 0x2142425c855092a 0x195c32c885912a6 0x1ef43cc80831096 0x7c40ff82011002))) (q (q (w 0x14dc2c281db109e 0x215424a83a110c2 0x19fc609484b90be 0x63422f853310c2) (w 0x213442a884908b6 0x1254425885f10ae 0x2da43cc43a18742 0xe2c60f8aef05a2)) (q (w 0x1d1c3758861071e 0x21740818479096e 0x13cc27b8b150f7a 0x156c428857709aa) (w 0xe8442a855f1002 0x156442a449590be 0x12561d0849510a6 0x2f3442c85cf1685))))) (q (q (q (q (w 0xffc041885b12a6 0x318c3de879907f2 0x1a940ed81ff0402 0x218424a86ab0d52) (w 0x156c428855d109e 0x1564429855f1002 0x307a3ccc3a110aa 0x1e641c7838b04c2)) (q (w 0x1254354867710c2 0x307c1c547998742 0x15cc4b686770ba2 0x213443088550f32) (w 0x12541d086a910ae 0xe2c2578bde8743 0xe8442f44958cea 0x1e6602b80728743))) (q (q (w 0x19cc3dec4ab0ca1 0x17ec34186ac9003 0x212e32e86ac9093 0x141a427c6830bf2) (w 0x196c33b485382be 0x216631085f090af 0x216e01780dd0419 0x83a42fc2650551)) (q (w 0x16542f9486180c2 0x26be16682c292a7 0xf4c26884a11241 0xa141af4a6794f2) (w 0x151c2a183b494f3 0x44006882295df 0x150434e4b2990e2 0x5de0bb835c9687)))) (q (q (q (w 0x2d3601582b51789 0x18aa594c0071651 0x1f8a5aec4ab0942 0x9441624b678f16) (w 0xc4c34d4b6b818a 0xb0c51782c4973b 0x149c0708520978b 0x27b608189ec97d7)) (q (w 0x2fbe1f3803113cd 0x107a564c4a11591 0x5e44114c098852 0x21c45944c1f82fa) (w 0x318e23085869653 0xd6a560c2cf1581 0xdec1c54c6985f2 0x31be2df825098db))) (q (q (w 0x31c6350829b0d39 0x132601884c90255 0x18b2639c25d04a1 0xe3a63ac2f10c82) (w 0x90415f4c7983da 0xdb41b58b2898f7 0xd7406f835898fb 0x32060ac81ba98ff)) (q (w 0x2f9633b8be50ce9 0x1342641c31705fd 0x2c9242dc4cb10b6 0x5ec0ec4b258d1a) (w 0x31042684c858232 0x322606d8210990f 0x14a429384a317f1 0x322e34486ac97f3)))))) (q (q (q (q (q (w 0x18d4315831705f5 0x30266048456991b 0x2f042684a839506 0xf9c1ed4bc188ae) (w 0x324626984cd191f 0x2e4a649c4850c69 0x9241994c9584fe 0x83c10682c4992f)) (q (w 0x18d433d8a369933 0x172c12e824c946f 0x9bc4744c9b8b82 0x327e17188ea993b) (w 0x282a64ecc9d110d 0x271c1a14a0b8bfe 0x2e4e3468b92938f 0x172a650ca310681))) (q (q (w 0xf945fc4ca387a2 0x326a5fcc45908aa 0x104c2f94ca587a2 0x87c1808330994f) (w 0x1ab2654c333049e 0x19f43564cab8cf6 0x8dc1178a1a995b 0x32be171860e845f)) (q (w 0x23da658c5fb17d9 0x17ec6454cb39402 0x11b6216846c9917 0x32b265ac7730c1d) (w 0xb8c1914cb78bf6 0x167c60288f08647 0x2f040244cb98b3a 0x286a024c3d114da)))) (q (q (q (w 0xfa42684bc1872e 0x1a545ef4cbb87e6 0x177c5068610997b 0x323a506c7670ee6) (w 0x323e26984cd005a 0x32fe344840f0be1 0x1a62650cca10559 0x172a660c35b0ee2)) (q (w 0x762661c02b005a 0x2532662c17b01ba 0x149a663c11d022e 0x332659284910946) (w 0x332e001800b0255 0xa9c1a0822b18b1 0x322262cc7050d82 0x3336199832f023a))) (q (q (w 0x2db2667c23511cd 0xf9c4f34cd184c2 0x1ac0368a1a99a7 0x17c41a482fa99ab) (w 0x2b8434c842b0626 0xed41f9867299af 0x18ac0718cd7073a 0x19545ae863d0c5a)) (q (w 0x33661b8869899af 0x38c66b822705f6 0x18f432a862d0c56 0x335e32a863d0cea) (w 0x22043ce8b3d1009 0x33762e585d499b7 0x337e042808b0f29 0x337c40580810f41))))) (q (q (q (q (w 0xd61eb803499c3 0x9841ebc3490711 0xfcc2ea821f05f6 0x1954316862b01c6) (w 0x3396667886e99c7 0x2ccc673c4e311dd 0xfcc1da8cd7197e 0x1954315839d16ba)) (q (w 0x42425b4cbf8b3e 0x32fe6718cbe99d3 0x156420785350a4d 0x195465f867299c7) (w 0x202c0ab87e8997f 0x14745c14ceb9102 0x18ac42784bd1666 0x147665f865516ba))) (q (q (w 0x17aa65fc109158d 0x147433a4ced84fa 0x2454448451d8caa 0x33be3e08863110e) (w 0x1c8a5a8c68116a1 0x33c647a800d000e 0x33ce16482c7000d 0x33d616482c71069)) (q (w 0x222400680071049 0x43404d81d6904b 0x33e6413843899ef 0x1c107820d057d) (w 0x2d8267dc229001a 0x2d8616082bf00b6 0x21ea412c0111049 0x5f41ae4cfd8d3a)))) (q (q (q (w 0x340663f8b6099ff 0xd7267dc01119f5 0x128c2494d019a02 0x3437d45158a2a) (w 0x204c0088813000e 0x25404d821a9a07 0x341e5c583d89a0b 0x170a684c5950b95)) (q (w 0xedc2e54d0b8b2a 0x343e1bb8bd89a1b 0x1a623bac7750c9d 0x9e42f54d118d46) (w 0x149a689c67d0bfa 0x1dd43264d158d1a 0x5f40bc88328c9b 0x1dbc3164775910e))) (q (q (w 0xe466a4d178d46 0x346e01b8cd49a33 0x10e268ec3ff086d 0x197c6554d1f87fe) (w 0x348601b8a1a9957 0x151c2c3842f0365 0x348e2448c908367 0x29c65388033190d)) (q (w 0x10762948ab50839 0x321e08f809b03b1 0x34962fe868b0bd5 0x762693c5f90b91) (w 0x31a2694cc89014e 0x2a3c2ab4c698d0e 0x1a2c1454d2b8b0a 0x34be31e86989a5b))))))))) (q (q (q (q (q (q (q (q (w 0x51a698c58f10e5 0x43401e814d143e 0x4361b5838a807b 0x349250fc2c90451) (w 0x17f44914d258502 0x34ce14085f29247 0x34d61d483ab0aad 0x19742cb4d37953e)) (q (w 0x31fc319862f0502 0x4c634868701c2 0x133457c81248b2f 0x1a1c2cd85c28c67) (w 0xed2634c6a10d16 0xb0a69cc46308ca 0x1aac69dc029005e 0x1aa4199832f1912))) (q (q (w 0x25b429d85509a7b 0x34fe257854b085a 0x17bc2f686830e35 0x19d41f98b1a8bdb) (w 0x2c6c33b4d418ce6 0x350432884ab0756 0x11a41d4846a9a87 0xb0c02e828c88d3)) (q (w 0x3516310871a88d7 0xfe0fd803f0291 0xe220a4c37902ed 0x34fc34e417786e2) (w 0x18c0c343798d32 0x25961de89649a7f 0x192434b86a10ce5 0x35261ff880e9a8f)))) (q (q (q (w 0x32226a5c3ff0a11 0xcbc1998099013e 0x353635186a10586 0x2c826a7c4a50319) (w 0x141ed4b218ab6 0x170a1edc49316fe 0x25541554d518b9e 0x340c49e89cc9aa7)) (q (w 0x335c31682ed1616 0x19742fc86830c7a 0x24f640d881d0b2a 0x1ab26aac41308a9) (w 0x2fac37d4d578bfe 0x63404c809f0a66 0x204c4048aaf08b2 0x204e20986890aba))) (q (q (w 0x114622886ab08a5 0x1752229c67b1395 0x7c42c449cb8bfe 0x314623c8c50955f) (w 0xe3a6acc3ef0bad 0x38c1804d5b8592 0x357e18b86231abb 0x119a6b0c3ef0ba9)) (q (w 0x8326b1c3ab075e 0x241a6b2c17b02fe 0xc5c1974d6787fe 0x253639c894c9ad3) (w 0x35ae26583e915fd 0xb1c6b6c3810711 0x35c602e82be9adf 0xccc19780db0601))))) (q (q (q (q (w 0x32b62fe8cac9ae7 0x24ea6bac3f1008d 0x35c4161493b8506 0x1476341851c9ae3) (w 0x1a846b9834d065d 0x311c62186109aef 0x9741614c4388f2 0x5e44a64d7984c2)) (q (w 0x24d6090893502fa 0x25361d4841f1221 0x324a6bdc6550c69 0x7745fa4c938cbe) (w 0x132c1f4867697eb 0x19ec6974d7d8cb2 0x360633b88ec9aff 0x9fc6444d8389aa))) (q (q (w 0x212a6c2c35b06ba 0x1be43984d878c02 0x1cc629c89428df3 0xb4a6c4ca770b11) (w 0xe7c2cd4d8b9a72 0x1d6e2ce875a8b37 0x1dba2ccc59d0b31 0x12fc564476f873e)) (q (w 0x32f62578cbc9593 0x2c6a28ac0e10a29 0x1a0c5c14b1b8b3e 0x25ce2b089729707) (w 0x2f3a602c6631809 0x1a2c5d14bcf8cb6 0x2f563408bd49747 0x331a1e4c6570791)))) (q (q (q (w 0x159c5364cc78242 0x36360fd8ae894db 0x338a637c03318dd 0xe6c6154ce38d12) (w 0x114e32a84529857 0x324a61fc39d187d 0x1a043564c938d0a 0x2cd62b38b349b1f)) (q (w 0x30ba5cbc68b172d 0x1a245e84c2f8cce 0x364633e8bd297a3 0x20d2642c5691909) (w 0x1a1c63a48358022 0x33162b28cc498eb 0x322a66bc67b19ad 0x180463d4c8b8ac6))) (q (q (w 0x364e32d867498f7 0x31a20a4c6810291 0x1a9c68b4c698d46 0x328e2ff8ca29a2f) (w 0x30025d2c3ed1749 0x159c60d4c018cc2 0x2f3633e8bcc9837 0x316a5a5c1dd1695)) (q (w 0x82c5e04c5b8ace 0x24ee2fe893a9783 0x1e326bec4e71af9 0x24089478d875e) (w 0x2b164bd8ac48227 0x2c82329c9f70ca5 0x159c5244b218cb2 0x1cbe1c9872e9493)))))) (q (q (q (q (q (w 0x2daa5ebc68917ad 0x159c0244b6b8c06 0x32962ff8ca48093 0xf26a0ca011a81) (w 0x89c3cb403d843e 0x2c5e2ae8b168f2f 0x2e02450c3a91141 0x195c33b4b818d06)) (q (w 0x2a0e2b58a829b2b 0x2fe2533c00914cd 0x19f46604bf98ac6 0x8be102822e9983) (w 0x1dfa5d6c97b1759 0x13b462a477f921e 0x4d609a813698ab 0x2a605480030155))) (q (q (w 0x2ae09480050259 0x17a42f580650835 0x4b63318b348253 0x31d209bc2291069) (w 0x1a045c648358caa 0x2e363318ca2966b 0x165a62dc4e718b5 0x15743c6459785f2)) (q (w 0x29262ff8a488f1b 0x2f5a5dcc6651771 0x17fc0244bd78a7a 0x31d60058c948093) (w 0xf264ac6631949 0x15a449a403d800a 0x22862b188a0926b 0x2a0a5c0c5f91701)))) (q (q (q (w 0x159c5334a838142 0x15d62ba877e94cf 0x1c6a3bfc55918a9 0x107a2ddc5bb0c4a) (w 0x2092312c0630a32 0xa45bc48259112 0xc002818696f3 0x2646300899098ab)) (q (w 0x2d24efc55f13bd 0x16a2651c0b71a32 0xc5a34ca58b1e 0x34662098bf8968f) (w 0x365e01985b718e5 0x16aa6ccca7b1b25 0xec40944d9b877e 0x367e06f83009b3b))) (q (q (w 0x36861808005049d 0x368e46283bf1201 0x369632d82491a81 0x76419883171b3d) (w 0x369e03286b09b3f 0x36a632d8da50665 0x166a6d5c06116c1 0x2e2c2eb45e58bca)) (q (w 0x157c53045d78b86 0x36b61df874094c3 0x36be40882010f29 0x31326d8cc2b0b0d) (w 0x7526d9c1171736 0x119c2c14db582da 0x36de1d583af0946 0x17ac2f48065050d))))) (q (q (q (q (w 0x19414b82869b73 0x2da6ddc9cd1706 0x794576407f80fe 0x36fe0f28c6c9b7b) (w 0xf0c6e0c3bd08e1 0x37162098bc49b87 0x1bea6e3c31b0ce5 0x28aa6e4c09f0132)) (q (w 0xcc2515c603013e 0x372e32d8673062e 0x1a7a64bc665192d 0x37361be838b0afe) (w 0x33cc00680111931 0x326616382c90452 0x33cc00680110e41 0x1ca26e7c2c9058e))) (q (q (w 0x23dc003800d0022 0x341e68385ca9ba3 0x23225cdc1171735 0x374e47588d7188e) (w 0x13ea6eac3ff0a15 0xffc2ef4dd79412 0x2e1633d8b849bb3 0x6de0db83ff1765)) (q (w 0x33ea5d9c5590a4d 0xd6a6edc36d06d6 0x2c06c83571a5a 0x27fc41b835a9a5b) (w 0x2d426eec36b0446 0x4544be4ddf8a6e 0x378e34383589bc3 0x2fb23b5c76b0bbd)))) (q (q (q (w 0xe2a6f2c6670ac2 0x9645d74de78402 0x441094c019802 0x37a62ce8007001a) (w 0x8326f5c2e9026d 0x8a40068ded8022 0x37c61638bfe9bdf 0xe226f9c4a50ca1)) (q (w 0x37d61b589ff055e 0x6226fbc2c90711 0x18e63f835d00c6 0x30b26fcc4af17c9) (w 0x113a616c5d507de 0x2742603cc070732 0xe6c5424dfb8c06 0x158c2944dfd873e))) (q (q (w 0x3a40758cd49bff 0x2be2700c19d0336 0x252a701c65f090a 0x54c35b4e058c02) (w 0x138c4f1415582aa 0x382626b872a9c0f 0x37aa705c6610c5d 0xdd61af835d06ea)) (q (w 0x2f6e2f78bdb0be1 0xb446f54e0d87f2 0xbd46f14e0f859e 0x2ebc01783309c23) (w 0x37ac1984e1385ea 0x1a6270ac02f0486 0x13140934e178d02 0x386e3268e169c33))))))) (q (q (q (q (q (q (w 0x134c4e183e714e5 0x1a0470d4a73899a 0x387e28c80629c3b 0x388632384a90ce9) (w 0x388e01580290665 0x38961f783ed0ced 0x138c713c4f7024d 0xbd417486509c53)) (q (w 0x38b612382c49c57 0xd5c35080d90661 0x17ca717c2f306b2 0x11e43b14e318bfa) (w 0x38ce1fc85288ec7 0xcba71ac11b12f9 0x9146f54e378492 0x38e633283310666))) (q (q (w 0xccc0a184c3024d 0x37ac130825910ae 0x196c1ad83890716 0x38f640088569c77) (w 0x2d8271fc3711039 0xefc4054b618306 0x197c2b086ac9c83 0x197c2b386ac9c87)) (q (w 0x24f649e88169c8b 0x173c56887bd0ced 0x97c4f84e478cae 0x39260ff838f0b0a) (w 0x19e2725c1ff071d 0x2742726ccbd0afa 0xb8c19249d18bfe 0x1a041b9835a9c9f)))) (q (q (q (w 0x3400887ba86e7 0x1eee3e780070f9e 0x1d52728c67f0d35 0x23cc008800d000e) (w 0x44003820e9ca7 0x3400387409cab 0x21a272bc8bb0022 0xcba72cc8bd046a)) (q (w 0x44410142eb85d6 0x1fb272dcccd0666 0x6ec4958e5d82ae 0x1d8e2c787629cbf) (w 0x1b92730c68106b1 0x39963068e63941e 0x19ca733c1570fe9 0x235a734c6550c7a))) (q (q (w 0x3972735c8b907fe 0xffc55d4e5d82ca 0x39861b88e609cdb 0x2302737c3711c2d) (w 0x4043e44e71810a 0x9bc43a4e738212 0x1c4194e7590c6 0xb0273bc00d0022)) (q (w 0x39e6001802b051a 0x39ee0af81650fb5 0x220a73ec1590fc9 0x39fe3e088050206) (w 0x39cc3df810310d5 0x3a0e0f087a69d03 0x3a1615489271255 0x39da743c00d0029))))) (q (q (q (q (w 0x1c3904e7791ca 0x3a26478800d0022 0x33c2745c37d0715 0x8d44fc4cf18022) (w 0x404747c0811d1b 0x1f043ce888b100a 0xaa44aa84389d23 0xb9c23f86b292ab)) (q (w 0x205a749c0e901f2 0x3a5613787ad0102 0x23fa742c0811d09 0x149274bc879046a) (w 0x15842428ab514e6 0xfa41f989729d33 0xf941f689729d37 0x84420a8d6a9d3b))) (q (q (w 0x25cc31785b101b6 0x30ac25784df1c06 0x3a645358e9b076a 0x149455a8a5f0cbe) (w 0x16c624285610d0a 0xcba535c109064d 0x55c5fa4e038cc2 0x3a7e0f6838c9d33)) (q (w 0x38425c2c2f11709 0xc3c10a4ea184fa 0x1aa471b4ea384aa 0x3a9e04588b89d4b) (w 0xe2a754c08b13f1 0x1c0442f4eab83b6 0x204408488c890bf 0x32ba756c5650ac2)))) (q (q (q (w 0x167c3384caf88f2 0x8d447d4eaf8b42 0x3ac6155892d10ea 0xe7c1ce83a70ca5) (w 0x2f5c2fe8bc28ca7 0x382a5e1c5e90be2 0x36c2664bd785ea 0x3ace167838c9c17)) (q (w 0x274275ac3bf0875 0x110422b4eb78cba 0x63404e83cb08a2 0x314c28443cb8abe) (w 0x17ec2b18d548883 0x355611f82c298a7 0x59475cc0810375 0x157c0f881d49d77))) (q (q (w 0x3a161378e849d7b 0x2c7275fc0811019 0x2445054ec187f2 0x282e071862a8123) (w 0xf12761ccc31a0d 0x58c35743c58e5a 0x1cb627b867482c7 0x1faa6a8c2411aa1)) (q (w 0x11842c44ec582ae 0x14ac2c54ec78aba 0x27942474ec989aa 0x8ac19449e58c6a) (w 0x3b361bf882c9d97 0x1fac29c81f91285 0x2264465815102ae 0x3b3e1bd8ace8a73)))))) (q (q (q (q (q (w 0x3b46120846b18f5 0xaf2769c1f9071d 0xdec7664ed58456 0x3b5e0fc838a9d9b) (w 0xd1476cc95f037d 0x59429c88c69db7 0x3b7669c85888a73 0x2b5276fc4d50b15)) (q (w 0x6342c14ee18e96 0x3b9624c863a9dc7 0x1ab2773c5590a49 0x19ec32a863d1a2e) (w 0x161c2778d389dd3 0xa45534eeb8b0a 0x74c0ea867f0a4a 0x1a6a553c151154a))) (q (q (w 0x2962776c67b0c7a 0x19ec33f88d1154a 0x244423684549ddf 0x3bc63608a5888db) (w 0x1a7a779c1e9071d 0xb1c416837d0c92 0x1dbc5054ef58592 0x18f477486ad05f6)) (q (w 0x3bbc52c88d11446 0x234c43588831132 0x282e46a837d06c2 0x282c38c86bf1d31) (w 0x3b4c3f5815710d6 0x20344648e4b0f92 0x220c46a88d31dea 0x3ba64ae8a589417)))) (q (q (q (w 0x3a6455686e311a2 0xe3c3e48a0b0aee 0x55c43583611c96 0x232476987eb101a) (w 0x220c46a88d31dea 0x23544698ef50712 0x3b4e1c0882c9417 0x282c777c1f1071d)) (q (w 0x234c46a8ef51192 0x3bd62e886789417 0xdf41c08695105a 0x232c44c896d09e6) (w 0x8e41fd88b49def 0x28a423b847f185a 0x234435386571442 0x2ab433a86790ae6))) (q (q (w 0xf7c41586490716 0x232c44c896d09e6 0xfe477b8537118e 0x11dc6b7882c88ef) (w 0x1b943c7895710a6 0x77474c8abb0dc6 0x37dc57e87c91d02 0x14dc3f588c71dee)) (q (w 0x220c40688c90a92 0x14ac46988d510d6 0x7c41c544779416 0x11dc4648ef71453) (w 0x11de46a88d31416 0x233a4a9c68312a5 0x5840b148cf84de 0x58e76c834682c3))))) (q (q (q (q (w 0x9b4119822d05c1 0x29ec7634a0b84ce 0x15742fd820108ba 0x22c04088b50f46) (w 0x117644c88cb00f2 0x29ea76cca7b0b11 0x3be62c385890a8e 0xca40a880f714c1)) (q (w 0x1bfc4ae895714b2 0x184277dc2e30dfa 0x1644772c60d1dca 0x1b0c35c86ef0f06) (w 0x3bfe2ca8cd69dfb 0x2032769c37d1da5 0x8046314f019d02 0x59433f88c698c7))) (q (q (w 0x14dc55245398a72 0x1e41554aa5954e 0x2a92553c1511d7a 0x3bec5534aa58abe) (w 0x250a553c86b138e 0x2cc277dc5490cfe 0x3c0e31e8aad09e6 0x232446a88991196)) (q (w 0x8d477e4f0591a6 0x77c69c87a29e0f 0x162c0dd86a9181e 0x3bdc04587eb0b0a) (w 0x7fc57e88b50706 0x226446584f715ee 0x1fac0ed8aec9e13 0x1f247408bf50372)))) (q (q (q (w 0x296438c86bf1e12 0x3c26406853910d6 0x6fc1a3845d119d 0x1c2c38386bf12ba) (w 0x1c044968efc88bb 0x1b9c04083650ee6 0x6e43d187eb0dc6 0x20ac0ed820103f2)) (q (w 0xc3419c82350716 0x3a0422e8e4f0652 0x3c241b08afd0f92 0x21ac171880d0a72) (w 0x2bf477b858488bb 0x19fc5cc453989ee 0x10e428088c6919f 0x78c700860f0aea))) (q (q (w 0x254436e8a0f010a 0x22d43d186370d22 0x2b4438b87190e2a 0x173c52c87e105a2) (w 0x1fac5528585071e 0x225c1c18ef71da6 0x232c63282e31056 0x157c29c87c91132)) (q (w 0x2344435845d03e2 0x349c2cd85c68aeb 0x23342ba838a9e13 0x2a9c11a8233045a) (w 0x21ac22e81f105c6 0xd841c5457591a2 0x234422e81f10aea 0x24b40368f068aeb)))))))) (q (q (q (q (q (q (q (w 0x78c04280b50556 0x1b243808a0f116a 0x1c5c38a87e10f46 0x3b4c52c858505a2) (w 0x1fac55283611dee 0xce41c78dbd0716 0x14e43e48575066e 0x11740f8855f18ca)) (q (w 0x234c78288d105c6 0x220c44c882b1196 0x235423b885110d6 0x249c154445d9192) (w 0x14e632d8b0c88ef 0xd022bac2970bdd 0x34ec644486b84de 0x92464b832f1ae2))) (q (q (w 0x350418b8d429197 0x2a9e6b88d3c954b 0x300a586c58f0c21 0x300e5568e6907e6) (w 0x19242ea83f30ce9 0x215a69ec65b179e 0x177a77bc5cd09f2 0x22c4954f058ece)) (q (w 0x3c2e01d80b69e0f 0x35ca37bc67b0ded 0x8ac6b94f0d847a 0x29ec2c24f0f8556) (w 0x118e2c384631e23 0x3194231846512d9 0x3bae0fe8eea9e27 0x9bc4968a310689)))) (q (q (q (w 0x600086c49e2b 0xe2c1c782d11da5 0x3c5e04282a88d8b 0x17225cac27f1729) (w 0x249c1564f19876e 0x27c1614f1b837a 0xe441ca84ba9e3b 0x33842b187a49e3f)) (q (w 0x158c45f4f218102 0xa043d688dd0106 0x2c12790cf210742 0x3124c5c1091316) (w 0x174433b4f238132 0x311433a4f25876a 0x3c9e04f82c4988b 0x1a941ae83870581))) (q (q (w 0x3cae31085c29e53 0x3c840a88f290741 0x308c582807919c2 0xa5c54c4f2183b6) (w 0x1b8a794c6a517fe 0x32d66408479196a 0x17224dfc6a5137d 0x67c1ad4f2d8b9e)) (q (w 0x38aa797c6a50352 0x32f433a4f31895e 0x12a41f984fa9e67 0x1eda79ac6750ce6) (w 0x3cde2598e81020e 0x40c79cc08b0379 0xb2c11e82c29e77 0x2cee3548b3a8597))))) (q (q (q (q (w 0x3956114800d1ca9 0x317279ec5a11c2d 0x1a9434e4f3f8d52 0x3d0e3548eae9e83) (w 0x1d645e4840b0bd9 0x39a459985cf073e 0x159c35586a50c7a 0x1aa450084f10ac6)) (q (w 0x44006818889e3 0x2a141cd8c0a9e8b 0x3d1e4c38c469817 0x33c27a4c259176d) (w 0xddc5d04cf191ea 0x13e429d4ba18d4a 0x17ba27ccbd51e7e 0x3d2e35586a50832))) (q (q (w 0x347a6c20d065d 0x15444c04f4f800e 0x3d4635283b10766 0x6227a9c6210be5) (w 0x39541af4f5580b6 0x3b846404f57826e 0x39547a2835e9dc3 0x354c75a4f598d4a)) (q (w 0x28c41a14d53846a 0x9146b94a318556 0x231c084886c9eb7 0xe7c1cc85c0918f) (w 0xddc13d835c9ebb 0x140c44f5f8d4a 0x12b44cd4f618006 0xdca7b1c14d028e)))) (q (q (q (w 0x3d621b9c00d1bd6 0x60c3a04f59826e 0x447434183830a 0x9c7b14e87800e) (w 0x1aa40888b3b0666 0x174409b8b02804f 0x30443548a011dee 0x2f2479f88570cea)) (q (w 0x35ca77bc6a91402 0x215c7b1caad04ba 0x4dc7a74f658d52 0x8447a64f4f8d52) (w 0x28e651c89049e9b 0x326e00483991935 0xd644df8b3b041d 0x285c1944f678d4a))) (q (q (w 0x183c5258506942f 0x19d2525c6a508f2 0x1aa47614f699c56 0x1a942f54ec38d56) (w 0x1a945ec4f6b8d56 0x3dbe18b8e169edb 0x141a70dc6a51c36 0x1bf27b8c50916ae)) (q (w 0x8d46cd4f059e0a 0x3c00987209b37 0x39546f48f6a9ee7 0x3dde18d86749eeb) (w 0x3400380110e4d 0xb8c23c86109ef3 0x17ac14c8db89ef7 0xa9a7bec6ab0d4a)))))) (q (q (q (q (q (w 0x39ac137858f1e0a 0x3dfe2e883b49e0b 0xd6a792cc0f1e49 0x269c19e40e181c2) (w 0x269e3208672867b 0x1aac3548bc71b29 0x34361158d0c978f 0x1a72239c4730e49)) (q (w 0x17a47be87258a1a 0x12e26cac6ab0d4a 0xd1a6e0c4b71b82 0x2c4a7c0c6111422) (w 0x1dac58e4b1384de 0x1aa45c3476b84de 0x3e0e14b8e54970f 0x3e164058eb51029))) (q (q (w 0x3db27c3c2351949 0x22c50b4f89852e 0x8d427f8f049f17 0x3e2c4084f0590de) (w 0x3c1446b85651d5a 0x8d445c826f05c6 0x27040dd4f0590de 0x27e43818ead0d7e)) (q (w 0x7a467088110556 0x2bcc1c581db03f6 0x8d4782888706e2 0x23a447588e710de) (w 0x140c3084f058742 0x3c144774f8b8bbe 0x3e361b8838a9e0b 0x232404585691021)))) (q (q (q (w 0x1d4428584790872 0xd1c38b871912a2 0x3e3e13783ff02be 0x2044045815702c5) (w 0x3e3c46b85651d5a 0xb8c1378af50fde 0x221c47788eb1172 0x58e1d088e910de)) (q (w 0x3ab61ff81591691 0x2f1c7b685cf1f05 0x3ab446b856109f2 0x22e444f88e502ee) (w 0x23b41b88af30fde 0x7ec0f487a71022 0x23a42cd8f8d03b6 0x58e782816311de))) (q (q (w 0x13e609b801113c9 0x223440b8ebb0f59 0xe041be8de8978f 0x2aa41d58bb09e0b) (w 0x98412c85c907b2 0xdf4782803d04be 0x1aac354838b071e 0x170a01ec1e90ad2)) (q (w 0x1aa41c7826104b2 0xdf46e84f8f8d56 0xdf434c4f918702 0x3e167c2880c9f27) (w 0x2792267c61f099d 0x24ac40e49e5826e 0x1c041544f959126 0x3e6623b81ba9f2f))))) (q (q (q (q (w 0x1fbc4088ce102ae 0x76c0f981fb03d2 0x39a44764f9b84de 0x3e6c1c782611f3b) (w 0x23b27cfc8e9110e 0x39dc1c08fa19afe 0x221c7cd8e8b1f3e 0xb3c73b4f9b91d2)) (q (w 0xe847cd88ee9f3f 0xdc47d04f9b82c6 0x23bc7cd81631f47 0x3d3c0ab87f082c7) (w 0xcc4087810b1a06 0x1aa41a2834105aa 0x43c1994f9b8452 0xa9c045822b1a06))) (q (q (w 0x3e6c38b87010552 0x395c729882504de 0xd847458af50d52 0x3d3a7cdc38b0702) (w 0xb4a7a7c2290022 0x20127d2c21f0446 0xcca7d3c8810116 0xe3c5b68fa984b2)) (q (w 0x3eae35481e9021e 0x38ea650c26f1941 0x44464481851ebe 0xe2c0f48f3d0d4a) (w 0x1aa450183711ece 0x38ec17a8e1c9c77 0xdc43548a031ece 0x383c0e887569c77)))) (q (q (q (w 0xe3c01383310696 0x7a40878fab0716 0x9e57986a91406 0x74637387011259) (w 0x20447afc1571671 0x76c0f981e90fde 0x2ba47cd88ee9ecf 0xd841a24f9b83f6)) (q (w 0x1fbc1c5895d02ae 0x24b457a8f670dfa 0x21440888ef03a2 0x9bc7cd87a71f56) (w 0x58c45c88e9110e 0x5dc4774f9b8742 0xb3c0868e769f5b 0x23ba7d7c1fb15d2))) (q (q (w 0x3ece1c58fb186e2 0x39dc794850f16a1 0x23bc71d833304b2 0x3e940ef8ead11ae) (w 0x20447d68faf0f4e 0x3e6c57980270fde 0x58c44f88b911d2 0x37a47be40278d52)) (q (w 0x2bd401e8f8e82c7 0x38ee77486e2807b 0xf44648d5311cd 0x1e9c042886f0ad2) (w 0xa6c1be8e7715d2 0xf645c838f0716 0x1c046938ccf0555 0x6ec59e86e7076e))))))) (q (q (q (q (q (q (w 0xf4408815703be 0x98412c87a7010a 0x221c73b87ef15d2 0x2bd41be88b910de) (w 0xe2c14d80270d52 0xf647783a1071e 0x17ba667cf051ef9 0xaa4774c3f904ca)) (q (w 0x55c37387011692 0x1fbc3d388111ece 0x7a467088b9110e 0xf40ed81f303f6) (w 0xe8401386ab0d4a 0x1a946f48db8807b 0x10ac51f4f9b8d56 0x37a46ce4faf8d32))) (q (q (w 0x7a42b2810d1eea 0x3d627bac6ab0d4a 0x37a435586a51b3a 0x3dac6ce8e549f6b) (w 0x36766f486ab0d4a 0x3dd47b5c36d0715 0xdb473b4f7583d2 0x147c0314fb786d6)) (q (w 0xb4c5d1827d0aea 0x3edc1c5838903f6 0x1aac3528af31eea 0x3eca7dbc03d004e) (w 0xf27d9c03d03d2 0x251c4764fb99f62 0x3ef6354856d1f77 0x143c28f8f530d35)))) (q (q (q (w 0x1a9459a8f6d06b2 0x217c373450f8d56 0x23244778f210a1e 0x13fc2b0886f1022) (w 0xe2c1c482611f7a 0x3ecc6c68ce11f72 0xe8401e8fb7043e 0xf601385d90d56)) (q (w 0xcc414d831302c5 0x7a4087838f0716 0x77c3f7410f8d52 0x217e7828d948a1f) (w 0x55c1558927037d 0x20443f789278116 0xcc407b88b9110e 0x3b3c4f583130456))) (q (q (w 0xf408786a902c6 0x58e14d83a1004e 0xcbc59d810b0419 0x32226cac6a90662) (w 0x396e35483331cb6 0x43c2b6885f11dd 0x2d2242fc027007a 0x22e440887a71382)) (q (w 0xc4c7cd8a0707f2 0x7ec42f85611bc2 0x58c1c781db03e6 0xf408786ab0d4a) (w 0x3ebc34e4163804e 0x1a9447782d30aea 0x7ec56780270d56 0x217e0b183890716))))) (q (q (q (q (w 0x1e9a503cec51105 0x1afc45c88871ece 0x396c11582ab0e06 0x15d47a5839b1b2a) (w 0x338442f82d3052e 0xe2c567838903f6 0x1a941d0810f02c6 0x43e01e80270d56)) (q (w 0x2c3c2f583491605 0x3ed41d6859f1bca 0xdb47a78de90452 0x1aac35486a506d6) (w 0x9f4031857482c7 0x15b46f082e91f6a 0x1bea42fc6ab0d4a 0x8ac0c186bd1d52))) (q (q (w 0x2cec1ad89bf01ee 0x1aa43528331065e 0x37ac79e88ee8307 0x2e8c28f85748d7b) (w 0x76c42f81830d7a 0x3dd40b1838b0712 0x1a940878a0315e6 0xf401386ab0d52)) (q (w 0x58e6c68faa821f 0x454199825d1f75 0x43c0b186a90ada 0xe0c4774183807a) (w 0x1aac35285ee8a3f 0xe6c20c82168d7b 0x1cec0de8f8490bf 0x99415687030d7e)))) (q (q (q (w 0x8ac122885f0d7a 0xcc419780f70216 0x76c2b086a915e2 0xb544ae83428d7b) (w 0x3d9c0ab86bd0dc6 0x221c40887a70fde 0x3634670838f1172 0xe840c1851f06c2)) (q (w 0x43c013803d02c6 0x9647ce8d728307 0x147c1c2818304c2 0x43c354821d043e) (w 0x50c6c04183807a 0xe2413082590666 0x43c35481830716 0xd242f54183807a))) (q (q (w 0xbd412c871b0712 0x4546f08333170e 0x147e35586a90d4a 0x37f410b82851e95) (w 0x280c28f856d0d56 0x58c0c186a915e2 0x9e013803d021e 0x237201ec58f1f01)) (q (w 0xdf473b410f978e 0x60e477838102c7 0xe347458f9f0f4d 0x2c4a28fc1db03be) (w 0x23b44ae8d7f193e 0x1fbc28f8c370dc6 0x221c40888d715ea 0xe842b588e910de)))))) (q (q (q (q (q (w 0x9c2b185671192 0x333c0c1c8ef0306 0x1a642058a3e8d7b 0x7ec16985750d3a) (w 0x1aac352838b0712 0x9c35e8af50ac6 0x3e220c1c8ef0306 0xe240fd82d31f4a)) (q (w 0x23b41b88d7f0716 0xdb475941838306 0x60e0c188ee8817 0x2f8426a84f11ba5) (w 0x23b4278c5630ace 0xaa411a826511ce 0x1b944c2810913f2 0x204458286e70e02))) (q (q (w 0x2042b388c90ad6 0x1e9c4e087ef03be 0x158c57a886f1022 0x36341d080270ad6) (w 0x3d3a0c1c8ef0306 0x23aa35ec38106fa 0xcbc16a8a4b1f42 0x1dcc38082ab0456)) (q (w 0x320437186e70f1e 0x147c0fd87a70102 0x3d4435486bd0716 0x2bd43f789c111ae) (w 0x1af613081768a3f 0x370426a86771eca 0x13c402588e7046e 0xcbc07b810b0422)))) (q (q (q (w 0x108c11582650666 0x23b477b82ab0552 0x1b9437389850e02 0x1e9c04081df1902) (w 0x87c10e8af11b1a 0x232446b87ef0a3e 0x20c444f88551022 0x158c2b386a915ea)) (q (w 0x23bc0c180270ad6 0x446f489e4804f 0x34003882e8217 0x39a46b941838022) (w 0x13c635482450b9e 0x3a7a0c1c8d90305 0x3954730451f859e 0xe240e48fa890bf))) (q (q (w 0x3a1a4e0c6a90716 0xe0428f47a98f52 0x1f1c6758ab68a3f 0xb440fa838e93cb) (w 0x24f649e88149407 0x9641308baf1c79 0x22c6404a3f843e 0x22dc04287a49497)) (q (w 0x7147948e3895e3 0xbd46a14af58392 0x72457a83330662 0x87c3548a3f071e) (w 0x27ac6b94af58442 0x2e1e6598136961f 0x114a5e3c3831851 0xfcc4e54c29826e))))) (q (q (q (q (w 0x2d742e884fa993f 0x27b2667ce69155a 0x2045724d81877e 0x379647187b31b2b) (w 0x2fb271cc36d1d41 0x355a72dc6650bf2 0x16647ad4d578cca 0x333a743c21f0e36)) (q (w 0x14ac5704ccf8cf6 0x134c0198c909d3f 0x22c6754c918666 0x2b02750c1bd0372) (w 0x5943ce4ac183ea 0x6f40dc80810f4a 0x3bde6ab87589d8b 0x3c8608d81230425))) (q (q (w 0x241a6e5cdcb1c79 0x3d6a7a5c89304de 0x234a7a8c21f0cca 0x37727a9c6670cb6) (w 0xfcc5e54ddd85d2 0xba471e85d50756 0x12945bf4bcb9606 0x37b27adc3d1025a)) (q (w 0x37b60068229000e 0x18f45568ac90c55 0xe0434c4f758cf6 0x3e2631e8d409f0b) (w 0xcbc58182590711 0x3e7633e8bbe9f37 0x17fc536839b1241 0x19f45de492187a2)))) (q (q (q (w 0xe043268f84977b 0x384c1074f9f8cfa 0x178455c839d160e 0xd6c03086610c0a) (w 0xdc4708868105ea 0xccc12c8dea9573 0xdc479e81770662 0x3ea63448bbe9f43)) (q (w 0x2aa27d5c6a10d2d 0x22127d7c031098a 0x3ede3f28fb382b2 0x3e947dcc31b0711) (w 0x52c253899a9f77 0x129e08a8de1099a 0x196c5008d431ae5 0x3786019824e9337))) (q (q (w 0x36865818da11ae5 0x3ef656e8acd0fd9 0xde23f8c7f11ef1 0x50c7d04f799c4a) (w 0xdc41c5865b10ae 0x2c5cd8d289f7f 0x291c1434b9b8602 0x2340bf81d4850f)) (q (w 0x3d341258ccc811b 0x31360bd8c4c948f 0x33363d880851185 0x762738ce710f5d) (w 0x10ac3124fc1812e 0x37260508dc88c4b 0x2f5a7e1c65b065d 0x167c2d84bd78d0e)))))))))) (q (q (q (q (q (q (w 0x3a8e1028ea28b63 0x3cda4a9c5f912a5 0x19f47c24f37863e 0x12633180489f8b) (w 0x373a51dc5631475 0x12cc49a4dcf91e2 0x29563438a54926b 0x251a5fec68717f9)) (q (w 0x1a1472149478cb2 0x318e2ae8c629c87 0x3e7a793c6031e4d 0x15940464f9f8446) (w 0x22861d288a0811b 0x34b2541c6031505 0x87c7234d2d81b6 0x232e30088ca9c8f))) (q (q (w 0x2482553c6ab154d 0x17ec40949218ace 0x36de2508db69027 0x3ab2505c2091415) (w 0x159c7ad4ead83be 0x3dd632a8f749eb7 0xb827c4c6551f11 0x199c64842e18412)) (q (w 0x129e33384a69923 0x350a70fce1f06b9 0xeac1e54d439402 0x2f0e33f8bc28797) (w 0x3802552ca011549 0x17ec51d4e0183c6 0x384e3308e129477 0x277a52ac66114a9)))) (q (q (q (w 0x19545fe49df83e2 0x232e33288ca97fb 0x13c27b2c21f1ec9 0x198c7ad44f1843e) (w 0x3d9e0ff8f669eb7 0xf2a51fc65b147d 0xa5c54d43cb8006 0xebc5d54fc797fe)) (q (w 0x107620e84910946 0x24d25d5ccd1071d 0x199c0e1818114e2 0x4dc42f49358242) (w 0x29c63328bbc90bf 0xe22668c64709f5 0x3f2e1be8fc99f4a 0x3e827e6c2970515))) (q (q (w 0x35746484fcf8cce 0x388c39c4c9192fa 0x75c02d86671b66 0x1a626aec12103a6) (w 0x63c3118db38706 0x2de40158485066a 0x75c02d86670e72 0xcd633d812103a6)) (q (w 0x2cca39cce411029 0x1e1c6b14b798a6e 0x2ac44d0864f0b06 0x40c56e47878a6e) (w 0x3f464a88eb49c83 0x13f27e9c39d0c55 0x119c7eac589165e 0x17ec20d4fd79522))))) (q (q (q (q (w 0x1fea7eccbdb0bd6 0x16c0534fdb82be 0x1e940f087ca9fbb 0x7843c94fdf901e) (w 0x3f8e0ef8c809fc3 0x238c3fd8fe58102 0x1fda7f3c81d0f66 0x20643d788df1fca)) (q (w 0x2b7e56f87b69fcb 0x3fa640e81dd0ff5 0x3fae1b6836b19e1 0x3fb62c3891f1731) (w 0x16227f7c1dd15b9 0x7747f04ff195a6 0x8347e14fe195be 0x2e1c003800d0022))) (q (q (w 0x28041b58a3f0452 0x38f251fc29b0cb6 0x3fce32d821f04c2 0x3f7649f8fdd14c1) (w 0x3fd62c289a10d3d 0x2a442c48c571fa9 0x225e78f88969523 0x8e2c48a650045)) (q (w 0x2602532c5370b0d 0x19ec2d083b316f2 0x92430085d696f3 0x27d44654c578cca) (w 0x27b278fc2490c02 0x1f644628da30106 0x3f5646a881d0f66 0x143e3d3850f1021)))) (q (q (q (w 0x53e2c48d75029d 0x1f443f98e411029 0x2672466c8cd1116 0x3fa43ec499d86fe) (w 0x3fa60ee87ee9aeb 0x3b5a0dbc159036d 0x2d144294ff786f6 0x1c4638887490686)) (q (w 0xe223a4c21f1e19 0x63a786c37f058e 0xd0a59bc1d3166e 0x7743fb4ff992be) (w 0x3ab44714ffb8faa 0x1fec40e88c50f66 0x2e241da4ffd920e 0x129e27284a69713))) (q (q (w 0x1f943ce80811901 0x28c22c4fff910a 0x40061cc800f0736 0x24bc40b50038012) (w 0x2d4e5a98b02925f 0x1e52802c2d51625 0x3f8456f87db03c6 0x3f861be838895bf)) (q (w 0x202a235c46b057d 0x397440749e593ca 0x2b743f950079cf6 0x3ffc4025009902a) (w 0x402e29b85209fff 0x3fd62a483831fe9 0x1a72759c3811d65 0x38d2806c5490706)))))) (q (q (q (q (q (w 0x3646c24e3585e6 0xd62807c1270026 0x37ac808c32f055e 0xbcc1748cf4a027) (w 0x232e124832f1196 0x405617a86610661 0x1a041ae837706e5 0x405c13d8372a02f)) (q (w 0x104c2fd85e886e7 0x40663538332a02f 0x149280dc60308b1 0x19f4718501d8a7e) (w 0x209e4138d1ca03f 0x307268ec3bf1181 0x11e45864c1d80ca 0x12e468e88fc961b))) (q (q (w 0x2c1c31a4d1d988e 0x1a7a810c66105ee 0x408e18083170626 0x1a3400584191991) (w 0x2e7618b8b9ca04b 0x409e40b8d4b1015 0x11ca80ec67f2039 0x108c076447388fa)) (q (w 0x10262048a7aa053 0x36e2598c3a91661 0x215a815c59d044a 0x18fc57d502d8ba2) (w 0xbdc2448634a05f 0x296c34b50318cc2 0x2c0c28cc894b7 0x174c02283f6a067)))) (q (q (q (w 0x40d62708c1a808b 0x40de1cc839b089d 0x40e61ce83990995 0x102281dce2508cd) (w 0x138c5be44098736 0x28465088a58a07b 0x340a20ac4152065 0x9bc2ef503f8102)) (q (w 0x3c0679b8f00a083 0x203a821c4e32071 0x37e433a50459cf6 0x1ca604b87289bf3) (w 0x107a61ac1191869 0x18fc33a50478006 0xa3410e8c6ea093 0x50417d4a339466))) (q (q (w 0x31be2578afa8283 0x412e4ef812b127d 0x4136350865517b1 0x3232827c3e50995) (w 0x41461cf839d0026 0x2aba829c59d0bd1 0x209c6a550558d4a 0x415e4428881111a)) (q (w 0x241c4628d4b11c5 0x416e33d890ca0b3 0xf94338861b0995 0x4176352865f07de) (w 0x3abc82e902f0769 0x197c82a842d20b6 0x416e7ed88e2a0ab 0x19ec82ec2011ff9))))) (q (q (q (q (w 0x18ca82fd0550d06 0x209c82c506188de 0x241c46288e320b6 0x132c1db86830a56) (w 0x417c695865f0946 0x415a413c6a50cf6 0x201444287e502b2 0x128c26583b7104e)) (q (w 0x197c295905f1a56 0x1a1c341867b0d4a 0x5942834827a0aa 0x7dc5a487b2a0af) (w 0x20c3d9505f83b6 0x162469c843920c7 0x14243a7895120be 0x231447183ff02ca))) (q (q (w 0x14ac47c881d120e 0x150c341867b0d4a 0x19ec4499055104e 0x1d2c82b48278d0e) (w 0x3a0c4085055959a 0x197c61a4e838f9a 0x19ec41388ee986b 0x417e271890c904f)) (q (w 0x209e413867b11de 0x209a832c08512a9 0x352a413c67b1166 0x27dc5c450678e96) (w 0x11942c44b898cbe 0x41ae24482faa0d3 0x1622836c5fd0d59 0x6fc0ed80f71272)))) (q (q (w 0x2bbc7128588a0df 0x4014316507183f2 0x1dac3a9858d0d82 0x1dae0b283ff1a96) (w 0xe82802c65f0ce9 0x7e477c50738116 0x2a06540838ea0eb 0x156c32f8eaf20e1)) (w 0x20e3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9924645567924050935814),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,127242025229758921382625287),(17,4564091869069705184797558127599756),(19,123160269013145),(26,4665484109443757495728421985124487),(30,284758551601710761349782781978),(31,7969898747490334834833),(32,7822338328240803946633),(34,41210733358394200474602688936630419590),(36,8523422700980246069390),(49,619035913590084008211354206364),(63,10035384578061885308935),(70,986376289995858059),(72,8523395675534191108231),(84,927837191354318991),(85,963870386419859607),(98,932341341543014542),(104,127242468005662085500534803),(112,9224322399742794809491),(118,381130874001031268042510108437476523778058),(133,5071211540862902251870775701504168),(134,12550840480),(135,5801348568476083368658189708288032),(137,609135416291447883923727786119),(148,75566645434563581043130572),(150,1040450275608510671),(154,10035285495022195187726),(155,1026919683100868776),(160,837769598262837394),(164,1139531114798727325),(167,4564091871487261640088991546081414),(170,123615100178952994481725446),(176,117570471193471488694116358),(177,1139533863712030888),(187,16980074672),(193,981883686357368922),(197,981886983952629915),(198,8412728724089973891266),(208,1013410532143865992),(213,121508719665298),(217,68010268631032906560807060),(219,264946674384197307520698728462),(232,1292591920887226382),(262,873790146729820294),(263,873792345753075846),(264,873796743799586950),(265,124804368777350),(266,1819482839713120290),(267,873791246241448070),(268,873793445264703622),(269,873797843311214726),(276,107214464712872),(279,255035597287485055050755227658),(285,10847144907794660253702),(294,819750800968704134),(295,1035923583082487942),(296,1035927981128999046),(314,10994736874783114616842),(323,67102245961128243788775583),(324,1053944579064430763),(325,1053937981860438154),(326,1053944578930204810),(357,8781474434036165386382),(368,163425918870881067947998134278),(373,1107986125795147923),(381,837769598330101906),(382,1089973376620331187),(383,1089971177462849682),(384,1089973376486105234),(385,1089973376620322962),(401,11437499272096421175334),(410,5132051335686281238406016596697234),(414,2103163035775452594200),(441,76472970648196653763477643),(442,619038935314314707081465405594),(444,76473782489597777504911548),(464,1425454),(482,15053002578592818323462),(484,1121523315976560841),(485,4624946528544354304157672143052935),(491,102816351125675),(492,963883583378350214),(493,334878062862579861864869991053971234078920),(494,4827783005190447967763901791666370),(501,69521130730617819446427782),(509,225330477507074490447171829766),(515,12175328513094859710474),(516,75264044999738604926918859),(517,102815948341393),(522,619043167846117597221704130699),(525,981897982156300426),(526,41543283790825746581670934305632829578),(527,1053962173263995018),(528,1053962173398212746),(544,27808651491857247890653210),(546,609138740837456333801705316559),(552,936862535504150670),(553,1139547611231699122),(558,117660227911766),(561,616563056637872164008596078737),(564,123159329751184),(565,71939720181063231424790694),(566,589327166737089208143467118734),(568,225331384349017657608356577286),(569,2332692531074792741319984908681222),(571,157783073046542),(576,1139544311555875029),(582,1089990970954121427),(583,981902380739747986),(584,1089988771796639890),(585,1089990970819895442),(586,76171514222288909436125344),(595,68010268676066154055434393),(612,9113587888804125139090),(615,609140555000998546987260887190),(621,40878426381735123970458644473502564546),(622,9187505488733838868674),(623,9224480055968940138709),(628,6715326474797279764510),(632,76473745609628124609700009),(636,41543364942748895542491332816819028136),(647,1008893188419747873),(650,133055739748507),(654,9187577560622870315190),(655,139099832049809),(668,9224493566767821938869),(669,9335079443522806939842),(677,9335079443521531822237),(681,1135030266232520860),(682,71939277553793147855814795),(698,9224444022772263690413),(712,194620672491619),(713,194621209395299),(715,9003105586046356021395),(716,16577749175),(717,16242262243),(728,1094502817254269082),(733,135804921208999),(734,75566387121594256193806486),(745,136355080093864),(746,128108541313192),(747,74962477686174994006343846),(754,138004951490731),(758,1071985919367135402),(786,128657693171867),(793,4990022473165680938130737479221394),(806,9224489064268779978932),(807,1117027414004367540),(808,1135041812513849524),(809,9298285049412409254083),(855,14351864145614343323654),(856,589328980125787104889837568134),(857,126033542186047456325828627),(858,14942159955973048975366),(859,15089733908562725388294),(860,1842000837849972770),(861,529900602323420393603804086286),(862,139103858811049),(863,3514655),(864,3547451),(865,1747425245675192354),(866,1139528364207513686),(868,3481873),(869,3514641),(870,3547409),(871,1769943243812044834),(872,1787957642321526818),(874,3449113),(875,3514649),(877,3416349),(878,3514653),(879,3547421),(880,3383583),(884,1121531563521794201),(885,3547423),(886,1805972040831008802),(887,3187043),(888,3186983),(889,3318109),(890,1824004033674281026),(891,1139544312361238711),(892,2711851),(893,711649014735487006),(896,3481903),(898,3547439),(900,2029367053930761338902),(902,3547447),(904,562188013518335570945643437671929755181082),(905,2744635),(909,16242229475),(912,1035908187906162790),(913,1089951383434608754),(914,9335178523814120743100),(915,702641815480746012),(916,9150517393103776768134),(917,1837514832556392514),(918,1121531563521876121),(919,32039633624114613744893962),(920,619038936716429399463579328666),(921,3383631),(924,8486430102296889712670),(925,3514703),(928,927821796849270862),(930,3514711),(932,9076888057641786794153),(933,2842911),(936,3514715),(938,1053922586415644778),(939,125903880405126),(940,15705358563),(941,16712130787),(943,3449191),(944,3481959),(945,34760565381073707878506575),(947,3416427),(948,1670894292203814954),(949,340323245631318464118726963227495860920351),(951,16040878255),(952,136355885244595),(953,3416435),(954,1008893738108371002),(959,5071218968200906540776716456509634),(962,136355885326525),(963,42041866003513681802909202410590601360),(964,8523422686684984516783),(965,26296350451642499535708185),(966,8781663602815117344928),(967,3416411),(971,73451061959058199235788944),(972,774704907479539853),(980,810742502202146832),(989,810742502202212376),(990,1135041812513890484),(1007,8781650092566124257351),(1008,75264044999737504878420162),(1016,810742502202245148),(1023,12322906983029065572431),(1024,76171514222288910174331060),(1033,581899828622088310364711403550),(1039,8929278060856559296542),(1041,819735405792378934),(1042,837768498281513018),(1043,9261360021222312304846),(1044,1053965465825370211),(1046,963869287847886934),(1047,981864992377716826),(1049,123155101335686),(1050,1121529913046163637),(1051,1053937981860438171),(1052,5071142199596459437692559943762066),(1054,75566497644411818020651146),(1056,27808651527870649867649038),(1058,138550546104488),(1059,138005421293784),(1060,1108019114768318671),(1061,1126033513479200990),(1063,133606435250398),(1065,12765561280206010277917),(1067,136904768684215),(1068,75566903725014356724179114),(1069,609133602681357529796647903370),(1071,9335079424828491792552),(1072,873792346357121158),(1077,11585037196439035723823),(1099,188030850195478),(1104,71939572755750322387411149),(1123,8043744286519219970071),(1125,74357461328989128276500655),(1126,5801338663746843266007961497813024),(1127,626470808081834385219975282890),(1159,1026942225639678146),(1160,8781650092016033931406),(1161,1360112928807968785),(1162,136904298651801),(1163,2941231),(1164,6420237140058287759494),(1165,8486150848330982481935),(1166,86441553801710807428620317),(1167,1026940026280878283),(1168,69823878775441777262977166),(1169,1058448728514674830),(1170,1360143716006092842),(1171,23878461864879699215491094),(1172,137454927306947),(1173,10551947470165694996494),(1174,1360145915297783822),(1175,91282533294896197566447630),(1176,7637848342013284106256),(1177,8965991420966902775942),(1178,40213650099796456753215302620631228562),(1179,109962371203209),(1180,9076798001593903030422),(1181,1126029111271481483),(1182,1094461577984000030),(1183,123705729663118),(1184,7490080713748104462364),(1185,619038936716433916809383772314),(1186,626473226154857061359633514649),(1187,136904768675993),(1188,12684861498),(1189,1126030764230295767),(1190,589330189051624733917454647434),(1191,9297875165764312416302),(1192,3481935),(1193,1094503917571096746),(1194,355825055646957582),(1195,3449143),(1196,1139534411320164492),(1197,2842939),(1198,3416379),(1199,2580767),(1200,138548264124550),(1201,1135009372759654556),(1202,17115575223363208369214888081761828898),(1203,76472970819351584162988192),(1204,1040449725382910154),(1205,76472970819346635487969433),(1206,9335079445721964413122),(1207,139104999932077),(1208,1139531116141191322),(1209,1094495120471548102),(1210,76472970819353232557736090),(1211,233649375330318),(1212,878304192523108507),(1213,1126021967399051459),(1214,118209782366358),(1215,2810167),(1216,139105000005852),(1217,626465670036407043956284080288),(1218,3449175),(1219,2810143),(1220,26599578080260235488083990),(1221,26296202859679909463449626),(1222,76473782579687913336504500),(1223,10588949044705714552854),(1224,1040432130981970062),(1225,238047421841422),(1226,188569398591502),(1227,2810191),(1228,1508754259519782934),(1229,76171514204267911507796148),(1230,96218878574749),(1231,139099966382240),(1232,1117027414004408500),(1233,1121529912374952103),(1234,1121531563521482921),(1235,1121531563454824629),(1236,75868507720371642601488531),(1237,138550546145326),(1238,8781582520977380950175),(1239,1071952929722867854),(1240,139105000005820),(1241,9113682484737734762638),(1242,8191142586633432547467),(1243,1139547611433165016),(1244,137451504287917),(1245,1126035163082170546),(1246,1139548157229023386),(1247,1004406083547447435),(1248,1004406083278938271),(1249,1108007568553828502),(1250,932341340804694166),(1251,18136064262251954405949466),(1252,18136064257745605194104854),(1253,1076488417939357864),(1254,133606435250346),(1255,1139545961628680411),(1256,1126035162276831439),(1257,2842967),(1258,71939609662749818444439694),(1259,1139547611231748312),(1260,2744607),(1261,157785220759566),(1262,2941271),(1263,123705729638542),(1264,1121531562716569815),(1265,136904768684247),(1266,5801279234161443803774831741747232),(1267,1035945575462789254),(1268,4827778054336911403977479103758496),(1269,1107989424464371878),(1270,26599578080260235488075790),(1271,2914918847612801204238),(1272,995414275643351176),(1273,8929260079443331440723),(1274,1108016365720592550),(1275,1126035163082170578),(1276,1734165097308804530190),(1277,1071957328373555342),(1278,8486340030308973068315),(1279,1126002723462226090),(1280,16712122597),(1281,11342684305),(1282,589327166737071193744689201294),(1283,7896044218846057586715),(1284,123159598211216),(1285,19949452987168099316097063),(1286,69291080432401224606164820322599452714),(1287,3449203),(1288,13688002049638943612954),(1289,554663333188281714081323483280),(1290,1126003273485410347),(1291,16624574905800796888285198),(1292,23879015370781403396653070),(1293,163423802844818827630396653574),(1294,264939117601768096700259516422),(1295,878300895263449260),(1296,16576725078),(1297,136905774481494),(1298,16576823382),(1299,999886538988011662),(1300,15101034655),(1301,8191291231260732743815),(1302,34758831188952051322503190),(1303,1053944579265749130),(1304,18136064235225957789810702),(1305,5010334588191270687058196178256010),(1306,74659655683228608790454414),(1307,40878690055532223673226279792986652828),(1308,1117021362932006955),(1309,1058466322848465038),(1310,916152101820617309772573466722),(1311,9298280513373228949681),(1312,1139548159443116093),(1313,16577724599),(1314,136905774252086),(1315,74357461175860691752599690),(1316,70730683825120790760251596),(1317,86441553765677612363145245),(1318,3481963),(1319,139104999932085),(1320,1071960626908471438),(1321,9335165011363018154126),(1322,1099011914909311159),(1323,72241730450702581410390176),(1324,11585073225236054728730),(1325,76473782552654220541714578),(1326,135796867489878),(1327,1126021967331745946),(1328,123705729695894),(1329,611610389564937439160374083726),(1330,9335065933273680707744),(1331,609138438827357851027225297031),(1332,9076811512392650924182),(1333,11437373169657520111647),(1334,1040449725315760270),(1335,8412728729038447247554),(1336,1139539913844965559),(1337,609135416291474911569611686038),(1338,74357129233564152391491731),(1339,8412728726839155589314),(1340,9224430485583491711115),(1341,9187505493132019597506),(1342,619037123143232532935102120083),(1343,8412710709141372993730),(1344,1121531561642369184),(1345,70730204160225930347012234),(1346,1071985919098699963),(1347,99517480566928),(1348,589330189051624734467613622470),(1349,67103389839423492452515999),(1350,8154442781860312883387),(1351,1013431976446238880),(1352,337599657265086544378482532072458732961944),(1353,139104999907541),(1354,626469901608830602032426057922),(1355,86441553675596823252877329),(1356,1126002722791047322),(1357,1076463126889971866),(1358,1417376),(1359,1013431976714641568),(1360,1049436031634735248),(1361,8597196170325097259168),(1362,76171514222288910039802023),(1363,8228121655819296432294),(1364,977398780709625990),(1365,9335110969269954388122),(1366,139104933011672),(1367,1013431976446263455),(1368,1139544861244612796),(1369,6715398548333900587023),(1370,9224371956382669840538),(1371,10551929440923711389721),(1372,626471110940523616231029661870),(1373,27808651491856696322809878),(1374,1013431976714674321),(1375,1292566082363932698),(1376,11611119761),(1377,75264709082526907604025494),(1378,619040749994482874311962640588),(1379,16926990841650492131688462),(1380,119861331779735),(1381,9224358428539813773471),(1382,10551947470165694996502),(1383,12617752729),(1384,136905574121703),(1385,8412728726838417309849),(1386,104576031414278396255133725),(1387,32342381650910976496230442),(1388,4827795386404672313381509469323434),(1389,1126034609567867050),(1390,10551803340134145040406),(1391,711654513233231905),(1392,139104597467356),(1393,1544765462205054998),(1394,284753715345052483775252078606),(1395,26599578080272879938953242),(1396,11342708881),(1397,1035925232752582790),(1398,16979853469),(1399,8412728729037172129949),(1400,8043708236831480209423),(1401,12550643865),(1402,76171514118675878886318239),(1403,9335079445721024839833),(1404,9076798002144061571207),(1405,136905574064343),(1406,15101034649),(1407,4990042282019735149658621567631554),(1408,1121520017039089872),(1409,9076834012796655354024),(1410,10551929453568162258970),(1411,135254091686035),(1412,9224444022773874245707),(1413,9187550532427431993513),(1414,111829881547431942942285874),(1415,9076888059291255627942),(1416,139104933011676),(1417,94904624852840169098043423),(1418,133604085973038),(1419,4766935778193287541307972288839874),(1420,8929282601297611768013),(1421,128108541313191),(1422,12765561280205473407007),(1423,123709555318943),(1424,616563661100750440629039333570),(1425,123710025179324),(1426,8191340772507713495179),(1427,11437373169657520209951),(1428,819754099772031030),(1429,139104530211029),(1430,1441853),(1431,1013431976244936864),(1432,76473561196233334439125186),(1433,619044377583702044082964185300),(1434,139100771664026),(1435,4848045606543512018621520267100306),(1436,10551893412126692425745),(1437,122607828877447),(1438,2914900833214291722257),(1439,4503239689706928515274841466798220),(1440,1013431975707648145),(1441,1139548159779446972),(1442,9224480056519835672627),(1443,981886983818403975),(1444,2914918847612801204241),(1445,10551947485558790660121),(1446,100067437764751),(1447,2914918847062709837841),(1448,16980345019),(1449,9076834012796655378606),(1450,2914900832664401690641),(1451,284753715160549037883389132806),(1452,9335178534809304006837),(1453,1292583676697788442),(1454,9224480055968940105941),(1455,323987697893114046118095281304852892311752),(1456,589325654546643882297691291803),(1457,111834825837855774541103186),(1458,1878064824006230098),(1459,3691784811453211507453265604501529),(1460,10551929440373620023313),(1461,69520872399639044158505094),(1462,95668787216528),(1463,1126035162545266895),(1464,1139548161390117077),(1465,9224371956933029675035),(1466,5132063721132041249219137427275970),(1467,3039579),(1468,76473634983210179100418262),(1469,12765628834750780817487),(1470,9335178537559559733465),(1471,609139647531830052522932469958),(1472,73450914551756390441533634),(1473,133606435250378),(1474,9335160520411197169845),(1475,1107984476393537704),(1476,41543304065807709886953119063152885954),(1477,9076870067985174831270),(1478,1040455773166624934),(1479,75566977521002251280015530),(1480,1089975025887764626),(1481,73148092602862547139510418),(1482,9224218816400803995787),(1483,1058449279075721355),(1484,619043167846122103570580537546),(1485,22473286366336627954714629382163871494015464636550),(1486,1139548159443640499),(1487,619040748739955635969806680235),(1488,9335110969817562456218),(1489,129205167038618),(1490,74357867130350348141207753),(1491,73148535482366097423524041),(1492,1666447868389384242),(1493,128104782889104),(1494,41543283790825746618586944853128102092),(1495,133603213631654),(1496,65289816489413132611166344),(1497,9224385467731911721114),(1498,74357129233564151787470983),(1499,609138438975003871658447847592),(1500,127005875232903),(1501,136905708437593),(1502,1139545961427427550),(1503,1126036811812757726),(1504,29922832695026112912244742),(1505,626468692609219500911581560987),(1506,71939720181062681064751242),(1507,16979828881),(1508,9187505488733100589209),(1509,5111783788617652232573707670110376),(1510,9335124487215729164461),(1511,1139547610493149365),(1512,1071985919098839245),(1513,1139548159443689645),(1514,1139547609687875765),(1515,1099011913835569335),(1516,75566792796825545340256426),(1517,1126032963521822890),(1518,1121531561642696905),(1519,1135041812513849533),(1520,136904701575337),(1521,1121520016703463627),(1522,623997044508990751048541569224),(1523,609139647642510516965189779654),(1524,616567287878222798614584524998),(1525,9224371956933029609619),(1526,1108016365989249211),(1527,1035947225669755031),(1528,136905506881717),(1529,76473745663674071131947202),(1530,10551785325185745502233),(1531,626472924476817990714052501698),(1532,5071191729288469771291999106973838),(1533,9224466514930870706330),(1534,1121529911972421813),(1535,12550799533),(1536,8966153550553756868782),(1537,1139547611231731889),(1538,1044962122311327951),(1539,589328980125800619537413562570),(1540,4827792908710909820252891741536394),(1541,589330491504476598005464105147),(1542,1121531561642729653),(1543,1139547611432943829),(1544,76473745672681269380055234),(1545,626473226929633823804744073410),(1546,619043167846122103570580496589),(1547,34758831188952051053969430),(1548,9224218816399394660499),(1549,74357867112334850120081609),(1550,8781650092566125043851),(1551,6899902026121131114550),(1552,8265136760399987286172),(1553,10551929453568162258958),(1554,196825936879714),(1555,819750800968704143),(1556,626472924476817994559859818664),(1557,1026942225639629000),(1558,71939683485758758525157544),(1559,8966117537701804040339),(1560,75567051312482144940105938),(1561,8265118743802924302488),(1562,8966117537701803843731),(1563,86441553801713007995387935),(1564,851282596369686674),(1565,103365905473693),(1566,1562766114872803342),(1567,1026942225236975816),(1568,1089990971155439762),(1569,34760233285634986286137366),(1570,111834825900906169324159026),(1571,12618090910408166268950),(1572,12618090910408166268998),(1573,619043469044415206315850285190),(1574,8191340757661487718547),(1575,1562796904956870678),(1576,34760011924705551143452694),(1577,1058466322915647630),(1578,837756402579759239),(1579,9150625516330956480680),(1580,130875296595559594378780714),(1581,9187568539678377894089),(1582,1139547611432943797),(1583,1139548161389854901),(1584,1126036812014084318),(1585,123709823770769),(1586,626472923923402159352547131552),(1587,1139548160987201717),(1588,9261310487122358526118),(1589,15637749920),(1590,12148015261),(1591,1121520017106198741),(1592,1139546510176166061),(1593,1049465169229701254),(1594,75566792792319196463841419),(1595,16926990841650492131713038),(1596,11812462737),(1597,1040428282691272873),(1598,851283146125410358),(1599,1126003273486385299),(1600,10551947455322220896270),(1601,1103514961828012178),(1602,986406526565638286),(1603,8191322738864864575623),(1604,873796744135131270),(1605,135255702593743),(1606,619044377546731985943639015570),(1607,609136020754357694537386868879),(1608,4908912643605091533929092813848726),(1609,1094498968963571890),(1610,69823804979453883109982342),(1611,127005875363990),(1612,8781677098768713244814),(1613,74357719596934551815241902),(1614,1053965470589640747),(1615,1076488418610503848),(1616,32340979549720044529565710),(1617,370238182395715762789137877871157315747846),(1618,1612351895698726950),(1619,75566645434563581110247594),(1620,4990071994997422689235071879233670),(1621,1139544312361238743),(1622,1139545961427353775),(1623,111829918476942290041921591),(1624,1108014715849269435),(1625,2015461),(1626,2353044267738901761540322769477646),(1627,1139545961427353807),(1628,1108011416844623974),(1629,9076847545038497456278),(1630,134706416558269),(1631,26296202859679909463449614),(1632,76473708734147778764562586),(1633,9076870067985174356103),(1634,986404327542382734),(1635,824246153117778006),(1636,41543283761114278759935602358188392587),(1637,963870386017198219),(1638,1117005966949605391),(1639,5132066198221340778491746876465304),(1640,626472924550586951510668148888),(1641,1035947225669755014),(1642,1338767791695608632886698029719558),(1643,9335174031210683580598),(1644,139105000128699),(1645,510087517066008437640422227994),(1646,609138439011874827515152629926),(1647,711647911263723535),(1648,927828394320977935),(1649,1058469622188712090),(1650,1035951071811723303),(1651,138555176984791),(1652,12617969311018801094687),(1653,7600896314770914394139),(1654,9224444022773874385069),(1655,102258474139672),(1656,1089970077414260850),(1657,1026919682966675591),(1658,68915929865480813361356946),(1659,8191142586633432539271),(1660,190770569625614),(1661,71939498793112749145948328),(1662,1126020865739636790),(1663,9224218816400468467851),(1664,619041957887140688030858600618),(1665,810742502202261534),(1666,7158151948349799022735),(1667,609138438938087858917432672390),(1668,74357904095905436520726694),(1669,74357904095905436588105894),(1670,9076870067985173766183),(1671,626473226671194738295756398762),(1672,139104597434556),(1673,1139539913509036205),(1674,8191345281055143190682),(1675,9003105614084372316335),(1676,5071191731404422051056871242154126),(1677,10967185749570425920639356006878519305),(1678,846824135369716858559388114966),(1679,1504261105521385486),(1680,10967185759475759808119260886929063945),(1681,4990074470878829569701709027106950),(1682,129207784399023),(1683,9076856557736384053414),(1684,36890255539784608810526375036708798598),(1685,623989790068521253647527706780),(1686,6936818040514165268627),(1687,1139548161390305468),(1688,8486321992267675230262),(1689,75566645434563579969233071),(1690,1135028616763613340),(1691,76170628670473784838586524),(1692,8412728724089973784721),(1693,1071953480082710663),(1694,9335174024060367970472),(1695,7490215850328657715346),(1696,1121531563521917095),(1697,76171514222288910039810215),(1698,134705611301043),(1699,1139547610493452469),(1700,8043492043707663343646),(1701,12765628834750780792858),(1702,75867733006663441303593126),(1703,74055119180119577168830658),(1704,75264709141078651300077737),(1705,3800421135786149535758),(1706,8781442908838773768327),(1707,1126026915335495863),(1708,136355079921832),(1709,11745435808),(1710,999917327058469023),(1711,134704335896755),(1712,128108541386920),(1713,117112015798416),(1714,8080547694432385982598),(1715,1135035755065368651),(1716,1108020210789949606),(1717,4990049712078043866604762501333186),(1718,16979984557),(1719,16979976365),(1720,1071953480082833547),(1721,9076888057641786835110),(1722,1134993977986187297),(1723,9261355500028149792934),(1724,1071984816164249742),(1725,9224493566767822160050),(1726,1121518367436062921),(1727,139104933011644),(1728,255042247670909129261354000398),(1729,135255501307993),(1730,619028659481759488027248484486),(1731,1126033513009365167),(1732,564568668182809485254904529056),(1733,4624946526731039330177480918401192),(1734,11342651537),(1735,1139545961628680379),(1736,1139539913106481325),(1737,136905573990583),(1738,2332702436106670014641409597054993),(1739,128106460790951),(1740,75264635309063060177043639),(1741,13208332675371715977263),(1742,71032620132114319019442344),(1743,4990079426265764039449663174262926),(1744,609139647826833824369918460072),(1745,1135033563759697991),(1746,1121530459916198055),(1747,4827783005190447963240506927964294),(1748,1121530459916198038),(1749,71938244396500787288752267),(1750,62265066780993348455555143),(1751,88521289482256),(1752,564568668182818492454092210336),(1753,139105000128669),(1754,8191075032089131860107),(1755,8302034749398724493456),(1756,75566645434563578895384748),(1757,8966176092741350858926),(1758,16979845277),(1759,12148007069),(1760,56826586133326016416737911357667622918),(1761,255043154365291878823684751370),(1762,4827755765975705938376586591060106),(1763,1121531562716274869),(1764,932341339932188702),(1765,76171514222288910174052502),(1766,1139544861244530869),(1767,1035926882221416550),(1768,136351522848936),(1769,103372086810108647520796694),(1770,12765628834200420999194),(1771,67707852749232456374354064),(1772,13355924648408021327914),(1773,71939498833651193173369000),(1774,9224425981984200106158),(1775,139103322202299),(1776,1035937327380496551),(1777,1094478076094857386),(1778,41875103789079937239144578640465092633),(1779,15101034641),(1780,124806650757288),(1781,8412557571359201657000),(1782,1026919682631073959),(1783,8412526040113757872262),(1784,12550791341),(1785,1135041812513841332),(1786,9224214310602556170407),(1787,12617900201),(1788,623997044508990751048877146312),(1789,1126035161874030767),(1790,130857655886011),(1791,9224358440635784052890),(1792,386576056282925219763169146799176911298566),(1793,133602945155238),(1794,1126026915335561391),(1795,136904768757975),(1796,123313717512992249975685145),(1797,74357129233564152391688339),(1798,1126032963521560651),(1799,8412557571359201697937),(1800,1094478076094898346),(1801,133603213631623),(1802,74357350463871052976283783),(1803,139104597016763),(1804,65591568229887283272237190),(1805,76473708765679573225922739),(1806,9335169527058145960116),(1807,619036820284448719183235235996),(1808,1139547611432984789),(1809,135252212310151),(1810,136905708150985),(1811,616562149648323484972597002374),(1812,75263934283211826116313222),(1813,9298262511619103187123),(1814,8781474434036232470663),(1815,846779546565165203),(1816,9224430507025579237546),(1817,9224371956382669422667),(1818,118210050842771),(1819,1108012514208530607),(1820,1094503914618151085),(1821,10588949045255738941466),(1822,76171514222288910174052532),(1823,103916399476766),(1824,86441406101644783734988825),(1825,133606636478679),(1826,1126033513479069903),(1827,1135044011537260713),(1828,1013431976445943961),(1829,15100936345),(1830,75264561540101164989128865),(1831,11437499272096421175318),(1832,1139544860909068476),(1833,1053941280395296874),(1834,1026919682631098536),(1835,927840490828922958),(1836,8486430115490425069607),(1837,1058472920924774583),(1838,981870484633411611),(1839,86446239585456102966550542),(1840,139100771729578),(1841,3039519),(1842,1292596872448065586),(1843,8633778846316015902747),(1844,139104933011688),(1845,1008926177123721291),(1846,264946977058585753522872246294),(1847,16980541627),(1848,8929151952371149299727),(1849,963853886832238615),(1850,8633913996085943459883),(1851,123157383315624),(1852,589330187723269991831885373575),(1853,711654509138894875),(1854,6862891406993494630427),(1855,7896044219949998620695),(1856,963870386016215063),(1857,1008893188151312417),(1858,32342123247850964247633937),(1859,1089995916877160617),(1860,1035926881885814886),(1861,16980025504),(1862,31131869208611586052374542),(1863,31131869208611586052374545),(1864,4665414770292676692496626244509728),(1865,8458049558437021455910275148619795),(1866,70727990267133884027461647),(1867,1117019163639275559),(1868,10551803352778528759833),(1869,1094502817254269129),(1870,1094495120404390089),(1871,139104597467229),(1872,5801279234161443803717103689916438),(1873,1819518574713471015),(1874,1040454121751462063),(1875,1008919569383022607),(1876,2914797253721464234006),(1877,1540129),(1878,3948013102772724670481),(1879,136905708314840),(1880,91282533493058972573622286),(1881,139099832058001),(1882,1504258906229694478),(1883,1126033513009389775),(1884,10551749296938616569873),(1885,86441553675605619815735313),(1886,123705729695886),(1887,7895918079570966880271),(1888,12766061180315008196639),(1889,69823805015486530030190735),(1890,708167595791243854139286085654),(1891,1013428677307007121),(1892,1013424276105830489),(1893,1396207697397170198),(1894,963874235381686358),(1895,12147990681),(1896,589330189383521995011975905449),(1897,1139528366153859158),(1898,792729753094307879),(1899,15101034653),(1900,616563056637872157412197679264),(1901,18136064199188363872485390),(1902,564568668182813991052883787921),(1903,1013430876397371481),(1904,264946977058585738679398146062),(1905,564568668182832007651624870082),(1906,13726043985930529177650),(1907,9224385467731911786650),(1908,1126030764497526827),(1909,68917073752787108832157841),(1910,1139547611231649980),(1911,15100936351),(1912,15975398314778928013338),(1913,11812462745),(1914,1121530462131003561),(1915,9224426003977050120375),(1916,616563056637872157411526312093),(1917,626466576952141681112974074010),(1918,7504776311600451284117091019718690),(1919,9335174031210683621558),(1920,7896026205551489114135),(1921,9335174031210213810370),(1922,139103456174248),(1923,86441553765684210439553055),(1924,9076888082933775646886),(1925,10035357556464658030606),(1926,11745468573),(1927,747790141595337887556823277582),(1928,616563056637872164009267445920),(1929,626472923923402159351607328913),(1930,3947873480190233624590),(1931,1360130521329647633),(1932,9076870068535265902663),(1933,14206428078128464511811598),(1934,8781582520977380917383),(1935,1108012514208514223),(1936,1022435325195247754),(1937,932341341543014539),(1938,626472924587498453506169782441),(1939,932341341542989959),(1940,122608097271962),(1941,609140555001048095380328571046),(1942,75264709141078649420980390),(1943,8228243255208392794269),(1944,9298262516566905512115),(1945,9187586567271429636285),(1946,75264709168096400438378648),(1947,711652309847171095),(1948,10551893420373096783894),(1949,86441406191725022686732313),(1950,139103590383803),(1951,1139547609889439925),(1952,139103187992764),(1953,136904567415000),(1954,564566551012904980684949651611),(1955,10588949062300115591190),(1956,4990062092083231716626004968849575),(1957,1135035761440448555),(1958,9076671883207922237574),(1959,8412719700945854103720),(1960,1089998115900416169),(1961,16577388630),(1962,8043492070650799079567),(1963,75566276283484032883556506),(1964,4624941576783459198285937898668188),(1965,74055635715979087561023695),(1966,1108016365787996355),(1967,86441110953739604382162961),(1968,981871590655615111),(1969,5132066198220971798553383610515625),(1970,76473745573595479300038825),(1971,10552262773819811782673),(1972,623997044508873647560678891699),(1973,12550774944),(1974,73148240181321486027882666),(1975,1139514072368586931),(1976,7017998476881165118530817162952710),(1977,126456924520550),(1978,9335174031210079535255),(1979,1121531561642533045),(1980,626473226929714892996418748604),(1981,111829881506892948957519927),(1982,8670987650767506587822),(1983,75264229480686291741327529),(1984,34760233245086644238106650),(1985,1026919682966642856),(1986,139105000128685),(1987,13208386729563971313711),(1988,1139547611231731879),(1989,7505387856700126030734667175772187),(1990,16980074656),(1991,1040455773703184544),(1992,139104865460392),(1993,139105000128693),(1994,86447494099215533822181390),(1995,233649375363086),(1996,1734183111707314044942),(1997,9076834015545770000558),(1998,1139547610694869214),(1999,1139547061408850093),(2000,9335160489621985788054),(2001,139104530202811),(2002,99517682008208),(2003,7600896314764337471503),(2004,1121525515335483611),(2005,139104798802140),(2006,15033917616),(2007,119310837670039),(2008,15033934011),(2009,8043618117555973234715),(2010,39050595893327641797082851960861999260),(2011,8043618171433854951451),(2012,16443154608),(2013,134702322532496),(2014,86446239585456102966550550),(2015,76473745614111932826353817),(2016,8191286701271417012363),(2017,136901480038566),(2018,139104597401773),(2019,131404190294170),(2020,103366241140880),(2021,139100369043600),(2022,1053939631262097546),(2023,9335020878033537302678),(2024,1914086472320409614),(2025,9224480056519836844227),(2026,5111736737223424341354503775911968),(2027,5030594721826571809189574948880528),(2028,619043168325764470534365855882),(2029,1134992874111721499),(2030,68009678195595015816872070),(2031,8043492068451037167649),(2032,16980025520),(2033,10551947454772330766350),(2034,708174850526816272957429399599),(2035,86447494243330726261030959),(2036,1008892080652804121),(2037,1089975026223218802),(2038,340322580692757486922289767791000758681760),(2039,10551803339584254976022),(2040,564568668182777957857818312857),(2041,9298280542510018601129),(2042,626472622208456089757241573533),(2043,15100977309),(2044,1292566082363998234),(2045,8928926776787827171359),(2046,76170960693846113145553040),(2047,5801308944722386652897029327806496),(2048,589326561720659966882386935942),(2049,71939277553791499863572624),(2050,1121530463943065815),(2051,981871590654828571),(2052,708171221535739103332985470998),(2053,76473782476094126723580106),(2054,139104999973021),(2055,5071132296076145141132414640382086),(2056,619044375517414482606177001647),(2057,41543364905598603666730094200494588072),(2058,133603213631638),(2059,1126029114627285199),(2060,131403921801366),(2061,8191286724913870004366),(2062,9335052420824926757018),(2063,9335110971467836547242),(2064,1126033512673501331),(2065,9335142493365619548306),(2066,599234011597367187220919959691),(2067,856725236946700783730016108570),(2068,381150314203858537680971371703100139249674),(2069,9224444022774075703470),(2070,1121515067961434281),(2071,1121529912979284181),(2072,9224466535823470682259),(2073,619043167846117597221368586379),(2074,74357867143861147023302857),(2075,1071978771065200835),(2076,1108007568621101251),(2077,9187586549128481046672),(2078,76473782552656969723486423),(2079,54408008319311270918627343),(2080,13355924648406880313391),(2081,9187586557925647900867),(2082,8043492070644355678235),(2083,1053962173263995015),(2084,1121531563454693589),(2085,68009973379528992322863238),(2086,75264745809362625142096042),(2087,74357129233564152391934153),(2088,9224480055966859477174),(2089,1126030764498788554),(2090,27808651527885493341773846),(2091,12765561280206010277919),(2092,104581381609640746623402010),(2093,1135026963334258715),(2094,623992510262295845504447398044),(2095,138553566372055),(2096,4990022473165680812016753370611795),(2097,1134986276236419087),(2098,355825055646957585),(2099,10588913034053053702170),(2100,8302034751047320469649),(2101,73450176591902205642440883),(2102,1126035162545242287),(2103,389323906082515859854188161582572870254606),(2104,616567590109691213070760165533),(2105,95662813470735),(2106,75264044999740253590274205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1640690,get4 s1640690 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1640690 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34ac58f82011fcd 0x177c2c684df076a 0x1d4c3a786eb149a 0x241c82c8f4b07fe) (w 0x14ac69a8b8120b6 0xe8447188c511f2 0x24327f3c33f1b0e 0x209c32f8fe720e2)) (q (w 0x2ce43d94fe791de 0x76c10086eb103a 0xed46958753163e 0x2bfc23784a310a6) (w 0x14ac69a87fb20b6 0x416647188c511f2 0x17c430f8afb1219 0x36d402e860500be))) (q (q (w 0x1ab44b0816d136a 0x122449c8827023e 0x7e42c483e50996 0x17632f88f915de) (w 0x5940418c3d20ad 0x3dc237805d103a 0xf9449c87b30996 0x7e457785891a72)) (q (w 0x197c29590590a86 0x3f9c47188c511f2 0x156c477405d91de 0x205a02ec05d023f) (w 0x3c1c408416d96f6 0x417c02e4b7b91ae 0x7f42c4405d91de 0xf3c08941fd88ca)))) (q (q (q (w 0x8842cf8bb68227 0x36c31a43cf8b3a 0x30f632f84cd191a 0x17020b6d05702d9) (w 0x16742cf89f7098e 0x3082263c6ab0cbe 0x48c5da4c218752 0x32364af8346976b)) (q (w 0x23b46dac8f712d9 0x9bc56b4fe780ba 0x230c48288e115af 0x18b468b858d0742) (w 0x48426582fb08de 0x32ac2c48b3707ca 0x197c19f8c3503e2 0x41ac31542fb9f26))) (q (q (w 0x361c65587591a2e 0x1dac40d4c358cbe 0xe84461890511c2 0x3e4c32f833f186a) (w 0x30d65c487588ed7 0xeac1d4865f0c56 0xd0c1b08698a0b3 0x39ec0b687530d82)) (q (w 0x2b5c1d0506b8a56 0x2b5e3168d170b1a 0x238456b82d520d5 0x230c482905908de) (w 0x308417d876b0dee 0x209c02e852b1fce 0x209c02e8db30cbe 0x1dae4b688ec85f7))))) (q (q (q (q (w 0x2b5e02e82fb0b42 0x1e1456b8a291841 0x30d461e4db385f6 0x162410087b0986b) (w 0x39b459c80f71272 0x560ef8014987b 0x1bac40d8eab1879 0x23840b68e7b0ea6)) (q (w 0x30d423788c3120a 0x5b61d4865f067e 0x16242538d3915bd 0x1d4c3758c3d03b6) (w 0x206c1ff8e7b163a 0x5b4461890511c2 0x14ac6d98ad71842 0x190c2d088270cbe))) (q (q (w 0x5b602e82fb0f0a 0x5b417dc54911d9 0x264c3a9416d80ba 0x1fe474b8ccd10a6) (w 0xf94265846f11c2 0x7c41d085891a72 0x197c2958b8120da 0x5b46da83ad0a82)) (q (w 0x41a21d6c82700ba 0x276c0df49938402 0x132c07b83b715af 0x24aa61ac65f099a) (w 0x415c3a986eb20de 0x206c73d8c3508de 0x264c67088c311c2 0xe842958db5075a)))) (q (q (q (w 0x1740b6865f195a 0xeb602e82fb11da 0x206c73d8ce115ad 0x132c07b8121076e) (w 0x1336461865f099a 0x2b7a19ac1f10669 0x1bac49581db094e 0x206c67090570ea6)) (q (w 0x264c266846f066a 0x23b447085491b6a 0x32b41d083ad185e 0xcfc32f852b02da) (w 0x156c476416d80ba 0xd0a0b6c16d066b 0x18f480243ad9cf6 0x25b20b6c05d02da))) (q (q (w 0x13846da44a789c2 0x133602e816d11da 0x18bc3ac84bd1b0d 0xe841a182d508a6) (w 0x11043a9826f0d82 0x1fbc735815f1a96 0x138c32f88b911d2 0x57c38844bd8c7a)) (q (w 0x2b5e2e78ad08e23 0x14ac25e4c2f8eb2 0x17431e869906c2 0x235c413816d099a) (w 0x12f6266816d09c6 0x12f461ac8e50a95 0x133427384e300ba 0xdc70044bd82da)))))) (q (q (q (q (q (w 0x7b43d38085016e 0x20c444e838f03b6 0x2d1482b4c3d9172 0x1b8c4ae878f075a) (w 0x30f440881dd16f6 0x1b1c0af88b90742 0x1b663f787110db2 0x99403c81011db5)) (q (w 0x17bc6bc881110de 0x32b42fe8569154e 0x39a46018f890db2 0x1fbc73b815f04a6) (w 0x18f47e2865f0f9a 0xd8427584e306fa 0x154434c842b11ae 0x12a4413852b1702))) (q (q (w 0x133402e863d09c6 0x139c61a84bd02da 0x1740b684cd09c6 0x153c2ad904280bb) (w 0xe941d3865f0ca6 0x5b431e88ae82db 0x5b61cf839d0c56 0x176413865f00ba)) (q (w 0x12f62ad84a309b5 0x2fd2266c05d1125 0x206c43c84db82b2 0x4192329c7d70ff2) (w 0x3ab43ce46d987fe 0x220444687e5100a 0x34ac58f905c8e23 0x138c2ad902f0aae)))) (q (q (q (w 0x1e6a5a2c553121a 0x3e625bdc7ab046a 0x238c3fd881d02b2 0x2c5458f820119c2) (w 0x17a42f885fd04ca 0x34ac0ed86750c3e 0x2c8425e8c3f0aae 0x138c7578b451702)) (q (w 0x34d42a9855b121a 0x4da25ec8270cbe 0x18ca178c2f104ee 0x2e5462545579c16) (w 0xd74178835a962b 0x2d1683381ba85e3 0x2fec0308173041d 0x173433b4c359c22))) (q (q (w 0x138c7578aef187b 0x9047964c3f8cbe 0x83c1ac4c4b8c02 0x2e5458a893302e6) (w 0x24ce3008d5082e7 0x1b6647486d90f4d 0x131c178819f0715 0x131e1b78d871bee)) (q (w 0x7d41ae82650db1 0xdbc1c5836f033e 0x131c36cc8551172 0x30fc46b8c3f1126) (w 0x12f402e8827121a 0x18146798172898f 0xdbc0fc86ad071a 0x197c2ad84e31d5e))))) (q (q (q (q (w 0x17425e8893106a 0x131c3ac890d104e 0xbc40cf838c962b 0xdbc0b98df719e6) (w 0x2c542a783b10db2 0x12f402e8893106a 0x197c263875909be 0x5ce471890d104e)) (q (w 0x197c263c55b0d59 0x137e0b985fd104e 0x153e25184a915fd 0x128e25184af17ad) (w 0xa5c2f88d4506b1 0x3be457d8d8b0836 0x7e45408b97071a 0x5cc26684df06de))) (q (q (w 0x30fc2a385430ab6 0x138c7578827097a 0x5ce477890d0cbe 0x2ab425ec05d1121) (w 0x1744448173094e 0x18d2266c05d110e 0x205226fc65f0aae 0x83a2a3c7f31496)) (q (w 0x39841ad827f1ec2 0x1b661b884890c46 0x13341b889b10ed5 0xd6a3b5c82702e6) (w 0x336409286231ec2 0x187c2e34a4b86e2 0x1624126869907de 0x292c0ff81131c92)))) (q (q (q (w 0x2e2426884891452 0xeac32f83cd1c0a 0xdc44d883a914ee 0xdc441c8e608227) (w 0x336436c84de879b 0x267c7a282f08db3 0x181436c81ff1c92 0x44c3ac8b851452)) (q (w 0x1dac1d48c2114ee 0x209c1b889b10cbe 0x44e0b984cd1956 0x178473086211cdd) (w 0x200c59e879a85e3 0x2384420881a8bc3 0x137c2378cc102a2 0x32ac178837115be))) (q (q (w 0x197c65683a119c2 0x9f403185f089bf 0x7fc724838d05a6 0x129c4c98a2909be) (w 0xdc44d8852b12da 0xbc432f8cad104e 0x5cc2668cab0226 0x18e0b982fb11da)) (q (w 0x18a089cd49102d 0x10ac2f44063866a 0x204213ec4810aa2 0x1fbc47487a71d5a) (w 0x37a461442f191ae 0x18f473784cc85f7 0x2182031c17300c6 0x129c5fd8e11176a))))))) (q (q (q (q (q (q (w 0x29542d0878512da 0x141219ac65f2062 0x3842240c3ff19f2 0x4052266cbfb00c2) (w 0x10ac2f682851e42 0x209c13e8b810aa2 0x1aac0b980630946 0x3c84267427d8ab6)) (q (w 0xcd425387590b72 0x363c68888ed0cbe 0x26c403184cd0cbe 0x209c0b984bd06e2) (w 0xbd471a83cc866b 0x128c7978f8c8947 0x5cc41383350ad2 0xcd603184bd05ea))) (q (q (w 0xa046c78e5b1571 0x3f3a251c2f51cc2 0x128c13e8c350246 0x12f41b883351c72) (w 0x18c0b988270cbe 0xcd6564833084fb 0x197c17a8bd7155a 0x129c44344a38c7a)) (q (w 0x18f425188891b26 0x1740b9806304fa 0x17632f882702da 0x17457f854f07b5) (w 0x5b60148e2c80c7 0x3c52031ca6f00c5 0xe7c7e9417382be 0x3a04780880284fb)))) (q (q (q (w 0x12f657184b68947 0x18c2266c2ed170d 0x3a444314335866a 0x137e11a8a16899f) (w 0x41c11a89950971 0x2ccc32084f88a9f 0x57c22044f98caa 0x16e64c384ba8883)) (q (w 0x22044468ee10fc9 0x25e452f46d9910a 0x1e164ec81bc8ed7 0x2962413c26f0f15) (w 0x200c402846f16e6 0x1b044c281bd0976 0x3ad439e87370dd6 0xac1284839877e))) (q (q (w 0x2c0c18b8da090c3 0x20543c587f292f3 0x19d24c3c7d11116 0x1ab24cac6a90aee) (w 0x3ccc2c14a4b8cb2 0x6e45668e7c94ab 0x2ae627184ca94ef 0x3d5a564cebf0f45)) (q (w 0x195c5004ae39e8a 0xafc01582511bb6 0x2d8a57dc3890582 0x163c37184d50ee6) (w 0x241c23c8c8115ca 0x1f6440e88d51202 0x1a842f588e30ff6 0x974723871b1a86))))) (q (q (q (q (w 0xafc1c4836b15f6 0x2e4a581c2c100f2 0x39344bd8b6114fa 0x2bec2ac868d04ba) (w 0x7c40ed8b030712 0x5dc15f81ff03f2 0x17dc185896494fb 0x184425d852f093e)) (q (w 0x26142c785070c16 0x1b94480878f0ee6 0x2d2c1298e470dc6 0x241c422847902b2) (w 0x1fec3ec881d11aa 0xdac42188b111c6 0x259224fc4a30712 0x17d42fb830b093a))) (q (q (w 0x182c30884bb096e 0x1b8c3728773130a 0x1024771430b8b1e 0x85c35885250906) (w 0x35e46aa88c51c9a 0x195c52f80790106 0x120e47c85590d5a 0x1d9c2378e330bbd)) (q (w 0x120c0de86e30616 0x211448082530b1e 0x1ecc40e88d5120e 0x195c0ed88431162) (w 0xd4424f85590d5a 0x5dc1c4836b069e 0x994140827f04ee 0x128c10081f914fa)))) (q (q (q (w 0x242a185c1ff03e2 0x3ad2185c30b02ee 0x230447e80830f0a 0x120e40c87af11a2) (w 0x235224ec1771189 0x402c40e449f82ee 0x10dc04183f9101e 0xefc35186ab1d6a)) (q (w 0x1e946ef87b28beb 0x12ec23784790bea 0x261410081f1077e 0x17de37389510dca) (w 0x6f2358c1771201 0x1ecc40e87858106 0x127424f86b10bee 0x128c30186010906))) (q (q (w 0x76c0f8820103fe 0x17d2185c30b02ee 0x1ecc40e89071d5a 0x11bc315863d0ff6) (w 0x1b9c4c289510976 0x12761df86550dca 0x165c5588db7091d 0x37ec31e83710c56)) (q (w 0x1dbc35586870caa 0x1e1424e8900891f 0x1ecc40e88c511aa 0x1dbc30085fd091e) (w 0x128c10081f903b6 0x19546fd81ff03e2 0x254a247c30b0d0e 0x241c1fc8da30502)))))) (q (q (q (q (q (w 0x5647568b49167a 0x1ecc46a88c511c6 0x15dc4db881d0ff6 0x37ec24786ad0ab2) (w 0x76c18586550d0e 0xc2e10081f903e2 0x15642bb8bf11eb1 0xd62247c1f903e2)) (q (w 0x1dbc1598835170e 0x1a1c500848f0d5a 0xb2416383870caa 0x447308960891f) (w 0x33cc5c38e55001a 0x63224ec2c9058e 0x14ac26a8583181a 0x1e3c4c28507188e))) (q (q (w 0x3ab437186e5118a 0x238c4838ab708f2 0x1f643d9881d11aa 0x76c48588b30ff6) (w 0x8040ff81f903e2 0x1a34345849f9402 0xd5c730835902a2 0xe1c0ff81f10946)) (q (w 0xc2c500849d091e 0x238c0ac849e8b2f 0x1a2c24fc7fb103a 0x2f5430086ad0d1a) (w 0x19cc279857d0baa 0x7c425181f90cea 0x127424782c903fe 0x127a2fac30b1402)))) (q (q (q (w 0xacc14086ad0d1a 0x17d432483170b2e 0x128c0fc8a01093a 0xc2c24781ff03e2) (w 0x127e5b286e2893b 0x241c55b84790b1e 0x207446a88e31202 0x18dc324890b0fb2)) (q (w 0x9fc0c480d5063a 0xd6c1ac81510502 0x12ea2cbc6570d42 0x261430883290b4a) (w 0x1b8c372877312ae 0x238c48084791696 0x1f6440e88d510f6 0x17d6251890b0ff6))) (q (q (w 0x26c470b864915c5 0x17d416a85968bef 0x195c35085f7108a 0x335403d80b48b2f) (w 0x3b9423e87830d6e 0x5c3b986c90c22 0x258419c86e30dce 0x5440c2898b156e)) (q (w 0x3b9203dc8b11086 0x298c3c183f90ed2 0x1e1455b88c502aa 0xac400b8a0d0dc6) (w 0x31d41ae896104ca 0x76c16a82ef00f6 0x22c4421890b0d42 0x368a00bc30510f6))))) (q (q (q (q (w 0xfe42d383b708b2 0x1b943b3875f0bbe 0x9941588ab70dc6 0x5c1ad835902a2) (w 0x1a9c35081db0b1e 0x17aa00bc9011216 0x235400b89070502 0x1fec3ec87b3103a)) (q (w 0x128c10081f9108a 0xb1c1c381ff03e2 0x5e35386a10592 0x2ac43248e5517b1) (w 0x76c2cb80171362 0xe1c0ff81f903e2 0xc2c24782c9058e 0x127432b875b0d42))) (q (q (w 0x1ee7568906802f 0x2b6c5ea82811ff9 0x15dc7a189951eb2 0x1a942ac855d0ae6) (w 0xc2c16382c9002e 0x5e10081f903e2 0x4ee19c80390275 0x343a0aac22b13f1)) (q (w 0x9bc4aa430b8d02 0x31bc0c6448f87fe 0x165e6b48674893b 0x13cc64b803107b1) (w 0x28fa2facbe11896 0x39c415545f786e2 0x2f8455485c68d63 0x166c2e547698b9e)))) (q (q (q (w 0x2586045843a92a7 0x6ea4b2ccbb0ba9 0x11dc0de498b82ae 0x49a506c08108ef) (w 0x1ab2531c0030016 0x2c6c1994a7d8d1a 0x2aa6268885707d2 0x33c2571ce4711f9)) (q (w 0x2bba57dc38f05a2 0x2422581c5851326 0x23d45a08b0314f6 0x2c0e47581db1156) (w 0x23d44558ef91211 0x33c258ac1db11d6 0x76c4ce8dbf1ab6 0x2c0c3d781e11032))) (q (q (w 0x1a8c2f6499d8faa 0x33c44818bdb1c8e 0xd841bf8f15050e 0x3c444781b312b2) (w 0x2cfc0a8816b02de 0x1f84214842f1ce2 0x76c6df8a7b09da 0x1f540f0881911d6)) (q (w 0x23d44558b15121e 0x2c0c3d7899d10ba 0x1524485416b9212 0x23ac0ed816b0b0a) (w 0x2424789890a82d7 0x23ac0ed88ab11ea 0x5ac3fb81e30f5e 0x282c155416b8faa)))))))) (q (q (q (q (q (q (q (w 0x5f43458a7882df 0x392427b89088367 0x242a0b5c8eb02d6 0x5ac678895986fa) (w 0x76c1c7838b0536 0x26760058daa82d7 0x12b418a814501e1 0xd6c02c81b1035e)) (q (w 0x5160ba800b06ba 0x1c920d7c1e903a5 0xc5635585750536 0x3452392ce1f17b5) (w 0x15948124a798302 0xbcc06c835e9607 0x1aa435282f30662 0x5b60b68126962b))) (q (q (w 0x406a59fccf90a15 0x19942e54b619812 0xbcc1aa841c96c7 0x18042e54b658d1a) (w 0x1a348194b738cba 0x2e1632d83309703 0x1da25c4c59b16c5 0x3923b4c65b048a)) (q (w 0x1892072c48d01ea 0x3d622b84510bf6 0x2fdc5564b938afe 0x151434e4b959eea) (w 0x156435586a50252 0x16e40df4bb58aba 0xca468684ba97ab 0x1aac3548957130a)))) (q (q (q (w 0x2fde352869697af 0x32ba5fdc4790a15 0x9cc2384a119422 0x1e3c1a28c098a16) (w 0xf041dc852f12ba 0x2ce450c8b450dc6 0x30a61ff81590106 0x124261ac74b0a15)) (q (w 0x196c5f64c3f998a 0x312e215841a97db 0x1e12637c2ab0741 0x20424edc08313b6) (w 0x31d63d388e91d0a 0x369a65dc10913f1 0xa2414680030132 0x32bc5bb88529983))) (q (q (w 0x56461a891c998b 0x336616a8346986b 0x18aa686cd950f99 0x301a315c6550cf6) (w 0x2a2426e8cd3208e 0x1bac53b4c07a06e 0x344629b8bac9a1f 0x10ca25ec2e30979)) (q (w 0x161a68ac05900ca 0x291a695c1ef1a72 0x16bc3ac4a478cae 0x3516340869c8b5f) (w 0x2da6a4c75f0b55 0x2ddc6574d51806e 0x35a60af8a109aab 0x22626cac10313b5))))) (q (q (q (q (w 0x191c33c4da7a072 0x19641ed848c9b57 0x3eac33843db891a 0x141a246c6470a82) (w 0xb540a8860f16ee 0x2262338c35906ba 0x36526d9cda70cb2 0x19645bf4db5877e)) (q (w 0x27be1ff89ee9c17 0x29c19880df03b1 0x384608b800b000a 0x2052716c17d06e5) (w 0x14ec728491b9236 0x3ef453b88849c67 0x17a4214812894ef 0x394632d8c5c9c73))) (q (q (w 0x230a73ed02d0769 0x9842e94ebf8aba 0x415c0ed8ec88ba7 0x1d143a881b9188e) (w 0x3b2623c81650d7e 0x9942c68ec30589 0xca41a386110456 0x3b2438587190ef2)) (q (w 0x594355847905c6 0x22d40848559116e 0x157c2ae880b0ab6 0x3b0c6bc85c29dc3) (w 0x3c0635586a90bae 0x9d620386f904e9 0x142c1488055084a 0x1d441a3834320ae)))) (q (q (q (w 0x18443bd87790d82 0xb8c434405582ca 0x176402a82d51d4a 0x11e4405858d0b36) (w 0x15615188b51182 0xccc4348e391dc1 0xb0c0018031145e 0x3b0c2e58d07058a)) (q (w 0x1aac35486a500aa 0x22042ac88b70abe 0x1562ae855b1182 0xf8421285dd0e5d) (w 0xd1c7bd80530936 0x33a425d90570a16 0x1d444ae8773037e 0x1c2c38386bf0e8a))) (q (q (w 0x21a408482e30652 0x59402a822b0492 0x11e42af880b1102 0x22dc2ad88b51182) (w 0x1cba02ac5590aba 0x126c1f084250b1e 0x142c1a38f7b00a6 0x6fc67484bb20ae)) (q (w 0x1d143a8895d0ee6 0xca438587070d7e 0x11e40b2810905c6 0x1aac35285e880a7) (w 0x18dc4ca838a8523 0x283c1a1860f06c2 0xf863a9874d0d82 0x18443bb87610b51)))))) (q (q (q (q (q (w 0xfe414888bf0b1e 0x59475f83e10a16 0x202c440822b08f2 0x22dc2ad88b50abe) (w 0x2312148c55d0ab2 0x15dc15a8c991e7e 0x22ec355838b0712 0xe0400843e18aba)) (q (w 0xf84462812706fa 0xa4416a8331122a 0x14c4348247047a 0x3afc45d86a90456) (w 0x22dc2af880b1102 0x22f42ad88b50ab2 0x13cc2ea42918aba 0x165c203c67307c3))) (q (q (w 0xcbc3a48d73062e 0x101c33a44258d52 0x15e41c544078d52 0x32bc1b087791d92) (w 0x202c44081651422 0x22d42ac88b70abe 0x2f5224dc55d0ab6 0x35e462180790b4a)) (q (w 0x19d4339840709aa 0x1aac354849b0c6e 0xb8c23c81651d7e 0x202c44088bd00a6) (w 0x22dc2ad88b50abe 0x21a4084855d0ab2 0x202c2ad88b5084a 0x1c6c1488ebf0abe)))) (q (q (q (w 0x1562ae88c100aa 0x22f44348e5900a5 0x1aa44bc840680a7 0x3d942bb838e8523) (w 0x87c6b9899b04b2 0x3afc35480530522 0x156445b880b1102 0xe842ad88b51182)) (q (w 0x14e2ae855f00aa 0x1561c585730d39 0x157435288c50702 0x39442bb8e8a8523) (w 0x3d4414888c51cae 0xa460298ebf0aba 0x173c1be83811cad 0x265456888c50716))) (q (q (w 0x21a4084849b0c6e 0x202c2ad88b50522 0x15742af88c11d7e 0x18f47c2405380a6) (w 0x326416142918d4a 0xdf446244078d56 0x157432089950716 0x395a212c0531d7e)) (q (w 0x39a4148899518d6 0x157421288c50c7a 0x19da029c0531d7e 0x2d42148c6a91646) (w 0x157446244258ae6 0xdc4212838a8937 0x14e24d8053084b 0x1a9433a856f0d2d))))) (q (q (q (q (w 0x8ac153449b8d52 0x15635280548af3 0x7e41c646f986ee 0x229c56a87268e5f) (w 0xe2245dc009001e 0x1aa43528df72026 0x35c405249799be2 0x25e2591c9fb047a)) (q (w 0x177a4bcc22706d6 0x1e125eac2070416 0x7fc3c987b50206 0x2a72635c1db0402) (w 0x6ea674c56d03fe 0x37fa72cc80d1592 0x1b1446a4dff8826 0xdc446a46c583b6))) (q (q (w 0x232427b88d29d4b 0x1fac1c188d49d7f 0x1e8c0d087c903c6 0xe3c12f88c90d8a) (w 0x3afc7244ec983b6 0x3b2440681e10f92 0x3afe46486c50f46 0x78c3e489151219)) (q (w 0x3afc7668ed30fd6 0xe2c46486c50f46 0x35fc5ec4ebf83b6 0x11747528eaa9d93) (w 0x24544694ebf9d7e 0x1fac3e48af308ba 0x157c40681df03c2 0x232436287a31d7e)))) (q (q (q (w 0x3ce25880f28d8b 0x9dc1b682c71a01 0xdac1b6882c8963 0x3afe01384fa9a03) (w 0x1172766cb5d2091 0x34bc46a4ed39d4a 0x34be769845d0d0e 0x234a769c1ff004d)) (q (w 0x3e2415f4d2f9a5e 0xb0443082be9dc3 0xb44680838a90c3 0xe2a680c201071e) (w 0x2322752c1f11d4a 0x3a9422e4d019a02 0x7fc4644ea59192 0x2f6413284770946))) (q (q (w 0x5dc1b88fa50716 0x1b1456488d50d02 0x34bc752880d10a2 0x1b1622e8d0108ba) (w 0x7f2428c0e305fd 0x7f6775896d09ea 0x632564c5631829 0x30562c1869b0c8e)) (q (w 0xe2a680c36115f9 0x234c1b88d2f802e 0x117436288d51192 0xd6c41b835888bb) (w 0x20de0f884a28d8b 0x3752752c3f90871 0x21a443a8f2188f2 0x2062796c87710da))))))) (q (q (q (q (q (q (w 0x202c40788171e42 0x243480688ec9e43 0x1e6c7af87e29e5f 0x7c410081f91006) (w 0x10ac5af4f3383b6 0x2d7e35386a907ba 0x21e27a2c55b1955 0x15943568f578cae)) (q (w 0x7c443745178a2e 0xd8455f81ba9eb3 0x3d7e1c7838903b6 0x219c438851717f1) (w 0x75228bc6a70d42 0x1aa460f8bf99eb2 0x1aa45fc4c1f8142 0x6046e24bf98142))) (q (q (w 0x63a6e2c0a10d4e 0x2a0c1408cf31b7e 0x34ec79384591b8a 0x1aa4438802f0062) (w 0x1400180a10d4e 0x79c4374dc597f2 0x2fe40028003031e 0x248c3548dc503ae)) (q (w 0x189c18e41e78142 0x148461f80ef0c2a 0x7a4679846d1412 0xf4c05f838703e2) (w 0x104c0b88a3b18a6 0x1a8443882c303ce 0x75c5fc80050d4e 0x79e05086a91b8a)))) (q (q (q (w 0x31f41ac85bb0bd5 0x1a840f2818f0502 0x8fc00280030d4e 0x2fe40f380331476) (w 0x2843548dc503ae 0x294c5278b2883cf 0xc5e2823f0d42 0x2d8428c887b0d4e)) (q (w 0x1a9c5e2803308b2 0x2843548bf90006 0xde443d423f83ce 0x2534350886710e2) (w 0xd3c05086a70d52 0x60454180331e4e 0x2fe411f81e70006 0x11b45af8cfc88db))) (q (q (w 0xf540198f27069e 0x604541894d07a6 0xc5fc81e7047e 0x1a9c35086a910ce) (w 0x16fc16240338142 0x79e05086a716d6 0x11540f380651465 0x28435386a908ae)) (q (w 0x13240f5886e847f 0x2c0308fc1136a 0x28435481e71466 0x9420f3c033183e) (w 0x8746b289b30a2e 0xa344118bc5083e 0x1164214886700ca 0x28435386a903ce))))) (q (q (q (q (w 0x1960198c1f047e 0x2840328f5716d5 0x2efc43c40658066 0x28435086a916d6) (w 0x21ba0f3c0650066 0x208c05080d9127e 0xcc03281e70506 0xcc75e886e8067)) (q (w 0x3d5c51a40338142 0x208c75e893f00c2 0x3a2c43d406593be 0x70469d8cf303cf) (w 0x3af403286a710e2 0x25b42be83f680cb 0x19449f41eb8afe 0xb1c0f38b2880cb))) (q (q (w 0xe3c03281c30592 0x1d0a0f3c0650386 0xcc434823f9fa2 0x21b429b887a84a3) (w 0x12ec26a84790b0a 0x21cc1df82510972 0x21e432a865710ee 0x74c07b811908ba)) (q (w 0x1e401988690d52 0x19404d80951046 0x10a45d6403383ce 0xce0f8803280cb) (w 0x21ba04dc42f0359 0x3d40ea40338066 0x2fbc08cc6ab0b0e 0x15ac49f81f10b12)))) (q (q (q (w 0x131408c41ad8bfe 0x7c42c4893f035a 0xf9c61541198ad6 0x820d6c45508ae) (w 0xf0c35741e7806e 0x13dc34a858a84a3 0x212a141c72d15fa 0xd8476d43d38cf6)) (q (w 0x148469f852487ab 0x145e42c8fc488db 0x8601b82390041 0x30f22ddc68b177d) (w 0x2fea2dfc65709e6 0x2b9c43b46278ea2 0x1d6459947439032 0x212e1c088ee9047))) (q (q (w 0xe3a42cc7050551 0x342a4a6c38b147e 0x184c73749b38cba 0x87c1f985d48c27) (w 0x2826350899b0ce6 0xed402083ed0185 0x28ce1b0869c8187 0x31c064805700ed)) (q (w 0x3f345ff828a80af 0x36460c40c786ba 0x28d63318bbc8193 0x3e6251dc2c50741) (w 0x1d6c2f54a3f8102 0x13d45ba4a4f8d4e 0xa1467f44f589de 0x2a0e045843c94a7)))))) (q (q (q (q (q (w 0x302a599c08113f1 0x16e46114b5f8bf6 0x2ebc1c245b98212 0x21146ad823d03e6) (w 0x14e4342833496c3 0x137473e43358cb6 0x11a4093805f0866 0x180c01480a51d9a)) (q (w 0xafc15e86a30ede 0x6940f281f90352 0x280c6ad8cf516c2 0xccc06d83851ae6) (w 0x196c5008137047a 0x12fc6fc41a59166 0x238c66485270a52 0x1fec2e881db036e))) (q (q (w 0x17c4a48e3d1ab6 0xa44a78c89103a 0x3dc32d82a300f2 0xbd419f88b301b6) (w 0x241c355834d0696 0x6a630188c50bfa 0xaf2234c65b1c79 0x11a413082bf0352)) (q (w 0x8f419981a505ea 0x69632d8a01026e 0x6a6271872d024d 0x2a426384471601) (w 0xa40ff8201024e 0xd340d2865b11de 0x5dc1c48df90692 0x2f8454082610ba2)))) (q (q (q (w 0xba417982f5043a 0x23ba4a7c8570cb6 0x2f2c096812715fa 0x2a402d8b351be6) (w 0xdb414b8e0f0146 0x253c09b8bff1be2 0xba417982f51b26 0x2a632d8a010052)) (q (w 0x2a6c2628b891795 0x16c0938b351746 0x383c5b680a30286 0x4dc5ff8df1052e) (w 0xcac17482f305ea 0x2a432d8a010052 0x3efc70c8f08929f 0x87432d8e470b9e))) (q (q (w 0x28c02d8b349537 0x16e0bb8e0f1232 0x16c3de81a911dd 0x2a432d8a0105d2) (w 0x16e17a82f30052 0x37dc0bb83490349 0x87454d805b0592 0xbcc17a80a9129e)) (q (w 0x16e014832b05d2 0xfcc7b44095812a 0x196c23485d50756 0x34ca054c2e905ea) (w 0x2eec62141a58bfa 0x29f4340882f1c56 0x3dc16a865b0d5a 0x8441d382f50e46))))) (q (q (q (q (w 0x27d4390858f05e6 0x1c8c108832b0cb6 0x36b248cc2f505e6 0x1d142c484bb088e) (w 0x184426a8779113e 0x111e23c858f1886 0x171c2e78a9d026d 0x297c41784471ee6)) (q (w 0xb5432d89190d46 0x84c19580f705d2 0xe643ab82f50e46 0x73c0e382f30422) (w 0x1752223ccc7039a 0x183c31b867315d2 0xefc25d873f0ee6 0x17ec3908741014e))) (q (q (w 0xe8c07b82d50bf2 0x297c4178479038e 0x331c17a8723039a 0x1a2c0d2865b039e) (w 0x1d5410982110736 0x1d545f682f3088e 0x6960e782f3088e 0x16a0e6ca0f0c19)) (q (w 0x389c75f41a5834a 0x245409341cf8986 0x84e17988330ab6 0x196c48a9043024d) (w 0x1c8e10884479066 0xe2a109c21305e6 0x1d0675e81f10696 0x84410981a5113e)))) (q (q (q (w 0xba420341a585e6 0x28040d28e230656 0x36043e642118cb6 0x84e47388111192) (w 0x374a203c0810f4d 0x1b9413289850292 0x3a0c20381bd08ee 0xe2c10183a11022)) (q (w 0x98c16884d506e2 0x383c0bb414987e6 0x80c0cf8d4484c7 0x98c1bb8f2916da) (w 0x5241bbc00704c7 0x3dc17a83f308d2 0x94091811d0656 0x44432d82111402))) (q (q (w 0xdda0a4c2e9034a 0x19d433b8e2b0ba2 0x844500811d0292 0x69408883ab0cb6) (w 0x1be4003414985d2 0x19d433b8e2b0ba2 0xea41d5814914f6 0x28040d2800905d2)) (q (w 0x98414841498cb6 0x1be409b837102ee 0xdde32d8a0105d2 0x106c2e7871b1509) (w 0x38ac79483af026e 0x25340fc89950312 0x2804355811d05e6 0x11a42ae85590cb6))))))))) (q (q (q (q (q (q (q (q (w 0xba417a81a506ee 0x1f646da88d48eab 0x32d43c94757903a 0x1d5c3ca87a50f46) (w 0x338424186371202 0x7e410089950742 0x15744a6805303b6 0x1d542cd8b630ab2)) (q (w 0x3dc17a82d506ee 0x48c088811d0656 0x84435581a50062 0xe2c7078a1286ef) (w 0x1d561b88177018e 0x2804352811111de 0x4742b682110cb6 0x10d41bb81a50246))) (q (q (w 0x3a0c707838e8eaf 0x98409b482f83b6 0x12e467681771b06 0x3ce4372898511de) (w 0x3dc17483bf1022 0x44432d8a01105e 0x232408e82f50e36 0x1a943ab812311ce)) (q (w 0x8441bb88550d56 0x158c45c4757834a 0x1d5e3ab83771233 0x2d42414c82911cd) (w 0x31c1c58189033e 0x47417988ef06e2 0xddc10886a5034a 0x38845b840c78eae)))) (q (q (q (w 0x1c6c50086a516be 0x196c0a488ef0ada 0x4743ab82f5018e 0x31e1bb81a50246) (w 0x2e8429d854b0311 0x310c46b42119b22 0x23ba2b6c8eb1192 0x173c2cd8de90422)) (q (w 0xddc0638b631e12 0x196c3558a010292 0xcac17482f305ea 0x694018811d0012) (w 0x12442508674818f 0x296c29241499be6 0xd742f185288423 0x388479a86950922))) (q (q (w 0x2f6a108c68d0422 0xd2c1aa8d450a32 0xbd43aa868d0422 0x196c53e868d05e6) (w 0x47415188e511de 0x31c0d281230222 0x180c5b282bc8423 0xbcc17a892319ea)) (q (w 0x280453e885505d2 0x196c71180090656 0x84406381a50246 0x33d41eb82bc8423) (w 0x13543b98c4486ef 0x2040de8ae50dc6 0x1f3446b87a708f2 0x383c40888eb1192))))) (q (q (q (q (w 0x3dc16a83a11f5a 0x20bc09182f50422 0x28041bb811d0222 0x694004865b1c46) (w 0x84617982e90656 0x3e0c34e826103d5 0x1f621ebc681166a 0xe8448588d51bca)) (q (w 0x8040ed84d5103a 0x1fec0408cb48943 0x242c46a88e30f66 0x128433a8637103a) (w 0x8040ed836f0742 0x128453785248943 0x5241a5834d0ba2 0xe241c78b871c7a))) (q (q (w 0x47416a8bff02ee 0x28041bb81110246 0xba4004865b1c46 0x694063821105e6) (w 0x2312250c2f50656 0x178e3ec87b3169e 0x29bc29083f9103a 0x3f1c4e885cd02a2)) (q (w 0x5247f980070152 0x444091811d1c7a 0x69417982e90012 0x12845008e0f05ea) (w 0x196c0638a7d0d1a 0x14dc34e40c78422 0x84434680c70223 0x2e22063c4a10bee)))) (q (q (q (w 0x1c0548fc71746 0x31c0c483d71fe6 0x12842fb838b03f2 0xcac17482f305ea) (w 0xc4012811d0012 0x196c1088a01034a 0x2d040fb8f10818f 0x1f84632414995de)) (q (w 0x1f84607418992ce 0x1a045e941a5831a 0x10a45ed41f78a8a 0x13745e481268423) (w 0xdd60ba837487af 0x128622b85811409 0x1d0447588290ad9 0x48404b82f505aa))) (q (q (w 0x38b22fbc0f7018e 0x215c50088ef0d7a 0x31c04b865b0e82 0x1d022fbc5f709aa) (w 0x38b447780c7012e 0x17fc2e18b0b0b3e 0x31c195865b0bee 0x341a04bc2f50b36)) (q (w 0x38b409b80a91f8e 0xc19582e90cb6 0x17de063817d0242 0xddc1a686050d59) (w 0x25347f981c70712 0xcac17482f30cb6 0xc2fb8769001e 0x48417a859b018e)))))) (q (q (q (q (q (w 0xdc46c286048eab 0x196c3aa86811b1e 0x17dc3b4817d001e 0xbd42cd80c70006) (w 0xdc44e047558242 0x166c2fb875515ea 0xebc60945f785ea 0x1a943378ebf1e6a)) (q (w 0x17de50085f68eab 0x23ba04bc65b012e 0xa1459a894d03e2 0x25e063817d012e) (w 0x5f4581865b0bed 0xbd40908565082a 0x25e06380970d1a 0xcac17482f306ed))) (q (q (w 0x31c32d8a01001e 0x124a04ac0c7012a 0x2541d0417d894a 0x6c401380f0812b) (w 0x1744302854b0d5a 0x196c500867717c2 0x5162a6814481e3 0x385c32380f107ae)) (q (w 0x5d41b9835d00b2 0x28040078003172e 0x2f6a02cc6810cb6 0x19bc7848605050a) (w 0x3514340842b0d32 0xea41d781cf0d5a 0x3c00183d71f5e 0xa1439240f18d02)))) (q (q (q (w 0x23a45a288d682eb 0x22c40841b19022 0x5440c288b90362 0x5d42958eab06ba) (w 0x25415180591a8a 0x25c34082f305d2 0xdca02cc2f5018e 0x19dc02c83550d7a)) (q (w 0xcac17982f501e2 0xa8c32d8a01018e 0x2c9202cc095012e 0x16447740f1897e) (w 0x6c63de81a880b3 0x1056093903b1601 0x280448a83891c1e 0x19d471583af1e62))) (q (q (w 0xc04b80590362 0xbd417982e9018e 0x12966a284938cb6 0x181409b86f90d59) (w 0x19dc2e685d102ea 0x12942a4896d09e6 0xbd402c84930d02 0x25c063800f05d2)) (q (w 0x254151865b1402 0x154c0788b8080b3 0x18142e7837306ea 0x10ac0e78bdb0d5a) (w 0xf5c0d484a907e6 0xc65e86750ce6 0x3c632d8a01001e 0x73e620817d0ce9))))) (q (q (q (q (w 0x1052249cfb100b1 0xebc48a894d0402 0x196c0d886751c56 0xd34078800305d2) (w 0xa8c02c83490696 0xbcc0638097012a 0x303a04ac49305ea 0x6a433a40f189da)) (q (w 0x1641b880948353 0x3ce44ec8a8280b3 0x6262ae8188812b 0x1ab46f98445024d) (w 0x6a4714891514aa 0xd34477865b0aba 0x31c04b80590006 0x6c617482f505e6))) (q (q (w 0x2e3453684170b35 0x49c48a88ee8693 0xe2413080a90692 0xc17a84690362) (w 0x31c04b805b00b2 0x6c617982e90656 0x308433b89cb1b1d 0x80c6a281431da6)) (q (w 0xdcc7c18375030a 0x5dc340865b1402 0x80a0c2c3710716 0x215c7df83d7028a) (w 0xc0c2821d04c2 0x1a0432d8a01001e 0x5161b8838b02ee 0x49c4b6853718b5)))) (q (q (q (w 0x15747148915182a 0xdc40bb8e0f028a 0x16c1bb81b10d02 0xcac17482f305ea) (w 0x25c063800f0006 0x16632d8a0100b2 0x16e40a8a0d0f55 0x114204bc4c513cd)) (q (w 0x103404b8067085e 0x3c00183d70752 0x31e0e28f28812f 0x9c112821d04c5) (w 0x31c1c541459be2 0x31e1b688ef028a 0xdc47d080591c35 0x23bc06382f50d52))) (q (q (w 0x25e411e8f4e818f 0x34b46fe821a828b 0x27fc1b58ddd050a 0x51435586a51e9e) (w 0x3c6a0c2c6a91966 0x1dc13280c300f2 0x80c1d183a9162a 0x38fc27d812714c6)) (q (w 0x3e6c261863f06de 0x96423488570ce6 0x61410f825d048a 0x25340ed81c910aa) (w 0xcc407b822b1676 0x1a944dc8145004e 0x31c7e186a91966 0x26fc6968832830b))))))) (q (q (q (q (q (q (w 0x2cec0a2818506e2 0x3f0c65989b90662 0x23b406386a90d4a 0x390c722805c818f) (w 0xa320a2c6ab0d4a 0x35c415f8aa71252 0x1aac35282c9047a 0x6c608188d4830b)) (q (w 0x224c3fd898b1039 0xa1608181bc84c7 0x23ba174cd6f11dd 0x31c0c28e7706fa) (w 0x159c46442f385d2 0xdce32488ec8693 0xdd647786a50d32 0x2b343c2891911ad))) (q (q (w 0x39dc179837486ef 0x61606382e9030a 0xba612c8c031ae5 0x1d52179c4f10d52) (w 0x18f4734827d0ba2 0x1a941998d730986 0x3d3c7b28185004e 0x23bc06386a91966)) (q (w 0x235c57288ea86eb 0x158c3e688c91022 0x1dc0618079015a 0x32cc0e48a630406) (w 0xe3c0ed84d50d52 0xea41d183890706 0x9c0638f6509f6 0x31643bd4077830a)))) (q (q (q (w 0x23a4414860d04de 0xe84354888711d6 0x2b616a80c7030a 0xd842788077170a) (w 0x25f203bc0c70712 0x3df403b84c3015a 0x3e2431b86471d0e 0xd841ba82431a82)) (q (w 0x3d9427882f30712 0x31c0c28f4f11de 0xd2203bc6a91966 0x3c1c56688b90206) (w 0x147c78b87a6815b 0x9bc2b588b911de 0xbce167838e8187 0x244c05687a703b6))) (q (q (w 0x9c3e680c31022 0x2b043f740c384de 0x2324489878b0f4e 0x235c2b285611022) (w 0x1c6438086bf0186 0x1f34137886b0e2e 0x254475240c3804e 0xddc1c486e70aea)) (q (w 0x80c3d38e8306fe 0x87435586a516da 0x158c45c808b110e 0x232408180c70742) (w 0x1f342b288110ac2 0xe221a4c185004e 0xdde16783759096 0xbcc741437f8692))))) (q (q (q (q (w 0x1c6435f80ad03b6 0x1f340da81650686 0x10561678c78881b 0xccc0af822b1461) (w 0x7940e480850fde 0x22e420a8b6d0f4e 0x235c20688110ad6 0x1aa406188e906fe)) (q (w 0xe84443821d004e 0x1542061c0c7030a 0x3f1434e842b0c8e 0x123c47488ef0aea) (w 0x79446b88b9010a 0x1aac35285650ad6 0xdfe16787a706c2 0x2c74295869d11dd))) (q (q (w 0x15d437183f90f1e 0x1aac3528c75015a 0x20440ed80270f9a 0xe84443838b06fe) (w 0xe2416780c7030a 0x3cea056c07706c2 0x22e446488e903a2 0x235c2b185610692)) (q (w 0xdfc4088081015a 0xe240ed82cf0f4e 0x1dc1d083610716 0x9c3e680c7110e) (w 0x3a0c59940ad830a 0xddc0e8c1b50f4e 0x8ac0c280270742 0xb5419880f7065e)))) (q (q (q (w 0x1aa403b80ad0186 0x10540e48b6c8693 0xb5419883491022 0x61435480ad0186) (w 0x1de4768077043a 0xcbc4ae82d50759 0x30e63a88d6815b 0x27e20e4c3611d55)) (q (w 0xdf462f434999c2 0x1a9447688ef06ef 0x3abc76e437f80ee 0x10561228bae881b) (w 0x105e10082cd071d 0x3142217c6651e3d 0xdc44a64445876e 0x386425044698716))) (q (q (w 0x61435644938286 0x131466944a59bf6 0x13163128b508987 0x86c1ad80312036) (w 0xb147c9827f062e 0x1a0406486031246 0x180c1618c9906e2 0x24441bc84548437)) (q (w 0x326418b835b098a 0x180c14086990586 0x61213fc68106e2 0x180c3408d8f1bf6) (w 0x129630184a4830b 0xcc46f8823d1bd5 0x388c5c944c58666 0x2f2c5758de116a2)))))) (q (q (q (q (q (w 0x8742348d571532 0x7c46eb44f197fe 0xf441078493183a 0x180c16284a10062) (w 0xe6c22c44938286 0x10a422b44a18732 0x27e4408451f88b2 0x25a46a7812c8aa7)) (q (w 0x245471481a914c6 0x3c005805f0aa6 0x2db40ed81c70146 0x8ac07b8a01048a) (w 0xe2a0d4c079005e 0x37ba2fbc3890176 0x1896574838f0536 0xa4049808f0e45))) (q (q (w 0x36c39146bd81b6 0x19ec77b8b948df3 0x7ec1008a6311de 0xa6c0064723801e) (w 0x1c8c574838b071e 0x1c8e5008d731092 0xebc53189210ba9 0xf5c33981fb0752)) (q (w 0x27ac2cb83170716 0x1be40078723043e 0x3f0c35e80db1402 0x2c3c14d84cc87af) (w 0x3f0c574838b071e 0x1ecc506881c8d7b 0x3a5415546f99e96 0x399c40b4723854e)))) (q (q (q (w 0x1bf44ae886b0686 0xa6c5c347258e46 0x201473f8b328eab 0x20414247578f3a) (w 0x1f6c3c987b50fd6 0x1da60fc8aec850b 0x2ba47598e8b170d 0x9645b647bd8402)) (q (w 0x2cbc4f4482f871e 0x1d52419c20108c2 0xe2c1c78ae90626 0x33847fc898a8eab) (w 0xd843f4880b19d6 0xe240ed81f903e2 0x202a425c881071e 0xe2a1a4c1f10692))) (q (q (w 0x804435ce8b0c4a 0x196c50088b9118a 0x17fc2db883291cb 0x18945a984f31b8e) (w 0x8041c5838f1d8e 0xcc40178a01082e 0x21aa312cfc30cb6 0x3ba419c65b1402)) (q (w 0x317418e84ad01a6 0x37ba069c64906fa 0x25a435c2d1059e 0x111c7a6408f811e) (w 0x12fc236818b011e 0x23e32d8a01024e 0x36bc3e688271191 0x46c44388e90fde))))) (q (q (q (q (w 0x215c3488cbd011e 0xe841448d411f12 0x37bc11e824504ba 0x21ac1c483610702) (w 0x20cc0fd81ed01a6 0x18944778cb7178e 0x3f0c198802f11ca 0x23e057865b1402)) (q (w 0x2ba47458eb31ba1 0x25e476890d0402 0x115c2db83d70665 0x7b410088b90122) (w 0x25c32d808f0eaa 0x2fc2ea8c5f0d46 0x3f8462e85f707e6 0x8044778313179e))) (q (q (w 0x25c32d808f0eaa 0xe0416783888123 0x280404881368513 0x1d5410088ef0512) (w 0x24604b865b011e 0x18dc47588290c19 0xccc0248d411f12 0x3fbc03c88c901ee)) (q (w 0x1afc50781bb156e 0x55c1a187190e2a 0x1fbc6d787cd196e 0xe241b088b9110e) (w 0x7b4477809105a2 0x76c0fd820103ea 0x280404782d50eaa 0x12605780970cb6)))) (q (q (q (w 0x80c27187250ead 0x30c677408f83b6 0xe84047813103fe 0x1e4650408f83b6) (w 0x7c46cf888711d2 0xb54115831f011e 0xccc41783a10662 0x212c45c408f8cb6)) (q (w 0x37c292808f0bf6 0x1a4434a83010d5a 0x215c1b083831abe 0xe841c48d411f12) (w 0x964122825d05aa 0x1241998331047a 0x22e2047c65b043e 0x4102048c1db0692))) (q (q (w 0x3b14804810f103e 0x1bf438187670d7e 0x149421983f90e46 0x36406e807314f6) (w 0x38a453187570026 0x8740f884e30b02 0x50c0ed80f70442 0x31643a38dd280e7)) (q (w 0x70413784910a4a 0x80c47481170242 0x24465b8073110e 0x1a5432384d50286) (w 0x215c1b083830d22 0x20bc1c48d411f12 0x964122825d0742 0x124115823d0486)))))))) (q (q (q (q (q (w 0x1ce04780f70cb6 0x7c47148c5512e1 0x2e5476684fb076a 0x88465b87591eea) (w 0x173c31e867b04fa 0x2ab41c7814307e6 0x39a413083890706 0x33ac7fc8adc8187)) (q (w 0x22e43f481f11016 0xd841c180c31102 0x9841c7838903b6 0x35cc16a80db1cd2) (w 0x23c07b80731f86 0x38a2039c65b043e 0x7e41c2408f83e2 0x8f412c882f0712))) (q (q (w 0x1be2061c21d043e 0x17ec462411783b6 0x19cc30e86ad022e 0xe246fb82610742) (w 0x8740fc81f1070a 0x3f0c07b821f1ae6 0x1cc47780c30666 0x41d2061c65b0092)) (q (w 0x13b446288b3031a 0x23bc0618a8112c6 0x88410f865b00e6 0x32dc4118d7280e7) (w 0x36e454440c39aae 0xf9c06186a70b32 0x25b425386930d2a 0x6342c38a650a8a)))) (q (q (q (w 0x2432061c38b12ce 0x2cac6b941179f56 0x30c25584a9022e 0x259c1c78d5b04b2) (w 0x23b4457821d043e 0x244a061c221121a 0x1d2208bc3a11472 0x28fa098c6030dee)) (q (w 0x32dc09883a11472 0xc066dc81168263 0xe2403c826507a9 0x8f416489fb057e) (w 0x2da437387010602 0x1a9c2cc8f530206 0x206c0ab81310d42 0x76c0fc81f10ff2))) (q (q (w 0x22bc57b87d70186 0x88410e88910f62 0x1cc461890d11da 0x19fc79740738092) (w 0x3aec4c588e10ff2 0x1c0c3eb86bf03c2 0x22bc08b808115ee 0xe8444888f70f62)) (q (w 0x30e4868cb711da 0x45e0fc8c6d1fe9 0x3a2c098c99f1ba1 0x16a412b8d1a8603) (w 0xc2417380b7016a 0x95e2c78345068e 0xafc184c22b0b51 0x24242c78603058e))))) (q (q (q (q (w 0x1b0c6a886ae8693 0xe405b43d583c2 0xf5c74983d487af 0xd241358dd1060a) (w 0x1b2412b826504e6 0x1b94373895d0ebe 0x22b441f892b0dc6 0x180c37b890902ca)) (q (w 0xd8c1d6425783c2 0xd263b9895d1dca 0x177c1fc8c2508b1 0x1b943af86e30ece) (w 0x99418482c487ab 0x180c372875f07aa 0x26a481143098b1e 0x29a44b683890662))) (q (q (w 0x3ef45a580f711a6 0x1fe412b80790612 0x242457b87d703c2 0x23dc7c887b1115e) (w 0x238425289051122 0x32dc2cd8c5711fe 0x273c47686f7022e 0x30e48680c30c06)) (q (w 0x1a7c2bd84a71521 0x32dc4e786f71342 0x95e4b3896b1d16 0x408408c83cb0e51) (w 0x15ec29b896d1342 0x17fc4b786990eb2 0x374412b89670d46 0x3a2c47b8f91115e)))) (q (q (w 0x32dc061881b03e2 0x4152061c90d11da 0x11e40f8881b0206 0x14dc0c688e11522) (w 0x2bdc3eb852b0a82 0x23dc48688ed115e 0x1a9c3508f9f0d3a 0x24247a988910cce)) (w 0x22bc57b87d703c6 0x198408b87f911ee 0x12bc8ed121a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9924645567924050935814),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,44131105699797611298676765),(11,75263934269716972233416865),(16,8539149479943677134524627072172039),(17,4564091869069705184797558127599756),(19,123160269013145),(25,1112489175263993910),(26,4665484109443757495728421985124487),(30,284758551601710761349782781978),(31,7969898747490334834833),(32,7822338328240803946633),(34,41210733358394200474602688936630419590),(36,999901384139743310),(41,15101321294),(42,139103322235068),(43,515044718053547161499015979144),(44,1121499123834839191),(45,569500175954271390537682780182),(46,1094496220117393614),(49,334876068980028794133103298337750535176386),(50,340322580814444516299464252236825613680843),(57,999901384139939918),(59,123160269086900),(61,76170960121819132957270033),(63,10035384578061885308935),(70,986376289995858059),(71,75263934283213475383754886),(72,62265620210306367422251030),(74,23879015370789649801011222),(75,2031761),(77,66498631741153310279942292),(84,76171514150201076277993640),(85,963870386419859607),(86,8458373926536556251937519608234043),(97,614092616614741632160980336784),(98,932341341543014542),(99,123160269119671),(100,1126003273486229651),(104,127242468005662085500534803),(105,626472924587286763429740871831),(112,9224322399742794809491),(114,329429556983314167756427346892381201023123),(118,381130874001031268042510108437476523778058),(120,1139547611433017557),(121,995394484165582994),(122,67103537386355034053369998),(133,5071211540862902251870775701504168),(134,12550840480),(135,5801348568476083368658189708288032),(136,1139548159779496124),(137,8634058098081557733406),(139,9335169527060629274781),(140,8818557091512426160270),(143,16913260759),(148,75566645434563581043130572),(150,1040450275608510671),(152,9335169492972412928160),(154,10035285495022195187726),(155,1026919683100868776),(157,693263046242609798072292769809),(160,837769598262837394),(162,133605629862103),(164,616563056637872153013479776401),(167,4564091871487261640088991546081414),(170,6161424207395743252494),(176,117570471193471488694116358),(177,1139533863712030888),(181,133055806062625),(182,4827743379320725077150993990475922),(183,747735733181356854138387128334),(185,32342123252361161951387662),(186,5071201634924477940059452520759435),(187,16980074672),(190,1103514964244193426),(193,981883686357368922),(194,9335160500617370591407),(196,76473745596118426648592544),(197,981886983952629915),(198,8412728724089973891266),(208,1013410532143865992),(210,626472924587498458454307758274),(212,338962115899874276707189382925864274092079),(213,121508719665298),(214,589328375662908828270603133070),(215,999886538786676886),(216,1135024755922116631),(217,1058448728715944075),(219,264946674384197307520698728462),(228,499745),(230,1896079222515712050),(231,9187586567271228268690),(232,67705454357161828902232086),(243,1042366670682198599163999010823),(245,5132024102819174781977622345949320),(251,1139534414541709485),(254,76472970819354881825120401),(262,873790146729820294),(263,873792345753075846),(264,9224462037171243163818),(265,4665508870660845252976502842327054),(266,1819482839713120290),(267,873791246241448070),(268,873793445264703622),(269,42041460305795543573492427317694357646),(276,107214464712872),(279,255035597287485055050755227658),(285,10847144907794660253702),(287,1544791302876028942),(294,819750800968704134),(295,1035923583082487942),(296,963148483613934191257938182154),(299,5030649191188042030432150246236177),(305,86447494099215538184257550),(314,262466865186225998015146319882),(318,1126035163149394115),(319,42041460305795543573492427318030024846),(321,76473745677183220008091801),(322,5801299032739517827561731825860636),(323,67102245961128243788775583),(324,16979959953),(325,1053937981860438154),(326,1053944578930204810),(328,1121523865665396924),(357,8781474434036165386382),(368,163425918870881067947998134278),(372,5132066198220860982979303063298217),(373,1107986125795147923),(376,70730425570672419254960207),(377,11611144337),(381,76473745663674068514472104),(382,1089973376620331187),(383,1089971177462849682),(384,1139547056912007328),(385,1089973376620322962),(389,76473487157030168680571050),(394,76473782521130672752828589),(401,11437499272096421175334),(410,616567893005251421927342776498),(414,2103163035775452594200),(420,69293554727897503060846328548946231325),(441,139104664420533),(442,15033827501),(443,139105000169653),(444,76473782489597777504911548),(447,15034212535),(464,1425454),(470,94906506713487256108621874),(482,15053002578592818323462),(484,1121523315976560841),(486,626473225785751020557198131346),(487,9076870067985376002222),(489,1139544312361312478),(492,963883583378350214),(493,41377130281449111746390438578101010632),(494,4827783005190447967763901791666370),(496,9187528013879472496808),(501,69521130730617819446427782),(509,225330477507074490447171829766),(515,1008885484522561551),(516,75264044999738604926918859),(517,102815948341393),(518,5050929125818863023243814822477969),(522,1094501715594895529),(523,15100928145),(525,981897982156300426),(526,41543283790825746581670934305632829578),(527,1053962173263995018),(528,1053962173398212746),(530,139103322235067),(535,127005875372207),(544,27808651491857247890653213),(546,60148302691345953974730774),(552,936862535504150670),(553,1139547611231699122),(558,14362787926),(561,616563056637872164008596078737),(564,136901748514976),(565,71939720181063231424790694),(566,5071152112789361013395944358772882),(568,225331384349017657608356577286),(569,2332692531074792741319984908681222),(571,1734183111707314012174),(576,3948017612972844769294),(577,4908912641186907637110631202816022),(582,9335174025162698457301),(583,3948013102774603866126),(584,1089988771796639890),(585,21102905567081440099462225583696609994041266929806),(586,76171514222288909436125344),(589,1139547611298799839),(590,616563056637867657661196656834),(591,1292596872448065618),(592,1071978770997993614),(593,963870386419859479),(595,76472970819354333613318338),(600,9224444000231268671661),(606,284752808613771781502900035606),(609,1035947224662728838),(610,9076825007796759421078),(611,1126035162746593495),(612,9113587888804125139090),(614,9076892559591878262952),(615,4665414777546453007189362027651104),(621,10551947467966604615705),(622,9187505488733838868674),(623,31131869222130632009891854),(628,6715326474797279764510),(632,22838739860950637920681507229112446604779686543527),(634,5132063721132041249219137762771097),(636,41543425789977706497502604660720369832),(647,1008893188419747873),(650,133055739748507),(651,626473226708304410220338454698),(654,9187577560622870315190),(655,8781650092016235233422),(668,9224493566767821938869),(669,9335079443522806939842),(675,5801338646820774734521412318781472),(677,9335079443521531822237),(679,255042247670868609510165127182),(681,67705675281236601356861454),(682,71939277553793147855814795),(683,4990022473165680938130738888556696),(694,599230686903766712624557211670),(698,9224444022772263690413),(700,166037463359530),(712,194620672491619),(713,194621209395299),(715,9187586552975228051622),(717,16242262243),(727,131407344902371),(728,1094502817254269082),(732,26297162157928485549760526),(733,1121525515335483579),(734,75566387121594256193806486),(735,136904701649097),(745,136355080093873),(746,128108541313192),(747,74962477686174994006343846),(752,450657932182771314001126359066),(753,76169927378906319505580058),(754,138004951490731),(758,1071985919367135402),(762,5050929127632362424119702314148009),(777,1139546511720079547),(787,15827824379233561034778),(789,9335174031760976265426),(793,4990022473165680938130737479221394),(806,9224489064268779978932),(807,1117027414004367540),(808,1135041812513849524),(809,86447346507248549999345755),(824,5071067922891243391419934925611090),(855,14351864145614343323654),(856,91282828532856873839616038),(857,126033542186047456325828627),(858,14942159955973048975366),(859,15089733908562725388294),(860,1842000837849972770),(861,529900602323420393603804086286),(862,75264708906865078371090577),(863,3514655),(864,3547451),(865,1747425245675192354),(866,75566497648920365718945964),(868,3481873),(869,3514641),(870,3547409),(871,1769943243812044834),(872,1787957642321526818),(874,3449113),(875,3514649),(876,38884340952089902338576044580126580750),(877,3416349),(878,3514653),(879,3547421),(880,3383583),(884,1121531563521794201),(885,3547423),(886,1805972040831008802),(887,3187043),(888,3186983),(889,3318109),(890,1824004033674281026),(891,1139544312361238711),(892,623992508823179557684948238358),(893,711649014735487006),(896,3481903),(898,3547439),(900,2029367053930761338902),(902,3547447),(904,579418204928168571987936632890),(905,2744635),(909,16242229475),(912,1035908187906162790),(913,91282533168778908682018854),(915,702641815480746012),(917,1837514832556392514),(918,1121531563521876121),(919,123707676033181),(920,619038936716429399463579328666),(921,3383631),(924,8486430102296889712670),(925,3514703),(928,1013412732509347982),(929,4908793782014780249806556933390362),(930,3514711),(932,9076888057641786794153),(933,2842911),(936,3514715),(939,4340896216634249965713469686988832),(940,15705358563),(941,16712130787),(943,3449191),(944,3481959),(945,34760565381073707878506575),(947,3416427),(948,16980385949),(949,75566055066678583721443484),(951,16040878255),(952,136355885244595),(953,3416435),(954,1008893738108371002),(959,5071218968200906540776716456509634),(962,10551893412126692392977),(963,42041866003513681802909202410590601360),(964,8523422686684984516783),(965,26296350451642499535708185),(966,8781663602815117344928),(967,3416411),(971,73451061959058199235788944),(972,774704907479539853),(980,810742502202146832),(989,810742502202212376),(990,1139545960755912849),(1007,8781650092566124257351),(1008,75264044999737504878420162),(1016,810742502202245148),(1023,12322906983029065572431),(1024,76171514222288910174331060),(1033,581899828622088310364711403550),(1042,837768498281513018),(1046,963869287847886934),(1047,95668720107664),(1050,1121529913046163637),(1051,8301998703555919413271),(1052,1532661681086084136207120090305598030120410159588342677518),(1054,75566497644411818020651146),(1056,27808651527870649867649038),(1058,138550546104488),(1059,138005421293784),(1060,1108019114768318671),(1063,133606435250398),(1064,1089987120515678387),(1065,12765561280206010277917),(1067,136904768684215),(1068,238047421874190),(1069,609133602681357529796647903370),(1071,9335079424828491792552),(1072,71939572589096243238879400),(1099,188030850195478),(1104,71939572755750322387411149),(1117,7018293137742753272594700620652575),(1123,8043744286519219970071),(1125,74357461328989128276500655),(1126,5801338663746843266007961497813024),(1127,626470808081834385219975282890),(1159,1026942225639678146),(1160,8781650092016033931406),(1161,1360112928807968785),(1162,136904298651801),(1163,2941231),(1165,8486213921819200970767),(1166,86441553801710807428620317),(1167,1026940026280878283),(1168,69823878775441777262977166),(1170,1360143716006092842),(1171,23878461864879699215491094),(1172,137454927306947),(1173,10551947470165694996494),(1174,1360145915297783822),(1175,91282533294896197566447630),(1176,7637848342013284106256),(1177,9187586561224450891945),(1178,40213650099796456753215302620631228562),(1179,109962371203209),(1180,9076798001593903030422),(1181,1126029111271481483),(1182,1094461577984000030),(1183,123705729663118),(1184,7490080713748104462364),(1185,619038936716433916809383772314),(1186,626473226154857061359633514649),(1187,136904768675993),(1188,12684861498),(1189,1126030764230295767),(1192,3481935),(1193,74357867202416739345809574),(1194,355825055646957582),(1195,3449143),(1196,133053592019058),(1197,2842939),(1198,3416379),(1199,2580767),(1200,1504245710949048351),(1201,1135009372759654556),(1202,74357535124988017411162262),(1206,9335079445721964413122),(1207,139104999932077),(1209,1094495120471548102),(1210,76472970819353232557736090),(1211,233649375330318),(1213,1126021967399051459),(1214,118209782366358),(1215,2810167),(1216,139105000005852),(1217,626465670036407043956284080288),(1218,3449175),(1219,4665414770292824302502204343287850),(1220,26599578080260235488083990),(1221,10551803340134145040398),(1222,76473782579687913336504500),(1223,10588949044705714552854),(1224,1040432130981970062),(1225,1013431976446206097),(1226,1121530462735163553),(1227,2810191),(1228,1508754259519782934),(1229,76171514204267911507796148),(1230,8781523974182225010827),(1231,139099966382240),(1233,1121529912374952103),(1234,1121531563521482921),(1235,1121531563454824629),(1237,138550546145326),(1238,8781582520977380950175),(1239,1071952929722867854),(1240,139105000005820),(1241,8966189605742343676070),(1242,8191142586633432547467),(1243,1139547611433165016),(1244,137451504287917),(1245,1126035163082170546),(1246,1139548157229023386),(1249,1108007568553828502),(1250,932341340804694166),(1251,18136064262251954405949466),(1252,18136064257745605194104854),(1253,1076488417939357864),(1254,133606435250346),(1255,1139545961628680411),(1256,1126035162276831439),(1257,2842967),(1258,71939609662749818444439694),(1259,1139547611231748312),(1261,2914900833214291689489),(1262,2941271),(1263,123705729638542),(1264,1121531562716569815),(1265,136904768684247),(1266,5801279234161443803774831741747232),(1269,1107989424464371878),(1270,26599578080260235488075790),(1271,32342123337914710390685710),(1272,995414275643351176),(1273,8929260079443331440723),(1274,1108016365720592550),(1275,1126035163082170578),(1276,1734165097308804530190),(1278,8486340030308973068315),(1280,16712122597),(1281,11342684305),(1283,7896044218846057586715),(1284,5111788741284577579848911296086199),(1285,19949452987168099316097063),(1286,1734183111707314012177),(1287,3449203),(1288,287236849089221411937397956634),(1290,1126003273485410347),(1291,16624574905800796888285198),(1292,23879015370781403396653070),(1293,163423802844818827630396653574),(1294,264939117601768096700259516422),(1295,878300895263449260),(1296,16576725078),(1297,136905774481494),(1298,16576823382),(1299,999886538988011662),(1300,15101034655),(1301,8191291231260732743815),(1302,34758831188952051322503190),(1303,1053944579265749130),(1305,139104999931965),(1306,1139539913844965591),(1307,40878690055532223673226279792986652828),(1308,1117021362932006955),(1309,1071950180943773742),(1310,916152101820617309772573466722),(1311,1734183111707314044945),(1312,1139548159443116093),(1313,16577724599),(1314,136905774252086),(1315,75264155540571663633629322),(1316,70730683825120790760251596),(1317,1126036812014010583),(1318,3481963),(1319,1126036812618096810),(1320,1071960626908471438),(1321,9224430486133851545739),(1322,616568497431263240245877539005),(1323,72241730450702581410390176),(1324,11585073225236054728730),(1326,135796867489878),(1327,1126021967331745946),(1328,123705729695894),(1329,963857191877664907),(1330,9335065933273680707744),(1331,609138438827357851027225297031),(1332,9076811512392650924182),(1333,11437373169657520111647),(1335,8412728729038447247554),(1336,1139539913844965559),(1337,609135416291474911569611686038),(1338,74357129233564152391491731),(1339,86446239720617418101612566),(1340,8191345281055143190687),(1341,9187505493132019597506),(1342,1108016365116809403),(1343,8412710709141372993730),(1344,1121531561642369184),(1345,12322780866295170981919),(1346,1071985919098699963),(1347,99517480566928),(1348,589330189051624734467613622470),(1349,67103389839423492452515999),(1350,8154442781860312883387),(1351,1013431976446238880),(1353,139104999907541),(1354,626469901608830602032426057922),(1355,86441553675596823252877329),(1356,1126002722791047322),(1358,1417376),(1359,1013431976714641568),(1360,1049436031634735248),(1361,8597196170325097259168),(1362,76171514222288910039802023),(1364,616568496988527868379363991702),(1365,9335110969269954388122),(1366,139104933011672),(1367,1013431976446263455),(1368,1139544861244612796),(1369,6715398548333900587023),(1370,9224371956382669840538),(1372,75264709082526907604025542),(1373,27808651491856696322809878),(1374,1013431976714674321),(1375,1292566082363932698),(1377,75264709082526907604025494),(1378,619040749994482874311962640588),(1379,16926990841650492131688462),(1380,75566792940958327749861581),(1381,9224358428539813773471),(1382,10551947470165694996502),(1383,12617752729),(1384,136905574121703),(1385,8412728726838417309849),(1386,104576031414278396255133725),(1387,136905574113449),(1388,4827795386404672313381509469323434),(1389,1126034609567867050),(1390,10551803340134145040406),(1391,711654513233231905),(1392,139104597467356),(1393,9298280542509078560870),(1394,284753715345052483775252078606),(1395,26599578080272879938953242),(1396,11342708881),(1397,1035925232752582790),(1398,16979853469),(1399,8412728729037172129949),(1400,8043708236831480209423),(1401,12550643865),(1403,9335079445721024839833),(1404,9076798002144061571207),(1405,8929034874177088266354),(1406,15101034649),(1407,4990042282019735149658621567631554),(1408,1121520017039089872),(1410,10551929453568162258970),(1411,135254091686035),(1412,9224444022773874245707),(1414,111829881547431942942285874),(1415,9076888059291255627942),(1416,139104933011676),(1417,94904624852840169098043423),(1419,4766935778193287541307972288839874),(1420,8929282601297611768013),(1421,128108541313191),(1422,12765561280205473407007),(1423,123709555318943),(1424,616563661100750440629039333570),(1425,4827723572280133427078788876992646),(1427,11437373169657520209951),(1428,819754099772031030),(1430,1441853),(1432,76473561196233334439125186),(1433,1734165097308804530193),(1434,139100771664026),(1435,4848045606543512018621520267100306),(1436,10551893412126692425745),(1438,2914900833214291722257),(1439,3357676760020258340878),(1441,1139548159779446972),(1442,264946977058585738679398121486),(1443,981886983818403975),(1444,2914918847612801204241),(1445,10551947485558790660121),(1446,100067437764751),(1447,2914918847062709837841),(1448,16980345019),(1449,9076834012796655378606),(1450,2914900832664401690641),(1451,284753715160549037883389132806),(1452,9335178534809304006837),(1453,1292583676697788442),(1454,9224480055968940105941),(1455,71032804635587153480974523),(1459,3691784811453211507453265604501529),(1460,10551929440373620023313),(1462,95668787216528),(1463,1126035162545266895),(1465,8966158075594867597478),(1466,5132063721132041249219137427275970),(1467,3039579),(1468,76473634983210179100418262),(1469,8486322008206566809616),(1470,9335178537559559733465),(1471,609139647531830052522932469958),(1473,133606435250378),(1475,1107984476393537704),(1477,9076870067985174831270),(1478,1040455773166624934),(1479,75566977521002251280015530),(1480,1089975025887764626),(1482,626472924476817994562208809111),(1483,1058449279075721355),(1484,619043167846122103570580537546),(1485,22473286366336627954714629382163871494015464636550),(1486,1139548159443640499),(1487,619040748739955635969806680235),(1490,74357867130350348141207753),(1491,73148535482366097423524041),(1492,1666447868389384242),(1493,128104782889104),(1494,41543283790825746618586944853128102092),(1496,65289816489413132611166344),(1497,9224385467731911721114),(1498,9335110971469380444348),(1499,609138438975003871658447847592),(1500,127005875232903),(1502,1139545961427427550),(1503,1126036811812757726),(1504,29922832695026112912244742),(1505,626468692609219500911581560987),(1506,71939720181062681064751242),(1507,16979828881),(1508,9187505488733100589209),(1510,9335124487215729164461),(1511,1139547610493149365),(1512,1071985919098839245),(1514,199018785882147),(1515,8539466439748039542110470267093014),(1516,75566792796825545340256426),(1517,1126032963521822890),(1518,1121531561642696905),(1519,1135041812513849533),(1520,136904701575337),(1521,1121520016703463627),(1522,623997044508990751048541569224),(1523,609139647642510516965189779654),(1524,616567287878222798614584524998),(1525,9224371956933029609619),(1528,136905506881717),(1529,76473745663674071131947202),(1530,10551785325185745502233),(1531,139104597303516),(1533,12765664862997775466522),(1534,1121529911972421813),(1535,12550799533),(1536,8966153550553756868782),(1537,1139547611231731889),(1538,1044962122311327951),(1539,338960786732782679446265205698814614823116),(1540,3858174575320573175026231090745391117251067910),(1542,1121531561642729653),(1543,1139547611432943829),(1544,76473745672681269380055234),(1545,626473226929633823804744073410),(1547,34758831188952051053969430),(1549,74357867112334850120081609),(1552,1008927827197239452),(1553,10551929453568162258958),(1555,819750800968704143),(1556,145655974775378963960345192913069351870481),(1557,1026942225639629000),(1558,71939683485758758525157544),(1559,1121530463339176105),(1560,75567051312482144940105938),(1561,8265118743802924302488),(1562,225331384312115152915699851293),(1563,86441553801713007995387935),(1564,851282596369686674),(1565,103365905473693),(1569,34760233285634986286137366),(1571,12618090910408166268950),(1572,12618090910408166268998),(1573,995415378242396298),(1574,8191340757661487718547),(1575,1562796904956870678),(1578,837756402579759239),(1581,9187568539678377894089),(1582,1139547611432943797),(1583,1139548161389854901),(1584,1126036812014084318),(1585,123709823770769),(1586,626472923923402159352547131552),(1587,1139548160987201717),(1588,9261310487122358526118),(1589,708169710489145041243779358748),(1590,12148015261),(1591,166037933047822),(1592,1139546510176166061),(1593,1049465169229701254),(1594,579423644061276083556872216608),(1595,16926990841650492131713038),(1596,11812462737),(1597,1040428282691272873),(1599,1126003273486385299),(1600,10551947455322220896270),(1601,1103514961828012178),(1602,986406526565638286),(1603,8191322738864864575623),(1605,135255702593743),(1606,1292565532004139034),(1607,609136020754357694537386868879),(1608,4908912643605091533929092813848726),(1609,1094498968963571890),(1610,69823804979453883109982342),(1611,127005875363990),(1613,74357719596934551815241902),(1614,1053965470589640747),(1615,1076488418610503848),(1616,32340979549720044529565710),(1617,370238182395715762789137877871157315747846),(1618,1612351895698726950),(1619,75566645434563581110247594),(1620,4990071994997422689235071879233670),(1621,1139544312361238743),(1622,1139545961427353775),(1623,111829918476942290041921591),(1624,1108014715849269435),(1625,2015461),(1626,2353044267738901761540322769477646),(1627,1139545961427353807),(1628,1108011416844623974),(1629,26296165930156367955615758),(1630,134706416558269),(1631,26296202859679909463449614),(1632,4827792911128909064962135377150123),(1633,9076870067985174356103),(1634,2353044268041280957057245622231069),(1637,963870386017198219),(1638,1117005966949605391),(1639,5132066198221340778491746876465304),(1640,626472924550586951510668148888),(1642,1338767791695608632886698029719558),(1643,9335174031210683580598),(1644,1414228693244788762),(1645,510087517066008437640422227994),(1646,609138439011874827515152629926),(1647,711647911263723535),(1648,927828394320977935),(1649,1058469622188712090),(1650,1035951071811723303),(1651,138555176984791),(1652,67405658187815295420448921),(1653,7600896314770914394139),(1656,1089970077414260850),(1657,1026919682966675591),(1659,8191142586633432539271),(1660,190770569625614),(1661,71939498793112749145948328),(1664,15100747837),(1665,810742502202261534),(1666,7158151948349799022735),(1667,609138438938087858917432672390),(1668,74357904095905436520726694),(1670,37221467092991114840263529691701567505),(1671,130873082864690599911743510),(1672,344407298607780551678321841353069277331660),(1673,1139539913509036205),(1674,990906280989515915),(1675,9003105614084372316335),(1676,5071191731404422051056871242154126),(1678,846824135369716858559388114966),(1679,1504261105521385486),(1680,10967185759475759808119260886929063945),(1681,4990074470878829569701709027106950),(1682,129207784399023),(1683,9076856557736384053414),(1684,36890255539784608810526375036708798598),(1685,564568668182832005451393261713),(1686,6936818040514165268627),(1687,75263934269717522324832431),(1688,8486321992267675230262),(1690,1135028616763613340),(1691,76170628670473784838586524),(1692,8412728724089973784721),(1694,9335174024060367970472),(1696,1121531563521917095),(1697,76171514222288910039810215),(1698,139102986404027),(1699,1139547610493452469),(1700,231454110433318),(1701,12765628834750780792858),(1702,75867733006663441303593126),(1705,3800421135786149535758),(1706,104878595014158172287361079),(1707,1126026915335495863),(1708,136355079921832),(1709,11745435808),(1710,999917327058469023),(1711,134704335896755),(1712,128108541386920),(1713,117112015798416),(1714,8080547694432385982598),(1715,1135035755065368651),(1716,287236849089221411937397956637),(1717,4990049712078043866604762501333186),(1718,16979984557),(1719,16979976365),(1721,9076888057641786835110),(1722,1134993977986187297),(1723,9261355500028149792934),(1724,1071984816164249742),(1725,9224493566767822160050),(1726,1121518367436062921),(1727,139104933011644),(1729,135255501307993),(1731,1126033513009365167),(1732,564568668182809485254904529056),(1733,4624946526731039330177480918401192),(1734,11342651537),(1735,1139545961628680379),(1737,136905573990583),(1738,26297051477451398841573393),(1739,128106460790951),(1740,75264635309063060177043639),(1741,13208332675371715977263),(1742,71032620132114319019442344),(1744,609139647826833824369918460072),(1745,1135033563759697991),(1746,1121530459916198055),(1747,1108007568620937302),(1748,1121530459916198038),(1749,1139547610493419733),(1751,88521289482256),(1752,564568668182818492454092210336),(1753,1121518367503048790),(1754,31133049944347491539558417),(1755,8302034749398724493456),(1756,75566645434563578895384748),(1757,8966176092741350858926),(1758,16979845277),(1759,12148007069),(1760,56826586133326016416737911357667622918),(1761,255043154365291878823684751370),(1763,1121531562716274869),(1764,932341339932188702),(1765,76171514222288910174052502),(1766,1139544861244530869),(1767,1035926882221416550),(1768,136351522848936),(1769,103372086810108647520796694),(1770,12765628834200420999194),(1772,13355924648408021327914),(1773,71939498833651193173369000),(1774,9224425981984200106158),(1775,139103322202299),(1776,1035937327380496551),(1777,1094478076094857386),(1779,15101034641),(1780,124806650757288),(1781,8412557571359201657000),(1782,1026919682631073959),(1783,8412526040113757872262),(1784,12550791341),(1785,1135041812513841332),(1786,9224214310602556170407),(1787,12617900201),(1789,1126035161874030767),(1791,9224430503177825673370),(1792,386576056282925219763169146799176911298566),(1793,133602945155238),(1794,1126026915335561391),(1795,136904768757975),(1796,123313717512992249975685145),(1797,616567287767542334172327215302),(1798,1126032963521560651),(1800,609133602312278519937892507792),(1801,133603213631623),(1802,74357350463871052976283783),(1803,139104597016763),(1806,9335169527058145960116),(1807,619036820284448719183235235996),(1808,1139547611432984789),(1809,135252212310151),(1810,136905708150985),(1815,846779546565165203),(1816,9224430507025579237546),(1817,76473561128674390548431036),(1818,118210050842771),(1819,1108012514208530607),(1820,75566645434563581043155150),(1821,10588949045255738941466),(1822,76171514222288910174052532),(1824,86441406101644783734988825),(1826,1126033513479069903),(1827,1135044011537260713),(1828,1013431976445943961),(1829,15100936345),(1830,75264561540101164989128865),(1831,11437499272096421175318),(1832,1139547609419407541),(1833,1053941280395296874),(1834,1026919682631098536),(1835,927840490828922958),(1836,708166385832406592823859871770),(1837,1058472920924774583),(1838,981870484633411611),(1839,86446239585456102966550542),(1840,139100771729578),(1841,3039519),(1842,1292596872448065586),(1844,139104933011688),(1845,1008926177123721291),(1846,264946977058585753522872246294),(1847,16980541627),(1848,8929151952371149299727),(1849,963853886832238615),(1850,8633913996085943459883),(1851,123157383315624),(1852,589330187723269991831885373575),(1853,711654509138894875),(1855,7896044219949998620695),(1856,963870386016215063),(1857,1008893188151312417),(1858,32342123247850964247633937),(1859,1089995916877160617),(1860,1035926881885814886),(1861,16980025504),(1862,31131869208611586052374542),(1863,31131869208611586052374545),(1864,4665414770292676692496626244509728),(1867,1117019163639275559),(1868,10551803352778528759833),(1869,1094502817254269129),(1870,1094495120404390089),(1871,139104597467229),(1872,5801279234161443803717103689916438),(1873,1819518574713471015),(1874,183632065585166),(1875,1008919569383022607),(1876,2914797253721464234006),(1877,1540129),(1878,3948013102772724670481),(1879,136905708314840),(1880,91282533493058972573622286),(1881,139099832058001),(1882,1504258906229694478),(1883,1126033513009389775),(1884,10551749296938616569873),(1886,123705729695886),(1887,67708074123674889355853998),(1888,12766061180315008196639),(1889,69823805015486530030190735),(1890,708167595791243854139286085654),(1891,1013428677307007121),(1892,626473226929453661676230836394),(1893,1396207697397170198),(1895,12147990681),(1896,589330189383521995011975905449),(1897,122607224758425),(1898,792729753094307879),(1899,15101034653),(1900,616563056637872157412197679264),(1901,18136064199188363872485390),(1903,1013430876397371481),(1904,626472924476863032754888368298),(1905,564568668182832007651624870082),(1906,13726043985930529177650),(1907,9224385467731911786650),(1908,1126030764497526827),(1909,68917073752787108832157841),(1910,1139547611231649980),(1911,15100936351),(1912,15975398314778928013338),(1913,11812462745),(1914,1121530462131003561),(1916,616563056637872157411526312093),(1917,626466576952141681112974074010),(1918,7504776311600451284117091019718690),(1919,9335174031210683621558),(1920,614088083290564102879995879590),(1921,9335174031210213810370),(1922,139103456174248),(1924,9076888082933775646886),(1925,10035357556464658030606),(1926,11745468573),(1927,747790141595337887556823277582),(1929,626472923923402159351607328913),(1930,3947873480190233624590),(1932,9076870068535265902663),(1933,14206428078128464511811598),(1934,8781582520977380917383),(1936,7018312956572696246439134701535258),(1937,932341341543014539),(1938,626472924587498453506169782441),(1941,609140555001048095380328571046),(1942,7018312956572696246452328841265178),(1945,86446497957022803459268662),(1946,75264709168096400438378648),(1947,711652309847171095),(1948,10551893420373096783894),(1950,139103590383803),(1951,1139547609889439925),(1952,139103187992764),(1953,136904567415000),(1954,1139544312361263319),(1955,10588949062300115591190),(1956,4990062092083231716626004968849575),(1957,1135035761440448555),(1958,9076671883207922237574),(1960,1089998115900416169),(1961,16577388630),(1962,8043492070650799079567),(1965,74055635715979087561023695),(1966,1108016365787996355),(1967,6493519649415601799182),(1968,981871590655615111),(1969,5132066198220971798553383610515625),(1971,10552262773819811782673),(1973,12550774944),(1974,73148240181321486027882666),(1975,1139514072368586931),(1976,7017998476881165118530817162952710),(1979,1121531561642533045),(1980,626473226929714892996418748604),(1981,111829881506892948957519927),(1982,8670987650767506587822),(1983,75264229480686291741327529),(1984,34760233245086644238106650),(1985,1026919682966642856),(1987,13208386729563971313711),(1988,1139547611231731879),(1989,7505387856700126030734667175772187),(1990,16980074656),(1991,1040455773703184544),(1992,139104865460392),(1993,139105000128693),(1994,86447494099215533822181390),(1995,233649375363086),(1996,1734183111707314044942),(1997,9076834015545770000558),(1998,1139547610694869214),(1999,1139547061408850093),(2000,9335160489621985788054),(2001,139104530202811),(2002,99517682008208),(2003,7600896314764337471503),(2004,1121525515335483611),(2007,119310837670039),(2009,8043618117555973234715),(2010,39050595893327641797082851960861999260),(2011,8043618171433854951451),(2012,16443154608),(2013,134702322532496),(2014,86446239585456102966550550),(2017,136901480038566),(2018,139104597401773),(2019,131404190294170),(2020,103366241140880),(2021,139100369043600),(2022,1053939631262097546),(2026,5111736737223424341354503775911968),(2027,5030594721826571809189574948880528),(2028,619043168325764470534365855882),(2029,1134992874111721499),(2030,68009678195595015816872070),(2031,8043492068451037167649),(2032,16980025520),(2033,10551947454772330766350),(2034,708174850526816272957429399599),(2036,1008892080652804121),(2037,1089975026223218802),(2038,340322580692757486922289767791000758681760),(2039,10551803339584254976022),(2040,564568668182777957857818312857),(2041,9298280542510018601129),(2042,626472622208456089757241573533),(2043,15100977309),(2045,8928926776787827171359),(2047,5801308944722386652897029327806496),(2048,589326561720659966882386935942),(2049,71939277553791499863572624),(2051,981871590654828571),(2054,139104999973021),(2055,5071132296076145141132414640382086),(2056,619044375517414482606177001647),(2059,1126029114627285199),(2060,131403921801366),(2062,9335052420824926757018),(2063,9335110971467836547242),(2065,9335142493365619548306),(2067,856725236946700783730016108570),(2068,381150314203858537680971371703100139249674),(2069,9224444022774075703470),(2074,74357867143861147023302857),(2075,1071978771065200835),(2076,1108007568621101251),(2077,9187586549128481046672),(2078,76473782552656969723486423),(2079,54408008319311270918627343),(2082,8043492070644355678235),(2085,68009973379528992322863238),(2086,75264745809362625142096042),(2087,74357129233564152391934153),(2088,9224480055966859477174),(2089,1126030764498788554),(2090,27808651527885493341773846),(2091,12765561280206010277919),(2093,1135026963334258715),(2095,138553566372055),(2096,4990022473165680812016753370611795),(2097,1134986276236419087),(2098,355825055646957585),(2102,1126035162545242287),(2105,95662813470735),(2106,75264044999740253590274205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1640690 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4152184c69d1219 0x14ac29b88e108f2 0x7c440d81030612 0x78c12b8dd11d16) (w 0x24243fc8af70fae 0x3e443d888af1ea6 0x45c350889111ee 0x23b448680c30cc2)) (q (w 0x30e03980491186 0x2e3405082b102d9 0x50c17585d50926 0x31746d48da507e6) (w 0x3a2c3248bcf1fc2 0x32dc37b859b1f96 0x327c55641178cb6 0x196c2ff8da11cd2))) (q (q (w 0x113c44f890e82db 0x19bc34f8c2b0afa 0xcc44ae8cd884af 0x1fbc0d486fd02be) (w 0x9bc0f2851f054e 0x23a446b8c75076a 0x196c5008887113e 0xbae11581db0742)) (q (w 0x7c42c190010319 0x364c347864705d6 0x1ab450085b704ae 0x3f2c6b9824b139e) (w 0x32dc37b859b0792 0x182425a42578cb6 0x203a175c3471cb2 0x177c1758e7b02ae)))) (q (q (q (w 0x43c7f2828504de 0x25743b389850d7e 0x1bf437f870307f2 0x1f843ab87230866) (w 0x280448a876903e2 0xbae26a81db0cb6 0x235c27d81e918e9 0xedc1da82eb110e)) (q (w 0x17047ae868f0c8e 0x95c3398857180a 0x37bc1c08389053a 0x166c115824b0792) (w 0x273c37b8d731b42 0x280465b816d0d5a 0x76c7e583a10cb6 0x29c46d0416d96da))) (q (q (w 0x3e641378d7f117e 0xe044058ceb19c2 0x22e472b876903e2 0x3f2c0ed816d1102) (w 0x1cc02483a116da 0x33720b6c0c30cb6 0xfcc3518faf0b36 0x3e4c6d48da51afe)) (q (w 0x19241be8bcf18ba 0x95e6b7865b1cae 0x9244fa81171ae5 0x45e30186f70cb6) (w 0xa760038def1ae5 0x180c37b81171a7a 0x5b46568d6f04ae 0x196c50080730092))))) (q (q (q (q (w 0xea420f41178186 0x370a0b6cb1b185a 0x301c4f684b70846 0x9cc0b6885709aa) (w 0x3dc4c288d51db6 0x63419886e50236 0x18fc30e8f951e9a 0x91c40e80790132)) (q (w 0x238c1b08a511a82 0x76c0f8890720b6 0x212434283891a9a 0x266c4d58a9d1e1a) (w 0x224c4218a01108a 0xa8c48a87d91166 0x180c32d88ef1bf6 0xfcc58d40999202))) (q (q (w 0xbb45f889a71f86 0x3524372416d8cb6 0x115c40e83b715ba 0x63407b82b503e2) (w 0x192c19883890716 0x8ac6a08aa50636 0x180c459865b1402 0x5b47fb87fb1202)) (q (w 0x165c18b8a0884af 0x78c0b682571f86 0x224c04c8ff70ff6 0x23bc6fd89150fb2) (w 0x28ac04740998cb6 0xe2c06d85970fc2 0x10bc3c48fc31356 0xa8c04c8249192e)))) (q (q (q (w 0x22cc477865b1402 0x2c3c7e48d728133 0x212438082ab0456 0x3e641318f4b0dce) (w 0x1fec40e81570102 0x2db40ed81f903e2 0x224c3d980990742 0x196c08b88ef118a)) (q (w 0x12602480730186 0xa12039c9eb0715 0x1c0c35f80999316 0x2043d840c38556) (w 0x6f404c8e7e822f 0x95e0ab8a3e8133 0x1c143758e5f125d 0xbae7428818850b))) (q (q (w 0x71c19843099206 0x31b40fa8fc8838f 0x14c1bf43c986f6 0x34f447640498092) (w 0x1a040638ddd1cb6 0x61445c43cb843e 0x3d20c2c0491486 0x3f1c7118b511ef2)) (q (w 0x3e8412c8de1049e 0x355c5a980592032 0x1ab479e889f1172 0xdc41c48681018e) (w 0x290c0c288ed0092 0x30047f980a8818f 0x49a054c3891f36 0x7b405d80bf13aa)))))) (q (q (q (q (q (w 0x2ee1698d2d03f6 0xd5c2db85550419 0xa5c71e81a91c5e 0x92c05d8223059e) (w 0x2a4234832f0662 0x23ba05dc3891fe6 0x35f45f240c7818e 0x38bc04781cf024e)) (q (w 0x192432582af0d1a 0xdac1c48df502da 0x369412382491bde 0x7c402c832f047a) (w 0x11a448a8df1098a 0xcb207ac65b1402 0x39846fa82b10436 0x5dc1648deb1ba2))) (q (q (w 0x22bc30184b111ee 0x3d4461890d0d02 0x5b606380530092 0x355c0bb8c011c39) (w 0x25c34083711f96 0x14c02488c3121a 0x350a0c2c16d018e 0xdb41b580111c8e)) (q (w 0xbc09380130176 0x363c500832f0662 0x6c43ec40bb8cb6 0x2043d941a993f2) (w 0x8ac40e81a90363 0xe8405d80590666 0x7c410081db122a 0x2ee32d8d8f08d2)))) (q (q (q (w 0x3eec0548b1b1aed 0x73c33b8d93025a 0x2ec71a84e318b6 0x11a4100816d118a) (w 0x196c53e86ad1b1e 0x31c0298049030a 0x2ee2db8b1a8153 0x196c7e180590665)) (q (w 0x2a942da8dca825b 0x29cc45a41a98cb6 0x202c3e381030a2a 0x3f1c34e84f10122) (w 0x3e840bb81f7052e 0x14c02c81a906e2 0x196c500816d0742 0x11a40f88201122a))) (q (q (w 0x2a4351822b018e 0x6a60248185025a 0x377436283711a85 0x3dc0488cb10bfe) (w 0x1a8c0d489b90662 0x5b41d080530152 0x31c23482010cb6 0x1240c2812d0456)) (q (w 0x364658883c8153 0x138c047809114c6 0x26e419889a301ee 0x2a434382f51c26) (w 0x8040f8812d0456 0x61432d8469122a 0x31c029816d0742 0x14f456440498092))))) (q (q (q (q (w 0x31e111830a8153 0x5b61d586471c65 0x1ba20c2c6571265 0x40f47f641a98cb2) (w 0x31320e7c5850956 0x18f4315421b8aca 0x93e2b28a78848f 0x26ca17ac6031359)) (q (w 0x1a246ff430b8bf2 0xf563458a5286af 0x2b2a1ebc6651c6d 0x774720441f8d1a) (w 0x11662b48d5c888f 0x267218ac6a50629 0x15645324493801e 0x2a633f80a8894b))) (q (q (w 0x216a0b6c3b302d9 0x16745bc43b3a072 0x12ae1d88b308953 0x4132246c4ed0919) (w 0x11a435e44b18cb6 0x12fe81c8afe896b 0x35aa1eed03707b9 0x26c41bc44c5a072)) (q (w 0x103e2078bc286f3 0x232a278c1b51d41 0x1a041e645158cca 0x15563558b36879b) (w 0x36d22cbc55f1a55 0x1984266459983c2 0x16de2ad8d88899b 0x13d22fbc0131175)))) (q (q (q (w 0x15a449a44f589ee 0x11ce1ca84728c3b 0x333a19ac2ed0669 0x7e47fa46258caa) (w 0x192e33f8d108c57 0x5d2031d03900c5 0x15643c34175972e 0x1af60ef8c288ccb)) (q (w 0x3b1a061cadf0185 0x75c2ff80310986 0x11442b581ef08aa 0x215a018c4610126) (w 0x17fc80c85c71f5e 0x173c32d82450b86 0x75e32a89a68127 0x12aa0b6c3a702d9))) (q (q (w 0x196c25a41ef874a 0x1156344901688a3 0xcd2255c1790c39 0x15ec81e43358c82) (w 0x130e2ac864a896b 0x2c8a031c55b00c5 0xf540ba45c78592 0xefc04185b882eb)) (q (w 0x18762ac8d8687ab 0x13f2325c5cf0eb1 0x14dc7b044fd8752 0x1c8e3018e448dd3) (w 0xf4400189210765 0x1c9664a8b8d1986 0x22c66f89931021 0x1d560fc85848e53))))))) (q (q (q (q (q (q (w 0x24323c3c7130681 0x98a40fc8ed0a6e 0x208e0ed826383f2 0x209e486881f16a1) (w 0x1d241158ea90741 0x1a6c33380f7161e 0x3d4432784911922 0x11b46db821f03b6)) (q (w 0x207c41381f9036a 0x10d42ac890d0cfe 0x199e47682010092 0xe8404580c30ead) (w 0x20a6115823d0d37 0x7fc0ed80492032 0x11b433384850dee 0x209c2ac81f9036a))) (q (q (w 0x19fc40f88ed0402 0x1dc434b46f7921a 0x1bdc093802f065e 0x11b43338661090a) (w 0x243433f881f0ab2 0x209c0fc81ff036a 0x8ac34d466791da 0x38c353832d0b8e)) (q (w 0x10d4583848701ba 0x7fc0ed81b50092 0x14100882703f2 0x20a22e3c8ed0cce) (w 0x36406f832d12fa 0x12433385c70a4a 0x243433f881f0ab2 0x7e40ff81db036a)))) (q (q (q (w 0xcb64768201104e 0x171e3fc81571121 0x207c1968f910d39 0xcba196c90d0cfe) (w 0x1a5c330882f0ee2 0x37444c689831ab6 0x161474580971ac6 0x12421a84a512de)) (q (w 0x1564486867f12f6 0x206a333c81f11da 0x23b433381f1065a 0x199e0f8881a865b) (w 0x31ac3f5469b91da 0x76c640855b03f2 0x14bc29686f48def 0xcbc07b81548ee3))) (q (q (w 0xe8435388d312fa 0x23fc71885f30b32 0x7fc3eb8f511d0e 0x241433e8b4907f2) (w 0x8043d880491d5a 0x7c41d682d51f22 0xdc4448834504ca 0x1b8c4ae8361121a)) (q (w 0x1fe40ac81db1902 0x238434d88ed03f2 0x27e41d04155865a 0x8ac11e881f81ee) (w 0x5543308e030662 0x3e4444883ad05aa 0x24340f8836106e2 0x1fe464086e312ba))))) (q (q (q (q (w 0xcb447088ed03f2 0x234a0aac1db0d36 0x1a7447f805d0b32 0x7fc3eb84351706) (w 0x5640ed8b4907f2 0x12475689050cfa 0x8043d8832d11c2 0x23b40fc87f90d36)) (q (w 0x1aca0aac155121a 0xfec10a80f905be 0x3dc429681930ee2 0xec01c806d16ae) (w 0x242405b80b50036 0x1245a48b5502aa 0x7fc3eb883f115a 0x1e3c0ac82010f62))) (q (q (w 0x320437386c90dc6 0x238447681f90ff2 0x5560ed869b065a 0x6f437b81030f95) (w 0x2d620c9c1ff03b6 0x20c3d842df86fa 0x124100869b02aa 0x356c098415591da)) (q (w 0x24340428e8b0742 0x55402480970f62 0x1ea40418d028263 0x14b667c850887f7) (w 0x19861b88f3d10bd 0x5541c583711219 0x1bde32786988d37 0x1dc64b783810a82)))) (q (q (q (w 0x171c5a481df0ff1 0x1ec440d890507fe 0x1a6c196809711c2 0x209e02488ed0abe) (w 0x20a65a48ee91f31 0x20a4419ce5d1f65 0x209c34d813103be 0x1a9402486ab065a)) (q (w 0x20f61328b08904f 0x157c40d88270ff1 0x209e04b87b111da 0xe846ad83011219) (w 0x4032180c155104e 0xc0448688278d4a 0x2bb4486430191da 0x8dc700484b82aa))) (q (q (w 0x14ac38286df0556 0x1f5c75a8a9f0e7a 0x11640d088d31fae 0x1fe40af87b1086a) (w 0xe2c1b082531096 0x241453888ff04be 0x23b404b8891091e 0xe840248131071e)) (q (w 0x238434d81551ab6 0x22b4180890d065a 0x3d4c05641a1907e 0x2d5464083bf0dc6) (w 0x1ec40d0881b03be 0x20bc42587f902be 0x29c447f838b06c2 0x25c448848f120a)))))) (q (q (q (q (q (w 0x356c1d080490262 0xcb4470869b02aa 0x3742056c301121a 0x243474580ad153a) (w 0x8ac09640ad82aa 0xe8460182ab1b42 0x196c1c08d6f0712 0x4c610e8223015a)) (q (w 0x1f6440e85990f65 0x23bc48a81f10402 0x3ad20aac0ad0092 0x55409887030e76) (w 0x6862d18049153a 0x385412c900f05a5 0x5dc1b886811f42 0x2b432d8cb3025a))) (q (q (w 0x1eec2cc87a8846f 0x2b40248d3d1a06 0x196c17443018b46 0x12e2174c21f015a) (w 0x35cc07b8aad09aa 0xcb6056865b0666 0x87c196822b0b55 0x26143af82370602)) (q (w 0x7c41008eb50e6e 0xefc25980ad122a 0xadc16943018092 0x4b40bb8d8f04b2) (w 0x39da22cc0ad0cb6 0x8f463745ab9a7a 0x1164196822b0d37 0x1cf439b8705130a)))) (q (q (q (w 0xdfc02483bf1d6a 0x2b42d185ab043e 0x13547b18d82865b 0x7b40fd81770426) (w 0x16ac10f832d05a2 0x196c02481db0602 0x84e2d184b3015a 0x3a2c60182e90539)) (q (w 0x32cc1098469071e 0x84e2d180ad0cb6 0x258c18d8d4100e5 0x84c0aa84690716) (w 0x2b432d85a30342 0x23452341558322 0x111c471881d0436 0x1c0c4c286bf188e))) (q (q (w 0x3dc155890b0dfe 0x16cc11584d5066a 0x364c19883a11f4a 0xc4c3c48dc700e6) (w 0xe3c44989630636 0x196c65984690716 0x2364598191015a 0x1bd419d84d7027d)) (q (w 0x1b3c10a80e90e1e 0x686036806f19aa 0x105418586f90741 0x391c2fa85cf048a) (w 0xe40d08305108a 0xf041dc80b7016a 0x1b9c6ca86d50d92 0x1ecc08181bd0dca))))) (q (q (q (q (w 0x76c0f88201103a 0x240448a87d9011a 0xc7c47788b11086 0x2b432d8049086a) (w 0xe82046c1550966 0x1a6c6f6421b847a 0x7bc6cc429d8456 0x49c31e800903df)) (q (w 0x3f0c1998d7305ee 0x8dc3738701053a 0x32cc0da81bd0406 0x76c25980ad0cb6) (w 0x173c7348f50824f 0x8dc681881505ef 0x116417b4301815a 0x7c403b8e7711ce))) (q (q (w 0xbdc0564077815a 0x1f44081812685ef 0x1dc180823705ee 0x37b419740778966) (w 0x2b432d8cb3170e 0x239c22c82f6824f 0x2b403b891506fe 0x5dc17b4077824e)) (q (w 0x1dc10082d111ce 0x3cd434f4077824e 0x2b432d820103f6 0x15b424d8f9c8603) (w 0x172c719858d0b36 0x3ebc4fa82d505da 0x369430083d701ee 0x13541808fcb1b52)))) (q (q (q (w 0x31741be8d3d0b9a 0x1dc10f8649179e 0x196c6598049086a 0xba203bc4b3015a) (w 0x3a2c093830185ee 0x11a4198c38f065b 0x644056808d00ee 0x1ba4575408d82aa)) (q (w 0x7c40968b51166a 0x2b432d88e71b42 0x7c429b8f20866b 0xcec3ba88108677) (w 0x6ec21c83f917b6 0x1c0c3c786bf0e76 0x92c0a882ab0dfa 0x1a045a88b350456))) (q (q (w 0x12421a833f025a 0x124219dc1db015a 0x35940b68529160e 0xfe41018e6b0cfe) (w 0x2ef421c8f6711d2 0xdfc44f87a7110e 0x2b432d8049086a 0x18e4307424b8496)) (q (w 0x1adc66a872b05ba 0x1aca20ac06b00de 0x3f40ad80e905ce 0x1bc0358473082a) (w 0x2d41e083b90072 0x1ff440c843b016e 0x2643db88071b5e 0x92c48a81f10eae)))))))) (q (q (q (q (q (q (q (w 0x1dcc36586bf0e76 0x8ac15586fd0e06 0x35fc19a833b1ae6 0x35bc1c483a1052e) (w 0x196c02482890702 0x88c0aa84b30322 0x23454e81db043a 0x382409f40fd815a)) (q (w 0xd0c16d83070d6e 0x3ac081815706c6 0x14541158c6e81d7 0x6840758893025a) (w 0x2d401c806f00d6 0x1b543648701016e 0x1b9c1e083b912ba 0x6f46ca86e30dca))) (q (q (w 0x1f6440e87b30206 0x240448a81f10402 0x23bc45888431166 0x23454e81db01fa) (w 0x32cc024831f02aa 0x1342046c0ad0cb6 0x156c27180f5103e 0x2b4096822b0cb6)) (q (w 0x17347b08aea81d7 0xed459a853710ae 0x3c414b869d14f6 0x35bc0bb868103ee) (w 0x226446a82370702 0x2b4096865b1966 0x2ee1f480ba81fb 0xcac13d8e611039)))) (q (q (q (w 0x13441d9800d01d6 0x215c7dd825d0176 0x156c27180f51b26 0x32cc057820301fa) (w 0x2b409681db0cb6 0x16d402c8aa881d7 0x11646c788571372 0x1ecc2ad84e30d02)) (q (w 0x4b432d820101fa 0xf2c73b4059815a 0x5dc14482d1059a 0x3ac02c88ef0f4e) (w 0x9642de896480b3 0x1a0408a894709d6 0xdfc47788c902ee 0x2b4096865b122a))) (q (q (w 0x3f1c6bf84aa81d7 0x23241b884591b1e 0x7c40f6837f11de 0x196c09680eb00b2) (w 0x2ee45cd4059815a 0x88c6b78d7f1922 0x25f432d8049086a 0x16aa075c0ad0242)) (q (w 0x96407582d30492 0xccc0f6889f070e 0x3ae056865b0242 0x8f47c48e111951) (w 0xe045c382f70486 0xccc07583891fc2 0x10d40f6812112fa 0x3ae056865b0092))))) (q (q (q (q (w 0xd0c16a829d065d 0xe247f083610702 0x23bc056865b1966 0xba42d540f5910e) (w 0xb3410140fd815a 0x192449681a910aa 0xbdc51a812711d2 0x3ac44380ad01fa)) (q (w 0x28d449688e881fb 0x3f46b781310742 0x1b9c4ae870101ea 0x20444c581570dc6) (w 0x23bc44388c901d6 0x23402c81db06fe 0x16d44e740f58322 0x2ec6b78b7f1b42))) (q (q (w 0x2ab41308d73024e 0x156c27188571ca2 0x2ee056865b01e2 0x35bc1d08d7f1e1d) (w 0x3f6056865b0446 0x34f435c85a30789 0x3f4180882d060a 0x6c1f1803900da)) (q (w 0x1b2438080b7016a 0x281c4c58b550dce 0x20ac40687c90f46 0x1241c380bb1106) (w 0x644046805903b6 0x8040f880ad122a 0x9f40f7401b81ea 0x32cc6b9867b0c7a)))) (q (q (q (w 0xe60568fe10cb6 0x138c44180c31019 0x8f412e83a110ae 0xe0409380390456) (w 0x16400d83891fc2 0x2b448a8191011a 0x6e07a820103e2 0x187c47185f100f5)) (q (w 0xa645ef89730c36 0x1ee0c8831b070a 0x19c580851b16fd 0xad46b08bf11496) (w 0x1a412482b7055e 0xaac05a83a11356 0x8ac12e807b0712 0x36dc6af8f4d065e))) (q (q (w 0x1344265811b0246 0x1b2438083f9076e 0x364c42b85e3167a 0x156c27181570dce) (w 0x20743d988931046 0x80400d88b311aa 0x16407a891503e2 0x196c024843503b6)) (q (w 0x6e0468191015a 0x258c271831b1b25 0xe2c23488ef11aa 0xe3c54e832d015a) (w 0x23400d846900cf 0x1e9a00dc191015a 0xe840428cdf03e2 0x1a60248d6f0512)))))) (q (q (q (q (q (w 0x80401c8ce10435 0xc04024843503e2 0x1dbc5ca833280f7 0x1e9c1658749047a) (w 0x2044045808310aa 0xdfc44f88c901d6 0x196c659804900f6 0x41ca046c079015a)) (q (w 0x3ac1788811059a 0x227c4648bbd1c66 0x1924659804906fe 0xfcc69e837d1fc2) (w 0x2340938c5d179e 0x30e056865b00d2 0x2ec40680830f45 0x3f8406181f10402))) (q (q (w 0x124034808d024e 0x804831881c811b 0x234061c8ef03e2 0x172a033c04900ce) (w 0x13345ce8faf0bca 0x325c4c886010afa 0x317469e8da507ae 0x33841fd83a10c92)) (q (w 0x10d40f8820100f6 0x1e4056865b0092 0x1d64312874880f7 0x3f842178127011b) (w 0x1e9c65681fb059a 0x124045808310aa 0x232075c0ad0cb6 0x236056865b05ee)))) (q (q (q (w 0x35fc2f2811d1a0d 0x92464b89910c02 0x49c2d5837d18be 0x21442a8cad011a) (w 0x20440f481ed0f4e 0x1a403d837f01d6 0x196c02484350186 0x165a046c079015a)) (q (w 0x22c060881d0862 0xe845b68d8b126e 0x36646d283f309da 0x1cc18d8dc71b26) (w 0x22cc4b18915043e 0xe3c54e833111de 0x19c259808d0716 0x2b432d8cb30092))) (q (q (w 0x23c1e5406780f2 0x1984064901118ba 0x9647d08deb1c2a 0x5dc1b8868100d2) (w 0x19c09684690186 0x196c65980490036 0x13ea00dc191015a 0xccc0a183f3172a)) (q (w 0x19ec5568e6916ba 0xbdc3a4823d0eb2 0x32cc6b78cad024e 0x3cd2033c0ad0cb6) (w 0xfcc5888bf300ba 0x35cc31e8aad1cd2 0x196c6598049086a 0xb1c6374069815a))))) (q (q (q (q (w 0x23bc7fb87fa80e7 0x2a7412c8331024e 0x6c0568469071e 0x19246d28fca811b) (w 0x138c3f5408f815a 0x9743f988570426 0x20c0568127048a 0x7c43ed80490f26)) (q (w 0x6c0fc87fb011e 0x2ea060c08d0402 0x3aa408187eb00b2 0xe046b783890742) (w 0x1e4c3fd80830182 0x8040fc87b50fb6 0x2b4024891503e2 0x2340ed822b0036))) (q (q (w 0x13c000807080b3 0x1cec05a8439084e 0x1c0c07f80f90d96 0x3c3403983a10aa6) (w 0x20c12c8127051e 0x1e9c3e688110712 0x23c0f981e50706 0x227441887ef178e)) (q (w 0x6c024805911de 0x604681db0456 0x88c1c08d7f1ae5 0x13e056812d0cb6) (w 0x2ab413e814300d1 0xccc6b9867b0c7a 0x4b402783310cb6 0xf243f74059815a)))) (q (q (q (w 0x4477801b00b2 0x3ebc300895280b3 0x87c62e8d3d05da 0xccc7e18049086a) (w 0x9f2034c0ad0cb6 0x35cc033867b0c7a 0xcc402c8cad00d2 0x196c1bf88ef009e)) (q (w 0x1660568001025a 0x276c3f583bf00ed 0x7c401c87db0176 0x1e4c198807b03b6) (w 0x1243b4804f0f7a 0x3dc0968fc30036 0x2b432d80010666 0x266475a403980b2))) (q (q (w 0x235448080851b46 0x24c027c4350f66 0xe8426a84e30c42 0x9846ad8a810ce6) (w 0xccc07b8fc30092 0x35cc0fc8451071e 0x6c01c87fb1fee 0x432d812d00b2)) (q (w 0x2a740934001815a 0x1fec0fc8ff70002 0x600d80590072 0x287a00dc6850c39) (w 0xefc04a4039858e 0x297c0d1897a8093 0x1b6440240598ed6 0x1a67f487cc80cf))))))) (q (q (q (q (q (q (w 0x1c63e5810110d9 0x397a039c1651ba9 0x6ea03bce5d157e 0x108203dce5f1f6e) (w 0x2c052408d80be 0x359c471408f800a 0x2560a28b108127 0x23b2056cea71021)) (q (w 0x2562ad811f012a 0x2ee7418ecf0a1d 0x11840188db11d8d 0x12ea060c56b1a6e) (w 0x3122061c32912fe 0x1e3c4c2850b0fbe 0x32623c86e30dca 0x3ae43981091029))) (q (q (w 0x1a9c11582351475 0x10e0218bb081eb 0x117207ecbc90ced 0x277425d40ff8002) (w 0x46e23784b6822b 0x147208eca7b0ced 0xed208fc6410a72 0x11940a441218c7e)) (q (w 0x36c18141239df2 0x4b63378630824f 0x1ab2098c659098d 0x1d2c5a541438caa) (w 0x202400a8726828b 0x56004800f0026 0x25b20a4c37d15f9 0x87c1108ad30086)))) (q (q (q (w 0x10e2a285410a92 0x16dc5d286a10ee1 0x14dc2a2855b00ba 0x556112896d0446) (w 0x1e6c3d58d530f41 0x1fe40ef881a8343 0x68667080010342 0x22fa0d1c0851aa5)) (q (w 0x10ec3d0880b1d0a 0x1c4467082850e7a 0x1e944198b3c83df 0x7bc40788b70fda) (w 0x1d5458f82c70742 0x160c2c280bf03b6 0x1e6c756887483df 0x5f431941f38fc6))) (q (q (w 0xb1401683d9011e 0x123c407402d8b96 0x2444fc8757102e 0x2dfc2e584a30456) (w 0xe841db8d6119c2 0x7fc16381ef0cee 0x116c3278001163e 0x31c410e8223075e)) (q (w 0x19fc3518d450d3e 0x76c33d867d0b36 0x1a942c18585017e 0x35620f7c29b0d3a) (w 0x89410e83ef1822 0x8741638bb683ef 0x19f42cd86a318e2 0x19ec34f81ef03ee))))) (q (q (q (q (w 0xa6c34e86a50b06 0x86e08b881a8427 0x8de37387011d62 0x7c40ff84cf0ca6) (w 0xb1c1d088e10eaa 0x19fc33e8d450426 0x7bc0fb848d03b6 0x160c2c280bf0d3e)) (q (w 0x84e14d869d0d4a 0x88c109811d0c9d 0x7dc33d8c71044a 0x1a74352858303de) (w 0x7be000829b0d3e 0x2d3415a81c70145 0x35844fa84670942 0xe9432790230cee))) (q (q (w 0xe8c1d3800f0026 0x161405f81ef0012 0x1a94351867b0b06 0x31c434f869d1a8a) (w 0x3e14d821d0446 0x80443f8ce10509 0x1414338875303e2 0x17fc426889507fe)) (q (w 0x18dc34786ad0c02 0x14dc44d85490a56 0x19d42b981db114e 0xa5c2b98da708f2) (w 0x22ac29b889b0cae 0x8941da829b1afe 0x173400785410a8a 0x22642ad8db28147)))) (q (q (q (w 0x28e0518a9c817f 0x3e020e3c3a30ba9 0x39ec137905509d2 0xe8425180c7099e) (w 0x7c40ff8201058e 0x11e425982970002 0x9bc02d41ef83b6 0x7fc10080eb099e)) (q (w 0x11e4000867103e2 0x1a641d0863703b6 0x22f454486a30c06 0x14c2c481ef0b1e) (w 0x152429582970536 0x3ae00785370a8a 0x7c416385470741 0x1d4c3758a9d03b6))) (q (q (w 0x3ac1ff87630a0a 0x25b41f48d610a92 0x87429580a3038e 0xa6c6bf8225001e) (w 0x15cc54e40eb88f2 0x2234340835c83df 0x43a0fbc15102be 0xb1c1d086eb018e)) (q (w 0x43a981f10402 0x16240ed81f70a0e 0x11e407587f503de 0x28c6b08549052e) (w 0x14ac29b829b1afe 0xe82075c00f043a 0x231c3d28fdf1d1e 0xb3c1638afd10da)))))) (q (q (q (q (q (w 0x43e407829b0002 0x157c55741ef8966 0x236c10e8d6103de 0x3c29b80eb0146) (w 0x57c063888e81d7 0x7be3a785090002 0xffc0f789510ffd 0x14dc46f852b052e)) (q (w 0x7be00785490fee 0x31c40c8e85099d 0x1ebc00081f115fa 0x2a2430183a1059e) (w 0x14c460858902d6 0x237c2a2829703de 0x23f4481800f0a6e 0x3584075829b1afe))) (q (q (w 0x28c0e3896d07d2 0x3ae112800f043a 0x7be5128be711a1 0xfa40758be901fd) (w 0x87405181c712da 0xa6c6bf8541044a 0x3312051c00f0a6e 0x22043f4886908f2)) (q (w 0x1bac79940eb916e 0x11e40af85070ea6 0x71e3f1886d10c6 0x1c1415581f10e51) (w 0x7de11a8d9b0eca 0x27cc4458d550a09 0x3ac0e381f711b6 0x23040fb8876838f)))) (q (q (q (w 0x3fc1d081c711fa 0x162470581751b42 0x17ac5da8fd90bf6 0x17341f4871b1a26) (w 0xe6c31b896d1c4a 0x2f6c527869907f2 0x87411180a30cfa 0x15242958297044a)) (q (w 0xa6c6bf85450a82 0x3f92051c00f0a6e 0x1d4c0f882cf0dd6 0x237c3fb815f0a12) (w 0xffc5ed890282eb 0xb3c35841c787f2 0xb1c1d041f7846a 0x14243a9870503ee))) (q (q (w 0x57c14b8435038e 0x7c45ed8308838f 0xb3c0ba87af07f2 0x6240b582c710ba) (w 0x14ac14b88c10aba 0x22ac423853711be 0x3c0518549044a 0x21da0bac29b1afe)) (q (w 0x5d40e381f78002 0x1fdc29b88df0a56 0x3c0518549108e 0x5d614d8d7f11fa) (w 0x5d44478001018d 0x16fc14d8d7f052e 0x3c11288ab12da 0x3ad20bac29b1afe))))) (q (q (q (q (w 0x32bc439879b010a 0x1d3c3a68951141e 0x354a0e3c47910a6 0x71c46d886d15e2) (w 0x313c42941c7886a 0x43c46d421388f2 0x3ac54483b70426 0x1f6a075c33f038e)) (q (w 0x1e4c3f687f51d0a 0x15fc0f884a301d6 0x293c57e8b6d03b6 0x18dc34786a70cae) (w 0xe8433c86770522 0x87400082cf058e 0x15142a4852b052e 0x14dc14d81750146))) (q (q (w 0x31c3f240eb801e 0x35fc14b80c6821f 0x7c454e41c78536 0x56404088408427) (w 0x1f040f18213100a 0xb1c57e879d0742 0x11e40e3852b059e 0x3c2a48d7f021e)) (q (w 0x43e000829b052e 0x408780c71109 0x35fc14b817501d6 0x3fc00785370536) (w 0x409a051c0a313c6 0xa1473d892b0ea6 0x2e9c03388e1046e 0x1746708f9f1c3a)))) (q (q (q (w 0xe84000852b0446 0xfdc012804480cf 0x29241e38a690ba6 0x25b403390351092) (w 0x1524112821d2072 0xb3c2ad85370a8a 0x7c42bf81db058e 0x3c051838b03fe)) (q (w 0x197c37b40458536 0x150405180450d42 0x3e111829b001e 0x312a022c6a512dd) (w 0x39ec3f2405f80be 0x17a42fb406782b2 0x43e75987b081d7 0x1c09780f3007d))) (q (q (w 0x408780110f52 0x60c5a28e52807f 0x3ce6ce8e5707f6 0x2d141fc85751209) (w 0x23841c68ce10a5a 0x267c1c083a100a6 0xa0c01f80af01e6 0x157c35586a90d4a)) (q (w 0x14ac2ac855b0aba 0x5242b785710a92 0xfe4b685730086 0x3ce72e80671109) (w 0x43e0798f6b0cc1 0xfc1128f431ba1 0x15642af8043021e 0x5242b785730a92))))))))) (q (q (q (q (q (q (q (q (w 0x1b8c3c780ea807f 0x22544338159160a 0xe7c1cd889b0fce 0x157435586a5007e) (w 0x11742a4852b0ab2 0x8a201fc55b0002 0x5600a8eb31b1a 0x15c435482831ba1)) (q (w 0x52401f80150086 0x562af85490ae6 0x5201fc3ff0a59 0x15642ae855f19d2) (w 0x33a468140158ab6 0x52400a88090086 0x15642ad855d0abe 0xe041c540158ae6))) (q (q (w 0x340c540881a81d7 0x4152087ce8b0d52 0x1f5c448812f83ba 0x15cc74541758ff2) (w 0x60c54088e0838f 0xb440208056846f 0x38041e0843a8083 0x20fc3fc87d70106)) (q (w 0x26144a887b1112e 0x1b8c37286e70db6 0x14c0208adf14ee 0x1a54546827d00ce) (w 0x94c540838b06c2 0x117429584a90216 0x71c11b80010946 0x540758571021e)))) (q (q (q (w 0x15042a285730ade 0x157c2ad85590a92 0x5d202bc6a50d52 0xe2c546890908f2) (w 0x128c22e852b1502 0x43c0e382370002 0x15cc2b7801501d6 0x15642a485410a8a)) (q (w 0x15c354855f0ab6 0x209423c812e82eb 0x19843dd87f119e2 0x71c11b805702ea) (w 0x117425180eb021e 0x156c2af86a90002 0x15cc2a4852b0ab2 0x6e200ac0150ade))) (q (q (w 0x34041a1405796b6 0x1d345eb86c10946 0x1574790859b0ea6 0x3fc2ac880f08f2) (w 0x201440c82e30ab6 0x43e000855f1006 0x5240228f8f1b39 0x542ac855d03fe)) (q (w 0xd1c41e850a825f 0x128c5eb87150e9a 0x157c35586a5025e 0x156c07f84790002) (w 0x28cc1a1412f85c6 0x16347bd877b0d82 0x54352810f025e 0x156c07f8559101e))))) (q (q (q (q (w 0x200c402881905c6 0x126a087c0010abe 0x1cfc3b98caf0c6e 0x11e425184bb1036) (w 0x156c07f8559101e 0x4be2af8803100a 0x392c12f8d631761 0x1142c58d9d1b1a)) (q (w 0x4bc27a81ff0292 0x435280151302 0x43c39c88191012 0x156440788051cf6) (w 0x157c2ae855b01fe 0x3c845bb8b0c825f 0x4bc40c880f102e 0x2064171810f102a))) (q (q (w 0x200c2ad80ff0aba 0x203c4028e7b0002 0x206a087c55f0ab2 0x43c5fb863d0abe) (w 0x123c482410f802a 0x4be04588e11122 0xc2c3d881a11051 0x9841d0808b025e)) (q (w 0x3fc16482d104b2 0x20c75a412f81e6 0x68647f87b102eb 0x16546dc82411e01) (w 0x26220e3c6ab0d4a 0xefc1008d391dbe 0x1b9c4a888ff0342 0x10211bc0f314ee)))) (q (q (q (w 0x2b7c69c858b09fa 0x31ec1d0404183b6 0x24141a2826504de 0x1b8c0e3895d1122) (w 0x128c0208a77046e 0x42c029812f1c96 0x190c02a83610702 0x26042ae86ab0c7a)) (q (w 0x43c079855b01fe 0x1aa4828855f0ab2 0x1a9400a82df0002 0x1561df85e08083) (w 0x1a9400a80410d2d 0x25745968a588083 0x443c810b8dc6 0xefc5f0888a825f))) (q (q (w 0x224462384bb09aa 0x2d2c23c86e5130a 0x1f04442888f0fca 0x3fc0208559021e) (w 0x156c2af80010946 0x21ca0e3ce4b00a6 0x29dc5f0810b00aa 0xe3c0ed82010aee)) (q (w 0x128c2ac80f301fe 0x156c2af80011c96 0x4bc22387f880ab 0x156407980ff00aa) (w 0x120a097c55b0abe 0xe3c100857717c2 0x128c2ae8ffb1212 0x156c2af80011c96)))))) (q (q (q (q (q (w 0x15409787d6846f 0x392c02981c7046e 0x258202ac041021e 0x2414693812f876e) (w 0x296443641a18342 0x3c2424141c7988e 0xd844c481c7076e 0x68433b829109aa)) (q (w 0x15642ae86a904de 0x2614371895d01fe 0x6fc37389510dca 0x22c2ad80010946) (w 0x336a0d0c55f00a6 0x11dc0d084cf1e32 0x1aac35484a315be 0x157c07980010aba))) (q (q (w 0x14c045855b0ab2 0x222c27b8be08343 0x11e40ef83d51122 0x223c3f288630f3a) (w 0x4bc2e441c7910a 0x17ca097c6ab0d52 0x4bc38d8eb11d4a 0x1b9c132870112a2)) (q (w 0x1aac35281bf1db6 0x71c0ff838b06c2 0x22c12c82610342 0xb4402982c90742) (w 0x157c079804100aa 0x156c07f8001021e 0x13d443a412f8ab2 0x3dc084814d10ce)))) (q (q (q (w 0xd840e38f15025e 0x22c0d081ff0716 0x97c13083a100a6 0x15416482d104b2) (w 0x3fc35280151302 0x43c07980010ab6 0x156020855f0ab2 0x11e45868b7700e5)) (q (w 0x341c39082e3025f 0x2ca441281831ca6 0x36740068011000e 0x33c46f68de91cae) (w 0x1aac3548149008a 0x1a9400a89810aba 0x43c000855b01fe 0x11602a85590082))) (q (q (w 0x13540518f3f0305 0x3fbc4c4810b11c2 0x4bc3f687cb03ba 0x156408780f3077e) (w 0x4251805501fe 0x114029855b0abe 0x1d2c039412f85c6 0x27cc46d87f317ea)) (q (w 0x224238414d8fa2 0x30d429784d9010e 0xffc73689891432 0x237c41d87f71ff6) (w 0x3cc1df812f0faa 0x3fc0208559021e 0x156c2af80010946 0x237a043c04500a6))))) (q (q (q (q (w 0xd1c54182e307fe 0x1b8c373895d12a2 0xe84045826f037e 0x172c00183b7178a) (w 0x21c0a68ec31a0e 0x3fc2ae86ab0d52 0x128c2ac810f01e6 0x14c2ad855f0002)) (q (w 0xe020859b008a 0x2f5c25d83bf11f5 0xb8c23c86e5130a 0x240c3fa88dd17ea) (w 0x43c07980030fa6 0x425180ff0ab2 0x114029855b0abe 0x3cb2001c0410b36))) (q (q (w 0x1efc43687e3028a 0x156c07f855d0006 0x156408780f30002 0xe02280410abe) (w 0x21e45e68f3f1b39 0x142c25b83f909aa 0x1b8c372878f130a 0x21b43f18b4b08f2)) (q (w 0x21e35587bf10ee 0x257452c8a41195d 0xe0467840898ee6 0x1b8c0448f4106fa) (w 0x26bc1d0412f8d4a 0x6fc56f80790116 0x29620a2c0f314ee 0x21c09788df1466)))) (q (q (q (w 0x542ae86a50006 0x15402080f301fe 0x14c0a286e312ba 0x1142ad80010946) (w 0x1aac2af8559021e 0x20945e6888c8007 0x30d479f83f907fe 0x311c23c889109aa)) (q (w 0x223c3f2886303ba 0x261400187c1110a 0x5435581450dca 0x1564020810f01fe) (w 0x157c00084a300aa 0xe02280530ab6 0x126c5e686491bd9 0xfe41ff8891111a))) (q (q (w 0x218c0ee8479186a 0x1f04442888f0fca 0x1a9400a89810d56 0x3fc0208559021e) (w 0x14c2ad800100aa 0xca20a2c003008a 0x53617180890e0e 0x1f543fb812f1fdd)) (q (w 0x3cc3528015029a 0x3fc0208559021e 0x157c00084a300aa 0xc11580450ab6) (w 0x263c7f7412f828a 0x1fb43e588df029b 0x1040878559025e 0x157c00080450946))))))) (q (q (q (q (q (q (w 0x514001822b0ab6 0x3fbc3a58f2c8007 0xc3df87e3010e 0x15402284a3028a) (w 0x408780f30082 0x3fc00a85590aba 0xe413855f0ab6 0x5668f8eb51279)) (q (w 0x6da020c20105a5 0x109400140458106 0x1b4438e836880ab 0xca4186826b04aa) (w 0x255c1d683471c9e 0x29dc37186e512ba 0x19fc07987ed0fba 0xb8c33e87f50fb6))) (q (q (w 0x21e3f2867b0fee 0x3fe1e182390b59 0x11e462389d310a5 0x1404a8d22821f) (w 0x2b340b280c8825f 0x195c58b40c98206 0x3462081c4ed09e6 0x21d20a2c5fb0d12)) (q (w 0x197468441a19a62 0x1a8465341c78bf2 0x1b041a042378d4e 0x90e3018a88847b) (w 0x23ac4648d0d1021 0x7f2122c7a711ae 0x3841e641fd80aa 0x12f2070c68106e2)))) (q (q (q (w 0x3cdc043424988f2 0x1a0400081f10fc6 0x10fc562408783b6 0x19645808be30996) (w 0x92e2ac852109c6 0x299a13dc2650bd5 0x2e3464a8c27005e 0xa0e82784be84fb)) (q (w 0x91c31684891871 0x2b32142c63d0cf6 0x4b42e042898202 0x2343cc8432825b) (w 0x32e40508920811b 0x32e42ff8724853b 0xb2e2fc894a856f 0x4ba16dc3871bb5))) (q (q (w 0x195c430412f8cbe 0xdc03f42df8d4e 0x7642b4845c806f 0x1cba03fc0f7020e) (w 0x20c68f42e98706 0xbc62fe85ea85db 0x23aa17bc6811379 0x7b41c5430194c2)) (q (w 0x45c882ff1f92 0x5e406d8300860f 0x4045064301860e 0x2cd43ea8265060f) (w 0x23d4475890b15ee 0xc2600088771156 0x8cc66a86c90169 0x27e419c83370dce))))) (q (q (q (q (w 0x1f540808c771e72 0x20ec0fc81ff0fee 0x20400088771152 0xc2446088eb03b6) (w 0x32c40c82d510ba 0x76c18087af01be 0x5ac2ae88ea8657 0x2bcc3ea43098612)) (q (w 0xcb60ef81e10fee 0x2b8a197c2611001 0xca41b88feb046a 0x242437289570716) (w 0x443b81011e72 0x11c12f838e8663 0x1f540a3814b07ea 0xc24460832d0662))) (q (q (w 0xb5442e87af0656 0x37c00283011032 0x2bea180c0d701b6 0x80447543098816) (w 0xbbc18083090657 0xe2419582d285df 0x88c10f8b910716 0xbbe00082ef05fe)) (q (w 0x8d44848fa911f9 0x2fd437289570652 0xc0600088770202 0x7ec1c58d8d1fd5) (w 0xcae0ef8eb88613 0x7a41c583711215 0x8d465d88d0865b 0x391c13088fd128e)))) (q (q (q (w 0xe3c1c583711fd6 0x1fdc0ef800110ee 0xcb440c808115e6 0x217448483090f5e) (w 0xc240ff88ea8613 0x206418387ae8613 0x9941c581f10402 0x23ac4858e6106e2)) (q (w 0x1f54177800110ee 0x242a177c85d0612 0x5ac184c8eb00aa 0x62448542ef85de) (w 0x22ac47a890911d6 0xcc60518388865b 0x33c435385d10239 0x25b453d83311b72))) (q (q (w 0x1a6434e86490a8a 0x2efc38d88ab11ea 0xcc633e82ef0006 0x7c440c8101124d) (w 0x2342199c00110ee 0xb4425a87af0346 0xccc1c78c651502 0x36e435385fb1182)) (q (w 0x1c6c44788ab11ea 0xc5df88fd046a 0x21dc42e867d05de 0x33c41c187f70002) (w 0x392219ac38106fa 0xcd43ea833b89ee 0xcc41be838119e2 0x33c2198c2ef0006)))))) (q (q (q (q (q (w 0x13dc0a483811c92 0xb44738433595fa 0x7c4196838f1e2a 0x1c6435f84db1032) (w 0x1fdc678815f068a 0xd841c1837d0702 0x240c137800110ee 0x217444788df0662)) (q (w 0xc48483350faa 0xdfe475890b05de 0x8040f882eb0f5d 0xcc4481837f0716) (w 0x242c001816b1212 0xbbc447885d11d6 0x233c485400391be 0x16146b184e5123e))) (q (q (w 0x7fc2ac85871dd6 0x242a175c8f51156 0xbae21a82eb0a6e 0x19fc29b81cf0d2d) (w 0x23ac485855911ea 0xc0448143318006 0xccc489892d1416 0x1ebc00088771152)) (q (w 0x262c373870102ae 0x15640b581f11032 0x80473881f90fee 0x5bc12b4301886a) (w 0xcce4c586e70e02 0xbac3ea83010661 0xbbc447885d11d6 0x24b448142eb8006)))) (q (q (q (w 0x1d6c48443018102 0x1c044898265046e 0x5ac04081bd0dce 0xc0464581010ac6) (w 0x2040de86e70e02 0x443b885d0202 0x158c0b582ef111e 0x8de00182eb1182)) (q (w 0x206447581f10659 0x8de17588c1046e 0x23ac485853718c5 0x230400182370f5e) (w 0x2bdc485400385d6 0x23d400187d511d6 0xe17588c11156 0x3e3211bc1011e71))) (q (q (w 0x2f62175c90b03e2 0x1bc13a42ef8d16 0xd142848293009a 0x1b6c4ae878f033a) (w 0xa043458ada809b 0x33c46b7890a833b 0x6b42c442758006 0x97423541ad8aba)) (q (w 0xdf434f4293843a 0xc16482c719e2 0x192448443019216 0xb241638cf11216) (w 0x317448443318006 0xb241638cf10afa 0xc04350838b0006 0x33c41be83311f26))))) (q (q (q (q (w 0x242c00182c9058e 0x2cb41a2430191d6 0x3a64198c6e312ba 0x7fc3fb88190faa) (w 0x23ac43b81f903e2 0xcb61808001065a 0x1f5474c8eef1031 0x15417483350fee)) (q (w 0xcc400088eb10ee 0x115a174c90b0602 0x349a198c2c31b2e 0x242a1bfc26104b2) (w 0xe8e18489091f3a 0x9d61c4895904e9 0xe8c2cd81851211 0x242213ac2750006))) (q (q (w 0xc0413a43a3802e 0x23ac1d1800284eb 0x25b46a389088603 0xb1c2ea8cf11216) (w 0xc45588f50592 0x13421d1c27511d6 0x315424981250d4e 0x19fc5f58527030e)) (q (w 0x234446f83f9076e 0x20c0db843913b6 0xc240b580030b32 0x2544485827511fa) (w 0x1f544478fef0dce 0x12321d3c7f71032 0x99415f89091636 0x2304301818d065a)))) (q (q (q (w 0x2d444478157074e 0x1f543d781011216 0x15fc2c087f71032 0x7e40f881ff0402) (w 0x23ac00188ab11ea 0xe8c481831f04ea 0x242a196c3a3071e 0x23d42c183a392da)) (q (w 0xcb447583091156 0x22ac47a83a2874f 0xf0c60443a391d6 0xba41fc878f077a) (w 0x20cc1ee86e30e86 0x223c30188df14ee 0xc0424184230152 0x24242718a7b11a2))) (q (q (w 0x1f543fb81011216 0x7fc10081f91032 0x22ac47a883b03e2 0x9d447e816b0006) (w 0xe9c26a8903063e 0x23ac19683a30b0e 0x7fc7f840a98612 0x237c3ff81ee8603)) (q (w 0x7be13a88fd11d6 0x1e4468802108e1 0x113c48883b7078e 0xfe420283fd0c06) (w 0x1e3c56a85091182 0x56437186e500ae 0x20643d7810109b6 0xc41d81f10402)))))))) (q (q (q (w 0x23f4475830902d6 0x2422010c3df04ea 0xc2445588f518ca 0x347202bc8eb1216) (w 0x13841f388d10486 0x1b942c1898509aa 0x13fc01084db0a56 0x1fdc48182750006)) (q (w 0x7c440c810103f2 0x23ac1d483010faa 0x8647a88ab0612 0x13cc26186691bf5) (w 0x19fc29b858309c2 0xc02b802111be 0xea418f82750612 0x86475890b0756))) (q (w 0x20642cc8a250ced 0xfb413a88fd03e2 0x1ebc22f88c107de 0x242419a87d508ca) (w 0x242c18480a90042 0x5791d6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,16241770610),(3,1026919682631073927),(6,1026919682631073931),(7,9335065929974877135021),(8,1026919682631073939),(10,827017394315756615047345061902),(11,75263934269716972233416865),(13,1094501718145327279),(16,8929278088350926782519),(17,4564091869069705184797558127599756),(19,123160269013145),(22,829119159322946165894978827474858850327286095478100141563332036591760),(24,1013423729169129617),(25,1112489175263993910),(26,4665484109443757495728421985124487),(27,10035384578062422253575),(28,107214464753839),(30,284758551601710761349782781978),(31,3948017612972643008526),(32,8301832065972398522529),(33,76472860120860646217875609),(34,264946674384197307520698728465),(36,255041945144283810672975011862),(38,4649849668905177246855952763819621033412083729),(39,623991300930314530004547264534),(41,15101321294),(42,16980386015),(43,1089999763489570871),(44,75566055066678583922999454),(45,569500175954271390537682780182),(46,1094496220117393614),(47,995415378242396303),(49,4990042283833455947498789004755144),(50,340322580814444516299464252236825613680843),(51,6862900449929091866651),(52,1008892088638775327),(56,8043600154838469697559),(57,104576031409769848825667615),(59,539789007449265794708884676622),(61,86446239720617418101612558),(63,55011991550713478718365719),(67,626473528275343235561082773532),(68,69291141348954978553658156077862543386),(70,38884381546626321521957276342002253967),(71,927828394523099279),(72,62265620210306367422251030),(73,1135035763588194379),(74,16309280983),(75,2031761),(76,389318588379360271187041030474994725150734),(77,66498631741153310279942292),(81,9335174021313803460781),(84,1089999766106816567),(85,963870386419859607),(86,1008919576832237583),(93,1008905832937685025),(95,1121520016770490454),(96,5111731788788256146312184233951377),(97,26297162157928486757777430),(98,932341341543014542),(99,9335142475223409205418),(100,2654090883931096581147789887425793696414818329),(104,127242468005662085500534803),(105,626472924587286763429740871831),(112,76472601821403770323714204),(114,329429556983314167756427346892381201023123),(117,16979959968),(118,381130874001031268042510108437476523778058),(120,1139547611433017557),(121,8043618172539943247899),(122,9113457262421409718311),(126,75264709114055402792173721),(127,13208332681419566800903),(129,5050931604721477544504968840077506),(133,10589223795069578305562),(134,12550840480),(135,284754017687192385712879280150),(136,1139548159779496124),(137,8634058098081557733406),(138,1616840100485316630),(139,1116971875579453455),(140,8818557091512426160270),(141,1540347076943732758),(142,75264709114055404201541826),(143,9224493566768426270901),(144,75264672270106851274195138),(145,616563056637872149712663191697),(147,1089973376620322967),(148,75566645434563581043130572),(150,41377211443278803557430864692616151218),(151,8966153565948462940307),(152,1126036812014035159),(154,10035285495022195187726),(155,1026919683100868776),(157,693263046242609798072292769809),(160,837769598262837394),(161,1126036812349685982),(162,71032804604059206437519502),(164,139103321890969),(166,284744042720789780945392836630),(167,4564091871487261640088991546081414),(170,5132063715993589948465657842868384),(176,117570471193471488694116358),(177,1139533863712030888),(181,133055806062625),(182,1139547609620979900),(183,747735733181356854138387128334),(185,32342123252361161951387662),(186,12322888959833657303057),(187,16980074672),(190,1103514964244193426),(193,981883686357368922),(194,1121523315976298665),(196,76473745596118426648592544),(197,981886983952629915),(198,8412728724089973891266),(201,5801326287067714111431706392387598),(206,1103511113872875695),(208,8634112154473641828406),(209,3800421135786149535761),(210,626472924587498458454307758274),(212,136905573982361),(213,121508719665298),(214,589328375773589287764990623886),(215,999886538786676886),(216,1134986274088935439),(217,1058448728715944075),(219,264946674384197307520698728462),(227,1094503917571063974),(228,499745),(230,1896079222515712050),(231,42041906575762645072840634448098320544),(232,67705454357161828902232086),(235,136905507012789),(243,1042366670682198599163999010823),(245,5132024102819174781977622345949320),(247,6774924036493099162960545958420559),(249,579410950266383153657041829919),(251,16241279030),(254,9335079445720152088721),(262,873790146729820294),(263,873792345753075846),(264,9224462037171243163818),(265,15100911775),(266,1819482839713120290),(267,873791246241448070),(268,873793445264703622),(269,1116979578670538767),(276,107214464712872),(279,255035597287485055050755227658),(283,86441110935733452277014553),(285,10847144907794660253702),(286,1950091627960090666),(287,1544791302876028942),(290,40213690672051463619146063880955224096),(291,1139547611231699154),(292,284753715345052498620337020950),(293,619045283909050805488893747410),(294,819750800968704134),(295,990912328102273183),(296,963148483613934191257938182154),(299,17833390022427487640985617),(305,708177873099745830101584183310),(314,16242237554),(317,1126030764498763819),(318,40878588655869047449813396464051011752),(319,42041460305795543573492427318030024846),(321,609136020754362200886062227662),(322,5132066198221340778486797396558006),(323,67102245961128243788775583),(324,86441553675610017862246425),(325,1053937981860438154),(326,1053944578930204810),(328,1121523865665396924),(329,71939720392737911536476329),(334,4990044756388619538900287248130150),(347,40878446666620607700695323720046461030),(357,1126029114962854103),(365,71939498833651193106202785),(367,75264745782334979594076328),(368,163425918870881067947998134278),(372,9187568482493302915098),(373,1089994817432445042),(374,12322906976431190040593),(375,73148682903179255057121450),(376,1126029114626924714),(377,11611144337),(378,932341891634380959),(379,139100771729562),(381,76473745663674068514472104),(382,1089973376620331187),(383,1089971177462849682),(385,1089973376620322962),(387,16624464202812858466246673),(388,16242172018),(389,1094503917638443174),(394,9335110969819709972653),(401,11437499272096421175334),(405,10551749296388726538257),(407,623997044508990743899299782825),(408,4827790432830462314599321404039310),(409,10967327763580991259741413057170120718),(410,76473745659168822438076530),(413,1121520017172930713),(414,2103163035775452594200),(420,69293554727897503060846328548946231325),(427,1058466323049865370),(441,139104664420533),(442,15033827501),(443,139105000169653),(444,9335178516116264206524),(447,9076856557184413474985),(464,1425454),(486,76472601713312430122303634),(487,9076870067985376002222),(489,1139544312361312478),(490,255041945254986797511415685137),(493,41377130281449111746390438578101010632),(494,589328980125787105439929417928),(496,9187528013879472496808),(501,69521130730617819446427782),(515,1008885484522561551),(516,75264044999738604926918859),(518,5050929125818863023243814822477969),(519,76473229078273864857125019),(523,15100928145),(525,981897982156300426),(526,41543283790825746581670934305632829578),(527,986391685037965471),(544,27808651491857247890653213),(546,60148302691345953974730774),(547,10551929455767118389273),(553,1139547611231699122),(554,129207784661199),(558,14362787926),(561,616563056637872164008596078737),(566,5071152112789361013395944358772882),(571,1734183111707314012174),(576,3948017612972844769294),(583,3948013102774603866126),(584,1089988771796639890),(586,76171514222288909436125344),(590,616563056637867657661196656834),(591,1292596872448065618),(592,1071978770997993614),(593,963870386419859479),(594,1139534415481405600),(595,76472970819354333613318338),(600,9187591041181961060522),(610,609136927743901839185151672526),(612,9113587888804125139090),(615,4665414777546453007189362027651104),(621,10551947467966604615705),(622,9187505488733838868674),(623,31131869222130632009891854),(632,708163969013839053447290413078),(634,626470808561485763232178651289),(636,41543425789977706497502604660720369832),(647,1008893188419747873),(651,626473226708304410220338454698),(654,9187577560622870315190),(655,8781650092016235233422),(662,3394610780564323778574),(669,9335079443522806939842),(677,9335079443521531822237),(679,255042247670868609510165127182),(682,591801232098490227473779966098),(683,4990022473165680938130738888556696),(700,166037463359530),(712,194620672491619),(713,194621209395299),(717,16242262243),(727,131407344902371),(728,1094502817254269082),(732,26297162157928485549760526),(733,1121525515335483579),(739,1116994972638502939),(746,128108541313192),(747,74962477686174994006343846),(758,1071985919367135402),(777,1139546511720079547),(787,15827824379233561034778),(789,76473708765680675019194525),(805,1121524965713928361),(806,9224489064268779978932),(808,1135041812513849524),(816,1139513522142937256),(818,5132063721132041235705038399504528),(819,136354542657566),(855,14351864145614343323654),(857,126033542186047456325828627),(858,14942159955973048975366),(860,1842000837849972770),(861,529900602323420393603804086286),(862,17780270358322627436565575306704035857),(863,3514655),(864,3547451),(865,1747425245675192354),(866,75566497648920365718945964),(868,3481873),(869,3514641),(870,3547409),(874,3449113),(875,3514649),(877,3416349),(878,3514653),(880,3383583),(885,3547423),(886,1805972040831008802),(887,3187043),(888,3186983),(889,3318109),(890,1824004033674281026),(893,711649014735487006),(896,3481903),(898,3547439),(900,2029367053930761338902),(902,3547447),(905,2744635),(909,16242229475),(913,1126033511935500463),(918,1121531563521876121),(920,619038936716429399463579328666),(921,3383631),(924,8486430102296889712670),(925,3514703),(928,1013412732509347982),(930,3514711),(936,3514715),(938,1013431976714764445),(940,15705358563),(941,16712130787),(943,3449191),(944,3481959),(947,3416427),(948,16980385949),(949,75566055066678583721443484),(951,16040878255),(953,3416435),(959,5071218968200906540776716456509634),(962,10551893412126692392977),(963,1508738864477782058),(965,26296350451642499535708185),(966,8781663602815117344928),(967,3416411),(971,73451061959058199235788944),(980,810742502202146832),(989,810742502202212376),(1008,75264044999737504878420162),(1016,810742502202245148),(1033,581899828622088310364711403550),(1042,837768498281513018),(1047,95668720107664),(1049,8043618171432042995739),(1050,1121529913046163637),(1051,8301998703555919413271),(1052,1532661681086084136207120090305598030120410159588342677518),(1054,9224444022773873467435),(1056,27808651527870649867649038),(1058,138550546104488),(1059,138005421293784),(1063,133606435250398),(1064,1089987120515678387),(1065,12765561280206010277917),(1068,238047421874190),(1072,71939572589096243238879400),(1099,188030850195478),(1104,71939572755750322387411149),(1126,5801338663746843266007961497813024),(1127,626470808081834385219975282890),(1159,1026942225639678146),(1163,2941231),(1165,8486213921819200970767),(1166,86441553801710807428620317),(1167,1026940026280878283),(1170,1360143716006092842),(1172,137454927306947),(1176,7637848342013284106256),(1180,9076798001593903030422),(1181,1126029111271481483),(1183,123705729663118),(1184,7490080713748104462364),(1185,619038936716433916809383772314),(1186,626473226154857061359633514649),(1187,136904768675993),(1188,12684861498),(1192,3481935),(1194,355825055646957582),(1195,3449143),(1197,2842939),(1198,3416379),(1199,2580767),(1201,1135009372759654556),(1206,9335079445721964413122),(1210,76472970819353232557736090),(1211,233649375330318),(1213,1126021967399051459),(1216,139105000005852),(1218,3449175),(1219,4665414770292824302502204343287850),(1221,10551803340134145040398),(1225,1013431976446206097),(1226,1121530462735163553),(1227,2810191),(1231,139099966382240),(1234,1121531563521482921),(1240,139105000005820),(1242,8191142586633432547467),(1243,1139547611433165016),(1244,137451504287917),(1245,1126035163082170546),(1249,1108007568553828502),(1250,932341340804694166),(1251,18136064262251954405949466),(1252,18136064257745605194104854),(1253,1076488417939357864),(1254,133606435250346),(1255,1139545961628680411),(1256,1126035162276831439),(1259,1139547611231748312),(1263,123705729638542),(1264,1121531562716569815),(1266,5801279234161443803774831741747232),(1270,26599578080260235488075790),(1271,32342123337914710390685710),(1272,995414275643351176),(1274,1108016365720592550),(1275,1126035163082170578),(1276,1734165097308804530190),(1278,8486340030308973068315),(1280,16712122597),(1281,11342684305),(1285,19949452987168099316097063),(1286,1734183111707314012177),(1287,3449203),(1288,287236849089221411937397956634),(1290,1126003273485410347),(1291,16624574905800796888285198),(1293,163423802844818827630396653574),(1294,264939117601768096700259516422),(1296,16576725078),(1297,136905774481494),(1299,999886538988011662),(1300,15101034655),(1302,34758831188952051322503190),(1303,1053944579265749130),(1306,1139539913844965591),(1307,40878690055532223673226279792986652828),(1308,1117021362932006955),(1310,916152101820617309772573466722),(1314,136905774252086),(1317,1126036812014010583),(1318,3481963),(1319,1126036812618096810),(1322,616568497431263240245877539005),(1323,72241730450702581410390176),(1324,11585073225236054728730),(1326,135796867489878),(1327,1126021967331745946),(1328,123705729695894),(1333,11437373169657520111647),(1335,8412728729038447247554),(1338,74357129233564152391491731),(1339,86446239720617418101612566),(1341,9187505493132019597506),(1343,8412710709141372993730),(1344,1121531561642369184),(1346,1071985919098699963),(1347,99517480566928),(1349,67103389839423492452515999),(1351,1013431976446238880),(1353,139104999907541),(1354,626469901608830602032426057922),(1355,86441553675596823252877329),(1356,1126002722791047322),(1358,1417376),(1359,1013431976714641568),(1360,1049436031634735248),(1361,8597196170325097259168),(1365,9335110969269954388122),(1366,139104933011672),(1368,1139544861244612796),(1369,6715398548333900587023),(1370,9224371956382669840538),(1372,75264709082526907604025542),(1373,27808651491856696322809878),(1374,1013431976714674321),(1375,1292566082363932698),(1377,75264709082526907604025494),(1379,16926990841650492131688462),(1383,12617752729),(1384,136905574121703),(1387,136905574113449),(1388,4827795386404672313381509469323434),(1389,1126034609567867050),(1390,10551803340134145040406),(1391,711654513233231905),(1392,139104597467356),(1394,284753715345052483775252078606),(1395,26599578080272879938953242),(1396,11342708881),(1399,8412728729037172129949),(1401,12550643865),(1403,9335079445721024839833),(1404,9076798002144061571207),(1406,15101034649),(1408,1121520017039089872),(1410,10551929453568162258970),(1414,111829881547431942942285874),(1416,139104933011676),(1417,94904624852840169098043423),(1419,4766935778193287541307972288839874),(1420,8929282601297611768013),(1422,12765561280205473407007),(1424,616563661100750440629039333570),(1427,11437373169657520209951),(1428,819754099772031030),(1433,1734165097308804530193),(1434,139100771664026),(1436,10551893412126692425745),(1438,2914900833214291722257),(1439,3357676760020258340878),(1441,1139548159779446972),(1443,981886983818403975),(1444,2914918847612801204241),(1447,2914918847062709837841),(1448,16980345019),(1450,2914900832664401690641),(1451,284753715160549037883389132806),(1455,71032804635587153480974523),(1459,3691784811453211507453265604501529),(1460,10551929440373620023313),(1462,95668787216528),(1463,1126035162545266895),(1465,8966158075594867597478),(1466,5132063721132041249219137427275970),(1469,8486322008206566809616),(1470,9335178537559559733465),(1471,609139647531830052522932469958),(1473,133606435250378),(1475,1107984476393537704),(1477,9076870067985174831270),(1479,75566977521002251280015530),(1484,619043167846122103570580537546),(1487,619040748739955635969806680235),(1492,1666447868389384242),(1493,128104782889104),(1494,41543283790825746618586944853128102092),(1497,9224385467731911721114),(1503,1126036811812757726),(1504,29922832695026112912244742),(1507,16979828881),(1512,1071985919098839245),(1514,199018785882147),(1516,75566792796825545340256426),(1517,1126032963521822890),(1518,1121531561642696905),(1519,1135041812513849533),(1520,136904701575337),(1521,1121520016703463627),(1528,136905506881717),(1529,76473745663674071131947202),(1533,12765664862997775466522),(1534,1121529911972421813),(1535,12550799533),(1537,1139547611231731889),(1542,1121531561642729653),(1543,1139547611432943829),(1545,626473226929633823804744073410),(1547,34758831188952051053969430),(1549,74357867112334850120081609),(1552,1008927827197239452),(1553,10551929453568162258958),(1557,1026942225639629000),(1559,1121530463339176105),(1560,75567051312482144940105938),(1561,8265118743802924302488),(1562,225331384312115152915699851293),(1563,86441553801713007995387935),(1564,851282596369686674),(1565,103365905473693),(1569,34760233285634986286137366),(1571,12618090910408166268950),(1572,12618090910408166268998),(1573,995415378242396298),(1578,837756402579759239),(1582,1139547611432943797),(1583,1139548161389854901),(1584,1126036812014084318),(1585,123709823770769),(1586,626472923923402159352547131552),(1587,1139548160987201717),(1588,9261310487122358526118),(1590,12148015261),(1593,1049465169229701254),(1595,16926990841650492131713038),(1596,11812462737),(1597,1040428282691272873),(1599,1126003273486385299),(1601,1103514961828012178),(1602,986406526565638286),(1603,8191322738864864575623),(1605,135255702593743),(1606,1292565532004139034),(1607,609136020754357694537386868879),(1609,1094498968963571890),(1610,69823804979453883109982342),(1613,74357719596934551815241902),(1614,1053965470589640747),(1616,32340979549720044529565710),(1617,370238182395715762789137877871157315747846),(1618,1612351895698726950),(1621,1139544312361238743),(1622,1139545961427353775),(1623,111829918476942290041921591),(1624,1108014715849269435),(1626,2353044267738901761540322769477646),(1627,1139545961427353807),(1630,134706416558269),(1631,26296202859679909463449614),(1632,4827792911128909064962135377150123),(1637,963870386017198219),(1638,1117005966949605391),(1640,626472924550586951510668148888),(1642,1338767791695608632886698029719558),(1643,9335174031210683580598),(1648,927828394320977935),(1649,1058469622188712090),(1650,1035951071811723303),(1651,138555176984791),(1653,7600896314770914394139),(1657,1026919682966675591),(1659,8191142586633432539271),(1661,71939498793112749145948328),(1665,810742502202261534),(1666,7158151948349799022735),(1667,609138438938087858917432672390),(1671,130873082864690599911743510),(1674,990906280989515915),(1675,9003105614084372316335),(1678,846824135369716858559388114966),(1679,1504261105521385486),(1680,10967185759475759808119260886929063945),(1682,129207784399023),(1683,9076856557736384053414),(1684,36890255539784608810526375036708798598),(1687,75263934269717522324832431),(1690,1135028616763613340),(1692,8412728724089973784721),(1701,12765628834750780792858),(1705,3800421135786149535758),(1712,128108541386920),(1713,117112015798416),(1716,287236849089221411937397956637),(1718,16979984557),(1719,16979976365),(1722,1134993977986187297),(1724,1071984816164249742),(1725,9224493566767822160050),(1726,1121518367436062921),(1727,139104933011644),(1729,135255501307993),(1731,1126033513009365167),(1734,11342651537),(1738,26297051477451398841573393),(1739,128106460790951),(1741,13208332675371715977263),(1742,71032620132114319019442344),(1749,1139547610493419733),(1751,88521289482256),(1753,1121518367503048790),(1756,75566645434563578895384748),(1757,8966176092741350858926),(1758,16979845277),(1759,12148007069),(1760,56826586133326016416737911357667622918),(1763,1121531562716274869),(1764,932341339932188702),(1766,1139544861244530869),(1767,1035926882221416550),(1768,136351522848936),(1769,103372086810108647520796694),(1772,13355924648408021327914),(1775,139103322202299),(1777,1094478076094857386),(1779,15101034641),(1780,124806650757288),(1782,1026919682631073959),(1785,1135041812513841332),(1787,12617900201),(1789,1126035161874030767),(1792,386576056282925219763169146799176911298566),(1794,1126026915335561391),(1795,136904768757975),(1797,616567287767542334172327215302),(1798,1126032963521560651),(1803,139104597016763),(1806,9335169527058145960116),(1807,619036820284448719183235235996),(1808,1139547611432984789),(1810,136905708150985),(1817,76473561128674390548431036),(1820,75566645434563581043155150),(1821,10588949045255738941466),(1827,1135044011537260713),(1828,1013431976445943961),(1829,15100936345),(1830,75264561540101164989128865),(1831,11437499272096421175318),(1833,1053941280395296874),(1834,1026919682631098536),(1835,927840490828922958),(1840,139100771729578),(1841,3039519),(1842,1292596872448065586),(1844,139104933011688),(1845,1008926177123721291),(1847,16980541627),(1849,963853886832238615),(1850,8633913996085943459883),(1851,123157383315624),(1852,589330187723269991831885373575),(1853,711654509138894875),(1855,7896044219949998620695),(1856,963870386016215063),(1857,1008893188151312417),(1860,1035926881885814886),(1862,31131869208611586052374542),(1864,4665414770292676692496626244509728),(1867,1117019163639275559),(1868,10551803352778528759833),(1869,1094502817254269129),(1870,1094495120404390089),(1871,139104597467229),(1873,1819518574713471015),(1877,1540129),(1878,3948013102772724670481),(1879,136905708314840),(1880,91282533493058972573622286),(1881,139099832058001),(1882,1504258906229694478),(1883,1126033513009389775),(1884,10551749296938616569873),(1886,123705729695886),(1887,67708074123674889355853998),(1888,12766061180315008196639),(1890,708167595791243854139286085654),(1891,1013428677307007121),(1892,626473226929453661676230836394),(1893,1396207697397170198),(1896,589330189383521995011975905449),(1897,122607224758425),(1898,792729753094307879),(1899,15101034653),(1900,616563056637872157412197679264),(1901,18136064199188363872485390),(1904,626472924476863032754888368298),(1905,564568668182832007651624870082),(1906,13726043985930529177650),(1907,9224385467731911786650),(1910,1139547611231649980),(1911,15100936351),(1912,15975398314778928013338),(1913,11812462745),(1914,1121530462131003561),(1916,616563056637872157411526312093),(1917,626466576952141681112974074010),(1918,7504776311600451284117091019718690),(1919,9335174031210683621558),(1921,9335174031210213810370),(1922,139103456174248),(1924,9076888082933775646886),(1925,10035357556464658030606),(1929,626472923923402159351607328913),(1930,3947873480190233624590),(1933,14206428078128464511811598),(1934,8781582520977380917383),(1937,932341341543014539),(1938,626472924587498453506169782441),(1941,609140555001048095380328571046),(1948,10551893420373096783894),(1950,139103590383803),(1954,1139544312361263319),(1955,10588949062300115591190),(1956,4990062092083231716626004968849575),(1957,1135035761440448555),(1962,8043492070650799079567),(1965,74055635715979087561023695),(1967,6493519649415601799182),(1974,73148240181321486027882666),(1975,1139514072368586931),(1976,7017998476881165118530817162952710),(1979,1121531561642533045),(1982,8670987650767506587822),(1983,75264229480686291741327529),(1984,34760233245086644238106650),(1985,1026919682966642856),(1987,13208386729563971313711),(1989,7505387856700126030734667175772187),(1990,16980074656),(1992,139104865460392),(1993,139105000128693),(1995,233649375363086),(1996,1734183111707314044942),(1998,1139547610694869214),(1999,1139547061408850093),(2001,139104530202811),(2002,99517682008208),(2003,7600896314764337471503),(2004,1121525515335483611),(2010,39050595893327641797082851960861999260),(2012,16443154608),(2014,86446239585456102966550550),(2018,139104597401773),(2020,103366241140880),(2022,1053939631262097546),(2026,5111736737223424341354503775911968),(2028,619043168325764470534365855882),(2029,1134992874111721499),(2030,68009678195595015816872070),(2031,8043492068451037167649),(2033,10551947454772330766350),(2039,10551803339584254976022),(2043,15100977309),(2047,5801308944722386652897029327806496),(2049,71939277553791499863572624),(2051,981871590654828571),(2054,139104999973021),(2062,9335052420824926757018),(2063,9335110971467836547242),(2068,381150314203858537680971371703100139249674),(2069,9224444022774075703470),(2077,9187586549128481046672),(2079,54408008319311270918627343),(2082,8043492070644355678235),(2085,68009973379528992322863238),(2088,9224480055966859477174),(2089,1126030764498788554),(2090,27808651527885493341773846),(2091,12765561280206010277919),(2095,138553566372055),(2096,4990022473165680812016753370611795),(2098,355825055646957585),(2102,1126035162545242287),(2106,75264044999740253590274205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1640690 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac6a5815f111d 0x3ab439a88190f1e 0x14dc3fb88df03de 0x15c54f852b0a92) (w 0xfb41f288c10f5e 0x242c010845f08ca 0xc2448180a90756 0x14dc094402191d6)) (q (w 0x365440c81f1153e 0x288c19a83bf0faa 0x242c33e8cad1212 0x1c6c47e830902d6) (w 0xea400185fd04ea 0x11943d7845f1182 0xa02bc02111d6 0x8413a871b1a4a))) (q (q (w 0x407c76088de8153 0x160c132852b0a6e 0x1e3c4848a7b05d2 0x1fdc74c81570dc6) (w 0x7fc0fc88190faa 0x242c054888f03e2 0xc2400188ab11ea 0x8413a871b11d6)) (q (w 0x2422054c0570752 0xea402b80a91db2 0x23ac18488ab11ea 0x2a633e82f080af) (w 0x1fdc0f881571031 0x23ac18487550b0a 0x4a433586968253 0x994140888f05d2)))) (q (q (q (w 0x19f4656896d0152 0x8402b89091216 0xc2400188ab11ea 0x7dc13a871b11d6) (w 0x860f087848007 0x381202bc4e30fad 0x3a7453740a98d16 0x3ac62e86608253)) (q (w 0xedc5aa40eb9502 0x196460d8e0b0f8e 0x5ae3db87cb02b2 0x1e420f7c3711afd) (w 0x15040f7820102d6 0x1ed45a8896d0a6e 0x1f3c07581f903e2 0x196402b855b0f8a))) (q (q (w 0x4a402e40eb8fae 0x3ae07587d88253 0x5ae02b8aad0fb1 0x19fc5d98c550249) (w 0x13442658e0b01ba 0x2d241db83f90fb2 0x358c3db8157167a 0x8040f887b50f22)) (q (w 0x156c2c2875503b6 0x5ac3e3865900ae 0x49607587c10002 0x5ae21686592075) (w 0x5ac4c9896d0fb1 0x156c3e287cf024a 0x14dc3ec412580ae 0x132c23790570f96))))) (q (q (q (q (w 0x2cf437183b70f1e 0x1edc04181571316 0x8040f887b50f22 0x162483a852b03b6) (w 0x1f3c3e381250b06 0x1f0402b855b0f8a 0x306a092c0eb0cb2 0x19643ec896d0a6e)) (q (w 0x1f1402b8583024a 0x1f620b5c55b0f9e 0x196402b816b136e 0x19640d287d880af) (w 0x1f3c3e2812500ae 0x80447640578fae 0x5ae04a8caa824b 0x6963cd808310d1))) (q (q (w 0x7de3d880831185 0xb241638c670cc1 0x90e1b8868102ee 0xb2433083731cdd) (w 0x23840fb803e84eb 0x14ac48288c31036 0x9d40f88b511bbe 0x19240ce810d059a)) (q (w 0x39bc18b835b02a2 0x1a041b882c90cc2 0x3cf4250827e807f 0x154476419d86e2) (w 0xac4157803f033a 0x39bc56d86490566 0xe2434082c90cc2 0x9dc063403f86e2)))) (q (q (q (w 0xfe0008243007e 0xe8467281d11021 0x22e47359064833b 0x7461d088e90f4e) (w 0x7de4078a0d0f49 0x31c121c2970711 0x90a063c3710002 0x3adc74b424386e2)) (q (w 0x352c04088c30556 0x24143d8878f0e02 0x206c0dc86e30dce 0x39bc29584a30c7a) (w 0x54400083a10402 0x31c1218a99007e 0x2ab447042758d02 0x2d442be81db04ea))) (q (q (w 0x145a13ac0c71f1a 0x14dc0cf82751c3e 0x2a641ac8f8d16a2 0x31c1b886810486) (w 0x67c1b88afc833f 0x31a0cfc3711452 0x3afa063c19f1f46 0x5dc1bf8be107ce)) (q (w 0x39bc32484af0cc2 0x1c6c3ad8bbf00aa 0x31c01f86810b36 0x14fc122419f83de) (w 0x19dc26a857d0406 0xb44130803f0742 0x76c063866102ee 0x19241b881ef0716)))))) (q (q (q (q (q (w 0x676000819c8487 0x14dc0f5844503ed 0x2a1449483f9033a 0x117412186a70cae) (w 0x128c0cf852b0006 0x97c130803f0742 0x19840bb82d104ca 0x2f641c581db018e)) (q (w 0x3cf40f780010d02 0xbfa0cec64906e2 0x674362828b0016 0x1a04000864917b2) (w 0x7bc063803f06e2 0x67634083710d32 0x90e1ab85651a51 0x13ec2f486a70ced))) (q (q (w 0x90c2a88c210856 0x14009800b0516 0x12bc641885106aa 0x2d7c01a820e8487) (w 0x154461085bb074a 0x5e40e281c30382 0xd6c362841f0366 0x97c0f881ed0486)) (q (w 0xe2c0bb826104b2 0x1924257866117b2 0x67c0ce8dbd1cde 0xdc479e86810002) (w 0xd60f780c7007e 0x22e20bcc6570b85 0x239c43787a70346 0xd45a8419d90aa)))) (q (q (q (w 0xbbc7d28176806b 0x2b1a0cfc3710002 0x27e20d9c477142a 0x440d81171d2e) (w 0x76c0f883a10946 0xd401f83710716 0x45e1b88de70002 0x45e08b803511d9)) (q (w 0x1a043628f6f1c39 0x49601a81248383 0x1cf423b80151015 0x1174132885903ee) (w 0x3adc67084a303b6 0xe840f88681022e 0x7046ef81250002 0xd40638371007e))) (q (q (w 0x230c4f78904802b 0xd740a8881b11c2 0x3adc6708ddf002a 0x31c1b886810382) (w 0x4940ed8117006a 0x5601f83a103e2 0x7061c48fa51c39 0xd400a884f06e2)) (q (w 0xfc02a8125022e 0x1f340838dd2802b 0xd400a88ec822f 0x320a00ac3710716) (w 0xed201ac0df0c2e 0x24a428c842b1842 0x12bc01a86c50bd2 0x3cf40008b511c2e))))) (q (q (q (q (w 0x1a0435681ff15e6 0xdc4063838b1da6 0x702063c015007e 0xfc1b8838b03f6) (w 0x31c309875b002a 0xe2c76986810d5a 0x31e00a803f06e2 0x43408fa317b1)) (q (w 0xe2c0fd8fa503fe 0x540bb803f06e2 0x17e42fd819c824b 0x117409280611f9a) (w 0x7fc0bb803f0002 0x541b8838b03f6 0x4245064061818e 0x4408886f0f4e))) (q (q (w 0x18459a82650742 0x76c0ff81fb03d2 0xdc401f80150716 0x95a00ac00108ba) (w 0x1e6c43a886304de 0xe82030c3a10fc6 0x3bb448240c7993a 0xd0c04483610006)) (q (w 0x2574000845d02ca 0xc7768a38824b 0x18dc3ae85910c1a 0xd841868ab10d72) (w 0x70610386e30ee6 0x55c4a181f90fe9 0x23740e0834302a2 0x229c371895d024a)))) (q (q (q (w 0x9bc13382e111e6 0xe8413680011cea 0x2372092c015018e 0x5940ed87f51df6) (w 0x6fc0de815102ae 0xaaa0e0c8f3114e 0x70e3738701045a 0x229433f85370249)) (q (w 0xe84137833f018e 0xda40ca8852824b 0x1ad438f847b0d66 0xd0c18682150dda) (w 0x8d409288dd02ca 0x81c1708329164e 0x9bc452826d04ce 0x1e3c4ae84b30742))) (q (q (w 0x49637289570dc6 0xce445f8af70fa5 0x8b40e18a6b0116 0x229c3728957024a) (w 0x31c1d0826f11e6 0x31944824125867e 0x22fc3d684610402 0x23cc453808b0102)) (q (w 0x129c776419580aa 0x494001845d155a 0x229c7a58efd018e 0xd843b9823511e6) (w 0x6fc371895d0686 0x8b43618161054a 0x282c119820704ce 0xcfc73a826f114a))))))) (q (q (q (q (q (q (w 0x3b22063c0010742 0x496340837118be 0xcdc06341618002 0xccc4fc8c77018f) (w 0x1eb440b81950202 0x8040f887d30fea 0xa8c0ed81ff03f2 0x2234452800110ea)) (q (w 0x23a4482890702c2 0x5bc43a41ef84ca 0x58444688a50002 0x5be483890504ca) (w 0x5bc19480c70649 0x1b9437389570e02 0xa8c0ca81010382 0x584446800110ea))) (q (q (w 0x9944748905120e 0x3c242718a8a818f 0xca20b7c65717c2 0x255c1718323026a) (w 0x8d437f87030d96 0xc0b788fb1d62 0x9843d68e69010a 0xdf472982d104b2)) (q (w 0x21d41c78a9d0716 0x23cc0c488bf0002 0x241c02a88a7120a 0x1f4c063881711d2) (w 0x7bc1328161111a 0x2db2063c907120a 0x13dc0fe85850086 0x241c02a81ef018e)))) (q (q (q (w 0x229c47988e9120a 0xa405340c78546 0x45308ebd1996 0x3f7406c812a8053) (w 0x3660008029168e 0x120209ac2a31471 0x214001845d08f2 0xf943ce89d71c16)) (q (w 0x15ec4428d3907de 0x14ac29b854112da 0x5be444887f00aa 0x221468f8997188d) (w 0x2c440838003119e 0x247c042845d0f82 0x358c26a84e309ee 0x5bc23185850f3a))) (q (q (w 0x4d40c48c651102 0x473a887f1112 0x3e3402a80c704de 0x27420b7d05f026b) (w 0x37020cac65718d2 0xaac1e186ff130a 0x70611a81070a9e 0x1e404081191039)) (q (w 0x13c46283dd0382 0x117408387b31202 0xa20e0c00110f6 0x3ab4296881d02a2) (w 0x65446283ff010a 0x29bc21188e30382 0x22cc3d987d914f6 0x96413082d11856))))) (q (q (q (q (w 0xdbc3fd88450442 0xa8c1c78a9d0716 0x13540638271040e 0x13dc2bd856f0a56) (w 0x4d40b7890d09e6 0x22cc3f041c1821a 0x7be46280530b0e 0x21ec121c1070fb1)) (q (w 0x13e000845d009e 0x207447183f9049d 0x1ccc79c8d1f0872 0x265c25b42458dc2) (w 0x1bd42ed84750872 0xec19b8215143a 0x1b4c01b80b701da 0x78c21182450d8e))) (q (q (w 0x1ecc08e8107010a 0x22c4459887b0fb2 0x9c413482070002 0x7bc027865701db) (w 0x884129826105a2 0x117426a88450ff6 0x43406384f70002 0x2a7409a816f0382)) (q (w 0x24341c5836f071e 0x35842c4416f826a 0x125465e86a90cf2 0x4a424a41c18716) (w 0x16242c28eaf093a 0x117405f855b0cb2 0x19e205fc90d0002 0xe2c0e08cbd04c2)))) (q (q (q (w 0x4a64868657071e 0x2112122c90d092a 0x1aa47b68a8106da 0x24340008585021a) (w 0xb9416c8a1c821b 0xc9c192822d0466 0x9fe000887a84eb 0x43613282450219)) (q (w 0x19545408a9d1089 0x5bc086890d17e2 0x43609a8f4b026a 0x496477812511d9) (w 0x994000810d193a 0x4960008124821b 0x9d416a8de30005 0x1b944ab8265197e))) (q (q (w 0x1bc2984135837a 0x66423d84750336 0x3a40a980d106ce 0x1bb450e86f30e3e) (w 0x4d419b8321042a 0x1b94134826f040e 0x1b8c36d8233045a 0x4d60408101037a)) (q (w 0x3a40a9906101a1 0xcdc1908a1d0196 0x5be119822d0202 0x9d40d986870005) (w 0x4d422e855b02de 0x6f44fc86e512ae 0x20743ec81010102 0x1ecc13f80011162)))))) (q (q (q (q (q (w 0x9941518fc90962 0x27e409a87d882df 0x6f43728985112e 0x138c22e827f0102) (w 0x5bc27184a30002 0x4d640e87b30002 0x3ae251810101d5 0x2f840b7ce8d1201)) (q (w 0x2040ed827f09c6 0x8043d981f1103a 0x2040b741b3821a 0x3ac3d98be102df) (w 0xdb4422827f103a 0x7c43fd813506d6 0x76c0ff81f90402 0x4340928161018e))) (q (q (w 0x2312122c00104ca 0x173c115819501da 0x15f40b789f90cae 0x6cc22e824509aa) (w 0x2114110825301d6 0x20409a836d06d6 0x1fec3d988b3103a 0x31c000816104fe)) (q (w 0x8040fc81ff03b6 0x434132812503e2 0x4d6000887881db 0x188c2ab857d16a1) (w 0xd463f8adb05fe 0xdc400a8e61166a 0x243473780550d02 0x4940ff81f101da)))) (q (q (q (w 0xd608682650002 0x1bc24b8f0b0de9 0x3441b381990336 0x287438f80e902a6) (w 0x31dc19b82150dda 0x1b94134826f040e 0x1b6c4fc8233045a 0x6f437386c90dc6)) (q (w 0x29ea037c0810202 0xc4db84d52052 0x255c037832104ea 0x195c4fc86e50daa) (w 0x4047488081037a 0x1f943ce88051e96 0x7e410081f10f82 0x21f464e889103fe))) (q (q (w 0xd473a887f1112 0x9c413782070002 0xd608681db018e 0x1be49289171f0d) (w 0x462063c10100ad 0x3ac3e040ed831a 0x1ecc50682570202 0x7c410087fb103a)) (q (w 0x2bf41c581db03f2 0xd400088ef04fe 0xbf46f38fa4821b 0x1ec20a9c0011afe) (w 0x7e410087f904ae 0x77c12b416183b6 0x5860b0838a8337 0xa8c0a988911036))))) (q (q (q (q (w 0x1ec20a9c10d006a 0x7fc10080eb141a 0x206c09a838b03b6 0x21442ab41b38002) (w 0x2bf432c84e3042b 0x1a6418b81b31afe 0x40a98681002a 0x28a40868055006a)) (q (w 0x320c0058fcc82a7 0x1a0434c8c5f17b2 0x3e9a0d9cd7f0002 0x257422e8347192a) (w 0x29dc1db86e315ce 0x19c08085cb1f32 0x13541f985d51022 0x19d433988d70f9a))) (q (q (w 0x7d40f6824d03b6 0x1a84351867f03f6 0x317c7d280050716 0xbf4181821f0c92) (w 0x21bc6bf859b0366 0xa8c000815311da 0xe2408682d5006a 0x40402b84a280cf)) (q (w 0x40ed81ff08ee 0xed2086c81d04fe 0x3be47128aef0136 0x1ecc0ef84768137) (w 0x34e427b802282a7 0x77c03b4023881a 0x206c3d887f91122 0x42411a89c88367)))) (q (q (q (w 0x22442e3845d11fe 0xf4c530881b026a 0x37c33d81431e8a 0xe0c61c82fd01b6) (w 0xd8416a800106e2 0x28343d941f58626 0x20740ed82011d02 0x36c530838f1c96)) (q (w 0x50c17e82ff0696 0x243418980010262 0x8041c7424583ea 0x9be086838e84d3) (w 0x207413487b30102 0x30e406d80df14c2 0x40fa8245069a 0x9ba122c067006a))) (q (q (w 0x2744462881d0116 0x9c677786a30d4e 0x8040d8c1b1142d 0x2b0c22e838f0212) (w 0x417f885101b6 0x9fc486831305aa 0x6c213aceef103a 0xe3c725820101d6)) (q (w 0x6c640e827f0002 0xa7c3d982010045 0x285c1c28081043a 0x11740c6810920ea) (w 0x38c56189f71862 0x9d40d88c3901b6 0x1d644808605046a 0x22cc777881d04e2)))))))) (q (q (q (q (q (q (q (w 0xa8c000890d04fe 0x19c18982d5006a 0x8e12286a70d46 0x1e4c3ce81571391) (w 0x478d80811566 0x192c12341b18546 0x257c75c42719cd2 0x22442e387b10682)) (q (w 0x76c10082711036 0xe0c1b082d5006a 0x2984071831305fa 0xdc461c80db01be) (w 0x4dc1c7800100ce 0x30e417e80e313ee 0x1a9c01183710702 0xc4c00082450d46))) (q (q (w 0x2b7c12b402380ce 0x206c3fc88910f62 0xb4412f8271028e 0x35c53089f7026e) (w 0x1a9c06d80df01c6 0x7d461c82fd0d46 0xd400083710706 0x8c14d83870626)) (q (w 0xebc08e413780ce 0x37c06b86550136 0x461c82fd12c6 0x3a0423b409b8626) (w 0x476000808103be 0x1d04014809d0255 0x13dc08e881d14c2 0x195417c8a8109c6)))) (q (q (q (w 0x1ecc48682a30002 0x20740758708813b 0x24040a38a61046a 0xbfc72380db01ae) (w 0xdbc1a587fb013a 0xb44130825f0136 0x9fc45988450442 0xe1c14d8137121a)) (q (w 0xb5401a80010046 0x19ca011c0670626 0x2e1c1308e471e56 0x240413783130536) (w 0x22c50b84df0456 0x243413f881d0212 0x154029855f08ba 0x8c35486ab0ab6))) (q (q (w 0x19c16a80350002 0x76c0ff80988047 0x26e29b8ee68133 0x27604081df1f31) (w 0x37a206bc4df130d 0x18f4123875915ae 0xe0461c82fd01c6 0x447688ef06e2)) (q (w 0x19c01180db8626 0x1c5c38089248047 0x38e171834100cf 0x1f34741810113f1) (w 0x77c55f898a8257 0x1f0209bc08102ae 0x18d400141478202 0x91608581b883eb))))) (q (q (q (q (w 0x91e34083710d89 0x95e34089b90d89 0xe320b5c16b0029 0x7f43dd425f83e2) (w 0x4dc76d87a90202 0x9be114808b02ae 0x3ffc03d90450689 0x1bf4381895d0d7e)) (q (w 0x15429b897a80f7 0xd40798f9884e3 0xf340708a7484eb 0x1a9c355801505ee) (w 0x1840a882f681c3 0xd415180011f32 0x40423b40618046 0x56c1b18a1a8517))) (q (q (w 0xa965cf8e60853f 0x14ec0e842af8d46 0x270c2698d7d089a 0x3dc083807f08ba) (w 0x21bc47686a70d56 0xd945e042e98002 0x20446de87ef02ba 0xc341c581db08ee)) (q (w 0xca4192822d0466 0x443786ff12ae 0x1bf44ae8341068e 0x235a175c0350552) (w 0x1fbc174815f0a4a 0x6bc0f681e50f9a 0x54435186ab03a6 0x40743f741af81ee)))) (q (q (q (w 0x2044589815711ae 0x11bc06782eb035e 0xd1c306860f02a2 0x35fc001888705c6) (w 0x447488ed10de 0x1a6431b89b10d56 0x1bf43b9895d0d46 0xe2415780350552)) (q (w 0x6f2067c2a30046 0x2bf43da81011d56 0x6be00087e30fb6 0x39ec0ab8111101d) (w 0x35fc00142e98d46 0xbbe401881b05c6 0x41748347037e 0x1f02178c6a3201a))) (q (q (w 0x201457e81bd03ba 0x2bf40a341dd85e2 0x51e0008863100a 0x1c0c35f8eab1315) (w 0xd1c17780350552 0x6bc0ee814705d2 0x1afc37e895d0002 0xabc01a82a90e06)) (q (w 0x403415180230712 0x33c51486a3019e 0x9844f0811c819f 0xb4c3d9881d0ff6) (w 0xe2c10081f103f2 0x2bf435380350546 0x98a08ec8ef121a 0x51e47781db03e2)))))) (q (q (q (q (q (w 0x47414b83590716 0xd415487030d7e 0x33e06786a30046 0x1c0c07586bf028d) (w 0xd400082ad1e36 0x20740ed88ef04fe 0x33e067838881d7 0x93a0eec2e10681)) (q (w 0x8dc279881d14de 0x1fec42281e317c2 0x224c4a4836d06d6 0x23bc459827f121a) (w 0x1cc41c2423791f2 0x51c0a8828f150e 0x8dc19f834503ba 0xfe420180930d7e))) (q (q (w 0x1f6415489550e06 0xa8c4ae88b111f2 0x22cc0678361006a 0x2314119822d120e) (w 0x9fc11a890113a2 0x1ecc35186a711de 0x51c37e82a8828f 0x2ba44224147806a)) (q (w 0x23bc100836d06d6 0x10e4537809283bb 0x118c6e3873b0b9a 0xaa450088450e06) (w 0x1aac01a829b05a2 0x2314459890d019e 0x80435186a713a2 0x51c100838f11de)))) (q (q (q (w 0x23bc13f82351202 0x23bc0f880ea828f 0x35d45008ef881d7 0x1a9c40e84a3037a) (w 0x1aac2c484e31166 0x8de00088ef121a 0x16343048d7b0005 0x35ec197424f88de)) (q (w 0x3043ac8b6d150e 0x177c04988c50bfe 0x285c25b846f049e 0x9fc35180230546) (w 0x261437e8767120e 0x4271845d09aa 0x1bfc38186bf046e 0x41d41c78035055a))) (q (q (w 0x161c3538a0114de 0x3ac2c484f31166 0x243447786ab028e 0x8de121827e8183) (w 0x1624271845d0182 0x23bc48686ab0002 0x24a060c14701d6 0x231423784390a42)) (q (w 0x1f84487891f096e 0x1a8c35584d509da 0x90e47788b3121a 0x161454781210929) (w 0x1a9c50086ab0cea 0x138c121845c8243 0x45008e250242 0x23bc459890d0d4e))))) (q (q (q (q (w 0x2a3c7578a7e8487 0x138c56189390b0a 0x90c07b823708ba 0x261439d80eb0182) (w 0x51c15686ff0e06 0x1a9c35580350002 0x30647788b3121a 0x13dc33b8aa30241)) (q (w 0x22cc47780c103fe 0x30635386ab121a 0x1cb427b86950b09 0x3ae35386ab03fe) (w 0xd4090cf970e2d 0xc52f8bf2828f 0x5440af82e311ae 0x1fbc0a383450682))) (q (q (w 0x3894075886f110e 0x1aac01a80011402 0xdc41b086a70d46 0x90e06780c10706) (w 0x5440af852711c1 0x13bc2bd891f1e2a 0x37443fc82211c92 0x90c47689051122)) (q (w 0xdc41b086a30d56 0x3041be83810706 0x5cc4704243819e 0x22443fc81ff094a) (w 0x39a20b9c8ed120a 0xc127c4530b5e 0x221c0a3834105c6 0x5cc075826390de)))) (q (q (q (w 0x8c01a80010486 0x3041c1837106c2 0x4841a040eb819e 0x98a090c00305c6) (w 0xd8401180350002 0x5ce06780c106e2 0x200c43681f1039d 0x1a8c355815f02ae)) (q (w 0xd0417187e30002 0x90e0018001068a 0x22144aa83f90efd 0x1f044408107188e) (w 0x2614121887f10c6 0xaa437e86ff12ba 0x138c001869508ba 0x2f84127867309aa))) (q (q (w 0x8c01a80010442 0x3041c1837106c2 0x5cc4e880eb019e 0x482075c6a30d4e) (w 0x20947828b2908a6 0x8c01a800101d6 0xdf41c0837106c2 0x3282075c0cf0182)) (q (w 0x394c74482e3046a 0xaa2090c8251652 0x3e1c4454263806a 0x1d7c121888d10c6) (w 0x98c37e86ff12ba 0x48411086730d2a 0x3ac3ac84530006 0x1a9c01180350002))))))) (q (q (q (q (q (q (w 0xe041c1837106c2 0x5cc06780c106fa 0x3b8c204877e81d7 0x98c03d85370ed6) (w 0xe3c0ed820103e2 0xc090826101e2 0x43ac860508a6 0x1aac01180350546)) (q (w 0xdc41b086a70d46 0x3041be83810706 0x3ac2cf8173019e 0x7c455e8b6c80f7) (w 0x25b413786fb1826 0x395c0088007001a 0x20943f88b290452 0x1ec4e885cf0b9a))) (q (q (w 0x40b980eb0b3e 0x1a8c35580350546 0xe0c1b883610d4e 0x33c060837d0702) (w 0x1ec409b881a80f7 0x23b401a820103e2 0x14dc138894281d7 0x23b40a8815f11c2)) (q (w 0x48478a89048243 0xe046e8822101d6 0x1a8c1c187f906fa 0xd8406083711122) (w 0x333203dc07b019e 0x3064768abd08b6 0x30454a905116f9 0x260454f85850b0e)))) (q (q (q (w 0x1a9c35186ab0002 0x306476890d00f6 0x23fc23780e303e9 0x1d442ff85070eb2) (w 0xd141ff87191186 0x14dc470815f0882 0x224407580c10a56 0x4d43538023006a)) (q (w 0x23b480687f9120a 0xe22060c6a3121a 0x206a067c371055e 0x20482888c301da) (w 0x1ec45a1864d010a 0x88c1c48699059e 0x1ec03c86a70002 0x33c06083611362))) (q (q (w 0x1a8c151802311da 0x1041c440ed921a 0x199a020c8ed0716 0xb443d8838b0102) (w 0x80410d417391da 0x1040b9838d04be 0x33c060836101da 0x8c151890d11da)) (q (w 0x15f434e40c180f6 0x4741308677019f 0x1a9c351838b0712 0x20240c440ed8182) (w 0x1e7c0c4411d903a 0x338408e80810f66 0x1a540e7818e823b 0x1aac806824f06e2))))) (q (q (q (q (w 0x1f8408c41f58d46 0x7d43d98085118a 0x24fc8258ccb0012 0x138c08e89df1d7a) (w 0xb44540867309ee 0x8c000838704c2 0x88403d80790d4e 0x20440e41198182)) (q (w 0x38c40141f58f66 0x404084cf102a 0x40417181b08437 0x2dec3c8879b0f3a) (w 0xdc4001821b0f2a 0x33842ff81f5049e 0x76c10081f103f2 0xd8408c838f1c96))) (q (q (w 0x8c01a800101da 0x1ea2076c0c100f6 0x7c40fa8377207e 0x30403d86a30402) (w 0xd84071411981da 0x17fc0c48e891362 0x114c04580031cae 0x2ca41148de91a06)) (q (w 0x41bb8661104a 0x1ec3518023006a 0x6c608c80ed0182 0x231433a84f31395) (w 0xe2c045831b1b8e 0x1a9c0d8881d108a 0x46407680c100f6 0x412c5378b468363)))) (q (q (q (w 0x1cb433a84e309e6 0x36fc18d836b08c6 0x2114500838b16da 0x86e75e80011166) (w 0x3c45b68d3918c9 0x86c1bb82291402 0xa8c07681190362 0x1e435386a30d56)) (q (w 0x84c076c0c100f6 0x7d410082f28233 0x894759811c8363 0x4646b681b08427) (w 0x28a121c07b01da 0xe041098243019e 0x1a8c07681190362 0x2042067c0c100f6))) (q (q (w 0xb4473b40ed880e 0x4044e44119859e 0x36340ab82e30f9a 0xe0c73b88870fde) (w 0xe241b0838106e2 0x1d6467284530006 0x21bc01180ad0bfe 0x3b408c88110002)) (q (w 0x304477837700f6 0xe3a056c0cf0d46 0xa0d8c1ed0232 0x1d64473845300de) (w 0x1e9c04288b90bfe 0x23a403d8023006a 0x2b40d8800110de 0x33c35188ef06ee)))))) (q (q (q (q (q (w 0x1a04152407b8182 0x195c7a48178815b 0x18dc71988d68183 0x177c30686110a06) (w 0x25743b38773068e 0x93415380090dfa 0xd415180010456 0xd1a004cd7f0006)) (q (w 0x25743b387731f16 0x117413e88b8819f 0x1fbc0af8f8108f2 0xf3c6ec869f0a96) (w 0x289c3f742138002 0x2c4c0a8815f1022 0x84c3b686c1068e 0x33c37e82a900f2))) (q (q (w 0x1a6471986a511ae 0x244fa8003006a 0x166c06085cf0b9a 0x221c00083cf1afe) (w 0x1ec1518023015a 0xa7c3f740098cae 0x7402883931b7a 0x177c0768205045a)) (q (w 0xaa41538341068e 0xa3c38286c1149a 0x46473b877b0eee 0x2431b86490c1a) (w 0x166c06085cf05c6 0x1bc473800100f6 0xa8c01180ad110e 0x2601a8d7f0006)))) (q (q (q (w 0x235c4088565139d 0x1f32028c15f02ae 0x2b3c40880ed0516 0x4641c581db03ca) (w 0xbaa067c0350c92 0x7540e9807901ee 0x59c0b2881103ca 0x1a64352867f11ae)) (q (w 0x54402887ef019e 0x2b444382e300f6 0x35fc00182a30046 0x7962a5869e83ab) (w 0x7b40e840cf819e 0x6a43e684db1022 0x1354624845d04fa 0x38cc46b838b0cea))) (q (q (w 0x33c3f78003006a 0x166c06085cf0b9a 0x195c03d83cf1afe 0x742067c0010546) (w 0x235c657845d04fa 0xf3c2cd8003139e 0x84e31b80010cae 0x84c2b5856503a1)) (q (w 0x33c324811901da 0x8ac2e589f5076e 0x1d1450782a9054e 0x1c6438a87010d7e) (w 0x240ea83470e2e 0x239c32b80c10b9e 0x444382e300de 0x166c001807b006a))))) (q (q (q (q (w 0xa8c01180ad1afe 0xe2c2be869e8013 0x173c16980a30cde 0x246a067c0010182) (w 0xe2c0e8c1f100de 0x240678003006a 0xa8c03d8d7f0b36 0x1bc4c5881483ab)) (q (w 0x7c40fc84cf035e 0x1c0c35f838b03b6 0x406781d50552 0x166c001807b006a) (w 0xa8c01180ad1afe 0x246f3800915fa 0xd403788148013 0x15433d8142815b))) (q (q (w 0x5940858288819f 0x158440888d7035f 0x241c441d58ad2 0x84e0ab8c8c8013) (w 0x90e22e84e31b65 0x78c1838a29102d 0x29ec3fa89930f5a 0xd42a2854912da)) (q (w 0x1f4c02a88f3114e 0x93600488e915fa 0x118a127c1e11419 0x40412787ad0402) (w 0x1f4c1268a29102e 0x23cc474805515fa 0x2601a8009114e 0x93602a82011e25)))) (q (q (q (w 0x1e6c0c881df00c1 0x18615180011566 0x9340308ed70fc5 0x4438886710de) (w 0x28a4401424f8012 0x4004886f049e 0x21b40a889748013 0x21a4042848f1e2a)) (q (w 0x1e6c40181f10312 0x218c3f1824d00c2 0x21c4433886f10ea 0xe0c1b883610002) (w 0x233c06c40618012 0x161427b84e3123e 0xfbc33c40d980aa 0x36434a896d0af6))) (q (q (w 0x358c1c18371019e 0x3660c4805518ca 0x25540a889750225 0x201408e880b1e2a) (w 0xa8c0c480d9102e 0xdc41b0807b006a 0x1a4433940d98012 0x195c2e786ad0227)) (q (w 0x205c6818003015a 0xe0403d81f1019e 0x154030800906fa 0x23c432b83ce815b) (w 0x23cc229800300de 0xd415180010b3a 0x93e030807b0046 0xc17181470681))))))))) (q (q (q (q (q (q (q (w 0x30bc17d426f806a 0x9ba13ec4530c7a 0x128a137c1b519c2 0x273c0788ec5056e) (w 0xa8c00085a30cae 0x98a145c1b500aa 0x2bdc0ed828b03a2 0x1afc13790030312)) (q (w 0xd0438b87190e02 0x1ec01a82a305c6 0xc030837106c2 0xdf4127827d0b36) (w 0x15401180090702 0x19fc4a241d1836a 0xc1c13a81510f82 0x1e74040809d03be))) (q (q (w 0xdc401a887f0fca 0x2412780610706 0x4dc3d6409d836a 0xd404e81d10fea) (w 0x276004838306c2 0x20bc13081791145 0x21fc114838f01c6 0xa8c04e80ad01b2)) (q (w 0xdc41b0807b006a 0x9f42cd800300c2 0x241c0837d049e 0x15e40bc409d8046) (w 0x239c03d80350b9e 0x1c04474803500de 0x39dc17183410e2e 0xc2cd809d110e)))) (q (q (q (w 0x8c01a824f04fa 0xdc41be838106c2 0x1f3204ec0610012 0x1c6435f8e991b1a) (w 0xc40882e30682 0x464110827d18f2 0xd44438e770fde 0xdf41c083610046)) (q (w 0x184004838306e2 0x1bc45140ad813a 0x23c206cc035114e 0x36412688f300de) (w 0x2b404e8061006a 0xf3c64d824c80c3 0x181c2cd80610cae 0x27403d82a30002))) (q (q (w 0x26ec13e4061815a 0x184001867b0caa 0x8c004838106fa 0x8841128dd08013) (w 0x19c1a24061844e 0xd4075812100cf 0x1ec0b5889100c2 0x23b433d900d0ff2)) (q (w 0x2409a865d11fe 0x23b401a8160813b 0x2b4514881a815b 0x2244476809d06c2) (w 0x1ab4004807b02d6 0xc476867b00aa 0x3e4a04ec00900f6 0x7f2056c67b0c8a))))) (q (q (q (q (w 0x117433180571386 0x8d407b810911fe 0xd400082ad037e 0x1844768055026a) (w 0x6b463140d98012 0x22c46180eb88c2 0x1ec410080d900f2 0x1c0435f8e990656)) (q (w 0x171c1a387170e32 0x184476807b006a 0x4d404e889105c6 0x230a06cc0090ff2) (w 0x2141cc84c915ee 0x9843d885c50b86 0x8d41c788ff05a2 0x1c544ab83290456))) (q (q (w 0x24fc0a880f7068e 0x403c89df1d7a 0x166c030807b006a 0x91c44882e30c0e) (w 0x2741518023043a 0x2447681f1026a 0x19fc4704137828e 0xd1c090c12102be)) (q (w 0x36440d81f1026e 0x18447680350ff2 0x874123889105c6 0x4d404e82a30046) (w 0x15410f862b0012 0x274303800911da 0x2747c8838a813b 0x95c06c41378012)))) (q (q (q (w 0x4dc0fc81f11036 0x24476809d1f22 0x432004c0230546 0x8040f881f5006a) (w 0xe3c011c00911de 0x22c07588c4813b 0xe2c1b08f1500f2 0xd40ab819b0f66)) (q (w 0x2448388ef00f6 0x7741c5408b8046 0x42427b80be81b3 0x77c18384770fb2) (w 0x224c06c87b303ea 0x243401a88f90116 0x8c00488ef04fe 0x784183408b836a))) (q (q (w 0x39243548a80817f 0x2112075c4f716da 0x43650182cf18da 0x1ecc05f80eb0fb1) (w 0x27404587fb021a 0x9fc48680350546 0x22e011800911de 0x19e42a186550ca1)) (q (w 0xe3c13085851502 0x25540b88092813b 0x1f840f78029010a 0xcec04e84e30af6) (w 0xa8c5b682211df2 0x157c01188b3006a 0x20746df80af11de 0x2fe004890d0116)))))) (q (q (q (q (q (w 0xa4027835318c1 0x157c19d807b118a 0xe2c1c2808b103a 0x2db410f8a9d017e) (w 0x135401180af0546 0x24477890d09c6 0x3ac0ca83dc81d7 0x1ec271857b1856)) (q (w 0x20742af88b3121a 0x88441788ef0116 0xe2c1c2838f04c2 0x2db410f8a9d017e) (w 0x2401180af0546 0x2a0432a8128826f 0x2db4477890d026e 0x2401180af0546))) (q (q (w 0x60409880288253 0x34d44238ed9031a 0x4a41d483ab09e6 0x98411088b300f6) (w 0x20742af833b071e 0xe1448688ef0116 0x87c54e80bf0716 0x8c05782a316da)) (q (w 0x1f8407540298012 0x88401485850b0e 0x243415180af16da 0x20742af80231166) (w 0xa600488ef0116 0x89c11082251089 0xc037890080f7 0x243401a81d715a2)))) (q (q (q (w 0x1be004890704fe 0x19b410d807912a9 0xc4462809300de 0xa8c2798c2b14de) (w 0x157c03d8463006a 0x23bc486808b103a 0xc6c01487b31166 0x2442280230716)) (q (w 0xd632b81c08063 0xc6c0188bf10cea 0x1ec23188450716 0x20742af80290f66) (w 0x22cc477890d0116 0x3af2018c0230012 0xc2037c9df031e 0x1ecc5748023153a))) (q (q (w 0x2601180090052 0x8e1168339064d 0x41c1df84790185 0x8d444d82430053) (w 0x228c44a827105c6 0x17e42fd88b30006 0x5042f48d7b0d56 0xe741cf800910fe)) (q (w 0x4433839b0026 0x5432c8ab88027 0xe7400988b300aa 0x19f445940138732) (w 0x4e00487c50026 0x138c018c4950b09 0xd847ed83428117 0x2db41c586c10246))))) (q (q (q (q (w 0xb8c03d8c470e8e 0x19444d240bf84fe 0x13b405f821f071e 0x8dc471803109aa) (w 0xc449808b08ba 0x1a2c344867d0d06 0xa8c00086a50d42 0x3a8a018c0130012)) (q (w 0x5a40b382670d6a 0xd0c1a08caf0466 0x1b043b983610652 0x82c1cb838b0e1a) (w 0x311c62187470e7e 0xb4a045c2e30492 0x4341bd855f013a 0x57c0b287fb103a))) (q (q (w 0x2761c5838f153a 0x18dc48086570ce9 0x2744e48a11046a 0xb8c151838b06c2) (w 0x8dc13f808b09aa 0x13cc2ca85d48117 0x87c0eb8bf1023e 0x1354185804e813b)) (q (w 0x2a0416880bf84c2 0xe3c04e884504b2 0x19545b788c5153a 0x24259808b0006) (w 0x18a045c8e30062 0x16142c48b6f17ba 0x156c32c84e3177e 0xefc08a8d9a80c7)))) (q (q (q (w 0x23147638baa81d7 0x3ae13f82a301d6 0x19e43548cbd0b09 0x1174075838b0cee) (w 0x4004807b00c6 0x231406c804e81d7 0x135427684f3162e 0x11e411b890101d6)) (q (w 0x1ec031845d0006 0x13e00080090026 0xdbc1b5836d1f69 0x2744723855f0716) (w 0x2402785bb0cae 0x2fc540404f91c6 0xdb4422838f105e 0x195400482a303ba))) (q (q (w 0x2745b788c50716 0x22c449804f0caa 0x403d806308ba 0x26da027c0310012) (w 0x16745708c650af6 0x466b86550c7a 0x2b9439c408b80aa 0x47456f81f70d76)) (q (w 0xe0c13282870946 0x117400a83790422 0x135427184f314f6 0xc7ce82a30002) (w 0x93400480310116 0x13c02a8c650312 0x39547ec409d8026 0x2745408a8f001a))))))) (q (q (q (q (q (q (w 0x247ce808b0e36 0x9340188055150e 0x2a74151804f0026 0x2743538e38813b) (w 0x22c38d8c650312 0x247ce80130062 0x280204ec04f00aa 0x8943308db90d4e)) (q (w 0x1c6c04e82270442 0x13c02a8f9d0116 0xc400980090546 0x27629b8696809f) (w 0x1dfa05fc5a100f6 0x6242c28d63123e 0x22c29b84a5049a 0x8fa06cc0bf0ab2))) (q (q (w 0xefc3d984b9010a 0x16140f7846309aa 0x6340d188c481d7 0x13cc4c98ed90f66) (w 0x3ac53785350a66 0x2404031845d046e 0x3ea405f80d904fe 0x24000804f0ab2)) (q (w 0x1f1a018c0310026 0x6243e887910346 0x1f6402a8f9d049a 0x1f3c3df805708ba) (w 0x2400080130062 0xc1868efc8027 0x99c77f83250686 0x1dcc4ab81570666)))) (q (q (q (w 0x1b943e087d112ba 0x5411682350dc6 0x20423b89f91846 0x1edc3ec845d0946) (w 0x15c3dc87910f6a 0x176400087bf0f86 0x7e410081db0012 0x3a62018c01303e2)) (q (w 0x14ac82a404f9cc6 0x2202bc4790112 0xd9477e40639f3a 0x393c52c8843066e) (w 0xc449883305c6 0x176442785bb1f52 0x3ae08087fb0b46 0x242fc827b02a5))) (q (q (w 0x255c01180ea821b 0x1b8c372895d0ee6 0x7d440e8101037a 0x8040ed800900c6) (w 0xc400981f103f2 0x2074080816e8047 0x17410a40638f66 0x32c45a8853701c2)) (q (w 0x196427181311f92 0xa8c000801506e2 0x4c0f881f90402 0x133a070c0090cfa) (w 0x19f434e40eb8002 0x28c55041158012 0x4542be83890cee 0x8c01880630546))))) (q (q (q (q (w 0x7c410086a703b6 0x1a5433a41158026 0xa4407411d8afa 0x76c11a80910092) (w 0x20544fe8b4e8053 0x242024c8bd0f56 0x12411a80291072 0x181c38d85f107f2)) (q (w 0x33840ed80090002 0xa413280d68053 0x19f4588800305c6 0x76c075800900c6) (w 0x4251845d19c2 0x242fd80e103f2 0x18c353811d06c2 0x8040f880310046))) (q (q (w 0x338a014c01303b6 0xf6c233871b081e 0x138c71289b70506 0x3c408e80291602) (w 0x1a9c2fd81150702 0xc401180630012 0x4c0ed820103e2 0x8d46a980908053)) (q (w 0x16c41e80488123 0x4c422e81f90122 0x19f4356875b0002 0x338400481db00c6) (w 0x4c425181f10402 0xa4004867d0002 0x8c018806301c2 0x4c0ed820103e2)))) (q (q (q (w 0xa8c0518db88093 0x1c2a02dc0090cfa 0x29dc194880f0c4e 0x401c08588cd046a) (w 0x11542f483f900b6 0xb8c02490030206 0x1174251875b0006 0x4c435680cf2056)) (q (w 0x7e415180010052 0x38407580090cfa 0x7c4011803100c6 0x8e00981db0402) (w 0x11544348e0d169d 0x9940ab80090e36 0x218c401879b0336 0x11fc06840298002))) (q (q (w 0x55c07c82e701d2 0xd8c16e83428093 0xa4024886c80b7 0x99c43285a3045e) (w 0xaac431819b04da 0x200c1518ab30f36 0x21ca014c0030002 0xc02d80291f3a)) (q (w 0x1b9c4ae87011e06 0x262c0ab86e30dca 0x2acc33e80e110c6 0x219c13f87e31006) (w 0xa8c000802310e2 0x7e410081db0012 0x8e018801303e2 0xb6417283c11781)))))) (q (q (q (q (q (w 0x32d42dc860b0802 0xc147847917f6 0xed4606863f1b3a 0x265433b86370b9a) (w 0x22cc2ae86a903b6 0x15dc5f0807b04fe 0x7e43fd88e302b2 0x64c37187730f1e)) (q (w 0x7c402a881d0ab2 0x42ad845d00a6 0x16547be83888053 0x88c4dc86511b76) (w 0xebc35280090546 0x21141698fb88123 0x1944310810c8147 0xebc05182230122))) (q (q (w 0x2f840e189950052 0x1fec40e80630326 0x1174251827f03ea 0x1542ac80530aee) (w 0xc401186a50ab6 0x76c10081f903e2 0x2415180010026 0x4c02a890c8027)) (q (w 0x4040f08b328047 0x17474d8a6e8053 0x18e1b583888063 0x206a048c0131219) (w 0xb2c00a40a384be 0xa8c02040d18cfa 0x4c4868f910446 0x20425189f88083)))) (q (q (q (w 0x8d43d8881b001e 0xb3c0ed81f10afa 0x213c1c4838b11fe 0x3e446e88f9f0d3a) (w 0x4c0208023026a 0x2434004867d0002 0x8c51a400f8026 0x222020c0090122)) (q (w 0x59423c88410a56 0x19f4001866511c2 0x10422e884f01af 0x4040f081bd0dc6) (w 0x344448821f0002 0x28c04080af0046 0x24009800f0122 0x1ec4100838c8083))) (q (q (w 0x4c09a87d70082 0x111c06b86e28083 0x7c422e87f91036 0x28d40b9862b03b6) (w 0xb44130830b0716 0x87c000804104b2 0x1f5c01180d11122 0x240078091026a)) (q (w 0x2a4c5ba40418026 0x38042958a9f0b0a 0x1d141028233112e 0x1c6408389c90dba) (w 0xc52c845d05c6 0x1ec41858121146a 0x9641688261070e 0x94c11088af0002))))) (q (q (q (w 0x8c06888910cfa 0x1fe41b081350fae 0x24400980410706 0x42a051c009001e) (w 0x206c04080990b8e 0x213c001838f03e2 0x8c0688891146a 0x28c0208383026a)) (q (w 0x2404880130f62 0x16a2020c0a304d2 0x1d7c36186ef0b26 0x8d412980090bb2) (w 0x4d417182d70412 0x1f43d8408184ce 0x22b416882e10556 0x9b409a8253071e))) (q (q (w 0x8d404086ff04ce 0x8d44e48067026a 0xd8409a804111fe 0xe2c1b888910242) (w 0x3c11087690ff2 0x1552033c0910026 0x17ec647812f090a 0x1c5a03ecf450cbe)) (q (w 0x1f40018a5912ee 0x206c22e893f00f2 0x19c07b8101020e 0xd841b888910242) (w 0x8c00480010716 0x10447f82350442 0x2443b487f9026a 0x7c013001e))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,183),(1,1982578),(3,1026919682631073927),(4,1916975),(6,1026919682631073931),(7,1013397887289516057),(8,1026919682631073939),(9,136904298397743),(10,16980295867),(11,75263934269716972233416865),(13,1094501718145327279),(16,10551893411576533925905),(19,123160269013145),(20,2029353538183338598417),(22,829119159322946165894978827474858850327286095478100141563332036591760),(24,601709287434416094788579868866),(25,1112489175263993910),(26,5111783788919883664978060739149984),(27,10035384578062422253575),(28,107214464753839),(30,284758551601710761349782781978),(31,16980074671),(32,127008693747759),(33,76472860120860646217875609),(34,264946674384197307520698728465),(36,1042380273053177262891365244947),(38,4649849668905177246855952763819621033412083729),(39,13687749845309152534553),(40,76473634960689420975710235),(41,15101321294),(42,16980386015),(43,4650049781189666485449646628771973378775138326),(44,75566055066678583922999454),(45,11585073224685896048666),(46,1094496220117393614),(47,995415378242396303),(48,2031845),(49,12550840496),(50,340322580814444516299464252236825613680843),(52,1008892088638775327),(55,68010120971495980777193610),(56,8043600154838469697559),(57,104576031409769848825667615),(59,539789007449265794708884676622),(61,2064613),(63,55011991550713478718365719),(67,626473528275343235561082773532),(68,69291141348954978553658156077862543386),(69,76473745663677919825248416),(70,38884381546626321521957276342002253967),(71,927828394523099279),(73,1135035763588194379),(74,16309280983),(75,2031761),(77,9335178524913632428186),(78,1139548161054613723),(84,8671010168217632465071),(85,963870386419859607),(86,16980533429),(93,1008905832937685025),(95,137454323245275),(96,616566079210716153307842617518),(97,26297162157928486757777430),(98,932341341543014542),(99,8302003190655757836311),(100,2654090883931096581147789887425793696414818329),(103,1139547611231797473),(104,1139539913844965563),(105,626472924587286763429740871831),(108,626473226929665351751921320096),(109,128657894383795),(113,34760417613448189867057194),(114,329429556983314167756427346892381201023123),(118,1008893187613646863),(120,1139547611433017557),(121,8043618172539943247899),(122,9113457262421409718311),(126,75264709114055402792173721),(127,13208332681419566800903),(129,5050931604721477544504968840077506),(133,10589223795069578305562),(135,284754017687192385712879280150),(136,1139548159779496124),(137,9335183041709211451581),(139,6937183315135775051732271311282231),(140,123157383356561),(141,1540347076943732758),(142,76473745677183220880744609),(146,15033917610),(147,1089973376620322967),(149,4543650986214882410504009980043278),(150,41377211443278803557430864692616151218),(152,1126036812014035159),(154,2031670),(157,693263046242609798072292769809),(161,1126036812349685982),(162,71032804604059206437519502),(164,139103321890969),(166,284744042720789780945392836630),(167,4564091871487261640088991546081414),(170,5132063715993589948465657842868384),(177,1139533863712030888),(182,1139547609620979900),(186,12322888959833657303057),(187,16980074672),(188,9187550532977523703974),(190,1103514964244193426),(193,981883686357368922),(194,1121523315976298665),(196,76473745596118426648592544),(197,981886983952629915),(198,8412728724089973891266),(206,69521499697027789899300951),(207,76473487373205699170746512),(208,8634112154473641828406),(210,7600878292668978028559),(212,136905573982361),(213,121508719665298),(215,435789653803340941385135284249),(216,123157383209105),(217,5030577379783623176787033913114638),(219,264946674384197307520698728462),(224,5111783787408283668602005241528480),(227,1094503917571063974),(228,499745),(230,1896079222515712050),(231,42041906575762645072840634448098320544),(234,4543811937461752030713449631973401),(235,136905507012789),(242,76473561128663944785264797),(243,1042366670682198599163999010823),(245,5132024102819174781977622345949320),(249,579410950266383153657041829919),(254,9335079445720152088721),(262,873790146729820294),(263,873792345753075846),(265,10588696838177907007517),(267,873791246241448070),(268,873793445264703622),(276,107214464712872),(283,138548666359831),(285,10847144907794660253702),(286,1950091627960090666),(290,435789652622731293624763629590),(293,619045283909050805488893747410),(294,9335174022963675021457),(296,963148483613934191257938182154),(318,626472924476845017257135718572),(319,2064438),(321,609136020754362200886062227662),(322,5132066198221340778486797396558006),(324,86441553675610017862246425),(326,1053944578930204810),(328,1121523865665396924),(329,71939720392737911536476329),(334,4990044756388619538900287248130150),(365,71939498833651193106202785),(367,75264745782334979594076328),(368,163425918870881067947998134278),(374,12322906976431190040593),(378,932341891634380959),(381,76473745663674068514472104),(382,1089973376620331187),(385,1089973376620322962),(394,9335110969819709972653),(408,4827790432830462314599321404039310),(413,1121520017172930713),(414,2103163035775452594200),(420,69293554727897503060846328548946231325),(442,15033827501),(443,139105000169653),(447,9076856557184413474985),(464,1425454),(487,9076870067985376002222),(490,255041945254986797511415685137),(493,41377130281449111746390438578101010632),(496,9187528013879472496808),(501,69521130730617819446427782),(519,76473229078273864857125019),(523,15100928145),(525,981897982156300426),(526,41543283790825746581670934305632829578),(544,27808651491857247890653213),(554,129207784661199),(558,14362787926),(566,5071152112789361013395944358772882),(571,1734183111707314012174),(584,1089988771796639890),(586,76171514222288909436125344),(591,1292596872448065618),(593,963870386419859479),(610,609136927743901839185151672526),(622,9187505488733838868674),(632,708163969013839053447290413078),(634,626470808561485763232178651289),(636,41543425789977706497502604660720369832),(647,1008893188419747873),(654,9187577560622870315190),(655,8781650092016235233422),(662,3394610780564323778574),(669,9335079443522806939842),(717,16242262243),(728,1094502817254269082),(739,1116994972638502939),(746,128108541313192),(747,74962477686174994006343846),(758,1071985919367135402),(816,1139513522142937256),(855,14351864145614343323654),(860,1842000837849972770),(862,17780270358322627436565575306704035857),(863,3514655),(864,3547451),(865,1747425245675192354),(868,3481873),(869,3514641),(870,3547409),(874,3449113),(875,3514649),(878,3514653),(885,3547423),(888,3186983),(890,1824004033674281026),(893,711649014735487006),(902,3547447),(905,2744635),(909,16242229475),(913,1126033511935500463),(918,1121531563521876121),(924,8486430102296889712670),(925,3514703),(930,3514711),(936,3514715),(938,1013431976714764445),(940,15705358563),(941,16712130787),(943,3449191),(944,3481959),(947,3416427),(951,16040878255),(953,3416435),(959,5071218968200906540776716456509634),(962,10551893412126692392977),(963,1508738864477782058),(965,26296350451642499535708185),(966,8781663602815117344928),(967,3416411),(971,73451061959058199235788944),(980,810742502202146832),(989,810742502202212376),(1016,810742502202245148),(1033,581899828622088310364711403550),(1042,837768498281513018),(1050,1121529913046163637),(1051,8301998703555919413271),(1058,138550546104488),(1063,133606435250398),(1065,12765561280206010277917),(1072,71939572589096243238879400),(1099,188030850195478),(1104,71939572755750322387411149),(1126,5801338663746843266007961497813024),(1166,86441553801710807428620317),(1167,1026940026280878283),(1172,137454927306947),(1176,7637848342013284106256),(1181,1126029111271481483),(1183,123705729663118),(1184,7490080713748104462364),(1185,619038936716433916809383772314),(1187,136904768675993),(1192,3481935),(1195,3449143),(1197,2842939),(1198,3416379),(1206,9335079445721964413122),(1216,139105000005852),(1218,3449175),(1219,4665414770292824302502204343287850),(1221,10551803340134145040398),(1226,1121530462735163553),(1231,139099966382240),(1240,139105000005820),(1242,8191142586633432547467),(1243,1139547611433165016),(1250,932341340804694166),(1251,18136064262251954405949466),(1252,18136064257745605194104854),(1254,133606435250346),(1266,5801279234161443803774831741747232),(1270,26599578080260235488075790),(1272,995414275643351176),(1278,8486340030308973068315),(1280,16712122597),(1287,3449203),(1288,287236849089221411937397956634),(1296,16576725078),(1300,15101034655),(1302,34758831188952051322503190),(1303,1053944579265749130),(1306,1139539913844965591),(1307,40878690055532223673226279792986652828),(1310,916152101820617309772573466722),(1314,136905774252086),(1317,1126036812014010583),(1318,3481963),(1319,1126036812618096810),(1322,616568497431263240245877539005),(1323,72241730450702581410390176),(1324,11585073225236054728730),(1326,135796867489878),(1335,8412728729038447247554),(1339,86446239720617418101612566),(1341,9187505493132019597506),(1344,1121531561642369184),(1351,1013431976446238880),(1355,86441553675596823252877329),(1358,1417376),(1365,9335110969269954388122),(1366,139104933011672),(1370,9224371956382669840538),(1373,27808651491856696322809878),(1379,16926990841650492131688462),(1383,12617752729),(1384,136905574121703),(1388,4827795386404672313381509469323434),(1389,1126034609567867050),(1390,10551803340134145040406),(1391,711654513233231905),(1395,26599578080272879938953242),(1403,9335079445721024839833),(1404,9076798002144061571207),(1406,15101034649),(1408,1121520017039089872),(1410,10551929453568162258970),(1414,111829881547431942942285874),(1416,139104933011676),(1420,8929282601297611768013),(1422,12765561280205473407007),(1424,616563661100750440629039333570),(1428,819754099772031030),(1436,10551893412126692425745),(1439,3357676760020258340878),(1443,981886983818403975),(1450,2914900832664401690641),(1451,284753715160549037883389132806),(1459,3691784811453211507453265604501529),(1460,10551929440373620023313),(1465,8966158075594867597478),(1471,609139647531830052522932469958),(1473,133606435250378),(1477,9076870067985174831270),(1479,75566977521002251280015530),(1484,619043167846122103570580537546),(1492,1666447868389384242),(1494,41543283790825746618586944853128102092),(1497,9224385467731911721114),(1504,29922832695026112912244742),(1507,16979828881),(1512,1071985919098839245),(1514,199018785882147),(1517,1126032963521822890),(1519,1135041812513849533),(1520,136904701575337),(1521,1121520016703463627),(1528,136905506881717),(1529,76473745663674071131947202),(1533,12765664862997775466522),(1534,1121529911972421813),(1535,12550799533),(1537,1139547611231731889),(1542,1121531561642729653),(1543,1139547611432943829),(1547,34758831188952051053969430),(1553,10551929453568162258958),(1557,1026942225639629000),(1561,8265118743802924302488),(1562,225331384312115152915699851293),(1563,86441553801713007995387935),(1564,851282596369686674),(1565,103365905473693),(1569,34760233285634986286137366),(1571,12618090910408166268950),(1573,995415378242396298),(1582,1139547611432943797),(1583,1139548161389854901),(1586,626472923923402159352547131552),(1593,1049465169229701254),(1596,11812462737),(1597,1040428282691272873),(1602,986406526565638286),(1603,8191322738864864575623),(1605,135255702593743),(1609,1094498968963571890),(1617,370238182395715762789137877871157315747846),(1618,1612351895698726950),(1622,1139545961427353775),(1623,111829918476942290041921591),(1627,1139545961427353807),(1632,4827792911128909064962135377150123),(1637,963870386017198219),(1640,626472924550586951510668148888),(1642,1338767791695608632886698029719558),(1643,9335174031210683580598),(1648,927828394320977935),(1650,1035951071811723303),(1651,138555176984791),(1653,7600896314770914394139),(1657,1026919682966675591),(1659,8191142586633432539271),(1661,71939498793112749145948328),(1665,810742502202261534),(1666,7158151948349799022735),(1667,609138438938087858917432672390),(1671,130873082864690599911743510),(1674,990906280989515915),(1675,9003105614084372316335),(1678,846824135369716858559388114966),(1680,10967185759475759808119260886929063945),(1683,9076856557736384053414),(1687,75263934269717522324832431),(1690,1135028616763613340),(1701,12765628834750780792858),(1705,3800421135786149535758),(1712,128108541386920),(1713,117112015798416),(1716,287236849089221411937397956637),(1719,16979976365),(1724,1071984816164249742),(1726,1121518367436062921),(1727,139104933011644),(1729,135255501307993),(1731,1126033513009365167),(1739,128106460790951),(1742,71032620132114319019442344),(1749,1139547610493419733),(1751,88521289482256),(1756,75566645434563578895384748),(1757,8966176092741350858926),(1758,16979845277),(1759,12148007069),(1763,1121531562716274869),(1764,932341339932188702),(1766,1139544861244530869),(1767,1035926882221416550),(1768,136351522848936),(1780,124806650757288),(1782,1026919682631073959),(1785,1135041812513841332),(1787,12617900201),(1789,1126035161874030767),(1795,136904768757975),(1797,616567287767542334172327215302),(1808,1139547611432984789),(1810,136905708150985),(1821,10588949045255738941466),(1828,1013431976445943961),(1829,15100936345),(1830,75264561540101164989128865),(1831,11437499272096421175318),(1833,1053941280395296874),(1834,1026919682631098536),(1835,927840490828922958),(1842,1292596872448065586),(1844,139104933011688),(1849,963853886832238615),(1851,123157383315624),(1852,589330187723269991831885373575),(1855,7896044219949998620695),(1856,963870386016215063),(1857,1008893188151312417),(1860,1035926881885814886),(1868,10551803352778528759833),(1871,139104597467229),(1882,1504258906229694478),(1886,123705729695886),(1887,67708074123674889355853998),(1893,1396207697397170198),(1896,589330189383521995011975905449),(1898,792729753094307879),(1904,626472924476863032754888368298),(1905,564568668182832007651624870082),(1906,13726043985930529177650),(1911,15100936351),(1912,15975398314778928013338),(1913,11812462745),(1914,1121530462131003561),(1919,9335174031210683621558),(1922,139103456174248),(1934,8781582520977380917383),(1937,932341341543014539),(1938,626472924587498453506169782441),(1955,10588949062300115591190),(1962,8043492070650799079567),(1965,74055635715979087561023695),(1967,6493519649415601799182),(1976,7017998476881165118530817162952710),(1979,1121531561642533045),(1983,75264229480686291741327529),(1985,1026919682966642856),(1992,139104865460392),(1998,1139547610694869214),(1999,1139547061408850093),(2004,1121525515335483611),(2014,86446239585456102966550550),(2018,139104597401773),(2026,5111736737223424341354503775911968),(2031,8043492068451037167649),(2033,10551947454772330766350),(2039,10551803339584254976022),(2043,15100977309),(2051,981871590654828571),(2054,139104999973021),(2085,68009973379528992322863238),(2089,1126030764498788554),(2090,27808651527885493341773846),(2091,12765561280206010277919),(2102,1126035162545242287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1640690 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c43d880291035 0x23fc11a800f0402 0x1f5c0208013026a 0x354c22e400f8026) (w 0x4021858509ca 0x21402a813503fe 0x7f457b88c30f62 0x22bc0078061121a)) (q (w 0x7fc1c6401391fe 0x1172011c90d1f22 0xb4c6a9869d02aa 0x3e441c682a30002) (w 0x4d40ff88ff0026 0x230c3d880850cfa 0x18448681fd15ee 0x4e00488af001e))) (q (q (w 0x8c1698dbb1f3d 0x3c03081fd0546 0x15400980d1115e 0x2e0a011c009121a) (w 0x16146b184f5123e 0x4c01180430b0e 0x18402a81fd15ee 0x22bc00781ff121a)) (q (w 0xc6c42240138012 0x1aa402a872d1502 0x4c54e8afd09ee 0x52a011c00f03fe) (w 0x11c00280250356 0x16244f880bd07e2 0xe3c0118e490b0a 0x4c27b81ff15fa)))) (q (q (q (w 0x174473b4005801e 0x9942c685ea801f 0x25743b983470c1a 0x8e1f38d268027) (w 0x42a012c1e91021 0x4ac408402982ae 0x141ba404199c2 0x227466a87a68087)) (q (w 0x1c6436e81991062 0x41407d83370266 0x6c44e489c70686 0x39dc408815f04a6) (w 0x76c17181af0fde 0x221c1b0838306fa 0x10c0bb8389071e 0x28d4473823511ae))) (q (q (w 0x14437800911de 0x17458840438002 0xe0400783da808f 0x31741c484c5181e) (w 0x10c3e6894709d6 0x196465b80470006 0x2400288ef146a 0x19dc1308e76801f)) (q (w 0x732021c8ef18ba 0x3ec19b87151782 0xd0c133826d020a 0xb8c07189c9138e) (w 0xdc43f7888702be 0x8d447783610706 0x176000800510de 0x182c06682d91781))))) (q (q (q (q (w 0x1b45ab8f710c1e 0x2d421c803b00d6 0x1e9c01b8085016e 0x1b2c39d88311172) (w 0x1bf4381878f0ee6 0x17c43f78265054e 0x14ac615854d03b6 0x18dc02e869d0716)) (q (w 0x1f3412982610ce6 0x13ac2738e770232 0x280402184dd06ee 0x24477867d113e) (w 0x1443782350cb2 0x5f46be403b8002 0x312c215800b076a 0xa5c34e864717b6))) (q (q (w 0xec11283811f8a 0x3c02380030e36 0x227c65b8a3511ce 0x196400488ef0cfa) (w 0x221a005c00511ae 0x67c3c783f9163a 0x6f413286e317b6 0x4646708e8308ee)) (q (w 0x1a6434e86490a56 0x24477867d0546 0x443788110202 0xdfa007c0050f9a) (w 0x10c6ce871b0982 0xe041be83711b72 0x24477867d001e 0x9c35588d70cb2)))) (q (q (q (w 0x15a404a80050546 0x221a007c00b0ace 0x3cc03484f10216 0x404477838306e2) (w 0x1f34000886f1022 0xc0078389000a 0x9c04a85690ace 0x2e00282a30016)) (q (w 0x3c92007c40f1555 0xee32c8a0109ba 0xea40078bf30e35 0xdf473b8a010076) (w 0x1444f88ef0702 0x15840048fa90cb2 0x3214020400f8016 0x1314053821901fa))) (q (q (w 0x2f6c288841915f2 0x4642738043052e 0x35fc324853b0a7a 0x26c41c486990d3a) (w 0x322c4738235001e 0x196400585611f52 0x227c000886f0546 0x2400288ef0cfa)) (q (w 0xa8c167819c8017 0x4005845d000a 0x18f438d84550712 0x23bc1c080091f8a) (w 0xc541c4400f800a 0x241c0800f1f3a 0x2f6a007c00511de 0x1fbc1fc8c3b052e)))))) (q (q (q (q (q (w 0x415c42985051022 0x11e465787790ea2 0xc295800f11ae 0x3f1431b863d0d3a) (w 0x2433e886f0702 0x54443800108ba 0x3e00288ef0016 0x360c353875b1b71)) (q (w 0xc33e852b021e 0x195c6c140419cd2 0x1cfc1948c4719ca 0xb8c02080890e0e) (w 0x9840838e690006 0x1fbc16987cd02be 0xa8c6de81ed03d2 0x1174004867d10de))) (q (q (w 0x2c00a88870002 0x106002800f11de 0x1b8c0b2810900ad 0x3bfc6014047986e) (w 0x11c0e489c880af 0x176171810902ca 0x81c13382530679 0x38c73b8107061e)) (q (w 0xdf44e489c71422 0x1fbc1c5815f06c2 0x1744088dbd0082 0xb8c22e867d046a) (w 0x2400780570006 0x23bc0058015110e 0x106000800510de 0x984621858d0181)))) (q (q (q (w 0xddc3e68e77020e 0x3e74021802709aa 0x10447385f90cae 0xa8c02b800305c6) (w 0x1174004867d10de 0x2c00a88870002 0x106002800f11de 0x13544e48be119c9)) (q (w 0x7a43e68117020e 0x11c38c88110e8a 0x21bc30382e314b2 0x422e80090cfa) (w 0x39dc1c781db06c2 0xe0c3f7815f06fa 0x221c00780410712 0x235c477800b002a))) (q (q (w 0x30cc317405d800a 0xd0c40882d503d2 0x1d9437586c1186e 0x16341f982350b52) (w 0x18f44db8e6911ce 0xc77f8cd70caa 0x76c3f7815f00ba 0xe241c783610706)) (q (w 0x19f443788d70082 0x221c000845d0012 0x14477800b002a 0x16741f98bf28083) (w 0x2466b8aad1cd2 0x144778001113e 0x2f1c3f7405d8082 0x221c6118add01da))))) (q (q (q (q (w 0x204408488ef002a 0x2c22e800510de 0x46428740618002 0xe2c1c7838306fa) (w 0x1c2c35f806103b6 0x117440881090652 0x221c02e800305c6 0x21bc477800b002a)) (q (w 0x672030c001000a 0xdf408c806788aa 0x24151838b071e 0x23bc005800108ba) (w 0x17438d8041000a 0x1a40f6806680d3 0x239c38d823500c2 0x117443780090546))) (q (q (w 0x104002800b0002 0x58c0b6405d80ba 0x5e45e883b50b9e 0xf3c007889f1716) (w 0x415186570bf2 0x3e742b280610456 0x14477800900ba 0x173401140678082)) (q (w 0x10c75f80238cae 0x2c151838902da 0x1841158657001e 0x2402e8f9d0aca) (w 0x3e020800511de 0x173c0118cd115a1 0x19c0078f0517c2 0x9c2b280610456)))) (q (q (q (w 0x2c020805d1f3a 0x1400482a311de 0xe82002c00511da 0x206a004c005007e) (w 0x163c0f8860d009e 0x18dc001838b05c6 0x1a6448280ad0ff2 0x18042fe88ff201a)) (q (w 0x5243eb81350d46 0x23b416382c91ba2 0xe841c480091122 0x444470400b800a) (w 0x1dcc3068a5d008e 0x206c0808fef0dc6 0xe2c0f182e303e2 0x2b43fc86370006))) (q (q (w 0x4d48068699120a 0x5243eb82cd0f62 0x224416382c91ba2 0x2c35683890012) (w 0x23b402a80050742 0x3fbc00986e2801f 0x1fe440d81010b8e 0xc0fc81f105c6)) (q (w 0x4d431b86450716 0xb246e881490fae 0x2444888ed058e 0x2c00283a10712) (w 0x23b2007c699001e 0x163c1a440139452 0x1ae447f87f90f06 0x8ac1c585d703f2))))))) (q (q (q (q (q (q (w 0xca4103826b04aa 0x25744ab83471c9e 0x59454b86e30dca 0xb8c009881b0202) (w 0x2414001859b11c2 0x1a8433e867b0cfe 0x24448800b001e 0x374418281490fae)) (q (w 0xb1c16681350f62 0xe8447683890592 0x24c43d04009800a 0x10f405884e30996) (w 0x65c22e8a2108de 0x142c00e8019003e 0x17745e08abb17f6 0x1ae43c183490b1e))) (q (q (w 0x1e3c0da80010092 0x16c37389510d92 0x9cc1038a5906ca 0x564371895d068e) (w 0x255c1948e4f04aa 0x13fc19f8a770dca 0x95419e82e30322 0x393c1948365040e)) (q (w 0x255c52c834700b6 0x29dc37186e512ba 0x64456f815909fe 0x2e171833f036a) (w 0x1172007c0c71ce5 0x4e26a84e3188e 0x7662f86a118b9 0x4c00e86611049)))) (q (q (q (w 0x6e400586e5130a 0x40c8815915be 0xb3416381b51bee 0x3c02a8d7f0006) (w 0x141d0800915fa 0x1fc42a487548017 0xe840048df7003a 0x209200fc055000a)) (q (w 0x8e3dd87a9152e 0x317c1c581f9010d 0x543a386eb0046 0x7c271801308ba) (w 0x37dc000800f0016 0x35fc00182cd058e 0x141d0800915fa 0x7cc06488688017))) (q (q (w 0x138c0fc886308ba 0x1a8c3408dcd09aa 0x317c324801d0716 0x1efc3cd8b2903c2) (w 0xb341638df70002 0x2bf402a8d7f0006 0x5600283a10012 0x4c0fc8d0f0e8d)) (q (w 0x317c00e838b0d02 0x1eb43e98e5303c2 0x2bf400a800f0016 0xb341638df70002) (w 0x35fc00180050742 0x794101400b8012 0x89c16681b5113e 0x1a8433983f30716))))) (q (q (q (q (w 0x39dc62f801d0c92 0x141d082c71bee 0x2472009c0090016 0x11743f781091e8e) (w 0x135400984eb159e 0x39dc43780bb003a 0xb346bf80030016 0xe846fb8001058e)) (q (w 0xe240da8009000a 0x3cc0858e988017 0x21b43f688850f96 0x2ea2009c1b50002) (w 0x1b8c04d82e30ee6 0x3a6431b81870006 0x3400882fb0306 0x2ca43f888250d32))) (q (q (w 0x40346b786610f76 0x37dc00089b106ee 0x2457e800b036a 0x172a00ac0050742) (w 0x1b941db89571d96 0x17540798fbd15ce 0x138c27981f908ba 0x741c5867309aa)) (q (w 0x1a8c3508df70c92 0xc17180710b36 0x21b434088850cf6 0x226c1268fdf0002) (w 0x2bf40da800b11b2 0x19fc00283a10012 0x7e4009401f802a 0x7c0c1899f058e)))) (q (q (q (w 0x19ec340867f0006 0xe846fb8afd002a 0x39da00ac00b000a 0x235c33f83771ade) (w 0x141d08df70016 0x492005c009002a 0x5600283a104ee 0x36fc61d82c71ced)) (q (w 0x7e00283a11bee 0x8e0028d6f0741 0xffc296852b0d3d 0x764013c0791172) (w 0x13ec077829d01aa 0x7c18e80d3095a 0x2432480050742 0x2714013403f8b46))) (q (q (w 0x49c18180df03b2 0x235c1f985d5007e 0x1a8c33f80510ce6 0x740f486a50d42) (w 0xe2c62f8649015a 0x444380231cee 0x23a400283a11bee 0x2c408801f0fde)) (q (w 0x5473b401f8012 0x37dc00f868106ee 0x5600480050742 0x1e3c1a385dd17f5) (w 0x310c3a3873f0d82 0x117425182e3188e 0x138c4029007101e 0x1a0433f800309aa)))))) (q (q (q (q (q (w 0x317c056801d03f2 0x205c4018d030716 0x2bf40058df70002 0x141d08009002a) (w 0x2e00a8a290046 0x209437d804708b9 0x1c0c1813103e2 0x1984594800d0022)) (q (w 0x26c42fe8df71cee 0xc1c581db0cfa 0x141d0838900ae 0x317c000800b0012) (w 0x56005867d0012 0x2c004867d18bd 0x14dc248846c803b 0x15409881f103f2))) (q (q (w 0x7473b86610022 0xe2c02b801502da 0x246fb80010712 0x26c400283a10bfa) (w 0x1d2004c00b0cfa 0x1a740d380b90856 0xb04150893b0bde 0x244cf82c704f2)) (q (w 0xe8400585fd0cfa 0x1dc4084009800a 0x19cc6bc80790396 0x17bc3ad826520da) (w 0x33ec44388ed0bd2 0xec42a2853d0856 0xdf41c1838106c2 0x141d085fd06e2)))) (q (q (q (w 0x240ed86950cfa 0x19cc7108f7e8017 0x7c40d940118eb6 0xdc41c1836111da) (w 0xe0467d801100f2 0x2c82985e906fa 0xe842fe867d1252 0x560048695000a)) (q (w 0x5400ec53711d9 0x414c2f48cfb0022 0x24a434a837d0702 0x141d085fd0cfa) (w 0x6ca00ac00b0012 0x141d0805f0142 0x241b8838306c2 0x3ad200fc01d00f2))) (q (q (w 0x239c22e82e30f0e 0x292c43788871172 0x143429b84131f3a 0x241b883610002) (w 0x19f400283a10bfa 0x204423c8c348047 0x443788d70fde 0x150405580e4804f)) (q (w 0x83c22e802703fe 0x28404f8a4b0316 0xbf4011805f0896 0x179c00f8cd70006) (w 0x403c801507f2 0x24ec1b8837d0706 0x17f433e80091252 0x9940ed80050742))))) (q (q (q (q (w 0x15fc1988e4c802b 0x141d0800100aa 0x11043f7401f8012 0x335c00f88d7110e) (w 0x41fc85e70836 0x17f41b8838306c2 0x19f4004893b0a56 0x99400580050742)) (q (w 0x17a40088cfa803f 0x1a541be838120a6 0xe842fe867d1252 0x8e0058009000a) (w 0xefc1a08713086d 0x22e4473845d05c6 0x3e74525886f110e 0x143429b84130006))) (q (q (w 0xfe42f3801f19ae 0xdc41b080010046 0x141d085fd0012 0x5600a82650cfa) (w 0xa24041804d0dc5 0x23843eb881b02be 0x6cc3fc88910f62 0x23b40ff81f110f2)) (q (w 0x41328015003a 0x17641b8838306c2 0x76c00280090a56 0x23b422481ea802b) (w 0x97412d801d00be 0x17ac2ce8de90022 0xe0415f82c10bde 0x19f4494869506fa)))) (q (q (q (w 0x2400283a10bfa 0x25c00a40118016 0xec22e401d8022 0x221c3f788110f16) (w 0x7ec3e6801d1cee 0x99400a841718f2 0xd84000800b0022 0xdc41be83830702)) (q (w 0x17f433e80091252 0x2e1c780050742 0x99433e8b8f0d2d 0x42c4ae8003068a) (w 0x206c74c81570dc6 0x32b443c836103e2 0xe0c3fc800100aa 0x392c3eb83711122))) (q (q (w 0x242fe800b11da 0x461c780050742 0x401c05981390331 0xfac065881319aa) (w 0xcdc11c8f1d1b92 0x3ad472783291016 0x128c40387fd0f6e 0xcec0f88daf119a)) (q (w 0x1aa412983710706 0x1c5c4a886c90cae 0x308c38a89570dba 0x9941a087190d7e) (w 0xc1718361057e 0x33ec1c781db0caa 0x17f433e800b1302 0xdf400283a10702)))))))) (q (q (q (q (q (q (q (w 0x196422e80790012 0x22e200ac0010022 0x239c40880a11d6a 0x254435f8c23002a) (w 0x9941a087170e32 0xe3c0ed8361057e 0x2400283a10bfa 0x432c845d0cae)) (q (w 0x195400182e300f2 0xaec52740158022 0x141d0867d002a 0x110c2f440158022) (w 0x3ad444081030b06 0x20140de86e712a2 0x222c19d81f11cfe 0xdc400a888710fe))) (q (q (w 0x260467d838f03b6 0x241be83810016 0x196422e86570d52 0x443ad80790002) (w 0x19f400283a10bfa 0x3d7c1328a4e802b 0xcc401886302ae 0x19f41b88001002a)) (q (w 0x4400283a10012 0x3ad44a0401580f2 0x1fb44a881510a4e 0x6f402386e70216) (w 0xcec0f884a30fb6 0x1f8c3f787e50fe6 0x17641b88383002a 0x260467d838f03b6)))) (q (q (q (w 0xe042fe867d0016 0x241be80050742 0x196422e86570d52 0x4432a80030002) (w 0xa474c401580f2 0x1fbc40887cd003b 0x31e40fd886f110e 0x141d08001082e)) (q (w 0x7e00483710706 0x8e4088ef30f99 0x41c011833b106d 0x1174354838f0212) (w 0x2202013c0010cb2 0x29dc3c28151028a 0x3b8a014c87f0372 0x5d444081031b56))) (q (q (w 0x201401486e712a2 0xe0c19d81f1130e 0x117432b86a903b6 0x1e7443f8d790002) (w 0xb041328027145a 0xd8400a82c30456 0x1954001801f06e2 0x260467d838f0cb2)) (q (w 0xe042fe867d0016 0x241be80050742 0x9c51688870022 0xb0c115837106c2) (w 0xc00a82c104ca 0x2c4c08cfb0caa 0x241be83810cfa 0x141d085fd0022))))) (q (q (q (q (w 0xcec5b387be803f 0xcc437880310c6 0x541608265003e 0x4354865908ba) (w 0x33ec1b8838306c2 0x26042fe801106fa 0x241c0867d0016 0x19da00ac0050742)) (q (w 0x117403c84eb1af2 0x3a6458281bb0f9a 0x7e00283a10002 0x9046c18e691a39) (w 0x235c1618d7900fe 0x72c2b581c508ba 0x204401185690aca 0x76c35f8745003e))) (q (q (w 0x144000886f071e 0xdc444383830fde 0x141d080550012 0x99477f8ee0803f) (w 0x1c6452c83450006 0x221c3f78051003e 0x54836805510de 0x2c4c08cfb0022)) (q (w 0xe0c1c083610002 0x17f4004837106fa 0x2e33e80050742 0x57c52c895b17f5) (w 0x60c00183f908ba 0x36404585e90262 0x1fc459488251cee 0xe1c01c8f911e0a)))) (q (q (q (w 0x17f433e800b0592 0xd8400283a10002 0xdc41be83830702 0x18dc04e400b8012) (w 0x163c586860d0306 0x292c32b845d1b9e 0x2c72980010d5a 0x3e44067800300aa)) (q (w 0x141d082c91cee 0x46004837d0702 0x6242718d071ac1 0x161c3398ded19e6) (w 0x1a4c3488a010b0a 0x3e4401c83870d42 0xb2473b80551e0a 0xdf41c080050742))) (q (q (w 0x2fc4a140158012 0x5440af81830a6e 0x443bd86c114b2 0x33c00182e3002a) (w 0x3e4401c838706c2 0xb2473b83830fe2 0xdf41c080050742 0x35a422e40118012)) (q (w 0x18dc0e784e30306 0x119c4b68697151e 0x300c63280031c4a 0x1a9c30086031402) (w 0x39dc02a80110d46 0xe1c01c8f910fe2 0xe8400082c9059a 0xe0c1c08361000a)))))) (q (q (q (q (q (w 0x345a008c00906fa 0x29641a1800305aa 0x57c6a587530d82 0x14ac34a85370306) (w 0x8a41c187f106c2 0x180c72b800b1ca6 0xe041be80050742 0x3bbc05240158012)) (q (w 0x34003824d057a 0x544c08e551bda 0x141d086a30c06 0xdf41c082290022) (w 0x57c01e40078012 0x60c744826508f2 0x2fc32b82df08ba 0x15400086ad1496))) (q (q (w 0x2c72983830fe2 0x241be838119f6 0x141d080cf0006 0x343508a00801b) (w 0x33c67d800305c6 0xe0400283a1000e 0x1e008800906fa 0x203a006c6a10225)) (q (w 0xd848038a110026 0x4400483710706 0x2e6477180648027 0x19ac2c1801300b2) (w 0x117434b86370c8e 0x393400686ad1496 0x406782930006 0x884005800906e2)))) (q (q (q (w 0xe3c0f880550676 0x141d08011000e 0x254439c8436801b 0x42c38b81b913ca) (w 0xdc41c1836114b2 0x560ed80110012 0x23c2378ed50185 0x33ac20e8ab5077e)) (q (w 0xa3400a815113fa 0x2e645d683f90822 0xe04000845d0946 0x7c400583710706) (w 0x180c30086a30402 0x2402a833b023a 0x141d08011071e 0x1c00686a701e2))) (q (q (w 0x3bc200ac00305c6 0x183c293877b02a2 0x2c0401d846f0852 0xd8402c80150496) (w 0x1a8c0f8800b06e2 0x15400686a7023a 0x44003838f0012 0x18f400182e30c6e)) (q (w 0xa0c71283da802b 0x4c22e84e31602 0x18dc31e8003002a 0x180c30081f10002) (w 0x2402a833b023a 0x141d08011071e 0x1c00686a701e2 0x2408e8696800f))))) (q (q (q (q (w 0x3435380070d46 0x230a003c011071e 0x23fc3d8881b07aa 0x238474f9054801b) (w 0x346fd86151036 0x122c244845d0946 0x1546c380070002 0x392c20b846f0cf6)) (q (w 0xe841c781f103b6 0x832009c011000a 0x330415f8f231cf2 0xe0400283a10c06) (w 0x56005800906e2 0x1c000845d001a 0xe7433d80551b0e 0x7c40ed841708de))) (q (q (w 0x4400283a1071e 0xffc59f400d8026 0x1ec440d88c30106 0x1c8c80388e1120a) (w 0x4c61c800d1926 0x241b883830002 0x1546c38759000e 0x105c237800b0cf6)) (q (w 0x141d0838f03e2 0x3e44004400d8022 0x36003800d0027 0x1e417083c303cd) (w 0xb0422e88970456 0x28dc353865f057e 0x994139826b05aa 0x25744c283450686)))) (q (q (q (w 0x55c0dc86e30dca 0x1f5c3d8881b001e 0x43fc890511fe 0xdf41c1838106c2) (w 0x1d64129800906e2 0x2c33d80551b0e 0xe3c0f881db082e 0x1c0098e4b001a)) (q (w 0x3600880050742 0x206c00781570489 0xe3c0ed81f10ff2 0x1c725800d0006) (w 0x1e00880090706 0x6a43e6400d91da 0x45828e9908ba 0x1e0419b863a8027))) (q (q (w 0xeec07b86f51c9e 0x180c1db88b909a6 0x19cc21182930b4e 0xdc432c81d50076) (w 0x255c38b8761113e 0x184424c839508de 0x183431b80130046 0x163c1718715141e)) (q (w 0x23a42cd818511ce 0xc52c87190d7e 0x2c06d822104fa 0xe841c781db06c2) (w 0x39dc1c187ef000a 0xdf41c08007001a 0x22e200fc0110012 0xa342ef82f50806))))))) (q (q (q (q (q (q (w 0x1df4357804b04e6 0x393c10283371dca 0x3fc23e81071392 0x2044011801f08ba) (w 0x18341ca86370026 0x1afc4ab8a0f0c22 0x1c6438a8761149a 0xd840008a590e2e)) (q (w 0x76c1c187ef06e2 0x163c1718011071e 0xe842cd818511ce 0x9f400188e9000a) (w 0x36c1c08e770442 0x241be800d000e 0x8f43bd40138016 0x1df43618ee504d6))) (q (q (w 0xd8410282390d5e 0x239c2c782e304a6 0x141d0859b030a 0x88413e800311d2) (w 0xdf406d83811cee 0x4c0ad815d0016 0x241c1800d0fde 0x3fc357401f800e)) (q (w 0x81c13587650d86 0x7c1948a2d0e1a 0x163c171825306c2 0xe842cd818511ce) (w 0x9f400188e9000a 0x57400580db0442 0x55c011810702b6 0x39dc1c187ef0026)))) (q (q (q (w 0xdf41c08007001a 0x3bd200fc0110012 0x28f409f853b09aa 0x1c2c38386d70ee6) (w 0x7c18783111c9e 0x163c1c781db113e 0xe842cd818511ce 0x9f400188e9000a)) (q (w 0x54400580db0442 0x20440af88d70aca 0x55c0118107113a 0x39dc1c187ef0026) (w 0xdf41c08007001a 0x7a013c0110012 0x1dec3868e4f066e 0x36c110827d0006))) (q (q (w 0x8c083889d0016 0xe0c3f7801302ae 0xe04003800d1cee 0x46008800906fa) (w 0x443068637004d 0x614473858f05c6 0x23a400283a10b36 0x39dc110827d0006)) (q (w 0x3400380db0702 0x46005800906fa 0x149c2438411042d 0xec643853d156a) (w 0x19fc2b2801108ba 0x57c0ab88d71022 0x1fbc73b801302a2 0x4003800d113e))))) (q (q (q (q (w 0xe0c1c080050742 0x21ba003c00906fa 0x127c0dd400d8002 0x2c840d081a508de) (w 0x3b8c31b80031c4a 0x19d45568a5517c2 0x2914271811d01e2 0x93402a800b08ba)) (q (w 0x55c0ed887110ce 0x4d41c781f11006 0x2ca400283a10592 0x1f8c006837d0702) (w 0x241c18001000e 0x1b0c12885ac8023 0x32c0d0805b0456 0x180c00a8003057e))) (q (q (w 0x5d416a886904fa 0x1d7c4a888730686 0x1b943738c7b12ba 0x994139826b0dc6) (w 0x1efc3c58b690966 0x1e6c40181570022 0x4d41c7824d03e2 0xb2400680551c96)) (q (w 0x21d459487e304a6 0x2084432887110ce 0x141d08001000e 0xdf41c1838106c2) (w 0x3292003c00b0012 0x33c15f80030456 0x5d444086031982 0x154005888d1116)))) (q (q (q (w 0x7c440282010f3a 0x141d082c9071e 0x221c1be8381104a 0x12cc0048371000e) (w 0x1b9c4a886e50ebe 0x2c3008ed0801b 0xe0400388250592 0xe84004837106fa)) (q (w 0x33040624011800a 0x308c44080790c06 0x2c259800d0f0a 0x1e7402a81db0022) (w 0x7c4402800f0402 0xe84164838f03fe 0xdf41c08825000a 0x40038863110e))) (q (q (w 0x2ce2006c00906e2 0x163c2378151093e 0x13141ed8bb31102 0x3b8c00186370d22) (w 0x19d433b83a917c6 0xec08e80f1050a 0x3422e865909c6 0x80402a88050f3a)) (q (w 0xe3c44381db03e2 0x21fc444888d0002 0xdf41c088250592 0x2c3ac80050742) (w 0xdc400380111116 0xdc400388910012 0x2648680078012 0x2e1c78e4b0049)))))) (q (q (q (q (q (w 0x157c18c8cf7029d 0x21140ff84f715fa 0xb1c16688ef103a 0x141d0800b0592) (w 0x1612005c009000e 0x1c5f88675006a 0x361c5831b0012 0x210c36680371945)) (q (w 0x10e459f873d072a 0xa008c1e3000e 0x17b42ca86c114b2 0x161c25b8ad90e8e) (w 0x9fc459852b0a02 0x117427684d500f6 0x2400388ef09c6 0x50a009c3f90002))) (q (q (w 0x4c08780030d06 0x13fc0af80110126 0x138c22e810709aa 0x9fc000800911de) (w 0x3742914011800e 0x5ec2c381d30852 0x32c00888e314de 0xae40508d05118a)) (q (w 0xc1416687b300f2 0x224c1b08dbf0ff6 0x22cc53d838b06d6 0x157c00684f300f6) (w 0xb24163884503e2 0x1c00283a111de 0x295c3bf40118012 0xb1453786a30f2e)))) (q (q (q (w 0x3af4825802f168e 0x13b42798011127e 0xe2c1b5800d09c6 0x21140f8855f1b7e) (w 0x22cc3ec807b103a 0xb2416382cd11de 0x1c00283a10002 0x2072005c00b0012)) (q (w 0x2c00388ef1dde 0x238c649845c8017 0x18d4237807307aa 0x42c1a1800305aa) (w 0x1fec0ed800102ae 0xe241b0890103f2 0x241c3b786a70d46 0x1b8c3c7895d0bfa))) (q (q (w 0xe8430188c50042 0x9fc005800f000a 0x7fc3ec82010f66 0x4600388ef071e) (w 0xaf46498f5506bd 0x9746f986230912 0x211433a8677098a 0x5c5ff806309c6)) (q (w 0x180c3b780111126 0x435586a30d4e 0x7e400581b50012 0xe8400388ef071e) (w 0x381c00b4011800a 0x31cc10f821d070a 0xafc16088610056 0xe8400083890022))))) (q (q (q (q (w 0xe3c0fc8009000a 0x132a008c00711de 0x19d433b861b1b2e 0x427181310ab6) (w 0x10ac77140138012 0x2314029845b089e 0xed44e689070d7a 0x1fec45986750c7e)) (q (w 0x82410087b303f2 0x117400d88e306c2 0x224c17180030026 0xca463d807b05b6) (w 0x6f437289570712 0x8ac0ed82c100f2 0x9fc00581ff001e 0x1c477838f0cae))) (q (q (w 0x46cb80090b9a 0xe840088601057e 0x46c0964015800a 0x365c2d9801509aa) (w 0x4c22e82d5130a 0xb6c44982e30006 0xe241948c7b00f6 0x1e40de86e512ae)) (q (w 0x3c11581db0582 0xafc13f800b03fe 0x4430080090cae 0x23bc1c780050742) (w 0x170200ac001000e 0x12e435683b70c32 0x19dc33984d50aee 0xc009845d002a)))) (q (q (q (w 0xe2416d889305c6 0x1b944ab89850652 0xb041158079037a 0x180432b8c7b057e) (w 0x76c0ff800f0022 0x141d08001071e 0x9fc477800b0012 0x224a008c00700f6)) (q (w 0x7e400b87fb029a 0xc3ec800f0027 0x75c57e838b09c6 0x240008dc70cee) (w 0x211413f88ef0016 0x441648007058e 0xe8200ac0050742 0x3a0413f80050026))) (q (q (w 0x1f64000800b09c6 0x1c00488ef09ee 0x224c0ab8c168027 0xd841bd836b0ff6) (w 0x211413f80130716 0xe8400882c9058e 0x13dc2718e81000a 0x2c004800711de)) (q (w 0x254417640138002 0x2a5c28f86e7118a 0x238c44986a5120e 0x6c41a84f90a3a) (w 0x3a043ec80130006 0x19bc53d84ed09ee 0x22cc477800b09c6 0xb24163884500f6))))))))) (q (q (q (q (q (q (w 0x180400382cd0f66 0x4400283a1056a 0x542d980011b2e 0x7e00486570456) (w 0x1c13f814d0015 0x156c3468e0a8043 0x84449801715b6 0x1f6400781f90ff6)) (q (w 0xc5ef8afd0716 0x7c5f88675181a 0x411580151b2e 0x211413f88ef0016) (w 0x441648007058e 0x2432b80050742 0x17347ad802c802b 0x19d433b868d0b36))) (q (q (w 0x138c098855b0152 0xdac57e838b002e 0x23bc00581b50002 0x1c1638845059a) (w 0xe8430080110592 0x540048657000a 0x8ec00c80b6803f 0x29641b286c30de2)) (q (w 0xb1c422830502ae 0xb1403c85a30592 0x7c4498601002a 0x1f640f0827f0006) (w 0xe8400882cd0f66 0x8140058007000a 0x21147fb88ee8033 0x441648007058e)))) (q (q (q (w 0x62011c0050742 0xb8c563832904aa 0x1b9c36486e512ae 0x257452c836115fa) (w 0xb1403c898b0dc6 0x1ecc0ef8601002a 0x55c13f8011059a 0x7c44980230ff6)) (q (w 0x1c47780030016 0x2bf400780050742 0x1b8c4ae8a5906c2 0x7c449898b02ae) (w 0x77c13f88ef0006 0xb343d980230ff6 0x1e400580070022 0xe843008015058a))) (q (q (w 0x9cc6904019800a 0x177c09d813d052a 0xc741fc80e717aa 0x1ab40468629089e) (w 0xe2c4ca857d0b02 0x1ec4598a7b060a 0xe4436a86e30ece 0x241c5b9858d08f6)) (q (w 0x1f644f683b7038e 0x11bc5fe889303be 0x3f8c3728985096e 0xb343d9801b11c6) (w 0xb1403c80230ff6 0x1cb40078601002a 0x9fc00586570c82 0x2fc4271845d09aa))))) (q (q (q (q (w 0x2114004800111de 0xe8400882c9058e 0x7e0038019000a 0x1e3410386bd1189) (w 0x7c1b083870f16 0x11bc4838bfd1126 0x26141db84b7038e 0x3c22e86e513da)) (q (w 0x138c53d8fe30fb2 0x2fc4471872d09aa 0x1e400c801b0c82 0x180432b8015058a) (w 0x22cc47780090002 0xb1c422807b04fe 0x8c3fd81df0592 0xe8400882cd0f66))) (q (q (w 0x560058007000a 0x240eb83e117e1 0x1c163884511de 0x141d080110592) (w 0x55c71d4019802a 0x3d444980791316 0x9fc1b08dc706d6 0x1fec0ef82c7108a)) (q (w 0x2c16687b30046 0x6400180131202 0x1c47784f30baa 0xe8400882c90012) (w 0x238a009c015000a 0x3f5430180c91142 0xa4400b85811126 0x17543ec80130716)))) (q (q (q (w 0x29ec27984f708ba 0x2400084d509c6 0x1ec45988ef036a 0x8c3fd81df0592) (w 0xe8400882cd0f66 0x540058007000a 0x3fba009c0190006 0x1f642c782e31cca)) (q (w 0x2bf448388930212 0xc6c2f58adb08ba 0x1a8435386590c6e 0x2400086770cf2) (w 0x211413f88ef0016 0xe8400882c9058e 0x240401187fb000a 0x6438d8003000e))) (q (q (w 0x3b8a00fc013002a 0x1a2446280531a6a 0x241c5aa85fd0bd6 0x1e0c772858f0b4a) (w 0x1dcc52c83650d72 0x1b8c102823112ba 0xb8c7f781570042 0xb343d9807b1166)) (q (w 0x8c3fd8845060a 0x6438d80031202 0x7c2ea83ab0026 0x4416380150592) (w 0x3c3ec80050742 0x1c13f800b11de 0x382c2898ada8017 0x156c5808d7d0cea)))))) (q (q (q (q (q (w 0x2c44980170cb2 0x240008afd0716 0x1c163884511de 0xeac6b080130032) (w 0x4416485d507d2 0x7c00a80050742 0xe1c0e0858a8017 0x4c00f8d610016)) (q (w 0x4416480150032 0x1c00283a111de 0x1aa47bb400b8012 0xe3c2c282c91f06) (w 0x23bc00480050742 0x46003800b00f6 0x2fc4449801d0005 0x1c13f800900c6))) (q (q (w 0x6dc2d888e28027 0x23146b18bdf0106 0x2c0430186750cee 0x5c48381310cb2) (w 0xe14140834f06a2 0x1f6440e81010026 0x7fc0fc87fb03e2 0x400881db070e)) (q (w 0x105c3d9827f0012 0xe84477800b0532 0x2952008c007000a 0x196430186770062) (w 0xe141a880170262 0x15cc3ec881d0026 0x7e43fd81f10afe 0xe84000838703fe)))) (q (q (q (w 0x22cc4778009000a 0x1c005829900f6 0x1aa424a40138022 0xb247c1800d17e2) (w 0xe840088013071e 0x23bc0058009000a 0x3fba006c00700f6 0x2c13282e30426)) (q (w 0x4e02288c48023 0x34d45bf85d507a2 0x19dc356868d11c6 0x8043d981db181a) (w 0x241c00080170566 0xc00888930502 0x37dc1c48f8317e2 0x1fec0f8881d001e))) (q (q (w 0x9fc57e87d903f2 0x341c588ef0ae6 0x2c004800700f6 0x238a00ac0050742) (w 0x160c346818d0026 0x156c0988c0d002a 0xa0400b89070cb2 0x2fc400180111126)) (q (w 0x41c48f830566 0x76c3ec8df71166 0x8043d981f90ff6 0xe2c0f8881d001e) (w 0x3457e800b00f6 0x141d0800911de 0x23ba006c00704fe 0x224a007c0071dde))))) (q (q (q (q (w 0x7e400b87fb0f16 0xe841c4838f06c2 0x11740058265000a 0x23bc27b87d90002) (w 0x20740038009001a 0x1ba007c00f000e 0x1e2c40e893f1996 0xdec1b587fb1126)) (q (w 0x1174005826506c2 0x23bc27b87d90002 0x4e0038009001a 0x5c4278d150519) (w 0xe2c2bb857d0b02 0x75c2ea801b0026 0x1ec72a8a7b09e6 0xb1c15888ef1166))) (q (q (w 0x141d080010592 0x340058009000e 0x240038ce7001e 0x138c0074015801a) (w 0x34004800711de 0x1fec008881c801f 0x5400181f903e2 0x13dc11b87d904fe)) (q (w 0x3447784e308ba 0xe00380010012 0x28bc40e817f1369 0x1fec2ac8b190f16) (w 0xe2c1b0837b0026 0x5413288930006 0x2c1648e550562 0x1ec4598a7b058e)))) (q (w 0x1f6400084e308ba 0x2400688ef09ee 0x1c00283a1001e 0xc1b58d2e8007) (w 0x23bc03d8e5509c6 0x3400782c9058e 0xe8400380090016 0x1000a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u184 := negOk (f:=f) (i:=184) (fun eq => h184 ((endpointIff z 55 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s1640690 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3963,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u96 Z823 96),Z1867,(R u127 Z2850 127)⟩,⟨⟨Z308,Z4053,Z308,Z308⟩,Z1064,Z2093,(R u127 Z3154 127)⟩,⟨⟨Z518,(R Z4157 u62 62),Z518,Z518⟩,Z1286,Z2281,Z3540⟩,⟨Z660,(R u96 Z1541 96),Z2479,Z3848⟩⟩,⟨⟨⟨Z113,Z3983,Z113,Z113⟩,(R u82 Z909 82),Z1904,Z2947⟩,⟨⟨Z346,Z4090,Z346,Z346⟩,(R Z1126 u118 118),(R u98 Z2145 98),(R u127 Z3253 127)⟩,⟨Z557,Z1343,Z2323,Z3613⟩,⟨Z703,(R (R u34 (R Z1729 u2 2) 34) u50 50),(R u98 (R u82 Z2587 82) 98),Z3906⟩⟩,⟨⟨⟨Z186,(R Z4014 u60 60),Z186,Z186⟩,Z950,Z1987,Z2995⟩,⟨⟨Z401,Z4111,Z401,Z401⟩,(R Z1179 u95 95),Z2201,Z3339⟩,⟨Z590,(R (R Z1469 u31 31) u61 61),Z2367,Z3719⟩,⟨Z751,Z1764,Z2641,Z3924⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4033 u62 62),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1009 82),Z2046,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z450 65),(R Z4131 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1247,Z2254,Z3460⟩,⟨Z630,Z1500,(R u127 Z2420 127),Z3789⟩,⟨Z782,(R u34 Z1801 34),Z2739,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3968,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 (R u1 Z838 1) 18),Z1880,Z2932⟩,⟨⟨Z318,Z4058,Z318,Z318⟩,Z1071,Z2106,(R u127 Z3164 127)⟩,⟨⟨Z531,(R Z4165 u60 60),Z531,Z531⟩,(R u18 Z1293 18),(R (R Z2300 u47 47) u61 61),Z3575⟩,⟨Z666,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R Z2486 u128 128),Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3994,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1932 98),Z2956⟩,⟨⟨Z350,Z4097,Z350,Z350⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),(R u98 Z2154 98),(R u127 Z3258 127)⟩,⟨Z561,(R (R Z1367 u31 31) u59 59),Z2328,Z3639⟩,⟨Z713,(R u98 Z1735 98),(R (R (R Z2616 u52 52) u55 55) u59 59),Z3911⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4018,(R Z191 u66 66),(R Z191 u66 66)⟩,Z961,Z1997,Z3004⟩,⟨⟨Z405,(R Z4115 u48 48),Z405,Z405⟩,(R u96 Z1213 96),Z2216,Z3395⟩,⟨Z613,Z1478,Z2371,Z3733⟩,⟨Z757,Z1778,Z2645,Z3929⟩⟩,⟨⟨⟨Z247,Z4038,Z247,Z247⟩,Z1027,(R Z2061 u120 120),Z3068⟩,⟨⟨Z460,(R Z4136 u48 48),Z460,Z460⟩,Z1262,Z2258,Z3465⟩,⟨Z638,(R (R Z1526 u32 32) u62 62),(R u127 Z2427 127),Z3805⟩,⟨(R u96 Z809 96),(R u98 Z1828 98),(R Z2747 u118 118),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3972 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z864 65) 82),Z1887,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z333,(R Z4063 u60 60),Z333,Z333⟩,(R u18 Z1081 18),Z2114,Z3210⟩,⟨Z546,(R u18 Z1308 18),Z2307,Z3589⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),(R Z2511 u50 50),Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3999 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,Z926,(R u98 Z1949 98),Z2962⟩,⟨⟨(R Z374 u24 24),(R Z4101 u62 62),(R Z374 u24 24),(R Z374 u24 24)⟩,Z1158,(R u98 Z2161 98),Z3318⟩,⟨Z565,(R (R Z1390 u92 92) u95 95),(R (R Z2350 u48 48) u62 62),Z3670⟩,⟨Z722,(R u98 Z1740 98),Z2623,(R Z3916 u60 60)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4023,(R u1 Z205 1),(R u1 Z205 1)⟩,Z967,Z2006,Z3016⟩,⟨⟨Z429,Z4121,Z429,Z429⟩,(R u96 Z1225 96),Z2221,Z3405⟩,⟨Z618,Z1482,Z2377,Z3739⟩,⟨(R Z771 u95 95),Z1789,Z2693,Z3934⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4043,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1039,Z2065,(R Z3118 u128 128)⟩,⟨⟨(R Z509 u66 66),Z4142,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1268,Z2265,Z3491⟩,⟨Z648,(R u96 Z1530 96),Z2463,Z3830⟩,⟨(R u96 Z813 96),(R u98 Z1838 98),(R Z2751 u118 118),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3978,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z902 82),Z1898,Z2943⟩,⟨⟨Z342,Z4082,Z342,Z342⟩,(R u82 Z1107 82),(R u34 Z2125 34),(R (R Z3225 u118 118) u128 128)⟩,⟨Z551,(R u82 Z1331 82),Z2311,Z3595⟩,⟨Z692,(R u98 (R u65 Z1689 65) 98),Z2538,Z3900⟩⟩,⟨⟨⟨Z158,Z4008,Z158,Z158⟩,Z937,(R (R (R Z1982 u40 40) u47 47) u55 55),Z2975⟩,⟨⟨Z381,(R Z4105 u48 48),Z381,Z381⟩,Z1165,(R (R Z2195 u47 47) u59 59),Z3328⟩,⟨Z579,Z1402,Z2359,Z3684⟩,⟨(R (R Z747 u31 31) u47 47),Z1751,Z2632,Z3920⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4028,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z997 82),Z2010,(R u127 Z3050 127)⟩,⟨⟨(R u65 Z443 65),Z4126,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1239,Z2232,Z3451⟩,⟨Z622,(R Z1495 u95 95),(R u127 Z2411 127),Z3763⟩,⟨(R Z776 u95 95),Z1794,Z2700,(R Z3939 u62 62)⟩⟩,⟨⟨⟨Z300,(R Z4048 u60 60),Z300,Z300⟩,Z1053,Z2076,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z513,(R Z4152 u62 62),Z513,Z513⟩,Z1280,Z2269,Z3498⟩,⟨Z656,Z1536,Z2470,Z3840⟩,⟨(R u96 Z819 96),Z1852,(R u127 Z2843 127),(R Z3959 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3964,(R u65 Z24 65),(R u65 Z24 65)⟩,Z825,Z1868,(R u127 Z2852 127)⟩,⟨⟨Z309,Z4054,Z309,Z309⟩,Z1065,Z2097,(R u127 Z3161 127)⟩,⟨⟨Z519,Z4159,Z519,Z519⟩,Z1287,Z2294,Z3542⟩,⟨Z663,(R u96 Z1542 96),(R Z2482 u128 128),Z3849⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z910 82),Z1905,Z2948⟩,⟨⟨Z347,Z4092,Z347,Z347⟩,Z1129,(R u98 Z2148 98),(R u127 Z3254 127)⟩,⟨Z558,(R (R Z1363 u31 31) u59 59),Z2324,Z3620⟩,⟨Z707,(R u98 Z1730 98),Z2594,Z3907⟩⟩,⟨⟨⟨Z187,(R Z4015 u62 62),Z187,Z187⟩,Z951,Z1988,Z2997⟩,⟨⟨Z402,(R Z4112 u60 60),Z402,Z402⟩,(R Z1180 u95 95),Z2203,Z3343⟩,⟨Z598,(R (R Z1470 u31 31) u61 61),Z2368,Z3721⟩,⟨Z752,Z1766,Z2642,Z3926⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4034,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1021 u92 92),Z2052,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z452 65),(R Z4132 u62 62),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1248,Z2255,Z3462⟩,⟨Z632,Z1506,(R u127 Z2422 127),Z3791⟩,⟨Z788,(R u34 Z1803 34),Z2742,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3969,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z840 1) 18),Z1881,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z320,Z4059,Z320,Z320⟩,Z1072,Z2109,(R u127 Z3165 127)⟩,⟨⟨Z541,(R Z4166 u62 62),Z541,Z541⟩,(R u18 Z1297 18),(R (R Z2302 u47 47) u61 61),Z3578⟩,⟨Z667,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R Z2487 u128 128),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3995,(R u65 Z126 65),(R u65 Z126 65)⟩,Z917,(R u98 Z1936 98),Z2959⟩,⟨⟨Z351,Z4098,Z351,Z351⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),(R u98 Z2157 98),(R u127 Z3260 127)⟩,⟨Z562,Z1381,Z2329,Z3641⟩,⟨Z716,(R u98 Z1736 98),(R (R (R Z2619 u52 52) u55 55) u59 59),Z3912⟩⟩,⟨⟨⟨Z194,Z4020,Z194,Z194⟩,Z963,Z1999,Z3007⟩,⟨⟨Z406,Z4117,Z406,Z406⟩,Z1214,Z2217,Z3397⟩,⟨(R Z614 u92 92),Z1479,Z2374,Z3735⟩,⟨Z759,Z1779,Z2646,Z3930⟩⟩,⟨⟨⟨Z249,Z4039,Z249,Z249⟩,Z1032,(R Z2062 u120 120),Z3100⟩,⟨⟨Z471,(R Z4138 u48 48),Z471,Z471⟩,Z1264,Z2259,Z3467⟩,⟨Z645,(R u96 Z1527 96),(R u127 Z2428 127),Z3806⟩,⟨Z810,(R u98 Z1829 98),(R Z2748 u118 118),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 (R u65 Z866 65) 82),Z1892,Z2940⟩,⟨⟨Z335,(R Z4064 u62 62),Z335,Z335⟩,(R u18 Z1082 18),Z2115,Z3213⟩,⟨Z547,(R u82 Z1319 82),Z2308,Z3591⟩,⟨Z689,(R u34 (R u1 Z1666 1) 34),(R Z2513 u50 50),Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4000 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,Z934,(R Z1955 u118 118),Z2963⟩,⟨⟨(R Z375 u40 40),(R Z4102 u62 62),(R Z375 u40 40),(R Z375 u40 40)⟩,Z1159,Z2170,Z3321⟩,⟨Z568,(R (R Z1392 u92 92) u95 95),Z2356,Z3680⟩,⟨Z723,(R u98 Z1742 98),Z2624,(R Z3917 u62 62)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4024,(R u1 Z206 1),(R u1 Z206 1)⟩,Z970,Z2007,Z3017⟩,⟨⟨(R u65 Z434 65),(R Z4122 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1231 u120 120),Z2222,Z3432⟩,⟨Z619,Z1483,Z2378,Z3741⟩,⟨(R Z773 u95 95),Z1790,(R Z2695 u120 120),Z3935⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4044,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1043,Z2067,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4144,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1273,Z2266,Z3493⟩,⟨Z650,Z1533,Z2465,Z3835⟩,⟨(R u96 Z815 96),(R u98 Z1839 98),Z2752,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3979 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z903 82),Z1900,Z2944⟩,⟨⟨Z343,Z4084,Z343,Z343⟩,(R u82 Z1113 82),(R u34 Z2128 34),(R Z3226 u128 128)⟩,⟨Z554,(R u82 Z1332 82),Z2312,Z3596⟩,⟨Z694,(R u98 (R u65 Z1692 65) 98),Z2539,Z3901⟩⟩,⟨⟨⟨Z159,Z4011,Z159,Z159⟩,Z940,(R (R (R Z1983 u40 40) u47 47) u55 55),(R (R (R Z2991 u50 50) u60 60) u62 62)⟩,⟨⟨Z387,Z4107,Z387,Z387⟩,Z1167,(R (R Z2196 u47 47) u59 59),Z3333⟩,⟨Z586,(R (R Z1416 u32 32) u60 60),Z2361,Z3686⟩,⟨(R (R Z748 u31 31) u47 47),Z1752,Z2635,Z3921⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4029,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z999 82),Z2039,(R u127 Z3051 127)⟩,⟨⟨(R u65 Z446 65),Z4127,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1241,Z2250,Z3452⟩,⟨Z624,(R Z1496 u95 95),(R u127 Z2414 127),Z3765⟩,⟨Z777,Z1795,(R u54 Z2710 54),Z3940⟩⟩,⟨⟨⟨Z302,(R Z4049 u62 62),Z302,Z302⟩,Z1057,Z2077,(R u127 Z3151 127)⟩,⟨⟨Z515,Z4153,Z515,Z515⟩,Z1282,Z2271,Z3525⟩,⟨Z657,(R u96 Z1538 96),Z2472,Z3841⟩,⟨(R u96 Z820 96),Z1854,(R u127 Z2846 127),(R Z3960 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3965,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z833 1) 18),Z1872,(R Z2855 u120 120)⟩,⟨⟨Z310,Z4055,Z310,Z310⟩,Z1069,Z2102,(R u127 Z3162 127)⟩,⟨⟨Z520,(R Z4160 u60 60),Z520,Z520⟩,Z1288,(R (R Z2297 u47 47) u61 61),Z3543⟩,⟨Z664,Z1551,(R Z2484 u128 128),Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3986,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z912 82),(R u34 Z1910 34),Z2953⟩,⟨⟨Z348,Z4093,Z348,Z348⟩,Z1141,(R u98 Z2151 98),(R u127 Z3255 127)⟩,⟨Z559,(R (R Z1364 u31 31) u59 59),Z2325,Z3632⟩,⟨Z711,(R u98 Z1731 98),Z2610,Z3908⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4016 u62 62),(R Z188 u66 66),(R Z188 u66 66)⟩,Z952,Z1990,Z2998⟩,⟨⟨Z403,(R Z4113 u62 62),Z403,Z403⟩,(R Z1181 u95 95),Z2205,Z3375⟩,⟨Z604,(R (R Z1471 u31 31) u61 61),Z2369,Z3722⟩,⟨Z754,Z1770,Z2643,Z3927⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4036,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1023,Z2055,(R u127 Z3062 127)⟩,⟨⟨Z455,(R Z4134 u48 48),Z455,Z455⟩,Z1251,Z2256,Z3463⟩,⟨Z634,Z1508,(R u127 Z2424 127),Z3792⟩,⟨(R u96 Z806 96),(R u98 Z1826 98),Z2744,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3970,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z859 65) 82),Z1882,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z328,Z4060,Z328,Z328⟩,Z1074,Z2111,(R u127 Z3166 127)⟩,⟨⟨Z543,(R (R Z4167 u60 60) u62 62),Z543,Z543⟩,(R u18 Z1299 18),Z2304,Z3579⟩,⟨Z668,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2488,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3996,(R u65 Z127 65),(R u65 Z127 65)⟩,Z922,(R u98 Z1942 98),Z2960⟩,⟨⟨Z352,(R Z4099 u60 60),Z352,Z352⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2158 98),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨Z563,(R (R Z1388 u92 92) u95 95),Z2336,Z3651⟩,⟨Z719,(R u98 Z1737 98),(R (R Z2620 u55 55) u59 59),Z3913⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4021,(R u1 Z200 1),(R u1 Z200 1)⟩,Z964,Z2003,Z3013⟩,⟨⟨(R u1 Z423 1),Z4118,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u96 Z1216 96),Z2219,Z3399⟩,⟨(R Z616 u92 92),Z1480,Z2375,Z3737⟩,⟨Z761,Z1780,Z2681,(R Z3931 u48 48)⟩⟩,⟨⟨⟨Z261,Z4040,Z261,Z261⟩,Z1037,(R Z2063 u120 120),Z3105⟩,⟨⟨Z472,(R (R Z4139 u48 48) u60 60),Z472,Z472⟩,Z1265,Z2261,Z3488⟩,⟨Z646,(R u96 Z1528 96),Z2430,Z3809⟩,⟨(R u96 Z811 96),(R u98 Z1836 98),(R Z2749 u118 118),Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3975,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R u18 (R Z900 u2 2) 18) u50 50),Z1893,Z2941⟩,⟨⟨Z340,Z4080,Z340,Z340⟩,(R u54 (R u18 Z1083 18) 54),Z2117,Z3222⟩,⟨Z548,(R u82 Z1322 82),Z2309,Z3593⟩,⟨Z690,(R u34 (R u1 Z1668 1) 34),Z2525,Z3897⟩⟩,⟨⟨⟨Z139,Z4004,Z139,Z139⟩,Z935,Z1958,Z2964⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4103,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z1161,(R (R Z2191 u47 47) u59 59),Z3325⟩,⟨Z571,(R Z1393 u95 95),Z2357,Z3682⟩,⟨Z724,(R u98 (R Z1745 u66 66) 98),Z2627,Z3918⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4025 u48 48),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z972 18),Z2008,(R u127 Z3045 127)⟩,⟨⟨(R u65 Z437 65),(R Z4123 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,Z2223,Z3434⟩,⟨Z620,Z1490,Z2379,Z3747⟩,⟨(R Z774 u95 95),Z1791,(R Z2696 u120 120),Z3937⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4045,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1046,Z2068,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R Z511 u66 66),Z4148,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1274,Z2267,Z3495⟩,⟨Z652,Z1534,Z2466,Z3837⟩,⟨(R u96 Z817 96),(R u98 Z1840 98),(R u56 (R u54 Z2756 54) 56),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3980 u62 62),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z906 82),Z1901,Z2945⟩,⟨⟨Z344,(R Z4085 u48 48),Z344,Z344⟩,(R u82 Z1114 82),(R u34 Z2131 34),(R (R Z3227 u118 118) u128 128)⟩,⟨Z555,(R Z1337 u92 92),Z2313,Z3601⟩,⟨Z695,(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2577 82) 98),Z3902⟩⟩,⟨⟨⟨Z175,Z4012,Z175,Z175⟩,Z948,(R (R Z1984 u47 47) u55 55),Z2992⟩,⟨⟨Z398,Z4108,Z398,Z398⟩,(R Z1176 u95 95),Z2197,Z3335⟩,⟨Z587,(R (R Z1420 u32 32) u60 60),Z2363,Z3688⟩,⟨(R (R Z749 u31 31) u47 47),Z1754,Z2639,Z3922⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4031,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1000 82),Z2041,(R u127 Z3055 127)⟩,⟨⟨(R u65 Z447 65),Z4128,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1242,Z2252,Z3456⟩,⟨Z626,(R Z1497 u95 95),(R u127 Z2416 127),Z3774⟩,⟨Z778,Z1796,Z2719,Z3941⟩⟩,⟨⟨⟨Z306,Z4051,Z306,Z306⟩,Z1058,Z2080,(R u127 Z3152 127)⟩,⟨⟨Z516,Z4155,Z516,Z516⟩,Z1283,Z2273,Z3538⟩,⟨Z658,(R u96 Z1539 96),Z2474,Z3842⟩,⟨Z821,Z1860,(R u127 Z2847 127),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z836 1) 18),Z1875,Z2912⟩,⟨⟨Z315,(R Z4056 u48 48),Z315,Z315⟩,Z1070,Z2103,(R u127 Z3163 127)⟩,⟨⟨Z522,(R Z4161 u62 62),Z522,Z522⟩,(R u18 Z1290 18),(R (R Z2299 u47 47) u61 61),Z3574⟩,⟨Z665,(R u96 Z1646 96),(R Z2485 u128 128),Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z914 82),(R u34 Z1912 34),Z2954⟩,⟨⟨Z349,Z4094,Z349,Z349⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),(R u98 Z2152 98),(R u127 Z3257 127)⟩,⟨Z560,(R (R Z1366 u31 31) u59 59),Z2326,Z3637⟩,⟨Z712,(R u98 Z1732 98),(R (R (R Z2615 u52 52) u55 55) u59 59),(R Z3909 u48 48)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4017,(R Z190 u66 66),(R Z190 u66 66)⟩,Z960,Z1994,Z3003⟩,⟨⟨Z404,Z4114,Z404,Z404⟩,(R u96 Z1210 96),Z2207,Z3392⟩,⟨(R Z612 u92 92),(R (R Z1473 u31 31) u61 61),Z2370,Z3724⟩,⟨Z755,Z1777,Z2644,Z3928⟩⟩,⟨⟨⟨Z244,Z4037,Z244,Z244⟩,Z1025,(R Z2060 u120 120),(R u127 Z3063 127)⟩,⟨⟨Z459,(R Z4135 u48 48),Z459,Z459⟩,Z1254,Z2257,Z3464⟩,⟨Z637,(R (R Z1522 u32 32) u62 62),(R u127 Z2425 127),Z3803⟩,⟨Z807,(R u98 Z1827 98),Z2745,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3971,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 (R u65 Z862 65) 82),Z1886,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z330,Z4062,Z330,Z330⟩,Z1076,Z2112,Z3209⟩,⟨Z544,(R u18 Z1303 18),Z2306,Z3582⟩,⟨Z669,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z2499,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,Z924,(R u98 Z1944 98),Z2961⟩,⟨⟨Z353,(R Z4100 u60 60),Z353,Z353⟩,Z1156,(R u98 Z2160 98),Z3317⟩,⟨Z564,(R (R Z1389 u92 92) u95 95),Z2338,Z3661⟩,⟨Z721,(R u98 Z1739 98),Z2621,Z3915⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4022,(R u1 Z201 1),(R u1 Z201 1)⟩,Z966,Z2005,Z3015⟩,⟨⟨(R u1 Z424 1),Z4119,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 Z1222 96),Z2220,Z3403⟩,⟨(R Z617 u92 92),Z1481,Z2376,Z3738⟩,⟨Z768,Z1781,Z2682,Z3933⟩⟩,⟨⟨⟨Z262,(R Z4041 u48 48),Z262,Z262⟩,Z1038,Z2064,Z3111⟩,⟨⟨(R Z507 u66 66),(R (R Z4140 u48 48) u62 62),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1267,Z2262,Z3489⟩,⟨Z647,(R u96 Z1529 96),Z2462,Z3823⟩,⟨Z812,(R u98 Z1837 98),(R Z2750 u118 118),(R Z3952 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3976,Z88,Z88⟩,(R u82 Z901 82),Z1894,Z2942⟩,⟨⟨Z341,Z4081,Z341,Z341⟩,(R u82 Z1103 82),(R u34 Z2122 34),(R (R Z3224 u118 118) u128 128)⟩,⟨Z550,(R u82 Z1323 82),Z2310,Z3594⟩,⟨Z691,(R u34 (R u1 Z1669 1) 34),Z2537,Z3899⟩⟩,⟨⟨⟨Z146,Z4006,Z146,Z146⟩,Z936,(R (R (R Z1979 u40 40) u47 47) u55 55),Z2965⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4104,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,Z1162,(R (R Z2193 u47 47) u59 59),Z3327⟩,⟨Z573,Z1397,Z2358,Z3683⟩,⟨(R Z746 u47 47),Z1746,Z2630,Z3919⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4027,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z973 18),Z2009,(R u127 Z3049 127)⟩,⟨⟨(R u65 Z440 65),(R Z4124 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1236,Z2227,Z3437⟩,⟨Z621,(R Z1494 u95 95),Z2380,Z3756⟩,⟨(R Z775 u95 95),Z1793,(R Z2699 u120 120),(R Z3938 u60 60)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4047,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1051,Z2070,(R (R Z3122 u92 92) u128 128)⟩,⟨⟨Z512,(R Z4150 u60 60),Z512,Z512⟩,Z1277,Z2268,Z3496⟩,⟨Z654,Z1535,Z2468,Z3839⟩,⟨Z818,Z1850,(R u56 (R u54 Z2757 54) 56),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3982,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z907 82),Z1903,Z2946⟩,⟨⟨Z345,(R Z4086 u48 48),Z345,Z345⟩,(R u82 Z1119 82),(R u34 Z2134 34),(R (R Z3229 u118 118) u128 128)⟩,⟨Z556,Z1341,Z2317,Z3602⟩,⟨Z701,(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2583 82) 98),Z3905⟩⟩,⟨⟨⟨Z185,(R Z4013 u60 60),Z185,Z185⟩,Z949,Z1985,Z2994⟩,⟨⟨Z399,Z4109,Z399,Z399⟩,(R Z1177 u95 95),Z2200,Z3337⟩,⟨Z588,Z1447,Z2365,Z3718⟩,⟨(R (R Z750 u31 31) u47 47),Z1763,Z2640,Z3923⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4032 u60 60),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1008 82),Z2042,(R u127 Z3056 127)⟩,⟨⟨(R u65 Z449 65),Z4130,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1245,Z2253,Z3458⟩,⟨Z628,(R Z1499 u95 95),(R u127 Z2418 127),Z3787⟩,⟨Z779,Z1799,(R (R Z2726 u55 55) u61 61),Z3942⟩⟩,⟨⟨⟨Z307,Z4052,Z307,Z307⟩,Z1063,Z2083,(R u127 Z3153 127)⟩,⟨⟨Z517,(R Z4156 u60 60),Z517,Z517⟩,Z1285,Z2276,Z3539⟩,⟨Z659,(R u96 Z1540 96),Z2476,Z3847⟩,⟨(R u96 Z822 96),Z1866,(R u127 Z2849 127),Z3962⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
