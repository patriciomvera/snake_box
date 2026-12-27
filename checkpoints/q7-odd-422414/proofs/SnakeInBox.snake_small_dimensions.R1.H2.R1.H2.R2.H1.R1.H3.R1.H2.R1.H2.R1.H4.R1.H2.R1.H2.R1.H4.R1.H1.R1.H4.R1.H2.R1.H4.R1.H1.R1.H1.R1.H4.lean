import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123159932829786) (lf 141838208024582) (lf 141838208024582)) (lf 15906349229) (lf 62127843434513) (lf 136905641320661)) (node (lf 783705509597364358) (lf 16443220149) (lf 118761685926038) (lf 3277077)) (node (lf 119309428007061) (lf 106115557187757) (lf 123709890863261) (lf 3178857)) (node (lf 123708011454609) (lf 7047094345) (lf 1630362445917470762) (lf 136349911810076))) (node (node (node (lf 13355901063) (lf 136355146301546) (lf 13355901063) (lf 13355901063)) (lf 62126769446959) (lf 123709085524113) (lf 942183)) (node (lf 7674638256168252850312) (lf 1515577) (lf 136903762043081) (lf 3457327)) (node (lf 120407060603027) (lf 9298023808194401697964) (lf 1585320401054597152) (lf 3309941)) (node (lf 100616656707719) (lf 12175256455500821782538) (lf 13429734148749316948012) (lf 105564793733166))) (node (node (lf 11476770955) (lf 132504104607889) (lf 133604958691475) (lf 136905641238713)) (node (lf 15944596496403) (lf 136901614280857) (lf 1558296054712647706) (lf 3506497)) (node (lf 121506572230805) (lf 1441187618644951072) (lf 1892455) (lf 95667175669776)) (node (lf 15637749927) (lf 1679437) (lf 1974385) (lf 105565599039546))) (node (node (lf 112711552966797) (lf 837769598330101906) (lf 14832836821) (lf 139104597409980)) (node (lf 118209782145159) (lf 103916399648939) (lf 53332555767837) (lf 3162451)) (node (lf 35736342732817) (lf 12027736550504451858438) (lf 66528037642281) (lf 123155503644696)) (node (lf 129205167022219) (lf 1504246261309063238) (lf 64329148424243) (lf 131954281152576)))) (node (node (node (node (lf 9799024774) (lf 136354072559706) (lf 9799024774) (lf 9799024774)) (lf 1360113478899417126) (lf 132505178595533) (lf 134706483601589)) (node (lf 1187857) (lf 3825655859) (lf 1777753) (lf 3522845)) (node (lf 7969714099905612644488) (lf 139100906021045) (lf 9298167940976811344076) (lf 3391851)) (node (lf 1008911880453030032) (lf 14564270279) (lf 130307900334251) (lf 1523770))) (node (node (node (lf 92919001325703) (lf 136355683172466) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446929) (lf 8265082710607389065360) (lf 843831)) (node (lf 5570256915) (lf 35737953542169) (lf 123709622493337) (lf 3277107)) (node (lf 120409073868947) (lf 1581243) (lf 123709823844560) (lf 3187075)) (node (lf 127005338427527) (lf 129207314784459) (lf 139104127639757) (lf 102266795671606))) (node (node (lf 13624270987) (lf 8855301943827497320592) (lf 133605361344659) (lf 136905573990584)) (node (lf 86321931657363) (lf 136901614182553) (lf 121510733439131) (lf 3293509)) (node (lf 121506572181645) (lf 12953460897) (lf 6912794663) (lf 113259361976336)) (node (lf 12416524425) (lf 14027432139) (lf 1657386792259289136) (lf 123157785346106))) (node (node (lf 43431850270727) (lf 3825639475) (lf 14832803989) (lf 3195139)) (node (lf 1253401) (lf 846779546229620890) (lf 123709890978005) (lf 3490139)) (node (lf 53328528744465) (lf 127008023060679) (lf 132506789404841) (lf 136349643374616)) (node (lf 1053944579064422538) (lf 114363102478534) (lf 134706483585203) (lf 123159127523406)))) (node (node (node (node (lf 9597689991) (lf 131956428636256) (lf 9597689991) (lf 9597689991)) (lf 11879702699) (lf 114912858284177) (lf 1135043461982863572)) (node (lf 97317584773263) (lf 101717107957927) (lf 53332287234073) (lf 3326245)) (node (lf 7969822190145161560200) (lf 106115557138589) (lf 9298154428528259072156) (lf 3309933)) (node (lf 1417385) (lf 15638077641) (lf 129758144315562) (lf 1785946))) (node (node (lf 110512261243017) (lf 132503030849705) (lf 8855446076609772716176) (lf 8121131113)) (node (lf 14161191059) (lf 101717107974297) (lf 136904298930329) (lf 3391803)) (node (lf 981886983818403986) (lf 1532079) (lf 123709555343520) (lf 3416479)) (node (lf 7046766631) (lf 120410416439435) (lf 139104396091565) (lf 119858981978166))) (node (node (lf 7453250302387237781643) (lf 11289920813158069854226) (lf 1089990970954113170) (lf 1711436585663037532)) (node (lf 954862087250813074) (lf 1531963) (lf 120960977551514) (lf 3342663)) (node (lf 8117414157133615939732) (lf 178126521466952) (lf 127008828350631) (lf 131951059927056)) (node (lf 1400875) (lf 14832771277) (lf 132506990739664) (lf 136351925076026))) (node (node (lf 9961593089371192508422) (lf 7852204085) (lf 5973401683) (lf 3326211)) (node (lf 101715094462613) (lf 35738222026781) (lf 139103053766869) (lf 3408225)) (node (lf 106113677893785) (lf 118211393151111) (lf 136905372803241) (lf 102265050841116)) (node (lf 7315365933) (lf 113813011087502) (lf 134156727763122) (lf 136353267253326)))) (node (node (node (node (lf 10134610055) (lf 131956831289446) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 132506252353741) (lf 991347)) (node (lf 6493974569610265067656) (lf 101717107859607) (lf 119311441764505) (lf 3326247)) (node (lf 50031738707987) (lf 139101174472861) (lf 1585320401323098192) (lf 3457393)) (node (lf 1368103) (lf 15638012041) (lf 68727060930667) (lf 1966192))) (node (node (lf 1138699) (lf 132503030833297) (lf 120410953392339) (lf 8121032761)) (node (lf 12013756563) (lf 136901614297257) (lf 9150593986187708924056) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 35738221944865) (lf 133606435250403) (lf 3383707)) (node (lf 7046897705) (lf 981897982156300426) (lf 1135039063399415980) (lf 131953610063926))) (node (node (lf 95118293049483) (lf 133602810945683) (lf 14564368595) (lf 139104664527069)) (node (lf 100615582834823) (lf 1414163272302936090) (lf 53332555816989) (lf 3408207)) (node (lf 1318945) (lf 14228750536) (lf 127558852591782) (lf 100065759117336)) (node (lf 102815948431499) (lf 14832738445) (lf 1085497268139327664) (lf 119859653066816))) (node (node (lf 113809185431687) (lf 16443154611) (lf 119311441649815) (lf 3547567)) (node (lf 119307280507017) (lf 68723570860061) (lf 139103053766813) (lf 3539297)) (node (lf 123708011454621) (lf 1035941177416278150) (lf 1117024664621220008) (lf 123155772080156)) (node (lf 12685025453) (lf 53331750412361) (lf 68727597867093) (lf 131955757547606))))) (node (node (node (node (node (lf 1138823) (lf 126458467762266) (lf 1138823) (lf 1138823)) (lf 15906218125) (lf 62128917192777) (lf 136905641320629)) (node (lf 927837190414786698) (lf 16443154581) (lf 972895731106496662) (lf 3244315)) (node (lf 101715631349897) (lf 106115557187741) (lf 139103322218653) (lf 3309929)) (node (lf 864779649611399312) (lf 7047159881) (lf 1630362445917274154) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 138554169589866) (lf 13356032135) (lf 13356032135)) (lf 62125695688721) (lf 132505178546321) (lf 942167)) (node (lf 7674638256168252833928) (lf 35737953558553) (lf 119311441666201) (lf 3506479)) (node (lf 102814874558603) (lf 9298023808194401697948) (lf 123709890961617) (lf 3342709)) (node (lf 127005875314855) (lf 120410416455883) (lf 139104396091627) (lf 113261375242286))) (node (node (lf 13624254603) (lf 7084346957107568115856) (lf 133605361377491) (lf 136904835801273)) (node (lf 29139004497941) (lf 106115288604825) (lf 1558296054712582170) (lf 3522881)) (node (lf 121506572230797) (lf 12953559225) (lf 7047274567) (lf 100065222246416)) (node (lf 12416589993) (lf 6241755211) (lf 1657386792527921232) (lf 113262180548666))) (node (node (lf 918820095555379338) (lf 1089971177462849682) (lf 16443449557) (lf 139104597278908)) (node (lf 819738705199775878) (lf 103916399648923) (lf 68725987057741) (lf 3359067)) (node (lf 53328528777233) (lf 118211393167559) (lf 13282196222757367775272) (lf 126454038577176)) (node (lf 837765199746654346) (lf 1504246261309063182) (lf 7718199347) (lf 136352327729216)))) (node (node (node (node (lf 4764803079) (lf 138553095848026) (lf 4764803079) (lf 4764803079)) (lf 1360113478899417102) (lf 114912858316945) (lf 139104933028053)) (node (lf 82209907429036952849072136) (lf 3825655847) (lf 53332287348761) (lf 3178789)) (node (lf 7969822190145161576596) (lf 103916399599773) (lf 8265136760400524181660) (lf 3457387)) (node (lf 434217) (lf 15638012103) (lf 130307900137643) (lf 1572928))) (node (node (lf 110511187370119) (lf 106114751783085) (lf 8855378520966094717072) (lf 712759)) (node (lf 10134659219) (lf 66524816023605) (lf 136903762026649) (lf 3309875)) (node (lf 120409073868939) (lf 1581239) (lf 1013430876934635680) (lf 3219847)) (node (lf 127005875298439) (lf 120410282221707) (lf 139104127639725) (lf 105565330604086))) (node (node (lf 11476885643) (lf 8855301943827497287824) (lf 981902380739747986) (lf 1121530463204868280)) (node (lf 117108257235091) (lf 7084382990303170461848) (lf 120960977617098) (lf 3342661)) (node (lf 121508719730829) (lf 106115557171361) (lf 128108608643271) (lf 123154966773776)) (node (lf 15637881001) (lf 14832738507) (lf 132507057856721) (lf 126456320278586))) (node (node (lf 43433863553039) (lf 7852171315) (lf 16443416725) (lf 3227907)) (node (lf 31337759285257) (lf 1548349) (lf 123709890977997) (lf 3539291)) (node (lf 53330676293657) (lf 118210990497927) (lf 136904835915977) (lf 138548666662936)) (node (lf 1417261) (lf 936862535504150670) (lf 133605898215603) (lf 126457662455886)))) (node (node (node (node (lf 10134560903) (lf 136354475212896) (lf 10134560903) (lf 10134560903)) (lf 97318524510351) (lf 132506252353743) (lf 1117027414004367540)) (node (lf 97316510998665) (lf 101717107957911) (lf 66526963769369) (lf 3162407)) (node (lf 1269787) (lf 139101174472885) (lf 9298167940976408625308) (lf 3285391)) (node (lf 1482921) (lf 14027399305) (lf 1062978719843958954) (lf 1835104))) (node (node (lf 756688309946753158) (lf 132503030849681) (lf 1728595) (lf 8121131097)) (node (lf 10403111059) (lf 136901614297269) (lf 136903761928345) (lf 3473723)) (node (lf 981886983818403978) (lf 1499311) (lf 1013430876934635680) (lf 3473789)) (node (lf 3825606697) (lf 129206509461643) (lf 132507057627309) (lf 123157516910646))) (node (node (lf 86321394720907) (lf 133602945179827) (lf 5973385299) (lf 1711436585663037500)) (node (lf 954862087519248530) (lf 33539064422427) (lf 120410617757850) (lf 3375433)) (node (lf 8117414157133615939724) (lf 1679561) (lf 127558852821190) (lf 138548129792016)) (node (lf 58827831894059) (lf 15906513101) (lf 132506990739632) (lf 138550948364346))) (node (node (lf 96216999387275) (lf 12416622771) (lf 5839151175) (lf 3350935)) (node (lf 119307280507029) (lf 68723839311931) (lf 121510733455517) (lf 3473761)) (node (lf 123705863938201) (lf 127007486173319) (lf 136904835670185) (lf 105563585773596)) (node (lf 11879686315) (lf 1712209) (lf 133605831098546) (lf 138552290541646)))) (node (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 35737416622125) (lf 123709085556881) (lf 991335)) (node (lf 7674566190327676371080) (lf 12282388631) (lf 123709622509769) (lf 3326251)) (node (lf 50031738707979) (lf 139100905971869) (lf 12986944727638820388896) (lf 3482023)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 62129722712141) (lf 1982578))) (node (node (lf 1812062219) (lf 106114751733905) (lf 133605092925651) (lf 8120901689)) (node (lf 14161240211) (lf 136901614297241) (lf 1794139) (lf 3375425)) (node (lf 85837127663781805736280076) (lf 1441187618913452080) (lf 15705358563) (lf 83572547584016)) (node (lf 11879653543) (lf 1053955576194228362) (lf 1080994218401956012) (lf 133053121708086))) (node (node (lf 112710479093899) (lf 133603213631667) (lf 14832804051) (lf 139104664395965)) (node (lf 118207768879239) (lf 1414162721943142426) (lf 68725718605909) (lf 3457359)) (node (lf 18143888220177) (lf 1630279) (lf 127008761233574) (lf 102264782405656)) (node (lf 129205167038635) (lf 15906480269) (lf 1990771) (lf 123158187999296))) (node (node (lf 113811198713999) (lf 12685090997) (lf 118211661586583) (lf 3383707)) (node (lf 119309428007063) (lf 68723839311925) (lf 139103322218709) (lf 3195235)) (node (lf 106113677861009) (lf 1035945575462789254) (lf 1925227) (lf 126454307012636)) (node (lf 11879686285) (lf 62127843434569) (lf 68727597867061) (lf 133055269191766))))) (node (node (node (node (node (lf 1204359) (lf 128657491050586) (lf 1204359) (lf 1204359)) (lf 8707709976289488486540) (lf 62128917192721) (lf 139104664576213)) (node (lf 927837190414786694) (lf 9002857885867424759956) (lf 118761685827734) (lf 3375389)) (node (lf 119309428007049) (lf 139101174472891) (lf 139103053717661) (lf 3342697)) (node (lf 1008911880453062808) (lf 99135754527527676485877768) (lf 1630361895557480490) (lf 1425454))) (node (node (node (lf 7305658333200028598407) (lf 136355548954736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446957) (lf 132506252353681) (lf 942135)) (node (lf 5570207763) (lf 66524816023607) (lf 136903762043033) (lf 3522863)) (node (lf 120407060603019) (lf 9298023808194401632412) (lf 123709890961569) (lf 3211639)) (node (lf 127004935774343) (lf 129206509478091) (lf 132507057873101) (lf 131953073193006))) (node (node (lf 10403045515) (lf 8855301943827497320616) (lf 120410953375891) (lf 136905574121688)) (node (lf 46731190542357) (lf 136902151184553) (lf 1558295504352788506) (lf 3547567)) (node (lf 121506840682645) (lf 12953559201) (lf 7047274535) (lf 102264245534736)) (node (lf 11879653513) (lf 7315529805) (lf 1657386792527921200) (lf 117660227125306))) (node (node (lf 918828891648401546) (lf 1089973376486105234) (lf 14564368533) (lf 139104060407996)) (node (lf 963853893275631750) (lf 12550824107) (lf 53332555702301) (lf 3391835)) (node (lf 53330676293661) (lf 127007486189767) (lf 136905372803303) (lf 128653061865496)) (node (lf 1053944579064430763) (lf 1504246261309030414) (lf 134706483716307) (lf 138551351017536)))) (node (node (node (node (lf 2617368583) (lf 126458870415456) (lf 2617368583) (lf 2617368583)) (lf 1360113478899384334) (lf 123709085573321) (lf 139104933028021)) (node (lf 88520417992841) (lf 3691405351) (lf 53332287332377) (lf 3260709)) (node (lf 7969822186296669536392) (lf 139100906021037) (lf 9298167940976811344028) (lf 3506539)) (node (lf 434221) (lf 13490512009) (lf 129758144512202) (lf 1687630))) (node (node (lf 92919001391241) (lf 132503030849709) (lf 8855446076609906966672) (lf 13798705061769037660214)) (node (lf 10403094675) (lf 35737953443865) (lf 136904298930377) (lf 3326259)) (node (lf 837755303000948874) (lf 1581231) (lf 123709823844512) (lf 3375485)) (node (lf 819750800968704134) (lf 129206375243915) (lf 130307900154029) (lf 113261912113206))) (node (node (lf 13624369291) (lf 1466419) (lf 1089988771796639890) (lf 136904768684216)) (node (lf 99516339658901) (lf 9150449853405433594024) (lf 990912328639266970) (lf 3162439)) (node (lf 6936696433977169445004) (lf 106115288670369) (lf 128108608643239) (lf 126453501706256)) (node (lf 15637749897) (lf 15906480331) (lf 132507057856689) (lf 128655343566906))) (node (node (lf 43433863536651) (lf 4094107701) (lf 9003002018649834406036) (lf 3260675)) (node (lf 48932092846101) (lf 35738222026805) (lf 139103322218715) (lf 3318163)) (node (lf 53330676293649) (lf 127007083520135) (lf 136904835915945) (lf 1277980)) (node (lf 3288702989) (lf 114363102478478) (lf 134156727894226) (lf 128656685744206)))) (node (node (node (node (lf 11208302727) (lf 138553498501216) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 123709085573265) (lf 1135041812513849524)) (node (lf 114908697043081) (lf 12416639143) (lf 123709622509781) (lf 3211559)) (node (lf 50029725442067) (lf 106115557073053) (lf 1843297) (lf 3375473)) (node (lf 1482925) (lf 15638143177) (lf 129207784521898) (lf 1884262))) (node (node (lf 900812294115631238) (lf 106114751766673) (lf 50033618231379) (lf 8121131065)) (node (lf 12013723795) (lf 136902151184567) (lf 8265118743802991411352) (lf 3506491)) (node (lf 981886983751221386) (lf 105565600006318) (lf 1859683) (lf 3506557)) (node (lf 7046832169) (lf 129207314768011) (lf 139104127393965) (lf 126456051843126))) (node (node (lf 95117487743115) (lf 102816485367955) (lf 7852466261) (lf 1711436585662906428)) (node (lf 100615582834835) (lf 1414163272303001642) (lf 1810525) (lf 3162443)) (node (lf 8117414155484147122316) (lf 1745097) (lf 127558852821158) (lf 85772107743256)) (node (lf 10994520702001000833034) (lf 14027432077) (lf 132506990543024) (lf 113262583201856))) (node (node (lf 113809185431691) (lf 12685058227) (lf 119311441748167) (lf 3482023)) (node (lf 101715631349911) (lf 68723570860085) (lf 139103053766861) (lf 3490145)) (node (lf 106113677893777) (lf 127008023044231) (lf 1080992019110232232) (lf 113260167282716)) (node (lf 12684992683) (lf 53331750412365) (lf 2007157) (lf 126458199326806)))) (node (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 35737416622121) (lf 132505178579089) (lf 991319)) (node (lf 7674638247921714299016) (lf 12282290327) (lf 136904298930391) (lf 3359023)) (node (lf 10404224881745549475850) (lf 139100905906333) (lf 1585320401323098144) (lf 3506545)) (node (lf 10847144912192706764806) (lf 1663051) (lf 68726792478797) (lf 2031736))) (node (node (lf 2885902347) (lf 132504104607913) (lf 118211795902611) (lf 66528306077785)) (node (lf 14161436819) (lf 106115288703129) (lf 51133398278171) (lf 3408193)) (node (lf 121506840682651) (lf 1441187618913452064) (lf 16242229475) (lf 85771570872336)) (node (lf 12416524455) (lf 1053962173263995018) (lf 1135037413930401964) (lf 136351656640566))) (node (node (lf 95118293082253) (lf 133602945163411) (lf 16443416787) (lf 139104127525053)) (node (lf 118209782161559) (lf 12685107379) (lf 68725718605853) (lf 3490127)) (node (lf 35736342732825) (lf 47834058006599) (lf 1908841) (lf 113259898847256)) (node (lf 129204227498123) (lf 8707854109071898132620) (lf 7852679251) (lf 126456722931776))) (node (node (lf 113811198697611) (lf 12416622741) (lf 118761685926086) (lf 3244303)) (node (lf 101715094446217) (lf 68723839311917) (lf 123709890928797) (lf 3309923)) (node (lf 123705863905425) (lf 1646665) (lf 59930564976683) (lf 128653330300956)) (node (lf 15906250925) (lf 62128917192783) (lf 13724918087124272185396) (lf 136353804124246))))) (node (node (node (node (node (lf 1204363) (lf 131956025983066) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 123709085573325) (lf 139104664576181)) (node (lf 927837190347636870) (lf 1499191) (lf 118211594469526) (lf 3391773)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 139103053652125) (lf 3359083)) (node (lf 1008911880453062800) (lf 14027399367) (lf 130307900334283) (lf 1490998))) (node (node (node (lf 84122371432583) (lf 138554572243056) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446953) (lf 8855446076609906966728) (lf 843863)) (node (lf 3422773267) (lf 66524279136281) (lf 136904298930389) (lf 3162419)) (node (lf 120409073885339) (lf 9298010295745849426076) (lf 123709890896033) (lf 3252619)) (node (lf 127005875364007) (lf 113813212455051) (lf 132507057873069) (lf 136351119769646))) (node (node (lf 11476787339) (lf 8855234388183685070992) (lf 133605092909203) (lf 136905574121656)) (node (lf 10182981059645284720658) (lf 136902151184537) (lf 121510733439179) (lf 3178821)) (node (lf 121508719763613) (lf 12953526433) (lf 6913024071) (lf 105562780467216)) (node (lf 15637815465) (lf 5436448781) (lf 1657386792527724592) (lf 119859250413626))) (node (node (lf 1171471) (lf 1089973376620322962) (lf 16443482325) (lf 1139544861982818492)) (node (lf 963870385950048390) (lf 12550824091) (lf 68725987057693) (lf 3473755)) (node (lf 35736342700049) (lf 113812943986823) (lf 132506789404873) (lf 131951596797976)) (node (lf 1053937981860438154) (lf 1504245711217672206) (lf 134706483716275) (lf 119860592590926)))) (node (node (node (node (lf 4764852231) (lf 128657893703776) (lf 4764852231) (lf 4764852231)) (lf 1360112928808026126) (lf 132505178595529) (lf 136905641074869)) (node (lf 97316511015049) (lf 12416639155) (lf 66526963769417) (lf 3309861)) (node (lf 7969822190145161576584) (lf 139100906021021) (lf 9298167940976811278492) (lf 3539307)) (node (lf 160532187676712) (lf 14564335817) (lf 129758144512170) (lf 1753174))) (node (node (lf 110511187435657) (lf 106114751783081) (lf 8855446076609906933904) (lf 2039929)) (node (lf 12013707411) (lf 66524816023577) (lf 123709622395033) (lf 3359035)) (node (lf 981870491076804746) (lf 1532087) (lf 123709823778976) (lf 3391869)) (node (lf 1035923583082487942) (lf 129207314800843) (lf 139104396091597) (lf 117659958689846))) (node (node (lf 13624500363) (lf 63225878470707) (lf 1089990970819895442) (lf 2072701)) (node (lf 117108525703317) (lf 9150449853405299277976) (lf 120960977617050) (lf 3211591)) (node (lf 8117288054694580748428) (lf 869298094524989600) (lf 128108608413863) (lf 128652524994576)) (node (lf 8560118009301034123400) (lf 13758980237) (lf 132507057660081) (lf 131953878499386))) (node (node (lf 43433863536647) (lf 3825639445) (lf 1761367) (lf 3293443)) (node (lf 84122774184073) (lf 35738222026797) (lf 123709890977949) (lf 3375457)) (node (lf 88521223381137) (lf 127008023109831) (lf 136905372803273) (lf 100066027552796)) (node (lf 7315267629) (lf 114363102445710) (lf 134156727894194) (lf 131955220676686)))) (node (node (node (node (lf 13355786375) (lf 128658296356966) (lf 13355786375) (lf 13355786375)) (lf 11745452199) (lf 132505178595473) (lf 1135043461982617780)) (node (lf 114910844559497) (lf 12416639127) (lf 136903762043093) (lf 3309863)) (node (lf 50031738724379) (lf 139101174472877) (lf 53332287299617) (lf 3408241)) (node (lf 12081004712) (lf 14564270217) (lf 1941613) (lf 1917034))) (node (node (lf 900812294652502150) (lf 132504104607917) (lf 12470512451469814947858) (lf 8121032793)) (node (lf 14161207443) (lf 101717107875993) (lf 9150562459341049888920) (lf 3522875)) (node (lf 1286173) (lf 1581121) (lf 194621209362531) (lf 3539325)) (node (lf 3825541129) (lf 1053962173398221003) (lf 1135039063399416012) (lf 128655075131446))) (node (node (lf 112709673787531) (lf 133603213615283) (lf 5973385237) (lf 1711436585126035516)) (node (lf 118207768879251) (lf 1414163272303001626) (lf 68725987057755) (lf 3359055)) (node (lf 8117414157133615890572) (lf 1745101) (lf 1044962122311188646) (lf 1245208)) (node (lf 129204361732267) (lf 15906611405) (lf 132506722107568) (lf 117660629778496))) (node (node (lf 96216999387271) (lf 12148170901) (lf 119311441748119) (lf 3514795)) (node (lf 101715094462601) (lf 68723570860077) (lf 121510733389981) (lf 3514795)) (node (lf 123705863938193) (lf 963883583378350214) (lf 1117020816129196200) (lf 119857237147676)) (node (lf 15906218155) (lf 62127843434573) (lf 68727597867123) (lf 128657222615126)))) (node (node (node (node (lf 11208417415) (lf 131957099724906) (lf 11208417415) (lf 11208417415)) (lf 35737416622097) (lf 132506252353737) (lf 991287)) (node (lf 7674638256168252850316) (lf 828762948696850582) (lf 123709622509721) (lf 3408175)) (node (lf 102814874558611) (lf 7084401006900703232156) (lf 1585320401323032608) (lf 3539313)) (node (lf 127005338443943) (lf 58829979639883) (lf 68726792233005) (lf 2064508))) (node (node (lf 10403029131) (lf 132503030800529) (lf 133605361361107) (lf 136905641238745)) (node (lf 7748434236364146507923) (lf 136902151184565) (lf 1558296054712647754) (lf 3473729)) (node (lf 103914386186389) (lf 1441187618913386528) (lf 16242262243) (lf 1179664)) (node (lf 11342766217) (lf 1053962173398212746) (lf 1135039063399170220) (lf 138550679928886))) (node (node (lf 112710479126669) (lf 133603213598867) (lf 14295916693) (lf 139104597410012)) (node (lf 118209782145171) (lf 12685107371) (lf 68725987057749) (lf 3539279)) (node (lf 53328528777241) (lf 56630151028807) (lf 62129454243913) (lf 119856968712216)) (node (lf 129204361715851) (lf 1695823) (lf 7852679219) (lf 128655746220096))) (node (node (lf 113811198697607) (lf 16443187381) (lf 972895731106496662) (lf 3490065)) (node (lf 119307280490633) (lf 68723839311901) (lf 139103322218701) (lf 3342691)) (node (lf 123708011454617) (lf 5973352521) (lf 1630362445917470794) (lf 131951865233436)) (node (lf 12684992653) (lf 53331750412305) (lf 139104933028083) (lf 138552827412566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e82415c44308f9 0x1d1a3d0c2230452 0x1d063d087410442 0xd623d0c3fd07c1) (w 0xe1c1f6482d871e 0x189c3fe482f87e2 0x20ce06d80089063 0x1aea41ac00701c5)) (q (w 0x124c3b348378e72 0x20241cc8251022 0x102c1f6483b808e 0x1b0e33c86c2907b) (w 0x124c3ab483f8682 0x14e42a948418f3a 0x211622380089087 0x1a72423c4a306b1))) (q (q (w 0x6400448498e72 0x1abe39c86ae9097 0x21363cc84050e7d 0x1a72427c25d0011) (w 0xebc265469d906e 0x214e0e0857890a3 0x20b242ac01907dd 0x21661f788578792)) (q (w 0xd6242dc7390e29 0xd6242ec40b0822 0xe9c1ac485f87ba 0x19fe37b867e90c3) (w 0x1c52431c5e50b19 0x8841a048659092 0x21a6178877e90cf 0x21ae20281690a41)))) (q (q (q (w 0x1fd2436c0db0909 0x206a437c61b0c3a 0x1ef2418c86f1062 0x1eba437c61d0c56) (w 0x1ff643787fd0c3e 0x1ed242cc85907e1 0x206a437c61b0c3e 0x206e43787bd0c52)) (q (w 0x1e24437c1d30415 0x97c00448718f0a 0x1a2c39486a690e7 0xcea353c18f04a2) (w 0x9fc30b487585e6 0xe1c1c7848490ef 0x21ee139826090f3 0x21f60fa81f70cc1))) (q (q (w 0x174243fc6af0d75 0x116442b48818b46 0x133c296852f1107 0x1294326488589a2) (w 0x22262ff85f0910f 0x1bc2445c2bd032d 0x14c2446c72f0e62 0xcb43c2488f8826)) (q (w 0x1e2c18c879e9123 0x225637b86f49127 0x226628f88978d82 0x1c6c36d489b867e) (w 0x227620f85308db7 0x1a8c36ec6f70db9 0x1cbc39886bc913f 0x22451c33f1143))))) (q (q (q (q (w 0x22452c121024a 0x22a608f88a78246 0x1bbc455c7390dc5 0x1ba433b86b4915b) (w 0x22be455872c8cef 0x63c34087130d19 0x147c3c940c7818e 0x1a3620683588d03)) (q (w 0x1a32458c36f07d1 0x13ec1ac468d89d6 0x74c3cb48b389fe 0x222e161888a916b) (w 0x22de27a83a309a1 0xcfa423c499108d 0x112400448b9912e 0x1a8245ec3b51177))) (q (q (w 0x1a8635f820d0cea 0x4c609980070261 0x1c7a099c40706b1 0x1eb245fc5c90cf2) (w 0x1eaa460c7f10c3e 0x1e3a3ebc7d70c56 0x23163c388c38c56 0xd62463c6790d49)) (q (w 0x1cc439748c989ea 0x232e25286488e5f 0x23363c5889b0f25 0x1ecc3ed82a51025) (w 0x23461618196919f 0x1f163e2861d0fa1 0x1e3c469c61d0f39 0x235e30f879c91ab)))) (q (q (q (w 0x19cc34848d98f0e 0x17fc3244673831e 0x83442486ee8d23 0x2376222848091b7) (w 0x1eae3d5861f0fc5 0x237e3d9861f1025 0x163a470c5ff0bdd 0x1a8419f48e38a72)) (q (w 0x239e39c86d691cb 0x1cc437248e98dde 0x23ae1b183ee8dcb 0x202476c5ff0c89) (w 0x23be1f783e90092 0x14bc1f483cb06b1 0xec426548f1880e 0x23d60d3855891e7))) (q (q (w 0x23de17982f10f05 0x23e63e582f10ef5 0x120247dc4f7029d 0x23fe24c88fd887a) (w 0x24060dd81c10bad 0x1fee31386210ff5 0x240e1c783950bad 0xfc41c783c90861)) (q (w 0x19d438c490587de 0x205426e8800920f 0x8042c849098ef2 0xf4c2df490b83ea) (w 0x1ce639c8706921b 0xb62487c37307dd 0xd02488c2f903a6 0x21942e24913843e)))))) (q (q (q (q (q (w 0x1040238098922b 0x246642d8706922f 0x174c48dc3d30b79 0x20dc383491d8bae) (w 0x20de21c847e8e0f 0x2248fc8a10679 0x248e03c892180ea 0xd62492c7390e59)) (q (w 0x72c1cd49278872 0x24ae35d833c9253 0x22496c1c3032d 0x8642ea492f80f2) (w 0x24ce1cb80349263 0x24d6105869d067d 0x1c5a49bc38706f5 0x841f749398e5e))) (q (q (w 0xfc449b83ec9277 0x24f6398869e926f 0xa943b446b18d62 0x21fc16c47698546) (w 0x1f440e987a690ff 0x24fe2cc87988f4f 0x224a0c40f06b1 0x19e435b49438166)) (q (w 0x1ade2cb86568cf3 0xfc24a2c6af0e59 0x1242ca4947875e 0x216c36b4949808e) (w 0x1c6433a86be8daf 0x197a38cc3410ceb 0x8ec0cb485b8b46 0x232627888c89297)))) (q (q (q (w 0x2454105494d8996 0x211c06b847e929f 0x254e38d870a92a3 0xa0432f49558d66) (w 0x74c2c149578cca 0x160c4aa82d892b3 0x256e398870892ab 0xfba4aec27504c1)) (q (w 0x159c2e8495f881e 0x2196432820a92c3 0x1b82384c93d0e11 0x1b52370c6c70e52) (w 0xd441d086c70e52 0x1a36274868c8743 0x134a363c4130a51 0x182c33146d5875e))) (q (q (w 0x1e9410f8750927b 0x258e10382210f4b 0x195a3d2c7410f49 0x12541ac49658b32) (w 0x259e243848106c6 0x25a624d83630909 0x171a4b5c44309a5 0x2454106496d8b32)) (q (w 0x25be1b783f0922b 0xd624b8c36306b1 0xbe43b9497389d6 0x25de230835892eb) (w 0x12124bcc36307d1 0x71c2bb48839106 0xd622bbc5d10baa 0x126c1ac497b88c6))))) (q (q (q (q (w 0x7e418f497d892a 0x26061b8848692ff 0xb3a4c1c4ad06b1 0x74c3e042cf8322) (w 0x261e22d8358930b 0x1914326827f0c29 0x262e27489729313 0x92612581910491)) (q (w 0x92e150855d0c99 0x15d24c6c2730595 0x263e32286490396 0x1a92099c40d0265) (w 0x1cb432b46a5917e 0xa0430b467b8cf6 0x5324c8c65b117f 0x14b24c9c059062a))) (q (q (w 0xd624cac48108b6 0xf442964997883e 0xe3c29649998a62 0x118c32f499b8a5e) (w 0x267e45c851c933b 0x143628683570a1d 0x1c72287c4050a41 0x110c24049a18dee)) (q (w 0x21b6423886c9347 0xfa24d2c4670bd9 0x128432249a7875e 0x72c32449a98ae6) (w 0xe2424049ab8c8a 0xf6404e49ad890e 0x38400449af87a2 0xf2c26749b181be)))) (q (q (q (w 0xb8c09649b389a6 0x106c29742e38172 0xe1c2ac49b58302 0x127424049b78722) (w 0x132c02683ba9373 0xbfc19e49bb899e 0x14b40bb842a937b 0x26fe1ab83550a52)) (q (w 0x1b8a4e0c3d70b79 0x11b233dc4bf0cf6 0x1462371c47b08f2 0x270e1fe83e311d2) (w 0xda4e2c5990afd 0x175a4e3c017071a 0x12a41ac49c98aca 0x129c4c149cb895e))) (q (q (w 0x265e20c89969307 0x175c2e881fd1381 0x1c2c38d86e6939b 0x1c2e1cf8585097e) (w 0x240c2e985b306b1 0x27c00880368e37 0xdbc24349cf8146 0x274e26b84c293a3)) (q (w 0x27561f7801b11dd 0x275e026804507d9 0x276626088ad0a39 0x171237ac9a10de9) (w 0x185a2b0c561044e 0xf824d0c1970b56 0x65a4edc52111d2 0xb140cb49dd8b4e))))))) (q (q (q (q (q (q (w 0x2786029805093bf 0x68c4f1c5690aa9 0x279e1fc852093cb 0xd424f4c1f703c5) (w 0x9c08346cb8d96 0x16fc0d289e293d7 0x228432b49e3832e 0xbcc0b5833d13db)) (q (w 0x16fc0fb859493df 0x27ce0f0887293e3 0x12024fac3b30011 0xfa24fbc47d0042) (w 0xb5a4fcc3ed003a 0x1bd428c49fb85f2 0xde423e49fd8b86 0x27e41bd49ff93ee))) (q (q (w 0xff42e34a0187d2 0x28164f981e29407 0x14a2503c49d131d 0xf4c2944a09893a) (w 0xae40cb4a0b87ae 0x15540de864c941b 0xa3c2f74a0f8ada 0x15b40d185549423)) (q (w 0x180c12985ee9427 0x285e1608196942b 0x28662e189390ca1 0x154c2aa802306ed) (w 0x28761b9855a9437 0x214e2a988530ab5 0x1912170c2e104c1 0x6c1f74a1f8aca)))) (q (q (q (w 0x288e2ff865e9443 0x28960e8839d0b21 0x15d2513c3a51401 0x17d432a4a298382) (w 0x180c12985f09457 0x28be15d84b4945b 0x132a364c6c906a1 0x9e430b4a318752)) (q (w 0x27fa519c5ed0be6 0x15c40cb4a35893a 0xf8c474851e946f 0xd4637083509473) (w 0x1ba2370c4ab0c91 0x4ac26946e98dee 0x28ee067846c8def 0xee251ec49513fd))) (q (q (w 0x28fe2c7858d009e 0x65a520c4fb0cbd 0x11842984a43846e 0x22cc32f4a458a5e) (w 0x29261b7847c948f 0xd02525c5650ba1 0xad43244a4d8546 0x1e9619b87a4856b)) (q (w 0x23fa4c8c4671321 0x13f44df48ff81ae 0x23c61a988f0937f 0x2527c3330f09) (w 0x19c4000466f8cde 0x19a633480008ce3 0x2335c66b0001 0x1a2c0c740018cda))))) (q (q (q (q (w 0x63e347818e8cdb 0x18b21c2c6d30709 0x1cc4343462d8e4a 0x1a2636286888d0f) (w 0x1a4a345c7290d99 0x1cac37d468f8e52 0x19a639586688d27 0x2335c7270cd5)) (q (w 0x1bb433740018e26 0x1b1637686c88cdf 0x1a6a34cc6b90d31 0x1ae4356469b8d72) (w 0x19c635c86708d5b 0x112a35cc1ab04c1 0x1b2605e800906ea 0x21ea366c11713f5))) (q (q (w 0xbc419e46d38526 0x1bee1eb85d48ddb 0x171a169c2d30b05 0x8f40cb47138cea) (w 0x1c9e1d584d08e4b 0x2802392c2370e49 0x16bc2bb47298746 0x1cc622d89a48e57)) (q (w 0x26962f7845d0be5 0xfa44fdc0490779 0x7f42de4a0187de 0x16ea528c5d10bae) (w 0x2904529c6630402 0x195c45784c29483 0x295617c84dd022e 0xcfa52bc601143d)))) (q (q (q (w 0xcfa52cc2f30cea 0x2f42254a5b93da 0x297e29a85f294bb 0x298629b86710dfd) (w 0x140420d81770a5d 0x1c4e389833e94c7 0x299612684330be1 0x297e126843314bd)) (q (w 0x296a533c5651399 0x17442eb85970432 0x6ac0044a5b8aca 0x15a40fc824294d3) (w 0x16bc2e885d50cca 0x110c1e484ca94d7 0x121a536c4eb1412 0x129c52b4a6f86ea))) (q (q (w 0x29ce397865494e3 0x130253ac6c30679 0xe7c33d48af915e 0xafc4ef467b8b32) (w 0x22be457865493bf 0x130253bc2f9022e 0x178632a86cd0bc2 0x228e17f88a30ca9)) (q (w 0x16fa53cc30f0cc5 0x1b143814a7b83ee 0x168436287108e07 0x12044fb89428b43) (w 0x29de26e8a768e23 0x170a188c311032d 0x251432a4a7d8b32 0x13742f185dd0d9a)))))) (q (q (q (q (q (w 0x29fe33c86cc8bbb 0x197a540c27b032d 0x1342529c60b14a6 0x1782541c39d0226) (w 0x17222f0c4dd022e 0x342542c3410cea 0x2a1e0ab8153015a 0x267a544c01d090d)) (q (w 0xd4421b4a8b82ca 0x10de1cf84be86a3 0x1462546c00f06c1 0x19c43684a8f912a) (w 0x141c1ac4671801e 0x10ec51d46d18a0a 0x11844ce4a3b8c0a 0x8fc11c8196933b))) (q (q (w 0x2a4e2cc86509523 0x12fc1ad843308f9 0x2dc2274a958f42 0x154a54bc48508fa) (w 0x154a54cc3690ace 0x14e454c4a9b86d2 0xe2c1c385d0953b 0x17541c885d2953f)) (q (w 0xf8c54683e09543 0x2a8e29c858c951b 0x1562552c43b0bd9 0x18145524aa78346) (w 0x2aa606e8484954b 0x65a555c6070bdd 0xc6c0cb4aad8376 0x2ac606d8486955f)))) (q (q (q (w 0x29ba559c3cf0135 0x9041a74a6f81c2 0x1c163398704956b 0x147255bc36908f9) (w 0x2aee32a8ab9911a 0xcf455ec8970a39 0x26b414e8558957f 0x28ca560c3690ace)) (q (w 0x4944b54ac38e62 0x73e01681ce958b 0x2b1e2ad838b0aa9 0x28fa545c2f11515) (w 0x2b2629c8aa30796 0x11f2565c3750909 0xe544404a9f953e 0x168c54f8acd871e))) (q (q (w 0x2b3e06480be953f 0x112a568c9970a5d 0x14b2569c3b9000e 0x2a5a56acad1092a) (w 0x2a5a56bc355070e 0x294256cc35506d2 0x65a56dc3530ace 0x13cc1ac4add861a)) (q (w 0xf5c53d4adf89ee 0x191a53dc58d0b2a 0xcf432a82a10bea 0x1be437886c30e5e) (w 0x159452d83f30a3e 0x2b861b5848494b7 0x195a381c7030ac5 0x139c17c851f111a))))) (q (q (q (q (w 0x2b8e01181ac911b 0x154a572c5af0cbd 0x1212571c55515c6 0x2b8a573c3690942) (w 0x1554507864d052a 0x2ba62d2858c852b 0xd62575c56f06b1 0x154a576c4a1092e)) (q (w 0x15ac54d4aef8ad6 0x2bc60708aca9537 0x2bce25984ab06b1 0x287c57ac4671311) (w 0xf444164af78aca 0x16942e8482d88c2 0x16ac485866495f3 0x2bf62d4835895f7))) (q (q (w 0xcf257fc2c70c99 0x4842674b0185e6 0x2c16179833e9607 0x7c0de82990359) (w 0x191a583c4850aae 0x1932584c60d0566 0x198a585c369160e 0x2622586c60d0612)) (q (w 0x154a587c3550722 0xacc3244b118aba 0x2c5650781969627 0x2c5e2d5831d0cc9) (w 0x15b458cc2b90c99 0x174c0e1864c9637 0x43a58ec5a30ae2 0x18340cb4b1f805a)))) (q (q (q (w 0x296652c85c89643 0x2c8e2ba81930c29 0x2c9618d831d032d 0x175a593c2f3133d) (w 0x265c57c4b2987e6 0x2c4e3018b1295f3 0x1952595c9ab032d 0x283c571491f923e)) (q (w 0x2cbe22485f2965b 0x27f61fe859913f9 0x296a598c2390bb1 0x8043314b3385e6) (w 0x239c4558a94966b 0xf5c1e684ca952b 0x2ce627a8a22966f 0x1c32188c3150621))) (q (q (w 0x2cdc5764b3b912a 0xf441ac4b3d8886 0x2d0615d8648967f 0x17c25a1c3fd14f9) (w 0x2ce25a2c60304ae 0x26259ccaed167a 0xc3c2854b3d80ba 0x2d1e2ff8a230cc2)) (q (w 0x288a5a4c5b10cc1 0x17ba5a5c3590b5e 0x2a6a52ec5ed14ba 0xc0714a9b8a72) (w 0x178617c85e0969b 0xd625a7c1c70ae9 0xdbc2a94b518b4a 0x2d5622c885096a7)))))))) (q (q (q (q (q (q (q (w 0x12125abc3a506b1 0x263a42ac37110aa 0xd625acc3550c16 0x16ac3304b5b8c16) (w 0x294e529835896bb 0x13425afc6f50b8d 0xd8c54b4b6195be 0x11c1f64b6386aa)) (q (w 0x2d9e1d9859516cb 0x2ba25aac46116a9 0x32c05f4ae9874a 0xc5c18981968197) (w 0x2dae1aa850a96d3 0x89611282270ce5 0xfb2113c2690d4d 0x11041ac4269873a))) (q (q (w 0x1b1439085fc96db 0x2dbe1e589768e43 0xfa25b8c0b9099d 0x37c2404b738716) (w 0x18042f64b75888e 0x20f25bcc43b16ef 0xf342e8483d874a 0x10242b288b116f7)) (q (w 0x2dfe1d283e896fb 0x29424a0c4091281 0x2e061ac840f0ade 0x289a4bcc40f12f1) (w 0x26741ac4a2786a6 0x1be25c1c5a3159a 0x70c2eb483f907e 0x22c44fd83ee970b)))) (q (q (q (w 0x2dec52849fb86de 0x261e1e5898696f7 0x2d4a5c3c6f50a41 0x6ac50e4b898aca) (w 0x2c0e2248b02943b 0x2e2e0d583730ab1 0x29225c6c459089d 0x2e3e1b78485016e)) (q (w 0x2e4605d80b313a1 0x19325c9c5b1032d 0x2bba5cac56d0592 0xf4c1ac4aef86ca) (w 0x15b415c8646972f 0x2e6e37a85c89733 0x11f25cec4050a1e 0x27525cfc363088e))) (q (q (w 0x19dc16c4ba18122 0x2e961b1847c9747 0x2b345004ba78886 0x1922566c3530712) (w 0xf5c3304ba98c1a 0x18fc1ac8b691757 0x2eb623083950ae2 0x199433185af16b5)) (q (w 0x2d6e2b7857116d2 0x19125d7c46706b1 0x2ece32f8bb1905a 0x14c429784ad1165) (w 0x2ede36e870c976b 0x2ee61ac83d70ba1 0x260a5ddc5b113bd 0xb143264bbd880e))))) (q (q (q (q (w 0x197c31f85d0977f 0x2eb45ad4bc18b5e 0x2eb6231861496b7 0x143e2028b5f0a1d) (w 0x2d7e1ca81c70af1 0x1302032c3cf00c9 0x14e44294bc3822e 0x7c05b8008978b)) (q (w 0x2f261b88484978f 0x31a593c4d7164d 0x3b422b826f014a 0x4e426081b303da) (w 0x22ac19e833f0276 0x1be437786c30d12 0x127c24240c785e2 0xbfc273899e83db))) (q (q (w 0x2f2e15787bc88af 0x2f3626b88991609 0xef25e7c5390b29 0x195a5e8c3f10816) (w 0x116442c4bd385f2 0x2f564c08371090a 0x25b24f6c9ed1609 0xabc55f4bd78cea)) (q (w 0x21fc5824bd98926 0x13f41ac4bdb85e6 0x13645454bdd8a02 0xbb4154833c97bf) (w 0x86c10e818e97c3 0x2c4629a8b10831f 0x2f8e23184590bd9 0x2f960b6821f1799)))) (q (q (q (w 0xfc25f3c53917c5 0x11642254be980fa 0x2fb613a866297d7 0x132a4b9c46112e5) (w 0x260a5f7c4d10176 0xef25f8c4a715f2 0x10542974bf38792 0x27c0e289c697eb)) (q (w 0x2b40ab4bf78136 0xe644e740ad82a6 0x27c25fcc0a3039a 0xd624f8caa30a72) (w 0x180c2f74bfb872a 0x18f43284bfd84ae 0x2ffe0fc85d48c7b 0x22dc600c36506b1))) (q (q (w 0x233c25287609807 0xcc43c248cf8546 0x301e1978786980b 0x2592604c1630ed9) (w 0x302e17c8911128a 0x30361b8807907dd 0x1332607c8c9099d 0xfa41f8882d008a)) (q (w 0x2bd43224c118762 0x2624591898e95eb 0x1f403f80089313 0x304e1e98b669647) (w 0x12124a1c9430901 0x83260ac47d178e 0x74c43246a58d4a 0x1184267486592da)))))) (q (q (q (q (q (w 0x21fc19f4c1786b2 0x134422d8b3e90ff 0x9e41304b3f89a6 0xfba60cc5f30bda) (w 0x220c1f74bf397e6 0x12041c483789107 0x110c2f94c1b890e 0x17b413c85f2983b)) (q (w 0x9842f94c1f8886 0x305a610c443183e 0x2f5c5824c179366 0x7040d64bd78452) (w 0x1d7a611c5530ab6 0x233c3d94c2582d6 0x260422c8484919f 0xf5c2df4c2786e2))) (q (q (w 0x1ac635882d49853 0x27a62ca89e90b19 0x1562384c7090b05 0x26b460b4c2b872a) (w 0xdbc2ad49ad8902 0xfb41c38b3e985b 0xda41ac4c2f87e2 0x30ce1b78c229863)) (q (w 0x198c33083d70a15 0x30de49c85c8986b 0x2742526c2211499 0x220e1b7896f1106) (w 0x156261cc69d0411 0xe2c2424c3b86de 0xd2c1654c3d872a 0xd2e32489ab04f6)))) (q (q (q (w 0x156a61fc04703d1 0x305a620c01b003a 0x305e243848106d2 0x2c12621c3690909) (w 0x116c2684c45843e 0x1132623c6f7089a 0xd9c4af444d88b6 0xd6421f8c0e86cf)) (q (w 0x31262b2855492bf 0x312e29884fd0265 0x2d42626c3651165 0x8140cb4b519206) (w 0x31461c4837a989f 0x30608a80c10271 0x65a08ac56f0ba1 0x9cc172858f0b56))) (q (q (w 0x314e32489ab10f6 0x198c2638aed14b9 0x17bc17282dd0b2a 0x191a62ac5ff0bda) (w 0x31545fdc87b17f6 0x17bc2f680bd18a6 0xb842c94c538bfe 0x197c33083cb04ea)) (q (w 0xc3433042e18b52 0x21ec13981970b56 0x314a2c9c6491356 0x2f4170859317c6) (w 0xb862ff85ef0bda 0x6440e185d70b7d 0x215c1ca86470596 0x163c2ca8af306b2))))) (q (q (q (q (w 0x2fec1728bfd0652 0x17bc2f680bd05c2 0xf342ca459397c6 0x29643cf4bfb8b1e) (w 0x314e39f84010452 0x1d243f9822917b5 0x1e643c487d718a6 0x14bc0898c5382b2)) (q (w 0x271c25a84d1013a 0x6a42ad83750d92 0x240f189f91882 0x9840ca819303a2) (w 0xdda62ac0bd05ca 0x77c5b38c2308ea 0x314c0834b678006 0x9dc43d81d118aa))) (q (q (w 0x2744fc83750042 0x44c6208211002e 0x6a42ad86c909a2 0x9840ca81e30012) (w 0x78c19680bd05ca 0xf6c2d2857516ce 0xd4c1eb83d3079a 0xb9413081950326)) (q (w 0x9de2ae80bd17f6 0x85c2ea855b0ae9 0x29740f184750422 0x16341d483ad0792) (w 0x64c0ca864704ee 0x2fec172826110f6 0x2f4170859306a6 0x85e5f185ef0bda)))) (q (q (q (w 0x1cfa13bc221129d 0x164e3c683db80d6 0x1722364c2210f15 0x17c051494f8802) (w 0x1e4426b879e96cf 0x3156273851c98a7 0x308a62bc5a70b1d 0x31661dc800306ee)) (q (w 0x170c38cc2210e31 0xfcc2ae87990fae 0x241b98c4107de 0x5408481590766) (w 0x241b9855b178e 0x1e141658c590766 0x10fc22f83310652 0xa844c7835916f2))) (q (q (w 0x165c2ca8bfb18ae 0x65c43d81db0b1e 0x19144d5864904e6 0x17bc2f680bd042e) (w 0x2de631487948faf 0x1f5c2b58c598f0e 0xf8a10bc2170c8a 0x8843ea47d787fa)) (q (w 0x316e2e185c507fa 0x1e2c62ec1650ed9 0x16fc1ab8a5c98bf 0x12c53d858d09a2) (w 0x116c2274c61809e 0x1b5c1f14c638992 0xffc1cf8a388daf 0x31961b980249473))))))) (q (q (q (q (q (q (w 0x112a633c5390ab5 0xac0844c6988b6 0x2cd659a865e98d7 0x1fba636c5ab0b1d) (w 0x1e0a637c3ff080a 0x1d52638c4d709b2 0x175a639c7810926 0x239c1f14c75932e)) (q (w 0x19cc37f853698ef 0xf861cf83e098f3 0xeea63dc4471835 0x65a1ddc4d31366) (w 0x139c4054c7d857e 0x1442638cc710eee 0x198263fc52d1332 0x1a3c3804c818bfe))) (q (q (w 0x1c0639786b68d1f 0x14422ddc3d70b75 0x2422641c35306aa 0x320c4cd490998e2) (w 0x19842dd866298e3 0x12044fb80e28b77 0x1d5c258852c990b 0x321e0b681670f26)) (q (w 0x188c644ca230f35 0xd62645c78f11aa 0x109a646c41b0842 0x323e1e983910b96) (w 0x142a648c1f7032d 0x1b441e888b31192 0xe545144c9388ce 0x134264ac6470c92)))) (q (q (q (w 0x32661da8c97824a 0x17240ac83f30a61 0x1ccc3618907067e 0x1e2c11086550e6e) (w 0x326e199832b0f0a 0x10b62168353085d 0x1e1a214c3570851 0x2354315842f8576)) (q (w 0xff428f4c9d8f1e 0x1e6c640879c993f 0x65a650c6210c36 0x179c29e4ca3847e) (w 0x329e0178108994b 0x265c56d4ca982f6 0x16c45564adb86aa 0xd3a556c5d10bae))) (q (q (w 0x2a82655c1bd0376 0x32ac0cb85b1046e 0x5b43b6878b1126 0x32ae327815902c6) (w 0x1e6a656c61d0f1d 0x1e742ff8caf8c46 0x19b2658c78f195a 0x2c1b0826d0d16)) (q (w 0xf941a0833f036e 0x19fc36e86bb0116 0x164c10686a31092 0x11bc1f989410f1a) (w 0xdf42b38cb1155a 0x150439f819906aa 0x7e42b785d88017 0x1e5430d8ca10f3a))))) (q (q (q (q (w 0x2eca045c5b112c2 0x18843ce879b0bfe 0x2c3c541b78c36 0x7e411b87850cc2) (w 0x2a846558219045a 0x1cfc0db87950ab2 0x22c1c883870846 0x2e2d881eb032a)) (q (w 0x6de3308c930cc9 0x29414485e30d4d 0x4e416b81b304de 0x1a2433c89d9067a) (w 0x233437c80c70d86 0x59426c81170a3e 0xd62052c78b0f26 0x110c30284cb0792))) (q (q (w 0x9be2b285d2818f 0x1864310879d0f2a 0x296052879086c3 0x322c30280c7132e) (w 0x6dc17583f30cb6 0x291c46480a4818f 0xd843cd80c70cbe 0x7e418b87890eda)) (q (w 0x6dc175830d063a 0x2962d881eb07e6 0x294063c5b117fd 0x1e342c98a3883d7) (w 0x164445881610f2e 0x235439f87850f16 0x2a44116823703e6 0x1db41e585d51496)))) (q (q (q (w 0x1e541ac87930f22 0x119c45988c90da2 0x19843328ca109aa 0x16c40ca80a503d6) (w 0x2c4cb8792814b 0x2e05283550116 0x1982045c04d0259 0x1e6a052c60d0612)) (q (w 0x14ec5fe81eb8c42 0x142c2308a1f0f2a 0xd8609b85150976 0x1db41b088b30f25) (w 0x15bc46486d10f22 0x2c341eb860d0bae 0x2ec21b0c0a50b46 0x20fc28e44bb8b96))) (q (q (w 0xafc3ab878b02d6 0x191c2448af30542 0x196e26a860d0c8a 0x1e4c45984ad0c89) (w 0xd8410c85cd0cb6 0x2c3405283d70976 0x70c2ec40a58c1a 0x19640e185d286c3)) (q (w 0x12ee2b889ab0c9a 0x20b42e6c5711709 0x191c32c85d08cdb 0x15c425d882d0cda) (w 0x19b64cb85288977 0x1b0444a8b290a41 0x1e2c3ab816b067a 0xb1416481c305d6)))))) (q (q (q (q (q (w 0x15c432386630542 0x189460342c98912 0x12ec16485ff0f36 0x260c20c8bc08593) (w 0xb2625d82c90f26 0x1e6c20cc6250f0d 0x19342ff82b90cff 0x15c416489ab0573)) (q (w 0xae2052c0a5032e 0x191215cc9ab0ae2 0x22cc33142c98c1a 0xdfc24583508d17) (w 0x147412783c7018a 0x30409d81390a3e 0x1a1c44a82d71786 0x1af436086af1156))) (q (q (w 0xbc408b833d0d76 0x232436887910eda 0x1e4c0b5866309aa 0x1e2c3ab87870d16) (w 0x9ec15f82c10566 0x19242b7860d0542 0xae40cb860d0592 0x2b92060c0a50f12)) (q (w 0x1e3a09dc9831166 0x16bc576824f8c4e 0x15943ca863f0cbe 0xb262f6879a8573) (w 0xc4c3c5893117bd 0x1db41ac85af0cc2 0x1b4441684610f22 0x4ec3c982b91192)))) (q (q (q (w 0x15c42b7863f032e 0x30424480a50f12 0x175c10c865a814b 0x20b42d789830f26) (w 0x65a09dc82d0ba2 0x294060813b0976 0xae65c286468277 0x2bb41e3c7fb0f29)) (q (w 0x14fc5e08aad0aaa 0xae644082b90bfe 0x1e4c0b688b90a41 0x6dc4ce82eb132e) (w 0x1e2c1c783f30912 0x2a4411e85cf0e7e 0x191a25dc2b90432 0x1be4361833d0542))) (q (q (w 0x191a2e7c16b0a42 0x173c3c5865b858a 0x1e4c305866305d6 0x2bcc4c183590eae) (w 0x122425d85d30b5e 0x65c15c838f07e6 0x30609d80a50182 0x1834331827b0c8d)) (q (w 0x296052813b0182 0x130a060c39f0f21 0x108c1ac413b873e 0x12ee2b287948573) (w 0x113c54b800506f1 0xc6e18d86628b9f 0x1924330caed17d5 0x85c2f780bd051e))))) (q (q (q (q (w 0x85a2c3c587079a 0x197a343c5391422 0xe542bc44f589ea 0x1a9e32181cb0d17) (w 0x1aac0ce818b04a1 0x34053866f0d2e 0x82410582d505b2 0xcec35d88490d5e)) (q (w 0xec16c466f83a6 0x1a5e42486af0416 0x74c19d866f0d76 0x1a5e0e986968cdf) (w 0x93a355c1d30b01 0x1e5464a829f08ee 0x190c2f785f10a72 0x14e44c746438c7e))) (q (q (w 0x26bc39f47fb8bde 0x225428e816d008e 0x164439a879303c6 0x13541e586551936) (w 0xcac3c582f30666 0x1cfa41fc32f0f12 0x29640ac8917190e 0x78c02083dd07e6)) (q (w 0x15d40c881cd038e 0xcbc3c48aa30b22 0x1e2c19987850442 0x24c62ae87990656) (w 0x135c1fe8c370ca9 0x1e343c885290f26 0x24c41d283a90792 0x1e6419987850442)))) (q (q (q (w 0xcac3c582f30aba 0x2c12498c32f0f12 0x71c2e4883f0a2e 0x1b0c4838191039a) (w 0x1cdc39987930aea 0xf2c32a8c9b1546 0xd64179893109aa 0x17d42ff86010f3e)) (q (w 0x1e242ae86430ff6 0xccc3c28221065e 0x145e3cc832b0f16 0x190e1ca83891085) (w 0x67c130800713d1 0x27cc0cb87fb8346 0x14e42f685f30c06 0x17a46308008907f))) (q (q (w 0x18ac3c34a11817a 0x180c0cb81a31473 0x2fec41f8a110bde 0x16a42d6878f0a72) (w 0x2f9c1ac83a51546 0x17b450885ee948f 0x18fc52385549423 0xe9455185a91422)) (q (w 0x14e45f3835915d2 0x28461b2837306de 0x291e29c86031629 0xecc55185391825) (w 0x94c5098196955b 0xecc55689f105c2 0x17bc50f80bd0012 0xdcc29c8a11148e))))))))) (q (q (q (q (q (q (q (q (w 0x241d28b6c9423 0x28440fb81dd1546 0x22508c36506e6 0x2fec1d983590882) (w 0xdcc29c8a110b2a 0x15b42aa4a1186ca 0x2a8c2d6883f032e 0x180c1ac8bfb074a)) (q (w 0x14e450885ed0c02 0x15522d6c36506e6 0x27cc0cb85690ff6 0x2a8c2ca89f103ee) (w 0x5543b647fb8a72 0x16fc52a82030402 0x2352508c79f0b2e 0x23622d6c36f0b5a))) (q (q (w 0xdd446a4a4784ba 0x291e0278a470012 0x2ab61bb80050895 0x2ab2586c3751089) (w 0x28fa556c3590752 0x2ab41a9836d1176 0x291c2f989a5161a 0x16b429c858b009e)) (q (w 0x28fe1da80089177 0x83245ec8bd15a5 0xf6c3a083e7113e 0x10c130809d0652) (w 0x291e1ce80071292 0x291c1dc8b710011 0x6ec0d1819f0f0a 0x16ac32c8799032e)))) (q (q (q (w 0x17cc51982790b46 0x2b1c0cc88bd0bda 0xe1c1b4836d071a 0x16b43c6835b06aa) (w 0x14e445d8bfb0b1e 0x2d460b8376948f 0x15e2569c0050172 0x278c50d819118ae)) (q (w 0x1814569800906ea 0xed421f85ed0c12 0xd644d2858f0b5a 0x14e445d8bfb148e) (w 0xcc412d8ae293c7 0x315c2bc8a110f12 0x2694398858f032e 0x2b4e29c8bfb06b2))) (q (q (w 0x15a42aa81a311b1 0x11ac56981910b7e 0x10ec55285ed0c12 0xee4001804d06ee) (w 0x291c1ac89e30f22 0xe7445d858f17f6 0x1fea1dcc5ad0a72 0x10ec55285ed0c12)) (q (w 0x1fee29c8357134a 0xff411081651199 0x1e4c484878b05f2 0x554505832b0eda) (w 0x94c2f782810506 0x1e140c9857915c6 0x22ee3cc879f07ae 0xcac1ed82770f15))))) (q (q (q (q (w 0x15740e381cd013a 0x17bc13081a30aaa 0x11d445d8617032e 0xf4c2d487991466) (w 0x1e243fd83590b4a 0x78402083770f0a 0x1c4a481df0096 0x165c2d6878d0006)) (q (w 0x16540e88aa303ee 0x28ca45dc5390772 0xdd458687fb15fa 0x1fee1dc8aa30a72) (w 0x1fea45dc8bb11aa 0x22ec46a896b0096 0xee629c83b90b2a 0x8242c982190139))) (q (q (w 0x175c3cc47fb841e 0x1cfc1ed83e50802 0xda446a43db813a 0x7dc58a43b98772) (w 0xdb445e8aa30b2a 0x16b429c83530712 0x22ee1dc86030c02 0x2fec551856d1921)) (q (w 0x22ec1ac8aad1436 0x18042d68539161a 0x20fa45dc3b90c06 0x65c2b685550046) (w 0xee429c8aa303ee 0x8c0cf8a04907f 0x14e40cb856d0aaa 0x8c427419f8772)))) (q (q (q (w 0x1b7a427c55515c6 0x5543d0876d14fe 0x282405c80af0f26 0x1e341ad83770012) (w 0x24c413048cd849a 0x213c31f88cd000a 0x7d40ed81d70f12 0x292c3cc819f0322)) (q (w 0xf2c1e683cf0f22 0x20fc1ce83a90792 0x17d42d6835917f6 0x17cc1dc86030c02) (w 0x97451c419f8a72 0xda41b6878f0012 0x14e445d85f3033e 0x94c10b419f8f3e))) (q (q (w 0x213e29c883f8bde 0x19244f48be71559 0x2f4130828f0666 0x22ee29c85ed0bde) (w 0x213c45d825b042d 0x2c3405e800906da 0x14e40cf85ed0bde 0x238a0cfc3b90b5a)) (q (w 0x284c0cb85ab10fa 0x17fc17085ef04a6 0x161c2f6436d8a72 0x7742c78595076a) (w 0x14e41dc836d033e 0x2b1c148864c8b0f 0x18041ac83890ad6 0x65c0ee8bfb0b0e)))))) (q (q (q (q (q (w 0xdb40cf82531426 0x2cb2148c5390772 0xd641c4856b0662 0x180c13089f317f6) (w 0x1c00185390c02 0xa441dc836d033e 0xee429c8291042e 0xf6c44f87fa8523)) (q (w 0x24343c281bb037e 0x7dc0ef8041032e 0x1060cc878d03a2 0x2fec1ac83691179) (w 0x67c00185ad0b2a 0x26942f983b906da 0x1021edc5390522 0x2a8c4a485ad06b6))) (q (q (w 0x65c2b68555009e 0xdb40cf83db03ba 0xee414885ef0c06 0x240c50740418a72) (w 0x6ec02085a506b2 0x2a8c0cb856d0aaa 0x180c1ed804f03ba 0x67c14885ef134a)) (q (w 0x10629c83b906da 0x67e2d2856706b1 0x67c2bc835313e1 0x269430182918c0e) (w 0x308c0cb82530bde 0x13c0ef81dd1546 0x14e42ad81c10006 0x221dcc0411086)))) (q (q (q (w 0x17bc0f180bd0352 0xf6e3018bfd0bda 0x95c00481a903c5 0x6a62f685ef017a) (w 0xf6c0d486090521 0x7040fb858b032e 0x10442185390ab6 0xcbc0f141a98772)) (q (w 0x6541ed88d9034e 0xee402085390ab6 0x159428b8c228523 0x112c30b80050ad6) (w 0x75c0d4845d0bd2 0x210c0e08291032e 0xf6e29c80410ab6 0x2f428bc6b90011))) (q (q (w 0xea460a83da8b0f 0x185c2b5863f06b2 0xee42c385ef134a 0x193c0ed81a91546) (w 0x156c0e08291032e 0x6a602088430a72 0x145c002825d1845 0x135433243db8ab6)) (q (w 0x17fc22388d48a2f 0x17cc2f781a90f3e 0x76c1dc81d707b6 0x156c0e08291032e) (w 0x161e02088430a72 0x161c00481ab11b1 0x17cc0d4879f0bfe 0x75c0ed83db0bde))))) (q (q (q (q (w 0x7041dc8291032e 0x10442185390ab6 0x75e12988d88353 0x16ac0cb86070bde) (w 0x210c2ad81c106da 0x14e40d4858f0082 0x69c19882608523 0x88c48a41a7832a)) (q (w 0xecc04e873f0b26 0x210c2ae83db1292 0x1654020855b0332 0x14e40d4858f0b2e) (w 0x96c46c436d8f0a 0x185c2f781a706da 0x15e41aa83910732 0x104421855b0382))) (q (q (w 0x80c0fe81950f32 0x163c1488bfb0b7e 0x85a1b6c5390352 0x210c2b583590c02) (w 0x14e40d48bfb0082 0xf6c0268a108773 0x1e441dc825b0f12 0x17b40d3843f08be)) (q (w 0xd643008731134a 0x16fc0ca836d0ad6 0x163c020855b1086 0x6a42ca839d17f6) (w 0x26920d3c2910a72 0x315c0cf819703ae 0x156c0e081a70aca 0x6a42c780411086)))) (q (q (q (w 0x9644d241a78a72 0x70462b819f032e 0x163c02088430ab6 0x67e0d385390352) (w 0x75e1aa86011789 0x28cc12dc56b06b1 0x17b40cb85ab03ae 0x156c0e080bd04b2)) (q (w 0x2fec2c780411086 0x67c0d385390352 0x65430385be834f 0x26941ac856b1342) (w 0x2fec0cf81a70bde 0x156c0e081a90b1e 0x10629c80411086 0x12120cfc04d0269))) (q (q (w 0x1ec1f641a7853a 0x65419241a9882a 0xc7433341c18646 0x2f413241d78da2) (w 0x10aa148c2790bd2 0x27fa14ec35506ae 0x2f0a191c47d0716 0xd2192c4330dd2)) (q (w 0x272c44e436d8726 0x28943cb43b986a6 0xffc438820b07c6 0x1e1439f878d0b26) (w 0x236431484ba87b7 0x10942c9445f8f0e 0x1043cd44bb8826 0x18642c5c7950b0f))))))) (q (q (q (q (q (q (w 0x118c5a8458f8c36 0x16b6326891d0c8e 0x18261a983bd105d 0x193235cc5711239) (w 0x1c0a374c47d0716 0xcbc3c447038362 0x213e1c680348ff7 0x22ee39f816d0f25)) (q (w 0x4ca442c4ef1109 0x14c245ec52f092a 0x33408848cd92fa 0x198c1e9897a91c7) (w 0x24261c7882d036e 0x226e17881651135 0x318a486c49b12e5 0x10c03249158176))) (q (q (w 0x24c6195878680cb 0x28ea4b9c8bb0f15 0xe3c56b497b8932 0x278e1c78acc9343) (w 0x1ba2467c337119d 0xd5c47846e98942 0x115e0b2845691e3 0x1ca235cc1910d71)) (q (w 0xc042472986a6 0x14144bd40838106 0x25ee2508b62810b 0x2f622eec2f90bb9) (w 0x185c2f749f382d6 0x645444a05934a 0xc002812c9423 0x289631387ca825b)))) (q (q (q (w 0x1472519c2ff123d 0xe7c52a4a39912a 0x291e1bc84849477 0x29fe378872f12c9) (w 0x1cfa2c0c5990b01 0x14ba544c7930302 0x23243934aad96de 0x10ac294472792be)) (q (w 0x257e1aa835708b6 0x191a382c7050ac5 0x10043f44acd8502 0xecc49b4ad38e96) (w 0xe7c2c249378006 0x2bf62d8866495af 0x11f2586c50112f9 0x18c10244c7898e))) (q (q (w 0x117430a40638b6e 0x262623389888c2b 0x2c562ba839116e5 0x27da594c4430bd9) (w 0x29fc64f4b2d8886 0x1e544b7878e94ff 0x2d8e614859096a3 0x25b2515ca2b0c91)) (q (w 0x25da49cc9651272 0x25de24084870712 0x15625b6c55d129d 0xe3c3264b7186ea) (w 0x12743c94b738722 0x127425880e4970b 0x2ece1848adc9763 0x1cfa5e0c0dd0ead))))) (q (q (q (q (w 0x1043cb4bc58446 0x19325ffc79b17b3 0x196c63e4bad975a 0xacc506465b8c8e) (w 0x12c027896a941b 0x305e16586489827 0x30a632689090bad 0xd642d781b70ba9)) (q (w 0x2d6c3244c378c16 0x2d6e614856f186e 0x2d6e5ad82370149 0x1c260e9870910dd) (w 0x292614c56515c5 0x191a5adcb5b062e 0x74c4aa4c378bfe 0x1fa41cf880092ab))) (q (q (w 0x2eee5dd8b5a98af 0x2d22630c9df16b5 0x8dc5ad85d30c82 0x2d265dd8c61062e) (w 0x58e0b1815f0e75 0xf8a5adc1170ed9 0x26b25ddc20b113e 0xe5441549ad8886)) (q (w 0xe3c4154c618716 0xec41914c63870e 0x17c42a580b50012 0x119c3988b2d1056) (w 0x25ac630835916de 0x110c26789b3135a 0x321e12b8aaa98fb 0xcfa0edc1db18d9)))) (q (q (q (w 0x6c42b14c6d8442 0x15b45df45638a8a 0xb0415980e2977f 0x1842645c0070006) (w 0x17c284461188c6 0x1c8a649c151029a 0x9ac12885fd0d5a 0x258c3a087e08bfb)) (q (w 0x1c8e0e182448d5b 0x12023a0c5990d55 0x6541674963816a 0x2e8e5d184c2859f) (w 0x186c17682ab0cdd 0x27a176c6190c3e 0x54a64dc20303fa 0x137c3654ca189aa))) (q (q (w 0x123c4f34cab89c6 0x1ac6358820893cf 0x17de2fb85fb18f1 0x67263cc1b90e09) (w 0x32c6104820b001a 0x100c2e183830a41 0x170e31e85188807 0x138c26f83fd0741)) (q (w 0x25944b6840309ae 0x1b043978907112a 0x166419f86bd0d7e 0x100e03c890e8743) (w 0x2b8a26fc4d70a3d 0x18ec51c463d8376 0x28e632a891f0e6a 0x28e431a8633157d)))))) (q (q (q (q (q (w 0xb6454185849473 0x191a541c6af0e72 0x12c43244abf8aca 0x32ce1d2859095c7) (w 0xea42c84cb58b4a 0x10542984cb78b4a 0x32ee0ac891e9973 0x112a4a7c229129d)) (q (w 0x130a65ec5f3134a 0x22ba261c6570afa 0x265a2bec4330bea 0xc5446848af94e2) (w 0x180c15f864891a3 0x137e20284de997f 0x272a660cc8d0a61 0x2a844644cc3880e))) (q (q (w 0x331609985289543 0x14b263ac56f18e9 0x55a663cad1094e 0x12a4646446588ca) (w 0x198a664c52d0a5e 0xa3416a4ccb8bfe 0x118c38d428d8412 0x2124357828c88c7)) (q (w 0xa2414586b0851b 0xbcc14686bb10ea 0x240c1eb83588517 0x13ac4c1428d8baa) (w 0x123e24785188d63 0x14c238dc9831139 0x13f428081331306 0x14c4280898290eb)))) (q (q (q (w 0x182c4a04ccd8a5e 0x334629c82e0999f 0x198a669c0bd04c1 0x11841464cd58c0a) (w 0x25240258c2e851b 0x7f42c849498b2a 0xe842c14cd783e6 0x1ce40e985990d2e)) (q (w 0xbcc110833f0d76 0x175c2d98aea8743 0x107415c45b38baa 0xb5234bc5b30573) (w 0x9ac2d08aeb83a6 0xf1422a8721031a 0x1abc39786570caa 0x2c9c35d86bd06fe))) (q (q (w 0x135c179833f179a 0xb54053822686ff 0x17404f422785b2 0x115606a8008878b) (w 0x1a4461b8395169d 0x332c1ca86d0969f 0x192266cc691186e 0x2c243068575072a)) (q (w 0x3376017810c99b7 0x1c266fc2531555 0x1932038c66b0cfa 0x19f615d856b0966) (w 0x25624adc95b0b09 0x260c2964959873e 0x338e21088b299c3 0x422664c17d1991))))) (q (q (q (q (w 0x16b42e94ce58726 0x174e2f8879a8b5b 0x1952673c21f1269 0x17d45394ce989ae) (w 0x17a42f5821694e7 0x8040fc826e842f 0x1a5e11c869699d7 0x1d42676c3990069)) (q (w 0x1d46637874907fa 0x31be31586270f69 0x191c23083950969 0x15cc1ac4cef8c92) (w 0x15c411f85d68ae7 0x2f2c3ac4cf1882e 0xb0432447598ed2 0x17fc52e47698c1a))) (q (q (w 0x32ce2d48cb29797 0x1632595c5ff1655 0x16bc3324b5796ae 0x11522d7c6d106b2) (w 0x1ac49a445581b2 0x8845014cf3843e 0x280c37a8c9e9407 0xff45cd8c9e99eb)) (q (w 0x33e644b886699ef 0x13843654cfb993e 0x17fc3cd44e189ca 0x138633984e089cb) (w 0x2bf267ec6910f35 0x45c3ba4afd863a 0x187c3c04cff8fce 0x15943264d018ede)))) (q (q (q (w 0xf1611c83c49a07 0x36403c81ab18c9 0x1740a94c65804e 0xc002812e9a0b) (w 0xc0028134825f 0xf1620b83c49a0f 0x53a684cbdb104d 0x182c3244d0b80be)) (q (w 0x341618e8d049a1b 0x343e1ee80ad033d 0x344627980cf029d 0x2082689c0cd020d) (w 0xadc58f47a78f4e 0x16ac18e8c80963f 0x345e1c087209a2b 0x54a68cc0530135))) (q (q (w 0x1a0c08e4d0f9a1e 0x14ea08ec0a90cd6 0x2d0c3cc466b94d2 0x162a341c55d08be) (w 0x123a2c5c6290c4a 0x256c34f448f87f2 0x1a7e0cc82090a6a 0xb044adc6030c91)) (q (w 0x1fb42cc87ee94d3 0x1fd431487ae9a37 0x186c3ca47af98de 0x42a637c79d0feb) (w 0x1dd268ec4ab019e 0xbc68c4d1f82ca 0xc840ff814e9a43 0x26964d2879a83ff)))))))) (q (q (q (q (q (q (q (w 0x2d5a691c603157d 0x191a5abc3590b52 0x2bec0cb4d258c06 0x189431087b49a4f) (w 0xf8c1ff873e8f6b 0x252c2c94d29873e 0x202430f87b09297 0x34b62b68b689a57)) (q (w 0xc4e0ca83130b75 0x1e5a5e2cbc50f31 0x24c1ee487190e2 0x74c40f4d2f812e) (w 0x1a0c3cf4d318f9e 0x302439f4d338f2e 0x1e7c43287989813 0x188440b4d358f12))) (q (q (w 0x34e61fe87989a6f 0x1e1a380c7010ba9 0xaf44684d3b8b16 0x1ea430f87d091a3) (w 0x34fe31387949a7b 0x35063b3816b0fc1 0x20926a1c16b0ead 0x1db26a2c7b90c3e)) (q (w 0x1fc26a3c75702be 0x2ea26a4c75d0926 0xd6c2ac4ba98566 0x1d540b4873c9a97) (w 0x7dc551416382c6 0x122c3ff41f7979e 0xff441c476b8ed6 0x145428e851f1a92)))) (q (q (q (w 0x1cfc0b487568fff 0x20e668d87f282d3 0x35263ae815f0ee9 0x57e3b3815f0efd) (w 0x346e3f98d1b0cad 0x5340a9846901a1 0x5d411a834e9a9b 0x35461d789e89a9f)) (q (w 0x14249fc93f0f2d 0xc546a74d538796 0x35562a884869a9f 0x27ec45883cd0ba9) (w 0x35661e885089aaf 0x13326adc3570971 0x74c4114d5d824a 0xffc63b4d5f8fa6))) (q (q (w 0x117454b4c778dde 0x12126b0c36f1492 0x7842ca4d6386de 0x2d7618b8b5c9acb) (w 0x216264ac5ff1929 0x110c3cd4d6786de 0x8f42b4891c9ad3 0xc441a74d6b8322)) (q (w 0x21c04f4d6d82e2 0x35c601181ae9adf 0x1e3a6b9c2231739 0x189c3fb4d758c46) (w 0x259440347f7902e 0x206431387f89aef 0x16dc1e98c9a8ff3 0xe4c01b4c9b8b72))))) (q (q (q (q (w 0x1ab26bcc099013e 0x13ec52046ad840e 0x257e22c895e9483 0x290263ac35518e9) (w 0xe3c5874a418c0a 0x10a61aa8428961f 0x1e3a6bdc599101d 0x291425b4d7d995e)) (q (w 0x272c29844b78a62 0x14b42548ad09397 0x291620088648953 0x1e4a605c1171815) (w 0xdb40884c099812 0x84c1f6436d8a62 0x29945e142138b22 0x35fe35788ab05ae))) (q (q (w 0x29126c0c43b13fd 0x110c26542238446 0x1e342008d34948b 0x164c3cb8bc50e7e) (w 0x1e4426e8c0a9b07 0x302e3c487970eda 0x106c646897d1329 0x302e6058798932b)) (q (w 0xd626c1cd830f31 0x2b6c1ac4ab7956e 0x1db40ad873e95b7 0x22b409d415b8eae) (w 0x45c26c8c9f115b 0x361e5ad87909b0b 0x23726c4c1170275 0x350c3c548dd81be)))) (q (q (q (w 0x36364cf878a9b17 0x1d6a364c6c90411 0x17c23adc7c102d6 0xebc5f74d8f88ce) (w 0x1f7630d87dc9b23 0x2d826c9c075126d 0x135c4b24d95824a 0x366630d88189b2f)) (q (w 0xd626cdc32b0f15 0xcfa6cec363116e 0x1b0c4334c399872 0x2e1e5c385c89b3f) (w 0x368603a83b307d9 0x2e1c37c86391b3d 0x17226cfc2210a42 0x88431b863b0e32))) (q (q (w 0x341455781509b47 0x3696016802f0da2 0x369e064816f020d 0x17c26d2c0c91b49) (w 0x5bc0a64da98876 0x36b627c84ce9b57 0x24ce0858933020d 0x27ca6d7c02f0135)) (q (w 0x1e9c16c49f385e2 0x2cbe12e8b2e8f4f 0x113c1aa8459148d 0x13e0278b64948f) (w 0xd62523ca471835 0xbcc51c472b8e56 0x15da60dc4d716cb 0x28041f48353079a)))))) (q (q (q (q (q (w 0x2a8632e8aa09b63 0x4325f6c27917d9 0xfa26d9c389071a 0x36cc1bd4db59282) (w 0x2e405d85f286f7 0x5b40b5873a9b67 0x1e5c09d878c8e77 0x36e620b8da09b6f)) (q (w 0xfa26ddc3ab16c1 0x1cc42844dbd8762 0x370622c83589b7f 0x269a031c1c100c5) (w 0x26020e0c3af167e 0x370e0028c27089e 0x17ac2ac86a7053d 0x18146d44dc5985a))) (q (q (w 0x371e02483ee9b53 0x259a6e4c601140d 0x259e20381330876 0x311e003812b188d) (w 0x132a6e5c47b09a5 0x2c3c2154dcd8756 0x374647b87889b9f 0x1a8643382210d41)) (q (w 0x26ea5c7cb8f0011 0x8842e24dcd9b9a 0xe440d385589ba7 0x375e21d8a489bab) (w 0x2b2c1ba801f0ab5 0x376e0e885909bb3 0x311a4a1c943099d 0x2f5c3c54c478762)))) (q (q (q (w 0x8a6114873e9bbb 0x22426efc3310f11 0x29040994de1978a 0x6b26f1c413080e) (w 0xe6c4808215002a 0x24062b385d70ab2 0x37964be8ba706b1 0x27ea6f3ca330f15)) (q (w 0x263a6f4c8b10796 0x1a4464149899312 0x88a6f5c17301ea 0x10fc4dd422380d6) (w 0xdac23f4ded86ae 0x37be17f896488ff 0x17ba6f8cc311055 0x263632489ab131a))) (q (q (w 0x1ae26f9c19b1871 0x30a42b285550376 0x295c21d8a348d73 0x2f742964c29893a) (w 0x119c5248a069beb 0x11f26fbc49d08b6 0x44c16b4df9870e 0x43c13e80d29bf7)) (q (w 0x187c3db4dfd8212 0x38061e583b69bff 0x380e16c86af1255 0x12126bbcd771009) (w 0x28ea702c01d0032 0x1f543f28a3b8b32 0x1f843b987d90fbe 0x1db451d87989c0f))))) (q (q (q (q (w 0x28ee3c8878d0f2e 0x1fae3f8861b0fd5 0x2f742b7856718dd 0x265c2988527139a) (w 0x59c3ab4e0989fa 0x100436b896c9c17 0x10a62148d589c1b 0x1d220b4c1690f25)) (q (w 0x383e3f487d502da 0x1af4455872f0985 0x33fc7018b010d76 0x1fc43ae8bdd055e) (w 0x127424f849b05e6 0x1fb43f987e70faa 0x4ea3f9c4d50fd2 0x2c143c54e039156))) (q (q (w 0xcfa709c2191c23 0x384c3c187e505e2 0x2d6c09d86eb0d86 0x2f743c887970432) (w 0x1354291849b051a 0x1d740ae87748f07 0x1f5424f849b17ba 0x2d6c5d147758fd2)) (q (w 0x1e4470bc39f1c2b 0x1e2c3cb81d311ee 0x2f740ad82330f0a 0x148c24f849b051a) (w 0x148e3ba879309aa 0x23de08b82f91745 0x1d92612cc250fb1 0x35da70cc7df02d6)))) (q (q (q (w 0x1cd26bbc7d905e6 0x1b0c7084a8f951e 0x2592708c51d0df2 0xbcc3cc83fd151e) (w 0x2082547c7970f16 0x386e1958dff9bfe 0x22ac1cf82d30275 0x23a428e42d38e72)) (q (w 0xf5c398851091d3 0x236270ecac90a72 0x74c70b4e1f8666 0xbcc710c7971c2f) (w 0x273622f89cc9c47 0x387c6148333132e 0x320c3c68e230f0a 0x384c2ea4e2589aa))) (q (q (w 0x31fc28881591416 0xccc3d58c29132e 0x1bac70b86c30f0a 0x1f7c3b9813b05f2) (w 0x320c3c68b5b1c4a 0x1db2709c79109aa 0x386c1cf81d311ee 0x1e5c488876c9c2f)) (q (w 0x10cc26086eb0cf2 0x30a44cb8a6713fe 0x320c3c68b5b1c2e 0x384c196878509aa) (w 0xcd2488c79f0f22 0x84432481970566 0x15c42f281f30692 0x15dc2c685910baa))))))) (q (q (q (q (q (q (w 0x149c50583cb15f2 0x27fc22d8c7f0a22 0xb4464189111c3a 0xbcc679873e8693) (w 0x24463cb878b03a6 0x452505c3331a75 0x1af4637872f0d6e 0x1e2c179873f188a)) (q (w 0x13545058785153a 0x5dc0ac84fd132e 0x38243cf8bdd113a 0x2f7444e81790692) (w 0x306c1bf43498692 0xd4c1aa850886ff 0x161452f84be8d6f 0x1abc1cf81d315d6))) (q (q (w 0x203a2c2c7391156 0x2c1435d858506fe 0x147a1bfc2f30bb6 0x297e1ff806b18ee) (w 0x1d2a54ec603143d 0x1cee39d876102ce 0x273263bc6291039 0x38261a489cd8852)) (q (w 0x24464b989110f19 0x24443c283331c11 0x299c46c49118692 0x142452b88d89c13) (w 0x1e72704ce0907a2 0x1e1a60dc7931836 0x293c7044e138c52 0x19ba704c349040e)))) (q (q (q (w 0x17e42fd86c5031e 0x287c3ce848f0c6a 0x195c14385f50b3a 0x1bbc39683350caa) (w 0x1e5c70487850b0a 0xb442ed84d50f26 0x150417983490f1a 0x2a4450a8334831f)) (q (w 0xf5c2ea85770466 0x14ec398850907a2 0x244435b82d1031e 0x63e3c8878b0692) (w 0x2b2429c83d71b7d 0x86438086f0891f 0x1cfc1ff8bcd0a3e 0x10a417987930f1a))) (q (q (w 0x293c46c442989aa 0x17542b889dc8b3b 0xa8458045f98bae 0x1be423386c30c92) (w 0xfcc1e8851f0a12 0x34ec5898a910bf2 0x10a426a87931836 0xcd2214c349031e)) (q (w 0x17ee1198a911626 0x2c4c28483d10bf1 0x282c4ff833508b6 0x1adc1688c6f0bf6) (w 0x10a44b9818f091e 0x28aa0c7c78b0692 0xf4437d44298542 0x63e0c787908bf3))))) (q (q (q (q (w 0x23622fdc5351585 0x295c6ac46fb8656 0x277c4ad470194ce 0x17e4392c2370e4a) (w 0x1c0429d87310a12 0x24460c783490df6 0x27761e883d70aed 0x282e284845b13fd)) (q (w 0x244424786b713ba 0x17e45054a2b8692 0x63c35b8a2b0e4a 0x63e1a48911091e) (w 0xd261e58cd70bf1 0x8dc1a6895b032d 0x17e21a6c5f9047a 0x18a43d849118482))) (q (q (w 0x282e2b88b1892b7 0x346a0c7c18f0f3d 0x2ada515c7d505e6 0x1404179867b0866) (w 0x1e643c5879709fa 0x63c26a878d1476 0x1f763ee87e29587 0x1f8e3c88ac318dd)) (q (w 0x11f4473835b07c1 0x19ec4b284330e5a 0x18dc50c4ac387fa 0x1e742cc83fd0c66) (w 0x2a3c31bc7970f32 0x1f8c26a878d0f26 0x256444847e3831e 0x10cc25f86e712a6)))) (q (q (q (w 0x340427e8501156e 0x1664460839f14aa 0xcac70d881b1a8a 0x306e3f1818f09aa) (w 0x146268dc32b1181 0x18de39a88950c6e 0x1944318863313f9 0x16643c983fd0c6e)) (q (w 0x1e5c3ce8d1b0f32 0x1f8c0c784d51836 0xbcc3c546338f22 0x1e742c786328c6f) (w 0x1f8e22382608c67 0x13f4280825b0c89 0x2c040ac8ccc93fb 0x28ea60dc2a10722))) (q (q (w 0x154a6acc18f1c3a 0x2adc2b583690bca 0x14046dfc9fd17ba 0x38263198d5909fa) (w 0x2d0c0da83830e09 0x1bbc38a896d0a32 0x1f6c2cc82d307fa 0xbdc3ea87e10fbe)) (q (w 0x1e620dac2f305ea 0xd6c58842d39586 0x241c1f0857f1686 0x1cb439988e70e72) (w 0xe7c4b2859907fa 0x1e34169879685eb 0x382424781b50f26 0x18bc0c784d50a82)))))) (q (q (q (q (q (w 0x18a43db41b58c66 0x2d436942d3902e 0x120437485f305ef 0x1e5c33d87988e67) (w 0x2f743c687330866 0xb4426a853b1476 0x1cce31981b5031e 0x1ede3248c1b0c89)) (q (w 0x2d6c51a857d131d 0x1cfa2bec4d51906 0x241c0bb8799129e 0x15741c886bf199a) (w 0x33323dbc6450f6e 0x1ba41c382a11976 0xe7453d46e988fa 0x1ba421985e5097e))) (q (q (w 0x17d432a872d1156 0x1e2c5ee84d50f6e 0x63c399878d0afa 0x15f631b8633036a) (w 0xf842bf85470f29 0xff439688e70e72 0xe7c3cc89650b32 0x29ea2a3c7930f2e)) (q (w 0x14241e589ff0bca 0x1e342a386b708ce 0x13540c781b50afa 0x1adc0da8633131e) (w 0x6d631b818f0afa 0xda45b985e5160d 0x27f455b85310ad6 0x13f4280817917ba)))) (q (q (q (w 0x18cc0da832d1ab2 0x15f60ba8d828a8f 0x18de322854b0bd9 0xb44196857d0f09) (w 0x256448c86828afb 0x1e643c987970b32 0x1ba6322878d0d07 0x1a0c11a8aff139d)) (q (w 0x1e341688d83032e 0x180c28483d107b2 0x15f419586e908ce 0x14345df832d0f0a) (w 0x63c2a3848f0d6e 0x1f8a0c7c633036a 0x19242f685ef057e 0xcac62c42b5856a))) (q (q (w 0x206431487b88a8f 0x18ce31487428afb 0x63e0da818f0a8d 0x119c0dac63708f9) (w 0x63c3c8468388b6 0x1dd43f9418f8f3e 0x1ba429187828dd3 0x388c2ce47338a2a)) (q (w 0x127426a87331c0e 0x63c28a8e1d0dd2 0x1cbc3998d768b3b 0xabc0ae89bd0d7a) (w 0x20243af87d90eee 0x127426a8e1d0b3a 0x63c586818f093e 0x1ba624e8c6e8b3b))))) (q (q (q (q (w 0x1cce404861b1005 0x16762ce86e9031d 0x1d0e1968e170f09 0x346c3a1832b1a55) (w 0x63c24e84d51c3a 0xcac40d47438b3a 0x12742ce8b0d0e86 0x8cc19a459d831e)) (q (w 0x33a23a1c2d1139a 0x19bc2c286350e5a 0xdfc291879d0f2e 0x17042a085db05e6) (w 0x14241e8828d0432 0x1354247818f08c2 0xa1c19987850f16 0xa343c6848f0e86))) (q (q (w 0x11842ce850907a2 0x2a3c3c9437f831e 0x13543c6837f0a47 0x63c2ce848f0912) (w 0x5ac55c437f8f22 0x1fa43ea875d1456 0x1d0e6bd88108c6b 0x129453385230c69)) (q (w 0x122426a848f06fe 0x63c230850907a2 0x123e637837f8b3a 0x10cc21bc4370f2d) (w 0x22ac2ec863f0bda 0x147470886ef0432 0x12243c687931b16 0x1e34291879109aa)))) (q (q (q (w 0xf4424484d50a76 0x1674230850907ae 0x63c24784a506fe 0xb54144822686ff) (w 0x195c0d981ef1bb6 0x1b0c33c872f1602 0x14744cf86f90de2 0x12241e583d705e6)) (q (w 0x1e4c6c5878b09aa 0x176c24784a506fe 0x63c230859d0a12 0x25620f7c6fb0367) (w 0x239c694437f8b32 0xcac2c986ef05a6 0xcb40b487850a3a 0xf4426a8a671222))) (q (q (w 0x1ce41bf8796891f 0x1e641fe85190dde 0x1e34247832d0f0a 0x1184284848909aa) (w 0x7bc3c884a50f26 0x63e0d9818f0b3a 0x63c0f7c58b1261 0xe7c4e2418f8366)) (q (w 0x123e3cc87970367 0x1e7a291c95b1005 0x186c3c0418f831e 0x24022cec8f905e2) (w 0x159c1b48559034e 0x13ec4cb8c6f034f 0x31b231ac18f1166 0x1e2c3cc86c305e2)))))))))) (q (q (q (q (q (w 0x2d6c26086eb0eda 0x236419987850f22 0x1dd66378ab70866 0x56c3c1c4210a61) (w 0x23623bac77502b2 0x1ede1b4848501ba 0x1f8e210817d0a61 0x18d43ba87b718dd)) (q (w 0x22cc27d84ff09aa 0x21b231ac18f0a06 0x36246ff477586d6 0x1fce4558d2b1a02) (w 0x237c3d581651a01 0x206670c880e902f 0x34046ff8d8511bd 0xbc45d148f99a8a))) (q (q (w 0x1de462b81d3022e 0x36143f04901901e 0x1bba488c7df0ee6 0x237c1cf8c9f152a) (w 0x1e4a48ccd451bfe 0x2404527494f98be 0x24aa46fc8df0fb6 0x1eac3f9875905e2)) (q (w 0x3b409c47599a02 0x1a24178833d0eae 0x27643758c730d86 0x1742076cb5b0982) (w 0x142c2a5865907a2 0xa6c6d485f30be2 0x1e2a32cc48108fa 0x1d6432c843301da)))) (q (q (q (w 0x3b626a878d11be 0x152c1ed8cdf1521 0x231c36d85d10432 0x1b9c1e883d70bf2) (w 0x116c260850b0dd6 0x37432c84850866 0xb4407688d90666 0x317c26a88df16b6)) (q (w 0x31bc3c884d511be 0x1d92076c635031e 0x4ec3be882113e6 0xf6e3ff86ef1156) (w 0x2094178863b0679 0x1b0c3778c9f0efe 0x13044ec86eb1156 0xf6c06e84810866))) (q (q (w 0x2d6c47c87931222 0x3b43c8894f0f1a 0x1b42076c63509aa 0x22ac21b41a7834e) (w 0x10cc1f9851f0dde 0x141c26a8ab7034e 0x1e343c98c6f0a0a 0xf6e0c7863501da)) (q (w 0x1b4421181a718dd 0x18d44b980ed031e 0xd620d3c79107b6 0x1bbc3ff80dd1886) (w 0x1e3448c84371156 0x141455b84330f26 0x31bc26a818f0a0e 0x362c3db86d087b7))))) (q (q (w 0x63c1ed8c6f0f26 0x1e440d380ed0c6a 0x69e6cc882481db 0xf6e06480d70211) (w 0x1e4a2cec2d10b39 0x2a9428546358a06 0x1966564853907ae 0x1e32344c35316d5)) (w 0x38457046db9a72 0x3b40208c6e8eb3 0x204c30d880c81db 0x1eae110833a8ecb))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,16980517037),(32,16309379303),(39,114363102224523),(49,2810220604971159580451556195410905767842283658),(50,111611974123661),(56,2877773149089082458118),(65,113261375783055),(66,9335146994218279608473),(69,914332989407846546),(82,139104932995244),(86,8117414157133615882380),(96,119853948723275),(99,1139543210836074669),(101,64383048328715367900954771),(118,5030639287365902246972649398337595),(138,1121528814205796553),(142,3062420740409147867142),(150,102265051635847),(151,119857237680263),(152,119859250954395),(153,123709286916303),(157,12765628834750780792858),(173,85772108693537),(175,8855139800492855271457),(177,702645114417979425),(180,123155504037921),(199,76171292748756839694975035),(207,981896331680506002),(211,136355549855856),(212,1013423729169260689),(217,109412398870107956041179215),(218,75264635376620353927962834),(219,1139540462124204220),(224,8670956116774760267930),(231,70124486732194071539032209),(235,9335151509361906786461),(237,1139539913509134509),(245,1982567),(246,1013428126947156118),(247,1925313),(251,1094503917571096749),(255,41875144472763757057525538908229812372),(265,71335294263840300300902575),(267,9187573052623585460403),(273,37783101309046414865981457),(274,1842034374364004401),(275,6368958884011645846577117779017768),(276,79172421034033),(292,1080969475564880016),(293,136903694032953),(295,1753191),(301,1121524415823773900),(308,114363101986891),(311,1121528814205984944),(315,34156139369243293977493518),(325,37781330205429361757511722),(326,1085489020795486384),(328,134704335896755),(330,9187523510829668040878),(334,1080981022584717456),(346,616567893005251421379734544570),(348,132505379938449),(356,134155586912370),(359,1116998273120706712),(361,128658296979562),(368,9335174031210683580598),(369,851278746333962378),(374,36573953939340721308172335),(378,4685546137609459657245335354990652),(379,102266997989527),(392,106115557032093),(393,9335151511563211907253),(397,1139544860908757149),(401,8597218685024632193230),(402,15828256725347812728861),(420,1085496717645291693),(421,75264635255000071962632344),(422,616567590699987023428794720417),(424,34457559077345613054541842),(432,8892393620597372297385),(435,1085481323139809415),(438,4564077006535383658608659358941318),(445,569517102945257196904988704902),(447,896306371543924372040243961903),(450,124523196739434889154707464),(464,309519165923789298674753200160),(476,1085491218744606873),(477,8634062630277010899082),(482,72845418363038630533013646),(483,16242229462),(493,65289927079803932852248712),(496,12322906976431257542726),(513,1040445877024596103),(524,1491059),(532,114857140314784724117061689),(534,1080987069898670224),(535,136901614051382),(539,12766200791903456870479),(550,1089992620221554834),(554,100615582834826),(555,4612122915974116933661),(559,16175145142),(561,9039990091185789468845),(562,66498926925102680015872140),(575,7969961829224621981831),(583,109416642166190359754530895),(596,1085491220019675289),(603,74961702814824861019668632),(605,1085491219280551951),(609,7708172341677700124820318760296474),(611,8154447287659701821638),(623,106390084321065885076029457),(624,29319882544340230889340957),(626,139104933027954),(634,1139544861982810317),(646,1135030266232520860),(647,34156139337730741036646417),(651,139104060145757),(657,126458468417626),(675,1884353),(688,13577348635934797078569),(689,1621361843598065703),(697,1121524414548639913),(699,9150670557827942711496),(702,131956831862896),(704,13356005721448725102634),(706,8377236837509392865375709563412527),(707,15772475506),(709,1925175),(711,1925241),(713,113259361722383),(718,9150620974240502358075),(720,33853944816845430664527916),(726,76171514199765411257778348),(727,9335137985368885264541),(729,9187564032779745624237),(733,9335151511563211866284),(737,7708187196958688130282974519984208),(742,1121528812326559913),(743,4908912642396202648349303235002568),(745,134154512908402),(750,4612203982417885093917),(752,940939013525403965817992208413),(763,37783396502000237560561704),(764,132505983885488),(765,9298276039462697451619),(766,36272091640008663909163026),(772,8634058125027780444298),(776,1135043461982863577),(778,1135041812513841332),(790,14462787848422581518390),(793,100065222647824),(794,139103053258848),(795,75264635376620353927921863),(798,70126220951324129169359015),(801,1094503917571219657),(812,42041764574133294031844151901581590684),(813,1121530463204679852),(816,9187460452737296728210),(820,216055242899462),(821,8634098644228005576842),(822,1085491220020134100),(823,18943669410322057190275958781503733807),(824,1472716112021020682),(825,224853617901608),(826,3023169),(827,2842939),(828,3547451),(829,309519165923766794971811274812),(830,1121523314298642585),(831,1982646),(832,1585390220311396384),(833,75264598429083513422274773),(835,9187577560622870356153),(836,1008927827197239452),(837,1117024664621359272),(838,1013431426891784399),(839,2957607),(840,1139547611231617208),(841,3219811),(843,1121528812594897041),(844,3350823),(845,3350827),(846,2629935),(847,68612701957576669935296554),(848,34154552733070276633559054),(850,34155991687194967395319822),(851,131957033476281),(853,13355929156955920621615),(854,1080969473349263407),(855,3383611),(856,1121520017106231513),(859,1135030266232520905),(860,623997044324487282064853745838),(865,3547457),(866,222656742391880),(867,1085491220020134095),(868,11142698173774585741350),(869,224306009833544),(870,11585118278274758623261),(872,139103053611165),(873,837771247530205330),(874,1058466323049865370),(875,1661872248267030542),(877,131955220553809),(878,3514703),(880,1121530461929537689),(881,73752592532275843088703636),(882,3416411),(884,126458938466519),(886,11806208973589243494429),(890,3023201),(891,986403780672577675),(893,2031809),(896,41875732788927864769848761443279388888),(897,36271648864107700828045351),(898,36271648864101102147436584),(899,2974017),(900,32644945066125572801159182),(901,32342381650910976496230442),(904,972895731106144394),(905,34156139261156903793066016),(908,13614206068893428342816),(909,9187564039926302974112),(912,36272091640008665385730100),(913,8855301948225745174700),(914,9187573055922455978161),(915,9335146996416430424203),(916,8486488679886492393677),(917,76473708761179823500034248),(919,3416445),(920,133605831188693),(921,136354878668890),(924,3383659),(925,1008889889078911009),(928,109412398870107956040917039),(929,8855491120847081283680),(936,1080977169931051089),(940,972895730502393991),(941,7084387477404552478753),(946,136354878718048),(948,1139547609419391129),(949,9298122867041077305433),(954,968386083560824967),(961,1013428676904353937),(976,12322934001327489499206),(978,1080959577744744497),(979,6369290704535133481679323430084634),(981,11806425149670160793647),(983,15436791990),(986,15436529779),(994,136353804664890),(1003,12322934001327489499150),(1006,136354878455872),(1009,1013428676904296593),(1013,136354878570574),(1017,8377249255297829481319409094615099),(1018,1884281),(1019,128658297241706),(1020,131956832125040),(1021,1499194),(1022,16644751542),(1035,9150593972441799950369),(1036,8634085138375918829601),(1037,16644882614),(1045,1094495120471548102),(1046,14832836817),(1047,113813011112078),(1048,16644882646),(1049,968358042658816138),(1050,819738705199718534),(1051,8080646800016091431062),(1052,9298240005716868702286),(1053,783720353071489158),(1054,1058459725644046478),(1055,9187577560622870315189),(1056,136349643186265),(1057,1094503917638443206),(1058,1094492921112117382),(1059,119311441690777),(1060,3383599),(1061,83022926962826),(1062,131951059804241),(1063,896308694488260742),(1064,1058466873409683663),(1065,9150666051479267770566),(1066,972895730972352647),(1067,119311240405195),(1068,977397681265098894),(1069,1139544862318485724),(1070,116562259992721),(1071,71334740879533037279838348),(1072,954876934080757899),(1073,9039999100585275711690),(1074,309519165923712734181814820878),(1075,11806425149669892284448),(1076,8855139778499468304443),(1077,12987016787981636935697),(1078,968386083359498375),(1079,11142315338119512449038),(1080,11142887365099632590862),(1081,1094477525801844870),(1082,9187491980133442781341),(1083,1135043461982617785),(1084,118211527385238),(1085,837771247731761298),(1086,139104596893867),(1087,19647258443765338347929626),(1088,1139543212648366288),(1089,1040449725315334286),(1090,1013430323420307610),(1091,1121523864993988761),(1092,1139547611231568050),(1093,106115288629401),(1094,37782916796570231252451357),(1095,1085491219751624864),(1096,1581102),(1097,103914385932352),(1098,3514721),(1099,2892097),(1100,1445708812874547232),(1101,29319845686888028321480733),(1102,1085491219751575712),(1103,2744623),(1104,3121473),(1105,37783211921949165393018909),(1106,120407060603014),(1107,842259452384133254),(1108,102814874558598),(1109,3383643),(1110,13023883251782714515482),(1111,9187573055923462873297),(1112,1040449725382910154),(1113,139103322218696),(1114,128646820257835),(1115,1139531116141191322),(1116,1589806406616612896),(1117,123154966519841),(1118,8302025744398761451680),(1119,1135043461982617789),(1120,136353267761230),(1121,1753143),(1122,1753270),(1123,3547439),(1124,139103053766856),(1125,1121530462063755417),(1126,1013428127618662560),(1127,67707852753721205614714937),(1128,869298644347756697),(1129,2031703),(1130,2031830),(1131,2031671),(1132,2031798),(1133,1589797059895279630),(1134,986407080079843475),(1135,337598992448247219886816610184899139952699),(1136,1139547611231699122),(1137,65288783476248604570755208),(1138,19647258394225192422604814),(1139,3383631),(1140,1508759207657799712),(1141,968388282987126926),(1142,1139547611231748312),(1143,7674777888649368436870),(1144,1013423729370775712),(1145,990912328639307915),(1146,1044962120432017583),(1147,37782326473734976247775261),(1149,66196252509633430609363084),(1150,972895731307430035),(1151,118211795427475),(1152,318541518243955751490058822461470022262831),(1153,132505715417264),(1154,72543814295617704243101838),(1155,3481969),(1156,139102785249468),(1157,129206173802669),(1158,1013431426891849943),(1159,1040445877024571527),(1161,11806208971939372072977),(1162,133055739748507),(1163,6494024117452704669832),(1165,1135037413930442924),(1166,9298244509318241452204),(1167,37783211921949166198521888),(1168,932325396946477190),(1169,113809252556943),(1170,3121515),(1171,986406530055766216),(1172,65289669010057027776749704),(1174,101716906614956),(1175,932325396946477194),(1176,1581110),(1177,455612715245090992391564951686),(1178,19647258394225192691040270),(1179,8671005660219421343883),(1180,37783101309053563100954672),(1181,936862532081139847),(1182,1139547609688088764),(1183,131957099831405),(1184,132505379938511),(1185,66499000725604620498452614),(1186,3121467),(1187,1058466322848465038),(1188,8670987648569691422859),(1189,62266800964111105633148943),(1190,1139531116342493384),(1191,123158188490785),(1192,7933045819780329840787),(1193,3481963),(1194,32644945066126123295170586),(1195,139104060407989),(1196,109411771653779054783848495),(1198,851282596369686674),(1199,8855450582408893153424),(1200,1085497268072218825),(1201,972895731106341011),(1202,14020088508102268911676),(1203,8966131047950527881366),(1204,1013428127551529110),(1205,1094495120404332698),(1206,13577366650333239574576),(1207,1040449725315760270),(1208,968390482010407111),(1209,123158188392481),(1210,7084252354570109820987),(1211,995413729243398294),(1212,1085485721589465289),(1213,9187568539678377894089),(1214,123709622509772),(1215,7084401006900703273116),(1216,968389382498336903),(1217,136904298930380),(1218,7084387452663326171179),(1219,121510196502728),(1220,623997044361407791259945992392),(1221,123709890977992),(1222,616567893005251421378190950552),(1223,9187577558973267247304),(1224,136355885326525),(1225,58337054090517623562469515),(1226,8302003221998886633617),(1227,132506252378321),(1228,123709555318944),(1229,123709823721632),(1230,139104060383445),(1231,29319845722916825407553568),(1232,1089990971021205705),(1233,1094495120471548054),(1234,124259109585010),(1235,1058466322915647686),(1236,1121530462063894697),(1237,136905573990569),(1238,1094495120403939478),(1239,8154384215269987958920),(1240,118209782145162),(1241,120410617782426),(1242,1013430876196315281),(1243,127007620407462),(1244,1121520016703504534),(1245,8634067138824709456076),(1246,11806479192865420607517),(1247,8855450584058294812829),(1248,1135037413930541228),(1249,34155733486843123370377230),(1250,13356005721448725102666),(1251,109412682498185),(1252,1121528813870252208),(1253,1013424279059169433),(1255,515043509127709532471063355532),(1256,1040449725517127830),(1257,12765709902292852490266),(1258,7674777888649368625296),(1259,114363102093451),(1261,29319698112943136233275424),(1262,9150670554528803823816),(1263,136902151184556),(1264,61057026490673648194666635),(1265,9335137988668561154249),(1266,1085494518957400233),(1267,12987052816778052313120),(1268,8670987639222433071242),(1269,55616491349509745386070151),(1270,309517654212968340240143351840),(1271,309517654397557380915957006361),(1272,76171292834334579537576138),(1274,1058459725509836934),(1275,118761685926023),(1276,114363102478471),(1277,70730683825120790760251596),(1279,8486475169637500305608),(1280,8634058125577939419334),(1281,111225344855148633803726895),(1282,9298276039463032750258),(1283,75264635363109005894017224),(1284,1121520017039089872),(1285,1121528812863414441),(1286,136901614297260),(1287,1121523315976634537),(1288,118211594018951),(1289,1121523315976364201),(1290,1121529913046130869),(1291,1121498023584923801),(1292,37783212016548400826384464),(1293,8560329705974331457736),(1294,1040455772629557383),(1295,1121530463808970968),(1296,936862535235461255),(1297,1139547611231781084),(1298,126456320155706),(1299,8671005660219488985293),(1300,1080992019110232231),(1302,1121529911972389045),(1303,616561847416868611005405929655),(1304,1058466873409683661),(1305,37783211921949165929889821),(1306,75264118786712700272099528),(1307,1121528814004240556),(1308,37783396411922745173442592),(1310,69521536631065378811396296),(1311,1058466322579603590),(1312,76473524289237686672859340),(1313,1085473625149415592),(1314,1094495670428688586),(1315,599232500292500697545736077446),(1316,1040450275608510671),(1317,1121528814205984976),(1318,96718234826095207838384153),(1319,1499182),(1320,9298244509318241714380),(1321,76473745650166570851860680),(1322,4612172457219889520669),(1323,9187573055923462799573),(1324,309519165813032273038830600224),(1325,5050916748228279694518374927663136),(1326,9003105606939157643476),(1327,29319845682389375690997777),(1328,4206317070394803175430),(1329,123708816728209),(1330,134156726722611),(1331,76171514199766513923891408),(1332,1121529912375025817),(1333,5132046386646391757549858316468368),(1334,9187573047126564462797),(1335,1040449725516931207),(1336,9187573055923462873301),(1337,1878135743177261116),(1338,1950094376806318112),(1339,4612208486017445355549),(1340,1139544860908806301),(1342,13577366650333239771216),(1343,309519165923789313519502458912),(1344,103916265373864),(1345,1022604971449958754996294475818),(1346,34155991687204313848217632),(1347,544757697290793403921059741836),(1348,106113677393936),(1349,29319845722916825340444701),(1350,827042477460455760500823244872),(1352,132503232192657),(1353,14020088509751939129436),(1354,8377170021389043374715695199281226),(1355,8929206035155875692742),(1356,1085494518957662409),(1357,9187573052624927908041),(1358,9187573055923462799541),(1359,9335137998014275797193),(1360,9335137990317962666160),(1361,1094504467595583690),(1362,1139544311555875029),(1363,1044962120432017577),(1364,972895730301067417),(1365,1139544311555596466),(1366,8302012228651271651488),(1367,1139514621117661341),(1368,968389381894381703),(1369,62871706699349633019265160),(1370,8892199941622528737425),(1371,8523368657785053659340),(1373,37783211944482009621430304),(1374,1445708812874612768),(1375,1121530463808970936),(1376,8892371093253520957623),(1378,8966104026352293486731),(1379,127008761258150),(1380,73450951463264434129682638),(1381,1040450275608019079),(1382,1121523863249158325),(1383,63475173277808086433841299),(1384,1085491220020101280),(1385,8265069165717538734161),(1386,1085491220020125856),(1387,13355924648408021327914),(1388,8929264583050610270409),(1389,76171219020334487509303500),(1390,1139514622124392616),(1391,121510733349021),(1393,1121530462734844057),(1394,1139544862318362829),(1395,1121523315238314134),(1396,1085496717980852429),(1397,11585037196439035723823),(1398,136903762043084),(1399,1121523315976560841),(1400,1040450275608289415),(1401,136903761952921),(1402,9298280542513307295960),(1403,76171514204273961841959128),(1404,8892389116998885998797),(1405,1139539913106604205),(1406,1139543211641249949),(1407,1121523865061171353),(1408,11806479192865622130720),(1409,1094495670428213395),(1410,11806479192865622065184),(1412,1139547610493149365),(1413,616564265785070719723181252782),(1414,1013431426757615773),(1415,1135044011537080521),(1417,1121529912375042229),(1418,8855486620551492485288),(1419,1139539913106366621),(1420,1121523865061089449),(1421,1121523315305275561),(1422,9335174030111171870889),(1423,65288746528717261354746001),(1424,1139547611365474472),(1425,113811198722191),(1426,139100905865373),(1427,309514329630174497402702397472),(1428,1099011914909573335),(1429,9335174031209408135340),(1430,1094495120471548039),(1431,1094498968963309715),(1432,8892393620597372199057),(1433,5050916748228279694518374927654944),(1434,139104597278893),(1435,130306826453197),(1436,9335174031209609765079),(1437,2974049),(1438,53199119357155448965939336),(1439,986403230916870298),(1440,1121530462130856089),(1441,111225787599529900205940815),(1442,1121529911972421813),(1443,5132066197314388150353245138157755),(1444,139104932995265),(1445,76473745663681218024734920),(1446,819738705199775883),(1447,76473745663680668939780273),(1448,932356183070392406),(1449,1044962122311327951),(1450,1058466323519676623),(1451,9335110971468507898056),(1452,9335174029561080512725),(1453,85768014356507),(1454,1139544861915488429),(1455,1117024664621359281),(1456,986399382491603098),(1457,76171182131344440615600298),(1458,37783396411922745173434400),(1459,62871706577752443885592712),(1460,139101174472872),(1462,13577853039091116277777),(1463,121510599155912),(1464,1044962121572728967),(1465,136903225057464),(1466,1094493471136735379),(1467,1121529913046376658),(1468,1884215),(1469,9298244509318241714379),(1470,9187564043225576104141),(1471,1058460275534569670),(1472,76171514199766512648708300),(1473,1139543212648243404),(1474,136903762042976),(1475,34155991763778153507848224),(1476,9187564043226314367183),(1477,1044962121035997319),(1478,1089990971155439762),(1479,8523368657784717525126),(1480,1040449725315375251),(1481,1139543212782157992),(1482,1121523315305160857),(1483,130306356682952),(1484,1121530463137489065),(1485,1589832797848731696),(1486,34155991763778151360233489),(1487,8966090515553747280019),(1488,515045625559591137409573855375),(1489,27808651491857247890653210),(1490,972895731106570441),(1491,8966104026902922125513),(1492,1139547609419407541),(1493,1139544860976062652),(1494,76171514217785310546690228),(1495,134705007132872),(1496,9187491977930661314694),(1497,139100906021032),(1498,1139547610023592096),(1499,2974031),(1500,8892375600151817486536),(1501,24181431311148993462222862),(1502,1121520016837714127),(1503,1121523315305357481),(1504,118209782145048),(1505,12765561280206010277917),(1506,131951059410991),(1507,116009685147786),(1508,972895730904776839),(1509,76473745663672971553325268),(1510,309514329630138468605683433504),(1511,1094503917571096746),(1512,579421832554398342737652990090),(1513,14020088505352482938909),(1514,968387729405624455),(1515,309519165923712737481087778833),(1516,16309346410),(1517,37781330205425513064038426),(1518,123709890822301),(1519,29319808829428677921341469),(1520,11806208973589042167833),(1521,133605831155925),(1522,309514329630138468605683425297),(1523,1094503917571219669),(1524,932356186829086859),(1525,981904030141407378),(1526,139102986346675),(1527,120960977551507),(1528,9187564045425740357849),(1529,70730204160228680669446282),(1530,1013430876330262673),(1531,62871485144761566481203340),(1532,70427603630808318149271692),(1533,129207784546474),(1534,1121529913046163637),(1535,15503081578),(1536,1040448076048335047),(1537,76473081472792229632860314),(1538,1531950),(1539,1531958),(1540,123155772473377),(1541,72544183234991230370684975),(1542,968388282986668167),(1543,1139531116342476954),(1544,8080651300866537078923),(1545,1094495120404078731),(1546,972895730300936330),(1547,616567892008974100318041473176),(1548,8966135548799832473746),(1550,1094498968963571890),(1551,1094498968963571893),(1552,73450582456316567458594962),(1553,8523413684433464967302),(1554,8043645190835213647905),(1555,968391031765778567),(1556,616567590700005037278085365960),(1557,1040450824424702118),(1558,1040455773166624934),(1559,986402131404865678),(1560,1040449725651321031),(1561,69823804979453883109982342),(1562,76473561110659443088392348),(1563,1139547611231748280),(1564,19647258394225192691089440),(1565,1044962121573064870),(1566,128107534688406),(1567,1053944579064422543),(1568,127008760782983),(1570,96718677547955175890878481),(1571,8929210537655454359691),(1572,1121528813870399654),(1573,8302030247448095752349),(1574,9335092956520846581959),(1575,71333560143779537458888844),(1576,1035947225669755014),(1577,138553095626845),(1578,12987070831177165439005),(1580,1884342),(1581,911186135677808726171221499951),(1582,85768417058849),(1584,1094502817254269129),(1585,1094495120404390089),(1586,8523328107792261324935),(1587,1094503917571063974),(1588,995415378779332754),(1589,65289410570967669760229511),(1590,11806425149670160719904),(1591,2031846),(1592,9298172442926029996188),(1594,1121528813467541680),(1595,138553901154359),(1596,36271648864101102483046444),(1597,73450730012249808406995078),(1598,1094502817254269082),(1599,76170628652458287555674268),(1600,1139547611231781052),(1601,1135028616763613340),(1602,7969961829223346929810),(1603,1139544311555645621),(1604,1139547610761887858),(1605,1121498024188764299),(1606,123709286916241),(1607,1067481219825541326),(1608,130304208887976),(1609,41875225666782005104206695762565955729),(1610,76473745663680668939780263),(1611,990912328102027403),(1612,1058466873409249419),(1613,76171182140358783877128334),(1614,14362812569),(1615,12987016787981905813536),(1616,6936696433977169379421),(1617,1085466478122467473),(1618,134705611301043),(1619,65289410570967669760229521),(1620,65289410719586457463455889),(1621,1837537373954220104),(1622,1753209),(1623,1982551),(1624,747804643539490373091471999016),(1625,1139539912234213546),(1626,1085496716705767594),(1627,1085496717511073962),(1628,1013428677307007121),(1630,8966135553199758000274),(1631,1121529912375124149),(1632,1013428677642551441),(1633,1013429227197423769),(1634,1013430876934668495),(1635,1121528813467697312),(1636,123709823328401),(1637,1139547611231649980),(1638,1121520016233332893),(1639,9335174032310597722319),(1640,9335174031210683621558),(1641,950361788171845811),(1642,1139544311153205436),(1643,129206173704365),(1644,9335174031207529119901),(1645,626472924366146514227314466984),(1646,65289410679054060817121425),(1648,1121520017038999712),(1649,1139534415615631505),(1650,65289705903524282327285908),(1651,19647258389718843613388814),(1652,14020088509750865256508),(1653,1121528813870096557),(1654,1049431081818857606),(1655,75264635291046463315312792),(1656,1121528812259319953),(1657,23878683284360327426474001),(1658,279807093454708262015361998880),(1659,34155991763780352463994912),(1660,13023910258534722691104),(1661,279803768724178326555694850080),(1662,1139547609419415666),(1663,8043708243427744768027),(1665,1121528813870317752),(1666,76472675437228434505547921),(1667,119859250946183),(1668,5111761465191399221044627149946906),(1669,66498483964537087903039633),(1670,1139547609419653304),(1671,39216688545572550453213186462837874828),(1672,66196547657538609962229900),(1673,55617266144289887205113992),(1674,9335174031210683146397),(1675,297140974715045566830726447156),(1676,62870046285209169762017416),(1678,75263491412736369298186390),(1679,7600761173241754034209),(1680,515043810768819082324989821067),(1681,9187573055923462537397),(1682,1121529913448792245),(1683,9335110968169301704872),(1685,136354073067610),(1686,9335174025712856735933),(1687,71334740848004539675189385),(1688,8855491099955487432747),(1689,111230473617529451810922575),(1690,623994322211679260863409545230),(1691,128658296430698),(1693,1925302),(1694,136351925583930),(1695,1884247),(1696,8855301930079440609313),(1697,83569393803297),(1698,136355549462640),(1699,85772108308513),(1700,7600761203479598972961),(1701,127558852329543),(1702,465519862336850895076083253388),(1703,869295894763380881),(1704,71032730817082911062605962),(1705,66800715464475091397607563),(1706,8523418197380820164758),(1707,596757829619378413292138127536),(1709,9150593986187239162008),(1710,8117553796212875042955),(1711,9298212957725321977899),(1712,74055635715979087561023695),(1713,1040450275608486038),(1714,1058470170803527819),(1715,8523373161384681005198),(1716,120410953375858),(1717,9298244509318174482601),(1718,7121271971551621914777),(1719,4219251282054889275491285686370438),(1720,1035937327380496551),(1721,34155991763778151293124625),(1722,1753203),(1724,435805674616520401644369838214),(1726,1982678),(1727,8377239354492949303023205873852442),(1728,73450730016758360065032392),(1730,279806791223248854758038175773),(1731,119857236893723),(1733,105563317608481),(1734,58032018424232048295542816),(1735,1094496219781808306),(1736,1058466873409659027),(1737,8671005660219421368459),(1738,986399382491603083),(1739,114852565058373787260248124),(1741,1499200),(1742,76472638732920062094139546),(1743,299615645240530850851462701088),(1744,1058460275534078091),(1745,36574175408367542557073440),(1746,626446022704158281875865084041),(1747,55616380669045303061651592),(1748,1139544310817661106),(1749,56825306493165181198278796),(1750,1139531116342124698),(1751,62871558931738411075223692),(1752,614091105900292572028834799814),(1753,133605830647955),(1754,1085484072322023622),(1755,12766200854575686836250),(1756,1085496716705276043),(1757,8080597252170094690443),(1758,986402681496584331),(1759,41377150566335502281676800138623418525),(1760,119311173255368),(1761,8929206034605582499975),(1762,330794342172799683370721218246018749218966),(1763,936862535571259531),(1764,616567590663134072626495529160),(1765,8080642289268698595479),(1766,8634067138824709456011),(1767,623997044361407779714067169424),(1768,1135009371148263485),(1769,13577312604388730609711),(1770,69823436044573509705842871),(1771,8966158070098450620623),(1772,1040455773233799303),(1774,475406758186895072525885374481),(1775,1433658),(1776,131954348523569),(1777,9335147004664445804751),(1778,73450545562828421784527052),(1779,58033051549988765842014237),(1780,70730683838633239379574991),(1781,41377150551479012773752150068397547671),(1782,8966171583096624423118),(1783,114852565058373786924490781),(1784,73450766923757856256327884),(1785,255035295351214087569393664032),(1786,1013428676837245085),(1787,616566683415326501548989210824),(1788,972895731106586825),(1789,1414215499172503602),(1790,534854175943384603354314457224),(1791,136355146809450),(1792,1053963823470985419),(1793,15237492540627860709402),(1794,118761685377159),(1797,83567246057489),(1798,309519165923708238828524412942),(1799,8265069192107898028065),(1801,1491047),(1802,47151501575748352418996266),(1806,623995230714383414939600142492),(1807,2031791),(1808,579403089887133719753988202543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35fc35d894f0679 0x1f6c3bc811705e2 0x26323dbc5ff1002 0x2ed46f585ef0526) (w 0x15ac1c88c3d0a76 0x17fc32286911166 0x1e5c6c287988fff 0x15943c687910eda)) (q (w 0x191434882a10f6e 0x3b43ff84d50bfe 0x38843c647b7831e 0xbac19987850f22) (w 0x17bc2238c3510f6 0x1edc29d89ff154a 0x1a242ff869109aa 0xb440c780ed0ffe))) (q (q (w 0x63c07687ff129e 0x17bc22386d28f6f 0x15ac61e853b0646 0x1a4416887b70da2) (w 0x63c07685ff0c8a 0x1a1e2ff86868bdf 0x1e2c37582f114e9 0x1e445ad84c10eda)) (q (w 0x22cc1c88bb502b2 0xa842ff864509aa 0x242c18f46d38d22 0x1a2461a898704f6) (w 0x1a442ff82d10da6 0x2a12369c45b0866 0x1ede3ed881115a6 0x1eca409c2971a75)))) (q (q (q (w 0x204c61e48218c52 0x1a1c19186d30da2 0x17fc32286910bde 0x316a076c18f01da) (w 0x1e4a2f7c8670cea 0x1bec07646879b16 0x1e5c0e982da8da7 0x2d6c26086eb0cf2)) (q (w 0x121400f8c229027 0x209629c8369158e 0x238a3c1c1810f05 0x1e32471c26110f6) (w 0x2d6c16b48f9886e 0x1bbc4558db69223 0x1f5c3388a8c9233 0xe7c1f0811b0232))) (q (q (w 0x1e743cb8db70c36 0x116c23e467187fa 0xf5c2b5854b06b2 0x2da45ae8c810a76) (w 0x26ac15a82bf032e 0x1b4c2ff86910c8a 0x3b60c782d101da 0x147215ac49b1165)) (q (w 0x253c3c986d39232 0x1cac5648d2b16b6 0x20b424484d50666 0x118428583d70d12) (w 0x240648087da8faf 0x1bba48ccd1f0fa9 0x205c460851d0fe6 0x253c5ad86d28fe7))))) (q (q (q (q (w 0x1e1424484d51202 0x63c07682b50fae 0x1a2432c89dc8faf 0x205c3eb8790902f) (w 0x3b423082b50a16 0x63c31a87d7831e 0x86434f8558902f 0xa341ca83891532)) (q (w 0x74c1cf882d0da2 0x1e1440d8dff1182 0x31bc2198ac08d3f 0x1bbc455878d086e) (w 0x1b444238d8b0a3a 0x1a7c283848909aa 0x3b40c788171c3e 0x1ce435544378fae))) (q (q (w 0x1bbc3c285350b2e 0x14741998a9912c2 0x211c6128d2b0e66 0x2004402882d0da2) (w 0x140c2838b83086e 0x12240c784d50fae 0x135446f443781da 0x1a7e0c780ed056a)) (q (w 0x1cce24483330fe5 0x1df440f822117bd 0x21a43f047d78fbe 0x2d6c456851c8fe7) (w 0x1ccc3c287d7129e 0x122426a869f0f1a 0x3b40c782b5086e 0x172431c87808d3f)))) (q (q (q (w 0x1e14110889b0676 0x1bcc36189070666 0x16741fe85190df2 0x206c3ee81a70fd6) (w 0x135434f86590eca 0x63c15a84370912 0xccc3d841a781da 0x1e14361833d054a)) (q (w 0x2a2c28e82210df2 0x1ddc403816505e2 0x69c40487d91002 0x12240c784d5056a) (w 0x18d40b2c43701da 0x46433441a7831e 0x4ec00786cf0236 0x239c45587a1151a))) (q (q (w 0xff44e185190dde 0x23046a28541073e 0x1e12007c81b1bfe 0xabc47a851d19f2) (w 0x1fbc3ae87eb02d6 0x1e62152c7d50fe2 0x1bbc47388ab0ce2 0x13542378d430a3a)) (q (w 0xe2400782a50f16 0x11bc25c837d072a 0x211c230848909aa 0x141c281843701da) (w 0x3e0d3818f02ca 0x118425c864318dd 0x140c076800f108e 0x3e0c781650a0e)))))) (q (q (q (q (q (w 0x200c3c288f51a55 0x1d7c157861b19f6 0x211c1ca8389184a 0x1f6440088070da2) (w 0x141c00787e71012 0x135421b81650a06 0x3e37d80ed031e 0x98419988130f09)) (q (w 0x93413a8433088e 0x292c29d88e10bda 0x17fc61a82d109aa 0x142c1eb83d1031e) (w 0x3b4007849d08c2 0x161467f82d882cb 0x74c37c86ef0cf2 0x24641fe8d40834f))) (q (q (w 0x1302152c51d0a32 0x19e45ad891114ca 0xad637788ab0df2 0x12240b282a5854a) (w 0x30d41758b85094a 0x3c24e85ff08c2 0x59626a818f01da 0x1fb46a481a70a39)) (q (w 0x1df408b8d7e8677 0x57a0d3c6ef034e 0xcec28e851907fa 0x5945a48891034e) (w 0x129424484d5170a 0x17fc2308c3505d6 0x3b4007849d031e 0x12840c786d10f22)))) (q (q (q (w 0x1ad20afc0ed001e 0x9d416c85f1064a 0x1644485819703a2 0xbac2ff88810ae2) (w 0x157c1c24165822e 0x3ac36583fb06be 0x204419f833d044a 0x4e406180c502ca)) (q (w 0x5746bf86bb0d0a 0x1de440687db022e 0x127424487e90ec2 0x30e17584a50bfe) (w 0x30c152890b0149 0xbac25285ff0912 0x316314876e8187 0x351c15a86db0a35))) (q (q (w 0x12240618b490f26 0xbac25285ff093a 0xf441eb83cb0f22 0x118461a850b0782) (w 0x63c0af86590bfe 0x3b4007849d09aa 0x3b400784a10da2 0x1fec3d4400f831e)) (q (w 0x2362061c7d10c3e 0x3c06180eb865e 0x1d5c0ae876c8187 0x3c3c440ed8f16) (w 0x57622d8a3c8273 0x26f20afc3290f11 0x19542fa86490542 0x1bac45586c30e5a))))) (q (q (q (q (w 0x1f041cf82ff097e 0x1f0c3e687d30ee2 0x31dc3df41658f8e 0x5941978c58831f) (w 0x265c5338a350866 0x12746148c7f02b2 0x143406184d5001e 0xc0410241659906)) (q (w 0x15c4107819703a2 0x1e543c385d90336 0x23e437588c70e4a 0xcac3c8853b17fa) (w 0x6043c285930f12 0x28d42198165065a 0x31fc53383d707b2 0x135461489970a22))) (q (q (w 0x143424e8c83001e 0x2db432241658186 0xe7c2fa874f103e 0x1cbc48384bf0caa) (w 0x1aec35e86bf1156 0x1af20d3c2ff067e 0x10cc19f81b514e6 0x38320d3c1a705fe)) (q (w 0x1df43bf873d073e 0x83c0d3878a841f 0x1e7c35685930f1a 0x1d9c15187b8834f) (w 0x83e17f8c6d137a 0x195421985f50369 0x1af4455872f11f2 0x1db417f820f0d76)))) (q (q (q (w 0x5f4197879f0f16 0x377c3c28789034e 0x5640b2800f09aa 0x69e28680c3093a) (w 0x1e14107c8a118d9 0x201c19882ff1bde 0x1f1c3bb87d9100a 0x3c26a81a71016)) (q (w 0xb4a0d3c15902ca 0x63c328857d0b32 0xcbc47c88ab0e5a 0x12744c785f50f12) (w 0x69c3c88a350866 0x30c641800f09aa 0x37220c7c1650a1a 0x63a0d3c49d0d06))) (q (q (w 0x5940d38c7f02be 0x30c24e8c83001e 0xbfc6f941658a1a 0x1db43c587950f0e) (w 0x19243c28a0d0f3e 0x179410c8cd70422 0x16442c685f903a2 0xf5c51a8987069a)) (q (w 0x57463f81590a22 0x127464181651c3a 0x263a0c7c50d0186 0x14441eb818f10c6) (w 0x387451a815d130e 0x1434061849d02ca 0x140456d415d9906 0xe7c52f416589fa))))))) (q (q (q (q (q (q (w 0x118453384b8831f 0x258c64241a78d6e 0xa960078dde8423 0x47215ac45b1b1d) (w 0x12fc09d803b00d2 0x1bbc47388ab07c6 0xee1cf83ff0a3e 0x1d1a034c7970e7e)) (q (w 0x4763ea87df031e 0x129428483d1034d 0x594061870108c2 0x208440640c382ba) (w 0x30e0618c588277 0x30a0b2c697032d 0x1e4a061c139065e 0x15842fb418f80d2))) (q (q (w 0x254c39681b30ca2 0xbf437388ab120e 0x16641cf867b097e 0x14045868ab6834f) (w 0x170c5a142d389fa 0x1ce444a87150e5a 0xc961fe85990e1a 0x1f2419285fb0365)) (q (w 0x1f440d3843305a6 0x1f343e987c10f9e 0x3ac2a084d50f86 0x69e007815d0186) (w 0x36fa169c3fd103d 0xc9627e8501093a 0x1c5464f833912d9 0xff43868739112a)))) (q (q (q (w 0xf470187148673 0x1a6c11281d512da 0x27142c185370dfe 0xff417e82fb0672) (w 0x1f241cf82f50b32 0x1f343e987c10f9e 0xf610385410f86 0x20440d9892512c9)) (q (w 0xf20eac815101e 0x233c3db403d8662 0x27dc43942258fb6 0x135401e42fb8be6) (w 0xc94061800f0bb6 0x24e201ec15d034e 0x6cc11083fd0672 0x1f043e787c90f0a))) (q (q (w 0xbf63e187cd0fa6 0x1c08f81e705d1 0xce60cb8b95190a 0x35c19dc8a70299) (w 0x64416580f501e2 0x179c28483d90672 0x152c0da864d08ce 0x12044fb847d065e)) (q (w 0xf429a82fd168a 0x3c061815d064a 0x293219cc1a709aa 0x1d740b5834d957a) (w 0x1fa43ea87ef0f5a 0x6cc383886686bf 0x203c3ed8811119e 0xe7c1694385902a))))) (q (q (q (q (w 0x33d2169c3e707ca 0x1e2c3cf8799127e 0xd7c6a68159070a 0x227c10543e78912) (w 0x25cc2c9838505a6 0x15644d7835b0d5a 0x7cc0c881ad006e 0xba431f81d103ce)) (q (w 0x1c12f80870be2 0x1e141af88a907ce 0x14d419284d5065e 0xf642528489168a) (w 0x1a41c2420b95da 0x135409e809b12e6 0x123c3cf43e7826e 0xe1428e86ef0e72))) (q (q (w 0xd7c1f38d4d02b2 0x284424380130f0a 0x82c0028375065e 0x1294576882d07b2) (w 0x1adc5a283390912 0xc9401e853505fa 0x3c061815d034e 0x322c242420b89aa)) (q (w 0x26ac324854b032e 0x1c2c3cb43398c8a 0x1224252835f070b 0x1e140e881d90672) (w 0xcbc454800905d2 0x25cc0c743398a6a 0x4dc26a813d0136 0x19240ca82ca831f)))) (q (q (q (w 0x63c17481e71356 0x381406d80130f1a 0x1472009c0031596 0x20520c7c80f1032) (w 0x362c28e41e78e86 0x63c1cf857f03ce 0x1b9c45589530dde 0xe120c7c1130982)) (q (w 0xd7c0c782e903a2 0x1e140098489094a 0xf441ec8339065e 0x116c2f585e50a12) (w 0xbf41058433088e 0x69c192803d0a6a 0x135400780c302ba 0xf4405180688027))) (q (q (w 0x119c39181c90a12 0x3c6c589ab0c9a 0x2e5426a853503aa 0x1a63c6856d026e) (w 0x4de3f28c6d104d 0x11d40c7c1bd0ab1 0x2aec2fa85f10c8e 0x147437c86c3026e)) (q (w 0x15b417582dd1b16 0xd7c0ea84a50912 0xbac0348489094a 0xcbc3c281470296) (w 0x4c1858307032e 0x574192853505fa 0x69c26a800f0186 0x129454a4013807a)))))) (q (q (q (q (q (w 0x25b467a87150eb6 0xe7c11083fd0b32 0x1f043e787c90f0a 0x1a63e187cd0fa6) (w 0xbea0a3c20f12c9 0x1c54699414b908a 0x14403382d311ce 0x22a40a5819703b2)) (q (w 0xa546118a0f06b6 0x1e345fe83d90f26 0x376426a832500d2 0x13541928069065e) (w 0x147c45c811c8297 0x1e4c47482d2823b 0x3534028815900ce 0x97c17382e510e6))) (q (q (w 0x308c1ad84750be6 0x2ff4197878506be 0x1b4a0eac4a50912 0x122408987931b16) (w 0x2e1c10c89ae8417 0x156c620855d002a 0x6243cc83fd0aa6 0x82c6a681590f26)) (q (w 0xdd4197878506be 0xc9426a81d5000a 0x12942448bfd07b2 0x31b44b287de83ab) (w 0x1b0c39781370f32 0x362c28e86f90de2 0x129424487850f26 0x1a40a581d505d6)))) (q (q (q (w 0xf400987310a12 0x3c26a81a7064a 0x1e440618e0102ba 0xcbc62c800f02be) (w 0x27fa007c00f0f12 0x4e2009c45b08c2 0x34ec007403d865e 0x2d144d58c16801f)) (q (w 0x3a034c45b08ce 0x190c412400f807a 0x2a9427f833106b2 0x4e400785390cb2) (w 0x1db40b0873e807b 0x4de30f87868187 0x15da0a5c0c10f2d 0x1ffa0aec5a3036e))) (q (q (w 0x70c5a7415f893a 0x1a6230806882c3 0x1d444cf811d0fb1 0x30da08ec6ad02c6) (w 0x69e0cb857106c2 0x724051811d0f25 0x26ac61b84890e46 0x6143c285ff0ada)) (q (w 0x14ec16e88e0823b 0xf640d38bb3023a 0x1974184830d07a2 0x1a461a850b05d6) (w 0x57c2ff813909aa 0x1a6152800f11b2 0x4c08ecadd1869 0x3c46c85ff0272))))) (q (q (q (q (w 0x116c08e41a78d12 0x26ac16081a7036a 0x57c03484a50d22 0x3c46c85ff0272) (w 0x162409782e880d3 0x37ac1a58c8101c6 0x30f42238217176a 0x22cc32283230722)) (q (w 0xf42ff8139093a 0x3c46c806905c2 0x1f6c39d8224823b 0x267c67b87e0825f) (w 0xd7c356812f02c6 0x1cec472412f8912 0x1ecc3ed880d0336 0x15c42e8415f8d5a))) (q (q (w 0x15745fc812e82c7 0x164c6c6815e825f 0x30dc0e480a30d5a 0x6140b18161025e) (w 0x26ac24484a5129e 0xc341e883d9032e 0x142c175865d0612 0x4743448013186a)) (q (w 0x4e426a83310f0a 0x2364034803d0bfe 0xf609c8329001e 0x1dd407880f50675) (w 0x23844c6825f187a 0x33642dd853b0406 0x2bb4322856b0ade 0x1e62034c5ff061e)))) (q (q (q (w 0x1ab43c587b70bde 0x4f40a18bf912e6 0xb04391878505d2 0x16240cb833104ae) (w 0x165c03482e10b56 0x157466c82a11352 0x19142b78503191e 0x1b442ff850715da)) (q (w 0x140c5a38329061e 0x236401e85070a0a 0x4e4197800f0272 0x27fc00985ce801f) (w 0x1894414403d801e 0x18643de40698c3e 0x2b62034c0690f76 0x2eb208ecbdd161a))) (q (q (w 0x9bc55f85650b62 0x4e64c5803c825f 0x23da09ec28f10f5 0xe7c384414389ba) (w 0x58611b85b282bf 0x191432686031259 0x31d408a856f03fa 0x169c66b85d4822b)) (q (w 0x70c4e085d882c7 0x260c08a419b8322 0x13ec27f89971166 0x69e33b8bc2822b) (w 0x22c20dac1f10e09 0x2bb45c741d58746 0x25bc458840b00ea 0x80e7028b8e83e3)))))))) (q (q (q (q (q (q (q (w 0x1852105c2ff0ca9 0x83e50f8d0304fe 0x268210bc053029d 0x13bc08e422589da) (w 0x123424886ca823b 0xe7c0e98bba84af 0xa9644b8520852b 0xf92169cc6d149d)) (q (w 0xf92170c6bb11ce 0x1d41f742e5913e 0xbee06f88fc85cf 0xbf6229847106a1) (w 0x2f220dac1b90369 0xcbc14841b981c2 0x226a148c649053e 0x30f42ba432589b2))) (q (q (w 0xcee22289d08673 0x68c2b482b7039d 0xd2e3058a1e839f 0xd4652581fd1391) (w 0x367a152c2a51225 0x28a4148435f9b46 0x1214240864d0716 0x4421b0c4a50576)) (q (w 0x28a1c2c14f105a 0x16421c5c109105a 0x1d468c43d987a6 0x53c07f80a287cf) (w 0xe5c01b43fb80be 0xe5e249851c806f 0x10de1c78389134d 0x4a609480b70775)))) (q (q (q (w 0x287a229c41306a1 0x2802238c56517e2 0x1f4028448f989a 0x12e61d889d7009e) (w 0x1912260c29f0669 0x1742191ca1f0646 0x265c525450d932e 0x146e59a80a48a23)) (q (w 0x23b45078b1d0a7d 0xd2c28845538ae2 0x225428b851e8a23 0x8b43d189130d82) (w 0xfcc3a487e91c1e 0x1a5c675851104de 0x1f540cb85b106a2 0x287c30685530696))) (q (q (w 0x65a288cd030542 0x1834288894106a2 0xd2e50f834b0aa6 0x19142d885cd1641) (w 0x2e4a288c5d10c9a 0x144228bc5110ae2 0x18843ca4511946e 0x32042afc79b0aa7)) (q (w 0x31e28b8511018e 0xd2c06381950149 0x1b0444a8680818f 0xbac4b9878b067a) (w 0x31c20b841307e6 0xa8468689408697 0x6da1a5c0c70696 0xd2c052840f0b62))))) (q (q (q (q (w 0x333c28d434b818e 0x31e063834b09aa 0x884542434b8f1a 0xee45ee84a88a23) (w 0x145e26b851c8953 0x28a28dc5690bad 0x53a20ec05f083a 0x11a406945618192)) (q (w 0x15f613d8acc81a7 0x1a4215fc2bf1a49 0xe8c600458395e6 0x161642e83ed07de) (w 0x182c5298b550c91 0x13c6278835706aa 0x22cc2c4c4af0fc5 0x14822d3ccc90b3b))) (q (q (w 0x18342dd45b387fa 0x5cc25445bb832a 0x170e4c5852c8953 0x2dba2e6c3cb07d1) (w 0x173e1f683ef0712 0x22e265808b099d 0x1746504849d0271 0x23400881030065)) (q (w 0xe6c2ac83ef037a 0x15ac1b285310c9a 0x9643cd4011895a 0x10542578aac8067) (w 0x884104408d9972 0x9665c1834a8207 0x280a1a5c38f0861 0x77c2ca45d78cea)))) (q (q (q (w 0x10e44dd41df8766 0x17de1d789488bdf 0x2aca2fdc6d70b8d 0x175c636460b8792) (w 0x1836015810c8baf 0x109a31ac16f194d 0xebc4174639937e 0xfde1fb86c48ca3)) (q (w 0xa3232cc11f0299 0x2b8c072428d905a 0x2284674465d893a 0x8844b64671867e) (w 0x298c0bb8ce08ceb 0x24fc2e2467797ba 0xf62340c7990f3e 0x2bcc07243d98792))) (q (q (w 0x79c6e9468395da 0x2d0c342c7db1022 0x1a6e22e844e8d13 0x192234fc6db1431) (w 0x192235bcb8d0d36 0x314c3c9465d8cba 0x25cc09182168d8b 0x2042365c159129e)) (q (w 0x25ca367c75115a6 0x14fa369c1590132 0x1b5e616896f0766 0x15600180551af1) (w 0x1a063cc82210d01 0x1cbc32b8041127d 0x1b9e26e8caf0d7a 0x1e4c2cb84a70a19)))))) (q (q (q (q (q (w 0x296c32b8a1f0aca 0x82c17f85f50dce 0x1cbc3ce878b0f2a 0x137430e86270d7a) (w 0x340c231891c8417 0xb4c3cc8565157e 0x32bc23788c50082 0xa84327833f0432)) (q (w 0x18743ce89bd05fe 0x82c3c586270f2a 0x2afc25582ca8417 0x65434b860114ae) (w 0x22bc1a842cb8322 0x14363158c0688c7 0x1e22373c2b31a45 0xf241f7450d8a1a))) (q (q (w 0x35c451046eb87e2 0x371c6da41af835e 0xdbc524843b1282 0x111c06f84868de7) (w 0x2bcc30646ff86de 0x10e4607460d8576 0x2bb43ac470186aa 0x2bb4063470586b2)) (q (w 0x355429d470987be 0x23ba385cc1d0886 0x36b44a7472585ce 0x8ec161834e8e67) (w 0x1cf6061878a8e77 0x17b23a1c35715f1 0x103400845ed8bfe 0x5ee0bd873a8023)))) (q (q (q (w 0x73a39dc3571481 0x23cc6e641cf847e 0x1d261aa8df68e8f 0x4a23a8c3530ee9) (w 0x64402a4129800e 0x1d661aa8dc880ab 0x66a009c3550025 0x2d2412c419b8396)) (q (w 0x96600187248397 0x18e21fdc16f07f5 0x37144e8463986aa 0x4be0ca812e8e4b) (w 0x18e2159c2b319b5 0x364306463986ae 0x1c961b787248c1b 0xbd21b0c0dd06c1))) (q (q (w 0xb2c48d42f589ae 0x16ca165c26f1392 0xf5c640475b912a 0x217460646638cc6) (w 0xc6b38c148ebb 0x30cc6168c4106de 0x20bc5cb83ec8ec3 0x1d9e2f2847c8ecb)) (q (w 0x14b23b8c5e51491 0x44c650477582f2 0x22323bbc4c5097e 0x93c3ca47798b32) (w 0xede1e483b6849f 0x148419f821f0e95 0x1ad435788950d76 0x203c5f288048e97))))) (q (q (q (q (w 0x1df657588230e9e 0x1f1c10f84d7133d 0x1df43e487d30e8a 0xbdc2f8474b8e96) (w 0x1dac26b875e8efb 0x11bc290851f0916 0x18de30086368ebf 0xe5e3c983970f39)) (q (w 0x4d4098803f02ad 0x7fe0ff81508263 0x1e243cf8bcd0f15 0x18cc3a6476b8f22) (w 0x111c12f85f28c67 0x1e861cd885e8eff 0x253a3d1c0450269 0x1e723d4c15902a6))) (q (q (w 0x2cec64f47ad8c36 0x316062877a8f63 0x1dee66582011445 0x1ece2bf8bb707c5) (w 0x1e245ec81d315ad 0x1e623dbc78d0f22 0x1dac114c78b0452 0x1ee606b8da68ed7)) (q (w 0x2fa3ddc84707b5 0x181c18d40bf81ae 0x4c609881508637 0x17242e283fd1071) (w 0x134422684d28f7b 0x1efe17989ec889b 0x16362c68c910b29 0x271a2cac3b11b29)))) (q (q (q (w 0x1f0e04f809d02de 0x2fc40088baf0a51 0x1594209874308e2 0x11844168bb888e3) (w 0xd641a481968e87 0x1f1e1da8ac48693 0x1f562d5890b1901 0x2bb23ebc603107d)) (q (w 0xed44a147d98752 0x1f76522844313ee 0x181c5f68dc10be1 0xfe465547e1832e) (w 0x1e721fcc51d0a42 0x25e23f1c757055e 0x1f9e1b189411b8e 0xc16182830f01d9))) (q (q (w 0x19da3f4c1271109 0x6a233bcccd0842 0x32432c408d811a 0x195c4a282d88353) (w 0x163c15d879c8cb3 0x109431c47eb9a76 0x23344be8415191a 0x74c673463994c6)) (q (w 0x248c3c2873f12e6 0x1fb63c580671646 0x111c37f853b0be5 0x2f7429545f384ba) (w 0x2f0424f896712d2 0x56406181670eae 0x74c10f87ed126a 0x2c8c49187850e7e))))))) (q (q (q (q (q (q (w 0x25a2295c33700ce 0x30c0b38bdd1782 0x14ec47047ed8e7e 0x1e7432a85410f3e) (w 0x62c176826b033a 0x19a4354869504a2 0xb6412680a70002 0x34357872f05aa)) (q (w 0x24d461c86bb0d7a 0x176c0e9821f067e 0x1cfc3f68a4f0f2e 0x626a8039050e) (w 0x1e7c3b682690285 0x262c4598bdd0f22 0xe63c4879703a6 0x14c41ce81771c29))) (q (q (w 0xd8c6f283eb0f22 0xe41a983550936 0x1e5c2f981d31246 0x105426a832f0f12) (w 0x2dd201cc3330f0a 0x368460680090dd2 0xe620a80390082 0x2f6437f852b1acd)) (q (w 0x1e2c24e849518de 0x50e19787890656 0x116c0998dc71161 0x20c5c36f1492) (w 0xd646e883d70b22 0x9641b188b317ba 0xcbc3c4832b0f16 0x248c591883b0266)))) (q (q (q (w 0x2dd40dc80090092 0xfbc1e589708003 0x2128c13307da 0x34ec637849d0e92) (w 0x374429542698082 0xcbc2f9878b0f12 0x80a135c7970656 0x18a424e87950316)) (q (w 0x9a4135878711b2 0x262c0078bdd1166 0x14ae3a4825085db 0x103441689871491) (w 0x31bc1b7896f07de 0x43c3452b8a56 0x2e9c4fd87950c52 0xd4c1aa840d0936))) (q (q (w 0x6295826905da 0x17d419581591bcd 0x19143c388cd0542 0x1e5463786290c9a) (w 0x318c6308df10eda 0x13a4277879f0936 0x3c276898b09d6 0x26f2000c4d50002)) (q (w 0x9a63c5876d01da 0x10d437e83f707c1 0x6cc25f853708e6 0x9a42778791073e) (w 0x1b0c47388ab0e72 0x17d454987370e5a 0x1934322879f0542 0xdf433e856b11da))))) (q (q (q (q (w 0x2f6431384d50bb6 0x29543fd41b38656 0x1e7c3b6839f0b32 0x262c4598bdd0f22) (w 0x9a425681b284d3 0x23407641b397b2 0x82c3c281590186 0x1e443cf876d1816)) (q (w 0x444c588b317ba 0x1e2c0d9878d065e 0x231446a80410656 0x1e64000878f049e) (w 0x1d0c58c81968003 0x4373856508c6 0x15943a18af68023 0x4424e8d7c8083))) (q (q (w 0x12042a78290811b 0x6ce06e82bb090a 0x22ac39785e10ff5 0xb4c35d86bd0d5e) (w 0x2bd46be81b301da 0x1e6c0208799011a 0xbfc4c587910022 0x2f743b6832b0f16)) (q (w 0x1e72008c8b30f3e 0x62c5c7408d8c32 0x2354007814315e2 0xbfc008808d0f36) (w 0x1e7c4c5832b0f16 0x465ee876d1166 0x191400787711711 0x117c46288d90e86)))) (q (q (q (w 0x50e008898b0002 0x30c07684b11971 0x50c33f40c382b2 0x50e2af80118022) (w 0x4e20c5c2bb15c5 0x60a105c49d111e 0x93c3f5800f0072 0xd1c3c582ff1a76)) (q (w 0x1db4459879f1316 0xe60a1801117ba 0x180430185710691 0x50c01c86490c9a) (w 0x228c3c540398a4a 0x13542fc81610432 0x17d43018571032e 0x1db43cf86490c9a))) (q (q (w 0x14940ac88b317ba 0x4429d873106b2 0x58629380390286 0x17640cb82370f15) (w 0x17d432086031466 0x9ac62c42698542 0x9a452e800f04a2 0xd641eb81610336)) (q (w 0x149c01c853b0e62 0x1e7c4c584d502b2 0x445ee876d1166 0x82c12740398286) (w 0x4463780110072 0x1e32008c1430002 0x13ec12d403987ca 0x32043cd416189fe)))))) (q (q (q (q (q (w 0x82e178876c8337 0x422128c39f07c5 0x26aa12dc10f04fa 0x12c468142698bfe) (w 0xbb602483dc84fb 0x99405c80af029d 0xd2611085c6815f 0x2e3a1bec4890a2d)) (q (w 0x215445883ef0092 0x1dbc195877287c7 0x3a153c2a7055e 0x1463d43f792d6) (w 0xa9e1538754886b 0x9be13783d31391 0x226c3cb81ef0f15 0xbe427384051272))) (q (q (w 0x2245e2879f0f32 0x2a02202c7930eda 0x117e665869104d2 0x1202239c5391b65) (w 0x335227dc43b0932 0x35ac52145258a0a 0xa2e0e9828a8a4f 0x14ae5aa843706b1)) (q (w 0x262a2a7c4431421 0x1dec22f455f8b12 0x1a444c18cee88bf 0x33b22e3c5ff0b06) (w 0x190c1ac45d9839a 0xcac34345e197ce 0x1906705873e8bf3 0x9d45f68bab15e5)))) (q (q (q (w 0x198a32ac76904f2 0xf2c4fc46638bfe 0x27e234ac82d0cd3 0x1a5432f83d3079a) (w 0x9942c186910bfe 0x1e4a2ffc0050caa 0x1e943cc873f173a 0x14ec6328abf12e6)) (q (w 0xcac3238a5d0aba 0xd5c15d83331b36 0x19561d283a30912 0x179c34aca1d049d) (w 0xa7c4fc86550d53 0x313a32ac0d90576 0x93c1758b8b0ada 0x25cc3c28d9b0e96))) (q (q (w 0xc19981e90656 0x189c40e46e9865e 0x2f6c52c8d308dfb 0x191c512855d0dfa) (w 0x44c2f585e9143a 0x1e3c3748b3f0996 0xcbc2ff824d0f0a 0xfcc06c829f04a6)) (q (w 0xcac12482bb12e6 0x1ba61998d9b0f4a 0x78c32381911629 0x27a42c88aa3194a) (w 0x25041ea83d30dd2 0x122432a840b0792 0xa7c199832f0006 0xd5c1a982bb01b2))))) (q (q (q (q (w 0x1ba61d289e88cab 0xa7c32a86a90c91 0x1a5232ac2bb01b2 0xf644fc46958a7e) (w 0x6540f18695074a 0xc002865504ca 0xaec19980d9053e 0x1aa41324655865e)) (q (w 0x1954579864904f2 0xaec06c829f000a 0xf443344265865e 0x18340a2810e84f3) (w 0x3641ac85130732 0x19242338af30576 0x99413c8af30c9a 0x364197829f0bfe))) (q (q (w 0x11ac1ac41458576 0x434132cb730c92 0x3640d786eb15e6 0x6ac00d83330576) (w 0x51400a80230342 0x1f2c1d0881c802b 0x1fe43fb8627101a 0x15945c540238f1e)) (q (w 0x516580879e821b 0xa34481893d0969 0x541ef832b018e 0x6840a287888343) (w 0xcf410c82eb0f32 0xcbc6cd88670682 0x243a0a2c3330f0a 0x2e2c2ae8b8707e6)))) (q (q (q (w 0xccc3c28d9b0442 0x6be08687988343 0xd6421f86010be1 0xdcc00c829b0dd6) (w 0x1c4a146cb8b0ad6 0x1e6411081a103ce 0x25c04a820505d6 0x260c25589050d0e)) (q (w 0x13c432485b70912 0x28b42f88197051e 0xfcc1ac843f0c02 0x243c37580251b36) (w 0x2e2c2b6856b0656 0x6ac63381e90f0a 0xccc197800306e6 0x1d4a012c28d021a))) (q (q (w 0x35cc3a2874f0742 0x1f3c6988d08812b 0x133c0898793012a 0x260c25584610d0e) (w 0xa3c27886490912 0xd6421f86010be2 0x25619586ad065e 0xa7c1508a850f31)) (q (w 0x101c2f580150d0e 0xe8c4fc84cb07e6 0x1ab46cd809504f2 0xa3401280790a9e) (w 0x287419583330f0a 0x319c2ae810d0ad6 0x965c583730356 0x65405740959afa))))))))) (q (q (q (q (q (q (q (q (w 0xf641ea829f03c6 0xd6435384a50312 0x25421c8acb093a 0x640968adf10a2) (w 0xcbc4d3807900fe 0x9429f89470382 0xdcc0d5832b0006 0x2e2c086856b143a)) (q (w 0x2b2c3928dc2804b 0x2560d580031362 0x2804218807907e1 0x5425a8357077a) (w 0x2e2c2b583730006 0x2be0868025012a 0x357c39c89c50f2d 0xcfc49a81af0d76))) (q (q (w 0x1e943bd815505d6 0x1e14129819701a2 0x14d42b68333053e 0xcbc6838d9b143a) (w 0x56413c84a7004a 0x1a9c19588f10306 0x18fc0c58005021a 0xe7448780670806)) (q (w 0x260c5de89f9079e 0xdcc0d58c67015e 0x2ef448780191716 0xdcc0d58c67015e) (w 0x2c143af8814815f 0x1c7436188950ff6 0x157411085c90e3e 0x1e143c78d9b1716)))) (q (q (q (w 0x5419586870666 0x1e640868025012a 0x55608680af0d22 0x15740aa82a11509) (w 0x88400a85f91716 0x25419987851b36 0xa7a0aac10d004a 0x243c32480190bce)) (q (w 0x6860578a1d0356 0xef41e5877b0d01 0x6ac633855d07d6 0x241c5068b8b06e6) (w 0x68415088670d7e 0xc6cd815507e6 0x542fc83330f0a 0x7a60868025012a))) (q (q (w 0x21240f4806710e1 0x68415088670d76 0xcbc110815507e6 0xdcc0d58c671b36) (w 0x542fc83330f0a 0x6bc0868025012a 0x14a413c8a0082ab 0x56454281ae8343)) (q (w 0x1e9403184fd0a5a 0xa8403f8c3f0492 0x1cec1de864907e2 0x105409984070c02) (w 0x2c4c0cb81a107e6 0xcac63380af02aa 0x15742b683730356 0xcbc0018d9b1716))))) (q (q (q (q (w 0x1e3c657810d004a 0x960868025012a 0x943ca4063849e 0x18c24e81b880ff) (w 0x2be00c893a812b 0x341c068814f04d5 0x14ec511832f142a 0x2dfc1e683cf171a)) (q (w 0x12844c381890746 0x30344fc8aed094a 0xdc44c08c2717aa 0x1403181b901c2) (w 0x18e04a80250656 0x18c2048aed0371 0x436313880c81a3 0x17e437c86c30289))) (q (q (w 0x51604a80d1002a 0x148424586270ec5 0xfcc012810d028a 0x542fc878f00c6) (w 0xf1a0a2c09501a2 0x55624486490c02 0x31142e58a231039 0x18043a68cef0c8e)) (q (w 0x1b0c5128caf0c4e 0x55408685210df2 0x17e44a081450542 0x1e3c19980150f0a) (w 0x105c068832f1b36 0x254012806307e6 0xbc466c876c80c7 0xa8417587890ed6)))) (q (q (q (w 0x1be43618341067e 0x18c3d2832b0a42 0x110c0dc8489040e 0xcbc3c780e11302) (w 0x213403f81eb0c4e 0x309c3ae406380c6 0x18c012824f01c2 0xccc3c280950f26)) (q (w 0x12940dc40259b36 0x25401285f9002a 0x961588d12802b 0x2e1a031c9411b61) (w 0x3844c0407f8442 0xecc0278590812b 0x2dc05986d481a3 0x7041c78dd48167))) (q (q (w 0x25bc1b788b1008a 0x35c4242410d875e 0x5644ca8530828b 0x253c076849f0e7a) (w 0xcac07680dd02ab 0x15c02780508313 0x15e03a89d7074e 0x14b20d0c5890b85)) (q (w 0x196a0d7c52f1986 0x37743cc41c19a5a 0x25744c885f083d3 0x81644b8b0083d7) (w 0x9261f98a090d9d 0xd641c387671531 0x23b41ac8a9b14a2 0x9bc5768a57143e)))))) (q (q (q (q (q (w 0x8dc19a426b8aca 0x2a740e18197045a 0xa1c19a42799a06 0xafc293428d85a2) (w 0x1d0c5a58539051a 0x9e425084970aca 0x18943cd82d104d6 0xa36143862b0f1e)) (q (w 0x1594146863d0aa9 0x1e3c312879b04d6 0x1562146c2870c56 0x9cc2f88475042a) (w 0x8b40cb8603157e 0x9ac13c828d0462 0xa1c315878f0aca 0x85616886250f36))) (q (q (w 0x2dba116c6eb06b1 0xfa41f18de90c86 0x375a118c00f06de 0x3c1188941105a) (w 0x187c10a879c84e7 0x9e624e8530842b 0x192210ac21516f1 0x10ec30084810efa)) (q (w 0x78a158c359051b 0x16940b185d50426 0x58e2048cb5074a 0x12744cb841f1b01) (w 0xd5424b8d8083c7 0xdc66fc89fe8427 0x8b21ccc6d11869 0x1df4325422d86de)))) (q (q (q (w 0xd6431b847c879b 0x94c65e43cf95da 0xf665cd851e84a7 0x260a20fc1770c71) (w 0x262a235c52d136a 0x122e66384eb0e36 0xa92253c5f71aa1 0x5ae0b582af0926)) (q (w 0x6ee0e381bb0ab1 0x272a152c49d0d15 0x10ec1b8417f82fe 0xabe36385290cda) (w 0xf8a249c3550fcd 0x12d620984ab86de 0x58622f816111d9 0x14b2278cc631315))) (q (q (w 0x10a458045278a06 0xbdc326442985e6 0x13c6278800e85ef 0xf446e782250855) (w 0x10ae633879a844b 0xac22dbc6630f35 0x17c5fb42b195da 0x37c22e1c40b0dd6)) (q (w 0x13ce27b84f315da 0x123a2e5cc1d0f35 0x265c666448f89da 0x13c402044fd89fa) (w 0x13b426741398272 0x2ed4671846a8be3 0x181c18945f78302 0x3c630898a8627))))) (q (q (q (q (w 0x17fe564879a8bf3 0x5a2303c8890f35 0x288a306c159156a 0x10d43cd4639801e) (w 0x123e27f848e886b 0x32e40d0800f1991 0x62446c41a1893e 0x1804324463d91aa)) (q (w 0x6842998c9d191a 0x564000863d0962 0x190e64180108c7b 0x3b40ac84b10a61) (w 0x195639e894f084a 0x56432a81a111a9 0x18f44a780ed0e7a 0x6864a780ed0e7a))) (q (q (w 0xee431ec0111991 0x195602e81968773 0x1cfc3c4816703d1 0x59e3ab878b0f3e) (w 0x27820f4c93f0f3d 0x2b7c6ae465b80e6 0x77c25346638762 0x19a611a859283bf)) (q (w 0x1e5a336c5390fad 0x2d1429a87890e82 0x14543628443183e 0x1464462879f0cda) (w 0x1c5438e8739112a 0x157419583fd0f7a 0x64c2ba866d0912 0x1e6415f8cbf072a)))) (q (q (q (w 0x18ca221c78d0432 0x90619582410aca 0x15d4221866d0625 0xafc65f83950482) (w 0x23640c9878d00d6 0xa943c943958656 0x231415f8cbf0326 0xe5437d82bf0482)) (q (w 0x252c3c6806b0656 0x1ae195867f0cd2 0x1e6a120c6030f35 0x176c30942a58a72) (w 0x110e439879a872b 0x1e6a28cc5db0a7d 0x17ac3cd45398bce 0x17962f2879a8a7f))) (q (q (w 0x113a131c5db04c5 0x18143cd444f8bb6 0x10ee21d879a8bcf 0x1e6a21fc43f0f35) (w 0x176c22844418882 0x1126224879a88a3 0x1e6a223c4470f35 0x176c13345e98bd2)) (q (w 0x17ae300879a84cf 0x1e6a12fc25f0f35 0x25ac3cd425d84ba 0x14f62ed853c8c03) (w 0x1e6a301ca2d0f35 0x29b43cd46058e76 0x18ce2ed8a968c27 0x1e6a334ca570f35))))))) (q (q (q (q (q (q (w 0x2a943cd467f94e2 0x1a2e421879a8d03 0x1e6a042c0850f35 0x176c57b46918e62) (w 0x1a9e2ed8ad88d2b 0x1e6a354c82b0f35 0x176c58746fd9672 0x1c762ed89a08e37)) (q (w 0x1e6a398ca5d0f35 0x2c4c3cd473b96ea 0x1d265f1879a8e8b 0x1e6a3a5cb9f0f35) (w 0x176c4bd474d974e 0x1d4e581879a8e9f 0x1e6a3aacc210f35 0x176c57a475d93e2))) (q (q (w 0x1d8e2ed89148ebf 0x1e6a3b3c8e10f35 0x2cb43cd4769940a 0x1dc6594879a8edf) (w 0x1e6a393c7270f35 0x30dc3cd47739556 0x1ef660c879a8efb 0x1e6a3ebcc130f35)) (q (w 0x318c3cd47e798fa 0x1fb64d6879a8fd7 0x1e6a3f7cc870f35 0x33643cd47f19996) (w 0x1fe650a879a8fef 0x1e6a3fdccd10f35 0x176c1e347ff979e 0x7de0fb879a878f)))) (q (q (q (w 0x1e6a400c5db1ac1 0x1d643cd4803992a 0x2016597879a8eb3 0x1e6a403cda90f35) (w 0x259c3cd47258e4a 0x202e2ed8a469013 0x1e6a406c5db188d 0x176c034480f9b66)) (q (w 0x3e007879a80d3 0x1e6a408cded0f35 0x34543cd4813948a 0x20666f8879a902f) (w 0x83a40ec5db1311 0x176c097420f8bb6 0x207e5e5879a825f 0x1e6a2f6c5ed0f35))) (q (q (w 0x4543cd482191da 0x208e5a5879a822b 0x1852412ccbf0f35 0x160c3cd46158bb6) (w 0xafe15f879a8b07 0x1e6a373c6e70f35 0x176c30842cb8596 0x1ade2ed86b68c23)) (q (w 0x1e6a231c4630f35 0x1c2c3cd46f38de6 0x1b5e2ed86d68e17 0x1e6a34dc5db0d35) (w 0x18dc3cd46ff8dfe 0x209e5bb879a8c6f 0x1e6a226c5db0899 0x1dec3cd40018002))))) (q (q (q (q (w 0x1ede3db879a8ef7 0x1e6a3eac7d50f35 0x1f743cd48299656 0xfde1fb879a8fbb) (w 0x1e6a18dc31b0f35 0x176c0a1426984d2 0x1f1e3e3879a8287 0x1e6a2f9c5f30f35)) (q (w 0x1f843cd477f8efe 0x9ce139879a8fc3 0x1e6a292c5250f35 0x8c43cd45c78b8e) (w 0x1062ed80408463 0x1e6a129c2530f35 0x17843cd447388e6 0x7ae0f5879a8bc3))) (q (q (w 0x1e6a1e7c3cf0f35 0xf343cd41e383c6 0x117e22f879a879b 0x1e6a146c28d0f35) (w 0x13ec3cd482b9346 0x9ae135879a89f7 0x1e6a41ccde30f35 0x153c3cd42138426)) (q (w 0x4762ed811c8a9f 0x1e6a157c2af0f35 0x5843cd42b5856a 0x13c6278879a82c3) (w 0x1e6a112c5db0449 0x13cc3cd42b18562 0xc4e189879a89e7 0x1e6a2edc5f90f35)))) (q (q (q (w 0x29a43cd45f98c72 0x6860d0879a8c73 0x3322336c66d0f35 0x12cc66e455f8abe) (w 0x1e6e0d988868967 0xd8615d8361094a 0xeea41fc95f089d 0x130c16c43bb9ad2)) (q (w 0x45e08b84dd05f2 0x287a0d3c1a70d99 0x14ec3fc42f995da 0x4d40a944c38dce) (w 0x64c15946cd815a 0x75e2da81d68567 0x26a2dac3531ab5 0x2e0c213484381fe))) (q (q (w 0x26ec1ac87dd092a 0x204c3f58d690792 0x26c15c87228793 0x2e42e947238132) (w 0x21460fc8320908b 0x17ea166c27b0599 0x18e22fdc599073e 0x22f43ba48558962)) (q (w 0x1034466477582f2 0x5e43ba8bdd0a02 0x1ff4034800e82f3 0x217e625852c8eeb) (w 0x1af635e872f0ca5 0x2f72431c4ef001d 0x85469e44af895e 0x66c0fc8aa090d3)))))) (q (q (q (q (q (w 0x2cc22d8c5b10ef6 0x1dea211c56f0846 0x1740514115822a 0xca443442398472) (w 0xcac20c48738f0e 0x2bb42b5882090f7 0x21ec5bc88d7118a 0x141c1ac832b0f0e)) (q (w 0x30c461145058a0a 0xe2461548858006 0x140c28286868713 0x10844668d748a0b) (w 0x56427f814302b6 0x351c3c944218a0a 0x1086282842109ff 0x1082282c87b0e79))) (q (q (w 0x253a210c5050b3a 0x1cca282c42110f6 0x241c2e2459d8be2 0x17c663682210d7e) (w 0x172c40780b50fd9 0x1d843da40b58eaa 0xa601481068e67 0x1f966e889750fc9)) (q (w 0x56a444c4d5193d 0x25ca0bfc73d02fe 0x18846b4488d9242 0x157426a83d8911f) (w 0x21343b5882108be 0xcbc21d8db50f32 0x11dc23d888f0c42 0x1e1410f80090092)))) (q (q (q (w 0xcac3c5873f02da 0x2c8c3fa879d0f2a 0xf661278019016e 0xbc43cf87f70ed9) (w 0x74c49a82eb05e6 0x32741978bff0f12 0x5b410f8d7511aa 0x394195878b0e7e)) (q (w 0x1e1400c80b700ce 0xa5c4008648911f 0x2f040b5879d021a 0x12445883f30e7e) (w 0x11dc3c2878b0012 0x2c8c1ec8019111e 0x1a92086c32b016e 0x2d4c0cc87990aba))) (q (q (w 0x1462352cc2d1712 0x5ac3ce86a5021a 0x12445883f31782 0xf6400c888f0012) (w 0x1cfc195878b043e 0x19c05b8b230f0a 0x1dac14b8cfc821b 0x4346b4832f0de6)) (q (w 0x2f041f9816b0f3a 0xf6444784771162 0x1cfc195878b02da 0x2c8c3c280090092) (w 0x2352086c0b70032 0x2fac225845d1682 0x5446a416b816e 0x432072c0b701ca))))) (q (q (q (q (w 0x1e4c12c83f110ba 0x10fc22a83b10666 0x5b66ba80e502d6 0x87c617811310fd) (w 0x74c1d8873f021a 0x31745ff83330f0a 0x16543b682f10f26 0x35d4127816d06ca)) (q (w 0x1e24195878b02d6 0x5b60728455065e 0x10fc0b680750b09 0x39422a824f02d6) (w 0x17ac662416b9aea 0x9f45d8818b0002 0x35d446a8c9d02d6 0x2dc12780e501b2))) (q (q (w 0x44249800081cb 0x4cc2558c6f1412 0x11dc05b81b90012 0x36f4319416b81ca) (w 0x2423d813302d6 0x2dc07284770372 0xa8432e87e282d7 0x1e742ae864482db)) (q (w 0x8a40b68619150a 0x14a41f984150c82 0x117422d86c70f32 0xcac3c5816b0876) (w 0x39423b81b901ba 0xa64324416b816e 0x287c21880750dae 0x18643ca879d0956)))) (q (q (q (w 0xd5c21d845d0c42 0x6e4004816b06aa 0x5b60728477016e 0x36d213ec85d05cd) (w 0x1d9a173c49310c2 0x31bc29d8cfd0526 0x20841af879c87b3 0x12ac19983910f0a)) (q (w 0x9f4426816707b2 0xd642278797065e 0x1e2c1d383b10766 0xcac0b586870f26) (w 0x5b4173879901ba 0x2dc23b81b90012 0xfc20b3c0e508f6 0x59c0b58793021a))) (q (q (w 0xfaa086c0e508f6 0x4340b5c07510ba 0x11ec004816d02ce 0x2dc07284770372) (w 0x77c0e98d3681cb 0x43629e86210f96 0x14644db843f06b1 0x156c4a380af0dd6)) (q (w 0x1340a741678032 0x5bc10b416d8086 0x77e3d387c48373 0x1f0210bc7a5067d) (w 0x1eba13ec7e51ba2 0x8400f816701ca 0x59e07280b701ce 0xfc41de842b0f5d)))))))) (q (q (q (q (q (q (w 0xc22583570032 0x840b38451003e 0x6607280b701ce 0x34ea00fc171029d) (w 0x2dc425402181ca 0x6423d83f102cf 0xef45f48732877b 0x146421c847b01ca)) (q (w 0xef601080191ad2 0xec45e38c2d0f69 0x3946b48519077a 0x31621dec0210032) (w 0x26dc11643d981ca 0x11dc1f18bc70406 0x191446b420388f6 0x8b41c88b530bca))) (q (q (w 0x192c46b43eb8876 0x6b60d6854d037a 0x34d44b282eb05d1 0x32243978c530f3e) (w 0xf4c1e8871711ae 0x26dc2ae83590b92 0x14fc2f281ad0ab2 0x11c3c28c33178a)) (q (w 0xfac03380451646 0x21743cc82030006 0xef405b843b1282 0x843cb80e50f0e) (w 0x11dc1f183f30f26 0x106400c83d908f6 0x5b44a7402181ca 0x36bc1ac416d82b2)))) (q (q (q (w 0x1d40b583a70086 0x106421d41ad90ba 0x3940b383ef0266 0x59e010801908f6) (w 0x96409980690875 0x84072816708f6 0x11ec12c41bd8032 0x14b2101c01902ce)) (q (w 0x10ec22d86b701ea 0x6f410181330872 0x38c010801908ee 0x2dc07281670006) (w 0x3d44658068837b 0x261c21d845d0a5a 0x2fa41f7840d0266 0xc07181bd00fa))) (q (q (w 0x11dc23d802102ce 0x6605b80e50032 0x137a010c3b1185d 0x216205bc96d0dea) (w 0x2e9207ac4790932 0x238c2e941678032 0x11a407780cd0c2e 0x151a0dec153029a)) (q (w 0xc07380191492 0x1ed40f542038656 0x7c1c283031162 0xe9c0b8832b029a) (w 0x11407a41eb80b6 0x129407c884703d6 0x6410180f301f6 0xcac00180e301ce))))) (q (q (q (q (w 0x257445f85d281f3 0xcac00781310632 0x48c092832b0832 0x3ee24c84a502e2) (w 0x7c19584a50ee9 0x211c02d817111f6 0x39c23b80f301f6 0x3e4195800301c6)) (q (w 0x3ee57f88d881e7 0xcac00180e301e6 0x113c00741eb839a 0x14c19682468407) (w 0x35b4188814d00b2 0x38c0b880f703d6 0x222a07bc32b0006 0x5c407b81111326))) (q (q (w 0x3cc195800301c6 0x3c35387b481ef 0x22143da41eb8656 0x206429d42478a32) (w 0xed419482470eaa 0x1441e5835903d6 0x7cc6a7808302a6 0xd3c195822b00b2)) (q (w 0x2bfc0de405982e2 0x18041948dad0086 0x10e0b8832b1ad2 0xc1d58a3f048d) (w 0x52426840838656 0x10b46e5839a837b 0x6f40a984ef15be 0x33c07780430106)))) (q (q (q (w 0x65c11781c702f6 0x5c4078834f019a 0xcac57f80688087 0x16c6a981528107) (w 0xe6c1b4881a837b 0x2bfc02d842d06b2 0x20c00781530a5a 0x65c0bd81c70086)) (q (w 0x5c4073834f00b2 0x3bc07880f301f2 0x38c07b80cf019a 0x2362021c32b0006) (w 0x1e1c5bc832b177e 0x10c07983110656 0x164c5e288708087 0x73407d40598f0a))) (q (q (w 0xc4409f888b0222 0x16e0b8832b062a 0x34f43ff82951bfd 0x2bfc40d88c11a56) (w 0x164c367832b0106 0x20e1a782190f0a 0x8bc08881410a5a 0x5ec1a781c5038e)) (q (w 0xac207bc1710586 0x20c46c83dd0ad6 0x65c0fe8d4f085a 0x3c098852d019a) (w 0x24c43128b79065a 0x20e0b8832b069e 0x3c416387750261 0x16c091812502e2)))))) (q (q (q (q (q (w 0x38c07c80f30086 0x3dc041832b0006 0x48c025803f00b6 0x3cc021804d024a) (w 0xcac00180e301ce 0x159415f404381f2 0x18945bc8869032e 0xd3c1948931046e)) (q (w 0x13618881710656 0xcac02682c710e5 0x1da41528d6a809b 0x64c195881b00d2) (w 0x1a62b8888680b7 0x9841a7831900b6 0x64c161823d0652 0x10c0b8832b009a))) (q (q (w 0xcac00180e701c6 0x80a026c8330087 0xcfa02dc35709ee 0x1982041c78b0452) (w 0x3142071c3b1074e 0x2dc3cf40e788ea 0x1e645e287910f2e 0x358a05bc73f0f26)) (q (w 0x2bb4079ca490032 0x54207ccb7d01ef 0x178207dcadf0242 0x1df2088c2a515d2) (w 0x181c2b68475031e 0xc2416e81971052 0x694215413f861a 0x5c624e80f28283)))) (q (q (q (w 0xa9407987490ec1 0x253421b874c831f 0x2bb20e6cd69075e 0x7ae272845f15ca) (w 0x22c2114c37d0851 0x2162115c0f3105a 0x8be1b780f3092a 0x7aa11bcc8d1411)) (q (w 0xae42ea423d801e 0xc0e21c8c8c848f 0x111c24383630869 0x3b420f86408613) (w 0x10f4065430d8d0e 0xc661cb87568197 0xdf6284845b12ed 0x1daa1cbc6410f15))) (q (q (w 0xef63c9839b909a 0x1da219dc0df0675 0xd6c4ed43d9854a 0xfae42e8da087c7) (w 0x11f403a897d0695 0x25ba1a5c3f107d2 0x72408543f197e6 0x32424f817307b6)) (q (w 0x103606b89768393 0x2c0220ac2eb05a9 0x6ba214c4d71132 0x5ce0b9885f095e) (w 0x200c3b3854d0ef9 0x111c05f41af853e 0x10e0038042885b 0x1c22101c20318d1))))) (q (q (q (q (w 0x13f4663443d9692 0x78e20981e28897 0x7a2228c4a518dd 0x1aec35781df1912) (w 0x18743c28c6d0e26 0xbc43e841df8f1e 0xbac6e8819b0eda 0x1e2c3c7861d03be)) (q (w 0x1d942c283f30d5a 0x189c3ca87ff07da 0x12c089878f0762 0x6843cc84c9008a) (w 0xcbc21f81250656 0x77e6b483330f0a 0x1140ef894107d9 0x23520efc43f0762))) (q (q (w 0x13443ff8c0314ce 0x36d44a0804f0c02 0x93c1d884d3087e 0x3482027c3b10c02) (w 0x22ec343888d10ba 0x5640d0859509de 0x7920f4c0070006 0x14425c809d03e6)) (q (w 0xfac0b58053071a 0x2761d8807510ba 0x26dc28f819911b5 0x8c1b283e907e6) (w 0x1efc40a4023865e 0xcbc01181e70f92 0x20c2011c7a50f0a 0x16fc0c88b150c8a)))) (q (q (q (w 0x14ac2c8875d0bca 0x11c03e8023094e 0x13e404e802100ce 0x13c26a8601065e) (w 0x134c21f8d9b03d2 0xd4c19583b109a2 0x1a8415387808047 0x1e2447287f305e2)) (q (w 0x26dc4108dfd0332 0xfa441683910726 0x1e1412787a506ca 0xcac003806700fa) (w 0x8403a8187065e 0x18041a980230a26 0x366c0f4804f01ca 0xec426884d3087e))) (q (q (w 0x212443840238656 0x1d43d282170d76 0xf5c0688c2f00ce 0x16541ac833304fa) (w 0xcbc0118727167e 0x10fc6cd81e9009e 0xcac1d884d109a6 0x93c1b282588047)) (w 0x4cc4c5802100fa 0x1344300843f0046 0x10c3b109a6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,131956496638066),(5,16980517037),(7,995415378846400626),(8,15101305032),(9,1035949424760234190),(10,136903090692231),(12,14161666199),(15,66498041229166870657138828),(16,8080606250023299145842),(18,55315034689386229911437448),(20,55616823422429918951276679),(25,99517816004722),(27,977373488317800582),(28,1504315530608689166),(29,2170458015767001613509831021527057),(30,69521389070625237620080840),(32,76171514199764863985188979),(33,106113409409163),(38,7932969232745121374354),(42,53199119357152700186869899),(43,936862535705043083),(44,91282754872015458261123216),(45,66801084584032741841150098),(49,614091105900292572029103235270),(50,111611974123661),(52,9187564034427402395801),(53,927847637989056527),(56,2877773149089082458118),(63,279805884528870633537433624608),(65,11806997176647462387744),(66,9335020892325443477618),(69,8117553796211801292946),(70,2031731),(74,968389382498607239),(82,139104932995244),(86,8117414157133615882380),(87,114363102060679),(89,1058466322848080019),(90,8338914727845095194738),(91,5111761502069503500031376476200992),(95,64987511238522682488291475),(96,119853948723275),(97,75263934238194521875161121),(98,126456052285468),(99,76473745654660274002067534),(101,64987621918987124745617555),(104,1062978718636040331),(105,995394484165582994),(113,75263639108311990523805835),(115,1035947225468428422),(117,2031803),(118,105563586494497),(121,127008090284239),(122,8006855315719552426126),(123,1121523315238363340),(124,1121528813870309583),(125,66196068168295132548989075),(129,11142342363015744405542),(134,569518614397688619871133622315),(136,8892389116448593272946),(138,9335174030110500429938),(139,940939013525403961419945697309),(142,8523409193480435769459),(148,8634062628076712550547),(150,102265051635847),(151,75264524642086874934255731),(152,544759510679549847462585991314),(153,123709286916303),(155,1491065),(156,41875732783971268429745876967517438152),(157,126458871070816),(158,102266997989522),(159,76473745609623726764548210),(160,8671010155020405497970),(161,123709890822259),(162,69521204589650608743833750),(163,309519165923766780676683456544),(165,128657490829387),(170,968379483471134753),(173,85772108693537),(174,76473708761182573486997692),(175,267427390608980068933149515790),(176,9335174024612942643314),(177,8892389103253648261258),(178,9187564032777866510481),(179,972895730905194647),(180,123155504037921),(181,7822351843439678726283),(182,67707963380147953391984673),(184,1121523315909517519),(185,123708950945945),(188,1013428127551463581),(189,869298093518168209),(191,8301971694052447485985),(196,118209782186017),(197,1121530462734835865),(199,71032915266509249380204658),(205,1139547610761625714),(207,981896331680506002),(208,105563586183201),(211,37782326473739374294351901),(212,56826413324833400894414988),(214,64080706283422559432220811),(215,626472924365939348094363811954),(217,75264229494199290384801945),(218,297138556531351426848310894644),(219,1139540462124204220),(220,66496713050082214595928203),(221,127006882013353),(222,507612241893141447603477659787),(224,76473745668179318281838764),(228,68010010214469245141696659),(229,9335174030111171772494),(230,9335110967620418527346),(231,8892371075658583056529),(234,8523382168583667310797),(235,9335151492319476555933),(237,1139539913509134509),(239,66196474082245791328591986),(241,75264524637605817912795250),(245,9335174030110165229682),(246,1013428126947156118),(247,1925313),(248,75264155635160452833616006),(251,1058472919582482546),(255,5111711971772808855189187672096916),(257,8154442781860782784658),(258,13023964301730452537376),(261,85766269542459),(263,76171514199764863649734771),(264,7969961829223347151000),(265,9187514494833447780466),(266,16173719607),(273,37783101309046414865981457),(274,5050914270538354700687120524247155),(275,6368958884011645846577117779017768),(276,517287690242628605853346771535619414253600),(277,1040453024387555530),(278,8523364152535823220878),(279,1040455223410811022),(280,8523391177432659263602),(283,9187491979584224264337),(284,72845455256526777952116872),(286,76473745654661374050680946),(288,136905640812658),(291,1085497266796888209),(292,75264487699076176057335889),(293,136903694032953),(295,1884374),(296,12322906976431257542670),(297,68312352552513623454531698),(299,1837521980254421017),(300,936862535235518603),(301,7969808679346279465096),(302,100617327632498),(303,102816350888050),(305,819754100241612915),(306,9187451441139525550229),(307,837769598262722675),(308,1139547609419292786),(309,9187564043225575850098),(311,1121528813870227632),(313,8892371096552592826482),(315,34156139369243293977493518),(316,1121520016703488160),(318,1135012671697158205),(325,37782879758955350617096239),(326,9187451444438664429682),(328,75263602214811197378969750),(330,264946674421302480245042307086),(334,1080981022584717456),(338,129208120270962),(343,72846267147486191104483442),(344,9187446934790850691186),(345,9335174029561080242357),(346,121510330515570),(348,132505379938449),(351,1121523863517569138),(356,134155586912370),(357,41875732783973988881666786822137716850),(358,9150449855604658192552),(359,1116998273120706712),(361,11806740428032691372064),(368,1445699466153213966),(369,851278746333962378),(370,1364634672860545038),(371,8892299034010014236811),(374,71334740861516985543000203),(378,571966081251154743316013768764),(379,9187523502580646174871),(380,9187577559523090161868),(381,972895731307700371),(382,4206258514807447158802),(385,8302021239699354034321),(386,1139514622124163105),(388,8486470658337264525426),(390,968379483202002977),(392,106115557032093),(393,9335133493863415980146),(396,12987624843754615832608),(397,1139531664151781490),(401,75264635367604908268863694),(402,29319808793399880902377501),(412,8855486620552029077654),(413,8523382168583600005267),(420,13577312604387119996975),(421,594276206368351686514341101707),(422,2292152473388800892537029227970585),(424,1121528813870252205),(431,36574175444396339576037408),(432,1121528263040491673),(435,1085481323139809415),(438,4564077006535383658608659358941318),(440,8486475169637500330190),(445,569517102945257196904988704902),(446,76170591772482038731997334),(447,896306371543924372040243961903),(450,4239479217460481894408915371786376),(452,127008157278374),(453,4482848325663525781442146834940040),(458,1117027411990839411),(459,105563317993505),(460,626471412618535671879138083004),(461,623994323392653745829706473504),(464,309519165923789298674753200160),(475,1053962173599563979),(476,1085491215993086097),(477,70730241089747271422132338),(478,623994323614131771605886566432),(482,72845418363038630533013646),(483,15436791923),(484,76472675644424257424441458),(486,616567892599378012461369319538),(487,75264155635162102235725938),(492,76171477279255116050219122),(493,65289927079803932852248712),(496,12322906976431257542726),(497,60147638590538854070566944),(499,62871780292669494613074056),(501,1058462474557333643),(504,579425761895389517357620773002),(507,8154429267762761384050),(508,123323420671523352985853984),(509,4462667441652123926058495919726737),(513,1040445877024596103),(514,76171182081769100989030417),(518,8154429269961918849171),(522,1414234190802993194),(524,1491059),(526,72845344589573134576918664),(527,123709487816849),(528,9335065932719696273441),(529,9187564045973415370897),(532,309514329630138468605683499040),(533,1058472919313989746),(534,64986330538815023928729714),(535,136901614051382),(538,8486470661086043594866),(539,1058466323519627465),(541,118211795902578),(542,9335174030109829619916),(543,120410819158130),(544,117112149532786),(545,842271545871089778),(547,118211661160562),(548,120410684416114),(549,1121528813467205789),(550,8080637785666051260531),(551,981901281160478835),(552,126458401579161),(553,9187564043226247192749),(555,4612122915974116933661),(559,1139547609688113266),(561,9187564043226246914162),(562,66498926925102680015872140),(565,9187491979582747443345),(568,9187564045425673248975),(569,1058472916428152946),(575,7969961829224621981831),(581,1121528813467689120),(583,76473192207307015183794383),(585,1085485721589457035),(596,132506251927705),(597,1040450275608494287),(601,75263048690874751508447377),(602,8892371098751481864399),(603,74961702814824861019668632),(605,1085491219280551951),(608,58035302359057819988443286),(609,9187564044872695849074),(611,8154447287659701821638),(624,29319882544340230889340957),(626,139104933027954),(632,8302030246898474532978),(633,75264155662188648540119154),(634,1139544861982810317),(637,968391028141899890),(639,123155772538913),(642,1139532212229529633),(646,712762),(647,34156139337730741036646417),(648,34155991687204313848209440),(651,12987070831177367224352),(652,15705333875),(653,1085494517749383337),(657,126458468417626),(658,1139527816330846322),(659,1139534415279685789),(668,134705409581170),(671,124808731189362),(679,986406525491798130),(681,1884275),(687,123709756219537),(688,66496823744058005826723980),(689,1621361843598065703),(697,1121524414548639913),(699,9150670557827942711496),(702,136904768463029),(704,13356005721448725102634),(705,9335174009766783688818),(707,15772475506),(708,123708548259985),(709,1925175),(710,1058470170803470504),(711,1925241),(713,113259361722383),(714,986402131270672523),(718,9335038905077034336289),(720,33853944816845430664527916),(723,139103321661585),(726,76171514199765411257778348),(727,9335137985368885264541),(728,9335174030110097776754),(729,12987016787981637378080),(730,1117015867454496920),(731,1139547608681250930),(733,9335174029561348718773),(737,62569475050789542951002254),(739,76473745564587181741637746),(741,1017933926738837618),(742,995409880751382726),(743,995414828620832910),(744,75264118786712700137881800),(745,134154512908402),(747,279807093454649707523289243680),(748,128102769434758),(749,8597196169775274377330),(750,4612203982417885093917),(752,1058472920589369458),(754,134705409843314),(755,139104664330354),(756,134704335839346),(757,136905641074802),(758,1139547610090717298),(759,70730278001254769113022668),(760,34156139369243294849949728),(761,8634044614227690414194),(763,1139547610023469201),(764,76473745632143375913828466),(765,309519165923762285324668370958),(766,36272091640008663909163026),(767,71335294367430789385797746),(768,986406529451376754),(769,1121511768218574962),(770,9335133493865563725938),(771,1139547609016713330),(772,8634058125027780444298),(773,7564079388915934544008),(774,72846045642424524179963937),(776,1135043461982658675),(777,9187491979034468393074),(778,1135041810433212531),(790,14462787848422581518390),(793,8043753311868605218931),(794,65289410557456870878118033),(795,75264155639667351533183090),(796,1121515066619011186),(798,123708481151121),(801,1135030815988334748),(808,1058466322848489614),(810,810740302440702093),(812,37782916774041237999403034),(813,61057211016662830317445259),(816,9187460452737296728210),(817,8080619774019407945867),(820,9187564043225643262066),(821,8634098644228005576842),(822,1121525515335147634),(823,18943669410322057190275958781503733807),(824,309520072249192106574746091552),(825,224853617901608),(826,111225787599529898595065903),(827,1121520013012082833),(828,3547451),(829,309519165923766794971811274812),(830,1121523314298642585),(831,9187564043226247241842),(832,1139534964968824946),(833,9187455941986816770182),(834,7464550728467797809687260811755567),(835,123158188458017),(836,4103680161037077476063644573151854575995183151),(837,1058473471284658290),(838,1013431426891784399),(839,2957607),(840,124259646742642),(841,3219811),(842,76171514199764863985320051),(843,1121528812594897041),(844,3350823),(845,1103501769634365555),(846,2629935),(847,4868288373955798494968999574249564),(851,8523377665534265466995),(852,986407080079966322),(853,13355929156955920621615),(854,1080969473349263407),(855,3383611),(856,1121520017106231513),(860,623997044324487282064853745838),(862,1445724207648178236),(865,3547457),(866,138553499271261),(868,11142698173774585741350),(869,67707963330605608711839777),(870,544759510679549847462585925770),(872,139103053611165),(873,67706930240855147390500897),(874,1058466323049865370),(877,131955220553809),(878,3514703),(880,1121530461929537689),(881,73752592532275843088703636),(882,3416411),(883,9187564043223428407410),(884,71032730763038616022532234),(885,113813212414094),(886,11806208973589243494429),(891,986403780672577675),(893,2031809),(894,9335174018015335997554),(895,8523364149785433104498),(896,1139531116678127770),(897,36271648864107700828045351),(898,9187446939189165613191),(899,2974017),(901,70730241089731879131857010),(904,972895731106144394),(905,34156139261156903793066016),(908,13614206068893428342816),(909,1135044009322422387),(910,981902930294153331),(912,36272091640008665385730100),(913,35228436569034580907816840072040382600),(914,4868350298766709493825410859974770),(916,8486488679886492393677),(917,76473708761179823500034248),(919,3416445),(920,9003029041347177382002),(924,3383659),(925,972895729294139506),(926,105563586428961),(928,109412398870107956040917039),(929,1085495068377948360),(930,1121515066753458290),(931,1053963273782313099),(932,124259378307186),(933,7969961827575354515570),(935,9187460451637516640371),(936,118210990121095),(937,990912325082046578),(940,75264487744117670493724786),(941,15827815375332908326944),(943,9298280537015010918515),(945,121510196109427),(946,1067469673812541582),(947,1139547610090455154),(951,986407080079450226),(952,1099002568590942322),(953,1139534962686836850),(955,856711332602670283501880361034),(956,309519165923789306921090285597),(957,1139547609687761010),(958,1139547610493157490),(959,1017931725836279922),(961,1013428676904624273),(973,75264155639668449299849369),(976,39216931939441972540383522010923368584),(977,981886983751221391),(980,67707963330606158870315041),(981,11806425149670160793647),(982,2031719),(983,15436791990),(984,13392845157603515949088),(985,32644945174223510810738702),(987,896338411952406323784640643119),(988,64986551913254707258335368),(989,64987289796530653948436616),(990,8338874179505261527154),(991,37782916774043986778521632),(993,515043206896254627164032450700),(995,8670956121169920614514),(1002,9335174026810422042738),(1003,986406527370879090),(1004,9187537015030876397771),(1006,8670960626972531286130),(1008,626464158805286995980201558130),(1009,136349642924089),(1011,1049459124130234482),(1012,1013430325232271517),(1013,986406529921523826),(1014,986406526230118514),(1015,1139534963089514610),(1016,1139547609687883890),(1018,1884281),(1019,9335174000970690699378),(1020,1121520564311597170),(1021,9335174026812368273522),(1022,16644751542),(1023,1058472919582457970),(1026,1017933924591100018),(1027,1139528917520367730),(1028,8302003222002040750194),(1029,569518312461471699435135221875),(1030,8080637788417044865139),(1031,124255217016946),(1032,8634067138824910782578),(1033,990912328974811250),(1035,9335174026808475754610),(1036,69823546729544850863652978),(1037,16644882614),(1038,623997044287575774020696080499),(1039,76473745587107379573063794),(1040,1139547610493419634),(1041,76473745654662473360932978),(1042,1121515067424546930),(1043,1121520566325100658),(1044,9335174016363585175666),(1045,986407080079573106),(1046,14832836817),(1047,113813011112078),(1050,819738705199718534),(1051,8080646800016091431062),(1052,9335106467318923386994),(1053,783720353071489158),(1054,1058459725644046478),(1055,594279228978066643760893263987),(1056,136349643186265),(1057,537328847096122236276697055372),(1058,1098993768202395762),(1059,119311441690777),(1060,3383599),(1062,131951059804241),(1063,896308694488260742),(1064,9298023808194401697969),(1065,9150666051479267770566),(1066,1121520014421336178),(1067,119311240405195),(1069,1139544862318485724),(1070,116562259992721),(1071,1013428677307007133),(1073,8302030246898272804978),(1074,309519165923712734181814820878),(1075,11806425149669892284448),(1077,12987016787981636935697),(1078,968386083359498375),(1079,11142315338119512449038),(1080,11142887365099632590862),(1082,9187491980133442781341),(1083,1135043461982617785),(1084,118211527385238),(1085,1581171),(1086,139104596893867),(1087,19647258443765338347929626),(1088,1139543212648366288),(1089,1040449725315334286),(1092,12987503185538090393632),(1093,106115288629401),(1094,67707483715237151939543073),(1096,1581102),(1097,103914385932352),(1098,3514721),(1099,2892097),(1101,29319845686888028321480733),(1102,1085491219751575712),(1106,120407060603014),(1109,3383643),(1113,139103322218696),(1114,128646820257835),(1115,1139531116141191322),(1119,1135043461982617789),(1121,1753143),(1122,1753270),(1123,3547439),(1124,139103053766856),(1125,1121530462063755417),(1126,1013428127618662560),(1128,869298644347756697),(1129,2031703),(1130,2031830),(1131,2031671),(1132,2031798),(1134,986407080079843475),(1139,3383631),(1141,968388282987126926),(1143,7674777888649368436870),(1151,118211795427475),(1155,3481969),(1156,139102785249468),(1158,1013431426891849943),(1161,11806208971939372072977),(1163,6494024117452704669832),(1167,37783211921949166198521888),(1169,113809252556943),(1171,986406530055766216),(1172,65289669010057027776749704),(1175,932325396946477194),(1177,455612715245090992391564951686),(1178,19647258394225192691040270),(1179,8671005660219421343883),(1180,37783101309053563100954672),(1183,131957099831405),(1184,132505379938511),(1190,1139531116342493384),(1191,123158188490785),(1192,7933045819780329840787),(1194,32644945066126123295170586),(1195,139104060407989),(1196,109411771653779054783848495),(1202,14020088508102268911676),(1204,1013428127551529110),(1206,13577366650333239574576),(1207,1040449725315760270),(1208,968390482010407111),(1209,123158188392481),(1211,995413729243398294),(1214,123709622509772),(1215,7084401006900703273116),(1217,136904298930380),(1218,7084387452663326171179),(1221,123709890977992),(1227,132506252378321),(1228,123709555318944),(1229,123709823721632),(1230,139104060383445),(1231,29319845722916825407553568),(1234,124259109585010),(1235,1058466322915647686),(1240,118209782145162),(1241,120410617782426),(1242,1013430876196315281),(1244,1121520016703504534),(1245,8634067138824709456076),(1247,8855450584058294812829),(1250,13356005721448725102666),(1252,1121528813870252208),(1255,515043509127709532471063355532),(1256,1040449725517127830),(1257,12765709902292852490266),(1258,7674777888649368625296),(1259,114363102093451),(1263,136902151184556),(1265,9335137988668561154249),(1266,1085494518957400233),(1267,12987052816778052313120),(1269,55616491349509745386070151),(1271,309517654397557380915957006361),(1274,1058459725509836934),(1277,70730683825120790760251596),(1280,8634058125577939419334),(1281,111225344855148633803726895),(1283,75264635363109005894017224),(1284,1121520017039089872),(1285,1121528812863414441),(1286,136901614297260),(1288,118211594018951),(1289,1121523315976364201),(1291,1121498023584923801),(1293,8560329705974331457736),(1294,1040455772629557383),(1295,1121530463808970968),(1299,8671005660219488985293),(1303,616561847416868611005405929655),(1304,1058466873409683661),(1308,37783396411922745173442592),(1317,1121528814205984976),(1319,1499182),(1321,76473745650166570851860680),(1322,4612172457219889520669),(1324,309519165813032273038830600224),(1325,5050916748228279694518374927663136),(1328,4206317070394803175430),(1329,123708816728209),(1333,5132046386646391757549858316468368),(1335,1040449725516931207),(1339,4612208486017445355549),(1340,1139544860908806301),(1342,13577366650333239771216),(1343,309519165923789313519502458912),(1345,1022604971449958754996294475818),(1347,544757697290793403921059741836),(1348,106113677393936),(1352,132503232192657),(1359,9335137998014275797193),(1363,1044962120432017577),(1364,972895730301067417),(1367,1139514621117661341),(1368,968389381894381703),(1375,1121530463808970936),(1379,127008761258150),(1381,1040450275608019079),(1383,63475173277808086433841299),(1384,1085491220020101280),(1386,1085491220020125856),(1391,121510733349021),(1395,1121523315238314134),(1396,1085496717980852429),(1397,11585037196439035723823),(1398,136903762043084),(1399,1121523315976560841),(1400,1040450275608289415),(1401,136903761952921),(1405,1139539913106604205),(1406,1139543211641249949),(1407,1121523865061171353),(1408,11806479192865622130720),(1410,11806479192865622065184),(1412,1139547610493149365),(1413,616564265785070719723181252782),(1414,1013431426757615773),(1419,1139539913106366621),(1421,1121523315305275561),(1423,65288746528717261354746001),(1426,139100905865373),(1427,309514329630174497402702397472),(1433,5050916748228279694518374927654944),(1435,130306826453197),(1438,53199119357155448965939336),(1439,986403230916870298),(1444,139104932995265),(1446,819738705199775883),(1448,932356183070392406),(1449,1044962122311327951),(1451,9335110971468507898056),(1452,9335174029561080512725),(1455,1117024664621359281),(1456,986399382491603098),(1457,76171182131344440615600298),(1458,37783396411922745173434400),(1459,62871706577752443885592712),(1463,121510599155912),(1464,1044962121572728967),(1465,136903225057464),(1468,1884215),(1469,9298244509318241714379),(1471,1058460275534569670),(1472,76171514199766512648708300),(1475,34155991763778153507848224),(1480,1040449725315375251),(1482,1121523315305160857),(1484,1121530463137489065),(1488,515045625559591137409573855375),(1489,27808651491857247890653210),(1492,1139547609419407541),(1504,118209782145048),(1506,131951059410991),(1510,309514329630138468605683433504),(1512,579421832554398342737652990090),(1513,14020088505352482938909),(1515,309519165923712737481087778833),(1517,37781330205425513064038426),(1518,123709890822301),(1520,11806208973589042167833),(1525,981904030141407378),(1527,120960977551507),(1530,1013430876330262673),(1532,70427603630808318149271692),(1533,129207784546474),(1535,15503081578),(1536,1040448076048335047),(1538,1531950),(1540,123155772473377),(1542,968388282986668167),(1544,8080651300866537078923),(1553,8523413684433464967302),(1558,1040455773166624934),(1560,1040449725651321031),(1564,19647258394225192691089440),(1565,1044962121573064870),(1566,128107534688406),(1568,127008760782983),(1570,96718677547955175890878481),(1572,1121528813870399654),(1577,138553095626845),(1578,12987070831177165439005),(1580,1884342),(1588,995415378779332754),(1589,65289410570967669760229511),(1590,11806425149670160719904),(1591,2031846),(1592,9298172442926029996188),(1596,36271648864101102483046444),(1602,7969961829223346929810),(1604,1139547610761887858),(1606,123709286916241),(1608,130304208887976),(1609,41875225666782005104206695762565955729),(1611,990912328102027403),(1612,1058466873409249419),(1613,76171182140358783877128334),(1615,12987016787981905813536),(1617,1085466478122467473),(1620,65289410719586457463455889),(1622,1753209),(1624,747804643539490373091471999016),(1625,1139539912234213546),(1626,1085496716705767594),(1627,1085496717511073962),(1628,1013428677307007121),(1632,1013428677642551441),(1634,1013430876934668495),(1635,1121528813467697312),(1636,123709823328401),(1638,1121520016233332893),(1641,950361788171845811),(1650,65289705903524282327285908),(1653,1121528813870096557),(1656,1121528812259319953),(1657,23878683284360327426474001),(1658,279807093454708262015361998880),(1662,1139547609419415666),(1665,1121528813870317752),(1666,76472675437228434505547921),(1667,119859250946183),(1669,66498483964537087903039633),(1671,39216688545572550453213186462837874828),(1672,66196547657538609962229900),(1675,297140974715045566830726447156),(1676,62870046285209169762017416),(1678,75263491412736369298186390),(1683,9335110968169301704872),(1687,71334740848004539675189385),(1693,1925302),(1695,1884247),(1699,85772108308513),(1701,127558852329543),(1703,869295894763380881),(1707,596757829619378413292138127536),(1714,1058470170803527819),(1716,120410953375858),(1717,9298244509318174482601),(1719,4219251282054889275491285686370438),(1722,1753203),(1731,119857236893723),(1736,1058466873409659027),(1737,8671005660219421368459),(1739,114852565058373787260248124),(1742,76472638732920062094139546),(1744,1058460275534078091),(1746,626446022704158281875865084041),(1747,55616380669045303061651592),(1749,56825306493165181198278796),(1755,12766200854575686836250),(1756,1085496716705276043),(1757,8080597252170094690443),(1760,119311173255368),(1776,131954348523569),(1780,70730683838633239379574991),(1786,1013428676837245085),(1789,1414215499172503602),(1794,118761685377159),(1801,1491047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8402283b1105d 0x1f4c0a387cc8047 0x275a027c7c10f9e 0x77c003808b07a2) (w 0x2760108125065e 0x14ec49b829b12ed 0x2741ac8691056a 0x4940458023008a)) (q (w 0xcbc01081df000e 0x147c16987da813b 0x1ad435788950d76 0x44c3cc804f05ae) (w 0x9f44c584d50342 0x1e143ff832b129a 0x9341f9804b0666 0xf441ac84670ba6))) (q (q (w 0xec4022809d07da 0x1c092808b0046 0x13e01081df065e 0x119c0278a1f11a5) (w 0x1e3c41683d106b2 0x8c04e896f07da 0x49402281df0116 0xec4003832f0042)) (q (w 0xb9c22c8c108043 0x846ba836f01e6 0x1cfc10f88708047 0x82027c7850f16) (w 0x432011c0230aa6 0x1e2443f8d7512de 0x8419583b10f16 0xcac35680450226)))) (q (q (q (w 0x1e740b88794813b 0x18643108d75080a 0x1f43c2873f0f12 0x1f6011802100ea) (w 0xec4311862116a1 0xd2a03ec07d0042 0xec4331835306c6 0xd8c43c83e881cb)) (q (w 0xec407280190b2a 0x1132072c021078e 0x49401083b1000e 0x8ac268410d80fa) (w 0x1f409280e5021a 0x8e19780230762 0x8ac2428aed18dd 0x1c0426880191b3a))) (q (q (w 0x4ac37b807d916e 0x8c01083b1101a 0x113403e84d281cb 0x8c01083b1000e) (w 0xfbc1c7847c80fb 0x4363b188c906c6 0x21740db82eb0139 0x275c41787651282)) (q (w 0x132c00c843902aa 0x8419583b1021a 0x4943c280e50046 0x846ba807d008a) (w 0x8e46280218666 0xec401186250c01 0x5fa03ec0210f0e 0x276277868d09d6))))) (q (q (q (q (w 0x8a010c02118b1 0x1f4022802112de 0x364400440218762 0x35a426740238042) (w 0x1f6013860a808b 0x39629d853f14dd 0x10242d280d102c5 0x8342a483e4821b)) (q (w 0x1c7c38a88c711ce 0x150c172820c82ab 0x5560aa85c90a8a 0x58e41082690671) (w 0xd0410489850fbd 0x191c36188c70542 0x14842ae85450df2 0xa943de417f970e))) (q (q (w 0x9b41c18c78830f 0x1bbc19f83410b66 0x9bc17c41b78d76 0x159409785ac83bf) (w 0x9bc5768d02825f 0x79413f81de83cb 0x79e11f851a83cb 0x7a606d802704b5)) (q (w 0x273c01b874b1245 0xde60680a3013e 0x21740f9c4970519 0x17411a8625006e) (w 0xcac3c382c513be 0xde0ac81690652 0x19340cb85eb0ae5 0x82657688250c92)))) (q (q (q (w 0xce01982410ba5 0x2fe40df8c3b16f1 0xcc0cb823b0146 0x17c2e18923088e) (w 0x353c31282090816 0x5640b48d47006e 0x1bec28a832b0f0e 0x2ffc03588648067)) (q (w 0xafc1a9879f0aea 0xc444ef82090fee 0x18943cc8219032e 0xc441a7860d0db6) (w 0x1e24019832b0f0e 0x14546a388910652 0xde37d89df02b2 0x194c29a8a830e59))) (q (q (w 0x1e442fa80b509e6 0x1e6417a81d30c8e 0x8543cb893f0ada 0x224c43d8d3b16f2) (w 0xdc11d834f05d6 0xcac3c3833713be 0xca43c480330f1a 0x14540b48d471122)) (q (w 0x35ba01bc1590df6 0x2bb43f587c70ede 0x13cc27b8adf0a76 0x7cc543800f016a) (w 0xc5402e82350c4a 0xca41968037032a 0x1bec01981691a8e 0x1454195878702b2)))))) (q (q (q (q (q (w 0x1c6c09c82248067 0x107c0198792806f 0x25f400889b48067 0x1e0c008406b8936) (w 0x13fc035c06b0a5a 0x2332019c1590066 0x2f7428084ef0e3a 0x56c0bc815910c6)) (q (w 0x235a09cc03302d2 0x5a409c852d093a 0xcac3c381590066 0x4e602180088067) (w 0xf6c41f804d0905 0x2f7443183870726 0x13bc29881790952 0x190a0adc49f0a5a))) (q (q (w 0x56c24f852d0842 0x2320bcc1590066 0x14c40bc809d006e 0x56c24f852d0842) (w 0xdb201bc1590066 0xca409e82610326 0x36c23482b50656 0x13c4404813301ae)) (q (w 0xdc24f85310a5a 0x56403581590066 0x1ae25288d6806f 0xb0c3dc804d021e) (w 0xcac3c38033005a 0x21e41ac409d82b2 0x3c404c80a100be 0xd3c09880cf01fa)))) (q (q (q (w 0x55c0808e0481e3 0x54a09ec05d0012 0x274188415b8caa 0xaf404e819682f3) (w 0xcc0ac8179069e 0x2cf456f813c8327 0x4f600480270ea2 0x2b7c07e88790145)) (q (w 0x10c0928153029a 0xcc0c9805d027a 0x4f60ac8179069e 0x32407d84a31951) (w 0xcc0bc813d01ae 0x414240413d82b2 0x1b346d5838b0176 0x35c064819700ba))) (q (q (w 0x1e8c3e14179800e 0x1b4442e805f1926 0x18d422d820306b2 0x64e0988481090a) (w 0x211c082882d16cd 0x28a082c1310326 0x64e0a4820310ba 0x64c07887a302b5)) (q (w 0x33c08080fd0902 0xd3c15e8179020a 0xd3c15e8179009a 0x2740ac8033006e) (w 0xca404e8311027a 0x3f606d89ea81e3 0xa1430885cf001d 0x2b40a685070172))))) (q (q (q (q (w 0x25c252884701f6 0x42c017808f0126 0x23e06680d70f72 0x24e41689d7001d) (w 0x24c13386110509 0x129425181250da2 0x14c085814d02ae 0x3f404780090086)) (q (w 0x65c19582bd019a 0x2740ac80330652 0x27418880f1046a 0x23e16388d68087) (w 0x65c11a8093869e 0xcac3c3815902f6 0x2761a180978066 0x3cc2ae85f50d3d))) (q (q (w 0x2bfc3cc893f0c92 0x34ec5bc8215094a 0x1e7c3c484e711ae 0xcac3c383170602) (w 0xdc3c980970066 0x27604e80430eda 0x1e1c46b84a504d1 0x65c19483270656)) (q (w 0xcc04e80970086 0x10e19587870c4a 0x235c25286250c71 0x25e019832b0f0e) (w 0x8543c440438086 0x220c07a80f2813b 0x2e606b8138815b 0x36c4458029032d)))) (q (q (q (w 0x302405c80328053 0x302205cc0370086 0xca468340f191a2 0x41c0e2834e81eb) (w 0x213c4a840fb8586 0x3ec0cb80610f76 0x3d405c80090176 0x5640a88157007e)) (q (w 0xdc0218c090066 0x1ac085403f812e 0x1e1c18880fb8586 0xc5401480b90656) (w 0xdc0218c09007e 0xfe0ac8033012e 0x2d82082c8a51811 0xc4082801f00ca))) (q (q (w 0x2e40788933020e 0xcc0ac83150052 0x25c01b80431812 0x20dc1ac401f807e) (w 0x211c084802b002e 0x41406d802900c2 0xfc00f815102ae 0x10c604803302b2)) (q (w 0x31aa00fc097006e 0x1212015c4a301b6 0x2e40848031871a 0x56456f84a30056) (w 0xdc0218c090066 0x128c018401f803e 0xc407d80348063 0xcc195878702b2))))))) (q (q (q (q (q (q (w 0x1e1a018c0b90086 0xc4083832b011e 0xc601981590172 0x7c0fd80f50299) (w 0x56404b8029062a 0xc401b80431812 0xa418a80930066 0xcac3c381590062)) (q (w 0xdc0218c090066 0x5c2ec401f812e 0x2bfc026810f090a 0x3240ac84a5058e) (w 0x10c6048033003e 0x211200bc6fb006e 0xf5404c401f888e 0x100414a40298142))) (q (q (w 0xce2db8aec8063 0x127c01ac41f072d 0xde00b81a10ede 0x1a1c4b9807d108d) (w 0x5c0ac8813006e 0x1a1a01bc54f0ede 0xdc5868adf0946 0xde00b81a10ede)) (q (w 0x1a1c4a7875115bd 0x2434298403f802e 0x14ba01fc159007e 0x23201fc03f02b2) (w 0x1a1c01b8043894a 0x24a201bc017007e 0x1741ac819706d6 0x381404d404d80be)))) (q (q (q (w 0x43c067804d00c3 0x9c01b81e90212 0x1a1c4a7897301b6 0xde00b8159007e) (w 0xfe0ac802700c1 0x56401f853112e5 0x14c4343403f802e 0x5c0ac803f00c3)) (q (w 0x5c0ac8060807f 0x2f740a4802a80c3 0x33c026402b8a66 0x9c0f4810f0212) (w 0x18406d802b12e6 0xae00b8159007e 0x5640158531129d 0xb340ab402b802e))) (q (q (w 0x65c066802501fa 0x129406d8239047e 0x17c0ac80270146 0x127c4b9894f108e) (w 0x1fd201fc0170056 0x1b340fc8245154e 0x28c00e8003065e 0x17c0ac809b00ee)) (q (w 0x2d7c09b8973129e 0x14508805b007e 0x28c252879d006e 0x564013809b00f2) (w 0x25cc4a7884700be 0xae015849f002e 0x1a1c01bc03501d9 0xae00b802b007f))))) (q (q (q (q (w 0x25cc39e849f1be9 0xe4c00b8159072e 0x107c076404d8056 0x5c02680270d0e) (w 0xde00b8036809b 0x13bc5ee820308fd 0x1406781330a5a 0x127c06d81090056)) (q (w 0x16e0268159006e 0x42402d80d30a59 0xdc06d849f04b6 0xde026800502b2) (w 0x186c314842f0f39 0x43c56587950d0e 0x5c343804d01b6 0x1fd202dc03702b2))) (q (q (w 0x16c252879d06ea 0x18600b80370d0e 0x5c01b8ab10d0d 0x16c25287ac80cb) (w 0x1de00b80370d0e 0x155c29a80c10f65 0x644033801b0af2 0x166442883210052)) (q (w 0x161c0a78797019a 0xfcc0ac844f026a 0x12941c7894f009a 0x1e6442e878d07aa) (w 0x1e7c4b984990572 0x197c03b87950006 0x14015882d07a6 0x16c423806100ca)))) (q (q (q (w 0x6e00b80370d0e 0x6c014c6191025 0x215c252879d105a 0xac343805b0932) (w 0x4da00dc037002e 0x1e7406d81a5053e 0x5c343805b094a 0xdd424385e9006e)) (q (w 0x53c080861b0f2a 0xc744098197026a 0x6c14088bf072a 0x253c002800302b2) (w 0x12943ce882d01b6 0x126442383d510ae 0xac01b868700b6 0x12940754005802e))) (q (q (w 0x1400dc68700b6 0x6a002c017006e 0x1b3200dc017006e 0xf54002801b0052) (w 0x1264423879d10ae 0x253c02d882d094a 0xc01580370d0e 0x1332002c01702b2)) (q (w 0x2200dc4450242 0x253c002801b192e 0x374573401b802e 0x18943ce87950f0e) (w 0x4941fb86190c42 0x140048adf0042 0x6c00b894f0d0e 0x2b7c42386348053)))))) (q (q (q (q (q (w 0x13dc01480d70192 0x25cc4a786870036 0x16743cf401b802e 0x5c4a784450242) (w 0xae06e84188053 0xbc04c81c3021e 0x34144238359032e 0xeac02280cd019e)) (q (w 0x14c0b681250092 0xa43cf800909f2 0x253c343800502b2 0xa600d801712e6) (w 0x6e40a980cd10a1 0xe1c263803780a6 0xd64017809b0132 0x1241d58d11108e))) (q (q (w 0x253c343815900a6 0x136327801712e6 0x13dc56f802f0f75 0x54413a81fe80b7) (w 0x32422280bf00b6 0x140ac804d0012 0x5c4b9894f0d0e 0x6c01488a50c9e)) (q (w 0x6e0028017129e 0x13bc0ac849f0a59 0x6c00b80350036 0x3b42af873c8053) (w 0x6e00d8029002e 0x2f72014c48901e5 0x217c296800f0e3a 0x1062026c97d006b)))) (q (q (q (w 0x5c20f81a10312 0x6c0ac803480b7 0x16c1cb873d093e 0x1b1425f4035802e) (w 0xf841cf86d90dca 0xf542b0844e80b7 0x22030c35707a2 0xdf417d80cf0372)) (q (w 0x140ac806106b2 0x1a1c06e8973129e 0x83c0464065802e 0x2ec2278357084e) (w 0x16c3cb858700ca 0x6c3c883f30c9e 0x141bc835b0f1a 0x11d42198035070e))) (q (q (w 0xd5c42d842680cb 0x369203bc44f0d36 0x161a03cc3db0176 0x2c943bb407780ee) (w 0xf841cf86d90dca 0x2402980770f2e 0x1943cf86d100f2 0x5642198475163e)) (q (w 0x1e444b9894f07e6 0xde41ad878d0036 0x1a1c06e8387000a 0x1052032c017006a) (w 0x1e14484824d03a6 0xadc0d18333053e 0x1dc592890880ef 0x1a1c06e8789129e))))) (q (q (q (q (w 0x18c43294077802e 0xbcc3cc859914fa 0x1c5403b879d0f3e 0x1b6447386790e5e) (w 0x1e241f983e10dbe 0xd6c3c6801b0f22 0x12944b984990572 0x141bc80650902)) (q (w 0xd434380dd070e 0x18642c34077802e 0x12943ce80770f2e 0x1a1c06e80650902) (w 0x141bc8017006a 0x1ac3434065870e 0x18940c3406b802e 0x1943c380d708f6))) (q (q (w 0x1a1c1c3800506f2 0x113a03bc035002e 0xd5c030c0610176 0x12042c3820f084e) (w 0x56409b879d00ee 0x141bc894f0d0e 0x1943c3806b070e 0x1ae01a80170036)) (q (w 0x1de1cf89d30f25 0x1dc25e89650f31 0x1b6410a86e50e5e 0x1ac3cb83e100b6) (w 0x1e241f9879f05e6 0xd43c6801b0f22 0x16e032878706b6 0x1e74035c4a508bd)))) (q (q (q (w 0x5c343861f0c4a 0x1e1c02d86d100ef 0xd44a7838700ca 0x1b1433d405b802e) (w 0x1e44032c5870f2e 0x186c3ca879f0866 0x1e743cf82f30f32 0x1e600b8687094a)) (q (w 0x1f600b84510d0d 0x1f432f85e510a5 0x564243806100f2 0x20b425284a3129e) (w 0xf4c24c89730572 0x18600b8687108e 0x6c03080dd026d 0x1e7402d878d0f12))) (q (q (w 0x5c01a8687094a 0x1e621d847c80c3 0x1e1c15c807d8c4a 0x5c4b986871552) (w 0xbcc0328798811f 0x80c5bc80770f3e 0x1e3400d87910c66 0x23c3438aa90f0e)) (q (w 0x18423e84330f12 0x1f402d8017006a 0x16c0308aa90f0e 0x19600b80350d0e) (w 0x18403280d70909 0x5c01a868700b6 0x1e2a02dc0170f16 0x37427d4061802e)))))))) (q (q (q (q (q (q (q (w 0x1e5431486210f0e 0x19600b868701e6 0x10ec03ec5eb0ba5 0x21744238064811f) (w 0x5c34389730816 0x25a201ac03500b6 0x196008805b82ce 0x24e01a81590a61)) (q (w 0x1e1a04bc4470901 0x384a050c7850666 0xf142ba864d0576 0xf9c016802f032e) (w 0x253c343815900ea 0x25a05cc79512e6 0x18e405c800901ae 0x1a1c2528005001e))) (q (q (w 0x25e00b815904f2 0x23fc0858697142d 0x2fe25280d70192 0x2e0430782c11195) (w 0x246d080b900ae 0x1b4440e8cf1017e 0x25cc4a780050e9e 0x56413c8687094a)) (q (w 0x202a05cc097002e 0xd4c01787bb0056 0x1404b80b9007a 0x1a1c2528973129e) (w 0xae00b815904f2 0x12041ac80bb1a15 0xf606b80c911fe 0x7f40678d2f06b1)))) (q (q (q (w 0xdc0cb8157033e 0x27c016802f10a2 0x24446805307ce 0x25cc4a7868702b2) (w 0x35c184803c812f 0x2fe06e8e128173 0x28c04d87a3006d 0x12141bc838d006f)) (q (w 0x2404b8053017e 0x154c22f86390172 0x253c00d80050056 0x1a1c252879512e6) (w 0x5c0ac803504f2 0x14c01b402b98de 0x21c1998418806f 0x53413d8851013e))) (q (q (w 0x564240810b0176 0x35c0038035000a 0x3c02180170192 0xd6402f83cb0456) (w 0xac47f801b0da2 0x25e2518634810f 0x25543c28333026d 0xefc1cf83dd0b2e)) (q (w 0x44c00384730f2e 0x1e7430c878d0f22 0x12945c882eb0f12 0x17c01e814f02ae) (w 0x56404b8359010e 0x23fc06b80350036 0xf6a01ec0c90056 0x127c0e481ed109e))))) (q (q (q (q (w 0x5c0ac803d12e6 0x14ca01ec0d7000a 0x68424f86a70022 0x5c0ac803d129e) (w 0xf601580350036 0x1e743af81b30831 0x3c35386d10c32 0x253c015801b01e6)) (q (w 0x1e6a043c0170126 0xac20c80978576 0x1b8c03c40b9811a 0x2554119878480f3) (w 0xf742cb8c9b0177 0x9ec085807906b2 0x2c940cb839f0502 0xb401781f90f2e))) (q (q (w 0xbac04d809f0ffe 0x4c408987a30096 0xd40ac814f02da 0x1e3400d87910f12) (w 0x24029802b01e6 0x25cc4a78005007a 0x2e404380170126 0x1e1c03b80368097)) (q (w 0xd40ac80dd01de 0x1401e80090036 0x253c025808712e6 0x43a01bc0170126) (w 0x1de01680a30386 0x214410082ed013d 0xd6403b8b25032e 0x56401b848506d2)))) (q (q (q (w 0x24029802b006a 0x21c4b98005007a 0x253c02580cf019a 0x343a01bc0170126) (w 0xbc0cb835903fa 0x1e8c04d809f005a 0x33406780370f52 0x2402980870096)) (q (w 0x564049894f12e6 0xd400d8005002e 0x1e8c4214037807a 0x253c0ac87a902ae) (w 0x10c007404b92e6 0xd40258b6f0456 0x14c00d84a30056 0x253c002803d0012))) (q (q (w 0x5c01b849f12e6 0x165c10c815e8097 0x1ffc1ee83fb0f2e 0x1e343c28619001e) (w 0x12402380730f46 0xac01a8067111a 0xd6400d87910f12 0x12943ce84990946)) (q (w 0x1401e800900a6 0xdc24f8973129e 0x2ec2dc4073802e 0x44c1ee839f0b2e) (w 0x161c0dc816d0f2e 0x253c0298791001e 0x186400b878d12e6 0xb407f81f9164a)))))) (q (q (q (q (q (w 0x1cc116809b013e 0x1e74029804b05d6 0x25cc3c4800906b2 0x126425184a5129e) (w 0x56401e8037093e 0xd400d8005002e 0x6e00b803f0056 0xbc3f580491a31)) (q (w 0x26cc2068adf0012 0x49c6b480450c02 0x253c343800502b2 0xae00d801712e6) (w 0xfac029800f02a5 0xd600d81590246 0x110c08f80c90859 0x1a1c00d80050012))) (q (q (w 0x1fd201bc017129e 0x1c8c132879d07b2 0xf64b981590136 0x12401fc7ff16f1) (w 0x1e1c0298847007a 0xfac00786cb065e 0xc1c0cb802d061e 0x1a1c01580350616)) (q (w 0x5c4a7833112e6 0xf600d803703c2 0x78401e83ad007d 0x6c01b832f0f0e) (w 0x25cc015803505ba 0x6c00b894f006e 0xecc6dc8b62806b 0x1b2c0a6800f0616)))) (q (q (q (w 0x78401a80cf010a 0x48c015868702b2 0x253c01b80530036 0x1e5201ac01712e6) (w 0xd6431487a106d2 0x28c1ee81c7108e 0x33c197878702b2 0xc1c0cb802d0d96)) (q (w 0x223400787a90616 0xac003800500a2 0x253c01b80530246 0x5c4b986870036) (w 0x1cbc6cb87da807b 0x9442fd86d90442 0x1e642dc803d07e6 0x1e1401a87970f22))) (q (q (w 0xbac3c680670cb6 0x1ea4187879f0616 0x14028888d001e 0x14c091802b000e) (w 0x253c00d8973006e 0x8fc051403d802e 0x65c016803d0572 0x1b2c1858307019e)) (q (w 0x144446800f0f52 0xac343800502b2 0x14c00d8123000e 0x5c4b9894f006e) (w 0x334183814c807b 0x1b1449c879e807f 0x3c3d482eb061e 0x1e641c280cf10ba))))) (q (q (q (q (w 0x86411f81c307e6 0x65c01689170136 0x1e5c01581d9008e 0x25cc029803f006a) (w 0x1a1c4a780370246 0x11e0ac801b002e 0x70c42e80cf0709 0xb404d8099076e)) (q (w 0x33c4b881ac8097 0x54c0a681bd001e 0x12402581970616 0xd401f8047007a) (w 0xac01b812300a6 0x253c343801b02b2 0xba2015c01712e6 0x48c0ec832f04c6))) (q (q (w 0x17418581a90012 0x6c0028159032a 0x5c4b9894f0d0e 0x10c01540358056) (w 0x2c7a01bc0170d0e 0x25cc01b841901ba 0x48c01f81970056 0x6c00b8687129e)) (q (w 0xe2a015c03502b2 0x65c01687b90386 0x35c064803f029e 0x5640158009023e) (w 0x253c343801b000a 0xae01a801712e6 0xd640cb82550195 0x35c0648635005a)))) (q (q (q (w 0x2442387bb023e 0xd4015805300be 0x564343894f12e6 0x1600d8005002e) (w 0x5cc24f8cb90e79 0x1400b8159061a 0x16240a1402b80c2 0x14c429684f10e7a)) (q (w 0x5c030830d093e 0xae015800502b2 0x266401587e90099 0x564186849f0a62) (w 0x184002801b002e 0x5e2d48c88800b 0xc201837317a1 0xf3c1aa88188007))) (q (q (w 0x15ac464401b95da 0xc62015c45f1042 0xbbc19f402d89aa 0xde1028516806b) (w 0x209a01ec7070679 0x157403f403f887e 0x19a423084648087 0x11e02e869719d6)) (q (w 0x2b3a024c2eb05a5 0x112412e80d50242 0x7d4366404b8012 0xdbc5d08d56809b) (w 0x146209822f185a 0x12540288de915a1 0x65a028c413096a 0x2a9a029cafd0636))))))) (q (q (q (q (q (q (w 0x24bc535405d8ad2 0xdbc4fd825907de 0x1f84100899c80c3 0x18420489411212) (w 0x1bfc19982730222 0xdbc02e80f313c6 0x1ce2e68a0080c3 0xecc12981f7032d)) (q (w 0x1a2a03bc2a5000e 0x26941ac83650ace 0x3cc03b800904ba 0x279450e8ae90bc2) (w 0x39414f4079854a 0x90c04089b1059e 0x96433581bb0122 0x14424f8ad51aae))) (q (q (w 0x3cc03c8413045e 0x14613986ff06de 0x1e61fe81b70b91 0x220c056883507e1) (w 0x147a001c07b0006 0xfe203dc3f509c6 0x1ec154867304ae 0xd438a8078810b)) (q (w 0x10441f440358d76 0x36ec493407986ca 0x2c02043c125099e 0xcec0044091810a) (w 0x2742049ca1d0042 0x2660108d691362 0x27e3a987470011 0x27a051c22110fd)))) (q (q (q (w 0xa7a056cd6909f2 0xc7c06f870b059e 0x199424f808b05c6 0x2cdc29480ad12ae) (w 0x1144dd8a6f0e8e 0x2e62768d690792 0x13a4275890d1031 0x1c2c43b829e8177)) (q (w 0x22c4d8825d003e 0x20440228747013e 0x2e46b48a6f0176 0x5cc5fa8396803f) (w 0x1af419e40b982b2 0x12da05fc5970177 0x107c0bb8c8d1336 0xd62060c5030b4e))) (q (q (w 0x1caa065c85d11d6 0x1a044a0806306c6 0x2a7c2bb40638a76 0x25400440cd8b46) (w 0x25640280211ad2 0x242f383670e55 0x13543ee40cf8592 0x34e2d98c9f0912)) (q (w 0x22c65b80130a25 0x35a400387d70f8e 0x90416086468027 0x36e29c84c081af) (w 0x10d2035c00f00d5 0x2bb422f40df81be 0x128434a40e5802e 0x6ac5b840418082))))) (q (q (q (q (w 0x2bb430a848081d7 0x65a077c26f03be 0x1b9c27285b11732 0x79414c80ee81e3) (w 0x3be61c8219025e 0x13d207ac3b515f5 0x3ee576863f0b52 0x2ea400480f5032d)) (q (w 0x232407d8af111ba 0x2c2a07ac56b0ada 0x1f645f740fb8942 0x1bf401540fd91ba) (w 0xd5425088188057 0x10fc31b40ff86a6 0x6ac2158ac706b2 0xea41da85e10012))) (q (q (w 0x284c40287f90b1a 0x4946dd4101854a 0x38434182f6820b 0x35a43f687e71366) (w 0x139437e8322820f 0x19e46fd41099ad2 0x206439b82891366 0x17d42f586530176)) (q (w 0x20ac354854b079a 0x262a05dc2f31ad2 0x42e0c0852d0f06 0x29dc26e85df034d) (w 0x35a4309801a8223 0x1fc43bd81c08037 0x10e4618411f89ca 0x65a091c481090a)))) (q (q (q (w 0x125c1164125834a 0x17ac370412f81e6 0xcac196818e8263 0x4de4238122826b) (w 0xcac28c832d0d71 0x5a40588ce48273 0x10dc03c86d5134e 0x56456f812106ca)) (q (w 0x11aa058c0b3075e 0x1682059c10b0d62 0x8c2085c721031a 0x4f608f86fd07a2) (w 0x7541d183d11025 0x1d46f486cc8287 0xdbc375840b00be 0x213405b88908293))) (q (q (w 0x195c3b682eb0292 0x19e4455872f022e 0x24fc37c86ef0de2 0x1e443cf86c50a2e) (w 0x12243cb87890f26 0x3cc09e814301e6 0x1e3c09a80f701f2 0x2de446b862b0c4a)) (q (w 0x231205bc32b0f0e 0xcac46b8b790056 0x4d63ad870c822f 0x14d438885810912) (w 0x35a42798045010e 0x235c46280ff016a 0x1e7c3bc876d16f2 0x1e240e9832b022e)))))) (q (q (q (q (q (w 0x3c08f40878f32 0xcac5bc88d7118a 0x314c3d8837e81ff 0x21c3c880ff0f3e) (w 0x1e343c987990db6 0x854043c7890f2e 0x1894448878903de 0x2de1958787016e)) (q (w 0x2f4a07fc74f025d 0x17b208bc59909ce 0x171a08fc76719a6 0xd1c3f885b701ee) (w 0xcb43c28087068a 0xcac189811f0a76 0x189446b81ef016e 0x12ac2448c54810f))) (q (q (w 0x1cd41f986db112a 0x45e3cc81170ef2 0x1e3409ec2231121 0x1cfc3cf879901e6) (w 0x12246f0850e8293 0x1db40ba873f0292 0x1e7c49f88c5022e 0x2de419587890f32)) (q (w 0x7bc3cb80b7010e 0x2f72043c09d0f26 0x2de56a8b0d113a 0x331c2458c710021) (w 0x81c04041178896 0x526103883a8103 0x23ba0a6c2070669 0x81c4ea414f840e)))) (q (q (q (w 0x54e1038c2282a3 0x9620adc20710e1 0x81c0a2415f840e 0x59e10386e8828b) (w 0x13a0b4c207031d 0x81c028404f840e 0x3ee10380fa80a3 0x1e1206dc20701b5)) (q (w 0x81c02c40038006 0x5b6002878e80b3 0x1e1c04381738c56 0x5c446240878656) (w 0x2de4043832b11ae 0x2314312802a82eb 0x164c5e282950f22 0x1e5c3c488d70656))) (q (q (w 0x1e6439f84010b16 0x2de444881750f1a 0x5e646b80870bee 0x2cc0bdc13d0e7d) (w 0x1db433b817a8167 0x2cc3c8814b14aa 0x1e7c49f87990f2e 0x2cc09e8a888167)) (q (w 0x1e5c3c687990f3e 0x162c0ba85150f12 0x2ce46b808702f2 0x159423182bf032d) (w 0x2de45a48d6b0272 0x235c043858b0166 0x2ce2ee8110810f 0x21e19580870f0d))))) (q (q (q (q (w 0x149c29685050341 0x21c3c5411182b2 0x289c1e880168273 0xa1c043814c802f) (w 0xe5c53180ec827b 0x44608884b11306 0x2e20a6c1770ced 0x8a205cc15910ea)) (q (w 0x1abc44a86bb0e5a 0x2c46c841758d6a 0x5e604383bc8163 0x2bcc6818b95142d) (w 0x60626b8b3282f7 0x352a058c0b10011 0x110441341878332 0x6240b383588313))) (q (q (w 0x9d42dd4167800e 0x162c1438767023e 0x2224644411f8c4a 0x175c3608597112a) (w 0x165c67a418998da 0xbac3f8819b09aa 0x129407941898312 0x21ac44b8082831b)) (q (w 0x12243ab82eb0e7e 0x3cc0c685b70006 0x20e3c980f706de 0xa8c175803d0afd) (w 0x52c3ab87f10b2e 0x1e34035800f0bf2 0x1e5c462802b0106 0x14d414380870f16)))) (q (q (q (w 0x18942c5811f0a76 0x4f40b9879911ae 0x1e640c4878c8057 0x1e7a01ec78b0f26) (w 0xc0bc40838056 0x162c07b836f0286 0x1e3c5bc802b0c4a 0xe46b82870c56)) (q (w 0xe7424481351389 0x2d440985350176 0x1e3453f84d50d8a 0xbcc5ff893f0006) (w 0xac312858b0f3e 0x1e245bc813911ae 0x1e64143862b0f1e 0xa2c5ff40038f26))) (q (q (w 0x1e2431282210106 0x1e645bc80030272 0x1274461400382e6 0x235c08f853b02c2) (w 0xae00186250b16 0x1e5c39f8bd70f31 0x4e466480838f3e 0x14a41f9858b0056)) (q (w 0x6c0b8800f093a 0x18ac3c7878916f2 0x2d646b86250006 0xac09c858b0105) (w 0x3c24e852907e6 0x1e245bc801b02e2 0x1894001862b0f1e 0x2ac642402b91ae))))))))) (q (q (q (q (q (q (q (q (w 0x17ac21d846d1372 0x14a405a802b191a 0x6c0b8849d001e 0x235c3158b790f1e) (w 0x5cc0018625050e 0xae2ae85548007 0x2e02041c1090479 0xfe01f89410e52)) (q (w 0x284001c09d0005 0x2860018786813b 0x4ba055c01902c5 0x1f205ac0f706a6) (w 0x163c3ce407d8882 0x100c0af80088177 0x1e641af83f3109a 0x2bc392410986de))) (q (q (w 0x248c2038151029e 0x4243c9822f12fa 0x23541b780f30be6 0x2be3c3879d0c32) (w 0x1843cf8c5316c9 0x1e1c30c88d50132 0x1e2c05d80af0f3a 0x2740438c6f0f12)) (q (w 0x26402840618006 0x1843c9861911aa 0x31bc04e80bb015e 0x1e2c3ce80030f0e) (w 0x1446a4051810e 0x5b2028c05100c3 0x205c41440998c46 0x2be0728aed0a16)))) (q (q (q (w 0xf3205dc48908ad 0x28342e341098aba 0x73401187d5002e 0x5e0288015075e) (w 0x16dc283887d063d 0x3940f980af1966 0x93c02884e5010e 0x14405082b3002e)) (q (w 0x28c3c540178aa6 0x144c59b859103a2 0x1b54089812104fa 0x2412e844900fa) (w 0x841d780230f32 0x14400a809d010e 0x32c21d848080fb 0x10ec52c810915da))) (q (q (w 0xd641f984310bd6 0x144576882f07da 0x1e7c491809d0442 0xecc3cc87930736) (w 0x21c576873b0012 0x4e41278051002a 0x1e24050855300fa 0x1cec49140a3802e)) (q (w 0xe6c593883d0912 0x93c05080870f22 0x1e4c04e879f0442 0x5c050807d0272) (w 0x1e6405185530f12 0x194403c8080802f 0x841d780231192 0x32cc0f8814880f3))))) (q (q (q (q (w 0x1e407b80ff074a 0x14405080151aea 0x35d203cc017013a 0x541d780230456) (w 0x8e00b80510142 0x8846ba8029164d 0x1e643c987910f3e 0x1e401181390f12)) (q (w 0x1632011c017013a 0x2bbc3fc816713ea 0x5c01182a51426 0x1440508015013a) (w 0xac41eb80d0802f 0x16c66281330012 0x93c24e87590e76 0x5c05080150aa6))) (q (q (w 0x5c46ba402380a2 0x5c01180510053 0xd6200bc0230b0e 0xbc1bd885d16fe) (w 0x3546d380c91a3a 0x56400a8d930012 0xaec4b9894f000a 0x8405840238d0e)) (q (w 0x284011894f002a 0x5a017c08700a2 0x1dc004405b8132 0xa945098aef02ce) (w 0x21c011802f00b6 0x1440508015013a 0x30a017c017000a 0x1de09c805b8172)))) (q (q (q (w 0x1440438017005e 0xbe3a48b58802f 0x58c07380e302d5 0x542f6802f0032) (w 0x1224426817e80f3 0x8440f816300f2 0xbc00c825d0012 0x1e7c27285ed0ece)) (q (w 0x1e543cb83a10442 0x1e243c587990f26 0x54043853b0aa6 0x27400b80510142) (w 0xa7c5178820805f 0xd6437585510a96 0x181c00c87670c12 0x2fac634845e80f3))) (q (q (w 0x974224860680fb 0x20600a80210012 0x19c2db82eb1269 0x3002051c0b501ee) (w 0x2be42e83ef00ae 0xfcc2cb8de90ccd 0x30e45c3827705d6 0x1574244863f00ce)) (q (w 0x3cc05a80930332 0x14646ba8c2d16a6 0x20b403940938442 0x33f43be877b0a96) (w 0x181c301828f032e 0x13945cc80810bda 0x219c34e815a8163 0x6bc03c82a100ce)))))) (q (q (q (q (q (w 0x1f4003825d0882 0x28c04080b10032 0x8840e9879f0126 0x1e643c987970742) (w 0x21c01787890f16 0x27400b80a100a2 0x644b48a06800f 0x181429d85ed0e62)) (q (w 0x28340d7402f89ca 0x6403e80bd0ef6 0xbc0b880b1091e 0x154a03cc0811072) (w 0xa600380510052 0x15140ce868f0ac5 0x30e40d88381001a 0xbcc2f88713126a))) (q (q (w 0xa403c879f127e 0x1e643cb822103a6 0x21c00387890f16 0x284028862f0006) (w 0x2aba003c09d002e 0x160c33e8b9903ae 0xa615d84e50fee 0x12e34380210095)) (q (w 0x17c2a880730d99 0x12cc1ac885d101e 0x32468e829f1926 0x5c004825d01aa) (w 0xa415d897302b2 0x54003804b0d0e 0x1e604380a100a2 0x1e403a8131015d)))) (q (q (q (w 0x1c34382bb12e6 0x1d604380a100a2 0x194c33a82711a2d 0xf0c3ed86850f56) (w 0x19644aa84d709b6 0x1aec35989070b32 0x74c16c86af0e5a 0x24e04c800680f3)) (q (w 0x1c2051c005049d 0x231c0ad8103001a 0x1e439b811b0232 0x1e7c36282eb12ca) (w 0x1e44051802900ea 0x25cc04480930096 0x18bc1ef8687129e 0x1c02880a1002a))) (q (q (w 0x21c3c587990442 0x27400b879703a6 0x1c3c5805b0f12 0xfb2003c051010e) (w 0x4340e5400d80ce 0x5e028800707be 0x39c411894100e5 0x5c29d85ed0e92)) (q (w 0x21c063808113c6 0x144050801507be 0x124c0044017800e 0x5457682b10e76) (w 0x12e02880070142 0xfe29d8095007d 0x23c21d82930901 0x2e0457685eb0c92))))) (q (q (q (q (w 0x1c6148848080b7 0x2e044a08b371495 0x97422485d30bd6 0x54010800901e2) (w 0x278c22c8a2e80eb 0xf7c06380b10efa 0x1e603a80f90aca 0x8645bd800d1269)) (q (w 0x362b2826f0812 0x154c086804b049d 0x19c49a404b800e 0xe9c39f83ed043e) (w 0x16c4a0800900ae 0x934127808f0be6 0xbcc3c8817515d6 0x5c3cf803f0d8a))) (q (q (w 0x12c3cb81d30aa6 0x1c04e80a1002a 0x21c3c5878900a2 0x3e46ba40158f26) (w 0x1e440c0879e802f 0x5c2c3807500f2 0x1e243c58793002a 0x1c0508051010e)) (q (w 0x12740328a08802b 0x540038413049e 0xbcc006401780a2 0x1e5c2de879f03a6) (w 0x114c2388a4b014a 0x104c3c4878b002e 0x2740288087002a 0x130c0b2400d800e)))) (q (q (q (w 0x1e5401186210262 0x25cc67886870576 0x17c2be8156802b 0x1d0c0bd81970506) (w 0xd4433e8d03157e 0x105c67880150aca 0x1a1c4a789730576 0x14400380a1010e)) (q (w 0x3403b800d02b2 0x2c5a003c051010e 0x61c1f2400d8da2 0x32640044015841a) (w 0x13e4011c0fd002f 0x25fc02a831e807f 0x165c07e86650012 0xbc444d85d709aa))) (q (q (w 0x164c01f876d030a 0x3ac584801500ce 0x18843ca8d7501ea 0x8843c9878d07fa) (w 0x5604380070f12 0x122458b8ba9032d 0x15ac2b68b870da2 0x1b0c024403f8aba)) (q (w 0x16a428386f90cca 0x1262448aed0b66 0x2c6c353800d032d 0xff401f8b090092) (w 0xc943b6400d8442 0x239c00a8791001a 0x1e5401a83611092 0x1e7411086211aea))))))) (q (q (q (q (q (q (w 0x1e4c3c683fd06be 0x27409c87890f32 0x1db2006c0a1000e 0x135427380fd002e) (w 0x157444a80eb193e 0x29643ca86c10f22 0x18846ba8b05179a 0xd7c3ce800d0f3e)) (q (w 0x1e643c983fd0442 0x1e2405081390f1a 0x34a006c007013a 0x2f343608791112a) (w 0xf43cf824f160a 0x161c1fe822118de 0x1e243c687990f26 0x21c04e800d0272))) (q (q (w 0x15ac07d400d800e 0x14441568cb0802b 0x124412b87030d32 0x5e1108003091a) (w 0xf0400b802b00fd 0xd7c28c88c914a6 0x10a015c19907fa 0xd6c2cd8557002e)) (q (w 0xac3c883e112b2 0x1ce43ab86c90332 0xd8400a884911ce 0x18846ba8795006a) (w 0x8841d0879d0f3e 0xff404e81d306be 0x1e343cc87930f2e 0x146405087890272)))) (q (q (q (w 0x5e003800d010e 0xd7c3cf803d0f39 0x1e4c3cb83fd0742 0x1e243c5878d0f32) (w 0x21c0068017013a 0x12c422f400d800e 0x1d640078236802f 0xd62c4863c8057)) (q (w 0x12746b483711411 0x154c6378001049e 0x55201fc00d000e 0x3c01582490b26) (w 0x1e6412786210442 0x31bc09c87950f1a 0x274003800d007e 0x1db4178866e8057))) (q (q (w 0xfe01a841f0fc6 0xfc2c980310e7d 0x7c1108bff0f22 0x1e2c3c686190b1e) (w 0x23543c387990f12 0x3400380030f3a 0x274043802b0a82 0x262c20d8a08807f)) (q (w 0x22a021cae70246 0x15ac4c58a090606 0x237402182970c9a 0x349a021c14d093a) (w 0x13143cf839d1752 0x1e443b680110166 0x1abc45582d70bc6 0x12740508c6d0d76))))) (q (q (q (q (w 0x466c386230f1e 0x22cc0cb85ab0cc9 0x44175827d1752 0x2c6c02186a70f12) (w 0x188c3c78087093a 0x460508139029a 0x2824646841b0bdd 0x3401f80071316)) (q (w 0x88445a887e8087 0x1e246c3820b0093 0x4428c80150086 0x274015814d0272) (w 0x3401f86230f1e 0x5608e8c988023 0x127413c82250a59 0x237400a80088087))) (q (q (w 0x188c3c7849d15e2 0x56015800d007e 0x1c54433824b0b91 0xd6c01c404b8d76) (w 0x164c311878f0c66 0x543cb4039800e 0x2124473803910de 0x4744df82490096)) (q (w 0x4e43c480430306 0x25c00886ad0b26 0x21c311878f093a 0x28401f802b000e) (w 0x1eda008c00d013a 0x8841f9804b0e72 0x1a4c09c8a090a6e 0x127400d862d001e)))) (q (q (q (w 0x1504003800308de 0x27401f862f0056 0x14a200ac011001a 0x43cf896d07e6) (w 0x31b435f89070f2e 0x58413e81390442 0x2740088587010e 0xe6006802b007e)) (q (w 0x21c17587f104f9 0x2a0c0538a608087 0x1bc0e98aeb10fe 0x1e240ad879700da) (w 0x1aec42486af0f1a 0x10c09c822118da 0x53401c84ad1316 0x2742c38541000e))) (q (q (w 0x44006802b007e 0x12c424805880a3 0x4e400380870d5a 0xfc008858700a2) (w 0x60a025c09d0056 0x14a4277898b0cfa 0x21c02583f30a62 0x34050803f0056)) (q (w 0xd740da404b80a2 0x172449a886717c2 0x1aec38a83e50692 0x212420081d30dba) (w 0x56c39f87970d46 0x12c43c4878d0eae 0x1ab42c981390096 0x1504003808700a2)))))) (q (q (q (q (q (w 0x161c00a878f0c5e 0xac01f809d0022 0x22cc0214015801a 0x122021c08704fa) (w 0x12b402187891b0e 0x5409c814d0072 0x44006803f0b0e 0x1e5a006c09d0056)) (q (w 0x1e343c8873f0062 0x3400385930f12 0x161c00a81390442 0x1e64015809d0022) (w 0x32008c061001b 0x119c66040158146 0x3b4258818b1992 0x26641ac402b8cee))) (q (q (w 0x12c415d829d16e6 0x25cc39e8397199a 0x440ac8007010e 0xc6001800d0f0e) (w 0x13201cc0990019 0x32440cb85ff03ba 0xa943368bfb1426 0x1e1c0ac80070202)) (q (w 0x1574344403f8006 0x1c5436481990ab2 0x1e343878739118e 0x1e5c0e9879f000e) (w 0x22021c0870f12 0x14d43c88805020a 0xddc021874106fe 0x1e340018787000a)))) (q (q (q (w 0x1e7c3c4894f000e 0x12600680870f2e 0x44c38f867905b5 0x182c10c8b3f0b8a) (w 0x31042ae86d30136 0x1e2400281591436 0x9c4a7805f000e 0xaec06c829f049a)) (q (w 0x1e1c0d580870d0e 0x152c021404b8006 0x14d406d86ab0c8e 0x1e1c34382bb0f12) (w 0x1e643cb85990006 0x10e00680870f3e 0x286c025863f0e61 0x364013810f0086))) (q (q (w 0x74c2cc80490356 0xd6402f803f0f2e 0xa43cf867d0262 0x1e2415d809d0072) (w 0x5640038687129e 0x540018787000a 0x21c00680110f32 0x21c018802b0062)) (q (w 0x343c3801102b2 0x35a404f400d8006 0x235451c84d50d8a 0x1e243ce879f05e6) (w 0x4604387930f16 0x2354056800f00a5 0x1c04685870022 0x1e1c63781cf0952))))) (q (q (q (q (w 0x32b200ac00d0006 0x107459e801d10da 0x9c0128a91032e 0x31bc0e7801501b2) (w 0xc3c3879d001a 0x1741f983e2802b 0xc6c57e819703ce 0x44056800f0296)) (q (w 0x163c008c0030f0e 0x1e4c420879d0c32 0x1c3c688d5016e 0x7600a800d18de) (w 0x6ac2da83891b81 0x74012caf114de 0x5463788d5016e 0x560018787001a))) (q (q (w 0x18642c7801111a9 0x1e7400680070f1a 0x5dc3c9884118de 0x2354012801502de) (w 0x540b7817718de 0x16ba008c0030f0e 0xbcc09b879f06a6 0xa54679879105d6)) (q (w 0x18645ff84fb03a6 0xffc30e878f01ba 0x1e7400684a90f26 0x31bc3c480030f0e) (w 0x87c00385930f1a 0x4439f878b013a 0x21240274015810e 0x1f8c489858f0d76)))) (q (q (q (w 0x1cfc04e8593002a 0x21c3c5879d0022 0x5f41dc4011800e 0x44c3f68d86802b) (w 0xaac270851c803b 0x1aec4f3833d0c76 0x1abc10d821d112a 0x7416c887f0d6a)) (q (w 0x33cc39f80150f26 0x23545ff80dd03a6 0x1e1c3ce800d0c32 0xbc4003878d0006) (w 0x21c3c4878b0eda 0x11400f802c802b 0x74c16c81131b0e 0x163c357889517fe))) (q (q (w 0x1aec360861911aa 0x31bc00a87e30dda 0x443b682f1013a 0x1e2400187870f3a) (w 0x18400380870f16 0x1a40a280708023 0x1d7a00ac2bb094a 0x174443185030ade)) (q (w 0x127400680071412 0x1d5c5e08014803b 0x28c427b812c802b 0x2407087050fda) (w 0x84c00680830026 0xc3c380df0022 0x242004cd69000e 0x225435d821b043a)))))))) (q (q (q (w 0x44c35a86af17b6 0x74c126810705aa 0x2429d87970b96 0x37c04e80150f1a) (w 0x1e7c17980030f0e 0x1e543c986210106 0x1e24008800d000e 0x42a004c0870f16)) (q (w 0x247c248848d07ea 0xbcc01b842913de 0x12342cf87208027 0x267c3df86710922) (w 0x91a00fc2f30436 0x195c39f82190b2e 0x1b0c3978c45160a 0x7c04286f90de2))) (q (q (w 0x15ec00982ad0552 0x17f2009c2f30b82 0xbcc01b891f091a 0xaa400f8226804b) (w 0x2e8c0538025055a 0x1e5c0a581d315d6 0x1e4462981750026 0x84c3cf82f30012)) (q (w 0x18bc3c986210106 0x1e34043878b0f12 0x27400a8795000e 0x3400880030f0e) (w 0x13 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131956496638066),(1,1523767),(2,1761313),(3,1695930),(4,1035951074027454496),(5,16980517037),(6,1966266),(7,995415378846400626),(8,2031802),(10,75264524637600318205845528),(11,9335174021314071699570),(12,14161666199),(13,9187519003931036016754),(14,75264118786712700137717917),(16,14698537099),(17,616565172073575535324156895366),(23,5132066196407620025691424876519538),(25,9335174016915689930866),(26,15100747921),(29,2170458015767001613509831021527057),(30,5132066196407250982705410706104352),(32,76171514199764863985311859),(34,990912328974418034),(35,616566985867926131068355354738),(49,5132063720829772909830683879923826),(53,76473745551076932749303922),(57,8634071641874446803142),(61,12987070831176561827872),(62,76473745551076383328977010),(65,9335174030109829611634),(67,1581242),(76,942113),(78,1523758),(82,139104932995244),(85,5132066196407472388682942389018738),(93,8006449931274043129885),(95,71633467020638500919115808),(96,9335169517713907490961),(98,126456052285468),(99,76473745654660274002067534),(102,626472622171607642006491906256),(103,2821381867769768285201828621824797949308256370),(107,1121523862712033394),(114,9335174026811630346354),(117,1044962121572868231),(118,105563586494497),(119,188591534561767633351666293580703534429275849499131936),(121,127008090284239),(123,1121523315238363340),(124,1121528813870309583),(136,1139547610023460897),(138,9335174030110500429938),(139,1135044011470102688),(146,1040430481513177223),(148,8634062628076712550547),(157,126458871070816),(159,76473745609623726764548210),(160,8671010155020405497970),(161,8523382168583600185458),(163,309519165923766780676683456544),(165,128657490829387),(166,136904298438801),(169,8523413684433464639535),(174,76473708761182573486997692),(176,9335174024612942643314),(177,626472924366146531821647741042),(180,71032915266509249379713071),(182,704545),(184,1121523315909517519),(192,5050916748228279694517825171841056),(198,1121523315238363289),(205,1139547610761625714),(208,105563586183201),(230,9335110967620418527346),(231,8892371075658583056529),(237,1139539913509134509),(241,75264524637605817912795250),(245,9335174030110165229682),(263,76171514199764863649734771),(264,7969961829223347151000),(292,75264487699076176057335889),(295,1884374),(303,102816350888050),(309,9187564043225575850098),(338,129208120270962),(343,72846267147486191104483442),(348,132505379938449),(357,41875732783973988881666786822137716850),(368,1445699466153213966),(382,4206258514807447158802),(386,1139514622124163105),(420,13577312604387119996975),(422,2292152473388800892537029227970585),(424,1121528813870252205),(459,105563317993505),(460,626471412618535671879138083004),(477,70730241089747271422132338),(524,1491059),(529,9187564045973415370897),(542,9335174030109829619916),(545,842271545871089778),(547,118211661160562),(549,1121528813467205789),(561,9187564043226246914162),(605,1085491219280551951),(626,139104933027954),(633,75264155662188648540119154),(646,712762),(651,12987070831177367224352),(652,15705333875),(657,126458468417626),(658,1139527816330846322),(681,1884275),(699,9150670557827942711496),(707,15772475506),(713,113259361722383),(731,1139547608681250930),(741,1017933926738837618),(744,75264118786712700137881800),(749,8597196169775274377330),(758,1139547610090717298),(765,309519165923762285324668370958),(771,1139547609016713330),(816,9187460452737296728210),(820,9187564043225643262066),(831,9187564043226247241842),(832,1139534964968824946),(835,123158188458017),(866,138553499271261),(883,9187564043223428407410),(894,9335174018015335997554),(904,972895731106144394),(908,13614206068893428342816),(930,1121515066753458290),(947,1139547610090455154),(952,1099002568590942322),(953,1139534962686836850),(959,1017931725836279922),(983,15436791990),(1014,986406526230118514),(1015,1139534963089514610),(1016,1139547609687883890),(1021,9335174026812368273522),(1022,16644751542),(1027,1139528917520367730),(1032,8634067138824910782578),(1037,16644882614),(1040,1139547610493419634),(1046,14832836817),(1066,1121520014421336178),(1088,1139543212648366288),(1098,3514721),(1109,3383643),(1122,1753270),(1132,2031798),(1156,139102785249468),(1183,131957099831405),(1184,132505379938511),(1209,123158188392481),(1227,132506252378321),(1231,29319845722916825407553568),(1234,124259109585010),(1252,1121528813870252208),(1281,111225344855148633803726895),(1284,1121520017039089872),(1285,1121528812863414441),(1288,118211594018951),(1319,1499182),(1325,5050916748228279694518374927663136),(1340,1139544860908806301),(1352,132503232192657),(1379,127008761258150),(1408,11806479192865622130720),(1433,5050916748228279694518374927654944),(1446,819738705199775883),(1451,9335110971468507898056),(1468,1884215),(1471,1058460275534569670),(1482,1121523315305160857),(1535,15503081578),(1538,1531950),(1566,128107534688406),(1572,1121528813870399654),(1577,138553095626845),(1580,1884342),(1617,1085466478122467473),(1626,1085496716705767594),(1653,1121528813870096557),(1657,23878683284360327426474001),(1658,279807093454708262015361998880),(1665,1121528813870317752),(1693,1925302),(1695,1884247),(1714,1058470170803527819),(1716,120410953375858),(1722,1753203),(1755,12766200854575686836250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x108c15085f5017d 0xbcc0c1864d0c8a 0x174400e85db032e 0xabc3a281170f3e) (w 0x282c2a9808303c6 0x540748009093a 0x1e240068007013a 0xc3c380870f16)) (q (w 0x45405240098022 0x26004824e8027 0x2e006800b0149 0x562b280eb0045) (w 0x74c624819901dd 0x1e7c17987970a32 0x1b1400a876c803b 0x1e7c3c98b3309ce))) (q (q (w 0x2c041ad82e0802b 0xfcc25d82a108fa 0x12745048d03041e 0x35d400e8041002a) (w 0x3404e800b0f3e 0xc3c380110012 0x1e34043878b0f12 0x33ac484400b800e)) (q (w 0x1594052882106a2 0x20440c08790802b 0xae43c9866908c2 0x1cfc54889c9084a) (w 0x543cf82f319e6 0x161c3738a4f03a6 0x1e2c3c6800b17fe 0x21c00487870f12)))) (q (q (q (w 0x4400680070006 0x45a004c099000f 0x3404389730222 0x73c0cb400b82b2) (w 0x1a1c69f86e7008e 0x2c00481a10896 0x1c0ac816d0f0e 0x3400180870022)) (q (w 0x19fc0f187ae8007 0x1f42f64007932e 0x2e16880028013 0xa006c3290005) (w 0x110c0014011980a 0x7e0958002803b 0xa011c1270005 0xb740014025865e))) (q (q (w 0xa616f8002804f 0xa015c25f0005 0x2c01d402d8fde 0xde6b280028063) (w 0x143201cc1290005 0x76c001400b8016 0xfe18280028077 0xa020c77f0005)) (q (w 0x4fc001404394f2 0x3b40a683968007 0x2e005878e8093 0x106201bc3b3006d) (w 0xbfc0a3404b804a 0x1494060404d89ce 0x12c0d08397007e 0x13e0128d3a807f))))) (q (q (q (q (w 0x1fb41dd80391699 0x44041803c8073 0x1c6450140518096 0x14e008893f0f32) (w 0x8c38880bb0ed9 0x7e6b48039003e 0x12fc24880a905f9 0x1b140a585171b6e)) (q (w 0x225403d801f0f22 0xd0435d86c11156 0x1e7c029826b0432 0x2364314879500a2) (w 0x1e34343804f0096 0x1e2c3c382a30f26 0xd2200fc8c50eae 0x1c49f87990e32))) (q (q (w 0x3c3cf852907e6 0x12743ca801b02c2 0x12c46c88c50c52 0x1e1c3ab82a30022) (w 0x3e00288c4800f 0x13c00f878b000e 0x12c0094007804a 0x11d45bf86608027)) (q (w 0x642238163105a 0x734008802502d2 0x84200fc04b01ca 0x7c30380270066) (w 0x206a00fc04b004a 0x12c012801102d2 0x93a00fc007003e 0x7c02580250ff6)))) (q (q (q (w 0x2b1c09281528067 0x269401d8b5706ca 0x9400882a50ee6 0xdcc0a040398096) (w 0xdc01d801d032e 0x12c1528039005a 0x9401987fc805b 0xa465a401f803e)) (q (w 0x12c2d1843d0336 0x33400c8c3c8053 0xce2d185771102 0x25040ae8027100d) (w 0x12c0148033081e 0xb400f87af005a 0x16da00fc007004a 0x236402580f70006))) (q (q (w 0x312001c007004a 0x9e26a84d90086 0x267c17583990fe1 0x88409d8523004e) (w 0x58c24484a10f16 0x17b43b88019005e 0x44003802509ca 0xc29d86810f32)) (q (w 0xc40d804b003e 0x3e446c4003804a 0x660038003004a 0x17b437e847500e5) (w 0x25041ef80c703d6 0x72013c04b0d02 0x35a42e580cf1422 0x250401380630042)))))) (q (q (q (q (w 0x6429d86810082 0x7c003804b0006 0xfa001c025118a 0xe00186870222) (w 0x1e1c362834d0f25 0x50c244878b0eae 0x5c407b80f30f32 0x12c00380250022)) (q (w 0x2312001c00b0006 0x1c012800301f2 0xc0128c588007 0x1ff2001c02511b2) (w 0xc00286870092 0x112001c00d004a 0x16011804b09e6 0x1e27382ff14b5))) (q (q (w 0xb2c0b780471945 0xc025856501ae 0x1294055806a8033 0x1d9c2f6802b0012) (w 0x2312004c0030096 0xc008803d031a 0x314c67a401d8096 0x1db40c680050f1a)) (q (w 0x1e7c49f804d118a 0x440018799003a 0x13c3cb87930f16 0x1600288c4803b) (w 0xc43c6818d0015 0x1cfc002879118a6 0x1e7c003876d0032 0x12c001801d002a)))) (q (q (q (w 0x13c3cb87930f16 0x9446c878716f2 0x582002c025001e 0x1e001804b0962) (w 0x2e001804b002d 0x4c00584ed0011 0x13c46c80070a76 0x17ec3c84007800a)) (q (w 0x6c124878d0b26 0x1e644628001031a 0x12c45ca819708c6 0x1cfc10f804b10aa) (w 0x2de40088003006a 0x1e1c3cb879f11b2 0x1402780070f16 0xd004a))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h59 h79 h95 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4124,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1120 82),Z2021,Z2994⟩,⟨(R Z347 u79 79),(R u82 Z1332 82),(R (R Z2219 u111 111) u123 123),Z3417⟩,⟨Z607,Z1528,Z2370,Z3793⟩,⟨Z823,(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z3959⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1191,Z2055,(R u63 (R u59 Z3029 59) 63)⟩,⟨Z404,Z1394,Z2257,Z3540⟩,⟨Z651,Z1548,(R (R Z2460 u47 47) u64 64),Z3848⟩,⟨Z951,(R Z1874 u33 33),(R Z2776 u50 50),Z4019⟩⟩,⟨⟨(R u65 Z226 65),Z1228,Z2100,Z3112⟩,⟨Z460,Z1436,(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨Z704,(R (R Z1631 u31 31) u64 64),Z2594,Z3900⟩,⟨(R u82 Z1000 82),Z1905,Z2859,Z4050⟩⟩,⟨⟨Z293,(R Z1282 u81 81),(R u98 Z2154 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z558,Z1478,Z2342,Z3697⟩,⟨Z791,(R Z1770 u33 33),Z2665,Z3931⟩,⟨Z1069,(R (R Z1979 u47 47) u55 55),Z2922,Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4131,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1151 u31 31) u55 55),Z2040,Z3001⟩,⟨Z353,(R u59 Z1345 59),Z2223,Z3458⟩,⟨Z613,Z1533,Z2376,Z3803⟩,⟨(R Z828 u79 79),(R u98 Z1827 98),Z2733,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨Z175,Z4165,Z175,Z175⟩,Z1202,Z2059,(R u63 (R u59 Z3036 59) 63)⟩,⟨(R u1 Z424 1),Z1406,Z2262,Z3559⟩,⟨Z663,(R u127 (R u95 Z1583 95) 127),(R (R Z2482 u111 111) u128 128),Z3866⟩,⟨Z962,Z1886,Z2787,Z4034⟩⟩,⟨⟨(R u65 Z233 65),Z1232,Z2109,(R (R Z3120 u123 123) u128 128)⟩,⟨Z486,Z1440,Z2309,Z3639⟩,⟨Z715,(R u95 Z1640 95),(R u59 Z2614 59),Z3906⟩,⟨(R u82 Z1010 82),(R u98 Z1932 98),(R (R Z2884 u55 55) u64 64),Z4056⟩⟩,⟨⟨Z307,(R u18 Z1290 18),(R u98 Z2161 98),Z3319⟩,⟨Z565,(R Z1498 u125 125),Z2356,Z3739⟩,⟨Z795,Z1780,Z2680,Z3938⟩,⟨(R Z1075 u81 81),(R (R Z2005 u111 111) u119 119),Z2948,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4137,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u95 Z1157 95),Z2044,(R Z3012 u114 114)⟩,⟨Z387,Z1369,Z2241,Z3496⟩,⟨Z617,Z1538,Z2380,Z3816⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z187,Z1215,Z2063,(R u59 Z3073 59)⟩,⟨(R u65 Z441 65),Z1423,Z2268,Z3591⟩,⟨(R Z667 u79 79),(R u127 (R u95 Z1594 95) 127),(R (R Z2486 u111 111) u128 128),Z3875⟩,⟨(R u18 Z974 18),Z1893,Z2794,Z4040⟩⟩,⟨⟨Z244,(R Z1259 u17 17),(R Z2116 u97 97),(R (R Z3198 u61 61) u64 64)⟩,⟨(R Z509 u66 66),Z1447,(R (R Z2326 u111 111) u125 125),Z3651⟩,⟨Z720,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2636,Z3914⟩,⟨Z1023,(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128),Z4063⟩⟩,⟨⟨(R Z322 u15 15),(R u18 Z1303 18),(R u59 Z2173 59),Z3327⟩,⟨Z594,Z1503,Z2361,Z3759⟩,⟨Z815,Z1790,Z2691,Z3945⟩,⟨(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4154,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,Z2051,(R u63 (R u59 Z3019 59) 63)⟩,⟨Z400,Z1375,Z2253,Z3506⟩,⟨Z637,Z1542,(R (R Z2456 u47 47) u64 64),Z3829⟩,⟨Z917,(R u98 Z1841 98),Z2755,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z194,Z1224,Z2091,(R u59 Z3080 59)⟩,⟨(R u65 Z449 65),Z1429,Z2275,Z3613⟩,⟨Z694,Z1620,Z2525,Z3881⟩,⟨(R u18 Z985 18),(R Z1900 u97 97),(R Z2801 u114 114),Z4046⟩⟩,⟨⟨Z281,Z1271,(R u98 Z2145 98),Z3220⟩,⟨Z546,(R (R Z1471 u31 31) u61 61),Z2333,Z3682⟩,⟨Z777,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2645 u119 119) u123 123),Z3923⟩,⟨Z1057,(R u98 Z1949 98),(R Z2911 u128 128),Z4069⟩⟩,⟨⟨Z333,(R u82 Z1323 82),Z2205,Z3339⟩,⟨Z600,Z1510,Z2365,Z3764⟩,⟨Z819,(R Z1795 u97 97),(R Z2699 u114 114),Z3952⟩,⟨(R u82 Z1113 82),Z2016,Z2977,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4127,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1121 82),Z2028,Z2995⟩,⟨(R Z350 u79 79),(R u82 Z1334 82),(R Z2220 u123 123),Z3445⟩,⟨Z608,Z1529,Z2371,Z3799⟩,⟨(R Z824 u79 79),(R u34 Z1813 34),(R (R Z2724 u55 55) u61 61),Z3960⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4161,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1192,Z2056,(R u63 (R u59 Z3030 59) 63)⟩,⟨Z405,Z1400,Z2258,Z3542⟩,⟨Z652,Z1549,Z2472,Z3849⟩,⟨Z952,Z1880,Z2781,Z4022⟩⟩,⟨⟨(R u65 Z227 65),Z1229,Z2102,Z3117⟩,⟨Z471,Z1437,(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨Z706,(R u95 Z1633 95),(R u59 Z2602 59),Z3901⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),(R (R Z2880 u55 55) u64 64),Z4053⟩⟩,⟨⟨(R Z295 u66 66),(R Z1285 u81 81),(R u98 Z2157 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z559 u79 79),Z1479,Z2343,Z3733⟩,⟨Z792,Z1777,(R Z2671 u50 50),Z3934⟩,⟨(R Z1070 u81 81),(R (R Z1982 u47 47) u55 55),(R u59 Z2928 59),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4132,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1153 u31 31) u55 55),Z2041,Z3003⟩,⟨Z378,(R u59 Z1350 59),Z2230,Z3488⟩,⟨Z614,Z1534,Z2377,Z3806⟩,⟨(R u18 Z891 18),(R u98 Z1828 98),Z2736,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨Z176,Z1210,Z2060,(R u63 (R u59 Z3037 59) 63)⟩,⟨(R u65 Z434 65),Z1407,Z2265,Z3560⟩,⟨Z664,(R u127 (R u95 Z1586 95) 127),(R Z2483 u111 111),Z3868⟩,⟨Z963,Z1887,Z2788,Z4035⟩⟩,⟨⟨(R u65 Z237 65),Z1233,(R Z2112 u97 97),(R Z3121 u123 123)⟩,⟨Z489,Z1441,(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨Z717,Z1644,Z2623,Z3909⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),Z2897,Z4059⟩⟩,⟨⟨Z310,(R u18 Z1297 18),(R u98 Z2163 98),Z3321⟩,⟨Z579,Z1500,Z2357,Z3741⟩,⟨Z796,Z1781,Z2681,Z3939⟩,⟨Z1076,(R Z2006 u111 111),Z2958,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4139,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1158,Z2045,(R Z3015 u114 114)⟩,⟨Z391,Z1370,Z2242,Z3498⟩,⟨Z618,Z1539,Z2381,Z3823⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),(R Z2751 u125 125),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R Z188 u66 66),Z1218,Z2064,(R u59 Z3074 59)⟩,⟨(R u65 Z443 65),Z1424,Z2269,Z3594⟩,⟨(R Z668 u79 79),(R u127 (R u95 Z1597 95) 127),(R Z2487 u128 128),Z3877⟩,⟨(R u18 Z981 18),Z1894,Z2795,Z4041⟩⟩,⟨⟨Z275,Z1265,(R u34 Z2119 34),(R (R Z3199 u61 61) u64 64)⟩,⟨(R Z510 u66 66),Z1455,(R (R Z2328 u111 111) u125 125),Z3652⟩,⟨Z721,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3917⟩,⟨Z1038,(R u98 Z1943 98),(R (R Z2907 u119 119) u128 128),Z4064⟩⟩,⟨⟨Z329,(R u82 Z1316 82),(R u59 Z2184 59),Z3328⟩,⟨Z595,Z1504,Z2362,Z3761⟩,⟨Z816,Z1791,Z2693,Z3946⟩,⟨(R u82 Z1103 82),Z2011,(R (R Z2964 u123 123) u125 125),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1184,Z2052,(R u63 (R u59 Z3023 59) 63)⟩,⟨Z401,(R u95 Z1379 95),Z2254,Z3525⟩,⟨Z638,Z1545,(R Z2457 u47 47),Z3830⟩,⟨Z935,Z1850,Z2756,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z205 1),Z1225,Z2093,(R u59 Z3081 59)⟩,⟨(R u65 Z450 65),Z1430,Z2276,Z3614⟩,⟨Z695,(R (R Z1628 u31 31) u64 64),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3895⟩,⟨(R u82 Z997 82),(R Z1901 u97 97),(R Z2802 u114 114),Z4047⟩⟩,⟨⟨Z282,Z1274,(R u98 Z2148 98),Z3222⟩,⟨Z547,(R (R Z1473 u31 31) u61 61),Z2335,Z3684⟩,⟨Z788,Z1746,(R (R Z2646 u119 119) u123 123),Z3924⟩,⟨Z1058,(R u98 Z1950 98),Z2912,Z4070⟩⟩,⟨⟨Z336,(R u82 Z1325 82),Z2211,Z3341⟩,⟨Z601,Z1513,Z2367,Z3767⟩,⟨Z820,(R Z1796 u97 97),Z2700,Z3955⟩,⟨(R u82 Z1114 82),Z2017,Z2978,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4128,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1126,Z2031,Z2997⟩,⟨(R Z351 u79 79),Z1337,(R (R Z2221 u111 111) u123 123),Z3451⟩,⟨Z611,Z1530,Z2374,Z3800⟩,⟨(R Z826 u79 79),Z1824,(R (R Z2726 u55 55) u61 61),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨Z139,Z4163,Z139,Z139⟩,Z1197,Z2057,(R u63 (R u59 Z3031 59) 63)⟩,⟨(R u1 Z415 1),Z1401,Z2259,Z3543⟩,⟨Z653,Z1550,Z2474,Z3852⟩,⟨Z953,Z1881,Z2782,Z4030⟩⟩,⟨⟨(R u65 Z231 65),Z1230,Z2103,(R (R Z3118 u123 123) u128 128)⟩,⟨Z472,Z1438,(R (R Z2302 u47 47) u61 61),Z3620⟩,⟨Z710,(R u95 Z1635 95),(R u59 Z2603 59),Z3902⟩,⟨(R u82 Z1008 82),(R u34 Z1917 34),(R (R Z2881 u55 55) u64 64),Z4054⟩⟩,⟨⟨(R Z296 u66 66),(R Z1286 u81 81),(R u98 Z2158 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z560 u79 79),(R u95 Z1484 95),Z2344,Z3735⟩,⟨Z793,Z1778,Z2678,Z3935⟩,⟨(R Z1071 u81 81),(R (R Z1983 u47 47) u55 55),Z2946,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4135,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1154 u31 31) u55 55),Z2042,Z3004⟩,⟨Z384,(R u59 Z1356 59),Z2236,Z3493⟩,⟨Z615,Z1535,Z2378,Z3808⟩,⟨(R u18 Z894 18),(R u98 Z1829 98),(R (R Z2747 u119 119) u125 125),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z184,Z1212,Z2061,(R u59 Z3042 59)⟩,⟨(R u65 Z437 65),Z1411,Z2266,Z3561⟩,⟨(R Z665 u79 79),(R u127 (R u95 Z1588 95) 127),(R (R Z2484 u111 111) u128 128),Z3873⟩,⟨(R Z964 u81 81),Z1888,Z2789,Z4038⟩⟩,⟨⟨(R u65 Z238 65),Z1235,(R Z2114 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨Z497,Z1442,(R Z2324 u111 111),Z3642⟩,⟨Z718,Z1649,Z2624,Z3912⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),Z2898,Z4060⟩⟩,⟨⟨Z316,(R u18 Z1299 18),Z2166,Z3323⟩,⟨Z581,Z1501,Z2358,Z3756⟩,⟨Z797,Z1782,Z2682,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u18 Z1088 18),(R (R Z2008 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4140,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u95 Z1160 95),Z2046,(R Z3016 u114 114)⟩,⟨Z392,(R u95 Z1372 95),Z2250,Z3500⟩,⟨Z625,Z1540,Z2435,Z3826⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),(R (R Z2752 u119 119) u125 125),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R Z190 u66 66),Z1222,Z2065,(R u59 Z3075 59)⟩,⟨(R u65 Z446 65),Z1427,Z2271,Z3595⟩,⟨(R Z670 u79 79),(R u95 (R Z1600 u79 79) 95),Z2488,Z3878⟩,⟨(R u18 Z983 18),Z1898,Z2799,Z4044⟩⟩,⟨⟨Z276,Z1267,(R u34 Z2131 34),(R (R Z3200 u61 61) u64 64)⟩,⟨Z541,(R (R Z1469 u31 31) u61 61),Z2329,Z3661⟩,⟨Z722,(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3918⟩,⟨(R Z1044 u17 17),(R u98 Z1944 98),(R (R Z2909 u119 119) u128 128),Z4067⟩⟩,⟨⟨Z330,(R u82 Z1319 82),Z2198,Z3335⟩,⟨Z597,Z1507,Z2363,Z3762⟩,⟨Z817,Z1792,(R Z2696 u114 114),Z3949⟩,⟨(R u82 Z1107 82),Z2013,Z2965,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4157,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1187,Z2053,(R u63 (R u59 Z3024 59) 63)⟩,⟨Z402,(R u95 Z1384 95),Z2255,Z3536⟩,⟨(R Z639 u15 15),Z1546,(R (R Z2458 u47 47) u64 64),Z3831⟩,⟨(R Z941 u17 17),Z1852,Z2761,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z211 1),Z1226,Z2094,Z3085⟩,⟨(R u65 Z452 65),Z1432,Z2283,Z3615⟩,⟨Z701,(R (R Z1629 u31 31) u64 64),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3896⟩,⟨(R u82 Z998 82),(R Z1903 u97 97),(R Z2804 u114 114),Z4048⟩⟩,⟨⟨Z287,Z1277,(R u98 Z2151 98),Z3223⟩,⟨Z548,(R u95 Z1474 95),Z2339,Z3686⟩,⟨Z789,Z1751,Z2647,Z3928⟩,⟨Z1059,Z1955,(R u59 Z2915 59),Z4073⟩⟩,⟨⟨Z342,(R u82 Z1328 82),(R (R Z2217 u111 111) u123 123),Z3385⟩,⟨Z605,Z1515,Z2368,Z3773⟩,⟨Z821,Z1799,Z2710,Z3956⟩,⟨(R u82 Z1115 82),Z2019,(R Z2989 u50 50),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4129,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,Z2039,Z2998⟩,⟨(R Z352 u79 79),Z1341,(R (R Z2222 u111 111) u123 123),Z3452⟩,⟨Z612,Z1532,Z2375,Z3801⟩,⟨(R Z827 u79 79),(R u98 Z1826 98),Z2732,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨Z172,Z4164,Z172,Z172⟩,Z1200,Z2058,(R u63 (R u59 Z3035 59) 63)⟩,⟨(R u1 Z423 1),Z1404,Z2261,Z3553⟩,⟨Z654,Z1551,Z2476,Z3854⟩,⟨Z961,Z1882,Z2783,Z4032⟩⟩,⟨⟨(R u65 Z232 65),Z1231,Z2106,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z483 u2 2),Z1439,Z2307,Z3632⟩,⟨Z713,(R u95 Z1638 95),(R u59 Z2608 59),Z3903⟩,⟨(R u82 Z1009 82),(R u34 Z1918 34),(R (R Z2883 u55 55) u64 64),Z4055⟩⟩,⟨⟨Z300,(R Z1287 u81 81),(R u98 Z2160 98),(R Z3229 u128 128)⟩,⟨(R Z564 u79 79),(R u95 Z1485 95),Z2345,Z3738⟩,⟨Z794,Z1779,Z2679,Z3936⟩,⟨(R Z1072 u81 81),(R (R Z1984 u47 47) u55 55),Z2947,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4136,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1155 u31 31) u55 55),Z2043,Z3007⟩,⟨Z385,(R u95 Z1368 95),Z2240,Z3495⟩,⟨Z616,Z1536,Z2379,Z3809⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1836 98),(R (R Z2748 u119 119) u125 125),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z185,Z1213,Z2062,Z3071⟩,⟨(R u65 Z440 65),Z1413,Z2267,Z3589⟩,⟨(R Z666 u79 79),(R u127 (R u95 Z1592 95) 127),(R (R Z2485 u111 111) u128 128),Z3874⟩,⟨(R Z966 u81 81),Z1892,Z2793,Z4039⟩⟩,⟨⟨(R u65 Z239 65),Z1248,(R Z2115 u97 97),Z3177⟩,⟨Z498,Z1446,(R (R Z2325 u111 111) u125 125),Z3644⟩,⟨Z719,(R Z1658 u128 128),Z2630,Z3913⟩,⟨Z1021,(R u98 Z1938 98),Z2901,Z4061⟩⟩,⟨⟨Z319,(R u18 Z1302 18),Z2170,Z3325⟩,⟨Z593,Z1502,Z2359,Z3758⟩,⟨Z814,Z1789,Z2690,Z3944⟩,⟨(R u18 Z1089 18),(R (R Z2009 u111 111) u119 119),(R (R Z2960 u123 123) u125 125),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4153,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u95 Z1166 95),Z2047,(R Z3017 u114 114)⟩,⟨Z398,(R u95 Z1373 95),Z2252,Z3505⟩,⟨Z628,Z1541,Z2453,Z3827⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1840 98),Z2753,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R Z191 u66 66),Z1223,(R Z2088 u33 33),(R u59 Z3079 59)⟩,⟨(R u65 Z447 65),Z1428,Z2273,Z3596⟩,⟨Z671,Z1606,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3879⟩,⟨(R u18 Z984 18),(R Z1899 u97 97),(R Z2800 u114 114),Z4045⟩⟩,⟨⟨Z277,Z1268,(R u34 Z2132 34),(R (R Z3201 u61 61) u64 64)⟩,⟨Z542,(R (R Z1470 u31 31) u61 61),Z2332,Z3680⟩,⟨Z723,(R u98 Z1739 98),(R Z2644 u123 123),(R (R Z3919 u15 15) u79 79)⟩,⟨Z1053,(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128),Z4068⟩⟩,⟨⟨Z332,(R u82 Z1322 82),Z2200,Z3337⟩,⟨Z599,Z1509,Z2364,Z3763⟩,⟨Z818,(R Z1794 u97 97),(R Z2697 u114 114),Z3951⟩,⟨(R u82 Z1109 82),Z2014,Z2966,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1190,Z2054,(R u63 (R u59 Z3025 59) 63)⟩,⟨Z403,(R Z1391 u123 123),Z2256,Z3538⟩,⟨Z650,Z1547,(R (R Z2459 u47 47) u64 64),Z3832⟩,⟨Z950,Z1866,Z2773,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z225 65),Z1227,Z2096,Z3111⟩,⟨Z455,Z1433,(R (R Z2297 u47 47) u61 61),Z3617⟩,⟨Z703,(R (R Z1630 u31 31) u64 64),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u82 Z999 82),(R Z1904 u97 97),(R Z2805 u114 114),Z4049⟩⟩,⟨⟨Z288,Z1280,(R u98 Z2152 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z554,(R u95 Z1475 95),Z2341,Z3688⟩,⟨Z790,Z1752,Z2653,Z3930⟩,⟨Z1065,Z1958,(R u59 Z2916 59),Z4074⟩⟩,⟨⟨Z345,(R u82 Z1329 82),(R Z2218 u111 111),Z3397⟩,⟨Z606,Z1516,Z2369,Z3774⟩,⟨Z822,(R u34 Z1810 34),(R (R Z2721 u55 55) u61 61),Z3957⟩,⟨(R u82 Z1119 82),Z2020,Z2992,Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
