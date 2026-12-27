import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2390302 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14362001472) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1450033) (lf 118761685926086) (lf 139104664527069)) (node (node (lf 79724190736521) (lf 16644874360) (lf 79724190736521) (lf 79724190736521)) (lf 68723839311931) (lf 123709890978005) (lf 3162451)) (node (lf 119309428007061) (lf 15638012041) (lf 66528037642343) (lf 3539325)) (node (lf 123705863938193) (lf 123709085573321) (lf 132507057660081) (lf 1335360))) (node (node (node (lf 13355901063) (lf 15704342595) (lf 13355901063) (lf 13355901063)) (lf 92484965266054652776169490) (lf 119311441764505) (lf 3383707)) (node (node (lf 3422724115) (lf 138555109113976) (lf 3422724115) (lf 3422724115)) (lf 1441187618644951072) (lf 9298167940976811344076) (lf 3440993)) (node (lf 120407060603027) (lf 1053962173398221003) (lf 7315742795) (lf 131951059927056)) (node (lf 1876141) (lf 8855446076609772716176) (lf 133605898215603) (lf 16912449571))) (node (node (node (lf 13624254603) (lf 14362124374) (lf 13624254603) (lf 13624254603)) (lf 12416622741) (lf 9150593986187843240088) (lf 3408183)) (node (lf 10182981059645553156114) (lf 56630151028807) (lf 123709622460577) (lf 3244397)) (node (lf 8117288054694580748428) (lf 15906611405) (lf 132507057873101) (lf 10201374744)) (node (lf 11342766217) (lf 120410953375891) (lf 136905641320661) (lf 16643981358))) (node (node (node (lf 774704907479523466) (lf 15033213024) (lf 774704907479523466) (lf 774704907479523466)) (lf 66524279136281) (lf 120960977617050) (lf 3195205)) (node (lf 14429659287) (lf 1035945575462789254) (lf 1908965) (lf 3252619)) (node (lf 53328528777241) (lf 114363102445710) (lf 876623) (lf 119857237147676)) (node (lf 4094042157) (lf 16443449557) (lf 1693419988130267192) (lf 16912449590)))) (node (node (node (node (lf 1204363) (lf 1876032) (lf 1204363) (lf 1204363)) (lf 62126769446959) (lf 118211594469526) (lf 139104597409980)) (node (node (lf 114908697059465) (lf 133056342933606) (lf 114908697059465) (lf 114908697059465)) (lf 35738221912093) (lf 139103053766869) (lf 3490135)) (node (lf 7969714099905612644488) (lf 58829979639883) (lf 136905372803303) (lf 10939924496)) (node (lf 1368227) (lf 123709085573265) (lf 132506990543024) (lf 15033172003))) (node (node (node (lf 40134926082057) (lf 117661569302606) (lf 40134926082057) (lf 40134926082057)) (lf 133052988022946) (lf 136903762043081) (lf 3277077)) (node (lf 5570453523) (lf 811075) (lf 1843297) (lf 3539297)) (node (lf 981870491076804746) (lf 1679437) (lf 130307900334283) (lf 85772107743256)) (node (lf 30239724216359) (lf 63228026216531) (lf 1099011914909499570) (lf 524334))) (node (node (node (lf 11476885643) (lf 131955757547606) (lf 11476885643) (lf 11476885643)) (lf 16443154581) (lf 1794139) (lf 3391803)) (node (lf 117108525670547) (lf 118211393167559) (lf 123709555343520) (lf 3211631)) (node (lf 8117414157133615890572) (lf 1695823) (lf 130307900154029) (lf 131951596797976)) (node (lf 15637815465) (lf 981902380739747986) (lf 134706483601589) (lf 548918))) (node (node (node (lf 43431850270731) (lf 131956428636256) (lf 43431850270731) (lf 43431850270731)) (lf 136901614280857) (lf 53332555817045) (lf 3342661)) (node (lf 963853893275631750) (lf 5973352521) (lf 57731273482279) (lf 3449251)) (node (lf 35736342700049) (lf 53331750412361) (lf 647215) (lf 128653330300956)) (node (lf 11611234445) (lf 16443416725) (lf 136905641238745) (lf 14362001466)))) (node (node (node (node (lf 4764917767) (lf 16241279040) (lf 4764917767) (lf 4764917767)) (lf 62126769446953) (lf 66526963769431) (lf 3162371)) (node (node (lf 114910844559501) (lf 133056611369066) (lf 114910844559501) (lf 114910844559501)) (lf 103915929829532) (lf 139103053766813) (lf 3440987)) (node (lf 7969822190145161560200) (lf 113813212455051) (lf 136904835915945) (lf 9664200720)) (node (lf 10773348927599370633250) (lf 132505178579089) (lf 64329148555315) (lf 15436374118))) (node (node (node (lf 110511187435657) (lf 126457662455886) (lf 110511187435657) (lf 110511187435657)) (lf 7852171315) (lf 123709622493337) (lf 3195173)) (node (lf 12013723795) (lf 1745097) (lf 1585320401323098192) (lf 3309923)) (node (lf 88521223397517) (lf 7315529805) (lf 1062978719843958954) (lf 10200989720)) (node (lf 92370185240710) (lf 102158438020455122562727954) (lf 66528306159701) (lf 14630469678))) (node (node (node (lf 24740957921293) (lf 123159932829786) (lf 24740957921293) (lf 24740957921293)) (lf 1396146674501730326) (lf 1558296054712582170) (lf 3350935)) (node (lf 954862087250813074) (lf 118210990497927) (lf 1053968771944571042) (lf 3359091)) (node (lf 1319055) (lf 12322785372643846045710) (lf 8855504637150434525356) (lf 10940022812)) (node (lf 1400875) (lf 1744981) (lf 139104664330421) (lf 15033172022))) (node (node (node (lf 9731956871) (lf 15435874405) (lf 9731956871) (lf 9731956871)) (lf 33539064487963) (lf 68725718605909) (lf 3342663)) (node (lf 48932092911641) (lf 14564270279) (lf 6913024039) (lf 3187075)) (node (lf 10805813401) (lf 62128917192781) (lf 7584194641) (lf 138548935098396)) (node (lf 15906250925) (lf 47834326425623) (lf 136905573990584) (lf 15435874362)))) (node (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (lf 97318323159184) (lf 66526963769417) (lf 3449251)) (node (node (lf 7674566190327676371080) (lf 136355548954736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35738221944865) (lf 123709890863261) (lf 3244381)) (node (lf 50031738707979) (lf 129207314800843) (lf 8855486620552901755048) (lf 123154966773776)) (node (lf 1417385) (lf 132506252353681) (lf 1666395641519685682) (lf 16107462768))) (node (node (node (lf 2885902347) (lf 136353267253326) (lf 2885902347) (lf 2885902347)) (lf 12416622771) (lf 136904298930329) (lf 3326245)) (node (lf 14161436819) (lf 1876181) (lf 12986944727638820388896) (lf 3228009)) (node (lf 121506572230805) (lf 13758980237) (lf 68727060930637) (lf 113259898847256)) (node (lf 7046832169) (lf 133605361361107) (lf 112434528969722038816768052) (lf 15435874350))) (node (node (node (lf 95118293049483) (lf 131956025983066) (lf 95118293049483) (lf 95118293049483)) (lf 35737953558569) (lf 121510733373595) (lf 3506497)) (node (lf 47832446984199) (lf 127007486173319) (lf 860261) (lf 3539315)) (node (lf 87971266216078) (lf 113813078204559) (lf 925799) (lf 10469507100)) (node (lf 129204227498123) (lf 14832804051) (lf 9298262528114529304756) (lf 15704342582))) (node (node (node (lf 13892706439) (lf 16107044965) (lf 13892706439) (lf 13892706439)) (lf 1414162721943142426) (lf 68725987057741) (lf 3195211)) (node (lf 101715094462613) (lf 15638077641) (lf 1044962122311188646) (lf 3416479)) (node (lf 15100813465) (lf 62128917192721) (lf 7583965233) (lf 1335350)) (node (lf 26941189349415) (lf 1540278906820018198) (lf 1711436585663037532) (lf 16643981370))))) (node (node (node (node (node (lf 1138823) (lf 14630469696) (lf 1138823) (lf 1138823)) (lf 35737416622125) (lf 972895731106496662) (lf 139104664395965)) (node (node (lf 97316511015053) (lf 16912449637) (lf 97316511015053) (lf 97316511015053)) (lf 68723570860085) (lf 123709890977997) (lf 3359063)) (node (lf 101715631349897) (lf 8560262142083443769480) (lf 62129454243913) (lf 3383707)) (node (lf 123705863905425) (lf 132505178595529) (lf 132506789224625) (lf 13825761358))) (node (node (node (lf 13356032135) (lf 16107044931) (lf 13356032135) (lf 13356032135)) (lf 92487031301390908245950482) (lf 123709622509769) (lf 3326217)) (node (lf 1812127763) (lf 581699) (lf 8265136760400524181660) (lf 3473761)) (node (lf 120407060603019) (lf 981897982156300426) (lf 7315742763) (lf 133050571571216)) (node (lf 1876149) (lf 1728595) (lf 134156727894226) (lf 16912769148))) (node (node (node (lf 10403045515) (lf 15369683030) (lf 10403045515) (lf 10403045515)) (lf 16443187381) (lf 9150562459341049888920) (lf 3506487)) (node (lf 86321931657363) (lf 56630687899719) (lf 123709823844560) (lf 3309933)) (node (lf 8117414157133615939732) (lf 14832738445) (lf 132507057873069) (lf 15369175064)) (node (lf 15637749927) (lf 133605092909203) (lf 136905641320629) (lf 16912449582))) (node (node (node (lf 918828891648401546) (lf 15369764960) (lf 918828891648401546) (lf 918828891648401546)) (lf 66524816023593) (lf 120960977551514) (lf 3227973)) (node (lf 118207768879239) (lf 1646665) (lf 1941733) (lf 3375481)) (node (lf 35736342732817) (lf 113813011087502) (lf 876591) (lf 123155772080156)) (node (lf 7315365933) (lf 14564368533) (lf 1693419988130136120) (lf 524346)))) (node (node (node (node (lf 1335435) (lf 15435874368) (lf 1335435) (lf 1335435)) (lf 62125695688721) (lf 1777753) (lf 139104597278908)) (node (node (lf 97317584773263) (lf 136354877866086) (lf 97317584773263) (lf 97317584773263)) (lf 68723839311901) (lf 121510733455517) (lf 3539287)) (node (lf 7969822190145161576596) (lf 99740291179273090748661770) (lf 132506789404873) (lf 9664053264)) (node (lf 1400995) (lf 132505178595473) (lf 132506722107568) (lf 15033720928))) (node (node (node (lf 9740205152083657170950) (lf 119860592590926) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1482805) (lf 119311441666201) (lf 3522841)) (node (lf 12013707411) (lf 630857) (lf 53332555800609) (lf 3162467)) (node (lf 1286173) (lf 5436448843) (lf 130307900137643) (lf 10200834072)) (node (lf 30239724199943) (lf 63227757748243) (lf 133605831098546) (lf 548910))) (node (node (node (lf 13624369291) (lf 133055269191766) (lf 13624369291) (lf 13624369291)) (lf 31339772796951) (lf 51133398278171) (lf 3440955)) (node (lf 99516339658901) (lf 127007486189767) (lf 1859683) (lf 3285391)) (node (lf 1319067) (lf 5436465227) (lf 139104396091597) (lf 133051108442136)) (node (lf 12416524425) (lf 1089988771796639890) (lf 139104933028053) (lf 13825065014))) (node (node (node (lf 43431850270727) (lf 133055940280416) (lf 43431850270727) (lf 43431850270727)) (lf 136901614182553) (lf 53332555817037) (lf 3162439)) (node (lf 1253401) (lf 7047094345) (lf 7047274535) (lf 3473785)) (node (lf 53328528744465) (lf 62127843434569) (lf 13503521123394619293742) (lf 131951865233436)) (node (lf 15906218155) (lf 9003002018649834406036) (lf 136905641107641) (lf 14630469690)))) (node (node (node (node (lf 10134560903) (lf 16643981376) (lf 10134560903) (lf 10134560903)) (lf 62126769446929) (lf 53332287348761) (lf 3293443)) (node (node (lf 114910844559497) (lf 136355146301546) (lf 114910844559497) (lf 114910844559497)) (lf 138551150149804) (lf 139103322218709) (lf 3473755)) (node (lf 1269787) (lf 129207314784459) (lf 136905372803273) (lf 113259361976336)) (node (lf 1384611) (lf 132506252353737) (lf 64329148424243) (lf 15704342563))) (node (node (node (lf 110512261177481) (lf 128656685744206) (lf 110512261177481) (lf 110512261177481)) (lf 4094107701) (lf 136903762026649) (lf 3227941)) (node (lf 14161207443) (lf 1876169) (lf 1585320401323098144) (lf 3342691)) (node (lf 121506840682651) (lf 14027432139) (lf 129758144315562) (lf 10201022488)) (node (lf 1384489) (lf 120410953392339) (lf 68727329415253) (lf 15033172014))) (node (node (node (lf 86321394720907) (lf 15369715802) (lf 86321394720907) (lf 86321394720907)) (lf 1396146124410372118) (lf 1558295504352788506) (lf 3375425)) (node (lf 1237015) (lf 127007083520135) (lf 1089997568963535010) (lf 3391859)) (node (lf 1269911) (lf 114912858300615) (lf 9298226494919463764140) (lf 10469359644)) (node (lf 32438747504683) (lf 7852433491) (lf 9298276040563618513108) (lf 827446))) (node (node (node (lf 113809185431687) (lf 15436914790) (lf 113809185431687) (lf 113809185431687)) (lf 1414163272303001642) (lf 68725718605901) (lf 3375433)) (node (lf 84628054252200188107210772) (lf 15638012103) (lf 128108608643271) (lf 3219847)) (node (lf 10805813393) (lf 53331750395921) (lf 7584194609) (lf 376867)) (node (lf 12684992653) (lf 1540279456911474758) (lf 136904768684216) (lf 15704342586)))) (node (node (node (node (lf 11208351879) (lf 14630469699) (lf 11208351879) (lf 11208351879)) (lf 131953275011240) (lf 66526963769369) (lf 3482023)) (node (node (lf 7674638256168252850316) (lf 138554572243056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1441187618913452080) (lf 139103322218653) (lf 3318163)) (node (lf 10537361555) (lf 120410416439435) (lf 9150634525732254580904) (lf 15369109520)) (node (lf 1482921) (lf 8855446076609906966728) (lf 1666395090623021106) (lf 16241680498))) (node (node (node (lf 5033385995) (lf 138552290541646) (lf 5033385995) (lf 5033385995)) (lf 12685058227) (lf 136903761928345) (lf 3162419)) (node (lf 7748434236364146507923) (lf 125358554317000) (lf 123709890961617) (lf 3309929)) (node (lf 103914386186381) (lf 14832771277) (lf 68726792233005) (lf 117657945423896)) (node (lf 7046897705) (lf 120410819158163) (lf 112434676543674628493180980) (lf 15704342574))) (node (node (node (lf 95118293082253) (lf 133055537627226) (lf 95118293082253) (lf 95118293082253)) (lf 35737953558553) (lf 120410684874907) (lf 3522881)) (node (lf 10268893331) (lf 127008023044231) (lf 893029) (lf 3277173)) (node (lf 1318945) (lf 114363102478534) (lf 925775) (lf 10469531676)) (node (lf 94569476931722) (lf 16443416787) (lf 9298276040562678857908) (lf 16107044918))) (node (node (node (lf 927820697673220230) (lf 16108003440) (lf 927820697673220230) (lf 927820697673220230)) (lf 1548349) (lf 53332555702301) (lf 3244363)) (node (lf 88520954929289) (lf 14027399305) (lf 127558852591782) (lf 3441021)) (node (lf 15100813457) (lf 123709085573325) (lf 13577312604388730732592) (lf 475171)) (node (lf 3288719403) (lf 119311441748167) (lf 1711436585663037500) (lf 16912449594))))) (node (node (node (node (node (lf 1204359) (lf 15033172032) (lf 1204359) (lf 1204359)) (lf 35737416622121) (lf 118761685926038) (lf 139104127525053)) (node (node (lf 114908697059469) (lf 128658296356966) (lf 114908697059469) (lf 114908697059469)) (lf 68723570860077) (lf 139103322218715) (lf 3408215)) (node (lf 119309428072601) (lf 1663051) (lf 66528037642313) (lf 83572547584016)) (node (lf 417827) (lf 114912858284177) (lf 132506990739664) (lf 14362632278))) (node (node (node (lf 7305658333200028598407) (lf 16643981379) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 133602810945683) (lf 136904298930391) (lf 3522833)) (node (lf 5570224147) (lf 614467) (lf 9298154428528259072156) (lf 3490145)) (node (lf 14698111123) (lf 1053955576194228362) (lf 59930564976683) (lf 136349106503696)) (node (lf 1026919682631073954) (lf 63227757764691) (lf 134156727894194) (lf 442414))) (node (node (node (lf 11476787339) (lf 126458199326806) (lf 11476787339) (lf 11476787339)) (lf 12685058197) (lf 9150593986187843141784) (lf 3522871)) (node (lf 99516071190675) (lf 56630687948871) (lf 123709823844512) (lf 3342701)) (node (lf 8117414157133615939724) (lf 15906480269) (lf 139104127639757) (lf 126454038577176)) (node (lf 12416589993) (lf 133605361344659) (lf 139104664576213) (lf 475190))) (node (node (node (lf 918828892453707914) (lf 126458870415456) (lf 918828892453707914) (lf 918828892453707914)) (lf 66524816023577) (lf 120410617757850) (lf 3260741)) (node (lf 14429642899) (lf 5436416071) (lf 2007269) (lf 3408249)) (node (lf 53328528777233) (lf 1712209) (lf 843855) (lf 15369207836)) (node (lf 11879686315) (lf 16443482325) (lf 1693419987324829752) (lf 548922)))) (node (node (node (node (lf 1335443) (lf 15704342592) (lf 1335443) (lf 1335443)) (lf 62126769446957) (lf 53332287348821) (lf 139104060407996)) (node (node (lf 114910844559503) (lf 138553901154406) (lf 114910844559503) (lf 114910844559503)) (lf 139100905971869) (lf 139103053766861) (lf 3359067)) (node (lf 7969822186296669536392) (lf 120410416455883) (lf 132506789404841) (lf 9664118800)) (node (lf 1466531) (lf 132506252353741) (lf 1085497268139327664) (lf 1876131))) (node (node (node (lf 84122371432583) (lf 123159127523406) (lf 84122371432583) (lf 84122371432583)) (lf 3825639475) (lf 136903762043033) (lf 3375389)) (node (lf 14161191059) (lf 11953940565911115726914) (lf 53332555735073) (lf 3195235)) (node (lf 33537319477275) (lf 7315497035) (lf 129758144512202) (lf 10939990040)) (node (lf 56628540203047) (lf 63228026183699) (lf 2007157) (lf 13825065006))) (node (node (node (lf 13624500363) (lf 136353804124246) (lf 13624500363) (lf 13624500363)) (lf 1396146674501828646) (lf 1558296054712647754) (lf 3506491)) (node (lf 117108525703317) (lf 113812943986823) (lf 106993846205060452603936802) (lf 3457393)) (node (lf 10805764239) (lf 5436465223) (lf 139104396091565) (lf 136349643374616)) (node (lf 15637881001) (lf 1089990970819895442) (lf 139104933028021) (lf 14362001462))) (node (node (node (lf 9731956875) (lf 136354475212896) (lf 9731956875) (lf 9731956875)) (lf 101716906541208) (lf 68725987057755) (lf 3211591)) (node (lf 31338296188951) (lf 99135754527527676485877768) (lf 57731273252903) (lf 3506553)) (node (lf 53330676293657) (lf 62128917192783) (lf 1974385) (lf 133051376877596)) (node (lf 12685025453) (lf 1761367) (lf 136905574121688) (lf 15033172026)))) (node (node (node (node (lf 11208302727) (lf 16912449600) (lf 11208302727) (lf 11208302727)) (lf 132503030833297) (lf 66526426882073) (lf 3326211)) (node (node (lf 114910844690577) (lf 138554169589866) (lf 114910844690577) (lf 114910844690577)) (lf 35738222010417) (lf 123709890928797) (lf 3490139)) (node (lf 50031738724379) (lf 120410282221707) (lf 136905372803241) (lf 117657408552976)) (node (lf 1417379) (lf 123709085524113) (lf 1666395641519816786) (lf 15704809578))) (node (node (node (lf 900812294115631238) (lf 131955220676686) (lf 900812294115631238) (lf 900812294115631238)) (lf 7852204085) (lf 136904298930377) (lf 3260709)) (node (lf 12013756563) (lf 1745101) (lf 1585320401323032608) (lf 3178857)) (node (lf 86322065875085) (lf 14832738507) (lf 129207784521898) (lf 10201071640)) (node (lf 7046766631) (lf 133605092925651) (lf 68727329415221) (lf 827438))) (node (node (node (lf 95117487743115) (lf 126458467762266) (lf 95117487743115) (lf 95117487743115)) (lf 1515577) (lf 121510733439179) (lf 3408193)) (node (lf 47832447000599) (lf 127008023109831) (lf 1089999767986790562) (lf 3424627)) (node (lf 1269903) (lf 114912858300559) (lf 9298240007367613317292) (lf 10469425180)) (node (lf 32438747488267) (lf 7852433429) (lf 9298276040563618513076) (lf 1876022))) (node (node (node (lf 13892722831) (lf 15704342629) (lf 13892722831) (lf 13892722831)) (lf 1414163272303001626) (lf 68725718605853) (lf 3457353)) (node (lf 84628054252196339615170568) (lf 13490512009) (lf 127558852821190) (lf 3375485)) (node (lf 15100813469) (lf 62128917192777) (lf 7584161873) (lf 1335342)) (node (lf 15906349229) (lf 1540279456911474710) (lf 1121530463204868280) (lf 16107044922)))) (node (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (lf 1466419) (lf 123709622509781) (lf 3514795)) (node (node (lf 7674638256168252850312) (lf 136355683172466) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1441187618913452064) (lf 139103053717661) (lf 3375457)) (node (lf 10537361547) (lf 129206509461643) (lf 9150666052578913616040) (lf 126453501706256)) (node (lf 1876137) (lf 8265082710607389065360) (lf 134706483716307) (lf 16643981347))) (node (node (node (lf 10403029131) (lf 119861129461846) (lf 10403029131) (lf 10403029131)) (lf 16443154611) (lf 9150593986187843240136) (lf 3309875)) (node (lf 29139004497941) (lf 1630279) (lf 123709890961569) (lf 3342697)) (node (lf 121506572230797) (lf 15906513101) (lf 110016382146554406048989228) (lf 119856968712216)) (node (lf 11879653543) (lf 133604958691475) (lf 112434676557187076642734132) (lf 16107044910))) (node (node (node (lf 112710479126669) (lf 136354072559706) (lf 112710479126669) (lf 112710479126669)) (lf 66524816023607) (lf 120960977617098) (lf 3547567)) (node (lf 118207768879251) (lf 963883583378350214) (lf 958565) (lf 3309941)) (node (lf 18143888220177) (lf 936862535504150670) (lf 925743) (lf 113260167282716)) (node (lf 128654404575394) (lf 14295916693) (lf 2039929) (lf 16241279030))) (node (node (node (lf 82209907429036952849072140) (lf 16242221170) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35738222026805) (lf 68725987057693) (lf 3342667)) (node (lf 101715094462601) (lf 15638143177) (lf 127008761233574) (lf 3473789)) (node (lf 88521223381137) (lf 132505178595533) (lf 132507057856721) (lf 1335354)) (node (lf 3288719399) (lf 119311441748119) (lf 1711436585662906428) (lf 548928))))) (node (node (node (node (node (lf 1335431) (lf 827456) (lf 1335431) (lf 1335431)) (lf 35737416622097) (lf 118761685827734) (lf 139104597410012)) (node (node (lf 97316511015049) (lf 131956831289446) (lf 97316511015049) (lf 97316511015049)) (lf 68723570860061) (lf 123709890977949) (lf 3424599)) (node (lf 6789122479188201341064) (lf 50033081294923) (lf 108807456308923179341512744) (lf 85771570872336)) (node (lf 811043) (lf 132506252353743) (lf 132506990739632) (lf 14631067738))) (node (node (node (lf 1122313) (lf 16912449603) (lf 1122313) (lf 1122313)) (lf 98968060313746) (lf 123709622509721) (lf 3227925)) (node (lf 3422773267) (lf 680003) (lf 9298167940976408625308) (lf 3514795)) (node (lf 14698111115) (lf 1053962173263995018) (lf 7181459499) (lf 138548129792016)) (node (lf 1368103) (lf 63228026200147) (lf 134156727763122) (lf 475182))) (node (node (node (lf 13624270987) (lf 128657222615126) (lf 13624270987) (lf 13624270987)) (lf 16443220149) (lf 9150593986187708924056) (lf 3359035)) (node (lf 99516339626131) (lf 98531217785703672605851654) (lf 123709823778976) (lf 3162479)) (node (lf 8117414155484147122316) (lf 8707854109071898132620) (lf 139104127639725) (lf 128653061865496)) (node (lf 11879653513) (lf 1089990970954121427) (lf 139104664576181) (lf 524342))) (node (node (node (lf 1171471) (lf 128657893703776) (lf 1171471) (lf 1171471)) (lf 66524279021593) (lf 1810525) (lf 3293509)) (node (lf 14429642887) (lf 7047028807) (lf 1892455) (lf 3424633)) (node (lf 53330676293661) (lf 53331750412365) (lf 843823) (lf 126454307012636)) (node (lf 12684992683) (lf 14832803989) (lf 13872496542763149099064) (lf 13825065018)))) (node (node (node (node (lf 89070240874630) (lf 16107044928) (lf 89070240874630) (lf 89070240874630)) (lf 35737416572945) (lf 53332287348809) (lf 1139544861982818492)) (node (node (lf 97317584773261) (lf 131957099724906) (lf 97317584773261) (lf 97317584773261)) (lf 139100905906333) (lf 121510733389981) (lf 3391835)) (node (lf 7969822190145161576584) (lf 129206509478091) (lf 136904835915977) (lf 9664151568)) (node (lf 1859747) (lf 123709085556881) (lf 1990771) (lf 15435874339))) (node (node (node (lf 92919001391241) (lf 15369617486) (lf 92919001391241) (lf 92919001391241)) (lf 4094074931) (lf 136904298930389) (lf 3178789)) (node (lf 10403111059) (lf 1679561) (lf 53332287299617) (lf 3228003)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 129758144512170) (lf 10200924184)) (node (lf 127004935774343) (lf 102157552558725185994768402) (lf 68727597867123) (lf 14362001454))) (node (node (node (lf 7453250302387237781643) (lf 138552827412566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1396146674501828630) (lf 1558296054712647706) (lf 3522875)) (node (lf 117110136348821) (lf 127008023060679) (lf 133606435250403) (lf 3482023)) (node (lf 1319063) (lf 5302214727) (lf 132507057627309) (lf 138548666662936)) (node (lf 15637749897) (lf 1089990970954113170) (lf 136905641074869) (lf 14630469686))) (node (node (node (lf 113809185431691) (lf 138553498501216) (lf 113809185431691) (lf 113809185431691)) (lf 136351858458792) (lf 53332555816989) (lf 3293511)) (node (lf 31337759285257) (lf 14027399367) (lf 6913024071) (lf 3539321)) (node (lf 53330676293649) (lf 53331750412305) (lf 7584194665) (lf 136349911810076)) (node (lf 11879686285) (lf 48934106587159) (lf 136905574121656) (lf 1876026)))) (node (node (node (node (lf 13355786375) (lf 13825065027) (lf 13355786375) (lf 13355786375)) (lf 132503030800529) (lf 66526963769429) (lf 3350935)) (node (node (lf 6493974569610265067656) (lf 133057014022256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35738222010401) (lf 139103322218701) (lf 3539291)) (node (lf 50031738707987) (lf 129206375243915) (lf 132506789159081) (lf 119856431841296)) (node (lf 1482915) (lf 132505178546321) (lf 1666395641519816754) (lf 16107044899))) (node (node (node (lf 900812294652502150) (lf 133054732320846) (lf 900812294652502150) (lf 900812294652502150)) (lf 7852236853) (lf 123709622395033) (lf 3309861)) (node (lf 14161240211) (lf 1876173) (lf 1585320401054597152) (lf 3211625)) (node (lf 103914386186389) (lf 15906480331) (lf 1941613) (lf 10201096216)) (node (lf 3825606697) (lf 118211795902611) (lf 68727597867093) (lf 1876014))) (node (node (node (lf 112709673787531) (lf 128657491050586) (lf 112709673787531) (lf 112709673787531)) (lf 35737953558581) (lf 121510733439131) (lf 3440961)) (node (lf 47832446984211) (lf 118211393151111) (lf 827491) (lf 3506547)) (node (lf 1237135) (lf 114912858267791) (lf 925803) (lf 10469457948)) (node (lf 58827831894059) (lf 14564368595) (lf 9150688575524852891828) (lf 15435874358))) (node (node (node (lf 13892706443) (lf 15705350250) (lf 13892706443) (lf 13892706443)) (lf 1414163272302936090) (lf 68725987057749) (lf 3162443)) (node (lf 84122774184073) (lf 14564335817) (lf 127558852821158) (lf 3391869)) (node (lf 10805780625) (lf 53331750363153) (lf 7584161841) (lf 442403)) (node (lf 8707709976289488486540) (lf 1540279456911376406) (lf 2072701) (lf 16241279034)))) (node (node (node (node (lf 11208417415) (lf 15435874371) (lf 11208417415) (lf 11208417415)) (lf 63225878470707) (lf 136903762043093) (lf 3547567)) (node (node (lf 7674638256168252833928) (lf 138554706460786) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1441187618913386528) (lf 139103053652125) (lf 3408225)) (node (lf 14698127515) (lf 129207314768011) (lf 1925227) (lf 128652524994576)) (node (lf 1482925) (lf 8855378520966094717072) (lf 134706483585203) (lf 16644333688))) (node (node (node (lf 11476770955) (lf 123159664394326) (lf 11476770955) (lf 11476770955)) (lf 12685090997) (lf 8265118743802991411352) (lf 3359031)) (node (lf 46731190542357) (lf 47834058006599) (lf 123709890896033) (lf 3178861)) (node (lf 6936696433977169445004) (lf 14027432077) (lf 139104396091627) (lf 123155503644696)) (node (lf 12416524455) (lf 133605361377491) (lf 139104933028083) (lf 16241279022))) (node (node (node (lf 112711552966797) (lf 138553095848026) (lf 112711552966797) (lf 112711552966797)) (lf 66524279136297) (lf 990912328639266970) (lf 3178821)) (node (lf 10268893319) (lf 1035941177416278150) (lf 1876195) (lf 3342709)) (node (lf 35736342732825) (lf 114363102478478) (lf 876647) (lf 117658213859356)) (node (lf 1417261) (lf 14832836821) (lf 1693419988130267224) (lf 16643981366))) (node (node (node (lf 82209907429036952849072136) (lf 16643981413) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35738222026781) (lf 105181121517887267174711324) (lf 3440975)) (node (lf 119307280507017) (lf 14564270217) (lf 1908841) (lf 3506557)) (node (lf 123705863938201) (lf 114912858316945) (lf 132507057856689) (lf 524323)) (node (lf 3154468903) (lf 118211661586583) (lf 1711436585126035516) (lf 13825065024))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea2451c3bf0801 0x1c42105c20b0426 0x84e105870b0412 0x22962ac855b1061) (w 0xd7a453c2f70575 0xbbc1af48a986ca 0x15743dc48ab86c6 0x159c3de48ad910e)) (q (w 0x1d12456c8ad0ab2 0x1c0c32948af8836 0x22ce1bf835e9163 0xa8432dc61f0cb5) (w 0x222c4578864916b 0x22de37486e6915f 0xa842f088b98cae 0x22f617b84469177))) (q (q (w 0xaea45fc4cf09e9 0x1ba435048c18856 0x12dc462c6e71187 0x1b8a464c5e3118f) (w 0x1b9c2f148cb8e06 0x1c0c32348cd8c32 0x23460b784b6919f 0x18fa469c8b90541)) (q (w 0xc6422e48cb9196 0x235e0e1851c91ab 0x229a46cc01906c1 0x23761b088db8666) (w 0x237e1bf83850575 0x1bb2470c3110575 0x11bc3b548e38c3a 0xaf41b148e590b2)))) (q (q (q (w 0x23a613f876a91cf 0x101a475c2bd07e5 0x157c44348ed81c6 0x23741b148ef8aae) (w 0x18ee378863a91bb 0x88e0c882230c5e 0xa6a478c25d0499 0x90c2ed48f38502)) (q (w 0xbbc17b840691eb 0xb7c1be82ba91ef 0x8e411348f985de 0x79c0f5860891f7) (w 0x23fe467865291fb 0x121440a490184e6 0x1612481c803100a 0x1b8431349058a7e))) (q (q (w 0x241e1eb88da8c4f 0x118c23084c5098e 0x242e2df85a69213 0x1a7a486c4370991) (w 0x1322487c6f70df2 0x1e140074911870e 0x245631086f49227 0x196448bc6a70d49)) (q (w 0x132248dc4b51233 0x1be432a491d8726 0x248614f891f8dee 0x1a74491c7030d19) (w 0x249e30e864c924b 0x1a52324c6f90c91 0x1e1c0074927924e 0x24a649186f48f0f))))) (q (q (q (q (w 0x3a495c91b053d 0x1e0400747a38f46 0x1e2e3c5800e925b 0xaea3bec77d001d) (w 0x125c249892f8702 0xd6a498c4c50992 0x120c497493385aa 0x125c1bd84c6925f)) (q (w 0x24c421b84310576 0x125c24982ba926b 0x12341868462926f 0x230621088c09273) (w 0x138c27282910c11 0xaea49dc1a10346 0x1e34007493d86f6 0x49c007478d8576))) (q (q (w 0x1c0c31f493f824a 0x238e47185e29283 0x194a4a1c8b90bc5 0x251e12889459282) (w 0x190a4a4c21d04e9 0x1394303494b8c3a 0x1ba4343494d89c6 0x25463818682929f)) (q (w 0x1de400749538dc6 0x238e47186888ef3 0x20043e6825d1099 0x255e24682ba92ab) (w 0x1f443e684110fbd 0x256e4a8869c92b3 0x21b24aec6f90ded 0x257e3e8880504ba)))) (q (q (q (w 0x187630e86a50969 0x1e1642187850349 0x18224b0c65f0559 0x18e24b1c4e309ca) (w 0x118230bc1910c2e 0x16fc2f846398166 0x259e48c829e92cb 0x16124b4c0771259)) (q (w 0x25a43ff496b8a96 0x25b605a800e92d3 0x1692324c6490c81 0x124007496f8b7e) (w 0x25ce267852e92e3 0x24da4bac125001d 0x1be434749778726 0xd824bdc68512f3))) (q (q (w 0xe1c44d497d8592 0x16fc2f6497f9076 0x212428488449303 0x1ee428487bc9307) (w 0xd6c19a82ba930b 0x11724c3c37b098e 0x9fc3b849898636 0x9fc3fb498b8502)) (q (w 0xa2c3e1498d8eda 0x15a43ff498f8ea6 0x3a4c9c7a91323 0x1e0c00749958eea) (w 0x137c27285a28f07 0x23e647c858a932f 0x266624f828f028d 0x10844cdc3b70809)))))) (q (q (q (q (q (w 0x6f40e1858a933b 0x161c17c851a933f 0x156444749a18b12 0x13942f749a38abe) (w 0xbf42c549a589c2 0xccc1d049a785ee 0x26a61b0836305ee 0x1ef230dc61b0d99)) (q (w 0x1eea366c88f0ac6 0x1b36366855d0aae 0x26ae025853309a9 0x26b63d784110f81) (w 0x1ecc4d7c56310cd 0x21bc23a88509363 0x142c18149b38ec6 0x7d429949b58706))) (q (q (w 0xcf42aa49b783ce 0xad41d049b989c6 0xb641b049bb8562 0x26fe10382a0937b) (w 0x192c36ac6e90da9 0x270e38186d09383 0x14dc2c349c58ca6 0x6640cf826e938f)) (q (w 0x272e0e282189393 0x17f24e6c91f0539 0x1be432049cf923e 0x1b424e9c6d313a3) (w 0x231425c4915922a 0x275637185e48973 0x1b9c2fe86190df5 0x39c072800e8c33)))) (q (q (q (w 0x2766271855293af 0xa724edc9410de9 0x1bc430849dd8ca6 0x644000862f0c23) (w 0x27862d885e293bf 0x1b4a4f1c41b0bc5 0xbfc01a46d38df2 0x224c12e880c93cb)) (q (w 0x27a617782e093cf 0x93a466c8cd0df5 0xd824f5c6210c7e 0x16bc2cc49ed8042) (w 0x27c6092878a93df 0x27a61b189e906bd 0x1d324f9c3d9094d 0xa724fac25b04ba))) (q (q (w 0x23fc13b49f791fe 0x1fe40eb87c093f3 0x1e9412e87a893f7 0x27fe02281da93fb) (w 0x193a500c3830575 0x9844f1461f8c3e 0x12e620d84b90c9f 0x134e0c784df09a5)) (q (w 0x9d44f1c8cf0de9 0x12402585349407 0x280e50185fc940b 0x14d2503c31906c5) (w 0xa82504c045008e 0x14044ea4a0b84ba 0x275629f852e8a03 0x182a506c5ad0c0d))))) (q (q (q (q (w 0x932507c5ad04f6 0x14fc3034a118c92 0x285610f859a9427 0x11744abc48912ad) (w 0x28661f085d6942f 0x286e46080dd0805 0x181a324c64904e5 0x9d250ec60d048e)) (q (w 0xf6c1e54a1f843e 0x288e1c183609443 0x3a512c5810aa1 0x9ca513c0df01b6) (w 0x142c2c24a298c3e 0x28b629b85849457 0x1832517c2010b15 0x1bc43404a3187ca))) (q (q (w 0x19da519c65f0d03 0x16bc41d46778de2 0x25d64ba885c946b 0x130a497c481125d) (w 0x1e44ca4a37870e 0x28ee27f84f89473 0x28f63de82070e41 0x84c51e4a3f8412)) (q (w 0x29060d38250947b 0xd82521c2611025 0x107415d4a458596 0x291e20484050592) (w 0x1192524c2c9080d 0xb541b14a4b877e 0x293e2418462949b 0xaea021c04306bd)))) (q (q (q (w 0xa1c3ac4a518906 0x7c011840894a7 0x295e1ef82ba94ab 0xd6a52cc93f08c9) (w 0x1e44b44a5b8592 0xcd423049698ffe 0x297e18682ba94bb 0x146a483c907080d)) (q (w 0x29862c285890392 0xaea531c14b098d 0x108c15d4a6587c2 0xe1c5314a67883a) (w 0x29a616b840894c7 0x1182535c175098d 0xaea536c2bb07be 0xbc415d4a6f886a))) (q (q (w 0x27464e8868e94e3 0xcd422a8a670805 0x29d60a5846294e7 0x1b4631086d10b29) (w 0x176253bc3d90575 0x29e62f685f30486 0xd7a53dc48114a1 0x10542f14a7d82a2)) (q (w 0x2a060a584c494ff 0x275a541c14f0991 0x53c26247818f02 0x2a1e2d685ec950b) (w 0x17b42f881cd0a31 0x2a2e1ec8a849513 0x13da546c15706c1 0xe0449e4a8f8362))))))) (q (q (q (q (q (q (w 0x2a461c3835a927b 0x17fa396c72d001d 0x197a310c6210dea 0x184615680010c22) (w 0x2a4e30182470bb5 0x2a5620283d90989 0xaea0c9c193001d 0x139453c4a978726)) (q (w 0xcec2624a998bda 0xbdc2624a9b8992 0xf843034a9d898e 0x1e9412d872e953f) (w 0x134626f84d09543 0x12ca551c2f105b9 0xde425b4aa592ce 0x5640258362954f))) (q (q (w 0xefc2024aa980ee 0x2ab646088ec9557 0x1184557c3e50b45 0xc641ad4ab18772) (w 0x2ad624384609567 0x17c255bc4850c15 0x101255cc5ed039a 0xa8255dc40905e2)) (q (w 0x1f044fe824f128a 0x119255ec7a50f52 0xbbc27d4a5d94ba 0x133c2d14abf85f2) (w 0x2b0e0fa86069583 0x118422e804b0649 0x8fc0fa81a4864b 0x2b162f88ab90c0e)))) (q (q (q (w 0xa72563c28b0539 0x6041cf4ac99286 0xad415884c3098a 0x154e1a085529597) (w 0x188622686210d19 0x2b3627f85ad0bbd 0x2b3e00b82f5006d 0x12da568c5090b15)) (q (w 0x10c415d4ad392b6 0x13fc2c54ad5886e 0x2b662f28ad78402 0x29ba56dc2650542) (w 0xe3454b4a6f885e 0x16140f88552952f 0xecc19145538b16 0xb542044add8576))) (q (q (w 0x2b86236845095bf 0x12ca021c04b0085 0x1b5a571c44f124a 0x2b9634a85950d4e) (w 0x19f2573c1cb0069 0x418586150ca2 0x2ba62a2852c8cfb 0x1d41b04aeb861e)) (q (w 0x12d414c85fe95db 0x6942a1851c8533 0x169a577c5c90b82 0x252c3444af1843a) (w 0x2bc2579c24f1297 0x3340834af18b5a 0x2bde29f87c295eb 0x2a2411c85430349))))) (q (q (q (q (w 0x1ef257cc5f11572 0x230c2594af795ee 0x24c08348c38d0e 0x2bee28684f68127) (w 0x1cba334c6690559 0x954076815b0216 0x1a142f184b307ee 0x1bdc37c86e50d3e)) (q (w 0xfa43e1846d0bf2 0x2bf62d683e10b8a 0x12dc236836d15ed 0x6bc57d4af78966) (w 0x13da57dc1a50aaa 0x66457784f50046 0x168c2e485c515f6 0x17c257fc2b5099e))) (q (q (w 0x10140588b0191f6 0x170420f85a71607 0x2c1e070872e960b 0x1bdc37c86e50c9e) (w 0x1e9429b846d0bf2 0x193e2e287c30b5a 0x1ecc584ca371159 0xf841f284050c9e)) (q (w 0x2c2e48f85fe8c9f 0x1ea4140816d053a 0x1f0c23687a7161b 0x14dc587c8ad0a7e) (w 0x1e94210872f04c2 0x1cbc1308b0e9623 0x10143d2853701c2 0x1dd458287c11622)))) (q (q (q (w 0xe1c4564b0f8f62 0x2c4007807706be 0x169c58787b3148e 0x1dd458287c10c9e) (w 0x193e3d882b50f6e 0x17bc23682551619 0xe8429f857d0f86 0x10cc39780750f4e)) (q (w 0x12a42e082b50a6e 0x2c362be85ec960b 0x170458287b71512 0x10bc5488a88960b) (w 0x2c3c58287b2961f 0xd6c1b187b70b82 0x1d41d04b0585c2 0x2c4614087a6961f))) (q (q (w 0x2c562ff8b138f52 0x12c435286a70dfe 0x1f0c58cc46d162f 0xd9429b8b0f0a7e) (w 0xd8c15a89ad0952 0x2c1658282e106b6 0x2c143d98a911159 0x193e3d8864f05c2)) (q (w 0x1a22582c5650f71 0x5e426246898d4e 0x2c760c184c89637 0x193c58fc5650f59) (w 0x240ed464f8f72 0x1dd449f4b21844e 0x1dd452c864e927f 0x2c418e800e8c9f)))))) (q (q (q (q (q (w 0x2966200840505be 0x2bf427683f104a5 0x2c42ef844d0f4a 0x3c37286410d1a) (w 0x1bd418e86f90e06 0x15942fc87ad0dee 0xc1429b877508da 0x1f042d5821d0b5a)) (q (w 0x168c2e287c30b82 0x1dd411343f18a52 0x2c24191800909db 0x16ac15a83f10f66) (w 0x1ee41f283e10b92 0xfc629485a30f62 0x2c8e3d98b09163d 0xf941f083f1135a))) (q (q (w 0x1ee429485a30b82 0x25b423043f18f5e 0xf9452c83f1063e 0x1dd42d185ab07c2) (w 0x2b1a1f8c64f0a52 0x1912327c6a90cb6 0x8420246458cba 0x741ad4b258802)) (q (w 0x67c1134b2786be 0xb5c00c83629653 0x17045864b2b94d2 0x2cac58c840b135a) (w 0x2c9c1b283870f66 0x14dc45685650f5a 0x2c663d883f10f72 0x89a596c53f1159)))) (q (q (q (w 0x1dd449b860b0476 0x2cb43e14b2f8f6e 0x17242764b199632 0x2cb629485a30b56) (w 0x2c661f880051632 0x1934598c28704e9 0x12c435286a70f4e 0x15943d68b2706ca)) (q (w 0x1f0c3a981130f72 0x1eb2599c7b3043a 0x22b42b28b0d164e 0x2c942d38b33135a) (w 0x12241ef83e50f66 0x1174233848b0902 0x2c641f887b908ca 0xfc61f88005165a))) (q (q (w 0x131a58cc1790e5d 0x2bbc5474b2d82b6 0x1014058822695df 0x16ac1f085c90eea) (w 0x2cce1f884cf0b46 0x2bbe267819915dd 0x34c380864504a5 0x26b42368afd0bf2)) (q (w 0x69c51b87a50f66 0x13d427b82bd05ba 0x2bbc2aa81a50a1a 0x14dc3d88b330f5e) (w 0x1dd43db8aff056a 0xf941f085c90b5a 0x17043e085ab043a 0x133c2d185c50f86))))) (q (q (q (q (w 0x12c4b64aef87e2 0xf945778ab108ba 0x133c57f85a30b56 0xfc63db877507e2) (w 0x25b659282df0801 0xb82577c0750e15 0x22b257ec35b164e 0xfc457fc2bb0a82)) (q (w 0x10942614b338f6e 0x2cde20584c2966b 0x76a59cc9fd0bc9 0x8f45904b3b8092) (w 0x133c2d185ab0a6a 0xaec19b85491666 0xfc63db877507e2 0x1ee45868afd163d))) (q (q (w 0x14dc1b28b169643 0x50c3a94b1788da 0x56c13d8113025a 0x1a4457b85ff089e) (w 0x1c0c374869d0dea 0xb141f986830d0e 0x26b458b8afd0f5a 0xf6c1ec87af1642)) (q (w 0x11b41da83dd07ae 0x14fc2a087c30576 0xe8c29b87b7115a 0x2bde3d987b907e2) (w 0xc741b08079001d 0xfcc15e82c50f5a 0x1a1457c89ad162e 0x11b4226868f0df2)))) (q (q (q (w 0x1694456853f0f86 0xed41eb83db0f5e 0x14a419b82bb077a 0x1edc3ba8af7060a) (w 0x1ecc3dc83f10746 0x1ec41dc8afe858b 0xb161f887b7058a 0x2bde1a0833d0985)) (q (w 0xed42128af98576 0x1aac378865e95ff 0x105458c465f855a 0xf6451b8b1e9633) (w 0x22b42a082bb07ae 0x1ee41f887b7058a 0x2c8634d86dc858b 0x144427b81bf0be5))) (q (q (w 0xaec2a481a49667 0x17c459ec3db0b86 0x14d259fc4cf1666 0x15240048b4183b6) (w 0x2d0e15d83c9066e 0xf5c1ec8ac50c15 0x2b162a285bf0576 0xde40ad809f0e15)) (q (w 0x1be434f84b10966 0x2d1623685f90dee 0x1ec41e2897108c5 0x6bc0e081bd168a) (w 0xcf41a284f70a6a 0x1f0c28883370682 0xf6c2df8b3d0576 0x14dc3db87750b5a)))))))) (q (q (q (q (q (q (q (w 0x25c616284cf07e2 0x24cc5a2c55b0f59 0xf2419b833d168f 0x169405c87b70576) (w 0xfc416284cf12e2 0x16e4590866e92e3 0xdd411b8011058e 0x17e41f983f506da)) (q (w 0x1a7437a86850962 0x1a3434787030df2 0x14d4182844d0c42 0xed42aa87af03d6) (w 0x11b44b882b507a2 0x1edc3da87ab0892 0xfc41d185370b1e 0x1ef416284cf09ce))) (q (q (w 0x118a2dcc5f70bba 0xd042a485351676 0x19be1dc82bb066e 0x16e4347c7b1099e) (w 0xfc456287c3058a 0x2d0a2dcc7750f6e 0xb14267877507b6 0x1edc1f88aff0892)) (q (w 0x263c23a862092e3 0x1ea40bf83050ea6 0x67c0f5826d0a6a 0x15542628b33167e) (w 0xf2415a83d707b2 0x11244b885a50172 0x1f0c26783a30a6e 0x2bfc1628775158a)))) (q (q (q (w 0x1edc1f885b90f66 0x16e433787b08b73 0x133c1f887b70eea 0x198c15645b9858a) (w 0x169405c88fa8cc7 0x133c5998b3f167a 0x1dd43db83f1058a 0xd7a2dcc5b90816)) (q (w 0x1eb4385866f80ea 0x1a7c258836d06f2 0x16b42fc86f70df2 0xf224b8c7c308da) (w 0x25c42d280b9168e 0x42a4b8c4cf0892 0x1a7c1ff84b502b6 0x1bdc28e86f909ea))) (q (q (w 0x176c12485f90336 0x6c2124c5ad11ea 0x147427a84f705b6 0x1bdc0cd84ec8def) (w 0x1eb41b682490b4a 0x106c1e189330e5e 0x11b44b8840b135a 0xcdc2a2833d0f86)) (q (w 0x14dc3db87750576 0x1ef416284cf07e2 0xb72124c5b90f82 0x13dc011800f063a) (w 0x7ac28e853509ea 0xb640d844ed8332 0x1bde28e84f509ee 0x1bde37b819b044d))))) (q (q (q (q (w 0x1be627b802305b9 0x133c37b48f589ea 0xef41ed85a5168a 0xfc43db87750492) (w 0x16e43de82c5099e 0x13d446b84fc8493 0x1dd4124868e8def 0x9263db82c507e2)) (q (w 0x1edc1da83fb15f1 0x1dd45a148d787e2 0x1ecc46b844907e2 0x1edc26786f70492) (w 0x15524b8c5b9058a 0xf6c27685a5165e 0x1dd44b882b5077a 0x9243d988d707e2))) (q (q (w 0xb143db84cf0dee 0x1edc3ba868f0b72 0x17b2124c2c507e2 0x27fc1af44ed8a12) (w 0x133c007831d0a6a 0x1a3e00d83608b73 0x133c2dc82d909fa 0x235e1918b408b73)) (q (w 0xc16e81b109f9 0x133c47a850d11ae 0x1ecc4d68b1691af 0x150c3ba8a370b72) (w 0x13b446b853f0f86 0xf5c1ed83d90f62 0xaec1de83b9076a 0x1dd412485430a82)))) (q (q (q (w 0x92616283f10f6e 0x11341b2830515f9 0x1ba434e86910962 0xb1634186870e06) (w 0x181a1f8cb1304e5 0x1dd44eb45b98b7e 0x1a1e0b787a88d07 0xc1429948d78e16)) (q (w 0x275e0b7870a92e3 0x24f4562c30f15f9 0xfc43d34af98576 0xc4c241845c87e3) (w 0x2c5e2d685fc95ff 0x1172333c6670559 0x8f42ed4b218626 0xa72597c5a30b56))) (q (q (w 0x177a59dc26502be 0x16b42588b3d918a 0x2cfe306860908ce 0x27fa5a0c9fd0539) (w 0x14cc1af858903ca 0x1ea25a1c30f06fa 0x10944b64b4782da 0x1dd45a18b1e9693)) (q (w 0x1edc15d87b90492 0x5bc5774b43915a 0x101406e872e9697 0xa725a6c40b0836) (w 0x2d3e3d489fd02de 0x2c0a519ca330559 0x1ea2581c775083e 0x19645898b51853e)))))) (q (q (q (q (q (w 0x11b425986a50d4e 0xb8400b810896a7 0xd842198a27019a 0x59c5a5872f0ea6) (w 0x1dd40ad87a902da 0x93c1f7844c802f 0x194c381863f0d1a 0x9543d287a90542)) (q (w 0x5c5a9840b0be2 0x2bf41008305063a 0x22b410e85c10b12 0x5e23682490f5e) (w 0xfc610e81d107e1 0x2a8431fc4330be1 0x2c4c3d4829d04aa 0x1a9435386590b82))) (q (q (w 0xe2c3858687096a 0x11b4456801706ca 0x1a5200bc7b9163e 0x249c22846958d4e) (w 0x26dc08a830504ea 0x2ae43a981a50f4e 0xf7c24e827b0476 0x1dd42dc860908ce)) (q (w 0x289e10e85c10f6e 0x92451380170f85 0x5e413640178f66 0x8e458f83870992) (w 0x29bc5448ab90be2 0x1ee43db8b03002e 0x2d0c2e085a7056a 0x2d41ef8b00802f)))) (q (q (q (w 0x2c7a513c46508ba 0x1dd45138b018632 0x169c00b87b10f72 0x1a3200bcb430b82) (w 0x5bc25c468d9162 0x3843d487a50e5e 0x29841b2838b0e16 0x1f043db8405115a)) (q (w 0x2c4c2fe48b188da 0x1a9c581c6ff144f 0x29841b284b10d4a 0x1edc45889ad115a) (w 0xf842d680170492 0x2d0c2e287c308da 0x1172458c7b9163e 0x1ee445887b11602))) (q (q (w 0x1ee45918b4307ca 0x22c65a183e507c2 0x2c4c580cb410f51 0x2bbe57783609647) (w 0x1a9c32c8b13169d 0xe2c258870b0d4a 0x22b453086a586ca 0x1f0412487b708da)) (q (w 0x22b41c38a608d4f 0x1ec435387b3169f 0x1f0c20587b711aa 0x22c412483df0c0e) (w 0x1ee458f8b43002e 0x2d5608a87a696a7 0x2d3a5abc0cd07d5 0x5c58287ad0f6e))))) (q (q (q (q (w 0x26b43534b4f8492 0x2c143d68b4f0f66 0x298445646a7802e 0x1a742588365169f) (w 0x2d5413a86470e06 0x1ecc3a987a7135a 0x119c249849d04f6 0x1a9c3e186070c12)) (q (w 0x5c5a182490f6e 0x1a9e45885a7043a 0x22b44d0838b0431 0x764113835f0336) (w 0x29640078533008a 0x1014592896d0162 0x9243db87750d4e 0x2d4c45885a7002e))) (q (q (w 0x7660a58460802f 0x2ca40ed46a7898a 0x14cc2328049016a 0x12243034a598632) (w 0x296458287ac9653 0x9243ba80170f62 0x12ca00bc8b10b4e 0x134191464f8c9e)) (q (w 0xd7a458c52f0a5a 0x22e414e4a599696 0x181a5a9c5e51687 0x2d6e2e28b598926) (w 0x11b45aec6070f85 0xc142964b5f88ce 0x131c1ef84c896c3 0x27f40b38b5296c7)))) (q (q (q (w 0x13fc2c34b538f52 0xa842f2820116cb 0x2d9e3d489fd02de 0x23d25b4c9370c0d) (w 0x76c59281990a3a 0xc8c23080b5001e 0x14745474b6b809a 0x2dac16c81db0332)) (q (w 0xf841f285c10dee 0x1342d585a3056a 0x2dae0f381da951f 0x28dc02686a70645) (w 0xad41f083e5151e 0x1a9e2d187b70eea 0x2cd426185e911e9 0xccc3068b2f151f))) (q (q (w 0x1a9c15d8335061e 0x1345b585a30f6e 0x5c4b984cf0a5a 0x1e9a353c7750492) (w 0x744558811304f2 0x13fc2ef4b6d843a 0x1f0447a89ad16df 0x1ba43258b6c96e3)) (q (w 0x3c5928b710dce 0x16b43ba8ab1016a 0x168c2e083e10b56 0x1ecc15a804d0646) (w 0x1ba637a8a268dcf 0x11b41f886470e06 0x191e16a840087e3 0x1b9c18c83f10f61))))))) (q (q (q (q (q (q (w 0x16b44b985c50f86 0x133c29685a30b56 0x1a9c3d980170492 0x18341f887c28dcf) (w 0xaec18983350f62 0x1edc35387b30dce 0x1345b585a30b5a 0x25cc26785ab0a5a)) (q (w 0x5e3ba8249002e 0x1d4a1f8c5090b09 0x2c243d646a796aa 0xaec1ec83d7160a) (w 0x1342373c0170f6e 0x6240d844d1831e 0x174e27285d28363 0x17622ebc4e50bad))) (q (q (w 0x63c26a45d989ca 0x76e0c581da89ab 0x17520eec18b03b9 0x63411445d589ca) (w 0x89e0c682268453 0x15422edc4e50bb5 0x138428c455189c6 0x1476270851c8a33)) (q (w 0x146a2aac4e30aa9 0x63447d451b89c2 0x1dd603b8a388e07 0x2a4a47dc4e51431) (w 0x6345b54a1987ca 0x136626c85069473 0xc2a283c4dd0b75 0x13742de430b854a)))) (q (q (q (w 0x8860c2822089bb 0xec229ec4db0a79 0xa9c1d743b1854e 0xb1e15182c6875f) (w 0x26720c3c1870999 0x17c4cc44cd81ba 0x16ee16589b480bf 0x25d22dec4e31449)) (q (w 0x61411149758f3e 0x88e0c589fe830b 0x19f24ccc4951595 0x63c4d5467d854a) (w 0x261e1578986933b 0x24d5c00715f5 0x185400046138c26 0x185631781908003))) (q (q (w 0x642317c6310321 0x18d40c846318c66 0x64631b81908c67 0xab231ac6610559) (w 0x19d417642ad8cca 0xbb633982ec8c6f 0x15aa330c6c90ad5 0x1b3c31b456b8d8e)) (q (w 0x189632e86248c6f 0x1aaa315c65d0c55 0x1bc4335465d8de2 0x15ae378856a8ccb) (w 0x19e2335c6f30d59 0x1bcc31746738de6 0x18d637986348c5f 0x1ae233ac6e10d5d))))) (q (q (q (q (w 0x1b8431846798dc2 0x198e37086628c63 0xab2319c6cb0c65 0x1a6c30942ad8d96) (w 0x199e34d86668c27 0x2311c6510c45 0x62400740018ca2 0x65e0cb800e8313)) (q (w 0x3a0c7c18f001d 0x634007418b8316 0x6560ca800e831b 0x3a328c791001d) (w 0x1e64007469b8f36 0x1ab63a8800e8d57 0x3a357c79f001d 0x1c2400746b98f2a))) (q (q (w 0x1e00381a4801f 0x692005c00b0349 0xaa40c3400d801a 0x137c26a418789ae) (w 0x13562728a18834b 0x267226bc33d0b79 0xadc4c345bd8092 0x1b2627189aa8d8f)) (q (w 0x2c7a365c3350985 0xad43dc87b715f2 0x1144ca46cf8dce 0x14cc59386e186be) (w 0x15941c687ad061e 0x5c1e187b9115a 0xd6a373c2490dce 0x1b9c36746f1857a)))) (q (q (q (w 0x1b9e38185f08d9f 0x169451b82d90dee 0xf5c1ed83230316 0xaec1dc83d9077a) (w 0x67c11346f3809a 0x110a384c0b903b6 0x234c3d4475182f2 0x16244fe82010bc2)) (q (w 0xfec27a86f709fe 0x16b454787c10ea2 0x131c0ad87090b4a 0xccc15a804d0986) (w 0x25cc3798335061e 0x133c29687b7002e 0x162a367c6cf0492 0x27640f881990a36))) (q (q (w 0x1bce08a8b308a37 0x1ee2384c4d10b45 0x1e463dd87518abe 0x157c3dd47958d9e) (w 0x2c003818c8f33 0x1e7e19e84c68f37 0xa72469c33506bd 0x4543a9498784fe)) (q (w 0x26762338499089e 0x16924d5c265158d 0x16224dac3c90172 0x99415049ff8682) (w 0x28962a58a609433 0x1e92547c9fd0bc5 0xfd2549c3f501aa 0x93a565c5e312a6)))))) (q (q (q (q (q (w 0xf645574afb8c8a 0x16941ed85aa955f 0x2cc65aa84509613 0x15843d683870d99) (w 0x11c1934b6b8f76 0x13cc5b6c36106b6 0x1eb4366855316e7 0x1eec3db8b6b0ac2)) (q (w 0x2dae2408493155e 0x1eea542ca850809 0x2dde3678b758ac2 0x27625bcca370d99) (w 0x2dee2c2858b03e2 0x1b341c38b7396e6 0xa425bec4490bee 0x15441c384c702ea))) (q (q (w 0x2d6430581f50476 0xaec5b58b7d0f86 0x2ddc3d686cf0f6e 0x1b325acc7950b4e) (w 0x8ec1134a6394c6 0x1ec4531846096fb 0x1edc15d8b6b16b2 0x1e545bb87ad0d9e)) (q (w 0x298c1f08b7894c7 0xaec5b58b770f5a 0x298e36787950f6e 0xf845bc8b770f59) (w 0xaec5b58a630b46 0x298e36787950f6e 0x182c5acc1f50aa1 0x2e062b087ac96ff)))) (q (q (q (w 0xf5c5bc8b838f76 0x1edc15d8b6b14c6 0x1bda531c6cf0f2a 0x17042764b6b857a) (w 0x2e161da864696f3 0x2b6a5c3c2d91329 0x2b6e3d4872f082a 0x2a6c261833514f9)) (q (w 0xe8c56f4a7d86f6 0x2e2e585829e9713 0x298c5bb8a7d0f59 0x2dde05983c894fb) (w 0x131a5c6c0010d65 0x2e3e24c838f0302 0x23aa5c8c6cf0d99 0x22e42f248eb8746))) (q (q (w 0x80427f8b938542 0x23ca5cac5890b0a 0x13fc10085e51172 0x131c1a085530b12) (w 0x5e43d487a713fa 0x1b3c3db87c10886 0xe3420585f7056a 0xd7c5c04b9794c6)) (q (w 0x154c19b84c702a2 0x1edc5cb85090b0a 0x1e542fb86cf0f76 0x2e525c0ca63071a) (w 0xb5419b86c702b6 0x9942b087ad1266 0x109c3e0872f0f52 0x1b3c3dd8b81084a))))) (q (q (q (q (w 0x2e441c687950816 0x1e5653182b514fa 0x2c00680071329 0x8741d185a694fb) (w 0x13fc0d384fa9703 0x1b325ccc2bd172f 0x125c2618b9b871a 0x2e6c0bc84c6973b)) (q (w 0x1b3c15a8b9d0886 0x1e543e18a63092e 0x2e7e2a586cc973b 0x125c3678b9d0b72) (w 0x2e7653187950f86 0x1b3e53186cf1735 0x13fc14e88b90bcd 0x18342c285ad04f6))) (q (q (w 0x9945c8854b16d2 0x109c0ad872f0f52 0x1b3c26184c70816 0x1f0c24b87b70f82) (w 0x179e5ce8a630f2a 0x179c2dc833d1669 0x1e543e18497173a 0x2b342c245e794c6)) (q (w 0x154e28485528d9f 0x162c29b82011715 0x8623cac5090b0a 0x1624306850d03da) (w 0xa72531c54b0b0a 0x47c3a94acd9622 0x2b361328acd02be 0x2c4608983a308c1)))) (q (q (q (w 0x11725b4c5ad0b45 0x120c59a83bf0666 0x3941e184089723 0x1dd25cdc3610eea) (w 0x10bc5bc4b9d878a 0x165448a85f89743 0x22b41c38b1e9747 0x196c14e4b1f8f72)) (q (w 0x24a6494844e974b 0x2d025d3cb55089d 0x263c2fe87010cb6 0x179c3df85af0f52) (w 0x1f0c24a84c902b6 0xf7c3e084670926 0x2c7e58f87b70576 0x2ea63d786471689))) (q (q (w 0x1bd44918ba70752 0x119c3d4898f0bfa 0x12541ef87530f86 0x16bc24087b107b2) (w 0x1f0c2f387bf0f82 0x2c7c3db82bb0926 0x273c5634b1f8f7a 0x1ea44fe898f02c6)) (q (w 0x2e9e3e185af0ea6 0x1c2a565c0d51595 0x2e9e2338399174e 0xea422789230dd1) (w 0x53c20246e996aa 0x132437487af1757 0x16bc58f8ba70f62 0xf641ef84670f82))))))))) (q (q (q (q (q (q (q (q (w 0x12543a984930f86 0x1efc3db82bb0902 0xf7c54446e98bce 0x1ba43db82bb07ca) (w 0xa6c2b985fe963f 0x1a5c491865b0dea 0x1ea44c78b55089e 0x1d4c3e184670752)) (q (w 0x113a2b9cba904aa 0x1ea45aa8ac70d1a 0x2c7c2b985f08d1b 0xf941ec849307be) (w 0xaec24087b1092a 0x1ba42f387bf0f6e 0x22c43cc45738f7a 0x1ee42408387161a))) (q (q (w 0xf942f384ed09a6 0x2c7e3db82bb07be 0x954264815b0d19 0x2a0c523468d8752) (w 0x2c7c34687af1692 0x119c2f387bf0be2 0x1f0c24087b107b2 0x13b424a87530926)) (q (w 0xaec1f283df0ae6 0x17f22b9c6e90f6e 0x1a3614381151252 0x1bcc374c21f0f49) (w 0xa1c2fe87010c3e 0xd82494c5af0f4e 0x291e023800305c2 0x17f43798593089d)))) (q (q (q (w 0x2d260ba84c4963f 0xe7a5d3c9fd0541 0x1ba413a4ba982f6 0x9fc14f8653119e) (w 0x2d543d387a90426 0x5d43a98ba90712 0x15cc26184c502b6 0x2eb62f387bf0f7a)) (q (w 0x2ebe1b182bd07f1 0x2ec626585370a59 0x15cc2628ba90985 0xa2c49085fc9753) (w 0x1552490c5af08ea 0x2ed629a8bb383d6 0x26ac3974bb78a5a 0x84c38081830cb6))) (q (q (w 0x11d414589210bfa 0x26ae0ad85af0f52 0xfd25dcc5730989 0x5a41504bbb81aa) (w 0x196c1c4870b0426 0x178c2ad86ef0f5a 0x2ef63d482650b5e 0x2efe32989511525)) (q (w 0x1eb41c482130536 0x1f0c305827b0ab6 0x131c3d48265177a 0xf8420587bd0ae6) (w 0x1ebc1d484310e5e 0x1efc3db82bb083a 0x2ef65d687c10bce 0xa72565c2611595))))) (q (q (q (q (w 0x994305827b177e 0x56c4d587a90f86 0x1ef41d481750ea6 0xf843d7872f177a) (w 0x2eb4205841d0862 0x1f042b987b70576 0x16525d6c5e70f7e 0x2efe2658bbd8b5a)) (q (w 0x1e925e0ca130f85 0x2f162d78bc39596 0x181c5e3c53f16e9 0x2f2e5e287c31793) (w 0xea426383870f5a 0x10c41f087af0e5e 0xaec5dc840b083a 0x1efc3e085730f6e))) (q (q (w 0x22c25e6cbad0bce 0xd3c1f94bcf8a7e 0xa7450785e297a3 0x1a2c4a8865b0dc6) (w 0x2f143e18a93141f 0x2c640bc872f04ca 0x2f4e0ad83a90f52 0x2f5629e86670d85)) (q (w 0x2f4c3d785731509 0x2a162f387bf0ae6 0x18bc5e9c6b709b1 0x2e365c681868c5f) (w 0x263c5638475139d 0x17dc2d781750ea6 0x2f224e7c26502b6 0x273c3e18a8507b6)))) (q (q (q (w 0xaec3d481790e5e 0x15cc51b87ad0f6e 0x16524e7c5e70f7e 0x2b1e1f98a8589de) (w 0x2f261b08077064d 0x14fc1f982bd1522 0x2e545e287c3141e 0x1ea41328bcb0f5a)) (q (w 0x13043d7872f0752 0x102c20e843107c2 0x2eb45e6815b139e 0x15cc3db82bb0892) (w 0x273e2f387bf0f82 0x17ea5d6c0471329 0x270c4ae85951762 0xa7c18c86530caa))) (q (q (w 0x56c2d7828b0d9a 0x2c9405789949763 0x11840258bcd880a 0x2f661d98bd788ba) (w 0x2f6e2b987b70576 0x281a5eec8d50d99 0x7d41f98551057a 0x1f0c55b8607141e)) (q (w 0x1ea410982651762 0x1d4c0bc872f0eea 0xe8c1ed83bb02ea 0x2c645d4838917ba) (w 0x130c0ad8bdb0f5e 0x15cc3db82bb098a 0x2c663de85e70f7e 0x2652374c6e90f4d)))))) (q (q (q (q (q (w 0x2ec622d8043164e 0x273c3d88b190f81 0x11842b98a809633 0x10545e54bdb8ae6) (w 0xe8c1ed81790e5e 0x1efc3db82bb17b6 0x131451b87ad0bce 0x2f643d74bcb8ae6)) (q (w 0x1edc15d8b191796 0x273c3d887c10ae6 0x2d165a287bc9633 0x250c5664bcb97ba) (w 0x1f0c2d787a904ca 0x250e23083251426 0x2b363ba89bd1329 0x1eec2af87b9024a))) (q (q (w 0x2f2c4a1838711aa 0x1174230872f0096 0x102c1eb843107c2 0xaec4e787b11632) (w 0x1efc3e085730f6e 0x38c4ca49cf8bce 0x11d44944a1b9436 0x1a3623a868c9253)) (q (w 0xaec4e7842f1771 0xea43d74b198f6e 0xaec2178ba89773 0x1bca5d4c9cf0f6e) (w 0xa7410f8653119e 0x1ea43d387a51542 0x5d40bc8b130ea6 0x2c642f387bf02b6)))) (q (q (q (w 0x29f25edc7b11797 0x181c3058547047e 0x1edc2e58ab90be2 0x2f7c5ed87c297bf) (w 0xaec4e7842f0ae6 0x2c345ac4bdb8f6e 0x1f0c2e586070c16 0x10bc2b984c31796)) (q (w 0x2f6c3db82bb139e 0x2dfc3034b598f62 0x7625e5c5cb16ff 0x15943dc84ed07b6) (w 0x273c2178b191752 0x1edc15d857316b2 0xc6453a41d98f5a 0x2ea62e5860694eb))) (q (q (w 0x76451b8a750d99 0x10bc2b98b591632 0x7664e787b70576 0x2c7a53ac319176d) (w 0x2d7258cc475022a 0x76258fc5ad0b5e 0x24843d44b599536 0x1ef40ad85890402)) (q (w 0xcec3a987c31356 0x1edc1a08499126e 0x179c3df87b103b2 0x2ede123860c96bb) (w 0xe345edc55b0f79 0x91c2eb4be183b2 0x2d745f084c297c7 0x2d665ac87c10f5a))))) (q (q (q (q (w 0x11325aec6d50d21 0x13fc2c24ae595ca 0x1a4445b85df17cb 0x1264494875297cf) (w 0x131c5f087ac9253 0x179c3df81d91252 0x2f9c22649298f82 0x181c5f1860c97c3)) (q (w 0x76424b879e97c7 0x125c2f382b517c6 0x1ec449487c303b2 0x24a619a852c8f3f) (w 0x8041c889d7053d 0x14ba4ebc5870b0a 0x1d4c2ce828f03b6 0x119c2378b5f0c1a))) (q (q (w 0xc141998be097d3 0x2fae2678b0497c3 0x14b418b8be917c1 0x5c1d18beb1162) (w 0x1eb43e08b830492 0x22c25c1c7bf0f62 0x9245f58a131252 0x2e0c2d685610f76)) (q (w 0x2e0e3df87c30f5a 0x1964385891711a1 0x23462c289d70722 0x23424ebc7b714f9) (w 0x275c286858506ca 0x171c13d828f0f52 0x119c2a58b5f0c1a 0x2a92468c46f0ea6)))) (q (q (q (w 0x8043d48a7d82ce 0x127c13d85890ea6 0x152c30386090676 0x2e0e5c18b4497d3) (w 0x161c2c282170739 0x15943dc8bed8a1a 0x174415a828f13ae 0x2d7c5f1860d0ea6)) (q (w 0x2f1c2c7846708de 0x12c25f7c7b30f5a 0x253c34f83f3069a 0xfca5f8c69112f2) (w 0xd2c1a784b112b6 0x2fbc4adcbf1089a 0x1ecc3d783a9168a 0x69c27b4bef8f5a))) (q (q (w 0x179447884ff17e3 0x27f43d487a7043e 0x2fb44eb4bf38f4a 0x2fb62e882b5051e) (w 0x14fc5098be30c1a 0x15942b087b90f76 0x11bc3a9855b0f7a 0x163c3d687b308ce)) (q (w 0x2fde0dd84d897eb 0x16145fcc4ff1671 0x22dc34f84b106ca 0x156c3de869112f2) (w 0x2ff6374859a97f7 0x12c4265869d1386 0x1134182834b0a5a 0x1f025ffc5610f76))))))) (q (q (q (q (q (q (w 0x1f042f18c0193fa 0x30164fe824e9807 0x164c20280d30f4a 0x1a8432288b71806) (w 0x164e1d187c10d52 0x1ea40b68b070809 0x2ffc1d185930966 0x15843dd853f17f6)) (q (w 0x2fbc5fa855b0f7a 0x1f043e187ad0f66 0x2c1e1d4895a8b27 0x1ec43d985931705) (w 0x2e0e14e87a88b27 0x1f04306827b1601 0x13642f04b0188ce 0x275c4fe88b70366))) (q (q (w 0x2c042e8828f0cae 0x284c5f18b1f0c1a 0x15843de87bb0a7e 0x1d4c35b85650ab6) (w 0x11ac255846f0c6a 0x10643d587b508ce 0x6ce3e0858f082e 0xe8c580c0e10809)) (q (w 0xaea5fac59517df 0x18345fdc49d093e 0x8045d387a89807 0x301e25a83650b12) (w 0x13cc2c2808d0b0d 0xc14089852d02b2 0x22c2046c44d089e 0x16642658b1f093e)))) (q (q (q (w 0x23434886d50b36 0x5bc10f87530e16 0x1e943d487a702ce 0x38458084070746) (w 0x166a046c53f0f62 0x87c2968c098996 0x11343d287a7060a 0x248c4e18b010746)) (q (w 0x15843dd853f0d3a 0x1132605c55b0f7a 0xd2c4918bef97de 0x302c60384b50ca6) (w 0x1ef43dd853f011a 0x15942ad85610f72 0x26b43d887ad0366 0x2363e0841b0e5e))) (q (q (w 0x11320d9c3a30899 0xe8c2968c07860a 0x1832606c017099e 0x76c2c48c0f83da) (w 0x14b418b8333066a 0x133c12488b10a5e 0x15843dc87bd0f76 0x30463d685650ab6)) (q (w 0x2d5e2e283b516ad 0x1efa5a0c27b1681 0x164c0468c139822 0x1f0a046c7c30f66) (w 0xf7c54f4593978e 0x2d4e13d8b52953f 0x16b41a58be71661 0x161427f8609167e))))) (q (q (q (q (w 0x1d4c2c284ff16a6 0xaec5f1849f0676 0x1edc2c78593153e 0x102c3e187c10f66) (w 0x2cc610a89d68b27 0x164c6094b53842e 0x2345a287c30f5a 0x2a7c5f145938f62)) (q (w 0x304c2c78bc7182b 0x2345a2859308ce 0x1cba046c7c30f5a 0x5b414e459382da) (w 0x304e4ae85f8968b 0x101c20080b30799 0x14f260cc2cf182f 0x14f62fc85fd03c6))) (q (q (w 0xb3c60dc50b09e9 0x17e427f8a2c983b 0xac460c4c1f8bbe 0x12a41a4808d1833) (w 0x30864d6840b0892 0x30840ad8c0b0969 0x1ee44d6840b0b1e 0x1f0420d872f0aca)) (q (w 0x5dc0464c0b8f86 0xdbc2c2870b0a16 0x1f0c29f8c0b06ca 0x1ef422484a90692) (w 0x1eec2b287b90ab6 0x1f0420d872f0ac2 0x199c1838bee9817 0x1ed45fa81870d62)))) (q (q (q (w 0x1bd44e186950f56 0x2c0c2d78a270b5e 0x257451343078b5e 0x15942b083069607) (w 0x105c20c840b1816 0x1f0420d872f135a 0x2fbe00f81b0860f 0x7240f281770431)) (q (w 0xcd42c485850a66 0x10840468be30676 0x1edc580842b1182 0x163c22484a90692) (w 0x1a744918bff0746 0xc1c2ad87bd0a7e 0x10ae3e185610f76 0x2fd62b28c190f71))) (q (q (w 0xd245fa8bab0119 0x22f45154bab8892 0x10ac5d58a9f088e 0x1a744918bff0746) (w 0x14fc183858f0952 0x1eec2ad87bd0f86 0x10ae2b287b90ac2 0x56c2c2850b0119)) (q (w 0x12a425884b306ca 0xd243e1842b0a7e 0x1ee42ad87bd0892 0x1ebc2b087bb0aca) (w 0x2f4a046c307160e 0x178c1d381bb0c6a 0x248c45b844d0bbe 0x1132215c6f50df6)))))) (q (q (q (q (q (w 0x1b045f38663074e 0x10ac2fc853d0a6e 0xd941a5836906ce 0x10ae2d785610aca) (w 0x1b1426c82ab0a79 0x6ec11986170d7a 0x17f42ef85e303c6 0x1a844ae88b70bf2)) (q (w 0x10ac362c4b10d3e 0x1eac3da808d0b5e 0x156c3de87c10ee6 0x23618385610aca) (w 0x181c30682b117d9 0x1ee43dd853f17c6 0x1f0c3a985650ac2 0x234233846d08de))) (q (q (w 0xd242c7855b0f7a 0xb3c27a408d8952 0x10ae0708406860f 0x2c145d5c4cf1839) (w 0x1eec3df824917a7 0xbbc2c24be78ac2 0xbe42c34bed85e6 0x7940ed4bff8b12)) (q (w 0xc5c19985891817 0x25cc267852d1162 0x1eec5f385650f72 0x26b422483490ac2) (w 0x30865ed808d0f7e 0x1ea2611cbab0491 0x309e1008c258542 0x262476c2db11d9)))) (q (q (q (w 0x13f4385801b002a 0x12cc16d836f02b6 0xccc34f89950962 0x14b44bc83170672) (w 0x15943dc84cf181a 0x5c1da83c30576 0x1efc6108be70f6e 0x2f4c2ad87bd011a)) (q (w 0x2342ad87bd0f7e 0x133c5974bd396ea 0x9241588b0517cf 0x2343df87b70a7e) (w 0x256c1d1855b0f7a 0x2dd46108bd30f5e 0xabc5f588b09853 0x1efc2248349002e))) (q (q (w 0x30a45ba895b0746 0x30840468bd30f5e 0x156c5e387bc92b7 0x14b25e3c46d0f86) (w 0x2afc6084bd3899e 0x14342c28587037a 0xa3c14689d7160a 0x2f1c2ad87bd0c1a)) (q (w 0x1d4c23384490692 0x1efc23687c308de 0x141a046c95b011a 0x168a11ac5e5046a) (w 0x177a283c5c5076a 0xb3c27d4235846a 0x161c5a9839c92b7 0x2f8c15882b50b0a))))) (q (q (q (q (w 0x16b412385df09fe 0x2d4e3e0860d0c0e 0x8ac14482630321 0x1ea44eb829f0542) (w 0x1dcc3da8201042e 0xfd412587a4978f 0x23ac45f4beb8b32 0xac42858b7b17ce)) (q (w 0x2941d848eb855e 0x1ea2052c3f307ee 0x47c0ac43b182ce 0x92428588be9823) (w 0xa5e14b87a89843 0x34c0ad80671821 0x30a608f84629823 0xaec2868bed117d))) (q (q (w 0x91c2e2831313ae 0x181c4b98bd303ce 0x30ae3db853f0c1a 0x48c616c31f08c5) (w 0xb4c59783c5132a 0x1edc1248c210562 0x15843dd8c2b099e 0xda451980a4985f)) (q (w 0xee400b40a5869a 0x2652618c7b70576 0x2cbc45f83c505a6 0xc4c61882b10a16) (w 0x30bc4b98bd3009a 0x30ac3e1847d0ea6 0x1eec23387b7099e 0x8545e34c2f8ac2)))) (q (q (q (w 0xdbc25685890e16 0xec425b4bc786ca 0x199c34c847f178e 0x11fe3d587b50cc6) (w 0x275c27f81ed0b0d 0x42c01381cb0c6e 0xafc1fb80d30212 0x12dc0ad8b470e5e)) (q (w 0x47c230402786d2 0x11fc23d87530c6f 0x196c4a88917004e 0x1bbc37186eb0dda) (w 0x91c1f083e907b6 0x18343038be316a6 0x1f041a487c30a7e 0x26b43d784670952))) (q (q (w 0x2fdc2f140278f62 0x92c110447b8bbe 0x8043d482810542 0xe8c31b424b845e) (w 0x1b8c4e1859508ff 0x1adc358818708f6 0x1eac3da86350cce 0x11e42b684670d33)) (q (w 0x158423e87530b5e 0x2f1e45b8a8e8dd7 0x26b43d7847f07e5 0x12dc14b85e288ff) (w 0x257435086e30bf6 0x11fc342894f12a2 0x14dc3758369057e 0x16bc4d687af08ce)))))))) (q (q (q (q (q (q (q (w 0x11f43a987c10f7e 0x1eec3d88c2f004e 0x2342b287b90ac2 0xa7c1258596852f) (w 0x1bbc371865b1386 0x18f42ef81870f52 0x13fc10083ab0d62 0x16241f983f70cce)) (q (w 0xd341b484ad0b0a 0x15843d587b506ca 0xd42125c5af08f2 0x1a621a8c3f71822) (w 0x1d4c2d785610ada 0x16bc4d68a8e88ff 0x12dc35088b70f82 0x33404944ad935a))) (q (q (w 0x16142c3872f073a 0x178c27f825501da 0xaec33f88b70bbe 0x1174182831306a2) (w 0xe8c06984ad02b6 0xb8c15f83f307ee 0xd243db824b08fe 0x26b43d784670952)) (q (w 0x1f043df85af08f2 0x30bc013847d0ea6 0x1ee42b087bb0f62 0x24e14b808d0aca) (w 0x3b631a86b708f5 0x132c125cc0b0a5d 0x118c1d1831f0b2a 0x13fc2c3811f08c2)))) (q (q (q (w 0x254436986e30bbe 0x1d4c14b80930d0a 0x1efc013847d0b5e 0x26b423387c1185e) (w 0x15843dd85650f72 0x2f8a013c08d0f62 0x11dc3e1853f1856 0x15843dd802707a2)) (q (w 0x2343d885650f72 0xa344eb402788ce 0xa5e09089948127 0xeba013c02717b5) (w 0x2a62cb85950152 0x16bc07686e31386 0x5a1a8c9610d02 0x61a1d7c3bf1756))) (q (q (w 0xd4633383510d62 0xc7c18988c11799 0x11fe3db845d08c2 0x12b62a083130a59) (w 0xecc2ca82bb0996 0x2d1c397847f0746 0x1bb44e18917096e 0x13ea33fc7b70dc6)) (q (w 0x4844ca82db14aa 0x1a6622e8461063e 0xecc15d83131851 0x19fc2ef84ff0d32) (w 0x1d4c1a882e306d2 0x1edc23e84790b5e 0xfb423387ab0f6a 0x15843dd83af0f7e))))) (q (q (q (q (w 0x15943dc855b0f7a 0xf845ec43518f62 0x19fe29f8a1317c6 0x19fc3e1847706a1) (w 0x1ee43de87bb075e 0x1f042b2855b0ac2 0x9c233808d0f62 0xf04091899486a3)) (q (w 0x26235bc45d08c6 0xb3c55646eb8672 0xc4c18f82bb132a 0x23b435b4bcd8f6e) (w 0x11fc5ec83c1179a 0x15942b087b90f76 0x119c3d8847d0ea6 0x23b620d872f0816))) (q (q (w 0x15843de867f0f75 0x23b43e18bcd8ab6 0x1ec401384670b1e 0x23b63e08351011a) (w 0x1efa5ebc3bf17ad 0xd442058bd711da 0x2343d88467004e 0x1b944ae853c804f)) (q (w 0x16bc33180ed0d82 0x11ec33c86c086a3 0x25444ae86e30a7a 0xd441d283f30d0a) (w 0x15941a6836906ce 0x11ea1a8c5af0ac2 0x1b121d2c53d0556 0x15842b285af06a2)))) (q (q (q (w 0x19e62868b3086a3 0xdbc48285890e16 0x1bb448b84b106ca 0x284c5a98be30ba2) (w 0x1eec1a887c30a7e 0x1ed42b285610f72 0x1f041a487730f56 0x1ebc2c787bd0952)) (q (w 0x1ea2362c0270ab6 0x23b6100827b154a 0x1f403580690001 0x185c5f580510756) (w 0x11ec11581bb0d7a 0x18242d685d70bc6 0x270c45b88ed167e 0x1a840b2862512a2))) (q (q (w 0x12c438586a90d3a 0x24141008365072e 0xb8c2858bff0ea6 0x14fc24489570922) (w 0xd443dc87bb0f86 0x1ed43db85650ac2 0x1ec43e087730f56 0x156c3de87af011a)) (q (w 0x146362858f004e 0x292034c3b10ea5 0xda42b280ed12a6 0x185c35e406b86ce) (w 0x11ec0f182330376 0x17e42fe85df0bc6 0x1a144a8895d0dc6 0xf445f383a307e6)))))) (q (q (q (q (q (w 0xda41a6856500d6 0x13410a81da80d7 0x1f64b98bd30b12 0x1f4115c5371629) (w 0x1eec61587c3004e 0x1ec42b287b90ac2 0x294342895d011a 0xdbc385806b0b6e)) (q (w 0x1ed43db836506ce 0x1ebc3e087730f56 0x15843dd8c2b0f86 0x1efc013855b0f7a) (w 0x1ec42b287b900a2 0xb8c317406b811a 0x2dc40f182330376 0x17e42fe85df0bc6))) (q (q (w 0x1ee43e087730f6a 0x2f4c1898c3080fb 0x29645f8c210a16 0xfcc03e83a316d1) (w 0x1a844a8895d116e 0x1f0c258869d0d3e 0x1ebc1a48c2b00d6 0x1eec05282bd099e)) (q (w 0x1efc2b287b90ac2 0x9c2ad87bd00a2 0x1c2a035c08d0f62 0x56c01f80450132) (w 0x12c4259899506de 0x1a8417a82ef05a6 0x2f4c29a894f0492 0xe8c1e2845507e6)))) (q (q (q (w 0x2fb201fc2bd099e 0xfc5f380170a7e 0x133c052806b155e 0x15942b087b90f76) (w 0x156c3de87af0f6e 0x1ec402887bf004e 0x2c0c372403f811a 0x1efc2d78a8f00a3)) (q (w 0x1ee42b087bb075e 0x1ae3d887bd0aca 0x24140de8bef11ed 0x2ffc167850b09f6) (w 0x1f0c5e6853f12ae 0x1ee43dd83af00d6 0x1f043db85650ac2 0x129a035c7bd0f62))) (q (q (w 0x1aa03eca4b0246 0x23401f80270ab6 0x1ae48784b2807f 0x246425941bb8bfa) (w 0x2e943544233853a 0x2f9c1588016869b 0xbf420043518f6e 0xd9e00b82cf117e)) (q (w 0x1e9c143821f1405 0x119408981230ea6 0x2c944ca831f0f4a 0xda62d7840b169a) (w 0x61c29e89150151 0x258435886c30d02 0xb3c21543af8cce 0xecc1d783290576))))) (q (q (q (q (w 0x1ed43db851f06d2 0x104420c840b0f56 0x106c39787b1082e 0xda627385af0ada) (w 0x106c397840b1601 0x1efc1b48b74875f 0x199c361853c86d3 0x2a651980a888f7)) (q (w 0x1f21b4c3691609 0x5c18f82af0562 0xefc1d7407d877e 0x1ec44d6802706d2) (w 0x9e3e0803f011a 0x13ec1b4c1bd0361 0xb3c2858bff155a 0x1edc33f8957091a))) (q (q (w 0x79c0ed43af8a7e 0x286c20144898c1a 0x1edc244895717da 0xecc22a8be28807) (w 0x14bc189831f0806 0x14fc1d784d30a5a 0x1cbc4d6840b16ea 0x1ec43e0803f0836)) (q (w 0x9e01387c3011a 0x102c01383bf1601 0x1cbc04687b1135a 0x2f6c3e0803f0836) (w 0x7ac1578554804f 0x133c5e985350492 0x23611e8226807f 0x37c08f807102b1)))) (q (q (q (w 0x5bc39787530e16 0x1ea40ad8b4702ce 0x13f417984f6875f 0x122608f82908807) (w 0x22c2317c27f14f9 0x19fe2678bd3066a 0x2652340c2db080d 0x2fb420046bd81ce)) (q (w 0xbdc17e89048d87 0x1b0e29f86c30d8b 0x2652487c261049d 0xf2a071c0e301ba) (w 0x2bfc501c463016e 0x286e15a84830626 0x102c21b89430e5d 0xac43db8a970986))) (q (q (w 0x273c3e0834917b6 0x30124a1c0270f66 0xe4358861301b2 0x9cc13a83ab030e) (w 0x1e9410f85990b2e 0x191430f89c30aca 0xa1c2fe87010dea 0x1eac23384870ea6)) (q (w 0x1f042d787af0ee6 0x1cba1d5c0270f66 0x130c2058437178a 0x1ebc3e087b7152e) (w 0x2f6c15880270f66 0x174c1d589430746 0x1ecc50d89cf0562 0x147c3e187bf004e))))))) (q (q (q (q (w 0xd240ba879e8757 0x131a4a1c0270f66 0x2a744a14a33952e 0x1d4c01387b302ea) (w 0xea43e185af0d1a 0x250e3e087af0f62 0x102c21b8bc30e5d 0x16bc3db8a970992)) (q (w 0x156c3de87b10752 0x250c24c8573092a 0xea4346875302ea 0x9c3d983ab0f62) (w 0x1f0c3df85af0f5e 0xeae3d38b750f82 0x11842d381131291 0x250e27a87b88d1b))) (q (q (w 0xb4c53ec99f0361 0x2c1426780a50806 0x179c15887b7152e 0x9c3d983ab16ea) (w 0x308458240a597b6 0x130c17882fd0b0a 0x179c15887b7152e 0xbc40ba84c895ff)) (q (w 0x1edc54b850b117e 0x129458285e70562 0xac405282af15fe 0xeac01387b30bce) (w 0xc140d940a596ea 0x2f6a0d9c03f06a2 0x263c59d40a5814a 0x11545f343ab8ea6)))) (q (q (q (w 0x131257fc7b7007e 0x182581ca33083a 0x16f4098808f03ca 0xd1c29985890a5a) (w 0xe34189854108c6 0x299c1c984c280c3 0x1edc5818061139e 0x9c3d980a517b6)) (q (w 0xe4c1c681d880c3 0x1845ba408f8986 0xc0c07d84c880c3 0x142c1678a97080e) (w 0x156c39787b90f7a 0x1c0432d83ab0aca 0x121c533898f0bfa 0x119c24084830ae6))) (w 0x1ecc05287b700c2 0x1efc2d787a9004e 0x30c7c10f86 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(11,1094503916161794094),(19,136345952051246),(31,76171292834334579537559598),(33,114363102093451),(40,1697925786780794926),(47,9334975834338937225364),(48,9298276038912806346798),(52,85768416903201),(53,1715924790516842528),(62,5111768930011970680768722793226286),(70,16443138194),(71,1085491220020133934),(73,9334903776195881705518),(82,1135043459901153326),(84,503637179181652529255754080857739783372866),(113,968358042658750510),(118,511804786775564539325184919369362346410050),(194,282280554095039643588122443794),(195,194620672491619),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(210,16242262243),(216,11275657350),(217,57494222599009442308622323429562605614),(221,37783211944482009621430304),(236,123708749971502),(237,11544125578),(238,15704883371),(261,7583703057),(265,9664602161),(272,11289668611578937106450),(273,11544125583),(275,12081062034),(276,16241819827),(277,1711498158918041646),(281,29319845722916825407619104),(282,931043344219167655751412547668),(292,1094505017351143470),(293,1062978719843754122),(331,8080381054647694049326),(332,7708187196958208465390314203914289),(342,14794739153262386675778),(354,56995315803388014039390579525249859666),(355,12027736546106405347334),(374,124523196739434889154707464),(387,1044962122311327945),(389,12175328513094859710474),(402,8634067138824709456076),(422,1589806406616678432),(424,76171477315286115515252782),(435,8966176092743297286190),(436,11879637126),(466,4237653432887843273533406313226106115904471128),(471,986362541938950177),(472,53329401225245),(504,1121528814205984976),(513,127008761258150),(533,118761685827737),(573,517249969260297448407461202620828462153794),(575,71032509456158426204938286),(580,986392234323968155),(598,1085496717980950733),(604,299616551934913576221182001177),(614,118211795427475),(616,15705358563),(617,16242229475),(618,136355885326525),(619,1067481768574460076),(620,13282160193960348811304),(622,13724936103172250435636),(630,1121530463808970968),(640,15200662114420902264888),(643,1139544311555875029),(652,1080992019110232232),(653,5111781311226231937892173995409608),(654,1117024664621220008),(670,940944446718682437742161002572),(680,1080994218401956012),(681,623997044324487282064988283088),(682,1135039063399170220),(693,14352071350785258668078),(713,684600474036715553),(732,1139547611231781084),(733,8892371093803075444872),(745,1135043461982863572),(746,1135043461982863540),(747,1117027414004367540),(748,1135041812513849524),(749,1135043461982617780),(755,133605763907630),(776,2028448957264014187361744988487686),(777,14942159955973048975366),(778,14315123789751604543522),(779,15089887040847405711394),(780,1697925786780794940),(781,3481969),(782,1932097572630560800),(783,3547451),(784,37782916774058281973399612),(785,3350793),(786,3547409),(787,3252501),(789,3547417),(791,29319845722916825340444701),(792,14647165183078376472610),(793,14794739135668052885538),(794,14499591248083033849922),(795,120960977617053),(796,990912324880752787),(797,3186995),(799,1121530461929537689),(802,3547447),(803,1040450275608510671),(804,1400652473420890154),(807,309514329667067985549920043037),(808,1035908187906162790),(813,3547457),(814,3187043),(815,13097638698481107927106),(816,14462751815227515977774),(817,14647165200672710262850),(818,3187015),(819,14942313105852063088706),(820,15052993570294320398402),(821,3219811),(823,114363102478481),(825,3219787),(826,3252579),(827,3187019),(828,72846377854950238275641390),(830,262466865186225991416331452422),(831,73450951463264434129682638),(832,1040450275608019079),(833,118207634554926),(835,53329401225233),(836,3514711),(838,777500098112323837167787278395),(839,936862535235461255),(842,3514715),(844,4766940730859954602618954276118574),(845,1089951383434608754),(850,4888578235982997257190569973317678),(851,85768014250011),(853,1080944184179867760),(854,702641815480746012),(855,1116972981198831736),(859,66499000721093870488698926),(860,1053922586415644778),(862,968356942811578414),(865,9335137998014275797193),(866,1139543212648243401),(867,8301989710103513186464),(868,623993417178057513059625566343),(869,1013428677374484683),(870,1966314),(871,113648067033868526630674520),(872,1860050425496748114),(873,3416435),(874,3449203),(880,62871780481828375611097134),(883,1121530462130823314),(884,7717937198),(885,62871706699349633019265160),(888,114363102478407),(889,11585118278274758623261),(891,74962256293719262832951494),(892,70126220951341723301773511),(897,12416606354),(900,1099011915446534354),(918,684627416971264024),(936,15435915310),(954,113809252540462),(956,80273610948662),(958,80273610948666),(960,118207634554944),(961,927821796849270862),(962,963869287847886934),(963,981864992377716826),(965,1008886590141939808),(966,7822338331537795268742),(968,15705358382),(970,5050916748231341980135400279605280),(972,15704317998),(973,8412526043962317013138),(975,74961702832838160017522734),(977,1134987379708313724),(1105,1094495120471548102),(1106,15436726385),(1107,1026940026280878284),(1108,113813010628689),(1109,113813011112078),(1110,1966310),(1111,9150621011629736509529),(1112,8707921672962785788108),(1113,932357836364718222),(1114,1950094376537817120),(1115,3449209),(1116,3088705),(1117,36574286156377732283760672),(1118,9150593986187708997784),(1119,1094503917638443206),(1120,1026940026482163865),(1121,1544788004676763680),(1122,3088737),(1123,1697910391738859552),(1124,36574286124865180886564896),(1125,3088695),(1126,1715937986266988600),(1127,3383611),(1128,42041764588988573801733925317814976558),(1129,995409880751382670),(1130,1058466873409683663),(1131,79171347136545),(1132,936862535235330183),(1133,1026940026280878283),(1134,8412692695292820635790),(1135,1026937277300465809),(1136,8412670174545636294795),(1137,1544801200426909752),(1138,8855419025868775497821),(1139,113813010628679),(1140,8855139778499468304443),(1141,465548153660350336278903947320116365688919),(1142,57128275561093068981911584),(1143,16108011627),(1144,11437526296992653131814),(1145,11806479192865622130736),(1146,8560329705974331457736),(1147,118211527385238),(1148,596757225119620152176533700742),(1149,1117027414004408500),(1150,139104596893867),(1151,2629947),(1152,1445688469694595114),(1153,995363693812990016),(1154,1139543212648366288),(1155,68916704768359992030445718),(1156,8412728728488691105946),(1157,1139547611231568050),(1158,1013424278857842841),(1159,11437526291494759243798),(1160,1085491219751624864),(1161,963850593868234838),(1162,3121523),(1163,3514721),(1164,2892097),(1165,1445708812874547232),(1166,1085491219751575712),(1167,3121473),(1168,309521584070549411513952895005),(1169,3383643),(1170,2892123),(1171,2842939),(1172,1062978719844114637),(1173,29319845686888028388589600),(1174,80273610948672),(1175,8412728729038447321295),(1176,9335079445721628926112),(1177,1040449725382910154),(1178,9335079445721024561305),(1179,1139536065151606984),(1180,1139531116141191322),(1181,16980418716),(1182,1026944424327389391),(1183,120406926213166),(1184,3383607),(1185,1044959371652284462),(1186,2629943),(1187,1445686270402805782),(1188,1414228693312036890),(1189,2810167),(1190,16980418780),(1191,3449175),(1192,3383639),(1193,3088727),(1194,136353803845689),(1195,1139536064883155144),(1196,1117015867252219958),(1197,1044962121573015718),(1198,3416445),(1199,136354475016249),(1200,14315123807345938333762),(1201,16980418748),(1202,1139547611231617208),(1203,1589806406616612896),(1204,80273946034240),(1205,1139543212446843085),(1206,8486475169637500305608),(1207,1139547611231699122),(1208,129758144053323),(1209,1094504467595583658),(1210,9150283194377475915866),(1211,9335137994166656278737),(1212,3416411),(1213,2842967),(1214,968388282987126926),(1215,9298172437973059895374),(1216,1139547611231748312),(1217,9187528005075795230806),(1218,1121524407836917806),(1219,11806208973589243494429),(1220,990912328639307915),(1221,1134992872366907451),(1222,1089956879381569597),(1223,1134992872366907438),(1224,13824950319),(1225,1687616),(1226,80273610948654),(1227,16309330130),(1228,8855450584058294812829),(1229,972895731307430035),(1230,856722517417220641657786425390),(1231,132505111175335),(1232,74962293209726508034556072),(1233,16108044391),(1234,16711983288),(1235,132505715417264),(1236,72543814295617704243101838),(1237,4563940815297672230835734140272669),(1238,1117010361842343982),(1239,128657893621807),(1240,15705309280),(1241,9298167939323382202461),(1242,73753441132045579415355603),(1243,129206173802669),(1244,1135039063399211180),(1245,1080987070167130256),(1246,1040445877024571527),(1247,11806208971939372072977),(1248,3039547),(1249,3383667),(1250,3039553),(1251,132506721845357),(1252,16644513965),(1253,101716705247376),(1254,1715907196183052320),(1256,2842935),(1257,3039543),(1258,1139543212648317098),(1259,98967590600750),(1260,1135037413930401964),(1261,3121463),(1262,1855518784631537696),(1263,2028404384168011861222355525255174),(1264,13872496542212319518776),(1265,3121467),(1266,977373487780929670),(1267,1117021357562339383),(1268,8486466158039661658246),(1269,1860017436120989718),(1270,936862532081139847),(1271,13651153631026661179442),(1272,8265127718561686536288),(1273,9298167940976341516444),(1274,1116976274834137143),(1275,1418669620776599584),(1276,1445688469694529562),(1277,136347495784491),(1278,8120639534),(1279,1085489020191482032),(1280,8892357580805304344780),(1281,73148129640483477639553226),(1282,129207784136843),(1283,1058466322848465038),(1284,129207784038539),(1285,11806461178466844147744),(1286,139104060407925),(1287,849303339624973870246088081440),(1288,1418664672638681126),(1289,1139544862318485724),(1290,13651108582383788974135),(1291,9335079442422691348680),(1292,11806461178466374254617),(1293,8929282601297611768013),(1294,139104060407989),(1295,11585073225236054728730),(1296,1103514963975757970),(1297,1085481323140268174),(1298,626472622171585122908373622984),(1299,1711436585662906414),(1300,1950091627960090666),(1301,1085497268072218825),(1302,132506722107501),(1303,132506722107441),(1304,1139545411738575036),(1305,8892357587952868163744),(1306,9298086821201158496334),(1307,1085491220020134095),(1308,103915862712458),(1309,1040455772025438313),(1310,131951059542065),(1311,1080943079768596527),(1312,1396207697464320022),(1313,1116927895785627673),(1314,1040445877025054862),(1315,69521130771167260804972683),(1316,972895730905194646),(1317,1094495120404332698),(1318,1040449725315760270),(1319,1013430326440575130),(1320,8412728729038447345864),(1321,702630265642000443),(1322,118211594215559),(1323,1026942225639637192),(1324,62871780481787688244330529),(1325,968388282987135177),(1326,120410617782426),(1327,8412701702492075417800),(1328,74962293209726508034818248),(1329,76473450461721297466007696),(1330,1103507267595632840),(1331,1026944424662982860),(1332,968389382498336903),(1333,123709823778973),(1334,68916852369334729294020762),(1335,1121521666642092236),(1336,1026940026280837319),(1337,564568668145934015354218528918),(1338,76171182131347190535807180),(1339,1026942225236984008),(1340,76171514204269013838266580),(1341,1026944424931451080),(1342,132505111158918),(1343,13872496542762007986201),(1344,123709823844507),(1345,123709555343511),(1346,13651113095330674655303),(1347,136904768684149),(1348,75264635363109006095352008),(1349,1013428677710078103),(1350,114363102445719),(1351,1693419988130136110),(1352,1085491219147604166),(1353,12617969311018801020953),(1354,8302007728900605739158),(1355,1085492869623087313),(1356,9298280542513307254996),(1357,123709555318944),(1358,123709823721632),(1359,139104060383445),(1360,83567246254126),(1361,977398780709625990),(1362,29319845722916825407553568),(1363,12987016787981636993041),(1364,932353985255489675),(1365,1094495120471548054),(1366,8412683683694915035271),(1367,133605831188693),(1368,1094498968963555482),(1369,1058466322915647686),(1370,1013430326775750810),(1371,1139544861244612796),(1372,136905573990569),(1373,118211594494102),(1374,9149810266932672462870),(1375,127007620407462),(1376,1099011915513651410),(1377,1139544860908822701),(1378,71032878368518053767520456),(1379,916178996508921049908308009042),(1380,36574286084320138514333728),(1381,36574286084332234618626073),(1382,8523332624585558409262),(1383,109412682498185),(1384,1121528813870252208),(1385,1544788004408262688),(1386,1026944424662892697),(1387,132505110650929),(1388,113647919311233919278841905),(1389,7626978365443625884709842525208608),(1390,564565645462391544464620978314),(1391,1040449725517127830),(1392,12765709902292852490266),(1393,29319845736440270149648410),(1394,35063091961364546388115530),(1395,900821639964467334),(1396,1139539913509281994),(1397,1139539913509298381),(1398,114363102445713),(1399,936862535234469904),(1400,133604756594739),(1401,1544765462205054998),(1402,64382089016960390979043464),(1403,130307229155533),(1404,581901340111485295569820836040),(1405,1950089428668399638),(1406,8486466158589753508040),(1407,41875712506517958923616920336751820846),(1408,118761685926041),(1409,8892357587952868188320),(1410,15435685934),(1411,34760196396652087829258319),(1412,133605831123122),(1413,1445724207111176252),(1414,9187577559523492823249),(1415,72543814259588907627249807),(1416,120960976576539),(1417,8389107758),(1418,1711436585126035502),(1419,1711502556964552764),(1420,7708172398800109287980992238673949),(1421,123709823844505),(1422,1013428677374058641),(1423,8707854061237236031534),(1424,1058466873409683661),(1425,1441220608355844128),(1426,118761685926023),(1427,114363102478471),(1428,1139544861982810325),(1429,968389382498762887),(1430,123709823778849),(1431,76171477315282266889027794),(1432,8892141388778985103406),(1433,1121523315976634537),(1434,1121520017039089872),(1435,123709823778905),(1436,1693419987324829742),(1438,1589837196700745816),(1440,11806767454028501991456),(1441,1697892797673570336),(1442,11806353092076122865689),(1443,53329401225241),(1444,123709823844509),(1445,7637596114593144750113),(1447,9150648036531136757960),(1448,1441184869328994336),(1450,50030866309147),(1451,626471110239484295984830455961),(1452,74961702832843657978642478),(1453,1139544312227045589),(1454,3039579),(1455,9003074010814876442670),(1456,129758144512075),(1457,123709354016928),(1458,132506990280809),(1459,7626978365444658762753187739189265),(1461,74962256293719262832951367),(1462,8634058125577939419334),(1463,1693481561117065304),(1465,5111763977949840365782045375979724),(1466,15704121390),(1467,981902380739747991),(1468,9187573055923462799573),(1469,9298244509318241714380),(1470,12685041810),(1471,9335151511563212128460),(1472,134156726722611),(1473,1441184869865865248),(1474,8966158070098450620623),(1475,8523328116587884527662),(1476,1040449725315334227),(1477,37782916774043986845630496),(1478,262474119589653374185372729350),(1479,123708816728209),(1480,9187573047126564462797),(1481,36573843362462369216593952),(1482,596758433233301074223644999712),(1483,127006881423399),(1484,127000640020519),(1485,8966086008105829187630),(1486,8966104024153605660718),(1487,139104127631565),(1488,9187573055923462873301),(1489,37783212025555599678472274),(1490,1950094376806318112),(1491,11806461178466374369312),(1492,1139547610761887957),(1493,8966203116541158547657),(1494,914310998302703662),(1495,103370795438902506085302294),(1496,66196474086762585095553070),(1497,1135039063399170219),(1498,76171182140359338062610634),(1499,1139545411738632373),(1500,963833548283469870),(1501,12617969311018801094681),(1502,1666466560019808338),(1503,1666466567536140370),(1504,9003096604687838707758),(1507,1896081971361808430),(1508,70730204164734479723225286),(1509,76473745650166570851934412),(1511,76473450479738995181469900),(1512,12617969311018801291339),(1513,1094504467595583690),(1514,2271899778577775247328590166507564),(1515,8966108532151884111918),(1516,8117553799512282800174),(1517,16106774574),(1518,1080984871546536143),(1519,76473745627640875865251886),(1520,40047780529303826022433128359635124306),(1521,9335169527061367455956),(1522,132506990542953),(1523,623996742166823858302160109778),(1524,626471413245652846262717448238),(1526,132506990485703),(1527,11275657367),(1528,127558852821031),(1529,931024609817039742582951444526),(1530,73148055839996932935770158),(1532,1693481561116835886),(1533,1139536064882999453),(1534,1666395090623021102),(1535,132506990485680),(1536,16643465262),(1537,9335115476166841434269),(1539,1558357077675171922),(1540,1666456664415027250),(1541,11879669898),(1542,7018315433057865028918585976381486),(1543,1139540462862213293),(1545,1878069771875745884),(1546,9335169527061367455961),(1547,8929206035155875692742),(1548,8929264583050610270409),(1549,1085494518957547718),(1550,1085494518957662409),(1551,7708246653142632407399232239796312),(1553,73451135939714570174259246),(1554,1441182670305738784),(1555,1441249191296090144),(1556,120960977551517),(1558,1058466873409224843),(1560,8966176086145489240110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2390302,get4 s2390302 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2390302 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9943dd85411729 0x299c213872f0ac2 0x23c0ad840b0982 0x1ecc05287b71606) (w 0x305a07dc7c1004e 0x2f6a098c2b105de 0x247207dc7a901f6 0x2d621a3c79f0846)) (q (w 0xd241a384bd17ea 0x2f6c01387b3014a 0x2f6a030c06101f6 0x24745ed4347811e) (w 0x29403085e70846 0x2c121d5c0270f66 0x108c1df8401059e 0x1ecc05280610bce))) (q (q (w 0x142c5bd40a5804e 0x5d425244bd855e 0x179c15882af014a 0x1ecc07d83ab00c2) (w 0x22dc60f4061804e 0x61c2ca40a592ba 0xcf415a8be281f7 0xeae54e84c703b2)) (q (w 0x2f6c260c6c51239 0x9c3d985610f76 0x1edc1d5893700c2 0xeae01387b300c2) (w 0x1845f18545173d 0x152c5f14573856a 0x1ecc2b981d88b7b 0x1b145ba4573804e)))) (q (q (q (w 0x9c3d98061011e 0x134a047c57317b6 0x14fc48288b10a16 0x12fc2b087bb17b6) (w 0x23c49b8497090a 0x1841a487b70756 0x2412047c0270f66 0x15843dc87bb0a16)) (q (w 0x1841c983ab8aca 0x9c3d9808f0bce 0xeac3de402797b6 0x14fc5ca40618ab6) (w 0x14a46148752811f 0x1e5447a858508fa 0xa0458283ab8a12 0x1ea401383ed0692))) (q (q (w 0x10cc1ed84ec8ae7 0x118423183130576 0x193423e861c8f3f 0x44c08f82750ea6) (w 0x1edc3d2821f0f3e 0xd942b287b91626 0xeaa2b9c0270ae6 0xd321d5c7a91626)) (q (w 0x1ea458984b71542 0x15943dc83ab06ca 0xd242b9872f0826 0x27aa1a6c02707da) (w 0x1cbc329821f01aa 0x10ec14f87a51542 0x1edc53c87a91626 0x80415887bf0f86))))) (q (q (q (q (w 0xeae01385130b16 0x144c1d582f714f1 0x1f0c3db834d0562 0x1ecc3d380270f7e) (w 0xac453c434d97b6 0x1cbc49f879f0876 0x1ee42848b47075e 0x2f6c01387b70aca)) (q (w 0x271a1a6c7b3069a 0x257414f85ff0402 0x12d4354869f0cb6 0x2c4c1d5c79506ca) (w 0xa722b9c5090f52 0x17c43d48b1304aa 0x9c2b98b048f2b 0x10ec53c457397b6))) (q (q (w 0x1d4c247848b0576 0x1ea45a381670e5e 0x9ca3cfc7b70a12 0x122c15d49c783a2) (w 0x1e7c58249cf891e 0x119c2b9879f804e 0x143c53c49eb8f86 0x1d4c24589cf1677)) (q (w 0x122e3db87a902ce 0x14b429a83411765 0xd344f58bda967f 0x10a415d434d8f66) (w 0xecc2318a790626 0x14243db8699023e 0x1d4c23e83aa8d33 0x2c143e185090d32)))) (q (q (q (w 0x9c3e187a91626 0x27ae07386808d33 0x29e234cc69917b5 0xc4c18f8add05e6) (w 0x11fc2318bd9080e 0x1cbc49f842d01c2 0x1a643db8b47075e 0xeaa23fc0270692)) (q (w 0x15cc3e143ab8a12 0xd343d7847f08ce 0x1e7c5ed46998f66 0xd343d7847f0d32) (w 0x236c2f9434d8f66 0x275c08f81c508c6 0x172c2e681ed0522 0x142430685850b0e))) (q (q (w 0x2f6c3db853f1426 0x9fc13a447f804e 0x1e9c3d2821f0d33 0x11fc582479f8f52) (w 0x804495447f8f62 0x24145ff836511b7 0x1e9c13f8bdb0a7e 0x9c28787a902ce)) (q (w 0x255c2488753160a 0x1edc1a6847f08ce 0x161a1a6c7b10f66 0x6f44cf833313b2) (w 0x24fc0d884630332 0x142427a84f70046 0x9d4588859a88ff 0x2c4c3d387a5043e)))))) (q (q (q (q (q (w 0x2b7601181b09257 0x142427b84f5133e 0x2d362a586069623 0x2b7627b8add09e9) (w 0x13d456e82f11665 0x10a42034b538a1e 0xd345ba4b59859e 0x2da60728994869b)) (q (w 0x29e25b0c53f16c1 0x2dc628484ed07b6 0xe725cfcb3315b9 0x161c2c281c51662) (w 0x15041c885849663 0x2f0e2a0852c9767 0xaea5e2c5130575 0x76a5e6c429083e))) (q (q (w 0x14d42a48beb8092 0x143c27a45498a5a 0xc1e287830697eb 0x2fde23b840d0961) (w 0x301627a82f111e9 0x304621d84330575 0x13b460fc3e514f1 0xcec4534c218a12)) (q (w 0x144c53c48a787be 0x15042c24c2b8562 0x30ce0e289d6985f 0x161c2e685f303da) (w 0x14fc50985090c1a 0x280e501845c986b 0x30de2a389b70c19 0x14d261cc5450575)))) (q (q (q (w 0x2ffa5f5cc3717d6 0xa72613c255184e 0x4842304c3b8502 0x30f6140829e8243) (w 0x2ba261fc1bf0361 0x2fac2314c418626 0xac417c8a7897d7 0x31161a3834c9887)) (q (w 0x311e3d482131879 0x120c0ec8b3b1609 0xd343d88c450902 0xd1a59dc7b7004e) (w 0x1ec41a68b3b090a 0x109450d8b74868f 0x1ec41a6834714de 0x275a1a3c0270f6e))) (q (q (w 0x173c598826b0a86 0x13b46158a790be6 0x156c3dc87bd0a12 0xd361a487b70aca) (w 0x1ef415a850914f1 0x15942ad834d0f72 0x2d1c1d5434d8f6e 0x1ef439787a91626)) (q (w 0x15942ad834d0f72 0x1ecc1a387c308da 0x91c2ec434d804e 0x2b940f289709677) (w 0x17340e284cb13ae 0x119c2f98b9f0b5a 0x30d428484ed0b0e 0x30e24b8c3a90a7e))))) (q (q (q (q (w 0x16b4265860716a6 0x1edc37485990b36 0x30e6147860c96a7 0x61c5de4c458a8e) (w 0x12d448c8c26977b 0xe5c38587a902de 0x17341b2833b1662 0x13b42c284670be6)) (q (w 0xd2429f8c350a12 0x24a598c0270f66 0x2f6a049c60b1572 0x17ca1a6c34d1662) (w 0x14fc28a8587038a 0x309e2e689d69663 0x2c122c9c5930f51 0x79410c434d869a))) (q (q (w 0x29e42848b04986b 0x1edc61581d9056a 0x762624c027069a 0x2f6a625c2b1056a) (w 0x156c4c24c499892 0x134c29649858aca 0x313e279852c989b 0x2412628c985004d)) (q (w 0x31445ed8c53952e 0x1edc1a68c4b1892 0xa3414789d6869b 0xd361a68b749893) (w 0x10b4397816b0ae5 0x11b42058b070f5e 0xd3401387bf068e 0x15042c283910e16)))) (q (q (q (w 0x1ef428485610f76 0x1ebc3db8bcd0ab6 0xd1c236840b160e 0x15ce1a680270f7e) (w 0x1d4a62ac2811549 0x315e233846f188a 0x156c10085870f79 0x3166354865b0542)) (q (w 0xd941b689050f79 0x2d1c62c84b698b7 0x10b42a2872f1542 0xd3420587b7179a) (w 0x184262ccc5b004e 0x28c06c82bf0232 0x1a541fa83f308a6 0x11a42cd86d70d12))) (q (q (w 0xea458384cb08d6 0x1e9c62c87af180a 0x1ed437487a90f4a 0xd1c1a487730f56) (w 0x1f0c1a6840b0f7e 0xafe5ba8c510ae6 0x166c36b868917a1 0x1ebc60283a90996)) (q (w 0x1eec37487a918b2 0xd1c1a482bf0612 0x1f0c1a6840b0f7e 0xafe3d98c510ae6) (w 0x2c121a3cb470965 0x2a5c61742bf857e 0x29bc6258bdb0ae7 0xd3401382bf0f6e))))))) (q (q (q (q (q (q (w 0x5a15fcb7518a2 0x133c1788c0507f6 0xd942c4434d917e 0x27364e685fc8c23) (w 0x16e25e8c4cf173d 0x2f6e3db824912ae 0xeaa617c2150b19 0xbdc25e4c598502)) (q (w 0x182c624875298b7 0x275a62ec46708de 0x31240344c5f8a9e 0x8e405a822698c3) (w 0xd0419b845c98c7 0x319e24685b898cb 0x31a61df8c651799 0x2c12635c33b0575))) (q (q (w 0x2dd44c28349069a 0x89a1a6c2bf004e 0x31a463349858336 0xd945164b75979a) (w 0x1a7437a84b10bf2 0x2f443dd4a2d88da 0x9c15f8c510ac2 0x9a42c94027869a)) (q (w 0x9c58242bf93ae 0xd3654385f8804f 0x30ca2c9c05b012d 0x2a1e2c2858b0a86) (w 0x16e2582c54d0c11 0xee44ab82bb0a96 0x26d64da85a29867 0x1192628c4cf060d)))) (q (q (q (w 0x2a1c5bd4c67927e 0x31b6187866e98d3 0x88a378c3050de1 0x15042c4853103ca) (w 0x24cc1af84d3115a 0xa1c58c4c6f861e 0x196c62387a69633 0x1ef438586a902d6)) (q (w 0xd941be837f0962 0x2f34216872f18de 0x9c3d6840b0f6e 0x19b42d98634988f) (w 0x15c41b882c70bf2 0x1132638c2e50ab2 0x254449183f30de2 0x31ce5a587a88de3))) (q (q (w 0xaec1878c7586be 0x2d1c3978c778866 0x1edc378869d0966 0xea43d682fd0816) (w 0x9c41104c798f5e 0x13bc397859b01aa 0x17fc16384330b6a 0x19c431e82bb0bf2)) (q (w 0x184c19482ab065a 0x28c01d867d0002 0xfd4226844f0022 0x248c4e1895d07e6) (w 0x12c434e869f12a2 0xea463c83650c7b 0x1eac3db8c470f5e 0x1efc20580270ee6))))) (q (q (q (q (w 0x24aa63cc51f05fa 0x1a74265861f1386 0xcf4258852d0d52 0x2f346378365114e) (w 0xc643df840b0f6e 0x280a495c0270f5a 0x31ee53a8b3f056a 0x2bf41ad850909e6)) (q (w 0xf5c5014c7d8632 0x31f463fc8a711aa 0x31e43d883191256 0x1f0c01387ad0f6e) (w 0x14243dc4c7985fa 0x32063dd855f0d9a 0xaea63cc7b318f2 0x10ec21985850a82))) (q (q (w 0x5ac1bc872f0f7a 0x10ec63b4c838f6e 0x12cc5a3872f18ef 0x102c3db86f10d3a) (w 0x18f2642c3a90f5a 0xea4642836505ee 0x1eac3db8c470f5e 0x1efc20580270ee6)) (q (w 0x554232463d8a3e 0x25441f98c478746 0x31cc642c4b30d3a 0x1eb41ad835f057a) (w 0x1ebc2058c87804e 0xc644958c7f1913 0x1eb43db863d0f62 0xb5427a463d804e)))) (q (q (q (w 0x6fc2a782be9257 0xd942f7858516f6 0x28b425984b10b5a 0xfcc4a789510d42) (w 0x2dea63fc7c30752 0x117a632c58518ca 0x31944538353127e 0x1a744a883f30746)) (q (w 0xaf420587b70966 0x319601387ad05b2 0x16145bd83371911 0x13dc15e8c7f0f62) (w 0x24ac3d787bf0816 0x69427a80270f5a 0x1b343dd855f0f72 0x1cba645c7c30c7a))) (q (q (w 0xaec385843302d6 0x3194645837d0716 0xaf43d78c7f0f62 0x316c27a84f71256) (w 0x6942af86cd0f72 0x1edc63c863d0f76 0x1efc3d980270f5a 0x2bf231ec7c30816)) (q (w 0x2352632c35b05e2 0x229c3034c7987ae 0x17a46408c6f0a8a 0x2f3431e80270f5a) (w 0x31bc3d64c7f8f6e 0x25ac3664c8b804e 0x88c299496b9916 0xb5446e8c371917)))))) (q (q (q (q (q (w 0xccc19e88ad0d9a 0x31fc4b588a706fa 0x1eb43db8bcd083e 0x88a4b5c63d004e) (w 0x1824299835f136e 0x10cc15d8545061e 0x1a742598b470e5e 0x31fe20587b70de2)) (q (w 0x14442278c490d4d 0x182c34e88ad1246 0xd9445384b11426 0xbf42f48c8118fe) (w 0xaea353c40b0f6e 0x1cbc21d843318da 0x1edc641870b168e 0x1cbc2a58c1098db))) (q (q (w 0x31b43668b470b0a 0x1bc434e84b30962 0x31b6353840b0f6e 0xf842738a131159) (w 0xca415582bb058e 0x250a63fc51f0cfa 0x1eec0d289438abe 0x28c000867118fe)) (q (w 0x113c15e80110076 0x248c1f983f5089a 0x229c258869d12a2 0x1a9c636836505ee) (w 0x1edc4b587af0752 0x9c3d687730f56 0x18f420587bf0f66 0xfec3ba88dc8d4f)))) (q (q (q (w 0x1234186845d0782 0x1eb43db8bcd083e 0xc64644496b804e 0x280a636c0270f5a) (w 0x255c15d8c7f861a 0x1ee2641c43b0866 0x694366855f1622 0x250a588cc6d0f76)) (q (w 0x6941a985510afa 0x235422e81f50f76 0xf841eb8a9f0c16 0xbdc453843f056a) (w 0x1ec44b58c831622 0x9c3d687b70d4e 0xaea31ec63d0f66 0x1a9e21d8433061e))) (q (q (w 0x19f433882ab058d 0xec000c0a30002 0xfcc226844f0022 0x254449182ab87ea) (w 0x319a4a1c4b10d3a 0x2c9c15e83f30746 0x3944cd496b86b6 0xb2415d87751337)) (q (w 0x2c463db835b06be 0x1eb2633c1eb03b5 0x320463780271622 0x101a588c0270f5a) (w 0x101a636c2d5151a 0x265246cc2d711b2 0xaec46c8c839336 0xc7463688ad1856))))) (q (q (q (q (w 0x1edc6408c6f1622 0x22b2588c0270f5a 0xf6c15a864718d2 0x17b42f98a790b9e) (w 0x9c3d687b71622 0xaec2e58a889623 0x134c29685450a7e 0x31a61ad89330592)) (q (w 0xaec644c49d17bd 0x14fc1258588991b 0xc7463684d3115a 0x1ee2125c7b718d2) (w 0x694640855f1256 0x2c441258c698f76 0xaea125c0270f5a 0x16b45134b1187b6))) (q (q (w 0x305c1ec8bde991f 0x2ba2648c64705aa 0x4c460b82bb06a6 0x101c5f784fc95d3) (w 0x324e16a892b0a22 0x3256039806f1329 0x32541b1831d0d05 0xf6c1db84ed1376)) (q (w 0x191c16a8c17080e 0x1dd41b14c978892 0x113464dc3051933 0x327620083a3076e) (w 0x327664e83530a59 0x1eb425a869d1246 0x1a1c64fc365004e 0x1eb41c5870b0afa)))) (q (q (q (w 0x14dc6094ca1804e 0xd9425a8c9f0d3e 0x17b42d686871827 0xdf438582bb1942) (w 0x325c26988ad0716 0x1eb412581310f6e 0x18f422487b3004e 0x328611f8290993f)) (q (w 0x18242f888fd093a 0x14fc2e58bdf0a5e 0x134c45687c315d2 0x92c6348c97193e) (w 0x1eb431e84490f6e 0x19dc185424b804e 0x16c3854ae992c2 0x3343d4813f02de))) (q (q (w 0x17c455c8753057e 0xaec2d6827b025a 0x1f0c62185f90bfe 0x4b60ad81130f6e) (w 0x16542cd823109b9 0x325e2e582ba8463 0x77c10880d913bd 0x275c3d487a50af6)) (q (w 0x13b427f82690f7a 0x16d42f685f11572 0xfe42fc80a30b5a 0x2ba415e832d0656) (w 0xc1401d872f06b6 0x113c207840d0826 0x1bc430d895d089a 0x1a8c34f89511246)))))))) (q (q (q (q (q (q (q (w 0x1dcc3d587b50d3a 0x1ea2051c3a90f5a 0x1ef429c857b0532 0xd3214cc4ff0a12) (w 0x199c14c86610a72 0x2ff40c386b10cd6 0x248c30d86d50dea 0x1eac3da86930d22)) (q (w 0x12c42078bf709ce 0x11341828c748533 0xea43d684b50532 0x104c1a340a38146) (w 0x198c2d98ba2868f 0x19840c3857106ea 0xc2c33d86730cea 0x1134227832b0076))) (q (q (w 0x30921a6c7ab0f6a 0x17e42d685f104aa 0x2ef229cc5710af2 0x1ef433084ed0cd6) (w 0x44638466389ce 0x14e425783f307ea 0x253c36a86f50cc6 0x1a5c34889230cb6)) (q (w 0x1eac3da80a3069a 0x139c28f83a9004e 0xb2c1948c8c8147 0x2d541ad8ae90ea6) (w 0x10341a6c3050076 0x1bc4226844f081e 0x1eac3da87b71246 0x113a257c51f0f5a)))) (q (q (q (w 0x1ed43db844d069a 0xd3628f87ad0f56 0xafc63085470c11 0xaec2e585f10a73) (w 0x2e7c63a850f061e 0x1b545fe84cb1666 0x103c206834d0d22 0x1eb43db84b50962)) (q (w 0xd361d484af0d3a 0x1eb422683050cdd 0x1ac40c382308ce7 0x8c615686670db6) (w 0xaf4156cc7306c1 0x8c420684b307e6 0x19cc348894f0daa 0xdc41ba83790e16))) (q (q (w 0x1ef4257869d069a 0x1ed405187c312e2 0x177401387ad0f56 0x28e273851f0752) (w 0xfcc1fa80110001 0x16c09f40018076 0x1ea44c780cd02fa 0x17c455c826913ae)) (q (w 0x17e42ff85ad04f6 0xca419682bb0742 0x10342098ae90e5e 0xec2b68001081e) (w 0x113422786630226 0x254449189c312ba 0x1ed43db869d0d3e 0xea43d987730f56))))) (q (q (q (q (w 0x16621a6c7c309ce 0x84430b86e90b6a 0x1ed415f87a903be 0x2245d742bf8ee6) (w 0xfa4085811101a6 0x13fc2bd40898be2 0x1acc04482bf15ba 0x132c0c383a11666)) (q (w 0x186c3318bfd0ada 0x1bd437e89511386 0xca419682bb025a 0x1cbc182803b15d2) (w 0x103c209844d089e 0x12d4258829902b6 0x1f0c621834d17ee 0x1ecc3d587b50f6e))) (q (q (w 0x139c3df83a90f5a 0x2efc5cf408986ca 0x322415d850f0bda 0x10343a982310652) (w 0x113c0008b55081e 0x254449189c3089a 0x1dcc3d587b50f6e 0x139c28f83a90bba)) (q (w 0x31cc1b1412d8bee 0xca464482bb0596 0xec5aa8ae90ea6 0x1edc226844f060a) (w 0x147c3d687ab0f6a 0xaec64480688533 0xca42658b9f05f2 0x1a4436a823117fa)))) (q (q (q (w 0x12c4207840d0532 0x17dc096869d096a 0x139c05183650112 0x17743d587b50f6e) (w 0x92c3d787bf0752 0x147c3d9863d004e 0x22610a858880d3 0x17c412a824d0f49)) (q (w 0x13c451385ad0b22 0x191436a86f517fa 0x113434b86911246 0x1f0c6158afd060a) (w 0xea401387ad0f6e 0x1ebc3dc88ad0f7e 0x4b618e81da8147 0x14bc296858903ca))) (q (q (w 0x9c3d680a30a7e 0x1e9a051c8ad09a6 0x2ba419685ff04e2 0x1ed427782c30b36) (w 0xaec1e8851f0f56 0x1edc3d6838306fa 0xcb458a42718076 0x9c41f9840f15d2)) (q (w 0x2574226844f0076 0x1a7c4a889231386 0xea43d587b50d3a 0xdf415d83d10a3e) (w 0xee3db87ad0706 0x248c3e18b610899 0x1a1c25a869d0076 0x28c1b2838b0e16)))))) (q (q (q (q (q (w 0x1a43dc84d3115a 0x92c3d787bf0752 0x1ecc31e80270f5a 0x157c5cf87b88077) (w 0xec3dd81a51902 0x55c1b1403b8c7a 0x9c3d6831900d3 0x28c0d28c928147)) (q (w 0x1eb43d782d5080e 0x2f7c501424b804e 0x2352138c7b712ae 0x29e414cc3e507b6) (w 0xb2c1388c7d0bda 0xafe18c87b706b6 0x1e52161c4131775 0x2574354865b191e))) (q (q (w 0x13cc1b1434d8d3e 0x26ec53a85ed192a 0x2dc415a83db0776 0xe8624588d51406) (w 0xafc3db87c3069a 0x1eb4125831907da 0xec3d887b3004e 0x6c61f434d8c7a)) (q (w 0x2afc28783630be6 0xe8425a448b8596 0xd942458271069a 0x1eb43db8319057e) (w 0x1ec412583ed004e 0x92e3d9863d0076 0x325215fcc81173d 0xd7c501845d0776)))) (q (q (q (w 0xe865e582ba869b 0xe84245c2b518fd 0x2e7c287850912ae 0x69415f44af834a) (w 0xd7a125c63d0496 0xf945ec42238446 0x26e46218b0d0576 0x17b215fc33d0f6e)) (q (w 0x255c2bdc60105f2 0x7ac11182bf17d6 0x1edc18c852d0a6a 0x9c3d687af18d2) (w 0x180453c42bf8f62 0xac41798a030bda 0xc642968afd06b6 0xa64586459189a6))) (q (q (w 0xcf462189b90576 0x2fac2bd82708b6b 0x14d40f585910b6a 0x134c3db83190a5a) (w 0x255c5d482ba84e3 0xfb413887988af7 0x92c3dc84d3057e 0x9c3d6803b0f62)) (q (w 0x2eb41b0403b8c7a 0x92e16a893311b2 0x2e2a138c31918f5 0x273c23142bf931e) (w 0x16d600c8b688b23 0x248c22683a30812 0x1cbc5a384b30d3a 0xc14187831d1182))))) (q (q (q (q (w 0x1edc16a893306c2 0x186e20580270f5a 0xfd41f98011058d 0x1134348894f0c7b) (w 0x18d4336866f060a 0x15d438585df0b62 0x12c41bc837506e2 0xea4378869d0dc6)) (q (w 0x102c30d87af06e3 0x1f043d987ab0f6a 0x1efc01387ad0076 0x2cc203466389ce) (w 0x92e32382d50496 0x92c3d789ad06e1 0x1ecc3d587b50cc6 0x9c3d6803b0f82))) (q (q (w 0x17e21b8c4e70f7e 0x15be2d785df0ade 0x198e15d854517c5 0x1bdc204852900d1) (w 0x19ce1eb87b705aa 0x1ebc155c3a90555 0x1f0c3318a9f0ce6 0x248c4ae88b70ade)) (q (w 0x1a7434f86a112a2 0x102c17b88a70962 0x1f043b987ab0f6e 0x1efc01387ad0a3e) (w 0x19ce1b284e70f7a 0xc142948b1f15c9 0xedc2658c9506c6 0x305c37b89bb07b2)))) (q (q (q (w 0x191c16a8c190746 0x1ec43df87c10f6e 0x26b41d489428ceb 0xd9433986750f5e) (w 0x1dcc3d584e706e2 0xec3d980270f5a 0x1ef43df87b10a3e 0x19ce341840686e3)) (q (w 0xe921b8c3711159 0x1afc5e083a58b5e 0x257445b856b0d6a 0xaec34f86a107c2) (w 0xbdc453837d0962 0x1edc205861b06ca 0x15b428f80270f5a 0xcb429e467589ce))) (q (q (w 0x2b9436a86fb0bf2 0x1afc33581870b2a 0x1f0c2d7856b0cc2 0xe8c1ec83db1426) (w 0xb5433a8647182e 0x9c3d6851f09ce 0xcb62b687bf0f62 0x1a8233acb6f1459)) (q (w 0x12cc052c69f014a 0x23043978b470cf7 0x16bc20587b718de 0x1b1453046938f7e) (w 0x1edc34987c30a7e 0x12e43d246938f82 0x284c5a387c30b5e 0xaec46083e10e5e))))))) (q (q (q (q (q (q (w 0xd9417b88a706fa 0x1eb43e087b70d26 0x305a25cc7bf004e 0xd7a349c2b10592) (w 0xc7429a86a3808a 0x150415d8c830db7 0x1eb43db88d914c2 0x1bf625c84d3004e)) (q (w 0x32724a1c5af1825 0x248c4a187c30a7e 0xaec34384b50d3a 0xd941c5837d0e16) (w 0x134c25c86930dfa 0x1eb43e087b7065a 0xcb63df87b1004e 0x2b1a25cc6e30ce9))) (q (q (w 0x16bc25c89511386 0x19ac07d46758752 0x19d425c86611386 0x3ee1d4856d0b5e) (w 0x1bc448286e317f1 0xc142738c4c8cc3 0x248c571844d0002 0x1c2c34e868712a2)) (q (w 0x19841b2838b0962 0xea407d87c30a7e 0xdc419687af135a 0x1ecc3b987ab0f62) (w 0x147c3df803b0f82 0x1b42000c0270f5a 0x1bdc1d1869d0996 0xbdc4538bdd0962)))) (q (q (q (w 0x22b416a893306ca 0x9c3d687b70816 0x3ee3e087bf0b5e 0x1eb416a80a3080d) (w 0x3ec456832d804e 0x3ee01387ad0632 0x229c46a83d70cc5 0x255c5f5437185ee)) (q (w 0x24cc1ad84d30592 0x28c47b46618632 0x134c5f589570592 0x1f0c3308371065a) (w 0x1eb418c87b701f6 0xf7c63c40a3804e 0xdc6165835a81f7 0x15ba330cc870f5d))) (q (q (w 0x1a7c350895d116e 0x1efc33083650962 0x3254473456f8f7a 0xe8c05b89bb07e6) (w 0x255c46a84630cc6 0xaa335c3190f6e 0x1fc311826504c6 0x1ea410586710542)) (q (w 0x311c1fa8011058e 0x1c2c0338687190a 0xb8c165838506c6 0x196c31289510cd6) (w 0xd9425886a90d3a 0x1ebc3de84e70cc2 0xc644d6856f0f86 0xec3e080270f5a))))) (q (q (q (q (w 0x1ecc05188ad0f66 0x22f2015c0010076 0xcb41be80fb1182 0x1eb418c87b71266) (w 0xc641114067804e 0xe2c46b84b480ff 0x1bfc48b807f06ca 0x14fc3e185af0bf2)) (q (w 0x14b429a85370a86 0x1f043d9806709a6 0x418c87bf0076 0x19e01580270f5a) (w 0xe943e189571425 0x22dc2b586b50d7e 0x1a7c350829912ba 0xdf41c184b10576))) (q (q (w 0x1edc273866106ca 0x1eb418c851f0f7e 0x1bea03fc56d004e 0x1f0c2d785f9178e) (w 0x134c29685370a7e 0xac03389ad00fe 0x1f043d980010632 0x9c3d687bf0076)) (q (w 0x1eb430d824a8003 0x32544dd402b804e 0xb543238c17076e 0x101c071872e80cf) (w 0xa8203fc40b0836 0x2f0a051c5e50aee 0x23644ca420b861e 0xf043ba42238db6)))) (q (q (q (w 0x2dc5d8426391aa 0xc6446a8463065b 0xfcc3ba88e6874b 0x235423183a3016e) (w 0x6c0d8456b8632 0x70c30dc3610adf 0x24ac16a84fd0c47 0x1eb40008625834a)) (q (w 0x22dc5f9466b804e 0x12c435486a10c8a 0xd943df87c10f66 0x40d2866b0076) (w 0x1fc00181b08cd7 0x70c16a861a8ce3 0x70c338866a8c37 0x1ecc16a892b09fa))) (q (q (w 0x40d2803b0f82 0x18d2335c0270f5a 0x177c19385b10652 0xb1c27f80470cda) (w 0xb9400884f506c2 0x253c1f983f5057a 0x139c182844d0d22 0x31d41d486f10dc6)) (q (w 0x1bc434e84b30962 0x9c3d687ab0f6a 0x15ba008c7b10752 0x13d41b182c78386) (w 0x113415e830509fa 0x1a744a8892307e6 0xea400883650962 0x4601387ad0f62)))))) (q (q (q (q (q (w 0x1efc0d287af0cc2 0x13f431184f485cb 0x188e01387ad0b63 0x16bc27f80510bbd) (w 0x1182028c7c316f6 0xeec0288957024a 0xb6416589950576 0xc3418d86cd0c46)) (q (w 0x9c3d687b705ca 0x1efc0d287af0022 0x2c7c4ab87c280a3 0x13fc2be85df0b5e) (w 0x16bc2fe42e58f6e 0x273c3e1898f0c47 0x1172330c7b712ae 0xe8c3d4866106a6))) (q (q (w 0xb9427a82bd07e6 0x257445b86cd0706 0x1a7434f86a112a2 0x4402883650962) (w 0x1ecc33587af135a 0x40d2803b0f82 0x4601387ad0f7e 0x12ca01dc2f90ded)) (q (w 0xe8c2044051918a 0xc14023844d0d06 0xc6c46086728cc3 0x1cbc3db835b061a) (w 0x18d4336466b968e 0x400887908c6b 0x4615884a28003 0x83610682110c2d)))) (q (q (q (w 0x166a108c3a90de1 0x92460645278a4e 0x61611681848cdb 0x5c28782cb117d) (w 0xc643d8844d0746 0x22b4116c03f060a 0x248c00080270f5a 0xb2400b46718d3a)) (q (w 0x5c1de82ba8ce7 0xb6416589950d07 0x1a0c64a46b58f6e 0x1ad445f83610a1e) (w 0x133c01f86db061e 0xde438588ad0f6e 0x19c425883650f7a 0x9c3d680010f66))) (q (q (w 0x92c216872e86f3 0xde43664671968e 0xc3c5e943798f82 0x314428382490576) (w 0x16e2341c4cf0f6e 0x2f6c12489b5155e 0xfcc15e88bf0a1e 0x2b041d186830f5e)) (q (w 0x254445685bf099e 0x1b4601387ad0d3a 0x31dc2f88ab90a71 0x12c45a383650e5e) (w 0x1eb43db86d10966 0x237229cc5bf004e 0x191c56f841f02ae 0xaea368c2d50f6e))))) (q (q (q (q (w 0xdfc1c2842d170a 0x2d1c338870b0e5e 0x295a338c7b70d0e 0x14e436646fd866a) (w 0x43d987c106f2 0x22fc01d802a86f3 0x1eb416a87b7099e 0xde42ee86cd004e)) (q (w 0x1b32015c7b30002 0xac3d883bf06a2 0xae1bc85dd0002 0xee2fc85ad1369) (w 0x12c437b85710562 0xc7434f86f50d6a 0xfc4bc8923061e 0x1ef43db81b3099e))) (q (q (w 0x1f0c22480270f5a 0xc6401f45398d9a 0x1bfe3d886cd0ae3 0x9c3d6802b0a72) (w 0x1ecc00083790bba 0x1f414b84a68057 0x2cac23282af0562 0xefc18c801711aa)) (q (w 0xa5e1e28c9480fb 0x88a015c02b1159 0x1bdc1e182f905fa 0x1edc2678367117e) (w 0x1774366822385aa 0x9c3d6800106f2 0xac45b583f286cf 0x14e62d189b50746)))) (q (q (q (w 0x13fc45f82cb0cd9 0x22dc29c85ad0bbe 0x1a7435089511246 0x1ebc01387ad0f6e) (w 0x14e626784490bba 0x1ad4124830f0a59 0xd9436d85b10596 0x1eb426785390962)) (q (w 0xd6a29cc6cd004e 0x30c416588bf05f2 0x19b626783191882 0x11823b9cb970bc9) (w 0x19b436648c5816a 0xd9c29c87b111cf 0xde43d980270f5a 0xae45680010056))) (q (q (w 0x1a74491822d0d99 0x8b601387ad0f82 0x92c1b286710969 0xde612a824c86cf) (w 0x7c00a87a5021a 0x1a5c4ca821d0c8a 0x30341ee83bd1612 0x69c00b82490576)) (q (w 0x1ad445f84fd0a1e 0x15c4187831d0f62 0x1cbc36684cf007e 0x8b41b387af0826) (w 0x102c01387ad0f6e 0xc741af403f8f82 0x8b664a8995021b 0x10021b3c5c10b45))))))))) (q (q (q (q (q (q (q (q (w 0xb3411645398ce6 0x15c664a838506c2 0x22b2338c0db0211 0xac00087b3007e) (w 0x26d41ec85b8807f 0x1a0c3368ac10492 0x22b42df850f099e 0x16fc2f680270f5a)) (q (w 0xac2058001007e 0x10aa01fc6cd0f82 0x26b420d872f05aa 0x9c3d6840b0bba) (w 0x19ce18788b28cdb 0x1edc2b88c950576 0xfc33688ac9167 0x1612015c7b30056))) (q (q (w 0x1424499803f866e 0xfec1ad466d86fa 0x1e644a1c30f002e 0x10a41be866d0f72) (w 0x9c3d687b7179a 0x95452084fa92e3 0x17041fb85ef057a 0x1ebc397843f01aa)) (q (w 0x1c2c1c58b7a93bf 0x1cbc21f816b056a 0xf5c00b4a278f66 0x82c16582bb145b) (w 0x29063db84cf117e 0x1aa432289df0f49 0x16124efc69d12a2 0x10cc15d837d0456)))) (q (q (q (w 0x12cc34f895d13be 0x25c401387ad0f6e 0xac00085090f66 0x1ea419b8a588457) (w 0x10cc1c582bb0b0a 0x8ac3438a270e16 0x1eb43db8a4118b6 0x43e18971004e)) (q (w 0x8ae01585090f66 0xea4efc0db0e5d 0x161418c85290a6e 0xac41c1851318ca) (w 0x289e187835a8077 0xfcc15d82bd06fa 0xec00b83a307ae 0x1a7434f895112ba))) (q (q (w 0x319201dc7af0f6e 0xd1c1b2872f0d4e 0x1ebc3db803b0962 0x25c401387ad0f32) (w 0xdf4500403b8f72 0x1ecc115803a8d4f 0xee3e1802b0002 0x13b4323859d1255)) (q (w 0x144c5bd422b8a12 0x1b824b8c2bb0706 0xaec299837d11b2 0xf0c1da87b70492) (w 0xe0c52d46e18a72 0x113418286e11403 0x1a1c259869d1246 0xed41e188b30e16))))) (q (q (q (q (w 0x1f429c87b10746 0xf0c20248b38f66 0x1ee4459879894b3 0x1eb401580010456) (w 0x2f42459c03b004e 0xabc5624a5b8a12 0x17cc2e18a86958b 0x2d2c2594a878bda)) (q (w 0x1bc415e869d06c2 0x1ea43d782c507e6 0x5c61883a30f62 0x296c5628a870a26) (w 0x1e5632d8794858b 0xaec35486870b82 0xdf41c184b10e16 0x1edc16283650716))) (q (q (w 0x317a162c0270f5a 0x162c5bd85c3038a 0x142427685f30b0a 0xb14563c7bb0ea2) (w 0x2de43a84ae58f86 0x1eec572837d12e2 0x1edc01d88b3058a 0x43d980270f5a)) (q (w 0x1b8201dc7c30056 0x2a1c4ca8513063a 0x1a9c29c83c311b2 0xb163db8539076a) (w 0xb143dd822b0ea1 0x9c3d687c10816 0x196c589829a8457 0x17c43d4869704aa)))) (q (q (q (w 0x17041828201089a 0x2bf41d185890f62 0x5c1248c310576 0x296c5628a870a26) (w 0x2b1c01387ad0f6e 0x1f04205822b0f86 0x12d43ca86a88457 0x1c2c15d86870b82)) (q (w 0xd941c5837d0706 0x1f0c01d840b0456 0x1eb400087b30f6e 0xee01587c1004e) (w 0x2d1c2c488ed0c11 0x2f34397837d0a96 0x8ae20587b7085a 0x14fc3628a9f0575))) (q (q (w 0x1ea445a86a88f2b 0x1cbc12a8b47068e 0x269c21d85ef0402 0x7142c543478a26) (w 0x275c28485ef0877 0x168c2a6823b09a2 0xf5c54f860b0b4e 0x2fa43ca82bb07be)) (q (w 0x22ce2df840b0f6e 0x196c2f782551705 0x1aa4343857d04f6 0x12c438585b90c16) (w 0x22cc1b2838b114e 0x102c11587af068e 0x9c3d685bf0f6e 0x1eb41628c808457)))))) (q (q (q (q (q (w 0xd1e2df85ed004e 0x22ce50983d9002d 0x13441938c330b45 0x2bf415d8a471166) (w 0x22d62df87b717d2 0x16e445984d1155d 0x1edc1be8b0d0576 0x16fc2f6851309da)) (q (w 0x13b41a388b491db 0x23b42df85ed0a26 0xd1e01387ad0456 0x22d62c481ed0c11) (w 0xaec11c854b13ae 0xb1426885070b4a 0x13b455c85f10f6e 0x23b42df85ed0a26))) (q (q (w 0x275c2a688b4858b 0x1ebc209872f04d2 0x2ae44768347058a 0xec2df822b0be2) (w 0xac00087b30f82 0x13f201dc0270f5a 0x24ca115c9950036 0x1dd2162c2d51792)) (q (w 0xc440718adf0786 0x1edc16a893311ba 0x111c3dd8751056a 0x415782b51286) (w 0xec2ee80270f5a 0x2eac60687b081c7 0x2b7a1a3c07d1846 0xd1c16283bf0b6a)))) (q (q (q (w 0xb544998361008e 0xaec1da8016868f 0x19841ad45b58f6e 0x16d415882f111ba) (w 0x1e643db807d0f62 0x1a7449183470f72 0x23043978b470966 0x43d987b701c6)) (q (w 0x102c01387ad0056 0x9843b9825080fb 0xb5456f80d30f4a 0xd1e48787a481c7) (w 0x134410e8adf01a6 0xf8432285a30b4e 0x16d4354872f076a 0xe0c25888c10576))) (q (q (w 0x1edc03e836506fa 0x1eb401580010f66 0x1f6205803b004e 0x198615782b50879) (w 0x9c3d6844916e5 0x118405a8acc8ee7 0xd443b987b11312 0xf7c1eb85a30b4e)) (q (w 0x177401387ad07c2 0x1dcc475843c8ee7 0x1ebc01580010f6e 0xec2ee807d0cc2) (w 0x1ecc259869d12a2 0x14a42c247738816 0x5c15882fd165e 0xc643d886f10746))))) (q (q (q (q (w 0x102c01387ad0f6e 0x1dcc3dc8c650f32 0x43d984b30d3a 0x102c01387ad0056) (w 0xec2ee807d0f5e 0xf5c17e843c8ee7 0x32521a8c3511482 0x13cc1b08b6d118a)) (q (w 0xf7c1eb85a70b46 0x316c21e48b587c2 0x2dec343870b116a 0xd4633087b306a2) (w 0xab245aca2d0879 0xf5c38448c585e2 0x231421e88b507c2 0x9c3d6877306a2))) (q (q (w 0x177401580010f66 0x9ca03ec07d0076 0xd4614085ff0a46 0x1ecc20586a500f9) (w 0xec01387ad0056 0xed4353407d8f86 0x10f63db86470496 0x148e15782c916d9)) (q (w 0x1a96370830f0b69 0x23641b08bad06b5 0xf0c35283830592 0x10f43dc87990a72) (w 0x146a29cc0270f5a 0x8ac1b0451b866e 0x1b6c15d86b5077a 0x5c3db84cf0416)))) (q (q (q (w 0x9243db822b94c2 0x113415e8c9a8d4b 0x1ec44a8892307e6 0xaec618869d077a) (w 0x1a941b2837d0962 0x1eb43db80170746 0x17744d687af004e 0x1e9c1a887a88d4b)) (q (w 0x2942d685a7043a 0x1a7c4ae86a90c3e 0x1b8625987c30f76 0x1aa432d8b230f85) (w 0x297c4b547098966 0xe8c37887b10772 0x12cc34e89510dc2 0x1b8601387ad0f6e))) (q (q (w 0x2dea30cc619151d 0x168c279803f807e 0xd7c58986190b5a 0x18663e187a91696) (w 0x2c4c27f8a2f0535 0x1b8c3d489fd0bca 0xfcc34589510cb6 0x2bb415e86190746)) (q (w 0x1eb437086870e16 0x17744d687af004e 0x298230cc7c30d4a 0x186457e851b8a36) (w 0x177401387ad0f6e 0x2bc42fe46198d4a 0x1ea43d3828106a2 0x11342908b1486a3))))))) (q (q (q (q (q (q (w 0x248c1d183b90f62 0x12c434f895d0d3a 0x2574354861f06a2 0xdf415d84b10d3e) (w 0xd943db80270f5a 0x1f0c35287bb0c32 0x1c221a8c5dd135a 0x148629c85dd135a)) (q (w 0x85c4eb80c50ce1 0xbcc5f688f90a86 0x1edc2b88005055a 0x16ec0ad83830562) (w 0x1c2c5a3872f0062 0xa5c5b640c58d0e 0x13441798b2f06c2 0xc42dd80c516f6))) (q (q (w 0x1a1c5a3870b0e5e 0xe0c15882af0f6e 0x1f429c83510a42 0x1eb401580010f66) (w 0x1f601d85dd004e 0x3160138b9b0f59 0x152c26885070575 0xb545308249052f)) (q (w 0x9c3d687b7018a 0xd1c39740c58bba 0x191c56f88c101a6 0x19142d384d1043a) (w 0x1aa42e283b50a0e 0xdf425a82bb0b6a 0x1eb43db80c506ca 0x14fc11540c5804e)))) (q (q (q (w 0x1b3c5f4422b8f6e 0xd1e2ee89ad0a96 0x11842d380b50ee9 0xd845b683b912ae) (w 0xd463db82bb0b8a 0x1d4c290c49d0c15 0x1e9c14f862f04f6 0x1344279858b0402)) (q (w 0xaf41f983a30b46 0xd1c15d85c506a2 0x1eb43db87a90456 0x1aa432d87af004e) (w 0x1a8445b869d12a2 0x177406289ad0966 0x69c47887a4868f 0x8745b3857d09f6))) (q (q (w 0x1eb41c5870b0b4e 0xd463d485c5004e 0xf6429ccb410c15 0x191432d87a906a2) (w 0x12cc35088b70d52 0x17142ee80c5135a 0x1eb41a3837d0576 0x14e21a8c7b7004e)) (q (w 0x1ea425986a90cb6 0x1d4c08a86988a73 0x14e44ab849d0f62 0xe8c2d3821d0f4e) (w 0xd443d482bd07e6 0xaec2e288b30f22 0x187c4a8834706fa 0x26b425986a90d3a))))) (q (q (q (q (w 0x17743db80c50f5e 0x1022062c0270f5a 0xd8464a83c301ba 0xb5414b8a60868f) (w 0xe2c11587b7068e 0xd1e1c58aec852f 0x162453085c70cf1 0x1edc2a58be90b0a)) (q (w 0x14821a8c9ad0716 0xec44eb87530476 0x16142c5854d042e 0x17142d385a309e6) (w 0xd7c4bc8c068a43 0xfcc64a87b10d0a 0x14e61d183bd0772 0x14e42d1852109a1))) (q (q (w 0xaf41a882bb0b8a 0xa5c3d789ad068e 0x1cbc385838b0456 0x1edc0628b470d0e) (w 0x31601387ad0bba 0x2aec3ca83bf16d9 0xb241b08157080e 0x3141c182af0f6e)) (q (w 0x23a115c0270f5a 0x169a047c7a913fa 0x275c4ca85c7044a 0x13ec2a6899f0036) (w 0x1d4414bc50b0b0a 0xe0c1b0835b008e 0x2e743dd80270f5a 0xabc1b0808f16da)))) (q (q (q (w 0x17744d680c50706 0x23e01387ad0456 0xb3447c8201174d 0x1ea404782cb05e6) (w 0x26b425986a90cb6 0xac42ee87b70456 0x23e01387ad018a 0x1e62115c3830559)) (q (w 0x1ee411582f3120a 0x1cbc38580310b76 0x23c5a388c50d0e 0xec03e80c50706) (w 0x1ecc01387ad0056 0xcd453b40018002 0x254449182aa8057 0x19f201dc4b30d3a))) (q (q (w 0x6cc456407d8656 0x98c1b1408f9246 0xc6435b82d7018b 0x1ec423e875308ce) (w 0x1eb43d9800108da 0x29d20d9c6cd004e 0x6434084d30a92 0x118c35b82d706c6)) (q (w 0x6cc3e1422b8632 0x325416c83628367 0x2dc09189bb132a 0x9c42318a0309a6) (w 0x48e1d288d50632 0x12dc34e89510ad5 0x119c1d283650f66 0x98e01387ad0002)))))) (q (q (q (q (q (w 0x12dc2ef82eb01d9 0x2b72076c69d0dc6 0xe0c4be42ad8a12 0xecc1e082bb0eea) (w 0xc3423087b70366 0x11f43a9811f08c6 0x1ec401387ad08ce 0x1ecc00087c308da)) (q (w 0x270c37485988367 0x11fc3e085af01da 0x6943d587b509ce 0x11841d186cd0ada) (w 0x119c08f84630632 0x1efc01387ad0f62 0x11dc23c847d0ea6 0x1ecc3e1800108da))) (q (q (w 0x118c18c87988657 0x11f43a9811f06a3 0x423687b108ce 0x11de01387ad0f66) (w 0xcac4d6847f0d99 0x6940d984770f72 0x119c08f84630632 0x11b43d8847d0ea6)) (q (w 0x1eb43d980010f86 0xf1409041b3804e 0x142c34784fa8657 0x265415d82d90706) (w 0x118418d830d0772 0x1e6223fc7b708c6 0xc64366452184c6 0x1eb4231847f0a73)))) (q (q (q (w 0x1d4c195811f004e 0x1f0c23687b108fa 0x15ae00084670f66 0x47c01383510f59) (w 0x1d4c0d9856b0f72 0x1f0c236847d0f62 0x6ce00084670f66 0x2b7c1a8c3d70799)) (q (w 0xd8402389950032 0x15ae16a89330496 0x3244368841f0799 0x23741eb80e28ae3) (w 0x22dc35486450f6e 0x16d616a87c10d42 0x2b7c34083d71179 0xc744ca80e7155a))) (q (q (w 0x15c43ba8363061e 0x1eb416a87b70ad6 0x2f8a2b5c1b3004e 0xaec17e892b0a52) (w 0x2f340728adf07ae 0x1edc499824b061e 0x1eb40d9800108ce 0xe8c5a94571804e)) (q (w 0x1efc64886d1083e 0x16d4460872e8b77 0xb541b1830f0f6e 0x101c05986468b6b) (w 0x26ec331461985aa 0x186417b85b500ea 0x270c2b585710b76 0x423387b70d3a))))) (q (q (q (q (w 0x6cc01387ad0f5e 0x2a9c1b28aee8ad7 0xb543de856b096e 0x1ecc01387ad0f5e) (w 0x6f427d456b8d9a 0x312428685870ae3 0x191a2dac53f0c1a 0xaec30783db07c2)) (q (w 0x3124312837d0afa 0x13f427a8c1d0386 0x1edc2b585b5034a 0x11bc3a981b308ce) (w 0xb543d980010f62 0x15ae3d780270f5a 0x16ee05b80af15bd 0x14ba312c41f1911))) (q (q (w 0x14fc62b852d025a 0x22b4317c799025b 0x1ec42b587b909a6 0x1eb400081b30f66) (w 0xc7403f456b804e 0x19c31283630f82 0xb541258c170b6a 0x22b2033c40b0f66)) (q (w 0x16d6269807f825a 0x1ec4237875300ce 0x1eb400084670f66 0x70c5f74067804e) (w 0xb5427e84f5080e 0x1eec0d287510816 0x1eb43d7856b00ce 0x3172033c1b3004e)))) (q (q (q (w 0x1b622b5c5110bd2 0x1ea42ca8aa1174a 0x18345af827b0b5a 0x15ac27a84cb0a52) (w 0x15ae23387b71822 0xc0c4eb81c109f5 0x24c15d85cd0a1e 0x1edc62b856b1912)) (q (w 0x24e237875308ce 0x70627a82fd0ded 0x25442d686e30bbd 0x13fc0e1863d18ba) (w 0x258427e84f50cca 0x198c5f182e30a52 0x119c3d587b50f6e 0x1efc1d4846908d6))) (q (q (w 0x177a312c7c109ce 0x196c372829f0aee 0x16543d486d90da6 0x14a43068b1f04f6) (w 0x189415886f70996 0x1ecc00084670f6e 0x1ec43df80670752 0x1f043de81b3004e)) (q (w 0x1eb41ad830f0126 0x1ec403383a9004e 0x1ecc00081b30f7e 0x15de59e84b68127) (w 0x322a312c3750a0a 0x1514587467198ae 0x19c63d983630ce2 0x19c4199856b1919)))))))) (q (q (q (q (w 0x1edc2ee823105c6 0x6cc2fb87ab0f6a 0x11bc3a9846908d6 0x1eb428f87b30002) (w 0x18f22b5c4e7004e 0x2ce2332c9610cca 0x254433285058a0a 0x4235846909ce)) (q (w 0x1ef43da87ab004e 0x1a744e1856b0f82 0x1efc3d880670752 0xd9425b86a1116e) (w 0x2d42049c7b30126 0x16b4305856b84f6 0x15d42bc82310bbe 0x1a8437184b706ea))) (q (q (w 0x253c4a8865b0da6 0xaf41f9868b0d0a 0x119c3d587b50126 0x4234846b0bee) (w 0x1efc03383a90f66 0x139c0d9851f0f62 0x1a2436b40938f7a 0x196c100856a8463)) (q (w 0x165428686d90b0e 0x132c30685ad1892 0x24c096853f1426 0x4237875308ce) (w 0x1efc03383a90f66 0x6cc01387ad0f62 0x6cc01387ad0b6a 0x24e3d887b30002)))) (q (q (q (w 0x12dc1b283690b15 0xb641f9894f0d42 0x142427a84f7057a 0x16d615a85bc86eb) (w 0x31742b5850d145d 0x196c07685ad0c16 0xaf41f9868b12a2 0x1eac3da85b516da)) (q (w 0xdd43e0856d08ce 0x11ac23484e70d9a 0xea404981a50002 0x6cc03387bf0f62) (w 0x16f601387ad0f66 0xfcc33282e71671 0x1a743508951116e 0x1eac3da8365096e))) (q (q (w 0x1eb41ba87c109ce 0x17442a689d685cf 0x312462e82bb0c1a 0x119c3db850d0a16) (w 0x16f2338c46f0ea6 0x11ac01386cd05ce 0xea43d9800108d2 0x6943d887bf00ce)) (w 0x24c3dd87510126 0x127 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033139246),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,8265136760399987286172),(11,1094503916161794094),(19,647214),(21,1026942225236975816),(29,1282437145588709876344517400990511179273355296),(31,9298244509318241714379),(33,114363102093451),(40,1697910392007360544),(47,9334975834338937225364),(48,1139525068423553070),(51,8929233057844493140000),(52,113813011087511),(53,1715924790516842528),(62,262467771954377678683050688518),(63,5132031531063910234448806848192558),(68,1085497266528428177),(70,16443138194),(71,8377259163050306731468704973545518),(73,8929233057844627357728),(81,931027628072796158036596424736),(82,874058513190518806631391395928),(84,503637179181652529255754080857739783372866),(98,581898317464849825824876576814),(113,62480003920861463705525151409847517209),(118,4594118226838975922699558120440898972495134752),(125,1058466323519676623),(134,1058460275534053515),(144,990912328638898323),(145,343044839871538669279065427148984751988782),(150,5132046387855538933530392106065966),(152,8929206035155875668169),(194,282280554205729115229634494482),(195,194620672491619),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(210,16242262243),(216,11275657350),(217,138553497862176),(221,37783211944482009621430304),(224,74962256293719262833090758),(236,123708749971502),(237,11544125578),(238,15704883371),(261,1085496717980852429),(262,123616834470152191827386402),(264,1022601344229814078840305811543),(265,9664602161),(272,11289668611578937106450),(273,614091710584585833373368967214),(275,12081062034),(276,16241819827),(277,343044839871538668070102700535959031881774),(278,71032066680219524133863470),(280,3039575),(281,29319845722916825407619104),(282,931043344219167655751412547668),(292,1094505017351143470),(293,8523368657784785199150),(305,71032657030041188637720608),(312,623994928667413969166757707983),(331,344406135512994398099057254353777596645422),(332,1103511116020621519),(341,3858494444733548274697426573460796666391576610),(342,1121528813870399656),(351,5111553495195394759524461891141664),(353,12618009843415447429145),(354,70730683825120790760251596),(355,15637733519),(370,62478604439551780786302021435281571886),(374,124523196739434889154707464),(387,1121523315976626377),(389,12175328513094859710474),(402,8634067138824709456076),(405,1094495670428213395),(406,8080624278169260875822),(419,132505044304017),(422,4908887883897574577143220932845614),(424,1089990971155439762),(435,1121529913046376658),(436,11879637126),(440,1040445877025063113),(442,41377110001516596692746023654512017440),(444,1396217593001820198),(464,626472924366164552817562976456),(466,8670960626971994349614),(469,5050916748228279694518374927663136),(471,986362541938950177),(472,53329401225245),(504,1121528814205984976),(513,127008761258150),(533,118761685827737),(541,1085495067505270953),(542,73451135912682525975765038),(571,123153691762734),(573,517249969260297448407461202620828462153794),(575,4929222290609875102851078665945134),(580,986392234323968155),(581,8929215044004330725581),(598,1085496717980950733),(599,42041886285922983444512673184706379983),(604,1020135434764016145685138858072),(606,9298244509318174605513),(608,9335137998014946812064),(614,118211795427475),(616,15705358563),(617,16242229475),(618,136355885326525),(619,1067481768574460076),(620,13282160193960348811304),(622,13724936103172250435636),(630,1121530463808970968),(640,15200662114420902264888),(642,13872496541112807792686),(643,1139544311555875029),(652,1080992019110232232),(653,5111781311226121239412233716981960),(654,1117024664621220008),(656,67707926036242664536784928),(657,8634058129426297249993),(659,13651108587331591225387),(668,131956093870283),(670,940944446718682437742161002572),(676,1058470171004977307),(680,1080994218401956012),(681,623997044324487282064988283088),(682,1135039063399170220),(693,1441255787828985888),(695,11275657359),(696,1044962120431968425),(697,72846451646456524242059469),(699,36574286156395326617550880),(701,76473745632148873740386504),(712,8412701696994047139994),(713,53199119357155448965939336),(728,1040455772696862918),(730,9335169527061703000269),(732,1139547611231781084),(733,1040449725315375251),(745,1135043461982863572),(746,1135043461982863540),(747,1117027414004367540),(748,1135041812513849524),(749,1135043461982617780),(755,133605763907630),(776,132506990280785),(777,14942159955973048975366),(778,14315123789751604543522),(779,15089887040847405711394),(780,1040450275608486035),(781,8597223188074033963175),(782,1932097572630560800),(783,3547451),(784,37782916774058281973399612),(785,14020088512500852293692),(786,36574286196927723263828000),(787,3252501),(789,3547417),(791,5132046385134754394748314253484078),(792,14647165183078376472610),(793,14794739135668052885538),(794,12064621030353373036610),(795,120960977617053),(796,990912324880752787),(797,3186995),(798,846849518089030855946956030024),(799,1121530461929537689),(802,3547447),(803,1040450275608510671),(804,1400652473420890154),(807,309514329667067985549920043037),(808,1035908187906162790),(813,3547457),(814,3187043),(815,13097638698481107927106),(816,1117015867454570701),(817,626472622208501129054734942408),(818,465523227633248939804593254790408115388482),(819,14942313105852063088706),(820,15052993570294320398402),(821,542282724644578735368157118497),(822,9187564043225576104141),(823,114363102478481),(824,5132046387251260477653015732117550),(825,1058459725644046478),(826,4888370236064123175643592113455191),(827,3187019),(829,4888575735319791787859534280327200),(831,73450951463264434129682638),(832,1040450275608019079),(833,626472924476849522508379578414),(835,53329401225233),(836,3514711),(838,777500098112323837167787278395),(841,8929206035155875651785),(842,3514715),(845,1089951383434608754),(849,936862535503929483),(851,1085492868750647503),(853,1080944184179867760),(854,702641815480746012),(855,1116972981198831736),(858,601709892007925292405208727598),(860,1053922586415644778),(862,968356942811578414),(865,9335137998014275797193),(866,1139543212648243401),(867,8301989710103513186464),(868,623993417178057513059625566343),(869,1013428677374484683),(870,1966314),(873,3416435),(874,3449203),(877,1058470171206344843),(883,1121530462130823314),(885,62871706699349633019265160),(888,1022601344229710495498919141458),(889,11585118278274758623261),(891,74962256293719262832951494),(892,70126220951341723301773511),(894,1026942225639629000),(895,76171292834332378902773806),(897,12416606354),(918,684627416971264024),(936,15435915310),(954,113809252540462),(956,80273610948662),(958,80273610948666),(960,118207634554944),(961,927821796849270862),(962,963869287847886934),(963,981864992377716826),(965,1008886590141939808),(966,7822338331537795268742),(970,9335137998015148269772),(972,15704317998),(973,8412526043962317013138),(975,1414193508000178202),(977,1134987379708313724),(1105,1094495120471548102),(1106,15436726385),(1107,125359158403281),(1108,113813010628689),(1109,113813011112078),(1110,1966310),(1111,9150621011629736509529),(1112,8707921672962785788108),(1115,3449209),(1116,3088705),(1117,36574286156377732283760672),(1119,1094503917638443206),(1120,1026940026482163865),(1121,1544788004676763680),(1123,1697910391738859552),(1124,36574286124865180886564896),(1125,3088695),(1126,1715937986266988600),(1127,3383611),(1128,42041764588988573801733925317814976558),(1129,995409880751382670),(1130,1058466873409683663),(1131,79171347136545),(1132,972895730972352647),(1133,53498546600672791179526176),(1134,8412692695292820635790),(1135,1026937277300465809),(1136,8412670174545636294795),(1137,1544801200426909752),(1138,8855419025868775497821),(1139,76473524289236037002715182),(1140,8855139778499468304443),(1143,16108011627),(1144,11437526296992653131814),(1145,11806479192865622130736),(1146,8560329705974331457736),(1147,118211527385238),(1149,1117027414004408500),(1150,139104596893867),(1151,2629947),(1152,1445688469694595114),(1153,995363693812990016),(1154,1139543212648366288),(1155,68916704768359992030445718),(1156,8412728728488691105946),(1157,1139547611231568050),(1158,1013424278857842841),(1160,1085491219751624864),(1161,963850593868234838),(1162,3121523),(1163,3514721),(1164,2892097),(1165,1445708812874547232),(1166,1085491219751575712),(1167,3121473),(1168,309521584070549411513952895005),(1169,3383643),(1170,2892123),(1171,2842939),(1172,1062978719844114637),(1173,1044962122311327951),(1174,80273610948672),(1175,8412728729038447321295),(1176,9335079445721628926112),(1177,1040449725382910154),(1178,9335079445721024561305),(1179,1139536065151606984),(1180,1139531116141191322),(1181,16980418716),(1182,1026944424327389391),(1183,120406926213166),(1184,3383607),(1186,2629943),(1187,1445686270402805782),(1188,1414228693312036890),(1189,2810167),(1190,16980418780),(1191,3449175),(1192,3383639),(1193,3088727),(1194,136353803845689),(1195,1139536064883155144),(1196,1117015867252219958),(1197,1044962121573015718),(1198,3416445),(1199,136354475016249),(1200,14315123807345938333762),(1201,16980418748),(1202,1139547611231617208),(1203,1589806406616612896),(1204,80273946034240),(1206,8486475169637500305608),(1207,1139547611231699122),(1208,623997044324487280414646984908),(1209,1094504467595583658),(1210,9150283194377475915866),(1211,9335137994166656278737),(1212,3416411),(1213,2842967),(1215,9298172437973059895374),(1216,1139547611231748312),(1217,9187528005075795230806),(1218,12013871250),(1219,11806208973589243494429),(1220,990912328639307915),(1221,1134992872366907451),(1222,1089956879381569597),(1223,1134992872366907438),(1224,13824950319),(1225,1687616),(1226,80273610948654),(1227,16309330130),(1228,8855450584058294812829),(1229,118761685950611),(1230,856722517417220641657786425390),(1231,132505111175335),(1232,74962293209726508034556072),(1233,16108044391),(1234,16711983288),(1235,132505715417264),(1236,72543814295617704243101838),(1237,4563940815297672230835734140272669),(1238,1117010361842343982),(1239,128657893621807),(1240,15705309280),(1241,9298167939323382202461),(1242,9003105606939157643476),(1243,129206173802669),(1244,1135039063399211180),(1246,1040445877024571527),(1247,11806208971939372072977),(1248,3039547),(1249,3383667),(1250,3039553),(1251,1414224295265525810),(1252,16644513965),(1253,101716705247376),(1254,37783211921949166198521888),(1255,1026942225773822109),(1256,2842935),(1257,3039543),(1258,1139543212648317098),(1259,98967590600750),(1260,1135037413930401964),(1261,3121463),(1262,1855518784631537696),(1263,83022993276952),(1264,13872496542212319518776),(1265,3121467),(1266,977373487780929670),(1267,1117021357562339383),(1268,8486466158039661658246),(1269,127008090284167),(1270,936862532081139847),(1271,13651153631026661179442),(1272,8265127718561686536288),(1273,9298167940976341516444),(1274,1116976274834137143),(1275,1418669620776599584),(1276,1445688469694529562),(1277,136347495784491),(1279,1085489020191482032),(1280,1085485721589465289),(1281,8929215044004330766538),(1282,129207784136843),(1283,1058466322848465038),(1284,129207784038539),(1285,11806461178466844147744),(1286,139104060407925),(1287,849303339624973870246088081440),(1288,1418664672638681126),(1289,1139544862318485724),(1290,13651108582383788974135),(1291,9335079442422691348680),(1292,11806461178466374254617),(1293,8929282601297611768013),(1294,139104060407989),(1295,11585073225236054728730),(1296,1103514963975757970),(1297,1085481323140268174),(1298,626472622171585122908373622984),(1299,1058460275534569670),(1300,1950091627960090666),(1301,1085497268072218825),(1304,1139545411738575036),(1305,8892357587952868163744),(1306,9298086821201158496334),(1307,1085491220020134095),(1308,103915862712458),(1309,1040455772025438313),(1310,131951059542065),(1311,1080943079768596527),(1313,1116927895785627673),(1314,1040445877025054862),(1315,69521130771167260804972683),(1316,972895730905194646),(1317,1094495120404332698),(1318,1040449725315760270),(1319,1013430326440575130),(1320,8412728729038447345864),(1321,702630265642000443),(1322,118211594215559),(1323,1026942225639637192),(1324,1094493471136465043),(1325,9187573055923731357912),(1326,120410617782426),(1328,74962293209726508034818248),(1329,76473450461721297466007696),(1330,1103507267595632840),(1331,1026944424662982860),(1332,968389382498336903),(1333,123709823778973),(1334,68916852369334729294020762),(1335,1121521666642092236),(1336,1026940026280837319),(1337,564568668145934015354218528918),(1338,76171182131347190535807180),(1340,76171514204269013838266580),(1341,1026944424931451080),(1342,132505111158918),(1343,13872496542762007986201),(1344,123709823844507),(1345,123709555343511),(1346,13651113095330674655303),(1347,616567590700050082620409249838),(1348,75264635363109006095352008),(1349,1013428677710078103),(1350,114363102445719),(1352,1085491219147604166),(1353,12617969311018801020953),(1354,8302007728900605739158),(1355,1085492869623087313),(1356,9298280542513307254996),(1357,123709555318944),(1358,123709823721632),(1359,139104060383445),(1361,977398780709625990),(1362,29319845722916825407553568),(1364,932353985255489675),(1365,1094495120471548054),(1366,8412683683694915035271),(1367,133605831188693),(1368,1094498968963555482),(1369,1058466322915647686),(1370,1013430326775750810),(1371,1139544861244612796),(1372,136905573990569),(1373,118211594494102),(1374,9149810266932672462870),(1375,127007620407462),(1376,1099011915513651410),(1377,1139544860908822701),(1378,8671005660219488985293),(1380,36574286084320138514333728),(1381,36574286084332234618626073),(1383,109412682498185),(1384,1121528813870252208),(1385,1544788004408262688),(1386,1026944424662892697),(1387,132505110650929),(1388,113647919311233919278841905),(1389,7626978365443625884709842525208608),(1390,127558852821160),(1391,1040449725517127830),(1392,12765709902292852490266),(1393,29319845736440270149648410),(1395,900821639964467334),(1397,1139539913509298381),(1398,114363102445713),(1401,1544765462205054998),(1402,64382089016960390979043464),(1403,130307229155533),(1404,581901340111485295569820836040),(1405,1950089428668399638),(1406,8486466158589753508040),(1407,41875712506517958923616920336751820846),(1408,118761685926041),(1409,8892357587952868188320),(1410,1139544862318100653),(1411,34760196396652087829258319),(1412,133605831123122),(1413,1445724207111176252),(1414,9187577559523492823249),(1416,1103507267192979656),(1419,1711502556964552764),(1420,940939013525403965817992208413),(1421,123709823844505),(1422,1013428677374058641),(1424,1058466873409683661),(1426,118761685926023),(1427,114363102478471),(1428,1139544861982810325),(1430,123709823778849),(1431,76171477315282266889027794),(1432,9335174030111171870889),(1433,1121523315976634537),(1434,1121520017039089872),(1435,123709823778905),(1437,1135041812513849533),(1439,9298240006267967611082),(1441,1697892797673570336),(1442,11806353092076122865689),(1443,53329401225241),(1444,123709823844509),(1446,1139544862318362829),(1447,9150648036531136757960),(1450,50030866309147),(1451,626471110239484295984830455961),(1452,1121523315238314134),(1453,1139544312227045589),(1454,3039579),(1457,123709354016928),(1458,132506990280809),(1462,8634058125577939419334),(1463,1693481561117065304),(1466,76473745663674071132086487),(1467,981902380739747991),(1468,9187573055923462799573),(1469,9298244509318241714380),(1470,12685041810),(1471,9335151511563212128460),(1472,134156726722611),(1474,8966158070098450620623),(1475,8523328116587884527662),(1476,1040449725315334227),(1478,262474119589653374185372729350),(1479,123708816728209),(1480,9187573047126564462797),(1481,36573843362462369216593952),(1482,596758433233301074223644999712),(1484,127000640020519),(1487,1121523866068074712),(1488,9187573055923462873301),(1493,8966203116541158547657),(1497,1085496718383489169),(1498,76171182140359338062610634),(1499,1139545411738632373),(1500,963833548283469870),(1506,9187564044325960188108),(1510,1121521666105204940),(1511,76473450479738995181469900),(1512,9187573052624995147992),(1513,1094504467595583690),(1514,2271899778577775247328590166507564),(1515,8966108532151884111918),(1519,76473745627640875865251886),(1520,40047780529303826022433128359635124306),(1521,9335169527061367455956),(1522,132506990542953),(1523,623996742166823858302160109778),(1525,9335110971469044867274),(1526,132506990485703),(1528,127558852821031),(1530,1121523315976511686),(1533,1139536064882999453),(1535,132506990485680),(1536,16643465262),(1537,9335115476166841434269),(1538,8560329705974532849870),(1540,1666456664415027250),(1541,11879669898),(1543,1139540462862213293),(1544,1121521666105114777),(1546,9335169527061367455961),(1547,8929206035155875692742),(1548,8929264583050610270409),(1549,1085494518957547718),(1551,623997044472097264001439473880),(1552,623997044361412295409798979800),(1555,9335174032305966874670),(1556,120960977551517),(1557,76171514204273961640591561),(1558,1058466873409224843),(1559,8892393620597372199057),(1562,97318256050320),(1563,1139539913106604205),(1564,1139540462862180509),(1565,11806479192865622130720),(1566,11806479192865622065184),(1568,1139539913509396685),(1569,76171514204266814009647305),(1570,1139539913106366621),(1572,1139514620849135662),(1573,15101239342),(1575,8707921676811948867783),(1576,9187573052624927908041),(1577,76473450479742294387597524),(1578,309514329667067985550121500704),(1579,76473228839516006880337966),(1580,5050916748228279694518374927654944),(1582,76473560858391335515414574),(1585,12416606363),(1586,8486479672687237652682),(1587,15906201738),(1589,1026942225304133832),(1590,1040450275608494287),(1591,8929282595799315374285),(1593,932323744457015329),(1599,73148129640483477639520461),(1600,136904903041070),(1611,9335174032309725266120),(1612,932356186828849198),(1616,103916265373852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2390302 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9e288826b0be5 0x16f662b8c2718b9 0x6945cf85090d99 0x1ecc00082e70b7a) (w 0x9c03f87ac8b7b 0x1e6400087b30366 0x1cbc2de87b909a6 0x24c20589ad0826)) (q (w 0x1ecc3d8806707da 0xc6406240678366 0x1eb416a800108ce 0x29540d8407f804e) (w 0xaec1868c988127 0x1edc04983b30782 0x186c0e182f905aa 0x1fc0d2892b09fa))) (q (q (w 0x9c3d6806705aa 0x102c5ef89ac80ff 0x1ecc18c82631406 0x9c3d6800108ce) (w 0x1fc3d781b300ce 0x3161658bf48127 0x13dc16c835314f9 0x3141d0850909ea)) (q (w 0xe8604986cc84c7 0x119c1d1815508c1 0xb922dec0670002 0x16f41b08365118e) (w 0x1efc3d984f50a16 0x117418682630f82 0x119c04981a50746 0x6cc1d087b70002)))) (q (q (q (w 0x98e01387ad00ce 0x118413182d9127d 0x19c00084670746 0x1dd2131c0270f5a) (w 0xb1c27a43a1824a 0xd8404981a509fa 0x9ca163c0270f5a 0x9ec3d3821f0a4e)) (q (w 0x3b42d6860b0f4a 0x1f042da82bb07a2 0x1b342ab832f06ea 0x187c36986a1096e) (w 0x1a2c342894f12a2 0xb1c15e82cb07e6 0x1ecc3d587b50f6e 0x139c0d9800108ce))) (q (q (w 0x1fc3d780270f5a 0x1efc04987bb034a 0xb9427a40ed84c6 0xaf41ba83830f82) (w 0x254445b83f30d9a 0xd9425b869d0d42 0x1eb403387b301da 0x69403f87af004e)) (q (w 0x3b613187bf0126 0x3b420584af1359 0x1ecc3db807f0126 0x9c3d680670366) (w 0x119c18c8bea80ff 0x6cc03380270f5a 0x1e64000807f09a6 0x88a033c07f0f72))))) (q (q (q (q (w 0x70c4eb407f8d06 0xb2c201823d09ea 0x133c00b85ab0b46 0x16e406282488127) (w 0x15d425b40ed899e 0x1b7435086e3046a 0x1994333894f12a2 0x18941248a0c8447)) (q (w 0x3b43e0822305c6 0x1fc3d780930746 0x139c267812d0f7a 0x9c3d687ab0f6a) (w 0x11ac2c785f708ce 0x1ec40008c5708d2 0x24e0d980670f66 0x5c28b83831209))) (q (q (w 0x284c306859d1892 0x1d4c233812d0a7e 0x24c456401788de 0x6cc03387b1002e) (w 0x9c3d687b30002 0x191445b80e28127 0x1f0435486a1076a 0x2f3425b82bb0e5e)) (q (w 0x10f41b283831182 0x9c3d687b7058a 0x404986cd11a2 0x1ecc3d881b300ce) (w 0x112c4a485a681c7 0x233c4a883f30746 0x9ec2b587a70ca6 0x80415d85c50c16)))) (q (q (q (w 0x2db42c582bd0596 0x119c01387ad0f6e 0x24c36688d10ce2 0x40d987b100ce) (w 0x38e07187af0f66 0xa7412a85ef1801 0x196c305827b0f52 0x12dc15d86a90b8a)) (q (w 0x19c407183650706 0x1eb43db86cd11a2 0x6cc0338467004e 0x24c3d980010f62) (w 0x152c2dc8a6081c7 0x141c291812d8576 0xad4193422389a2 0x88c57e812d148e))) (q (q (w 0x1eec0718750825b 0x1fc4d640938126 0x6642a8407f81da 0x24ac2ce81b10c0e) (w 0xaec00182f9157e 0x1a41da8333064e 0xb541258647080e 0x24c03f840b0f6e)) (q (w 0x423381b300ce 0x1fe01387ad0f66 0x38e2df8ab918b9 0x38c4d6843d00fd) (w 0x6cc03387b10816 0x1eb43d980930002 0x1a9c111407f804e 0x1cbc5ab88ad002e)))))) (q (q (q (q (q (w 0x1f044d6841b00fe 0x9c3d687b701c6 0x1d4c03381b308ce 0x1ecc00087b108de) (w 0x1af203fc0930816 0x1022049cadf0b76 0x2d4164899501ce 0x134428385ab088e)) (q (w 0x235418688c10126 0x2dd422e898908c2 0x119c3db8bd7077e 0x1fc0d980670002) (w 0x1172049c0270f5a 0x38e1868939065a 0x1fc03388e70365 0x2df2076c0270f5a))) (q (q (w 0x88e23085a7016a 0xaec23f83830659 0x152c11183b9078a 0x88e3db86070c16) (w 0x13d418d859d052d 0xb2c285835b06c2 0x17143db80e30576 0x88c2e286a7046b)) (q (w 0x423387b701da 0x9c3d6807f0366 0x14843d740ed80ce 0x3b43dc807f0126) (w 0x9a40fa829080ff 0x17c4397860b1892 0x104c2df85b91572 0x1fc3d7840b135a)))) (q (q (q (w 0x1ecc0d980670126 0x19aa033c00108ce 0xe94366407f85aa 0x423687b108ce) (w 0x24e01387ad0f66 0x265415d83bb0241 0x1c2c1a6831b061a 0x1fc2d8868705b2)) (q (w 0x12f41d281a50f6e 0x1d4c23383a50126 0x11b43d8806708fa 0x1eb43d980010f86) (w 0x3ec115407f804e 0xe1415d86cd0246 0x11dc3dc409386fe 0x24a03fc7c300fe))) (q (q (w 0x1a1c385807f0716 0x119c01387ad0f6e 0x1d4c23687b100ce 0x1ecc00087c308fa) (w 0xd8418d8b8680ff 0x11b437f409386be 0x1eb403f87b30002 0x235a076c7c3004e)) (q (w 0x1dd404980ed0716 0x11f43a9807f0656 0x119c3e1846d0f62 0x1eb43d980670002) (w 0x18da049c8ad004e 0x265416682bb0772 0xd7c1b0831b061a 0x1c2c3db80930716))))) (q (q (q (q (w 0x1fc19587750d0e 0x1d4c01387ad08ce 0x1f0c23687b108fa 0x1fe3d980670002) (w 0x114a049c3a907e9 0xd8418282d51772 0x8b436640ed86be 0x1eb43ba836105b2)) (q (w 0x2d1c4ef4121804e 0x25e4076811302b2 0x1ebc1d483f30d0a 0x56c1b082bd05aa) (w 0x9c3d6812100ea 0x43d880670956 0x19c46b87bf0f66 0x230421541218f66))) (q (q (w 0xde20d9c2d50247 0x1a5c08381a70c8a 0x2654229802d004a 0x56455483050226) (w 0xfd415e80d306c6 0x14143e0422b87e6 0xfac3588c110cce 0x16642cd85ad030e)) (q (w 0x1a144a886d30dc6 0x1ebc1e783a90456 0x1e9c066821f0366 0x155c5a387a50e5e) (w 0x56c3d587b50eea 0x1ef4234846b0956 0xaec27384670f7e 0x1d4c090837f070a)))) (q (q (q (w 0x19c00087b108de 0x1edc01387ad0f66 0x8ae08d81588367 0xd4c29a422d81a6) (w 0x166c0d384cb09fa 0x1a1432286d304a6 0x8b2125c3f50d16 0x315c0ed824b18e6)) (q (w 0x87c3d783a90d9a 0x1e9439787a7099a 0x56c0d98009168e 0xe1415d87bf0956) (w 0x11bc3a9812106fe 0x19c03f80010f62 0x1edc01387ad0f66 0x4863d9806711ae))) (q (q (w 0x26c04c81c71891 0x10c02981450367 0x92e1d483f2845b 0xcdc19c81b30c19) (w 0xb5c4ca84cd0576 0x8b412587af0592 0x1edc1af8361057a 0x48609088ac8367)) (q (w 0x8b4366830f0d69 0x19c0ad835f06c2 0x1eb4000846700fe 0xa3c2a84263804e) (w 0x1714303860b0492 0x1edc1bf83850576 0x19c63982628493 0x1ecc23787530492))))))) (q (q (q (q (q (q (w 0x1eb4000846700fe 0x48446b88ad004e 0x4863d987b100ce 0x265408980db02b1) (w 0x3b61b082d901da 0x3b43dc84d30c5d 0x6cc116868512f2 0x2d1c39784ab02b6)) (q (w 0x1d4c090838b0f7e 0x119c03f87b108de 0x19c01387ad0002 0x9c3d68c730f66) (w 0x4b2076c7b300ce 0x119c3db82af11a2 0xc9a096c7b1002e 0x4b4639835f045a))) (q (q (w 0x1c2c1c580ed002e 0x11bc3a981210d0e 0x119c01387ad0f62 0x403384ab02b6) (w 0x265200bc07f0f66 0xebc23180db0636 0x1cbc0ad811f02b2 0x5c01387ad168e)) (q (w 0x1ecc033800108ce 0x1eb43d9806718e6 0x19c1d88753004e 0xbc457640018f66) (w 0x24f42648b8f03b2 0x1edc01387ad1896 0x2b2200bc0010302 0x24f453540678b5e)))) (q (q (q (w 0x9c3d680011896 0xea4565407f8f6e 0x23c28040ed8b5e 0x1bc2047c7c10f7a) (w 0x176c32985a90746 0x1ea40cd821d0542 0x14a41008219157a 0x23c2c2858b0a86)) (q (w 0x3b43df88bf0f72 0x5c3d280d504c2 0x102c3e187b108ce 0x2b5439787c105fa) (w 0x2db45378a670f5e 0x1324178835b090e 0x24f403f849903b2 0x9c3d680011896))) (q (q (w 0x5a43d4408f8f6e 0x132456a872f011e 0x9c3d68c4b127a 0x126400b870b0f6e) (w 0xfe200bc00100fe 0x5a03fc44d12f6 0x1b3200bc00102ea 0x692047c35f061e)) (q (w 0xabc37b835b061e 0x109416a8b4e81db 0x1eb40008c4b127a 0x1e9a090c7b7004e) (w 0x1a1430f89791632 0x1bc412586f50d16 0xaf409087af0752 0x129415786c70682))))) (q (q (q (q (w 0x24f426484c70816 0x9c3d680011896 0x1f0c3d884750f6e 0x3b2096c0170ea6) (w 0x312c49e88ad05aa 0x1edc01387ad0002 0xe8c0a68ade81db 0xc3c19b851b17c2)) (q (w 0x1e620d9c36106b6 0xb5409087b90a82 0x1f042d780ed0366 0x24f4212842314ce) (w 0x9c3d680011896 0x1ec423a858f0f6e 0x4b400b87530f86 0x1d404740ed8816))) (q (q (w 0x1f042c48a6f147a 0x17fc2d782010a6e 0x1bd44c785fd053e 0xea437887a90ca6) (w 0x24f420580ed0f5e 0x9c3d680011896 0x1f0c3d884750f6e 0x4b40ad80170ea6)) (q (w 0xcd449988ac81db 0x3b42618017094a 0x43db8c4b127a 0x31ba090c0270f5a) (w 0x4625893d0b1e 0x320401387ad0f6e 0x24cc090858514c2 0x129419a8af7055e)))) (q (q (q (w 0x24f407684c3002e 0x9c3d687b71896 0x249c13b41218002 0x7444ce81150367) (w 0x29e427985310f4e 0x1ef436689ab0f82 0x2bf41ad8af70b1e 0x130c2528335055e)) (q (w 0x1edc625893d01da 0x1ea44c780270f5a 0x1f0c3d8812d0752 0x409087af0ea6) (w 0x804490422d802e 0x8b461085890f82 0xcd40908afd0f52 0x130c25282af15ee))) (q (q (w 0x1ec4096815b01da 0x1eb40008c4b127a 0x5c3a987b7004e 0x117a076c7c30b1e) (w 0xd6c1af83fb0742 0x24f45338483061a 0x9c3d680011896 0x14e41ad41218f6e)) (q (w 0x8b60ec82f1025b 0x163c0008a1b0d99 0x4625893d045a 0x4843db80270f5a) (w 0x2acc5bd422d81da 0x24f40ec82fd05e2 0x31fa124c7b71896 0x8b412482638906)))))) (q (q (q (q (q (w 0x1eb40008c4b0242 0x486076858f004e 0xd841ad814d14e5 0x1eb4625893d0592) (w 0x120c0ec87b7004e 0x9c4366414d8002 0x130c0a6858f09a6 0x1edc625893d0992)) (q (w 0x48400080270f5a 0xb2c096422d81da 0x130c24181d9045a 0x1edc625893d0242) (w 0x407680270f5a 0x9c615f87a8845b 0xa5e2c787b71855 0x5e432d88b715b5))) (q (q (w 0x14dc2fc87010df6 0x24f418c835b17da 0x16bc0ad87b71896 0x1eec25e8750857f) (w 0x1ebc14b87c1057e 0x120c0ec822d029a 0x48426484c308ce 0x4625893d01da)) (q (w 0x1f0c3db80270f5a 0x4860a8836081db 0x130c0a6c4c705e2 0x1eb4625893d094a) (w 0xabc00b87b7004e 0x407687bf0bce 0xbc4124812c845b 0x9c3d68c4b127a)))) (q (q (q (w 0x1efc2f382af0f6e 0x4b6116800101da 0x17b42ce83a108c9 0x29d41ad835f05e6) (w 0x312c49e82af0632 0x179c116812d0f6e 0x1efc01387ad0002 0x22b2124c6cd01da)) (q (w 0x3b43df822d15fe 0x312c49e812d0986 0x401387ad0f6e 0x25c2124c6cd0492) (w 0xabc3db8513150e 0x14dc1008270852f 0xd6c1798bed0b16 0x1f0c3db8c4b127a))) (q (q (w 0x1344597427182b6 0x9c418c8455097a 0x179c00b8249052e 0x132407687bf045a) (w 0x24f409684c308ce 0x9c3d687b71896 0xb2420040178002 0x54404740ed877e)) (q (w 0x24f400b8937098e 0x9c3d687b71896 0x1edc21a8a6f0002 0x24dc331408f8002) (w 0x312c49e814c825b 0x1edc01387ad0002 0x1a444a78a92829b 0xc140a68467089a))))) (q (q (q (q (w 0x1ebc397835b0752 0x4b4211843705e2 0x9c3d68c4b127a 0x102c00080170f6e) (w 0x2db2047c7bf011e 0x23c366414d85e2 0x2be4640408f8f62 0x10942a585850a12)) (q (w 0x312c49e843514de 0x1eb400080170f6e 0x24dc2da422d804e 0x400b87b703b2) (w 0x1b145b64249845a 0x924138c2af05e2 0x4625893d011e 0x5c3db80270f5a))) (q (q (w 0x1a5c30f879e811f 0x1ebc1d48b55089e 0x24dc23387b10d26 0x130c24d87530f7e) (w 0x1edc625893d011e 0x5c00080270f5a 0x92630085ec811f 0x24f45b688bf1159)) (q (w 0x1edc01387ad1896 0x179c17882fd055e 0x48214bc001011e 0xb2c09042bf85e6) (w 0xa5c264808f0bce 0x1eb43db8c4b127a 0x4864568001004e 0x53615787950299)))) (q (q (q (w 0x53426482bf18a5 0x24f404785e70242 0x9c3d687b71896 0x26d214bc0170002) (w 0xb2c5f684d10c02 0x130c14b8b6d0592 0x179c1578121029a 0x1eb4625893d011e)) (q (w 0x400b87b7004e 0x7d42eb8ab6811f 0x29bc5f18551033e 0xe841ae4121890a) (w 0x24e4501845d07f6 0xe942618121061a 0x24f400b808f090a 0x1eb400087b71896))) (q (q (w 0x13e43dc4121804e 0x22c10c81bd0abe 0xbf417889a706c2 0x38c5f181d90a9a) (w 0x130c0d28121045a 0x12141d287bb098e 0x312c49e8017011e 0x9c3d680010f6e)) (q (w 0x1ee411a822281c7 0xe943dd86cd0abe 0x5c047848501c6 0x43db8c4b127a) (w 0xaea000c0270f5a 0x229c2f6401787ca 0x10d449b40278c0e 0x1612047c4c9098e)))))))) (q (q (q (q (q (q (q (w 0x181a071c2bb0682 0x4862a585850bd2 0x17f20a6c37b14dd 0x45422741d9919a) (w 0x8b626786f68447 0x8d600f80b30311 0x1de214bc46d18a9 0x109c20342bf8236)) (q (w 0xb8e23e864e858f 0x1f7a172c55d0f49 0x384398432d84ca 0x11b448d8c3c869b) (w 0x256420d834c86bb 0x14d21a6c4a90fbe 0xdfc1934375899e 0xa1c2ff437986c6))) (q (q (w 0xe961eb88dc8743 0xb5e53482d7080e 0x30f215fc11d057d 0x99411943af9616) (w 0x81430a42338836 0x125415d43b18406 0x8140c8442b8932 0x2c3bc42058406)) (q (w 0x18d221ec7d5001a 0xaac31e847308e2 0xaae1d4892312a2 0x1e92225c5690f49) (w 0x1f6a234c7d90ac6 0x6c1b442e585ca 0xda42c582e486d3 0xbdc1b087d709f6)))) (q (q (q (w 0xbc417e844b0f96 0x11c62b387a488d7 0x11c43eb446b88d6 0x16bc236867a88e3) (w 0x11de2378ae288e7 0x284a21ec0070879 0x14242f484d31252 0x11fe482853f0f2a)) (q (w 0x12ae2c2850908e1 0x12cc0b580750e19 0x1f2c1b082110d3a 0x1cc43e6846d160e) (w 0x29bc6088bcd0fa2 0x11fc3f084ab0a82 0x1f74234840b0faa 0x19d458382aa88ff))) (q (q (w 0xaae2d784b908da 0x1cc4255c16d0f8d 0xbac15587cd1182 0x12c437d88b70bbe) (w 0x11b423980a50bf2 0x1f4c3bb87c90faa 0x1f2a052c5af0816 0x844125844d069e)) (q (w 0x17e437a89511246 0x5d43aa42ab8752 0x131c3e682ab08ea 0x16bc05287d114ce) (w 0x14fc15d87e107be 0x102c3ea85370a82 0x1f74234851f08d6 0x1f445358754814b))))) (q (q (q (q (w 0x1134233846d08ea 0x1654265852d060a 0x28643e342ab8752 0x131c213815b0e62) (w 0x11ce233846d0fa2 0x99c01480c101e9 0x88431880d31632 0xe9c117840908f6)) (q (w 0x16542cb83a3075a 0x197431d8627030e 0x1cc429e86bf0d82 0x1f5453384270652) (w 0x102c3e987770f92 0x16bc2fe85f903c6 0x88414087c68053 0x16542cb83ad045e))) (q (q (w 0x1afc32e863b030e 0x1f4425883310a7a 0x11cc2fc85fd0052 0x257448b82ab0f9a) (w 0x18ac30f89231386 0x1b8c37286ed0cb6 0x102c2d785df0dde 0x1f742b684690a3e)) (q (w 0x1624100858509fe 0x1f7c0528a6109ce 0xa623587d508fe 0xd6c052c44b0f95) (w 0x1f843ca85b5066a 0x11a43ea847f0052 0x1f3c55980a48053 0x168a014c4690052)))) (q (q (q (w 0x29207ac3e107ae 0x133c07a82bb0416 0x11ac3ea802908e2 0x2dba014c2e508d2) (w 0x81c1ae41e38b5e 0x1f143e387e102de 0x3ec3e78a130f4a 0x1f4438682bb07c2)) (q (w 0x11ac1c3838b06fa 0x1f5401488a706ca 0xa6172844b0f96 0x11a2110c4cf01e9) (w 0xf5c1e440298052 0x99e11d860a845f 0x12c2155c16f0f8d 0x13cc2c243a788da))) (q (q (w 0xb94105837d0a82 0x16121d6c02908e2 0x29bc1c387df03c6 0x313a0f1c40b0faa) (w 0xd942268585060a 0x78c3e883a708da 0xea43d2855d0fb6 0x1b8c34e868512f2)) (q (w 0x3ec3e7824b12a2 0x1f8401482bd0816 0x11ac1d682bb153e 0xb5423841e38faa) (w 0x29bc3ef43a78052 0x17ec23685af0fa2 0xa040f185370bfe 0x1e543f087c50f8e)))))) (q (q (q (q (q (w 0x11c43d2855d0fb6 0x1f34125868512ba 0xaf420587dd074e 0xaec07d87cf0052) (w 0xa63ea846b075a 0xaec014822108e1 0xa623587d5075a 0x11720f1c3df14a1)) (q (w 0x11a21d3c463016e 0x15cc53740298052 0xa405243ad885e 0x112e29b86108053) (w 0xc9a235c3d716ed 0x249422644718666 0x25ec1f944738966 0xac4222447b88a6))) (q (q (w 0x1f5421e44418882 0x11161c484c6887b 0x26404d81c7159d 0x2f4c2678bb488ff) (w 0x12e617e82ba895f 0x13e62678221180a 0x18a280c1ed0b11 0x18e0a0814303e6)) (q (w 0x1182282c2cb0575 0x307c2f6451b92ae 0x148e1c1835a8a43 0x9542ca89d304a1) (w 0x149e2f685f30b5a 0x14e62008235080d 0xa8229ec3330739 0x39c3c54551928e)))) (q (q (q (w 0x1676058818c8ad7 0x119423183d918d5 0x16ac04685a28b53 0x11c623883608b7b) (w 0xb7a2f3c90706c1 0x2974536461185e2 0x154612d85508c37 0x13d427e81c30361)) (q (w 0x189e08e81588c4b 0x18be13f8163053d 0x27c2318c3dd0215 0x27e43174635824e) (w 0x26f231dc27f0c6f 0x2aec30d463d80f2 0xb3c312461b880a 0x198e50882748c9f))) (q (q (w 0x199629a8c670a59 0x1cb2335c2fd09f5 0x13f2338c73b01ca 0xbbc2d4467585aa) (w 0xaea33cc36306be 0xb54312467b859e 0x18241a084a28cfb 0x87c2cc46838c16)) (q (w 0xc1429b85328d0f 0x154610485508d1f 0x21ca348c21f0499 0x1a6626f84e11256) (w 0xb5452685e715bd 0xf5c1fd88dc8bcf 0x1a9616a84fa8d3f 0x1ad617e82f3080d))))) (q (q (q (q (w 0x1ade32989410499 0x2cea0fcc1f904e5 0x7430846bd8c06 0x13f2308c409080a) (w 0x101a00dc01b003a 0xd6433246bf859e 0xc00480e88d83 0x1b3e1ec83ca8d8f)) (q (w 0x13da166c2cd1445 0xf842f746d18a12 0x13dc56e8b9f037e 0x132424a893c8dbb) (w 0x126426346e1898a 0x131c4698ad48dd3 0x1bb61c480750992 0x131a378c25b1005))) (q (q (w 0xb2c49b46ff8dfa 0x1c2e12d87ce8e13 0x17ba3a8c5130b09 0x89c38181a30972) (w 0x168c05c86e70973 0x18223a9c5bf0b4a 0x1d4a3b9c54516fa 0x2e43b986e701ea)) (q (w 0x1d4e2df85a50b46 0x16942d180b90971 0xcdc29a44b981ea 0xfec16e47738a5e) (w 0x76c00186db0c4a 0xabc19e85410a32 0x1dcc113819f0336 0xc5c0ed45198172)))) (q (q (q (w 0x67c2f785190a5a 0x12e43b982270e06 0x12e62d285a30172 0x1b9a28cc313149d) (w 0x16942d180b90972 0x2c003869a8973 0x1c3be477590fa 0x1df600687ef0016)) (q (w 0x115e22b83d90799 0x1c005800d1259 0xcf44ec47919012 0x178a3ccc5870b16) (w 0x100c16e405180a2 0x1e9e26784fc8f3f 0xf223d4c4cf09ed 0x28c42eb47b187b2))) (q (q (w 0x11bc3b845d58baa 0x2a5c2c547b388da 0x1fb423787568f6b 0x1ee629f85868f6f) (w 0x1ecc3b0847d10bd 0x1eee51a88368f67 0x12923dec5af10b5 0x18223e0c4c51536)) (q (w 0x230c04947c38b7e 0xabc15884a49167 0x1ece3d989b2916b 0xa6a45ec8b51539) (w 0xe5415d46b78d6e 0x255c25148c3871e 0xf945fd833b126e 0x231e15a839c918b))))))) (q (q (q (q (q (q (w 0x130a466c1c50b0d 0x267a468c0f5155e 0x145c27b84f505de 0x234e01881088a2f) (w 0x12f61588a970979 0x235e29f8bb71425 0x231630488c50c19 0x1822473c5090b0d)) (q (w 0xe5c15d48eb8a7e 0x23e64ae868491db 0xf3460b800505bd 0x241e146860a85bf) (w 0x25cc5e9804d1471 0xbf417888be921f 0x66428e8adc9243 0xb7400283c8924b))) (q (q (w 0x24fe20a8aca9273 0x250e2a0850b0575 0xd7a4a3c4670c19 0xa3c30749498632) (w 0xea403f494f97f6 0x1f7c20a873080ff 0x25ae17c851c92b3 0x25c620884150e7d)) (q (w 0x25c43a6841310d9 0x20fc20d873a92e3 0x17ea4bec971109a 0xc5422f498f922a) (w 0xbcc4b643158906 0x1a54111445f8802 0x2b5448e49958746 0x2c4046499d855e)))) (q (q (q (w 0x3d41da84050b46 0x8c42cd408d9612 0x1e624d5c3a90126 0xbd401a47998a2a) (w 0x26b62a2860c85eb 0x1322243c4871211 0x32c08849b394ce 0x17462e882ba9377)) (q (w 0x67c4dc833d0c16 0x182c19e8a6493af 0x276617b88a7118a 0x277e60882691375) (w 0x42411f8153027d 0x78a4ddc0cb1376 0x37c3bc41e38846 0x5ec26349f181b6))) (q (q (w 0x135e0f884d693f3 0x1af2235c3fd08d5 0x2dc22b46bd87ca 0x27f62e28b2888af) (w 0x1e6a030c56900c1 0xe0c3a8479b801a 0x4c617b8130941b 0x9c2508c2b31855)) (q (w 0x138c4a1427185ee 0x28664cb8b2e9287 0x1e624a7c1a1129d 0x68c4ef47998332) (w 0x26ee0b889ba93bf 0x1a4a4ebc4e313ad 0x5b411946938852 0x12c22c83268467))))) (q (q (q (q (w 0x1df63f7877c88b3 0x176e58485db0b49 0x1fbe12585af11c5 0x1be645f84cf0df1) (w 0xc8a471c3190cf1 0x138c4584a238666 0x28be26f82b7145b 0x28c627084e30b0d)) (q (w 0x147251ac1610eb1 0x76a520c4f70806 0x291e297852d009a 0x25cc5e9804d1815) (w 0xb3603c82cc949f 0x188a528c2470bdd 0x343574a55850e 0x1abe44080070016))) (q (q (w 0x27a23cfc79f09f9 0x20fa4f4c003063a 0x213a52ec8510126 0xda52fc84b0b5e) (w 0x17545824a658602 0x12645334a698a9a 0x2c006818e94db 0x622539c4df000e)) (q (w 0xf6c2ec4a77801a 0x226c2d7889694f3 0x25664ac87cc94fb 0x295a543cb170be1) (w 0x2a3e202840905e2 0x28ea549c4150125 0x24543114a3b857a 0x2a7610f824e922b)))) (q (q (q (w 0x29c24c7c98f0b2d 0x1b762848b9f0dba 0x19c61f680e70ce1 0x1d0c005800d0e59) (w 0x182a396c743000e 0x1c35c4aa19586 0x2a9e43b800d0016 0x2ade00680070315)) (q (w 0x3400580070f05 0x158c4424abd905e 0x16fc2f74ac38ace 0x34003878a958f) (w 0x2c0074acb8016 0x2b2e4318aca959b 0x2c00680070ca1 0x343ba487390e6))) (q (q (w 0x2b6e1c5858a8eeb 0x2b8e17982fd1145 0x2b9617782f71145 0x50a574c59d0809) (w 0x1a1a1a1c13f0686 0x1a9c48246878752 0x13842f645d38ba6 0x84c4074aef89ca)) (q (w 0x2c2c4794213947e 0x15a42b18832947f 0x2be6004822695e3 0x26c04c81c70435) (w 0x9a41358abc95ff 0x24360bc890c960f 0x2d12585c1b308a1 0x22e414d4b0f8cb6)))))) (q (q (q (q (q (w 0x14c09f4b138bca 0x1ce03989bc962b 0x11f441e832b0ebd 0xe9a4dec46708da) (w 0xc6c11a4b178632 0x2c7e18c8b269633 0x11b423c89c30151 0x273432984170832)) (q (w 0x17ba054c29d00ce 0xc3c2994b238a12 0x14ca594c541164f 0x1322595c5410626) (w 0x12544614b2f8712 0x2b5459cc4c9098a 0x119c51b4b3b971e 0x297c03389cd0816))) (q (q (w 0x132259ec84b0bee 0xf225a0c38702f2 0x11425a3c5ab1612 0x98a292c5ff0a4a) (w 0x14343dc4263856a 0x2d3e56a84c49697 0x88a5a8cbff12ad 0xf4c26e4b5388de)) (q (w 0x137628987b487a7 0x10be519842f0989 0x131426384311185 0x2d5e2df860a96ab) (w 0x194c5afc8cf143d 0x1aa430f8a1e96c3 0x61c23c865e96cf 0x2a44e68419082e)))) (q (q (q (w 0x26f448940a980ce 0x160451f863d0db6 0xa042678a4f0a6e 0x2a220bc2010fd2) (w 0x210440c884b14be 0x112c2ff40a9909e 0x112e140846d06ba 0x19940938a090cf1)) (q (w 0x10645ea44798632 0x12d410185b70662 0x112c4e685ff0966 0x105c23c883d08da) (w 0x257448b80a9099e 0x206414e86550cb2 0x157442488431082 0x15a44148845108e))) (q (q (w 0x20fc3d785630ace 0x2a63f4884f0502 0xc7448980db0455 0xe2c039807506be) (w 0x5bc3af873b0e2a 0x2a40ad816702da 0x212442388451052 0x15742b185670ad2)) (q (w 0x21344aa883f0f5e 0x82c36e40a99002 0x30a220bc4cf117e 0x20f43af84198632) (w 0x112e233846d08fa 0xfc41af8529173d 0x2ecc1c580751822 0x5b40b7873b0e2a))))) (q (q (q (q (w 0x260c414844b0756 0x15a44248847108a 0x210c2ae85630ace 0x20fc05482810f5e) (w 0x2a6400884f0fd2 0x82c31288d10a09 0x762225c387099e 0x1324263840b08ce)) (q (w 0x255452f8b3d02b6 0xe1c4278801109a 0xeb461084c283b3 0x18f422581d91306) (w 0x211c4228829070e 0x158c2b385691092 0x7663d788430aba 0x16244d383410575))) (q (q (w 0xa040ec80a88897 0x2a63f4884f1002 0x2b720ecc6490499 0x6a412645058afe) (w 0x14dc47341a984be 0x160653784c884bf 0x131c264849914dd 0x185432e81868b6f)) (q (w 0x197e2b387ae8c93 0x1a9c462890f1611 0x133c527858917fe 0x212442388290a7e) (w 0x210c2ae85630ad2 0x76236ec0a90f5e 0x212c10f86b703f6 0x1ebc3e687e90dba)))) (q (q (q (w 0x1ade36e884483b3 0x7f40ff89010535 0x76435b884b043e 0x21143d787cd0fd2) (w 0x76632f880112aa 0x1a9a36ec54b0575 0xfc401387158b96 0x21244c188290a7e)) (q (w 0x2114421855d0ad2 0x165c1e9859a8e77 0x185c32e86df030e 0x1cec42343d38c2a) (w 0x2a43d786158ac6 0x1cee26787528dbf 0x76632f86df03b1 0x197e3d785670d6d))) (q (q (w 0x12745fd850b0ba5 0x20a429f860d0c12 0x158c2b48849108e 0x211432f88430aba) (w 0x9ec05487af0ace 0x1fa40ec827f0ebe 0x159c30a41d99002 0x2a605487af03b2)) (q (w 0x89a0eccabf1455 0x171430545d38172 0x197e29f85888c2b 0x1ade0bd8399098d) (w 0x162a225c3df0895 0x24dc26246df870e 0x1ebe54084628ebf 0x14ca3e6c4cf0f3d))))))))) (q (q (q (q (q (q (q (q (w 0x2f12414c1e503e2 0x153e2c4858b0a9e 0x153c41fc39111d9 0x9cc05381848a9f) (w 0x16c04d40a784ee 0x90c11f8608830b 0x210e1cb8a2a9083 0x213628583970b15)) (q (w 0x2d52421c8431805 0x16bc3b848ed8306 0x268c44249018eda 0x9743aa48ef91de) (w 0x2284236885c921f 0x25561038a0a9227 0x2b6a2ccc3a90b31 0xcc42ff49838a1a))) (q (q (w 0x81612b82050cce 0x268e15182a707f1 0x103c20683730cd1 0x96410782a0937b) (w 0x17f623685fc841f 0x167e2cf85a10971 0x16860fa81ed11cd 0x20d2504c5691059)) (q (w 0xd252fc5610aae 0x159c41843018602 0x85c2c54a818ad2 0x1cc259ec38b0a2a) (w 0x1cd2196c9f5065a 0x105a4fac9f51486 0x2c55b44178a12 0x173413485f09487)))) (q (q (q (w 0x2c9e2a28b26956f 0x1e6a5aac1bd15b9 0x1dd25b4c215042e 0x157441a477590fa) (w 0x9743864b6b8ad2 0xa741038b6f8e4a 0x4543ae4207853e 0x6f42c34b719056)) (q (w 0x2dde28485f296e7 0x6124dec6171379 0x16c0a24185842a 0x1c0068acc96f7) (w 0x22b426786cc959b 0x2e1e1c581849707 0x5020fbc27b03ed 0xa3c5bd4b8b80ba))) (q (q (w 0x2e3e065810696f7 0x2e5e065828d0285 0x260a4fdc9fb1125 0x5bc3834983842e) (w 0x170c2f84b9b82ce 0x10442f24b9d84d2 0x229c0a04b9f84ba 0x243e487876e9747)) (q (w 0x2e963e5825d1071 0x2e9e21e825d0d5d 0x2c003800d0d59 0x2eb6066810a9753) (w 0x1aaa5d7c0cd0291 0x2ec60058007001a 0x166a5dac1670eb9 0x1f25dbc21f0752))))) (q (q (q (q (w 0x2e4381407d8232 0x184a5dcc5a30b4a 0xfc208cc1170232 0x79452146138a96) (w 0x4225dec1c91777 0x6c45204bbf803e 0x2f0e3cd8b469783 0x2f163a4816d101d)) (q (w 0x2f0e0068a731785 0x20e25d8c87b1761 0x2b325e3c7390836 0x104c4274acd8e36) (w 0x104c3a24bc98e9e 0x1d240b0876a9797 0x5141f380d097af 0xc643324bd9827e))) (q (q (w 0x2f763cd896e97b7 0x101a5efc53f148d 0x2f8616a86990382 0x191c60c8b191265) (w 0x24ac0e086f712d6 0x290427382d50d32 0x2c662738be08def 0x305a5f0c4e109e9)) (q (w 0x2fa616a864707b6 0x29da5f5c2d5080d 0x111a53bc00b000e 0x2fbe202840905e2) (w 0x1faa46ec2d511b9 0xcdc5b647b78f6e 0x2fce16a89330b12 0x2ea25fac18b0a69)))) (q (q (q (w 0x104c4244ba98eca 0x104c3f44bf78e92 0xbec01b4bf98e66 0x116217dc0970136) (w 0x73c5324459866a 0x19c6070867094cb 0x15ca25ec2b30979 0x28c44d04573856e)) (q (w 0x2ff61598c429343 0x2f52534c19f14d1 0xac426e44db89b6 0x2cee0be8b3a89bb) (w 0x26722a7c1a10a9d 0xbdc5fe499d8566 0x28fe1408a3e97ab 0x153a225ca310895))) (q (q (w 0x59c171454f842a 0x231e15888c685c7 0x11da0f5c1eb1485 0x2d8c2214477822a) (w 0x4543b844438992 0x30062188a3297fb 0x10543a34c03898a 0x45442a4847908e)) (q (w 0x12142634c078ece 0x1fa420887ec9817 0x221c2b288348fd3 0x11d448048a5914a) (w 0x17ec3de85ff0bf6 0x21bc208884e8f7b 0x1fcc2af87f0909f 0x21542af88569203)))))) (q (q (q (q (q (w 0x9d45c08222981b 0x1bda5c0c8cf1246 0x24ac33a8b190386 0x2c661df845c8def) (w 0xe3c4618a671529 0x304e16a8a90952b 0x20c252ac47514a9 0x104456548318ac2)) (q (w 0x21a23c2c7850d5e 0x307644c88490822 0x1c423f4c7e90ff1 0x5b4399416b82d6) (w 0x1ac2fe4c1f8fc6 0x5f458a406b88da 0x308e037810c962b 0x41a612c16b0e69))) (q (q (w 0x32613c0c302fa 0x2fec5bd8143051a 0x30a6061802f0062 0x4fa615c3b50b4d) (w 0x22dc0514c3182fa 0x28e35486a10cb6 0x12dc2bc85751725 0x124423040a38146)) (q (w 0x42c4f281068aeb 0x279601880988af3 0x2e4e405855f1019 0x212a351c04d0d45) (w 0x157c35c4c338822 0x289415d4c3f8ca2 0x310e2b18746944b 0x2f7c4ea81e714d1)))) (q (q (q (w 0x6344ea85da988f 0x31260c7818b032e 0xabc15b833714c1 0x29fa625cb6d06b6) (w 0x79c5ef4c4d84ca 0x16bc0dd4c4f93aa 0x2d463028b508377 0x221211ec23d04cd)) (q (w 0x1a9c1ad42679062 0x157c2b288329063 0x16aa133c26718ab 0x1c1262bc0b5016e) (w 0x308a62dc16f02da 0x59c3564c5d8716 0x318655784a098bf 0x2e6c3ac81650e21))) (q (q (w 0x2a84148860a82cb 0x319e1868a6e9737 0x31a618c85a91565 0x134a0ebc1d70c6d) (w 0xc64503866505b2 0x171461546378006 0x31ae02383609857 0x280a637c9370985)) (q (w 0x1612638c2b5066e 0x702639c4e109c6 0x1dc08641c197c2 0x14e40c78674821b) (w 0x117230cc2d50c32 0x287a5f0c325063e 0x74429949c19382 0x31de1868a6698eb))))) (q (q (q (q (w 0x299a63cc30f14cd 0x31e44998a610a82 0x186263cca370846 0x31ee46c8933063a) (w 0xc0c4cf80150361 0x9b263ec50b09f6 0x17b412181030396 0xb2c28783030be6)) (q (w 0xcd416241038992 0xa2c3fd42c59266 0x31fe0b187048607 0x1c1a640c15b0991) (w 0x562383c15f02d2 0xf0c1134c8380ee 0x39452c4c858476 0x31fe63f872894b3))) (q (q (w 0x321e39081690e91 0x3226268863d031d 0x18f40c481931481 0x30b2645c63d031e) (w 0x7bc0324c2d824e 0x2522032c099013a 0xb2c2d84c8d82a2 0x19ee33d88a28b63)) (q (w 0x1e62451c5091809 0xab428484f7037a 0x173c13685f28f33 0x323e2768b330a12) (w 0x1fd2648c0770d55 0xdec5a74c93843e 0x25b426785bc969f 0x326611385da992b)))) (q (q (q (w 0x2e3264dc33d0a59 0x1c1c63f4b8d8552 0x31fe2b4883a8e0f 0x217a64ec9f50f8d) (w 0xcd41904bfd97fa 0x297c2ad888e993f 0x27de4fb82769947 0x20b43ff816f0e25)) (q (w 0x1c5c0b78802994b 0x329e0b7871e8e2f 0x1954491895d0a49 0x2dc44fb8c3b0ca6) (w 0x20e439c842b04ca 0x109421384230502 0x20ec417882b0ffe 0x1496233882d1066))) (q (q (w 0x10ac39c815f0eb9 0x20bc3ff84270846 0xa1c58549f7905a 0x5b43a34b71822a) (w 0x2bc40004ca9901a 0x10ac0ba891c9957 0xd0455784a4995b 0x30d2657c67f099e)) (q (w 0x298429985890a2a 0xadc57b83350ae6 0x1f0425284bf02f6 0x22d4657896d07b2) (w 0x137c5778c98897f 0x32ac25f8cad0346 0x137c51644bf94b2 0xabc15884a08f83))))))) (q (q (q (q (q (q (w 0x2bde6538866945b 0x1c6264cc5c309d9 0x316e62d873f02d2 0x2a0264aca591929) (w 0xf6425083410cfe 0x12fc5168001192a 0x15a400044bf9956 0x20aa653c83b192b)) (q (w 0x3182658c8570ac2 0x318633f84cf0682 0x27fa543c255150d 0xd0453049ff8676) (w 0x20a44ff4cb38676 0x328c41949ff866a 0x297e25f883394be 0x2cfc1d183050c41))) (q (q (w 0x133c29b8aaf1432 0x286623388a50cfe 0x203a651c7ff0502 0x328c50c855b0502) (w 0x20aa50cc4bf14be 0x2864651c8590ab6 0x138c2154a19897e 0x19fc6288caf18c2)) (q (w 0x12fc4528a1914be 0x297e05887029433 0x168a544caef1511 0x226a628c5ed09e6) (w 0x12fc50c883b0ab6 0x32544fb8524897f 0x149625f84a9195e 0x13844cb83fb09e9)))) (q (q (q (w 0x12fc2928a6d09be 0x108c2128a6089c3 0x129415b8341114a 0x138425f84bb07be) (w 0x15843e088768977 0x12ec5368499105e 0x29844524499897e 0x12646308caa8977)) (q (w 0xcec15b84ba89c3 0x76c29944bb8682 0x128451684ba8a4b 0x138424c84bf07be) (w 0x2d1412d87ca8977 0x5b425986a90cb6 0x20b43ff87390502 0x12642058467192a))) (q (q (w 0x12ee25f84bb085a 0x12fe41d85611129 0x12fc63085651119 0x126624c84bb1076) (w 0x2c7225dca590b79 0xb4455644bf872a 0x1386654886685a3 0x219a4fbc33b0b09)) (q (w 0x42250cc82d0ac2 0xaea52cc0c301ba 0x138c1a085070c9e 0x193e33f84cf13d6) (w 0x193c58eca810001 0x2ffa327c4991956 0x141c2514c618a7e 0x32a633f84cf0682))))) (q (q (q (q (w 0x1d82008c2af0021 0x2012657c80302ce 0x24da612cc5b184a 0x2ed43ff4cb58846) (w 0x446548cb2976b 0x32d4251800115e2 0x126432783df1276 0x32ac3e08794996f)) (q (w 0x193c24c8cb7093e 0x32e649d8cb4996f 0x20ca474c8e9101d 0x32a44524cbb996e) (w 0x126465c8cb71976 0x24844524cb98c9e 0x156c43d4447888e 0x32ec22388c1105e))) (q (q (w 0x126c65b864f07be 0x111e24c8cb9093e 0x168a43dc32d0541 0xfc4268896f190a) (w 0xcec24c85bf0d06 0x10941ef84a30682 0x2f12642c64f088e 0x12cc2588bb506da)) (q (w 0x12c6642883286db 0x2d12642c1151701 0x12cc354865b0e16 0x119c205876102c2) (w 0xf7c341827b10a2 0x1cf421284990b7e 0x200c3278447085a 0x2024587869682c3)))) (q (q (q (w 0x954184827b089a 0x21dc3a189630746 0x214c4178997134a 0x119c2588bfb10c6) (w 0x10a421684250932 0x1932258c64f088e 0x8ec13b85a7132a 0x14cc4db8acb03a2)) (q (w 0x9ec2df89050a2a 0x140c176470b822a 0x3bc334836b0582 0x21a414f829d041a) (w 0x4bc05e80bf0e16 0x57c5c086530c5a 0x1d8c4328805022a 0x20743c4882d0e7e))) (q (q (w 0x16fc212840b10c2 0x88a05ec27b085a 0x2a943ac81150366 0x1b4024815902b6) (w 0xe8c235821903b6 0x29cc0e8823b0b4e 0x14b429989b70402 0x102c482865f0a2a)) (q (w 0x2a92024c27b0b7e 0x1d643b5820902da 0x1a740008c850e52 0x102c05e804906da) (w 0x58413d842d0b7e 0xca419d8341066a 0x16fc1ef86830946 0x119c24c84b11952)))))) (q (q (q (q (q (w 0x1263278447084a 0x12424f87c117f5 0x193c22384290962 0x15843f940498932) (w 0x32543f340bd8fce 0xf7c4b640498092 0x156c3fa40bf87b2 0xe540bd84c881df)) (q (w 0x5865da882c825f 0x6ce3b5816710d1 0xb7a106ca7317b9 0x2fe024896d017e) (w 0x224a160c7bb1071 0x1bca16fc8390ac2 0x188a176ca5513c6 0x922194c27513c6))) (q (q (w 0x1d442618513086a 0x21f46374249886a 0xdac0908a6e86d7 0x48643e8249126e) (w 0x181a05fca7b017d 0x31cc6334249961a 0xdae212838718ca 0x2dc21b6c4df152d)) (q (w 0x7145e1439588ea 0x7c42f685f30b86 0x2bbc26e87510a26 0x150c4148588888f) (w 0x24dc53784468933 0x12144da84df06da 0xdb62df8493092e 0x2bbc2f68513126d)))) (q (q (q (w 0xdb62df836d084a 0x111e3b382870fe1 0x12c61c6857d1161 0x24ca26ec9270445) (w 0x30ec44f4503861a 0x90c53c462d8cb6 0x502327c4ed16ee 0x90c136466980a6)) (q (w 0x1c2e48c84b68d07 0x2c42309c38d0c25 0x1d862f985f10a26 0x13b2280c54d0a01) (w 0x7c456847bb8b96 0x1c2c4df41f187e2 0x1f062a188e68e17 0x1d4417c569106d))) (q (q (w 0x1c8c3df811b02b2 0x56c0b3876d02de 0x1c4036869a90a7 0x4244538098932b) (w 0x20ba4cbc13d0272 0x13fc5cf49a58716 0x2a44f1c585116e 0x230429b8657113a)) (q (w 0x17451f88f31822 0x269404e80990402 0x21f4084810704aa 0x26252ac7f70fba) (w 0x33409a8a79907e 0x29562368a549597 0x4ec3ba82430c15 0x2740c28099042e))))) (q (q (q (q (w 0x4ec26b80968eeb 0xe444ec8a9f0f2a 0x295444f8775107e 0x265c5658109020e) (w 0x157444b44d790fa 0x216c01684d70eeb 0x56408e811f0d36 0x1c8c3df8853132a)) (q (w 0x1d2c0b3876d02de 0x1efa26bc15b02da 0x33453c48538eea 0x20fc4f2499781ee) (w 0x20ba4f2c49d17f6 0xc415d833506be 0x295643e883f0132 0x28fc32b853713c5))) (q (q (w 0x17c444e825d11e6 0x26c04c820101fa 0x227c52a83df134a 0x4fc23389e50d7a) (w 0x1efc42989970282 0x212c029811d0fee 0x37c07089950d36 0x1c8c3ee84d701b6)) (q (w 0x59c0b7874b0eda 0x135e0ad887d02da 0x204234dc55d0f7d 0x4f404c44d789ae) (w 0x2460488148827b 0x1c8a3dfc33d0a65 0x1db421b8163097e 0x21ac43e849b126e)))) (q (q (q (w 0x20da4cac81109ae 0xe044d2c8970ab6 0x1db4215899d121a 0x21ac0ad887d02c6) (w 0x278e391881109ae 0x80427f825d1625 0xd042c485850fba 0xa2c21c889d15aa)) (q (w 0xe640ad84c90816 0x2cec3b68995113e 0x135c435869b112e 0xa2e4f1881110fa) (w 0x195c45b8be50bc9 0xe341bd89a48d37 0x56c262887d15aa 0x131c26b886b0516))) (q (q (w 0xa2c26b886b02b6 0x15a457688368517 0x10ac461812f05e2 0x135c435887d092a) (w 0x57c3b681690e46 0x1256408828b0e96 0x21ac24a86b70ee9 0x1d2c0b4872309ae)) (q (w 0xa2e00088110516 0x1256029811d0281 0x224226bc19b0a39 0x31ec42548978ac6) (w 0x1e524cac40b0822 0x214c29f83f106fa 0xbc455949a590fa 0x24c40142f785ee)))))))) (q (q (q (q (q (q (q (w 0x1a744e1859a93c7 0x29e61c381f094ab 0x114a565c5af14fd 0x8fc3054b0f8752) (w 0xfe2588c5cd0be2 0x270434342318462 0x14241d684ec9383 0x2d1606a87c69627)) (q (w 0x2db25b8c3350645 0xfc456247098e12 0x2e0650686a70576 0x17cc21dc5150875) (w 0x2d165a2873497bb 0x16d2196c32d1939 0x230c2634be5892e 0x87c3314c6582f6))) (q (q (w 0x319e06a87da8cc7 0x60624d81810989 0x31be0bd812f0ebd 0x17b25a4c49b1691) (w 0x1d7a22fc4ed08be 0x24191475f923a 0x31ee41481da923b 0x32761f884e5152d)) (q (w 0x30e247ac50911e9 0x2cc40d24c398a9a 0x2cc628a89811666 0x327627687bb1939) (w 0x196448b89470969 0x20b465287ad137e 0x168464e83650e26 0x2af42a681f10a9e)))) (q (q (q (w 0x173459887bb0ffe 0x251e5bb825509da 0x1c2a580c50f19 0xfc4539800d0016) (w 0x17344a386a703e2 0x13b43dd8b3109ca 0x2c0038c3e8f1b 0x10ec2e687bb801a)) (q (w 0x16142f985ed0a9a 0x1eea21dcc73120a 0x1454639854d0a7e 0x275461f47bb8876) (w 0x3400580071486 0x1454639894794e6 0x2b0c000443b8876 0x2af626989d51487))) (q (q (w 0x10ec0f285010f86 0x113a21dc7bb0b12 0x14fc52147bb8752 0x32a64ab860a993b) (w 0x17342f88c9d1081 0x1d8a21dc78d0876 0x210640287ed130e 0x236a38ac4e50e29)) (q (w 0x28c4233827b02de 0x253443189630e36 0x23342fa471b9012 0x8fc2f845f58a2a) (w 0xe2c1c3871b128e 0x181430185f506ca 0x27542af88668beb 0x2772466c86509a6))))) (q (q (q (q (w 0x23344b28255190a 0x1fb44ab816310a2 0x233640287190ec6 0xa7446dc5671015) (w 0x56c25a86a90cb6 0x297c299835502b2 0x169c2688227016a 0x1a9c00083d9155e)) (q (w 0x67c302896504aa 0x17d414781e7119a 0xd9438d827b0c06 0x2af41c583870706) (w 0x23121aac5f503ce 0x23122fac715161a 0xd542fa46038a7e 0xe2c1c3871b0706))) (q (q (w 0x1c54124435586ca 0x9221aac3550493 0x1e3421d835508ce 0x14b419988b08493) (w 0x27fc0f3860c86ab 0x1eb221dc54d13aa 0x9263c682491502 0x16222facba50ffd)) (q (w 0xc6423246058716 0x26742158c028e37 0x1eb623684b28f1b 0x23362f5824304dd) (w 0x162a4a3c0851745 0xe4404f49dd8a1a 0x30c0a0409f80ba 0x294611f8a50957b)))) (q (q (q (w 0x86a586c4f30bd9 0x17ca10dc19b033e 0x24d2341c5ed0d06 0x10dc25f4ba382f2) (w 0x2e964768937097f 0x1ed264ec46f08a1 0x32de49b84930a16 0x22ea0bfc17f0f19)) (q (w 0x16242c2820109fe 0x161c4d386dc8f1b 0x26042d381c507ae 0x1b762df8515158e) (w 0xd6a45dcbed126d 0x14dc63a4cb9866a 0xe8614383a104ee 0x28da63ac11508a1))) (q (q (w 0x45464e4cbb94ce 0x32f622584c6993b 0x258265fc39314f5 0x1bf21bbc37306ee) (w 0x25861af836105e2 0x1f8a081c4350205 0x19ba21ac7f904ba 0x15344d0466f8712)) (q (w 0x252c54e49a18332 0x330e3ca82489983 0x251654e89451875 0x29aa5c0c5411701) (w 0x261c100876d0896 0x20443fb828b0542 0x5d464687bc998b 0xa0451f8467098e)))))) (q (q (q (q (q (w 0x80444b853f113e 0x22dc2f284ff0dbe 0x331432a865712ba 0x102c1458b950a6e) (w 0x1f7412e87f70002 0x1ef600087751022 0x106c4258b010e95 0x9ec1ed8ac90822)) (q (w 0x284c3068be30b5a 0x1f7412e85dd0516 0x28fe429853f1022 0x245c5808c330965) (w 0x261c11986590e96 0x12741ec876d131a 0x1f7412e87f70516 0xaea619c4671022))) (q (q (w 0x27de5f684f313ee 0x12443a5898d0465 0x20442038c1701c2 0x134c61989f708ce) (w 0x14fc2ee8c47147e 0x1c8a119c87d10a6 0x1aa441f865b137e 0x212c20884b3172a)) (q (w 0x28fc2338c330466 0x4145887d0a7e 0x214c40887dd04ba 0x1642119c001112e) (w 0x1db442d811f0632 0x1c8e43e847d08da 0x12d425983651329 0xc64291474b8516)))) (q (q (q (w 0x1c8c42d82cb1097 0x20dc444874b08da 0x245c2b485671122 0x227c61d86590ac6) (w 0x1fdc000828b0466 0x214c40887dd04ba 0x451b882e8467 0xc1463a885a8e97)) (q (w 0xe1c0a8835f191a 0x248c2b488371222 0x32b43b689870ca6 0xa2c43e874b08ce) (w 0x1f7412e87f70002 0x8cc43588531022 0x2119c001112e 0x284c316474b912e))) (q (q (w 0x232425b85ad0d52 0x102c43e8365114e 0x119c20c885a8c5b 0x15a42ff87ad106e) (w 0x19643b6895d122e 0xa0461d82e30caa 0x2e5429b853f113e 0x1fdc000828b0c5a)) (q (w 0x214c40887dd04ba 0x10663a582330816 0x8cc00087bd105d 0x20ba119c41910d6) (w 0x21ac119862d870e 0x8ce00088530832 0x224220cc62d0001 0x20dc1248889134a))))) (q (q (q (q (w 0x18b62b485670ac6 0x106411981211139 0xeb429084c28243 0x158c44488910a12) (w 0x2274000887d0ace 0x48609084190466 0x216c50882f11095 0x22441d5846d0e46)) (q (w 0x159c2b188371112 0xa2c44f82810ad2 0x227440887f70002 0x18b4090886b0466) (w 0x486119889d0002 0x8ce30681e70a5d 0x48600081210ee9 0x1a9c4ab82991425))) (q (q (w 0xccc375428b8706 0x2be05786388533 0xe6a1d5c17d11a5 0x724482439b9332) (w 0xc6445544198cbe 0x42c17f8a568c5b 0x8045a54639820e 0x10c421b812c8dd7)) (q (w 0x4ce099813c8863 0x17ca048c0950121 0x2562f785cb14e2 0x119209ec8df1489) (w 0x112a2f7c46313e6 0x247c2fe444b914e 0x104c3824723853e 0x1d2e4f188008e0b)))) (q (q (q (w 0x21a23b6c3330f7d 0x1574434477597ee 0xc02a82fa8f7b 0x269c54b843e8f7f) (w 0x2c8c5bb8ad107c2 0x3541fb443f9462 0xd823fbc4130fbb 0x24da400c3630666)) (q (w 0x24c460584c704e2 0xfca408c38718e6 0x1234245482f8746 0x20de45b8b9e8917) (w 0x212e15885cb1951 0x146a429c4110965 0x7aa42dc2b10766 0x121426241eb89c6))) (q (q (w 0xad42b9486b82f2 0x21f62df85a28ae7 0x16d2081c3810205 0x5cc24a45b5891a) (w 0x212e15c884a892b 0x2f82444c34118e1 0xabc16848919312 0x60e0c186ec85a3)) (q (w 0x1efa225ca310895 0xae442d46ed8332 0x1efe6398a608573 0x2312290caef0a41) (w 0xe1c63c485b92c6 0x22761578cb2912f 0x10c209ec2b10279 0x5cc59c44318872))))))) (q (q (q (q (q (w 0xe6e158839a913f 0x2792455c17d132d 0xa5410248c582fa 0xa5615982d0840b) (w 0x4f215bc2b71139 0xe1c258413d8566 0xe6e15a839a85a3 0x21aa258c19d0db9)) (q (w 0x104402846dd8872 0x227608a876290d7 0xe341eb87950649 0xc96605894d1466) (w 0x20aa190c3330641 0x297c2d348d38ad2 0x2f24236873c923f 0xfb425b84b50826))) (q (q (w 0x258e60f87ec929b 0x22c24c4c5c118a1 0x2ef42c2498d8aaa 0x1dcc2a083550b12) (w 0x14345b984f6932b 0x269657c81da932f 0x226221ac4350f89 0x269e3ed880f04ba)) (q (w 0x7d65ab81f50b71 0x309a4f1c25d1875 0x230452c40dd81ba 0x27ce236883a93cb) (w 0xc0e4c583030ead 0x20aa483c5c7120d 0x1b3c23249f393e6 0xa041d7446588c6)))) (q (q (q (w 0x14b40f58534875f 0x19bc37f8b2e83d7 0x130a29ac8bd0712 0x24b2367c7bf0846) (w 0xfe237fc127024a 0x130a45ec2531296 0x2c4c1d68103002e 0x5e28483870ae6)) (q (w 0x38e1ef88a701c5 0x24ee248893b12ad 0x1d8c40281630e31 0x29bc2f9416582ca) (w 0x27de18187e29297 0x28c62a389b70f85 0x28fe2678b3303d5 0x4222e1c5c30971))) (q (q (w 0x7aa522c02d02ee 0x2d44854a578b86 0x31ac500490b816e 0x183252cc2c90d4e) (w 0x297e5fd82bb0a96 0x298628480e31841 0xbb2493c927143d 0xea449f4a71843e)) (q (w 0xbcc4828a4295f3 0x22b41c38c73126e 0x14fc51788ba965f 0x12144568b2f04ce) (w 0xd840a888109177 0x22b445d8b1d070e 0xbe464b896a9177 0x224a17cc1a10332))))) (q (q (q (q (w 0x282e40687d91416 0x422517c25d0f19 0x24da087c10f0482 0x153451542419012) (w 0x2ce62df8ab8965f 0x1cf2378c6f10e79 0x20f4401885d189a 0x2dce20587ac907b)) (q (w 0x24cc1b080470c31 0x25ec11148d991b2 0x21b24bdc3a90126 0x59c3a68725174a) (w 0x2206440815f02c6 0x8ca508c58f1421 0xcf456842338a8e 0xad45c04bbd91ce))) (q (q (w 0x169c63185f09703 0x16a42e083b901f6 0xe0e18c83830d4e 0x2ce4577823f0419) (w 0x315a59ccb5712ca 0x10842024b57899e 0x14e42014bc9876a 0x14e626782cf1242)) (q (w 0xed458480f515d1 0x185624e861495d3 0x17c24cac4ad1329 0x59c39a4bb99772) (w 0x1d8a394c7290e7e 0x16d43ca4be182be 0x3ec17b82ba9817 0x29ae2158a6a982f)))) (q (q (w 0x307e32f84190431 0x202c619c5670001 0x12fe25f8a7a989b 0x2f3a59cc1f51671) (w 0xab2494c53f1252 0x6f636888e7037a 0x1a1a0e7c1cf0601 0x248415d43018b5e)) (w 0x180c4824bcf8442 0x28a651486a898a3 0x184c3091615 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1008927827197239452),(11,75264524660127115457077455),(13,127008760782983),(19,76473745668182069678473425),(20,1777718),(21,1026942225236975816),(29,1282437145588709876344517400990511179273355296),(31,9298244509318241714379),(33,114363102093451),(36,1094496220117393614),(40,36574286124867380446691360),(47,9334975834338937225364),(48,139102181204047),(49,544755278406032920444406988938),(50,515044717463179285298995609736),(51,309521584070535900715876286496),(52,113813011087511),(53,37783211944481459865616416),(57,1040445877024596103),(62,17614116843993930802975454679103848454),(63,34760011924705551143452694),(68,1085497266528428177),(70,133605831139541),(71,9335174022963675136160),(72,66498631664601462463430801),(73,12618090910408166268950),(74,76473745614134474224230584),(79,72845344589573134576918664),(81,36574175444400737622622240),(82,1687606),(83,52174511276858908223245567086349860904),(84,1753174),(87,120960977133715),(94,15705161786),(95,569521335145023207765188395208),(98,1121523315976560841),(110,64986551913254707258335368),(113,8892375604000712237256),(118,8966104026902922125513),(119,16106774586),(122,133605831155925),(125,1058466323519676623),(129,1121523315909451977),(134,129206576603275),(135,7969808679346279465096),(140,122407096840672632358789126),(144,1982578),(145,1026938926232289433),(150,626472622208501129055070486728),(151,123709555286161),(152,1089990971021205705),(153,66800826086393288456257672),(158,1040445326866129038),(166,9187505493132019638479),(176,1008919576698273825),(178,123155772473377),(181,648571676950536217),(191,1085492869622636697),(192,1139534415279661201),(193,1026944423991386257),(194,72845455256526777952116878),(195,194620672491619),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(210,16242262243),(212,11437526291494759424041),(216,11275657350),(217,8855446047466539458593),(221,309521584070576447957808676896),(222,1121528814205984994),(224,9150666051479267909830),(231,128102769434758),(235,2170378777931900061016850704842769),(236,1085497268072161446),(237,11544125578),(238,15704883371),(241,8412728729038447386839),(245,1058470170803470504),(248,1121528813870252205),(250,1139547611231649965),(251,8707655931444491026493),(252,94902890714777104454901799),(258,284361177655804617240852458975203837999482091549876258),(259,96723215802784978410266656),(261,1085496717980852429),(262,76473745663674068514472104),(263,11806208971389213605905),(264,1022601344229814078840305811543),(265,131951059410991),(269,16107610289),(272,1094503917571219669),(273,12765561280206010277917),(275,12081062034),(276,16241819827),(277,720662262109593742),(278,614091710584585833374241325254),(279,981904030141407378),(280,1670883296013762582),(281,1139539913509404845),(282,116009685147786),(286,139102986346675),(288,1139534415615557696),(292,1139547611097399374),(293,12618090910408166268998),(303,1121528813869989997),(305,8929237562002467578061),(307,15705358542),(312,9335137988668561154249),(325,76473450479740094760231119),(330,118210990121095),(331,309514329630174497402702397472),(332,7564079388915934544008),(341,53329938096145),(342,1121528813870399656),(347,1117025214175879373),(348,1139531116678127770),(351,86322065752118),(352,9298276038911934242894),(353,12618009843415447429145),(354,70730683838633239379574991),(355,1013428126947156118),(358,132505044328583),(360,72846451650959024357851345),(363,8412683685340961161351),(367,136355147006072),(369,4612122915974116999197),(370,1966134),(371,1121523315305160857),(374,37783396492986988307562525),(378,896308694488260742),(379,1058466323519627465),(380,76473598076213430681436333),(381,435805674616520401644369838214),(384,916113412467674390415538610231),(385,138548934615101),(387,1121523315976626377),(388,264946977058585754074440089626),(389,12175328513094859710474),(394,8302021236950171861131),(400,1053962173599563979),(402,626470505961059946005140193440),(404,309521584070553912365539541018),(405,1094495670428213395),(406,16644243513),(417,7564011834922329391252),(419,132505044304017),(422,1116975727226069046),(424,1089990971155439762),(426,8707921672962785812686),(430,309514329630138468605683433504),(435,1121529913046376658),(436,11879637135),(437,75264524637605818181296335),(438,9335174031211086225629),(440,1040445877025063113),(442,1094503917571096746),(443,117269494288329120636485649),(444,579421832554398342737652990090),(449,616567590700050080421587329231),(458,4612095886679368613917),(461,8855410050012112601245),(464,7708093146764150929878369727389722),(466,8412692694743064821902),(467,120960977551507),(469,65289410557456870878118033),(470,75264524660127665212891353),(471,37782916774043986778521632),(472,117269494144196338226946082),(489,4125806661722910743014263376384913609589063714),(504,1121528814205984976),(513,127008761258150),(523,75264598474127207284113615),(524,1139543212648169641),(533,1026944424931295389),(535,9187564041576979857568),(536,76473487373228242582053017),(538,16643473465),(541,9335137998015013953709),(542,98967590600758),(543,75264524642103368145567896),(544,1117015867454570648),(545,74961702814824861019668632),(546,1013430876330262673),(547,1035913684591624253),(549,132505983983792),(555,133055739748507),(556,128657693171867),(559,75264635367604908268863694),(562,8929210537655118545042),(564,1916982),(565,119861331779735),(568,70730204160228680669446282),(569,29319845736440270149992480),(571,29319808829438023770046493),(572,1058471271926030543),(573,27506309415048039130251290),(575,62871485144761566481203340),(579,8412728727934975844506),(580,986392234323968155),(581,9335142492817743012045),(586,990878239617589387),(588,1085496716772851885),(597,53329938096153),(598,1085496717980950733),(599,76171292834334579537576138),(600,9335174031211085840553),(604,1121530463943221474),(605,1094498968762245330),(606,9298244509318174744777),(607,8412728729038446862481),(608,9335137998014946812064),(614,118211795427475),(616,15705358563),(617,16242229475),(618,136355885326525),(619,1117024664621220021),(620,13282160193960348811304),(621,277331515939597768003812868140),(622,11621863147636018077725),(624,1053965468308422689),(630,1121530463808970968),(636,601709892008019875145216278732),(640,1139543210836074669),(641,8523382168583667310797),(642,8892398123648451748008),(643,1139544311555875029),(651,1085494518957547689),(652,1058469622188712090),(653,9335079442422691332250),(654,1117024664621220008),(656,9298280542513307295960),(657,1085481323207401670),(658,1062978718233100426),(659,5050894460773731803735194545209366),(666,623990696873566424110374027409),(668,8966176092743297212554),(670,8265082710607321956496),(676,1058470171004977307),(679,1121528812594897041),(680,279794095952418218034696757270),(681,623997044324487282064988283088),(682,1135039063399170220),(693,8265109701964690702432),(695,11275657359),(696,1044962120431968425),(697,1085496718383653069),(698,1139531116342124698),(699,36574286156395326617550880),(700,455612715245090992391564951686),(701,76473745632148873740386504),(704,9187505493131415617696),(712,8412701696994047139994),(713,53199119357155448965939336),(716,13651113095329869389874),(718,98416425255046),(719,1121529913650340019),(720,1121528813870096557),(724,8412701700842472407194),(728,1040455772696862921),(730,9335169527061702992077),(731,9187505493131415257245),(732,1139547611231781084),(733,1040449725315375251),(734,133605831098514),(737,1121529913650462901),(744,9335156008563756302517),(745,14161445043),(746,9150688575525389566132),(747,1117027414004367540),(748,1135041812513849524),(749,9298276039463032750258),(755,8523422700980246069390),(759,76170591763467142023053466),(762,136353266909241),(766,14020088509750865256508),(769,76473450479740094089068732),(770,1085497266461343889),(776,8486470663288824971407),(777,9335174030110903509197),(778,1139544310683238557),(779,15089887040847405711394),(780,8523368657784717525126),(781,8412701704141543784598),(782,1932097572630560800),(783,3547451),(784,37782916774058281973399612),(785,14020088512500852293692),(786,127008761233542),(787,720662262109552779),(789,3547417),(790,1058466322848489614),(791,11806208973588706598929),(792,65289853522526062886723734),(793,14794739135668052885538),(794,1008926723457204320),(795,8929282597998270988423),(796,564567458592767445992035500180),(797,19647221500734295620403217),(798,127007553347719),(799,1121530461929537689),(802,3547447),(803,1040450275608510671),(804,262474119626695491017844785186),(807,76171514204273961841918163),(808,1035908187906162790),(813,3547457),(814,3187043),(815,1139543212648169648),(816,1117015867454570701),(817,34758831188952601950732314),(818,129207784521866),(819,14942313105852063088706),(820,66496823744058005491163275),(821,1040450824424702118),(822,9187564043225576104141),(823,123708951314577),(824,118207634554904),(825,1058459725644046478),(826,1040455773166624934),(827,3187019),(828,8412701699742960402574),(829,601708682971479263127449272524),(830,1040455773166624902),(831,73450951463264434129682638),(832,1040450275608019079),(833,1121523865060966552),(835,111829918476942290041921591),(836,3514711),(838,777500098112323837167787278395),(839,129204025663563),(840,11437499272096421175334),(841,9187568539678377894089),(842,3514715),(844,125908511481958),(845,97025189417681388663668792),(847,8412692696942356586638),(849,114363102224523),(850,1044962121573064870),(851,1085492868750647503),(853,1080944184179867760),(854,702641815480746012),(855,1116991675178483832),(858,128107534688406),(859,132506252443793),(860,1053922586415644778),(862,134706416558269),(863,1040450275608436886),(864,8670987641972084301962),(865,9335137998014275797193),(866,1139543212648243401),(867,117657945956491),(868,623993417178057513059625566343),(869,1013428677374484683),(870,1966314),(871,614091105974079552172769075408),(872,1121528813870399654),(873,3416435),(874,3449203),(877,1058470171206344843),(878,1139547610023682201),(879,1085495068646301872),(880,8412728726288862544029),(883,1121530462130823314),(884,1013424279126278301),(885,9335137998015349202993),(886,53199119357152700186869899),(888,981868287690743863),(889,11585118278274758623261),(891,74962330121229603585056975),(892,73450914556265487358607560),(894,1026942225639629000),(895,120406926213184),(897,12416606354),(898,5608458770086332391440),(899,702645114417717281),(900,42041582022542434195056071352195342540),(901,240186966941167111731060932625),(906,9335174032310597722319),(907,981863890114265121),(909,1058466323049865370),(913,309520072249192106574746091552),(916,1008892088638775320),(918,810742502202212376),(925,1139547611231772903),(933,103371201321300479883870230),(936,1121528814205796553),(937,1139547611231772898),(943,9335137994166656237728),(944,75264524628593670587252920),(950,129206643695786),(953,129207784546474),(954,8855446079355061403737),(956,80273610948662),(958,98967590600762),(960,118207634554944),(961,927821796849270862),(962,74961665921321318558793817),(963,981864992377716826),(965,1008886590141939808),(966,596758433233301089616807788576),(968,98967590600768),(970,9335137998015148269772),(972,9298280541963685781730),(973,1026919683100868776),(975,8523413693231168536710),(977,1134987379708313724),(979,1094503917571063974),(980,1094503917638443174),(982,12987070831177367224352),(983,1013430877136027850),(984,995415378779332754),(985,1135030266030686301),(986,8892375604000980631728),(987,1008926173768163386),(988,1139543212648366256),(989,12765664863547799822362),(990,131956428505135),(991,9150670557827942711496),(992,9187564045425672847533),(993,1139547611231781052),(998,73450914551752541345202310),(1006,12617969311017995788313),(1012,1117015867252219962),(1015,309521584070549424160954171448),(1019,12618009843414642122777),(1024,113813212414094),(1032,1139543211977072800),(1044,129206173704365),(1047,1540347076943732806),(1048,8892357580805170086086),(1049,16108044494),(1051,127243907094933251748798519),(1054,113648177610738079072419930),(1055,1085492868750647441),(1056,11806925099258993901600),(1057,626470506366937860168507170961),(1059,8634040080387332194393),(1061,1139547609620979900),(1062,1085494517279621265),(1063,9298167937122211668057),(1065,12987052816778924843040),(1069,1139540462124204220),(1077,36574286124867380379582496),(1081,1035926881885814886),(1085,11807033183448947097632),(1086,1139547611231699154),(1088,9335169459979681013789),(1092,1090001416650145997),(1096,990912328639283339),(1099,614091105937177056826095231183),(1102,8264843959346414444571),(1103,1026944424595398801),(1105,75264524642109967430238414),(1106,16108011726),(1107,125359158403281),(1108,113813010628689),(1109,4888625262593950509262858871750796),(1110,1966310),(1111,9150621011629736509529),(1112,8707921672962785788108),(1113,284755528881373903497283764246),(1114,1135028616763613340),(1115,3449209),(1116,3088705),(1117,139103657795805),(1118,26297162157928486757777430),(1119,1094503917638443206),(1120,1026940026482163865),(1121,1026944424327389329),(1122,5132046385739734056614862401945740),(1123,1008923428546789520),(1124,36574286124865180886564896),(1125,3088695),(1126,134704738541736),(1127,3383611),(1128,1094498969366208720),(1129,119860592590895),(1130,1058466873409683663),(1131,1139543212648267957),(1132,8523368657784785199302),(1133,15435563055),(1134,69823878775441777262977166),(1135,1026937277300465809),(1136,8412670174545636294795),(1137,8670996655768945770638),(1138,8855419025868775497821),(1139,1121528814205984944),(1140,1080949679992578107),(1141,1139544862318485692),(1142,1026944424863801489),(1143,16108044518),(1144,11437526296992653131814),(1145,11806479192865622130736),(1146,75264524642109967228846280),(1147,118211527385238),(1148,3121495),(1149,1117027414004408500),(1150,139104596893867),(1151,2629947),(1152,15705358394),(1153,995363693812990016),(1154,1139543212648366288),(1155,1139544311152943261),(1156,8412728728488691105946),(1157,1139547611231117459),(1158,123709018415257),(1159,1116978473857392668),(1160,1085491219751624864),(1161,9298276025712023183453),(1162,13688047119174080364604),(1163,3514721),(1164,2892097),(1165,1445708812874547232),(1166,981897982156300435),(1167,1099011913835552919),(1168,1094503917571219657),(1169,3383643),(1170,9150666051479267770541),(1171,12802558334100885135386),(1172,76473450479738995382894798),(1173,1044962122311327951),(1174,80273610948672),(1175,8412728729038447321295),(1176,9335079445721628926112),(1177,1040449725382910154),(1178,9335079445721024561305),(1179,1139536065151606984),(1180,65894353330339971014918343),(1181,139103053766856),(1182,1026944424327389391),(1183,4464634531228745654297),(1184,3383607),(1185,8892398125847945208020),(1186,309519768837001462063827255318),(1187,4624926718781908451817054773846159),(1188,1058466322915647630),(1189,9187523509180333392056),(1190,871585958027008451779867836448),(1191,9335151509361906786461),(1192,3383639),(1193,3088727),(1194,96718529974000387191210001),(1195,1139536064883155144),(1196,1117010365533331510),(1197,1044962121573015718),(1198,3416445),(1199,136354475016249),(1200,8412710712440176369806),(1201,123155503333409),(1202,1139547611231617208),(1203,1589806406616612896),(1204,80273946034240),(1205,1117024664621293736),(1206,8486475169637500305608),(1207,1139547611231699122),(1208,1117015863091470423),(1209,1094504467595583658),(1210,9150283194377475915866),(1211,9335137994166656278737),(1212,3416411),(1213,284754017687192385712879280150),(1214,1117015867252736089),(1215,9298172437973059895374),(1216,1139547611231748312),(1217,1085494517682217105),(1218,12013871250),(1219,11806208973589243494429),(1220,75264598429080764441837767),(1221,1134992872366907451),(1222,623994324019996184319509495980),(1223,37783212025555599678210098),(1224,13824950319),(1225,1687616),(1226,72846451628441024945823924),(1227,1085497268072366249),(1228,8855450584058294812829),(1229,118761685950611),(1230,1085491218744606873),(1231,132505111175335),(1232,9335169526511208628397),(1233,188022327369750),(1234,98968060395691),(1235,136355548889145),(1236,72543814295617704243101838),(1237,34760233285634986286137366),(1238,1139539913106628796),(1239,128657893621807),(1240,15705309280),(1241,8412728725739174199456),(1242,9003105606939157643476),(1243,129206173802669),(1244,1135039063399211180),(1245,7969808677697011941512),(1246,136129065463174158265326177157794008154129),(1247,11806208971939372072977),(1248,287236849089221411937397956634),(1249,3383667),(1250,3039553),(1251,1414224295265525810),(1252,16644513965),(1253,101716705247376),(1254,37783211921949166198521888),(1255,1026942225773822109),(1256,2842935),(1257,3039543),(1258,1139543212648317098),(1259,72544293924475519219761333),(1260,1139536064614637756),(1261,3121463),(1262,1085494517749383337),(1263,75263159357832243644145800),(1264,13872496542212319518776),(1265,96718677800160054364004384),(1266,564565645203929936007949082760),(1267,1117021357562339383),(1268,8671005660219421343883),(1269,127008090284167),(1270,936862532081139847),(1271,13651153631026661179442),(1272,84122774093878),(1273,9298140911124588765262),(1274,136349642858551),(1275,138548934582330),(1276,123709823778961),(1277,136355146301483),(1278,1139544312226996437),(1279,1085496717645291693),(1280,1085485721589465289),(1281,8929215044004330766538),(1282,129207784136843),(1283,1058466322848465038),(1284,123159127523375),(1285,11807033228531675299872),(1286,1121528814205788361),(1287,849303339624973870246088081440),(1288,9298280541962477576307),(1289,1139544862318485724),(1290,13651108582383788974135),(1291,9335079442422691348680),(1292,128657894522976),(1293,8929282601297611768013),(1294,139104060407989),(1295,11585073225236054728730),(1296,1103514963975757970),(1297,981899631557959818),(1298,626472622171585122908642083016),(1299,1058460275534569670),(1300,1589803657770450986),(1301,1085497268072218825),(1302,1135030266232520905),(1303,596758433233301089616807780384),(1304,9335174031210683383981),(1305,8892357587952868163744),(1306,702614872478982169),(1307,1085491220020134095),(1308,103915862712458),(1309,1040455769877454919),(1310,131951059542065),(1311,75264598447103409489789108),(1312,9150666051479267508390),(1313,1917158),(1314,7969682573058819367047),(1315,129758144512172),(1316,972895730905194646),(1317,1094495120404332698),(1318,1040449725315760270),(1319,1094504467595583665),(1320,136904768463029),(1321,702630265642000443),(1322,1589833896957722674),(1323,9187573052624592257192),(1324,72846193315469501341966475),(1325,9187573055923731357912),(1326,846818694760842776950768074774),(1327,76473450448206100000374941),(1328,623997044361412295409798979784),(1329,76473450461721297466007696),(1330,128103306305670),(1331,1026944424662982860),(1332,9335169527061702738093),(1333,1026944424058880157),(1334,8412728729038313152669),(1335,1121521666642092236),(1336,37783396492986988307603485),(1337,124806650757288),(1338,76171182131347190535807180),(1339,1026919682631073959),(1340,9187564043226247192749),(1341,1026944424931451080),(1342,9298249016208954138736),(1343,13872496542762007986201),(1344,15436726319),(1345,123709555343511),(1346,13651113095330674655303),(1347,114857140314784724117061689),(1348,9187577558973267247304),(1349,1013428677710078103),(1350,114363102445719),(1351,8412710711340798935190),(1352,1085491219147604166),(1353,103367622207080622914215958),(1354,68917073721255861844885649),(1355,1085492869623087313),(1356,9298280542513307254996),(1357,123709555318944),(1358,11437499272096421175318),(1359,139104060383445),(1360,139104597278893),(1361,977398780709625990),(1362,29319845722916825407553568),(1363,1053941280395296874),(1364,932353985255489675),(1365,1094495120471548054),(1366,8412683683694915035271),(1367,133605831188693),(1368,1094498968963555482),(1369,1058466322915647686),(1370,1013430326775750810),(1371,1139547609419391129),(1372,136905573990569),(1373,118211594494102),(1374,66496823744058005826723980),(1375,127007620407462),(1376,1099011915513651410),(1377,15705358383),(1378,8671005660219488985293),(1379,1139547611231748280),(1380,36574286084320138514333728),(1381,113643639274792352479641625),(1382,810742502202146832),(1383,109412682498185),(1384,1121528813870252208),(1385,1544788004408262688),(1386,1026944424662892697),(1387,132505110650929),(1388,113647919311233919278841905),(1389,1085495067438088337),(1390,127558852821160),(1391,1040449725517127830),(1392,12765709902292852490266),(1393,1094502817254269129),(1394,1094495120404390089),(1395,900821639964467334),(1396,8966135551550423122054),(1397,1139539913509298381),(1398,114363102445713),(1399,16711983320),(1400,15705161775),(1401,1544765462205054998),(1402,64382089016960390979043464),(1403,8634085111984552419361),(1404,36574286205931623916429337),(1405,1950089428668399638),(1406,8486466158589753508040),(1407,72543223797119520225738892),(1408,118761685926041),(1409,8892357587952868188320),(1410,1139544862318100653),(1411,9187406391946964574286),(1412,133605831123122),(1414,9187577554025263595719),(1415,12765664862997775466522),(1416,1139547609688113333),(1417,75264635367615354703216865),(1418,56825306493165181198278795),(1419,1058466873409659027),(1420,1094495670428688586),(1421,123709823844505),(1422,1884366),(1423,1058466322915647623),(1424,1058466873409683661),(1425,1121530463808970936),(1426,118761685926023),(1427,1139539912234213546),(1428,1085496716705767594),(1429,1085496717511073962),(1430,123709823778849),(1431,9335137995814782705837),(1432,9335174030110903435433),(1433,1121523315976634537),(1434,1121520017039089872),(1435,123709823778905),(1436,1139547611231650008),(1437,1026944420635943057),(1438,1121528812259319953),(1439,9298240006267967611082),(1440,1085491219751624857),(1441,1697892797673570336),(1442,83568722706455),(1443,8966135553199758000274),(1444,139103322177693),(1445,9335137998015349260457),(1446,1139544862318362829),(1447,68917073743773863135936665),(1448,76473450448211049077776560),(1449,12765583798204147130397),(1450,1044962122311016615),(1451,1094503917570711699),(1452,1121523315238314134),(1453,1139544312227045589),(1454,3039579),(1455,15237528551830545948698),(1456,11843327642267988451354),(1457,123709354016928),(1458,132506990280809),(1459,13023919262985399754778),(1460,8892357563211104788625),(1461,16107814959),(1462,8634058125577939419334),(1463,1116971876787626000),(1464,995415378242396298),(1465,12987485177736650776608),(1466,76473745663674071132086487),(1467,1121528813870317752),(1468,9187573055923462799573),(1469,76472675437228434505547921),(1470,12685041810),(1471,9335151511563212128460),(1472,75264524660125465249964237),(1473,16309420259),(1474,8966158070098450620623),(1475,72845418363038630533013646),(1476,1040449725315334227),(1477,66498483964537087903039633),(1478,32040297801453765893636102),(1479,55617266144289887205113992),(1480,9187573047126564462797),(1481,15705358400),(1482,596758433233301074223644999712),(1483,76472675473257231524511897),(1484,127000640020519),(1485,1139544860908748956),(1486,1121529912375025817),(1487,113643491624268673533354039),(1488,9187573055923462873301),(1489,1139536065151492249),(1490,1139536065151049873),(1491,9150395803062139101241),(1492,810742502202245148),(1493,8966203116541158547657),(1494,65289853400915678606860438),(1495,66498779238544706291048588),(1496,1080962878159519856),(1497,1085496718383489169),(1498,927827291655487521),(1499,111829881506892948957519927),(1500,1121530463943147736),(1501,1026919682966642856),(1502,1121528813870227632),(1503,65288156192370657376403591),(1504,9150666051479267508358),(1505,73450656238788712510881960),(1506,1080947480969617441),(1507,9150512885652569923662),(1508,1094492921246458006),(1509,8486186877131357364311),(1510,1121521666105204940),(1511,8966176092744169758924),(1512,9187573052624995147992),(1513,1094504467595583690),(1514,1135044011537080521),(1515,8855139800492855271457),(1516,465519862336850895076083253388),(1517,1058470171944542346),(1518,9187564043775399035049),(1519,1139543212648317100),(1520,8264843959344669401113),(1521,9335169527061367455956),(1522,9335169527061703041229),(1523,623996742166823858302160109778),(1524,74055635715979087561023695),(1525,1040450275608486038),(1526,132506990485703),(1527,74961665925842512922214550),(1528,127558852821031),(1529,596757829619378413292138127536),(1530,8670987639219748421766),(1531,8855401009271242760281),(1532,963853889651286074),(1533,1139536064882999453),(1534,9298140883638609731611),(1535,132506990485680),(1536,72846193360509896332935321),(1537,8892357587952867737753),(1538,8560329705974532849870),(1539,8486484144393913065499),(1540,1666456664415027250),(1541,626472622208528154501326790873),(1542,128658297274458),(1543,1139540462862213293),(1544,1121521666105114777),(1545,8892371098751414689994),(1546,9335169527061367455961),(1547,8670996655769617293516),(1548,8929264583050610270409),(1549,1085494518957547718),(1550,9150666047630171045977),(1551,9335137998013805723792),(1552,623997044361412295409798979800),(1553,1058460275534078091),(1554,123155504037921),(1555,55616380669045303061651592),(1556,5132014178744612506526785484234889),(1557,1139544310817661106),(1558,129207382007947),(1559,8892393620597372199057),(1560,56825306493165181198278796),(1561,103),(1562,97318256050320),(1563,1139539913106604205),(1564,1139543211641249949),(1565,11806479192865622130720),(1566,11806479192865622065184),(1567,1053968766440915078),(1568,1139539913509396685),(1569,128653061382168),(1570,1139539913106366621),(1571,9335169527061703123170),(1572,74962367019223544285446278),(1573,614091105900292572028834799814),(1574,1884224),(1575,1139543212648317117),(1576,76473450479742294387392700),(1577,76473450479742294387597524),(1578,15705161831),(1580,5050916748228279694518374927654944),(1581,1008889889078911009),(1582,1085496716705276043),(1583,47153494035810483368894497),(1584,1139543212648112304),(1586,1026944424864284817),(1587,1080925489058750487),(1588,71032804604059206840533146),(1590,1040450275608494287),(1591,1139536065151565969),(1595,68917073739274662092333259),(1597,1058456974986141834),(1598,8892371093803142553798),(1599,138552290541615),(1600,123709555343393),(1601,932333094131908747),(1602,1022612225890252600466699935773),(1603,8855121781696299016225),(1604,8634098657974585278602),(1605,74962256293708266441162890),(1606,1058466322915647649),(1607,75264524642109967363121304),(1608,8855369480777396961392),(1609,1080927140004159539),(1610,79),(1612,9187573055923462799541),(1613,1058470171273437386),(1614,12765583798203610259485),(1615,1053963823470985419),(1616,103916265373852),(1617,131956026753114),(1618,1008919575892967457),(1619,16913121404),(1621,1917134),(1623,981870487184031777),(1624,128657491869786),(1626,9335079445721964552407),(1627,76473450461725696653500592),(1628,995409880751382726),(1629,72846193360509896199102668),(1630,8892344072755133939872),(1631,8892357587952935330001),(1632,12654984380961251581974),(1633,76473745654670720771915854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2390302 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x562585c02d177d 0x5125dfc07101be 0x2402980d1048a 0x9161eb810881a3) (w 0x27b262bc30f0cc9 0x159c43249ed8032 0xa7410081f698c7 0x1a9c62541f78542)) (q (w 0x9161ee82449897 0x14ca4dbc9b70a49 0x1632635c31d0d46 0x1322638c33b0682) (w 0x13a54acaef152a 0x10c18880570d46 0x270c4f7404380de 0x1be4a2865307de))) (q (q (w 0x169a188cb4f098d 0x562351cb7d09aa 0x179a577c11d00da 0x27ec18445e780ea) (w 0x16f2184c7f91126 0x30ea5a7c62507fe 0x29cc3684c739232 0x200415d4c7594ee)) (q (w 0xb1449086fc98f3 0x12416a835b11b2 0x1a9c4538b84858b 0x17c2162c049058a) (w 0x31ac0ed435b923e 0x17041ad840491b3 0x247e15d835b876a 0x2ca4187849903b5)))) (q (q (q (w 0x14545ee492186fa 0xf0c0728ade8a2b 0x237403c8077031e 0x5cc5774b8589be) (w 0xb5434c8c7897bb 0x31e65a987688d33 0x1002586cb0d0801 0x26265e682bb1312)) (q (w 0x12ee20084f30975 0x169c27980b10811 0x17a425d4c978b46 0x2f2c43244bb992e) (w 0x2d5c50281289797 0x32fc4d94ca9899e 0x29ec6014cad9606 0x106c3854c03933a))) (q (q (w 0x2442132c16d04ca 0x303c60f441b997a 0x29a2385c53f0cbe 0x942607cc1f0a02) (w 0x10543ee4c1f84c2 0x32ce5a88a128fbb 0x180a4b0c9610991 0x148a32fc65f18c2)) (q (w 0x7242b84c618596 0xdee1bd8a268393 0x1d622b8c5a10525 0x156c3a44cbd822a) (w 0x2a5c662c739197f 0x1d12663c743127a 0x15842af87391826 0x16142b983370e8e))))) (q (q (q (q (w 0x33262b180009827 0x332e16a8a270e8e 0x332c666cc950e71 0x25742fc85370f7e) (w 0x304c27f85df0dca 0x299c211840b0bba 0x17e620e8cc70e86 0x1ce43a282d5144d)) (q (w 0x155c2ad85590e8e 0x299c66385f90e92 0x1d122fcc41d0e86 0x2fca372c7470abe) (w 0x69437b867506d2 0xc3446e84250b1e 0x107449e86e51266 0x1bde3a18a670e72))) (q (q (w 0x237419a81511605 0x107449e86e51266 0x2fce3a18a670e72 0x10945f98b850381) (w 0x1ce420e86e505aa 0x225a0e0c6f70242 0x15643a446e5856e 0xc3c49987450dca)) (q (w 0x109439c893d0382 0x70620e874314ce 0x1b3a2acc5590e89 0x1d2454b82b70a82) (w 0x1d0c53384250ab2 0x15045274559883a 0x1ccc61e87348d9f 0x16bc2ef86ef0cb6)))) (q (q (q (w 0x1b3c090812d0e9e 0x108c2058b0302b6 0x15cc27f84250e9a 0x299c2a085890402) (w 0x15643a1841d152e 0x4842d785f8825b 0x24dc53d874f058a 0x1d0c211812d08ce)) (q (w 0x32fc2ac84250e9a 0x15843a3412d8382 0x1d12096c1c1025a 0xac452c41c19866) (w 0xf941ec85a68ab3 0x33341c38c6c8bf3 0x20e0c12d0382 0x7043a486cf8aba))) (q (q (w 0xa045438c3a8383 0x161429484f68dcb 0x13cc2bf852e8def 0x6c404e81db0dee) (w 0xd7c0c28983159e 0x2bb462e807300ea 0x1ce43a381858716 0x15a42b187490e8a)) (q (w 0x15fe397855d0ace 0x1252397c7a70241 0xf8c06847a781a2 0x247a068c11d092a) (w 0x17423f491f979a 0x2bb21bfc37f1002 0x296646f82bb0592 0x1ca23a9c7530241)))))) (q (q (q (q (q (w 0x15fe0ad8c5b0afe 0x7e610f81f90d21 0x1d22394c57f0e69 0x12143844a8798ce) (w 0x1d7c65a8b028e13 0x2044192875e959f 0x24dc6004325890a 0x222a5c2c99d0ebe)) (q (w 0x24425f9c8390aca 0xe1c20d4c018816 0x304e1c3835e8837 0x216a2d5c5ab0241) (w 0x13da633c58917fe 0x19fc0904cb596aa 0x32fe17884fa8cff 0x32fa2dcc0490b71))) (q (q (w 0x125c3844cbf8a1e 0x7c464c8c748e13 0x3542bf8b449933 0x24b40b7800e998f) (w 0x133c16886f89997 0x2f9c2e48ac0999b 0x25ce4b981208b93 0x142667c4cf0b85)) (q (w 0x482160c2c113e6 0x89409043bf877e 0x171e2e38120844b 0x4822d2c5a50241) (w 0x169c09045a38b46 0x133e26781208b4f 0x17622ebc58f0bad 0x163c0d245d98b1e)))) (q (q (q (w 0xf362c783cc834b 0x4822dfc5bf0241 0xed409045c58b8a 0xee61dc8120876b) (w 0xf1a1dec3bd0241 0x163c1e543c78b1e 0xf3e2c783ce8797 0x4821e2c3c50241)) (q (w 0x163c11443c38786 0x17062e081208453 0x2882525ca4b0241 0x163c2694a218b1e) (w 0x23ee2c788fa89a7 0x48254cc58f1531 0x2d6c0904ab19562 0x2e465c8812096b7))) (q (q (w 0x2f8a5f3cbe70241 0x2de40904be38b1e 0x2e865d0812096f3 0x482283c5070241) (w 0x22fc0904bab9756 0x2abe5578120917f 0x482584cb090241 0x163c61049fd93fa)) (q (w 0x296e52d81209843 0x30625e9cbd30241 0x2dd40904c198b1e 0x1a36346812096eb) (w 0x482501c58f1405 0x163c5ea4bd197a2 0x4c62c7813097ab 0x286a4dac9b50241))))) (q (q (q (q (w 0x163c60a4a1b8b1e 0x8b61168120982b 0x48207ac0f50241 0x163c34940ed81da) (w 0x88611081208d27 0x482195c32b0241 0x12bc09044b98972 0x14862c78520895f)) (q (w 0x48235ec58f0d79 0x163c2ea44f989f2 0x115e2c784568bab 0x482468c8d10241) (w 0x176c090496f92de 0x1be637c81208bb7 0x29f2534c58f14d1 0x1f0c0904a7d8b1e))) (q (q (w 0x23604681208f87 0x482563cac70241 0x2b9409045bd8b7a 0x2b8e571812095cb) (w 0x4824b2c9650241 0x2d1c0904a4f949e 0x1cee39d8120968f 0x98a20bc4170241)) (q (w 0xdd409042638b1e 0x2e0e5c1812086eb 0x2fa2560cac10241 0x30ac0904be98b1e) (w 0x311e2c78c469857 0x16d2444c58f1111 0x312409045b58b1e 0x18de2c786369893)))) (q (q (q (w 0x482024c0490241 0x32140904b199632 0x19ee33d8120990b 0x193a2cfc59f0241) (w 0x163c5f2464f8b1e 0x2f0e5e1812097cb 0x48243ec87d0241 0xdb409049819302)) (q (w 0x12c6258812086db 0x122a3d4c7a90241 0x163c1a8448b8b1e 0x10c62c7843086a3) (w 0x11921b3c3670241 0x7d409044658b1e 0x242e485812083eb 0x482518ca310241))) (q (q (w 0x28fc090420d841a 0x241e4838120947f 0x4822e1c5c30241 0x295c09043838706) (w 0xb16162812094af 0x48230ac6150241 0x163c53045398a72 0x2d5e5ab812094c3)) (q (w 0x48264bcc970241 0x32a40904bcf979e 0x1a8e35181209953 0x303a4c4c9890241) (w 0x2d3c0904c0f8b1e 0x2ce659c8120969f 0x4821adc35b0241 0x2aac0904ae995d2))))))) (q (q (q (q (q (q (w 0x2f265e481209557 0x302a5dccbb90241 0x12ec0904c0b8b1e 0x1f363e681208977) (w 0x4822fcc5f90241 0x16e4090491f923e 0x326664c81208b73 0x4825cecb9d0241)) (q (w 0x17240904ccd999a 0x48666781208b93 0x1c42160c58f0581 0x12fc476458f96de) (w 0x23a647487f4897f 0x17fa0b5c16d02d5 0x142413348ed8a6e 0x13743794b6f9066))) (q (q (w 0x194c4a08a9c89bb 0x182c2a585d0999f 0x21722e8c1a30c1a 0x2d4c3b74cd191e2) (w 0x5b42bf4cd390da 0x335e24b866099ab 0x1c3266cc15f0f8d 0xf5c5014cdb974a)) (q (w 0x5e41964cdd88ba 0x5d408f848699bf 0x336666c875499c3 0x1cc425587d10936) (w 0x58c66d87d099c7 0x336e3e387d502ce 0xaac3e84ce599c6 0xaae67287550936)))) (q (q (q (w 0x2bbc1d580c30ef1 0x23142ae87da95df 0x2bbc4f8806d00a6 0x1e963ea8bfb0f4a) (w 0x2efc06f81390755 0x4e63ea8bfb0f4a 0x56404c805313e1 0x1c3401481388757)) (q (w 0x338c67287550556 0x2af43bc413982b6 0x2140368071057e 0xaae2ad87da810b) (w 0x1e9646f87cb107e 0x338e3ea8aef819a 0x27c421e81c5020d 0x52424a828d051e))) (q (q (w 0x338e042809719c6 0x4d409d89d91489 0x14c4f88159057e 0x2163ea808519c6) (w 0x41c30581c51199 0x4d409d89f1148a 0x2641d58053057e 0x1f5a042c085013a)) (q (w 0x230455184fb0aca 0x4240df81cd00ba 0x30c613843d0282 0xafc3bc8b7b172e) (w 0x1b403887cb13e2 0x2163ea808500ea 0xafc5bd8b970879 0x56c042802d005e))))) (q (q (q (q (w 0x336c3aa40858272 0x33643984085810a 0xa40c04139810a 0x1cc43e3816d0fa2) (w 0x2d22042c139010a 0x1f1c0b787d10052 0x1f1a09cc0850e1a 0x1c3409c875502c6)) (q (w 0xe641554085810a 0x14d43e580290992 0x2140af8731097e 0x1f440b1870d02b6) (w 0x1f543aa87c702ce 0x56c4f881068273 0x73409a83aa839b 0x4e40ad809900a6))) (q (q (w 0x30c5df87788757 0x12544f84535826a 0x1f540888107114e 0xa4a466c13902b6) (w 0xaac3e549d983da 0xeac57788cc8557 0x1de21d5c1390faa 0x30c466c06d00e2)) (q (w 0xeac03681cc9547 0x73609c83ab1546 0x56c4f885350211 0xeae09c80530052) (w 0x25c4dd89d91861 0x56c4f8806d023a 0xeac0148139010a 0x26207cc1cd01f2)))) (q (q (q (w 0x3341d587d50f4a 0xa40ad80f90212 0x42406188cd0272 0x4e4014815b01f2) (w 0x73603a80a481f3 0x9ba1d5c5630fb1 0x2cec09c4535847e 0xcec04d47a58faa)) (q (w 0x170421e82bb03da 0x1f542d386a3048e 0x23e4049424796fa 0x17c43ef834d0c46) (w 0x1f3c3d882470d7a 0x12540298467139e 0x3844f880db0152 0x34c07f80fd01ee))) (q (q (w 0x1f5413d82bf02b2 0x4e404287e102b6 0x3e4017802d0062 0x2163d287d1039a) (w 0x56407b8b1513e1 0xb409c815b057e 0x21604281cd01f2 0xaaa07bc55b0f95)) (q (w 0x5bc3e8817f0622 0x4e40ad87d50f8e 0x3da07ec0850e1a 0x10ac3ed890d0702) (w 0x1f1c0b787d102fe 0x21438681390faa 0x5a43e3408581fa 0x4e43ea889f0e1a)))))) (q (q (q (q (q (w 0x3de01480850e62 0x1cc407b84ab0fa1 0x14dc1d74085810a 0x25742fd40f78402) (w 0x144c34140fd8caa 0x24a465540ff8a2a 0x275438489b08273 0x319c09c8bbb0d4e)) (q (w 0x265c2e385c509ca 0x203209cc5bf09aa 0x5942b18893145e 0x28ac00089d517f6) (w 0x319c35382151776 0x171c2e284e50b5a 0x12a42df84d5132e 0x7b45a841398272))) (q (q (w 0x16120e6c1f50f86 0x163a123cae315ca 0x21ac2bb85f506de 0x257c3c642ab8822) (w 0x161427f82ab100a 0x13445598bf30557 0x20e215fcbed1456 0x9744c9434d8ad2)) (q (w 0xd34504816510d6 0x91c05482bf0d4e 0x59400086090b5a 0x27f45ff821503da) (w 0x121424884670a9a 0x203215fc1a112ae 0x21ac12e834d9992 0x332444943819362)))) (q (q (q (w 0x18242d68381087b 0x2eec0f6816513aa 0x6840cc819f042a 0x121424884670a9a) (w 0x255c2a680a917fe 0x255c12382bf0342 0x2682123c54d0342 0x91c30682bf83da)) (q (w 0x10442bb43818a9a 0x2c640548a1905be 0x2a5c29e84ff02ca 0x161c1b286a7107e) (w 0xe044b98bff0a02 0x2a840f681e70b5a 0x684123860d1872 0x6840e6854d13fa))) (q (q (w 0x15343a841cd8a9a 0xb7e1cb8c2e848f 0xe0600085690491 0x255c2898585114e) (w 0x922255c54d0342 0x99c2c383490bd2 0x7b40f384d313aa 0x7342a6860d0b42)) (q (w 0x29a2255c4ab1542 0x13560e684ab057e 0x27ec12e81f90535 0x9cc322865b0002) (w 0x1782272c21f0c3e 0x2d4412e8aa10b5a 0x139466486ef1126 0x161c27f827b0342))))) (q (q (q (q (w 0x12ac53481ed0a9a 0x1fca272c34d039a 0x139627285779992 0x2b243298b5f0ff1) (w 0x42c4be899303ee 0x44c0a58153064a 0x6640cf826f0a36 0x140414581f304f6)) (q (w 0xfa42d681e71816 0x2ffc2da82bb07b6 0x684272854d1966 0x7342558a6903da) (w 0x42b485f48297 0x5862b4816083e7 0x7cc0a5815b064a 0xaec1ed80010802))) (q (q (w 0xa2c60584f31966 0x14042c384e50a5e 0x7b40f384d517fe 0x12ac2da8a69051e) (w 0x52e2a681a1039a 0x2f434389d31539 0xd410a86051962 0x42c08880d30026)) (q (w 0x6640cf826f0152 0x1b8c049883c8027 0x2a7432189410d12 0x4c4b1897d198e) (w 0x2bc2009c0a902b6 0x183c09f84591062 0x7b40f781650002 0x6845ff8bed042a)))) (q (q (q (w 0xd6158815b0a9a 0xd205ec28f0021 0x67c00982b10bae 0x6843af814b0a9a) (w 0x2f45f1401382b6 0xd6158854d14d2 0xe4404440bd8296 0x175c15d894f02ca)) (q (w 0x2262a681a1033e 0x44640988810edd 0x736000860515e1 0x183c4a781ed02ca) (w 0x2f404483e707d2 0x6843af854d0026 0x8540e6401382b6 0x1d7c2a6894f02ca))) (q (q (w 0x4c2d6815b0342 0x52c0d0875f006a 0xa3c534401382b6 0x16340f68a68806b) (w 0xf7c66b82bb05fa 0x2a842a681a1114e 0x4e0cf801311f6 0x2260b2860502c1)) (q (w 0x1e543af80bd8002 0x7b40f385010eda 0x6840098a69051e 0x236a009c54d02b6) (w 0x5bc15d86a71456 0x318a0e6c6090b8a 0xc9615d86a71456 0x1a9c51585670e39)))))))) (q (q (q (q (q (q (q (w 0x329419281cd0576 0x18242e281a1192a 0x127c00080130a9a 0x319a0e6c54d0c1a) (w 0x7340b243258a9a 0xc9610a8324839b 0x125c15d41cd839a 0x2cbc13882668723)) (q (w 0x2a5c26483910982 0x183430485c5039a 0x56c0a5854d0342 0x2a5c2c441cd8026) (w 0x15340d08b5b07cf 0xa3c0f680010112 0x4e2a68013039a 0x7b4147854d0179))) (q (q (w 0x56c0d08acf0113 0x1ad45f68a8c817b 0x171435387bf0b0a 0x18343048049058a) (w 0x7362a681a114d2 0x4e0a58013017a 0x29a45a3853309a1 0x2fec022804703b2)) (q (w 0x164113814502b2 0x15340d0819f023a 0x1141928164808b 0x7340cc81950362) (w 0x7ca022c15b0296 0x4c2a682150c0a 0x17c31c8142817b 0x2f40b280c30236)))) (q (q (q (w 0x4c4fa82550342 0xb344c9405f82b6 0x5940b78c3917f6 0x4c4af81a10b1e) (w 0xb42c98128817b 0x2f410a8bbf00e2 0x52c02f80450006 0x116009815b13ea)) (q (w 0x25c04d803110b5 0x153410a806d00aa 0x2fec0ec88da8063 0x5bc08e8059028a) (w 0x6c4018858f02ca 0x37c06d81950002 0x15340d08199008a 0x56c009895f13ea))) (q (q (w 0x56c0d089f5170a 0x18144c940318026 0x2e14088816504ba 0xa3c0ad854d0342) (w 0xc400989f503da 0x1d5c0b387ec8027 0x25dc04740318fc6 0x224022c15b085e)) (q (w 0x99a02ac0130342 0x85432f860511ce 0x4c02a81a102ca 0x144c16f40558a9a) (w 0x1645fd8c3880b3 0xe0202cc54d0342 0x17e61c849f1822 0x1540d0816d0e52))))) (q (q (q (q (w 0x28344c940898026 0x15404481a117f6 0xd32047c0130a9a 0x154044808f188a) (w 0x201402f8c5a8113 0x68402a80590112 0x68400980450026 0x1160cc82ac8027)) (q (w 0x30e40d0824717f5 0x134c494826680ab 0xd24147854d0f86 0xc51140598492) (w 0x6940ec88290362 0x164473804517f6 0x664124834900aa 0x15343e1814b0342))) (q (q (w 0x99a02acc39051e 0x7c45fd8795141a 0x30e424f8055114e 0x306a02ac54d0342) (w 0x15401a405997da 0x28ac3538af0806b 0x6845218a5f0002 0x153414780350c2a)) (q (w 0x159c517880a80bf 0x2264b98a810d4e 0x224047c5671115 0x197c5dd800112e6) (w 0x6840cc819f00be 0x16b430a80550026 0x153414780350c12 0x261c13f8b60806b)))) (q (q (q (w 0x1da440687f3022a 0x30cc3f8405590ae 0x2dbc54f86a680bf 0x162428f85610492) (w 0x8041e9888b0b0e 0xa7c12b825904ba 0x233c36a8653130e 0x21c413f8a1f0c96)) (q (w 0x301c3b3880b0f1e 0x77c0d085f71866 0x52c01a80130a9a 0x200a02fc05f043e) (w 0xe4c0084089997a 0x16840d28c510c1a 0x684022850907e2 0x12d43f640bd8a9a))) (q (q (w 0x16b43038467196e 0x196445b89170bc2 0x10d43f1829d0cae 0x7362c384ff0ff2) (w 0x12d40ecc89d10a1 0x19644678917143e 0x4545b341f38ca6 0x21044018759096a)) (q (w 0x21720f9c1f3053a 0x243c12e8247822a 0x1aa430f8a1f0112 0x32dc0f9895f096a) (w 0x14041b281cd08ce 0x2f4534827b03da 0x4c02f814b006a 0x17820f9c1a10a9a)))))) (q (q (q (q (q (w 0x20e43ff82df9686 0xe1c64a83258bea 0x7b4280858709fe 0xd405e8a6904f6) (w 0x1534009805f0296 0xe060f98aa10b5a 0x2174401883710a1 0xe4e50f89c10c96)) (q (w 0x9cc2cc81ff19a1 0x194c4a088cf1386 0xe4c0448001040e 0xc945f486050152) (w 0x2a842d68381192a 0x73410f81f3182a 0x14042c3836509fe 0x2f4534827b03da))) (q (q (w 0x52c2a681a100be 0xb7a02fc0350026 0x91c3b740bd84ba 0x159412441cd817a) (w 0xd320f9c1f50896 0x13fc009843d017a 0x319c0f389730b0e 0x91e02f854d1342)) (q (w 0xb7e2a685010f85 0x17e4518891d044d 0x2ee4251834909a2 0xb7c453833b0492) (w 0x91c47381f50b7e 0x52c2a681a1033e 0xc220fac05f006a 0x419288d30556)))) (q (q (q (w 0x20c2123c58509fe 0x4c123813909e6 0xcd44ff8467042a 0x1efc16280a90b0a) (w 0x17c00887c30676 0x18241f284a30342 0x7d40f6860d0296 0x222008c0350a9a)) (q (w 0x161427f8011039a 0xcec02f87c30026 0x52c30483e50946 0x7d40f6860d006a) (w 0x2d9405e40118a9a 0x153430687f903da 0x442bb40bd8026 0x23ac56082be8273))) (q (q (w 0x27fc25185c507b2 0xd40a580bd0272 0x443f1801100be 0x7b40f987f0817b) (w 0x2f43e181398b42 0x4602f854d0022 0x162414e83651235 0x1f8c3f68139086a)) (q (w 0x22205ec1ed0a9a 0x187c45b8275173e 0x12d435486a1087a 0xd940098467017a) (w 0x13fc1ec85a7043a 0x2a447e89730b0e 0xcec25189a1058a 0x2c140f680350b12))))) (q (q (q (q (w 0x6840a5854d0c0e 0x26c402f80110b5a 0x7b447e89a112e6 0x442d68b050a9a) (w 0x9544b2408980be 0xb7c32988a71082 0x6844288763190a 0x15343038467017a)) (q (w 0x1a7425a4139960a 0x21542808c8506ca 0x168409c81f30ece 0x119c0f680bd0112) (w 0x442d68607160a 0xd4009814b0a9a 0x22645d801180be 0x2240d08b2f126d))) (q (q (w 0x2d6c0d08a970022 0x22602f80110a9a 0x22430681ed07cd 0x442a68b5b0342) (w 0x28ac45d401180be 0x18241f28a97126e 0x4413d81a10c1a 0x33244f340898a9a)) (q (w 0x18241f284a313fe 0xd4306814b0112 0x1534008827b0f86 0x21ac44940bd80be) (w 0xb1405489b11992 0x405e8ac308ce 0xf9404484a313fe 0x183430487c30b5a)))) (q (q (q (w 0xd402f801104f6 0x6842a6814b0026 0x4e66488848023 0x13da01ac2f10cd5) (w 0x132c278880b0a1e 0x69c40489ab0576 0x96c378832d01e2 0x22610f8a9d04a6)) (q (w 0x2f63a5816d14b9 0xd3c43280c51059 0xfe422684cb09de 0x214415d83a9176e) (w 0x2f4209897d10c6 0x190434486950da6 0x2a466380890c86 0x127c3948963010a))) (q (q (w 0x126c233849d0922 0x11fc17f84008113 0x29644c940bd8132 0x1ca4404880502d6) (w 0x22424f849d0936 0x4e6072856a81e3 0x2964416813100c1 0x316c0b688630576)) (q (w 0x127c044872901e2 0x18624d849d0922 0x2012044c16d17c1 0x2263948089146a) (w 0x2a45a2897b0fc5 0x1c44097840b14ce 0x1cd4120890302ba 0x119c2fb88090eb2))))))) (q (q (q (q (q (q (w 0x18404484970952 0x2dac6298af081e3 0x1b1c01e8158825f 0x4ba01ec0650132) (w 0xbf4000803d00ea 0x13242ee84430566 0x1d0c0af8764807b 0x44417f803c825f)) (q (w 0x2240ad84c90b02 0x4bc461812f0e0e 0x31bc53387070112 0x3c4383812f126e) (w 0x1840448493092e 0x2b340b18ba8807b 0x2dac00040618f22 0x10dc4ce893101e3))) (q (q (w 0x1840ce81118722 0x594249803d02b6 0x68c49a80f080c3 0x124c0d18391133a) (w 0x56c01e816500c2 0x1840d0811080c3 0x594249803d02b6 0x202c0b3876680c3)) (q (w 0x58c3b7411190ca 0x17ac47d412f8e4a 0x5ae1eb83c68297 0x24fa0cec23b0451) (w 0x9a43be41a38b5e 0x1a444e98bb6839b 0x7d648a830083e7 0x24b2120c3d9078d)))) (q (q (q (w 0x5bc496424798be 0x1b5a155c00f0f16 0x11dc3b542b38c3a 0x249c5a942bf8fea) (w 0x1fd43b587db11d2 0xb7e3828718858b 0x1a0a178c3a90585 0x244c43642fd9662)) (q (w 0xc9612e829c8613 0xd3e47a88a31421 0xc0e1818a531029 0xe06192891910a5) (w 0x21da1c8c4271601 0x138c26f8a471992 0x254c2f241a18342 0x2384418439387ea))) (q (q (w 0x19421e9c1a10ab2 0xf9e2b38ac3063a 0xaea21ec55d0fe9 0x20040d28abf0772) (w 0x6427e8a0713da 0x12c0a040198342 0x5f433440418082 0x116651e829e82fb)) (q (w 0x238c23bccc90d71 0x124e42788a088ff 0xfd2181c30313ed 0x219c208849f95a6) (w 0xf6403144a39126 0x10442394063856a 0x135626786248957 0x137e0d086a713d9))))) (q (q (q (q (w 0x68449e83d71515 0x131c53d822e89c7 0x3a40bc890d0992 0x2a0a272c1a10166) (w 0x1392277c4e307fa 0x138e27184ef13da 0xe2c61282df093d 0x309216fc3a306ca)) (q (w 0x318c000449f8716 0x304095884089cb 0xf5405086330c52 0x93c0dc81e1046e) (w 0x191443d832501e6 0xe4c345865b0c56 0x25c443683f5127e 0x21843c483a301a6))) (q (q (w 0x1f4439f880504b6 0xf5c1248b7e8143 0xf2c24584550632 0x922060c349079e) (w 0x3ce1a484df07ae 0x3020dcc4550f61 0xc645bf40c19442 0x2ce4303822f066e)) (q (w 0x21bc07980c10b7e 0x30605981b909c6 0x137c1dc89450fd9 0x1f4406986cf10d2) (w 0x1392060c0c109c6 0xf2415a83270e5e 0x8405080c1079e 0xfb407486c7003e)))) (q (q (q (w 0x1f44402825b0166 0x2192050c4e30e7e 0x69431288670abe 0x155c43483d3076a) (w 0xffc09c831d10ce 0x138c05080a901ce 0x306073867c8143 0x27b41fa836515a5)) (q (w 0x34c05480e912fa 0x3ce27180b30746 0x3040f0c3e70001 0x3cc07380b3034a) (w 0xf4c6368c3e8183 0xffc06083b50d4e 0x2cc07980e707fa 0x31b40f040c18342))) (q (q (w 0xf6c27681e0846f 0x39c1fe82370d4e 0x68405080c10166 0xf6c2768a4283c3) (w 0x78407484df07ae 0x30605080b30182 0x68412a87610659 0x104c4df873483c3)) (q (w 0x25440f083f50002 0x2534354869d0cb6 0xf6c1b282df1426 0x3a40dc83c913da) (w 0x2cc1d180d30152 0x11ac18780a109c6 0x19420f0c0c10632 0x39c30c82379866)))))) (q (q (q (q (q (w 0xc6418e846b03c2 0x1542060c0b30182 0x1de43288001035a 0x1aac3c086190ce2) (w 0xff407380b301a6 0x19f40d28b82835b 0x6b418e80e711de 0x6423841ad8182)) (q (w 0x1b1c0108079003e 0x7860d680b301d2 0x23ba16fc1a10749 0xf220f0c0c103c2) (w 0x3ca186c2b5061a 0x1cbc15883db1512 0xc6416f83cf0792 0x7c03c802103c2))) (q (q (w 0x28406081ad01d2 0x45422940a18166 0x30642887630fda 0x6540c981971785) (w 0x2cc18c831d079e 0x68405080e101be 0x224c23784aa81d3 0x26c466488570ed2)) (q (w 0x134427686cc81e7 0x53c02080f31772 0xf2419383dd07b6 0x138c1d1846b079e) (w 0xc340dc80a9060a 0x3a405980a101c2 0x3cc18d847681e7 0x2cc05080df01d2)))) (q (q (q (w 0x54c0ab86788143 0x3ce05080e98342 0xaf41ff83f90151 0x22a20a7c3a301a6) (w 0x2de435c84a300ee 0xe8c06986cd1992 0x2a423580a109c6 0xf2415882e1079e)) (q (w 0x841ff80b301e6 0x2b742be89d6835b 0x1b6c1138b7d0336 0x133c5e9818b1612) (w 0x6b40f0c2b106ea 0xf3c1e482b105c2 0x2cc1ff80210f62 0x28403480f30142))) (q (q (w 0x63c1e78b4680d3 0x19f40a9815708fe 0x63c2ce8c330ca2 0xc9a050c1a10166) (w 0x6427e83cf099e 0xd8c07382350166 0x28403c80211002 0x30941c588ac8033)) (q (w 0x6403480df09c6 0x10200cc0a113da 0xe1452c802b07ba 0xd844008c250112) (w 0x138c36383ff06c6 0x6403b806902b6 0xe2c36640218342 0xc7402081650057))))) (q (q (q (q (w 0x28603b815b06c6 0xac6648af71019 0x284170835303c2 0xf243d882b107ba) (w 0xc27180b3079e 0x1a401080e10032 0x28618d80e88057 0x3046648c79195d)) (q (w 0x53c342803112f2 0xd7c1b083050082 0x1ec401583dd021a 0x8407080a10792) (w 0x2cc1d1801900ee 0x66034815b09c6 0x123c010c3cd0091 0x6844ca402b856a))) (q (q (w 0xc4c50140418416 0x68415d4069856a 0x2ce0d089348143 0x2302060c1a1126d) (w 0x68448440e98342 0x53e0d0893c81e7 0x299a0a9c1a11559 0x68453741ad8342)) (q (w 0xaee0d08ad4846b 0x154a16fc1a117cd 0x684006430d8342 0x2e0d0800a801b) (w 0x3082003c1a1000d 0x6842bd43278342 0xe960d08bcc8727 0x2c0a1e7c1a10f29)))) (q (q (q (w 0x6845ba43d38342 0xfb60d08a3287ab 0x273a1fac1a1114d 0x68401343f98342) (w 0x114e0d08c10804f 0x8b21d6c1a10759 0x6840a6422d8342 0x11ae0d0861a829b)) (q (w 0x2fea091c1a10245 0x68416b44718342 0x11de0d085a885af 0x1e6a23fc1a10cf1) (w 0x68450b448b8342 0x128e0d084f8891f 0x230a255c1a10d3d 0x68449744df8342))) (q (q (w 0x13be0d086a689c7 0x1ed2278c1a10df9 0x68454744f98342 0x146e0d088428a03) (w 0x16da20bc1a1082d 0x68459d454d8342 0x154e0d088dc8aa3 0x28922abc1a10b21)) (q (w 0x68441845598342 0x15ae0d08c688acb 0x225a2bdc1a118ed 0x6845b445878342) (w 0x163e0d0867a8b1b 0x29b22c8c1a114f5 0x684215459d8342 0x169e0d08b128857))))))))) (q (q (q (q (q (q (q (q (w 0x2f0a2d4c1a1107d 0x68430145b58342 0x171e0d088aa8b6f 0x227a2ebc1a11189) (w 0x68463245eb8342 0x2fe0d080be8c07 0x5fa302c1a10ebd 0x6844d9417f8342)) (q (w 0x60e0d081828c1f 0x2e9230ac1a11745 0x68431c46198342 0x18760d088de8c37) (w 0x251a145c1a10515 0x68466146298342 0x18ce0d08a768c57 0x121a04ac1a10129))) (q (q (w 0x68421844878342 0x8360d0820c8863 0x252a071c1a101c5 0x68400b46398342) (w 0x19060d08b80802f 0x25821c1c1a10705 0x684530464b8342 0x19ae0d08bce8cd3)) (q (w 0x262233cc1a118a1 0x68463a467b8342 0x1a1e0d08c4a8d0b 0x179a34fc1a114d5) (w 0x68418845e78342 0x1a9e0d08c028623 0x305a23cc1a108f1 0x68465646c78342)))) (q (q (q (w 0x10be0d0842e8da7 0x247a25fc1a1097d 0x6842c046d58342 0x17260d085c88b03) (w 0x326232fc1a10cbd 0x68452c46f18342 0x1c160d087088dfb 0x3382384c1a11851)) (q (w 0x684370470d8342 0x1c660d08cba8dc3 0x78a392c1a113c9 0x10ac1f641a18342) (w 0x307a0f1c2b5055e 0x645f5473181aa 0x1d0e1d286478c8e 0x9ec32f474b8cda))) (q (q (w 0x97415083250402 0x133c105866a8eaf 0x3ee07d85648ebf 0xaa615382a91429) (w 0xc6432382d501f5 0x1040cf8a4681f7 0x2eac04680a10a82 0x15966648821099e)) (q (w 0x51c40d83950eb5 0x2ac05a8aaf1562 0x176c41380a1044e 0x440f381e90082) (w 0x6f452381d1033e 0x133c152897300b2 0x16666488210fca 0xb743d48353133d))))) (q (q (q (q (w 0x18941ba850d0a2e 0x176c36489a50916 0x150c2a0853f099e 0x206c23686208157) (w 0x250c46883b9103a 0x66c2e48add0afa 0x19ac1408a5b0156 0x14dc29f8541104e)) (q (w 0xa9c15287fd00b2 0x1f946648821099e 0x119c11140598aca 0x1a9c58d875b1036) (w 0x2ae153817902fe 0x17c0fe88f3104d 0x1a143d587fd0d22 0x2ddc173825504d2))) (q (q (w 0x2ac40e8411104a 0x268c20580d50e6e 0x196c15382a307e6 0x1a5434486d90c8a) (w 0x17e02c82a90dae 0x14fc1e7866d1829 0x10942c340ab8c8e 0x2ac413846d103a)) (q (w 0x191c40d844d08ce 0x1eac2b4881701f6 0xa9c152805f1032 0x1b5c34a8cc91042) (w 0x1663f280590552 0xc6446a8a0107f1 0x159c3d5405f877e 0x1eaa02cc059103e)))) (q (q (q (w 0x16602c88230aba 0x191a05ac4cf08f1 0xbdc07641e7884a 0x3b61df8319091e) (w 0x130a0f4c37b0359 0x2d341d242238e0a 0x1b92151c5bf1672 0xfd449942a596e6)) (q (w 0x164451b42a78c8e 0x16602c87c88553 0xbde26780050b79 0x23442cf82d10459) (w 0x22fc26782b11612 0x250c527858885a3 0x14e4050822d071a 0x22fc17b82d10792))) (q (q (w 0x1b2a168c003000a 0x17042f480a10666 0xb4425c850f14ae 0x1cbc45f81c3099e) (w 0x180426141c389aa 0x241e485bc85a3 0x28416582cf0646 0x70c267877306ea)) (q (w 0x2c242cf836685ef 0x1be2199c4cf05ee 0x14740118189063a 0x133c2aa81991482) (w 0xc8c00182dc86f7 0xef41da837b146e 0x1dcc335837512e6 0xbdc55782b10386)))))) (q (q (q (q (q (w 0x16f2199c333099e 0xcce199837b899e 0x24191835311a1 0x70c3b983750666) (w 0xa42199c4cf05ee 0x8f426183531332 0x27542a385c50c16 0xbdc5848aaf0666)) (q (w 0x25cc1ba87730cd6 0x2e6a17bc1c3099e 0xe7c05081810b8a 0x606261823d05de) (w 0x2abc30080491369 0xef40f041818302 0x28406085c51582 0x133c0c082d90596))) (q (q (w 0x19ac29f82f70a56 0x2820c0c1c30a8a 0x169458482d105de 0x133c2a2866b0302) (w 0x53c1aa41818386 0xb461fd893883c3 0x22c433f82af0986 0x70c0c08b5b03c2)) (q (w 0xc3c0504333899e 0x28e42d5438d8596 0xe3433f83330c1a 0x6045ad8bd3009a) (w 0x60617b81c3099e 0xb7c59a85e90df1 0x70c26782d10b46 0xabc168c4c30302)))) (q (q (q (w 0x7841c688b10cfe 0x7865e981c3099e 0x2abc45883530985 0x2f4c0f082b501ea) (w 0x23420f0c1c3099e 0x2346664333899e 0x2abc2578a370666 0x133c15882b501ea)) (q (w 0xbdc0f0852b0302 0x133c0cd8adc811b 0xcf416840f5844e 0x2340f080a10682) (w 0x12bc5aa84f885a3 0x133c157840305e6 0x78429581810386 0x315a0c0c08d05ee))) (q (q (w 0x133c050833d0db6 0x2340f0818105a2 0x6062878682811b 0x16220e1c0490545) (w 0x326c58f41e18b52 0x11aa151ca750632 0x3943d142d18782 0x1e416b42f781ce)) (q (w 0xcf618c8a4a8667 0x261a1cac4cf0bb5 0x5a44df439f82be 0x225420b888c8917) (w 0x15a466485671076 0x2aac620866a895f 0x19ac35f44d5899e 0x11cc41544f98142))))) (q (q (q (q (w 0x11ce504856913e6 0x56c14c8c350b11 0x2f4c1aa830508e6 0x133c3b9822d0a82) (w 0x12e214cc001011a 0x313c30643558bd2 0xd5411682990a7e 0x6bc1d183bf0042)) (q (w 0x22fc3978409002a 0x102c110866b0aa6 0x1a0416d801b0a72 0x6e2678003000a) (w 0x291c157843b1249 0x15145e9830f0b72 0x133c28384d509f2 0xf0c57482de8443))) (q (q (w 0x1fd2116c4cf0012 0x203c3ed889913c6 0x135c07a42999136 0x66c5e040f5844e) (w 0x13e415780f50bb6 0x8b426785bd076a 0xed420240f58036 0xed633584f906ab)) (q (w 0x2f4c1da854101e9 0x6c116818b009a 0x13626783b50ee6 0x16f41fd85c3147d) (w 0x6c00483170c4a 0x88402684cf076a 0x6c40cc89a481eb 0x12ec2d587a9044a)))) (q (q (q (w 0x13407a818b0786 0x133c1da87730036 0x5cc115404d8442 0x8865e5884481eb) (w 0x6ea112c411096d 0x256a115c47d050e 0x1874611422d8d6a 0x7c16d872e862f)) (q (w 0x6dc053401b8036 0x196c30f829f053a 0x3c438d86cc803f 0x5c44748458814f) (w 0x49405341b782ee 0x1d407840a7878a 0x21a221dc159076b 0x11ce1b2814f096a))) (q (q (w 0x21a4390816f101d 0x2acc0a7838508e6 0x187c4e343858596 0x226c36c8533050e) (w 0x24ec2cd876b1112 0xe1426585570142 0x29c3fa800917b6 0x11541dd83a308ce)) (q (w 0x132c52a4287824a 0x2f6c15383a3050e 0x1b3458b83190e36 0x1fd410f81250012) (w 0x29e3ed88ad014e 0x118403483bb0141 0x333c4c3406987f2 0x29e05380f0850f))))))) (q (q (q (q (q (q (w 0x1dac43481150589 0x114a1c2c17102f2 0x2ec085819d0686 0x2b8444d43438186) (w 0x7543a989230616 0x75c5c186cd0ca6 0x451e84590c76 0xdbc1b983770cee)) (q (w 0x59c08a88790e42 0x5dc21d411580b2 0x12cc44c840d022a 0x23940b38853096a) (w 0x1fd43b588e9101e 0x234456411590b2 0x29c08a88690d9a 0x10dc215411581b6))) (q (q (w 0x154403d83110dc2 0x189203dc009000a 0x221c26781d58d82 0x2400286cd0ace) (w 0x56c0db41d78002 0x203c07881d702b2 0x6de354865b01b6 0x132c185c1d502b1)) (q (w 0x22b43fa8bb7070a 0x141d48563111e 0x36c05388590012 0x270c00088490fb6) (w 0x5c40eb815886df 0x212406d81b7022a 0x5dc03a8158822b 0x50c120834282ef)))) (q (q (q (w 0x26fc13d8255134e 0x1ec434816f053e 0x194c317876b0186 0x5643fa81d706de) (w 0x28f43908001014e 0x1ee06d880f02ee 0x12d412b82891379 0x26fc22c820f0966)) (q (w 0x21e43cb86530d3a 0x6de02c87210002 0x23940db836f0229 0x5c40bc876b10d2) (w 0x29c0bb807b02b6 0x21243ed80db101e 0x22b203dc00116d6 0x181a08ac0db17d6))) (q (q (w 0x30c0b88141068a 0x16b444d846711ca 0x245c2f187ad0966 0x26fc32b8659116e) (w 0x21a444c89a702de 0x102c21380e9085a 0x3c40bb8721022a 0x29c42c807b0002)) (q (w 0x2d5a03dc0db101e 0x131445288330862 0x226c434861502f2 0x2164233847511ca) (w 0x1ec08d876b014e 0x87c1d484dc822b 0x216445686cd16ae 0x22b20dbc7f5014e))))) (q (q (q (q (w 0x6dc0ebc8490b76 0x5e407880b31136 0x1f6c03d811b0ed6 0x6cc40740b3822a) (w 0x75e0eb807a841f 0x226448583a90589 0x23a40db83811136 0x44c0538859101e)) (q (w 0x75c3ed811b0ed6 0x45403d811b041e 0x20ca0dbc0b310d2 0x12d20ebc8a51952) (w 0x1a5448b8c9d0696 0x6cc0eb8a1f0c9a 0x6dc41a880f11d2 0x1f6c08a80b310d2))) (q (q (w 0x44c08d87f50ed6 0x1ee053885900f6 0x12ca059c0e50099 0xfaa08ac8e517ae) (w 0xe342d683bd0192 0x1104332826114fe 0x226c23387531132 0x216400487ad0966)) (q (w 0x254434e81150dc6 0x1431282bd0fee 0x2fdc3ed87491092 0x1ec04688690166) (w 0x2344348bc5014e 0x22b43668b8316d6 0x45603d80a70002 0x87c345825b15f5)))) (q (q (q (w 0x2a1c3fa82c3101e 0xea403d87490fb6 0x29c42c81151092 0x96c5798092836f) (w 0x203c20581d7843e 0x1f6c0ba86e10fea 0x98612d848a8483 0x29c42c8a870481)) (q (w 0x3c403d8749022a 0x6de42481b710d2 0x19bc5768b630719 0x22b43668b6b0712) (w 0xafa120c17b0002 0x904434877517ae 0x45442483a900f6 0x29e0db80a710b2))) (q (q (w 0x574407825b050d 0x2a1c3fa87db0e42 0x1dac424807b0e92 0x29e08a81b7014e) (w 0x6de236891b1875 0x2b7c33e83a31811 0x9844074241915a 0x179c36c87210cb6)) (q (w 0x87c00088ad0482 0x3943ed80f10fea 0x1d240028115014e 0x96c1cf407b80f6) (w 0x45602c8666814f 0x136a01dc0590075 0x164102424180b2 0x16602c8118840b)))))) (q (q (q (q (q (w 0x335208cc2430295 0x843d8414b8952 0x90e12a82a08043 0x986323835115bd) (w 0xf741228ae70215 0x278c449428987ae 0x22543ec880d0fe6 0x1dc18d847e857f)) (q (w 0x11e456142c5824e 0x2c5c5fa431b8002 0xe9c162818f058a 0xd161df84608687) (w 0x24821a5ca0502b1 0xdbe1be854118d6 0x131a1b9c3f5144d 0xd244bf83778c96))) (q (q (w 0xe362918afc870b 0x9d21cfc1790d4d 0xa7a01cc2730072 0xc641a143a796c2) (w 0x61440543bb963e 0x264c044880f09c2 0x33240b680eb02b6 0x12a400085670aba)) (q (w 0x3ae25480eb184a 0x6163c1855b0d55 0x10de2678505149d 0x1c8221dc6cf101d) (w 0x110621d816f0d9e 0x42431281cb05e9 0xbd63af84cf0216 0x13cc24c89cb0b15)))) (q (q (q (w 0x112a1acc35706b2 0x272408481431396 0x13ec28481cf0a6a 0x73e0d8857906b2) (w 0xd422ac2cb18f9 0x18c27780a1133e 0x8a40ed80bb1652 0x7540e7819b0332)) (q (w 0x46c061815905ea 0x8c20eac00f01b6 0x132c2678bb70752 0x15f45f888bc8463) (w 0x16f4296821f0752 0x2a417ac2bd0462 0x29341b180d30032 0x43418e871702b2))) (q (q (w 0x241628077023a 0x332438f816502b6 0x1c3c04285670e3a 0x110400085690e26) (w 0x272452344598952 0x54284857d020e 0x2c3a00ac4fd09ea 0x133c239cbb716ba)) (q (w 0x2a408980150996 0x56406683050e2e 0x13bc1b18a0702a6 0x18f416c80df06fa) (w 0x1c3c22c81d500f2 0x1c7c389871d010a 0x466485690ace 0x594075872902b6))))) (q (q (q (q (w 0x11ca0a9c4410952 0x2a40898803060a 0xccc0ac863706c6 0x7563f1815b00f2) (w 0x277405d806309dd 0x73c0cd81c90452 0x63c08d80c302b2 0x21426784cb03aa)) (q (w 0x264c0b2815b1552 0x41c0e389dc80c7 0x5640e7835906ae 0x56c0b2811b0186) (w 0x25a431341cf85b2 0x18c16c81cf125a 0x5940ad89930692 0x73e03b834a80c7))) (q (q (w 0x73c496811b0615 0x520eac15b05b2 0x189431e84ef019a 0x56c031899303aa) (w 0xbd43f1401582ca 0x43418e880306c6 0x34c00c82c500ee 0x21449680a91326)) (q (w 0x5406f80db01c2 0x54c0b78c4d069a 0x3ac25487290882 0x15bc28b82dc802b) (w 0x133c05987cd0c4a 0x14d404380dc80c7 0x15042848c310b12 0x16a40508bb300ba)))) (q (q (q (w 0x21e061822d099a 0xf1c618819d0175 0xabc15a805d00d2 0x18ac2b840dd8186) (w 0x50430d823f0a6a 0x5ac05d41539862 0x41c084823900d2 0x20c040800d109a)) (q (w 0x21c06e815300b6 0x422006c0c30362 0x85c01789dd0c52 0x30c07a8063001a) (w 0x42b4875d0236 0x32543c1400d81b6 0x2a744ed862280b7 0x2c1a031c5f51072))) (q (q (w 0x1af40318b230b42 0x267a031c46704f6 0x1f3455781b10b52 0x1f9c41d8063099e) (w 0x50406980e10bae 0x14c5ee85c7027e 0x2142b4875d023a 0x16c036815b0002)) (q (w 0x36394815b001a 0x27cc031c2810651 0x2c1c47588391076 0x43c0838119047e) (w 0x10dc003821f0196 0x1f9c0168217042a 0x20e410f806280d3 0x10cc1ba883b13e6)))))))) (q (q (q (q (q (q (w 0x288c0ed85b7148a 0x164c09d81350142 0x25c426809d013e 0x1f9c3ae811f00d2) (w 0x3e400081130ad2 0x1c406f802d177e 0x264c0b3800d0006 0x5425480eb0e52)) (q (w 0x2cfa006c0f102b6 0xaf424a8231093a 0x21641b180cd0152 0xc7418b80d301c2) (w 0x1d40428bdd058a 0x274434840638fea 0x41c3358b0f04aa 0x2c2c0548859060a))) (q (q (w 0xd8c08980cd034e 0x18740128123140e 0xb6406f802d177e 0x1ec03186ab00e6) (w 0x19cc000855d0fea 0x960ad8075010a 0x10ec01286cf0365 0x5425480eb0e52)) (q (w 0x1bcc4504025801a 0x1044623861f0ede 0x87c587847b0d2e 0x14242798b570752) (w 0x5dc01881130dee 0xbc0d8824701b6 0x2143398065195e 0x3ac394815b18ba)))) (q (q (q (w 0xaf44a4863d0952 0x2a403a835f060a 0x941c58aed05aa 0x3d2031c00d002a) (w 0x1fbc624406581b6 0x2f7c3c28ba70f46 0x64c0c786850d5e 0x19449681970f0e)) (q (w 0xb540548063170e 0x18f45768949057a 0x1d40128c5d0716 0x1ca400a815b001a) (w 0x22ca006c4a901d6 0x324c3ed402588da 0x1a6274859680c7 0x20650f88ff0649))) (q (q (w 0x21e14684710ba1 0x2b7204ec41f06b5 0xecc1f5409f899e 0x165a065c4670f66) (w 0x176a06ec1a90c92 0x329207cc18f031a 0x1e416381078ad2 0x40738071003a)) (q (w 0x101c1a88408803b 0x1c0c5c782268213 0x1c740b78864821f 0x41c00041199016) (w 0x2c6c4f580be826b 0x2c7205fc295084e 0x39c00e813b85ae 0x40268af082a7))))) (q (q (q (q (w 0x39c00e815305ae 0x42408f816082d7 0x2fc0a982db02d6 0x400e815905ae) (w 0x76073800502b6 0x22405fc3d316d5 0x154c22b811f0002 0x54e1eb815b02b2)) (q (w 0x309400081a1017d 0x56c0a9807100f2 0x42420489eb003a 0x7600280e705b6) (w 0x1340aa82d71955 0x32aa05fc0e7003a 0x13405f815900f2 0x76073815b003a))) (q (q (w 0x7400080791501 0x54e0d084c8817f 0x7407380bf0275 0x1c440ae8758803b) (w 0x49416840bf8e0e 0x1c1c21d412581ca 0x132424086d309be 0x4ee0ad84c51536)) (q (w 0x180c18a87071259 0x4ec20e81ad0342 0x38455a8125003a 0xe440e0413b88d6) (w 0x47c37f86ad02be 0x49400e813b024e 0x2b3433781848277 0x6540c983d302c6)))) (q (q (q (w 0x116c37f86ad032e 0x74093811f08ae 0x4ec1df815b024a 0x1cb425f8acc82d7) (w 0x6540c9816302be 0x49400e86ad032e 0x13241778476830b 0x109c0ac8047080e)) (q (w 0x54c4fc404781c2 0x11c383815389be 0x1c420c2c15b030a 0x11c0e0815d02a6) (w 0x740c28759125a 0x5ac243815b024a 0x11e0ad813b0766 0x16a09dc5690f05))) (q (q (w 0x3c394867102ee 0x1e2c496816f02da 0x3e0238125003a 0xb140708bdd020d) (w 0x3ac50441078002 0xb14000872902a7 0x3e023800f020e 0x56403682470f15)) (q (w 0x3c044816501c2 0x11c0ad8125003a 0x47c1238634801f 0x494023800f024e) (w 0x19cc561400f803a 0x133405081610bce 0x59400081551576 0x4a405b808901c2)))))) (q (q (q (q (q (w 0x5dc0b04047801e 0x3840b28001008e 0x179c08840478112 0x42b48567176a) (w 0x2de04480e102ca 0x40b0861d06bd 0x11c03681590096 0x56c04480e102ca)) (q (w 0x113c50980ca8097 0xf741ed820f0d2a 0x157432683a307b2 0x158c50f840510ce) (w 0x9fc0258bc90842 0x2dc40288510ec6 0x1b40ac80850226 0x5940708001008e))) (q (q (w 0x3c0ad80890062 0x179c62e81388063 0x1574416886510d2 0x4023c5690ace) (w 0x794376404b9362 0x14c070804f03ba 0x13e08e8bdd00da 0x1e0205bc5630d71)) (q (w 0x4ea065c0e10296 0x10840008b01076e 0x6740a14107803a 0x2ec30885010166) (w 0x3d408d83b70192 0x32ac083814b125a 0xc400e815b0196 0x1ca2083c04b056a)))) (q (q (q (w 0x4e6070812981d6 0x12c018810717ba 0x12e09c804a820f 0x2f742f380f5046d) (w 0x41c03a804b0273 0x4e2025c031003a 0x1bf2083c075003a 0x41c065861d0086)) (q (w 0x26c0e380368087 0x4743d340378132 0x28b419d80368273 0x4e4024803d0942) (w 0x384065806d00a6 0x2af2065c01d02b6 0x158435c413b8236 0x63c0c587830ee6))) (q (q (w 0x10c00e815b0276 0x2da0a5c05d17ba 0x2de0c7818b0a62 0x30c61889b715e1) (w 0x2dc41a080b70236 0x7409480010296 0x12c02180cb17ba 0x2de018805d001e)) (q (w 0x504041858b16d5 0x23dc35a8001015a 0x3d408d80a11576 0x2aec050412982b6) (w 0x57600783cd0297 0x10c00e812900b5 0x12c02180cb17ba 0x4a605b8031001e))))) (q (q (q (q (w 0x57408d87090e49 0x4a402484a1007a 0x56c02180cb016e 0x10e0258031001e) (w 0x10c00081071411 0xdfc37e40438062 0x3840ab872902a6 0x56c02580010086)) (q (w 0x47464140438062 0x6941b980e88097 0x19f432382d50786 0x742b3811915be) (w 0x1e2c05bc001184a 0x3094070804b003a 0x2dc66540cb82b6 0x740ad804b0196))) (q (q (w 0x2de09a8c2501c2 0x462065c0430269 0xa2405041078ace 0x56c09184050592) (w 0x46607480e1003a 0xce419f8933020d 0x408c82ab0276 0x38405b80cb0096)) (q (w 0x56c0188043184a 0x53c5b54031803a 0x4b405f86e903c6 0x56c15a8a9b084e) (w 0x10aa021c0010062 0x1b8426280490262 0xf640504049835a 0x12e070839111ee)))) (q (q (q (w 0x12402580bf0381 0x183c0ad81ad098a 0xc4007815b0086 0xbc0cb826e801f) (w 0xf7412283b70216 0x2a5400e84df1602 0x1324070842702b6 0x1d72017c15b084e)) (q (w 0x16744c9815f0ad2 0x7046408001165a 0xce401b4043805e 0x740ad8423035a) (w 0x10c03a866f0992 0x2ea2021c02f02b6 0x6540c9815f0bd6 0x266c00e892d032e))) (q (w 0xe3c0d681c109be 0x3c018802f0086 0x3c1cc80f0805f 0x109c26440438062) (w 0x6b402b80368093 0x7402484c90846 0xec15b00da 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(3,98967590600839),(5,98967590600843),(6,129208119205921),(7,14429585441),(8,139104395567159),(9,15705358438),(10,9664471073),(11,9187564045425673248975),(12,14161666199),(13,1058472920454586482),(14,8302003221448124096545),(15,71946777714161043026866710741162213408),(16,8154442781860782784658),(18,309519770017737215563647942678),(19,9335174031760506552529),(20,1777718),(21,66801084584032741841150098),(23,14429536289),(24,15034146849),(26,127008157278374),(27,515043508537341656271311437958),(28,1414163272303001611),(29,156547503123621811077211596800599508926496),(30,1139532211961094177),(31,9298244509318241714379),(32,1085496717980836020),(33,118211527426081),(34,1121528813870399661),(35,8670978639167251808303),(38,1058472920454709362),(39,70730093457222598023848075),(40,36574286124867380446691360),(42,579421830598629089175214153760),(44,14942272559708702466054),(45,113259496685702),(47,72846451587902581052252274),(48,9335047882586253582369),(49,131949113770035),(50,707149264002883726),(51,309521584070535900715876286496),(52,111829918476949987696984103),(53,37783211944481459865616416),(55,3579439765654531617179110517549393493321203744),(57,1040445877024596103),(61,16107331696),(62,17614116843993930802975454679103848454),(63,34760011924705551143452694),(64,299616248522722925113529073690),(66,442401),(67,1139543210299138205),(68,123155772538913),(70,1058472921126355058),(71,136354877866031),(72,66498631664601462463430801),(73,12618090910408166268950),(74,9335174025161289031864),(78,136903627808882),(79,1058473471284412530),(80,14228750536),(81,36574175444400737622622240),(82,1687606),(83,11806208973589176360985),(84,1753174),(85,626470506330044367624853905523),(87,120960977133715),(89,1058472920454684786),(90,1058472920723611762),(94,4361238062473167932601977978077324),(96,139103322218696),(98,1121523315976560841),(104,66498926686394856798036107),(110,276895188119542529707702894009510433681369394770706466),(113,1085495068377948360),(116,119311441690777),(117,6509830169),(118,9335110967620418527346),(119,16106774586),(120,1966286),(121,1013430877135569050),(122,707147614735442062),(123,71635385522569407101362208),(124,76171477031510404481728626),(125,8892389116448727556303),(126,1445724207648178236),(127,9187564034978769084568),(129,1121523315909451977),(131,1035951069261586465),(132,8043748798918967836787),(134,129206576603275),(135,54105334093007506828837000),(136,1035951070067343393),(138,1824012830304206920),(144,1121525515335147634),(146,14698602643),(151,9150287701274698194977),(153,66800826086393288456257672),(154,123159127916577),(156,66498742218954119702519947),(158,1040445326866129038),(165,968390482211733654),(166,1121520016837714127),(178,123155772473377),(187,932329795529916561),(190,66496713050082214595928203),(191,132506251927705),(192,9187518998982025347224),(193,123708950913169),(195,194620672491619),(196,91819019944070),(199,124804368777350),(200,14905419600110310195234),(203,99515601338502),(206,12685041779),(208,1013431426891849943),(209,37783396492984790827851801),(210,15705333875),(216,11275657350),(219,309514329630138468605683499040),(220,995413179554685074),(221,309521584070576447957808676896),(222,1121528814205984994),(225,76473745654661374050680946),(228,127006882013353),(230,9187311809207695777850),(231,8670987641969467113611),(235,2332702436106670095721047907311638),(236,8265123215508995792923),(237,11544125578),(240,1085497266796888209),(243,1121523315909517519),(244,8670983143871089336518),(245,1058470170803470504),(248,1121528813870252205),(249,284755831075917288663650066470),(250,2535600816705977789725482202652727),(251,792352958149339777467081490464),(252,6369444173129812637842476311650351),(258,34712057819312087065533747433459632737751801389090),(259,96723215802784978410266656),(261,1085496717980852429),(262,9335173996571838972018),(264,1022601344229814078840305811543),(265,131951059410991),(269,16107610289),(272,8486511197880870289497),(273,76473192207307014848250063),(274,12987052816778589241376),(275,12081062034),(277,309521584070576445756839034909),(278,1040449724912812182),(279,981904030141407378),(280,4766938253766190357717882698653718),(281,1139539913509404845),(282,136904298930380),(286,139102986346675),(288,33853944816845430664527916),(289,1441253589946597408),(292,1139547611097399374),(293,12618090910408166268998),(303,1121528813869989997),(304,69823509831548701609443443),(305,8302021239149329752179),(306,36573585072016539659739153),(307,15705358542),(312,9335137988668561154249),(323,284745856257174233466464870422),(325,9335137998014544224463),(331,309514329630174497402702397472),(332,11807051250635759288352),(337,76171182131347190535807111),(338,517287690242628605853346771535619414253600),(339,1040453024387555530),(340,8892344073855182692552),(342,1121528813870399656),(345,1670888794243072032),(347,1117025214175879373),(348,1139531116678127770),(349,123709622419609),(351,11807051250635356586016),(352,343045836346250665029640582780883600605216),(353,12618009843415447429145),(354,14698537099),(358,132505044328583),(363,968387729405624455),(367,76171477279255118197964914),(369,4612122915974116999197),(370,1966134),(371,1121523315305160857),(374,37783396492986988307562525),(376,103367400765086945107173401),(379,1135025313731919996),(380,76473598076213430681436333),(381,435805674616520401644369838214),(382,76473745654669071705899160),(384,916113412467674390415538610231),(385,16912711741),(387,1121523315976626377),(388,9298276029017134923869),(389,4766938253468238876248284414951558),(390,76171514199766513923891408),(392,1013430876330262681),(397,126459005591759),(400,1053962173599563979),(402,11806461178467179749408),(403,76171514199764863985320051),(405,990912325082046578),(406,16644243513),(414,8670956121173276180594),(417,8670960626971927199878),(418,990912328974418034),(419,132505044304017),(422,1916992),(423,623997044324473768516387455091),(426,972895731307430002),(430,309514329630138468605683433504),(435,1121520566325100658),(436,11879637135),(437,75264524637605818181296335),(438,9335174030110500823154),(439,132506923425997),(440,1040445877025063113),(443,1013424279260496014),(444,579421832554398342737652990090),(445,1058472920119132274),(448,299610809352780439751368302624),(449,75264524660120517112094834),(450,76170628602887900631105648),(454,72846267097939997529555142),(457,9335174027361318961352),(458,76171477279255116050219122),(461,8855410050012112601245),(463,132506252435609),(464,7708093146764150929878369727389722),(466,136903762043084),(467,284745856294081232413839851546),(469,15703916591),(470,9187564045425740357849),(471,37782916774043986778521632),(472,117269494144196338226946082),(474,16107315343),(476,120410819158130),(477,1058466873409667279),(478,117112149532786),(479,120410953375858),(482,120410684416114),(485,963886882650996851),(487,1139543212648243404),(490,9335174018015335997554),(499,8486434630639488647215),(502,1085491220020101280),(504,1121528814205984976),(506,14832836817),(508,121510733349021),(513,127008761258150),(523,9187564045425673101426),(524,1139543212648169641),(525,1085491219147391136),(535,1121528813467697312),(536,9335110970919087186035),(538,16643473465),(541,1966144),(542,16106602543),(543,75264524642103368145567896),(545,74961702814824861019668632),(546,1013430876330262673),(547,1035913684591624253),(549,132505983983792),(553,136903761952921),(554,8892371093803142602953),(559,75264635367604908268863694),(562,8080637785666051260531),(564,1916982),(568,139103053611165),(572,129207784661199),(580,986392234323968155),(583,1139531116342493384),(585,9298276029016866521177),(586,990878239617589387),(591,8892339564757392752673),(593,71032915275520298536501362),(597,977399330801049742),(598,1085496717980950733),(599,9298280541956302848047),(600,9335174030107346280562),(604,1121530463406276722),(606,9298244509318174744777),(608,9335137998014946812064),(615,129208120270962),(616,15705358563),(617,15436898419),(620,13282160193960348811304),(622,37782326473739374294351901),(624,1053965468308422689),(625,1013431426891784399),(626,15436873824),(630,1121530463808970968),(631,132505379938511),(632,121510599155912),(641,8523382168583667310797),(643,1139534964968824946),(650,1121528812863619241),(652,1058469622188712090),(653,76473450484245341574242449),(654,1117024664621220008),(656,9298280537015010918515),(658,1062978718233100426),(659,5050894460773731803735194545209366),(670,8265082710607321956496),(676,1058470171004977307),(678,1121520016233332893),(679,1121528812594897041),(682,1135039063399170220),(683,986399382491603098),(684,76473708761179823500034248),(693,8670956116774760267930),(697,1085496718383653069),(698,1139531116342124698),(699,1916986),(701,8302021240799134081227),(703,1008889883777048600),(704,1121520016233693344),(710,1085466478256726161),(711,69823546729544850863652978),(712,123709890977992),(716,13651113095329869389874),(720,1121528813870096557),(722,134155586650226),(723,9187577559523358728417),(724,132505379938449),(728,1040455772696862921),(730,8043744285425212391538),(735,139104933027954),(736,136905641074802),(739,596734554919356978718689050764),(745,14161445043),(746,9150688572223633391731),(748,1135041810500321395),(755,1040449725315334289),(759,76170591763467142023053466),(764,121510330515570),(766,14020088509750865256508),(770,1139543211977146528),(777,9335174030110903509197),(778,139103322103961),(779,15089887040847405711394),(780,139103321661585),(783,3547451),(786,127008761233542),(788,537329149327595157081480634511),(789,9335174030111171772494),(790,1058466322848489614),(792,65289853522526062886723734),(793,98967590600871),(795,8670956116770867437683),(796,1121523865665241272),(798,127007553347719),(799,1121530461929537689),(800,9187564045424532250829),(802,3547447),(803,127008090284239),(807,76171514199764863649734771),(808,1035908187906162790),(813,3547457),(814,3187043),(815,1139543212648005808),(816,1117015867454570701),(817,34758831188952601950732314),(818,129207784521866),(820,76171514199764863985188979),(821,1058472920589369458),(825,1058459725644046478),(826,1040455773166624934),(828,9335137998015416565948),(829,75264155635162102235725938),(830,1040455773166624902),(833,1121523865060966552),(834,9187564043223227007144),(835,614091105900292572029103235270),(836,3514711),(838,777500097263769101223275757627),(839,129204025663563),(840,11437499272096421175334),(841,9187460451637516640371),(842,3514715),(844,69823399137573463825432678),(845,97025189417681388663668792),(847,123709018407069),(849,9150580471538992169074),(850,1044962121573064870),(853,1080944184179867760),(855,1116991675178483832),(858,128107534688406),(859,132506252443793),(860,1053922586415644778),(865,9335137998014275797193),(866,1139543212648243401),(867,1058466323519627468),(870,1966314),(871,113),(872,1121528813870399654),(874,1121514518407086194),(878,1139547610023682201),(879,1085495068646301872),(880,1013428677307007133),(883,1121530462130823314),(885,9335137998015349202993),(886,53199119357152700186869899),(888,75264524642104469267742834),(889,11585118278274758623261),(897,12416606354),(898,76473192207307015183794383),(901,9335137998014611325072),(902,15101288605),(906,9335174032310597722319),(908,8892344074404871397580),(913,309520072249192106574746091552),(920,11437526309087280939033),(925,1139547610694869106),(929,1121523315238363340),(933,1121528813870309583),(936,1121528814205796553),(939,792358098593123057195991621664),(954,8855446079355061403737),(965,1008886590141939808),(966,596758433233301089616807788576),(968,98967590600768),(972,9298280541963685781730),(975,8523413693231168536710),(982,12987070831177367224352),(983,1013430877136027850),(985,1135030266030686301),(987,1008926173768163386),(988,1139543212648366256),(989,12765664863547799822362),(990,131956428505135),(991,9150670557827942711496),(992,9187564045425672847533),(1006,12618117929805699014681),(1012,1117015867252219962),(1019,12618009843414642122777),(1032,1139543211977072800),(1044,129206173704365),(1047,1540347076943732806),(1059,8634040080387332194393),(1061,1139547609620979900),(1065,12987052816778924843040),(1077,36574286124867380379582496),(1081,1035926881885814886),(1086,1139547610090717298),(1092,1067473522573025395),(1096,990912328639283339),(1110,1966310),(1111,9150621011629736509529),(1113,284755528881373903497283764246),(1114,1135028616763613340),(1115,3449209),(1116,3088705),(1117,139103657795805),(1119,1058473471284658290),(1123,1008923428546789520),(1124,36574286124865180886564896),(1125,3088695),(1127,3383611),(1130,1058466873409683663),(1131,1139543212648267957),(1132,8707921663066442662059),(1139,1121528814205984944),(1141,1139544862318485692),(1142,1711498158918041660),(1144,11437526296992653131814),(1145,11806479192865622130736),(1150,139104596893867),(1152,15705358394),(1153,995363693812990016),(1154,1139543212648366288),(1155,1139531664151781490),(1160,1085491219751624864),(1163,3514721),(1169,3383643),(1173,1044962122311327951),(1181,139103053766856),(1184,3383607),(1186,309519768837001462063827255318),(1188,1058466322915647630),(1192,3383639),(1194,96718529974000387191210001),(1196,1117010365533331510),(1198,3416445),(1199,136354475016249),(1203,1589806406616612896),(1205,1117024664621293736),(1206,8486475169637500305608),(1207,1139547610090455154),(1210,9150283194377475915866),(1216,1139547610493419634),(1217,1085494517682217105),(1218,12013871250),(1219,11806208973589243494429),(1221,1134992872366907451),(1222,623994324019996184319509495980),(1223,37783212025555599678210098),(1224,13824950319),(1231,132505111175335),(1236,72543814295617704243101838),(1238,1139539913106628796),(1239,128657893621807),(1240,15705309280),(1242,9003029041347177382002),(1243,1062978718233239690),(1244,1135039063399211180),(1247,11806208971939372072977),(1249,3383667),(1250,3039553),(1253,101716705247376),(1254,37783211921949166198521888),(1258,1139543212648317098),(1260,138551150149809),(1262,1085494517749383337),(1263,75263159357832243644145800),(1264,13872496542212319518776),(1265,96718677800160054364004384),(1267,1117021357562339383),(1268,8671005660219421343883),(1270,114363102060679),(1271,13651153631026661179442),(1273,9298140911124588765262),(1281,8117553798412569755763),(1282,129207784136843),(1283,1058466322848465038),(1284,123159127523375),(1285,11807033228531675299872),(1287,849303339624973870246088081440),(1289,1139544862318485724),(1293,8670983144970533838963),(1294,139104060407989),(1299,1058460275534569670),(1300,1589803657770450986),(1307,1085491220020134095),(1309,1040455769877454919),(1313,1917158),(1315,129758144512172),(1316,972895730905194646),(1320,136904768463029),(1323,9187537018878160076914),(1329,76473450461721297466007696),(1330,128103306305670),(1332,9335169526508390031475),(1336,37783396492986988307603485),(1337,124806650757288),(1340,9187564043226247192749),(1342,9298239943588489093232),(1344,15436726319),(1346,13651113095330674655303),(1347,1080947480969535511),(1352,1085491219147604166),(1353,103367622207080622914215958),(1356,9298280537014675341427),(1358,11437499272096421175318),(1360,139104597278893),(1362,29319845722916825407553568),(1363,1053941280395296874),(1368,1017933926604423282),(1369,1058466322915647686),(1371,1139547609419391129),(1372,136905573990569),(1375,127007620407462),(1376,1099007517198532722),(1377,15705358383),(1378,8671005660219488985293),(1379,1139547610493157490),(1380,36574286084320138514333728),(1381,113643639274792352479641625),(1384,1121528813870252208),(1387,132505110650929),(1388,113647919311233919278841905),(1389,1085495067438088337),(1390,127558852821160),(1397,1139539913509298381),(1400,15705161775),(1402,64382089016960390979043464),(1403,8634085111984552419361),(1404,36574286205931623916429337),(1405,1950089428668399638),(1407,72543223797119520225738892),(1412,124259109585010),(1414,75264635322574959376261330),(1416,1139547609688113333),(1420,990912328974811250),(1421,123709823844505),(1422,1884366),(1424,1058466873409683661),(1425,1121530463808970936),(1426,118761685926023),(1427,1139539912234213546),(1429,1085496717511073962),(1432,9335174030110903435433),(1433,1121523315976634537),(1435,123709823778905),(1438,1121528812259319953),(1439,9298240006267967611082),(1440,1085491219751624857),(1442,83568722706455),(1443,8338910223695174844530),(1444,139103322177693),(1445,9335137998015349260457),(1446,1139544862318362829),(1447,69823804979423094368157810),(1449,12765583798204147130397),(1451,1058472916428152946),(1452,1121523315238314134),(1453,1139540463198052466),(1457,123709354016928),(1461,16107814959),(1462,8634058125577939419334),(1464,995415378242396298),(1467,1121528813870317752),(1475,72845418363038630533013646),(1476,1040449725315334227),(1477,66498483964537087903039633),(1478,32040297801453765893636102),(1480,9187491979034468393074),(1481,15705358400),(1482,596758433233301074223644999712),(1484,127000640020519),(1486,1121515066619011186),(1487,113643491624268673533354039),(1488,9187564043226247241842),(1494,65289853400915678606860438),(1495,66498779238544706291048588),(1496,1080962878159519856),(1497,1085496718383489169),(1499,111829881506892948957519927),(1502,1121528813870227632),(1503,720660613043462279),(1507,9150512885652569923662),(1508,968391028141899890),(1512,9187537022178641510514),(1514,1135044009322422387),(1516,465519862336850895076083253388),(1518,86321730297995),(1519,1139543212648317100),(1522,9335169526510873321587),(1526,132506990485703),(1527,74961665925842512922214550),(1531,8855401009271242760281),(1532,963853889651286074),(1534,9298140883638609731611),(1536,1085491219147259993),(1538,8560329705974532849870),(1539,8486484144393913065499),(1542,128658297274458),(1543,76473708761182572010143859),(1545,1085491219147604110),(1548,8523377665534265466995),(1550,9150666047630171045977),(1554,123155504037921),(1557,1139528917520367730),(1558,129207382007947),(1560,56825306493165181198278796),(1561,103),(1562,97318256050320),(1563,1139539913106604205),(1564,1139543211641249949),(1565,11806479192865622130720),(1566,11806479192865622065184),(1568,1139539913509396685),(1569,128653061382168),(1570,1139539913106366621),(1571,9335169526511544582259),(1574,1884224),(1575,1139543212648317117),(1578,15705161831),(1579,1058470171139219594),(1580,5050916748228279694518374927654944),(1584,1085494517682487497),(1585,126458870366255),(1592,1085495068377850032),(1593,13023964301730452537376),(1597,1058456974986141834),(1598,8892371093803142553798),(1599,138552290541615),(1603,8855121781696299016225),(1604,8634098657974585278602),(1605,74962256293708266441162890),(1606,1058466322915647649),(1607,75264524642109967363121304),(1608,8855369480777396961392),(1611,73753072219680453824766066),(1615,1053963823470985419),(1616,103916265373852),(1617,131956026753114),(1619,16913121404),(1621,1917134),(1626,127558852821169),(1628,995409880751382726),(1631,1121523315372531878),(1632,12654984380961251581974),(1634,131955221004312),(1636,107),(1641,856729468851143229779579912251),(1646,8117553800061971415155),(1647,136354542657593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2390302 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc00e83890085 0x1002007c031001e 0x65c07c401d8032 0x19f42b38650805f) (w 0xc6000818f00b6 0x2bc416d81090099 0x56408f80e71502 0xc403880e705ae)) (q (w 0x2e2a018c00102e6 0x502021c32316e2 0x1ad4050805d0682 0x1262d481e10b16) (w 0x39407a80751639 0x3941da80f48097 0xd042998af080af 0x8b40a081db0142))) (q (q (w 0x1241b48083042a 0xedc056804300ae 0x46c0b981250002 0x12c07280f500ea) (w 0x8ec09f40438062 0x52c024805d0b1a 0x153c10b86848093 0x3245f785a915a2)) (q (w 0x162a02bc0c3018e 0x5040ce8083192e 0x1241ef83e10286 0x5cc02b80bb0c52) (w 0x394202811b01ea 0x4025804316d6 0xc407280f500ea 0xde05e80368063)))) (q (q (q (w 0x10e0b983f501a1 0x29942f981cb0d05 0x85c2c186828093 0x12602480970132) (w 0x16a40508c7d1501 0x24000802b07b2 0xc45ee83ff0032 0x12541ee81388057)) (q (w 0x384015804b82e6 0xd12015c03117ba 0xdec027832107f2 0x38401b811d0012) (w 0xc036805317ba 0x327c027405782e6 0x2f1c160405b82e6 0x3c2b480471072))) (q (q (w 0x423883f900b6 0xc45ee80e1065a 0x27643768292808f 0x13a02dc06d02e6) (w 0x33c02d8a130642 0x1254230814507d2 0xe2c4b68057008e 0xac01b83970b52)) (q (w 0x474036800302e6 0xc45ee80e100a6 0xff402180368057 0x14c036800302e6) (w 0xaa01bcbdd01c2 0x1b400181730092 0xdc5ee80e100a6 0x7b45ec402b8062))))) (q (q (q (q (w 0x10e04d8aff0436 0x12c1cd84910041 0x865ee80090032 0x4e41cd86471159) (w 0x1004177804788e2 0x10c01b89d90042 0x2408e8bd900da 0x14c0b98bdd01c2)) (q (w 0xa4c01980468043 0x8437682fb012e 0x10c01b800317b2 0x24036811d00a6) (w 0x865ee80e102e6 0x840cd821b05f5 0x2f7402980e10056 0x5cc018800300da))) (q (q (w 0x82456d888e8043 0x12ac204402b8402 0xb641bc4031880e 0x2b0c578800300e6) (w 0x40388bbf023e 0x203457b81670ed2 0xe254815b09c2 0x119c186807f0d45)) (q (w 0x30c415e8305010e 0xd841af8aa702fa 0xe2c4c18b870b8e 0x56c56186cd027a) (w 0x14c000800f0152 0x215c655801901a6 0x1ae408e8bdd00da 0x2bdc0b387690006)))) (q (q (q (w 0xce25484e1101a 0x1ae401982c515e1 0x2bc2001c0010006 0xc06d811b02ee) (w 0x2bdc0b387690002 0xe254880d09c2 0xe9433d82b10b1d 0x182c13d83248067)) (q (w 0x232435485ad0cb6 0xd9456b4037896e 0x1b8c25b8a0b0bca 0x190c4a089170ca6) (w 0x28c44785dd153a 0x282a021c80d0006 0xc32986e315b2 0x13ac26c40478bba))) (q (q (w 0x1aec3f98691036a 0x12dc175832f022a 0x22dc48b85e513c2 0x194c32b86591282) (w 0x203400180a310ea 0x12e1b284b68093 0x190c4a08917008e 0x7f400040478006)) (q (w 0x28c44780470d22 0x282c3f9880d0006 0x11e00185dd0092 0x139c45d8a3718a9) (w 0x13e1b28b948093 0x24a029c28100cd 0x31cc3d640579982 0xec542824a80b7)))))) (q (q (q (q (q (w 0x254423683a90b5e 0x1763d6869d1386 0x963f580250ff5 0x1fb2033c6c50cf1) (w 0x232c3484025804a 0x1dfa036c4ff0bca 0x16bc02e806b0502 0x1c3cf40718822)) (q (w 0x1ce15782dc800f 0x146c2ea819b0431 0x14fc534865f11d6 0xa7c37586ae80ff) (w 0x1fc13d828d051e 0x30e450e8a728107 0x1b1427882a6810f 0x20ea049c6470156))) (q (q (w 0x1f9c41c87cb13c6 0x196c14f40978ffe 0x2d2c2ca82010db2 0x183404385ad04f6) (w 0xec23387b71426 0x1dec3f187ed0fd2 0x132c29f851f09ce 0x289a04cc0a90752)) (q (w 0x1d3c21080e909de 0x13bc13884548137 0x2db2051c49d08e2 0x1fa43d640ab9972) (w 0x102c5ca40ad8fda 0x2a445b68a37066e 0x177a055c3870156 0x80427f8c3d1172)))) (q (q (q (w 0x2de2d785890b0a 0x22dc61e8ad70bbd 0x17ec38086fb0cb6 0x16bc14080b70a6e) (w 0x102c0d3806c816f 0x1b632386751256 0x21e29f8087188d 0x2ee20586470fd1)) (q (w 0x102c20886470151 0x191c16a81e8817b 0xa2c49d83ba817f 0x2cfc0dc82de818f) (w 0xdea064c4cf0902 0x133c55883b916ae 0x33e63082a88197 0x3462c884e306e1))) (q (q (w 0x191c014825d00d9 0x120c0d0858e80db 0x15ec58c40db8902 0x51a06dc64701b6) (w 0x5fc3a240cd819a 0x3f414e40e58ece 0x2de59b80b681cf 0x219207ac2e90481)) (q (w 0xb242ac40e581ca 0x134428384ef0d0e 0x3f617987be81f3 0xb241e783550141) (w 0xc607c803106de 0x3e629f80fd1209 0x3f629f86c30f7d 0x89423383650775))))) (q (q (q (q (w 0x2fb41c6410990a6 0x3b429f80c70516 0x292405040ed8632 0x1a3c2ff410b81d2) (w 0x5fc3a7411988a2 0x9c2e585a88237 0x1bc208ec53f120a 0x172c05041238a2a)) (q (w 0x19a42148326824b 0x193c18983a48253 0x4b6094846108c6 0x197a098cb3f08c5) (w 0x313c4ea8bdf03ca 0x16fc1ea845e8273 0x3dc2c5413b877e 0x119c1fc85130ea2))) (q (q (w 0x69c1d1852681ef 0x2d6427d840101a6 0x328209ec50f059e 0xfac2a385f1026e) (w 0x172c42582b90766 0x4de49d80a10726 0x31041d28c41060e 0x2bc448818e827f)) (q (w 0x2c342028b2507ca 0x143c05041418766 0xca0a0c1411532 0x1a62019c3bf1722) (w 0x5162738647083e 0x1f9a0a3c5c10c7d 0x16bc42e40ef81de 0x19aa0a5c59710be)))) (q (q (q (w 0x2c41bd414f8cc2 0x2343ec40b18032 0x193c46a41538fa2 0x318432086690d8e) (w 0x13720acc31901f6 0x226c1d4815d88ea 0x26c20afc8590ed6 0x58666480038006)) (q (w 0x133c06584ad0141 0x101c1ab80f882cf 0x7408540318062 0x7605082c901d2) (w 0x3a606c8b8d176d 0x2b63f580ad0ff5 0x31c29f8bed1565 0x74408c40c78516))) (q (q (w 0x1fc42238c0704ee 0xc7c232410b90aa 0x52a08cc009024e 0x10120a5c21f176e) (w 0x512057c3c1015e 0x174c43e41458d26 0xbc442f416b92de 0x1a42f0416f8e9e)) (q (w 0x1a610f85af0d22 0x5ce44987dd0e8d 0x5de1c386410b01 0x2820bec00f0151) (w 0x1dc4f441858a26 0x143c09285f08317 0x1e5398006831b 0x63e2658bb7099d))))))) (q (q (q (q (q (q (w 0x199431280730645 0x64e5cc873080e7 0x90202cc0590321 0x311c45641918662) (w 0x2544417419589a6 0x281c34e848f057a 0x104418c81090c5a 0x13c112419780f2)) (q (w 0x30ac277404f8822 0x6412780fd043a 0xf3c076803101a6 0x13c631403186de) (w 0x14fc0ca80310152 0x194c4a0825d0002 0x31343ab8659122e 0x23c0008a81115a))) (q (q (w 0x3e41b040318002 0x4083838b00ea 0x454088ad0062 0x13e48b81088063) (w 0x1eca047cbc90039 0x261c1c08659009e 0x13e12e87711316 0x1a423c85fd10a9)) (q (w 0x2232034c4d30b5e 0x159c3f840ed8ace 0x44c23383a081f3 0x17c19e8b190ece) (w 0x384047405f8632 0x17c42a87ad115e 0x215202fc0a906de 0x17c208810900b6)))) (q (q (q (w 0x22dc48b856700d2 0x250446789c312ba 0x194c32a86570cb2 0x3b407c89e30502) (w 0x97445680310002 0x17e2728b1d189a 0x43c58485290f7d 0xb344f6802d0142)) (q (w 0x21541f3846d03ea 0x19cc4a4835f00ca 0x2a04088838b00ea 0x3e414080150ace) (w 0x5f40ad803101da 0x3134000816d0afe 0xc627288ad00be 0xc402fcc331115))) (q (q (w 0x1adc1c3870a8063 0x445d88ad1502 0x23b45ca40698062 0x1b84263840b08ce) (w 0x1292047c38702ea 0x131c5b182b70d8e 0x42a070c3871222 0x384646885508ea)) (q (w 0x248c4ae808f0ece 0x278c3298655119e 0x22341c3825d0502 0x159c54087f11016) (w 0xc403488ad0002 0x3045ad83ec80d3 0x14fc09c84c109a6 0x1a40ad8031115a))))) (q (q (q (q (w 0x3940b4871c811f 0x3841bb812b00ea 0x31346198a81070e 0x23c034815b0952) (w 0x17c01888ad0002 0xa8c59f83428063 0x5342a6405f8632 0x16a034c1750dc2)) (q (w 0x1dd43a4808f84b6 0xd24575862a81c3 0x3b6294835e81cb 0x1b54277801d01fd) (w 0xa9200ec09d074a 0x233c48b86530dea 0x354012409d8c9a 0x1fb4054873317f2))) (q (q (w 0x96c06a8afa804b 0x3f60b7874f0d16 0x3d207fc4131165 0x2a941d783310b66) (w 0x7ec0e9835d0e46 0xa04236809d04e6 0x21944468855043e 0x159c18d87f11016)) (q (w 0x147c26980e50002 0x27601888ad0ada 0x114c0a381850be5 0x3dc0aa85ee81eb) (w 0xe0c18c83bb1292 0x17fa07bc3490c56 0xba40ef895d0322 0x16c2da8655081a)))) (q (q (q (w 0x9541358c3b036e 0x15b42298b9d01ea 0x23a07ac46d0502 0x215407a87450442) (w 0x1fc4405886501ee 0x2a400084af0ace 0x2741b7801d0c56 0xd2401888ad0a3e)) (q (w 0x194401689de811f 0x2b145c3806510e6 0x1d440581110afe 0x159c075838b167a) (w 0x40c5815b002a 0x23c00788ad0062 0x5da00ac00118c6 0x2d02016c15b001e))) (q (q (w 0x7f433140658872 0x301c3a283a704b6 0x3e403285671016 0x39423c80690606) (w 0x54016800109a6 0x1b9a016c031115a 0xb842e085f9000a 0x1a445a8361094a)) (q (w 0x18ac51b8c8d02a2 0xdbc00e82350b02 0xd2400a8387005a 0x23aa00ac031115a) (w 0x3544a2401d84f6 0x5458e402d84b6 0xc66608a92802b 0x2c6a032c4311691)))))) (q (q (q (q (q (w 0x186218861900c2 0xc2037c06f00a5 0xc608d885f01aa 0x105446b80571205) (w 0x17dc39a8b450f22 0x58c393408f8022 0x10f4000409d8ee2 0x3ae2ae880e81cb)) (q (w 0x26a41b280771915 0x191c16a8917096e 0xa845b58659017a 0x1de434807b0426) (w 0xa1c5b580d30bcd 0x5403b80210ed6 0x10ec072855d04ba 0x69c51d40218002))) (q (q (w 0x23c41f9818f173e 0x25044a889c3116e 0x7ca03bc6530cae 0xec432e818703fa) (w 0x1dc19282a104fa 0x87c273851f0752 0x65c5b5407784ba 0x1dc42c81190d56)) (q (w 0x2a460e80531136 0x21e403d88690042 0x412e855d0f2e 0x8621d80e5002a) (w 0x8407ac55d1131 0x2fc5b540218002 0x283c549885881ef 0x102c3868749150e)))) (q (q (q (w 0x3e624d8b4900ca 0xa1c5b58615150d 0x157412e80f90ed6 0x226c037829881f3) (w 0x157407b80a901f2 0x87c00a800104ba 0x3d421d802101ca 0x19403040218002)) (q (w 0x19600687bc80c3 0x1be01080150002 0x184643803d0889 0x7e4479403d82b6) (w 0xa0432d86450c3e 0x3de265847880c3 0x1b642cc859710b2 0xf444d8a7d00c2))) (q (q (w 0x39410f855d16d6 0x5f4000825d00de 0x407a843b0042 0x106446b87908043) (w 0x270c06e403d8022 0xa14354869d0c8a 0x16bc03587ad0506 0x24c07d88151006)) (q (w 0x201c3bf84e70a3e 0x12c01e406b843e 0xec36b8467122e 0x132c0638803176e) (w 0x1f8c273851f0272 0xf600a80bd0efe 0xc6408f8c610aad 0x8ac40187590097))))) (q (q (q (q (w 0x2a401e881500e2 0x15a44c880bd00d6 0x84000851f100a 0xf600a88130fc6) (w 0x185420c832d011d 0x1ae1c384a91026 0x286c18c86c7019d 0x5fc39a406f817e)) (q (w 0xbb4038caf90eb2 0x20542d7806f1006 0x264405f80a900d6 0x1f8c409821f007a) (w 0xf60108001002a 0x24c06380990fd5 0x1faa035c7e70272 0x119c23683650776))) (q (q (w 0x1fec2d780511192 0x1fb43f380bb00d6 0x9ca028c7f9086a 0x165c0ff85ad003a) (w 0x250446789c311e2 0x7610f87570ca6 0x196c34a808319a5 0xea45db86d90dae)) (q (w 0x24c06380a910ba 0x4e4265801d1072 0x842b48051007a 0x23c2035c0150002) (w 0x2504467827303fe 0x25c41d86530502 0xbdc5c440838ad2 0xd944e1810d0b36)))) (q (q (q (w 0x23e4aa82650ca6 0x26c04783470e4d 0x102c265805310de 0x87c32382d500da) (w 0x12c42f408f84ba 0x220c249804f00ee 0x12e054886f0f42 0x1841f786d913dd)) (q (w 0x2a40258053128a 0x5412e8083011e 0x28a2025c001043e 0x217414b87ad03f6) (w 0x20e432380fb0816 0x155a027c2810ad2 0x1e431b4077823e 0x2cac63d8c70811f))) (q (q (w 0x25d42b585ef09e6 0x318403b808f0686 0x1124162831908f2 0x233c01c80e880ef) (w 0x18432980d70db2 0xa0410f8c3b128a 0xec429d83ae8073 0x1acc32e81150c2e)) (q (w 0x81425a40938d62 0x245c37a8c3d012f 0x1b6436b89c30cb6 0x95c04981870296) (w 0x1034207803904b2 0x1dc42e83090076 0x20e4450804f0152 0x12c3ce887f10da)))))))) (q (q (q (q (q (q (q (w 0x147c028821f00d6 0xf4010801509ce 0x303a025c0010ad2 0x13e1c3881102f6) (w 0x1ccc2a082bb1681 0x1fec2d781a30f1a 0x2a43f583a9009e 0x1f9c05f838700de)) (q (w 0x12c0008569002a 0x14601e825d0042 0x7609c84cb0039 0xc41818bfd0101) (w 0x119c4e6406b84ba 0x1ac2d78281016e 0x2fc1c3806f0152 0x14410f801d0106))) (q (q (w 0x84000801504ba 0x1dba00ec04b007a 0xb40ae874d02fe 0x2a442e88a10752) (w 0x87c05f806f009e 0x12c00e87f91072 0x400a803d0ad2 0x343f6401d8042)) (q (w 0x3640d58252807b 0x14600688048097 0x9e413d807f03b1 0x7cc0fe81ff0536) (w 0x20b40638851043e 0x196c30f895f0ad2 0x31c428818f0db2 0x15a4028800d105a)))) (q (q (q (w 0x5f400081390996 0x54010801d007a 0x165c07b885080d7 0x16bc03086d90602) (w 0x974006882d10de 0x1442b4821f02fa 0x74000803d00d6 0x34436403d802a)) (q (w 0xf600e8015007a 0x16bc2f182110dc5 0x1fac3fd840b08ce 0x1bc0278911098e) (w 0x10d42b487e7070e 0x56c00080150ff2 0x8401e801d02fa 0x2f941e7860480a3))) (q (q (w 0x200c538807080d7 0x264440a806f0b5e 0x2b2c03086ee80e3 0xe7c03787391076) (w 0x1d404e407784ba 0x15b441d83850062 0xc612e817d02b6 0x16642f18c011055)) (q (w 0x16bc03086d90dde 0x1c412e80770062 0x1ac2b4821f02fa 0xcb4479403182b6) (w 0x844097865302fe 0x804205846700ea 0x2444263837710ba 0x20e41c3806f0836))))) (q (q (q (q (w 0x1ac01888131142 0x5f401e80510ad2 0x54010801d02b6 0x2cc5a7401d8002) (w 0x6e267801b009a 0x37c1fb82bd0c49 0x147404f402181a6 0xf2411382b10336)) (q (w 0x1ec23c837b168e 0x6c267855d16d6 0x426781390063 0x201ec015003a) (w 0xc600a801d0062 0x2b740cd82270729 0x59c16f850b078a 0x2612026c4cf0196))) (q (q (w 0x2b042d28add0172 0x21ac2f285ad09fe 0x2eb2028c411099e 0x874379875902e2) (w 0x16c405040619612 0x84030806b89de 0x22dc0288255065a 0x1a74350861f12a2)) (q (w 0x82c23687ad0d52 0x264440a88030822 0x2a426787e3100a 0x134000801b029e) (w 0x1a8445b80508043 0x1fec3f580ad08da 0x13400d80a90fda 0x66c1de822680a3)))) (q (q (q (w 0x13fc2d68add1582 0x104412e8b9f0bc6 0x133c584801b0152 0x932030c01d002a) (w 0x196c32282a103fa 0x2c2410e80610dde 0x5400e8001099e 0x82c035406184ba)) (q (w 0x16b443589f300d7 0x2a42678061136a 0x42b4804d0036 0x97400a801d007a) (w 0x9cc0ff824c80c3 0x194c10e8941119e 0x1ac14089e31612 0x144030882d10de))) (q (q (w 0x133c2b4802104ba 0x5400e80310002 0xef40174021807a 0x16b431e810d1582) (w 0xa040db89cd06ca 0x1bd404b829e80a3 0x162030c6530d3a 0x12c139827503a6)) (q (w 0x1eb202cc941119e 0x16434e8061081e 0x874028825904ae 0x20e403583d11612) (w 0x21b445082810ad2 0x1fe4409879d10fe 0x134010885d0612 0x6c05484cf0062)))))) (q (q (q (q (q (w 0x5400e803d0002 0x22fc4b584c28043 0x28420182d3035e 0x199401783130946) (w 0xb7c1e280c9185a 0x23405a80cb009a 0x133c01e801b0042 0x18c2010c01d002a)) (q (w 0x133c584837b0e06 0x145ab830a80a3 0x1be267815b039e 0x1e2c028849f0c79) (w 0x2c2405881cf00de 0x342b4882d00d6 0x53c000815b099e 0x740188021001e))) (q (q (w 0x116c0794031802a 0xf140648c2d0cca 0x234065804d05be 0x56c007803d0062) (w 0x5400e84cf0042 0x862298ab6803b 0x4da018caeb0e85 0x5400e83a5027a)) (q (w 0x2842e58ab8807b 0x6342f9404d874a 0x1514304406b88a6 0x1be2e6828d0042) (w 0xc4c3068c2d136d 0xf2038c545091a 0x5400e813f0996 0x14446028b32807b)))) (q (q (q (w 0x1ec04786aa80ef 0x464040c55d16d6 0xf60008071007a 0xc6000803116d5) (w 0x13dc27a81bf0129 0x2a1c0eb40718a22 0x2164010874917ee 0x1c42ae87f51762)) (q (w 0x5400e8a470a8a 0x23f2041c0a901d6 0x14bc19a850f024a 0x151c11981eb15ba) (w 0xc4041819f0332 0xf400e80150002 0xe9460c804c8063 0x5140ab8260809b))) (q (q (w 0x42ae8b6b00f6 0x2362041c01d002a 0x12dc2a28b2706ca 0x29cc173840b08a6) (w 0x2d4c3a4876b00de 0x1a2434a89170586 0x21641d48bb70dae 0x132c2ae8b6b0fea)) (q (w 0x5400080830152 0x1be01e8031003a 0x1eec226811700f9 0x1dac6228467096a) (w 0x1a5448b804b16a6 0x2edc36c86d70c8a 0x1fd403188590752 0x1bc2ae85690f2e))))) (q (q (q (q (w 0xc426580830152 0x1ef4000851f007a 0x259c4c840318002 0x19c13d8a09096e) (w 0x272c38a8b770816 0x4741008365004e 0x4429f87b9120a 0x7400080310a12)) (q (w 0x3400a4031802a 0x63c401403d8062 0x21a2025c0150fc6 0x4d201ec03d0d9e) (w 0x241408e80270e2a 0xc401e85090a7e 0x1a013c015003a 0x2c4431981eb0632))) (q (q (w 0x4fc119823500e2 0x130a003c4851882 0x100c19183530182 0x2c31981eb09fa) (w 0xc628780c08017 0x2c2e68b110bda 0x291a005c23500e2 0x1e003800b0a8a)) (q (w 0x664119803115b9 0x151411a4007800e 0x282005cb11143a 0x130c0df85cb157e) (w 0x144411a86391572 0x146424489ac8063 0x2c0038a730062 0x7400a8027090a)))) (q (q (q (w 0x143c36e8682807b 0x172c18980a1046a 0xf40cc8aa1186e 0x5400e8027090a) (w 0x8d40108180807b 0x29cc00584970182 0x331406a82308017 0x13ec15e8ca301de)) (q (w 0x2a406081bf0206 0xc431c8b3105ce 0x9c0038235009a 0x5400e8511007a) (w 0x15cc03480f08043 0x66c4d682910a22 0x1c0058021092e 0x1e0138015003a))) (q (q (w 0x130c17c8b1b0d05 0x8d400881991542 0x2e00e8027000e 0x2c060810301e1) (w 0x4400a801d004e 0xc3c078400b800e 0x440058497186e 0x291a003c027000e)) (q (w 0x86003800b8aaa 0x4b40578a050311 0xd3c0118129074a 0x1424368815909ea) (w 0x54003801d0042 0xc4c2a481308043 0x860038021095a 0x2dac16283190a49))))))) (q (q (q (q (q (q (w 0x9e1d281408047 0x1554011c0230001 0xc9c22e4031800e 0xe9c3f3403d8c9e) (w 0xc0c04489910ad2 0xf8c23080910226 0x173c276845307ae 0x19a40508a7314a2)) (q (w 0x2f541ce8201042e 0x56428483f111ce 0x1c01080310002 0x1192026c015003a) (w 0x129c0d88133000a 0xbfc4cf821906d2 0xfd422583df197e 0x14a401e8cdd01c6))) (q (q (w 0xc42848027009a 0x8400a8007003a 0x26e42818b6a8043 0x5400080231112) (w 0x722011c021000e 0x30d45908a0307f6 0x2ef45d98669007a 0xc4c01185091656)) (q (w 0x7401082af056a 0x21ba010c007002a 0x164030402381fa 0xe4207825704b2) (w 0xa0410f803b081a 0x1e4648402788da 0x216401380a9028a 0x21e4407807b1136)))) (q (q (q (w 0x1ef421e855d0f2e 0x7400a84e70a3e 0x540328349000e 0x840008b6b0063) (w 0x2ddc17381cc8073 0x84003802508a6 0x7401c874b0c82 0x11b462c403d802a)) (q (w 0xb9c1348684809b 0x205202cc45316ee 0x11b407f40618046 0x20144018735168a) (w 0x1d04395802680c7 0x18c016873d0e7e 0x2a410f805900c2 0xd243a58641007a))) (q (q (w 0x8400384e70a3e 0x400a801d0072 0x40038c7e804f 0x15a43f3403d804e) (w 0x20b44f98c5880c3 0xf44c880610ad2 0x1c00e8015004e 0x8600080390042)) (q (w 0x1d465a80ed07e1 0x1646128adb0716 0x9e00785090c82 0x84013800d1411) (w 0x7400a80390002 0xc416280808043 0x196c0fb40278002 0x12d45bb86a904aa))))) (q (q (q (q (w 0x1fac012846d08a6 0x5643f187ed0ff6 0x1d2c3208543000e 0x7940f781f106ca) (w 0x5400e80270f82 0x11b415940258042 0x201440a88030096 0x2ddc32d82428073)) (q (w 0x8c0c784530db2 0x1eca011c21f10be 0x3164026873d019a 0xf45db8850807b) (w 0xe9c32981131386 0x8c140802d187a 0x19a426580250072 0x11410081ef0152))) (q (q (w 0x19041b28bd509de 0x7c43e085a10e96 0x5400e802702b2 0x3c4011c021000e) (w 0x1ecc5528a08804b 0x2a40a480390606 0x9b421681050202 0x2a642ec840b1646)) (q (w 0x19a41ce88c71656 0x410a81ef03ca 0xd945ea80450402 0x14240f887c10b42) (w 0x5400e8023004a 0x840cc819f000e 0x1ef400a800d0047 0x540ac800d8002)))) (q (q (q (w 0x3c4012c007003a 0x85429e8828804f 0x9c0f887c117aa 0x1c00a801d004a) (w 0x2ebc0b240258042 0xe2c0f78669184a 0x1f042d08bd509de 0x74000803103e2)) (q (w 0x56c0108007002a 0x2c8a012c0250046 0x5242ec8a990202 0x19a46128165118e) (w 0x16845ea821503de 0x3428481f10f82 0x67c011815b004a 0x1c00a801d0042))) (q (q (w 0x8d406887ae801b 0x860f382630632 0x87c034855d02bd 0x2a4003800101ca) (w 0x74006802103ce 0x7400a8017002a 0x8e0788021801a 0x714265825f131d)) (q (w 0x5d43418c8f0606 0x1f8c40a821f1636 0x10bc54c85a70b5a 0xeb4003852116ee) (w 0x8c00e80150a12 0x39c6534025801a 0xc0c0e288e70a6e 0x9458d81750d06)))))) (q (q (q (q (q (w 0x16b45bb842f04aa 0x14242d383ad0a42 0x3400380150046 0x10ba010c021003a) (w 0x8c28483ad0a42 0x1c006802102b6 0xd9a003c015003a 0x5c43b5400d877a)) (q (w 0x8bc10e815d00a2 0x2d1c1d180190792 0x216403d80e106f6 0x10f4075855d1136) (w 0x17c000801b0f7a 0x5400e84cf0e76 0x2f4200cc0f1000e 0xc4c25180a10a1e))) (q (q (w 0xcc02f807714ae 0x1cec00c808d0196 0x1c00a801d099e 0x3462b80a08033) (w 0xad4005400d8012 0x2d1c11383c9033e 0x17c062800d06f6 0x4c2006c4cf0e76)) (q (w 0x2a00dc31f024e 0x284287809f0332 0x32c00d86650626 0x2632005c4cf0e76) (w 0xf2411382b5033e 0x6e267837b168e 0x6c002800900e5 0x3c006800b099e)))) (q (q (q (w 0x5400e873b0032 0xbbc0914005800e 0x1042e0866b0142 0x142409084b9117e) (w 0x7400384cf000a 0x29c3b44005802a 0x35402b40078e8e 0x30c1e5400984b6)) (q (w 0x12442ba814307ba 0x3600286cc8017 0x1d1c0b981930bc9 0x1da200ac0a9108e) (w 0xd3200cc71f02c6 0x1244051401b800a 0x5c408f800a803b 0xec3a3827b10ae))) (q (q (w 0x1b405480d50702 0x1e4c0d28043008e 0x5c40698af48017 0x2a40b983f70142) (w 0x71c35282bd0596 0x267c53189cb0392 0xd944c1850d13ba 0x241c5078037154e)) (q (w 0x279c008800b003a 0xf1435c400b9126 0x215c31e82c50d1a 0x119c237804706ca) (w 0x233c48b84b3096e 0x2b2432986590b5a 0x2c3b4827f130e 0x1fcc4f38893017a))))) (q (q (q (q (w 0x2bc42b389af0ad2 0x340028ac30ac6 0x140b080010036 0x152c38c80148017) (w 0x1a6c4a08951116e 0x1c20586530cae 0x18540ba87050446 0x2bc43f98811070e)) (q (w 0x6c12e8ac30ac6 0x34002800b0002 0x1c2b18892800f 0x10fa003c0050002) (w 0x2cc40df806b074a 0x6f41568cb50a96 0x70a005c50909ee 0x290a00ec74b0276))) (q (q (w 0x6940054021800a 0x2e0068007000a 0x310a011c0050aed 0x2d344a880590fee) (w 0xa8415e80e30ca6 0x69c0fe84fb006a 0x9544c085bf0022 0x740548509158e)) (q (w 0x12c4134820c804b 0x93406a821d0e8e 0x9e12a801104a2 0xa844df802b0e3d) (w 0x9401389410ca6 0x42b18af1101a 0x95400e80a91362 0x84284800b158e)))) (q (q (q (w 0x76003800d000a 0x303405480090e8d 0x102c1b584250872 0x2404133855f0092) (w 0x340028b930026 0x5aa004c01d000e 0x241b6896f047a 0x1c006800509a2)) (q (w 0x16417e4009803a 0x242848613046a 0x1c0068011003a 0xc2af80128013) (w 0x10ba001c009000a 0x1c00680031176 0x2c001c00902b6 0xabc0718b4c8017))) (q (q (w 0x4411a81608023 0x142400585bf1302 0x1400380090006 0x2f40294003801a) (w 0x26bc44a889313ce 0x8c000856315e2 0x8400180050036 0x260028160800f)) (q (w 0x1e0028161000d 0xb14195863d005d 0x215c3b4846706ca 0x16c17184b3096e) (w 0x279c32c80bd122e 0x1fcc44a82bf1126 0x158c57889af101a 0x1c00180050002))))))))) (q (q (q (q (q (w 0x2da003c0090042 0x8425e80550b22 0x22543f9880d001a 0x2aa004c003000a) (w 0x1a6a005c0db05aa 0xc4420582bb0682 0x2c00a81791682 0x25044a888b70012)) (q (w 0xe1c32986570d3e 0x203415f889313ce 0x12f4000856315e2 0x140018021000e) (w 0x60c00c4009801a 0x20341c3869f0886 0x3c000856315e2 0x1c25e800902b6))) (q (q (w 0x340108003000a 0xfc1b4835e800f 0x1182004c50915a2 0x322408f84ef0772) (w 0x11f416287690656 0x31640d2885708ce 0x20343f98895009a 0x2bc44d781610f32)) (q (w 0xc00280010ac6 0x2e010800d000e 0xa0412d85ad01cd 0x20343f987471646) (w 0x42b189cb095e 0x10e4368808b034a 0x2429b815b1826 0xc34263803f0986)))) (q (q (q (w 0x29e41c386df07e2 0x1c28480050006 0x32ac005800d0042 0x159c3eb4003800a) (w 0x1e0008003000b 0xb92004c2810375 0x119c004400b8006 0xc6406383430fc2)) (q (w 0x2f43e287c7011e 0x2600187df000e 0x9ec2ca89c5040d 0x1fc26585ad1306) (w 0x1d5409c8a13010e 0xea423787e108ce 0x243e7805d0076 0xd2401486470152))) (q (q (w 0x1f1c28f84e70002 0x1f7c00380bd0eee 0x7c35440098006 0xa5c3d6820303f6) (w 0x4e43e787e10502 0x400484cf016a 0x2f43e987c50f8e 0x1f4400187df000e)) (q (w 0x11a2004c00b0006 0x14a004c0090006 0x2d0466f87e112b2 0x15743ed8911009e) (w 0x1f143e380010052 0xc0038009017e 0x3405a8152801b 0x12a400380030a3e))))) (q (q (q (w 0x400183ab0012 0xc04280030fbe 0x69412487988013 0xfc1af400d8052) (w 0xd241b7862a801f 0x5643e740118012 0x143f08417009a 0x1f1c00480010022)) (q (w 0x1f441d580030f8a 0x600580010006 0xd2400b80030019 0x2c00480070002) (w 0x10bc0a8800e800b 0x48c05080e30c26 0x142400b80051742 0x1c081800b070e))) (w 0xc04280090002 0x400180a48003 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h79 h95 h97
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u79 Z1589 79) 95) 127)
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u91 := (R u127 (R u95 (R u79 Z1598 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have good : Claims4 f s2390302 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4068 u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1182,(R (R Z2217 u111 111) u123 123),Z3220⟩,⟨⟨Z380,Z4150,Z380,Z380⟩,Z1504,Z2356,Z3697⟩,⟨Z607,(R u98 Z1841 98),Z2652,Z3879⟩,⟨Z818,Z2042,Z2901,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4093,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1256,Z2253,Z3341⟩,⟨⟨(R u1 Z414 1),Z4167,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1631 u31 31) u64 64),Z2376,Z3760⟩,⟨Z651,(R Z1899 u97 97),(R u55 Z2703 55),Z3914⟩,⟨(R u82 Z912 82),Z2063,Z2958,Z4015⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4116,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1328 82),Z2272,Z3574⟩,⟨(R Z484 u2 2),Z1752,Z2479,Z3813⟩,⟨Z719,(R u98 Z1948 98),Z2782,Z3932⟩,⟨(R u82 Z999 82),Z2103,Z2994,(R Z4032 u87 87)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4133,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1404,(R (R Z2325 u111 111) u125 125),Z3633⟩,⟨(R u79 Z545 79),(R Z1796 u97 97),(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨Z790,(R (R Z2009 u111 111) u119 119),(R u63 (R u55 Z2820 55) 63),Z3951⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),(R (R Z3093 u59 59) u64 64),(R Z4049 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4072 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1191,(R (R Z2222 u111 111) u123 123),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z386,Z4155,Z386,Z386⟩,Z1514,Z2361,Z3722⟩,⟨Z613,Z1866,Z2678,Z3899⟩,⟨(R u82 (R u65 Z859 65) 82),Z2046,(R (R Z2909 u119 119) u128 128),Z3999⟩⟩,⟨⟨⟨Z161,Z4103,Z161,Z161⟩,(R (R Z1283 u91 91) u93 93),Z2257,Z3417⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1669 1) 34),Z2435,Z3764⟩,⟨(R Z669 u93 93),Z1905,Z2732,Z3918⟩,⟨Z922,Z2076,(R Z2963 u125 125),(R (R Z4019 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4120,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1334 82),Z2276,Z3591⟩,⟨Z492,Z1777,(R (R Z2486 u111 111) u128 128),Z3820⟩,⟨Z723,Z1958,Z2789,Z3936⟩,⟨(R u82 Z1009 82),(R Z2112 u97 97),Z3001,(R Z4036 u91 91)⟩⟩,⟨⟨⟨Z304,Z4137,Z304,Z304⟩,Z1436,Z2330,Z3641⟩,⟨(R Z562 u91 91),(R u34 Z1810 34),Z2598,Z3861⟩,⟨Z794,Z2016,(R u63 (R u55 Z2826 55) 63),Z3956⟩,⟨(R u82 Z1108 82),(R u98 Z2163 98),Z3111,(R Z4054 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4076 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1200,Z2229,Z3317⟩,⟨⟨Z395,Z4159,Z395,Z395⟩,(R (R Z1547 u93 93) u96 96),Z2365,Z3737⟩,⟨Z617,Z1882,Z2682,(R Z3903 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2053,Z2921,Z4006⟩⟩,⟨⟨⟨Z185,Z4108,Z185,Z185⟩,(R u18 Z1297 18),Z2262,Z3489⟩,⟨(R u65 Z446 65),(R u98 Z1736 98),(R (R Z2456 u47 47) u64 64),Z3773⟩,⟨Z699,(R u34 Z1917 34),(R Z2749 u119 119),(R Z3923 u91 91)⟩,⟨(R (R Z964 u87 87) u91 91),Z2089,Z2968,(R Z4024 u87 87)⟩⟩,⟨⟨⟨Z261,Z4124,Z261,Z261⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3613⟩,⟨(R Z509 u66 66),Z1781,(R Z2537 u97 97),Z3833⟩,⟨(R u95 (R u79 Z758 79) 95),(R Z1980 u47 47),Z2802,Z3942⟩,⟨Z1023,Z2117,Z3010,(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4141,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1453,Z2335,Z3651⟩,⟨Z584,(R u98 Z1827 98),(R u55 Z2607 55),Z3866⟩,⟨(R u79 Z804 79),Z2025,(R u55 Z2862 55),Z3960⟩,⟨(R u82 Z1115 82),Z2185,(R (R Z3120 u123 123) u128 128),(R Z4059 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4081,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1229 u87 87) u96 96),Z2240,Z3333⟩,⟨⟨Z401,Z4163,Z401,Z401⟩,Z1620,Z2370,Z3745⟩,⟨Z638,Z1892,Z2696,Z3909⟩,⟨(R u82 Z906 82),Z2057,(R (R Z2935 u59 59) u61 61),Z4010⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4112,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1316 82),Z2268,Z3496⟩,⟨(R u65 Z452 65),(R u98 Z1742 98),(R Z2461 u64 64),Z3795⟩,⟨Z704,(R u98 Z1938 98),Z2767,Z3928⟩,⟨(R u18 Z983 18),Z2096,Z2989,(R Z4028 u87 87)⟩⟩,⟨⟨⟨Z281,Z4129,Z281,Z281⟩,Z1399,Z2311,Z3618⟩,⟨Z532,Z1791,(R u34 (R u18 Z2557 18) 34),Z3841⟩,⟨(R (R u79 Z772 79) u111 111),Z1997,(R u63 (R u55 Z2811 55) 63),(R Z3946 u96 96)⟩,⟨Z1059,(R u98 Z2148 98),Z3016,(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4145,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1473 u31 31) u61 61),Z2343,Z3663⟩,⟨Z594,(R u98 Z1837 98),(R Z2643 u119 119),Z3875⟩,⟨(R u79 Z810 79),Z2031,(R u55 Z2869 55),(R Z3984 u91 91)⟩,⟨Z1130,(R (R Z2196 u47 47) u59 59),(R (R Z3198 u61 61) u64 64),(R Z4063 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4069 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1184,(R Z2218 u111 111),Z3222⟩,⟨⟨Z382,Z4151,Z382,Z382⟩,Z1507,Z2357,Z3716⟩,⟨Z608,Z1850,Z2653,Z3881⟩,⟨Z821,Z2043,Z2904,Z3994⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4095,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1259,Z2254,Z3359⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1663 1) 34),Z2377,Z3761⟩,⟨Z653,(R Z1900 u97 97),(R u55 Z2704 55),Z3915⟩,⟨(R u82 Z914 82),Z2064,(R (R Z2959 u123 123) u125 125),Z4016⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4117,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1329 82),Z2273,Z3578⟩,⟨Z486,Z1754,(R (R Z2482 u111 111) u128 128),Z3816⟩,⟨Z720,(R u98 Z1949 98),Z2783,Z3933⟩,⟨(R u82 Z1000 82),Z2106,Z2995,(R Z4033 u87 87)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4134,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1412,(R (R Z2326 u111 111) u125 125),Z3635⟩,⟨Z547,Z1799,(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨Z791,(R (R Z2010 u111 111) u119 119),(R u63 (R u55 Z2821 55) 63),Z3952⟩,⟨(R u18 Z1094 18),(R u98 Z2158 98),(R (R Z3094 u59 59) u64 64),(R (R Z4050 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4073 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1192,Z2223,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z387,Z4156,Z387,Z387⟩,Z1516,Z2362,Z3724⟩,⟨Z614,Z1875,Z2679,(R Z3900 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2047,(R (R Z2910 u119 119) u128 128),Z4000⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4104,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1288,Z2258,Z3439⟩,⟨(R u65 Z440 65),(R u34 Z1719 34),Z2448,Z3765⟩,⟨Z671,(R u34 Z1906 34),Z2736,Z3920⟩,⟨Z934,Z2080,(R (R Z2964 u123 123) u125 125),(R Z4020 u87 87)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4121,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1344,Z2283,Z3593⟩,⟨Z497,Z1778,Z2488,Z3823⟩,⟨(R u95 (R u79 Z753 79) 95),(R u55 Z1961 55),Z2793,Z3937⟩,⟨(R u82 Z1010 82),(R Z2114 u97 97),Z3003,(R Z4038 u91 91)⟩⟩,⟨⟨⟨Z307,Z4138,Z307,Z307⟩,Z1440,Z2331,Z3642⟩,⟨Z565,(R u34 Z1811 34),(R u55 Z2601 55),Z3862⟩,⟨Z795,Z2017,(R u55 Z2829 55),Z3957⟩,⟨(R u82 Z1109 82),Z2166,Z3113,(R Z4055 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4077 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1202,Z2230,Z3325⟩,⟨⟨Z398,Z4160,Z398,Z398⟩,(R (R Z1548 u93 93) u96 96),Z2367,Z3738⟩,⟨Z618,Z1886,Z2690,Z3906⟩,⟨(R u82 Z901 82),Z2054,Z2922,Z4007⟩⟩,⟨⟨⟨Z186,Z4109,Z186,Z186⟩,(R u18 Z1299 18),Z2265,Z3491⟩,⟨(R u65 Z447 65),(R u98 Z1737 98),(R (R Z2458 u47 47) u64 64),Z3774⟩,⟨Z701,(R u98 Z1932 98),(R (R Z2750 u119 119) u125 125),(R Z3924 u93 93)⟩,⟨Z970,Z2091,Z2971,(R Z4025 u87 87)⟩⟩,⟨⟨⟨Z275,Z4126,Z275,Z275⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3614⟩,⟨Z512,Z1782,(R Z2538 u97 97),Z3835⟩,⟨(R u95 (R u79 Z762 79) 95),Z1985,Z2804,(R Z3943 u87 87)⟩,⟨Z1025,(R u34 Z2125 34),Z3012,(R Z4042 u91 91)⟩⟩,⟨⟨⟨Z333,Z4142,Z333,Z333⟩,(R (R Z1469 u31 31) u61 61),Z2337,Z3652⟩,⟨Z588,(R u98 Z1828 98),Z2623,Z3868⟩,⟨(R u79 Z805 79),Z2026,(R u55 Z2863 55),(R Z3981 u87 87)⟩,⟨(R u82 Z1119 82),(R (R Z2191 u47 47) u59 59),(R (R Z3122 u123 123) u128 128),(R Z4060 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4083,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1230 u87 87) u96 96),Z2242,Z3335⟩,⟨⟨Z403,Z4164,Z403,Z403⟩,(R (R Z1628 u31 31) u64 64),Z2371,Z3756⟩,⟨(R u79 Z645 79),Z1893,Z2697,Z3911⟩,⟨(R u82 Z907 82),Z2058,(R (R Z2938 u59 59) u61 61),Z4012⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4113,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1319 82),Z2269,Z3553⟩,⟨Z455,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2472,Z3799⟩,⟨Z705,(R u98 Z1942 98),Z2773,Z3929⟩,⟨(R u18 Z985 18),Z2097,Z2990,(R Z4029 u87 87)⟩⟩,⟨⟨⟨Z287,Z4130,Z287,Z287⟩,Z1400,Z2320,Z3619⟩,⟨(R u79 Z539 79),Z1792,(R u34 (R u18 Z2560 18) 34),Z3847⟩,⟨Z777,(R (R Z2005 u111 111) u119 119),(R u63 (R u55 Z2814 55) 63),Z3947⟩,⟨(R (R Z1070 u87 87) u93 93),(R u98 Z2151 98),Z3017,(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R Z349 u87 87),Z4146,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1500,Z2344,Z3665⟩,⟨Z596,(R u98 Z1838 98),(R (R Z2645 u119 119) u123 123),Z3876⟩,⟨(R u79 Z812 79),Z2039,(R Z2885 u64 64),(R Z3985 u93 93)⟩,⟨(R u55 Z1133 55),Z2198,(R (R Z3199 u61 61) u64 64),(R Z4064 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4070 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1187,(R (R Z2219 u111 111) u123 123),Z3223⟩,⟨⟨Z383,Z4153,Z383,Z383⟩,Z1509,Z2358,Z3718⟩,⟨Z610,Z1852,Z2664,Z3895⟩,⟨(R u18 (R u1 Z838 1) 18),Z2044,(R (R Z2906 u119 119) u128 128),Z3996⟩⟩,⟨⟨⟨Z139,Z4099,Z139,Z139⟩,Z1271,Z2255,Z3399⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1666 1) 34),Z2380,Z3762⟩,⟨(R u79 Z657 79),(R Z1901 u97 97),Z2710,Z3916⟩,⟨(R u82 (R Z916 u66 66) 82),Z2067,(R (R Z2960 u123 123) u125 125),(R (R Z4017 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4118,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1331 82),Z2274,Z3579⟩,⟨Z488,Z1763,(R (R Z2484 u111 111) u128 128),Z3817⟩,⟨Z721,(R u98 Z1950 98),Z2787,Z3934⟩,⟨(R u82 Z1007 82),Z2109,Z2997,(R (R Z4034 u91 91) u93 93)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4135,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1413,(R (R Z2328 u111 111) u125 125),Z3637⟩,⟨(R u79 Z551 79),(R u34 Z1800 34),(R u98 (R u82 Z2587 82) 98),Z3859⟩,⟨Z792,Z2011,(R u63 (R u55 Z2823 55) 63),Z3954⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),(R (R Z3096 u59 59) u64 64),(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4074 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1197,Z2224,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z389,Z4157,Z389,Z389⟩,Z1545,Z2363,Z3733⟩,⟨Z615,Z1880,Z2680,(R Z3901 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2051,(R Z2911 u128 128),Z4004⟩⟩,⟨⟨⟨Z172,Z4105,Z172,Z172⟩,(R u18 Z1290 18),Z2259,Z3451⟩,⟨(R u65 Z441 65),(R u34 (R Z1729 u2 2) 34),Z2450,Z3767⟩,⟨Z674,(R u34 Z1911 34),(R (R Z2747 u119 119) u125 125),Z3921⟩,⟨Z935,Z2083,Z2965,(R Z4022 u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4122,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2297 u47 47) u61 61),Z3595⟩,⟨Z498,Z1779,Z2511,Z3829⟩,⟨(R u79 Z755 79),(R u55 Z1964 55),Z2794,Z3938⟩,⟨(R u82 Z1011 82),(R Z2115 u97 97),Z3004,(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4139,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1441 u91 91) u96 96),Z2332,Z3644⟩,⟨Z571,Z1824,Z2604,Z3863⟩,⟨Z796,Z2019,Z2859,Z3958⟩,⟨(R u82 Z1113 82),Z2170,(R (R Z3118 u123 123) u128 128),(R Z4056 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4078 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1224,Z2233,Z3327⟩,⟨⟨Z399,Z4161,Z399,Z399⟩,Z1617,Z2368,Z3739⟩,⟨Z628,Z1887,Z2691,Z3907⟩,⟨(R u82 Z902 82),Z2055,(R (R Z2933 u59 59) u61 61),Z4008⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4110,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1303 18),Z2266,Z3493⟩,⟨(R u65 Z449 65),(R u98 Z1739 98),(R (R Z2459 u47 47) u64 64),Z3793⟩,⟨Z702,(R u98 Z1936 98),(R (R Z2752 u119 119) u125 125),(R Z3925 u96 96)⟩,⟨(R u18 Z974 18),Z2093,Z2972,(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z276,Z4127,Z276,Z276⟩,Z1394,Z2307,Z3615⟩,⟨Z522,Z1789,(R Z2539 u97 97),Z3837⟩,⟨(R u95 (R u79 Z764 79) 95),Z1988,Z2805,(R Z3944 u91 91)⟩,⟨Z1037,(R u34 Z2137 34),Z3013,(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4143,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1470 u31 31) u61 61),Z2339,Z3656⟩,⟨Z589,(R u98 Z1829 98),(R (R Z2641 u119 119) u123 123),Z3873⟩,⟨(R u79 Z807 79),Z2028,(R u55 Z2865 55),(R Z3982 u87 87)⟩,⟨(R u82 Z1120 82),(R (R Z2193 u47 47) u59 59),(R Z3123 u128 128),(R Z4061 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4085,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1235,Z2250,Z3337⟩,⟨⟨Z404,Z4165,Z404,Z404⟩,(R (R Z1629 u31 31) u64 64),Z2374,Z3758⟩,⟨(R u79 Z646 79),Z1894,Z2699,Z3912⟩,⟨(R u82 Z909 82),Z2059,Z2946,Z4013⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4114,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1323 82),Z2270,Z3560⟩,⟨Z471,Z1746,Z2474,Z3800⟩,⟨Z706,(R u98 Z1943 98),Z2776,Z3930⟩,⟨(R u82 Z997 82),Z2100,Z2991,(R Z4030 u87 87)⟩⟩,⟨⟨⟨Z288,Z4131,Z288,Z288⟩,Z1401,(R (R Z2323 u111 111) u125 125),Z3620⟩,⟨Z542,(R Z1794 u97 97),(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨Z788,(R Z2006 u111 111),(R u63 (R u55 Z2815 55) 63),Z3949⟩,⟨(R (R Z1071 u87 87) u93 93),(R u98 Z2152 98),Z3071,(R Z4047 u91 91)⟩⟩,⟨⟨⟨Z377,Z4148,Z377,Z377⟩,Z1501,Z2345,Z3670⟩,⟨Z599,(R u98 Z1839 98),(R (R Z2646 u119 119) u123 123),Z3877⟩,⟨Z814,Z2040,Z2897,(R Z3986 u93 93)⟩,⟨(R u55 Z1136 55),Z2200,(R (R Z3200 u61 61) u64 64),(R Z4065 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4071 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1190,(R (R Z2221 u111 111) u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z385,Z4154,Z385,Z385⟩,Z1510,Z2359,Z3719⟩,⟨Z612,Z1854,Z2670,Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),Z2045,(R (R Z2907 u119 119) u128 128),Z3998⟩⟩,⟨⟨⟨Z141,Z4101,Z141,Z141⟩,(R (R Z1282 u91 91) u93 93),Z2256,Z3415⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1668 1) 34),Z2381,Z3763⟩,⟨(R u79 Z659 79),(R Z1903 u97 97),(R u55 Z2713 55),Z3917⟩,⟨Z917,Z2070,(R (R Z2961 u123 123) u125 125),(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4119,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1332 82),Z2275,Z3589⟩,⟨Z491,Z1769,(R (R Z2485 u111 111) u128 128),Z3818⟩,⟨Z722,Z1955,Z2788,Z3935⟩,⟨(R u82 Z1008 82),(R Z2111 u97 97),Z2998,(R (R Z4035 u91 91) u96 96)⟩⟩,⟨⟨⟨Z300,Z4136,Z300,Z300⟩,Z1414,Z2329,Z3639⟩,⟨(R u79 Z556 79),(R u34 Z1802 34),Z2594,Z3860⟩,⟨Z793,Z2013,(R u63 (R u55 Z2824 55) 63),Z3955⟩,⟨(R u82 Z1107 82),(R u98 Z2161 98),(R Z3097 u64 64),(R Z4053 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4075 u96 96),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1199,Z2228,(R Z3229 u128 128)⟩,⟨⟨Z393,Z4158,Z393,Z393⟩,Z1546,Z2364,Z3735⟩,⟨Z616,Z1881,Z2681,(R Z3902 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2052,Z2912,Z4005⟩⟩,⟨⟨⟨Z184,Z4107,Z184,Z184⟩,(R u18 Z1293 18),Z2261,Z3488⟩,⟨(R u65 Z443 65),(R u98 Z1735 98),Z2453,Z3769⟩,⟨Z694,(R u34 Z1916 34),(R (R Z2748 u119 119) u125 125),(R Z3922 u87 87)⟩,⟨Z953,Z2086,Z2966,(R Z4023 u87 87)⟩⟩,⟨⟨⟨Z244,Z4123,Z244,Z244⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3596⟩,⟨Z504,Z1780,Z2525,Z3830⟩,⟨(R u95 (R u79 Z756 79) 95),(R u55 Z1970 55),Z2795,Z3939⟩,⟨(R u82 Z1012 82),(R Z2116 u97 97),Z3007,(R Z4040 u91 91)⟩⟩,⟨⟨⟨Z330,Z4140,Z330,Z330⟩,(R (R Z1442 u91 91) u96 96),Z2333,Z3649⟩,⟨Z579,(R u98 Z1826 98),(R u55 Z2606 55),Z3864⟩,⟨Z797,Z2020,(R u55 Z2860 55),Z3959⟩,⟨(R u82 Z1114 82),Z2174,(R (R Z3119 u123 123) u128 128),(R Z4058 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4079,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1227,Z2235,Z3328⟩,⟨⟨Z400,Z4162,Z400,Z400⟩,Z1618,Z2369,Z3741⟩,⟨Z637,Z1888,Z2692,Z3908⟩,⟨(R u82 Z903 82),Z2056,(R (R Z2934 u59 59) u61 61),Z4009⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4111,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1306 18),Z2267,Z3495⟩,⟨(R u65 Z450 65),(R u98 Z1740 98),(R (R Z2460 u47 47) u64 64),Z3794⟩,⟨Z703,(R u98 Z1937 98),Z2753,Z3926⟩,⟨(R u18 Z981 18),Z2094,Z2977,(R Z4027 u87 87)⟩⟩,⟨⟨⟨Z277,Z4128,Z277,Z277⟩,Z1395,Z2309,Z3616⟩,⟨Z528,Z1790,(R u34 (R u18 Z2551 18) 34),Z3840⟩,⟨(R u95 (R u79 Z767 79) 95),Z1991,(R u63 (R u55 Z2808 55) 63),(R Z3945 u93 93)⟩,⟨Z1038,(R u98 Z2145 98),Z3015,(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4144,(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1471 u31 31) u61 61),Z2341,Z3661⟩,⟨Z593,(R u98 Z1836 98),(R (R Z2642 u119 119) u123 123),Z3874⟩,⟨(R u79 Z808 79),Z2029,(R u55 Z2866 55),(R Z3983 u91 91)⟩,⟨Z1126,(R (R Z2195 u47 47) u59 59),Z3177,(R Z4062 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4091,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1248,Z2252,Z3339⟩,⟨⟨Z405,Z4166,Z405,Z405⟩,(R (R Z1630 u31 31) u64 64),Z2375,Z3759⟩,⟨(R u79 Z648 79),Z1898,Z2700,Z3913⟩,⟨(R u82 Z910 82),Z2060,Z2948,Z4014⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4115,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1325 82),Z2271,Z3572⟩,⟨Z472,Z1751,Z2476,Z3810⟩,⟨Z718,(R u98 Z1944 98),Z2781,Z3931⟩,⟨(R u82 Z998 82),Z2102,Z2992,(R Z4031 u87 87)⟩⟩,⟨⟨⟨Z293,Z4132,Z293,Z293⟩,Z1403,(R Z2324 u111 111),Z3632⟩,⟨(R u79 Z543 79),(R Z1795 u97 97),(R u98 (R u82 Z2577 82) 98),Z3849⟩,⟨Z789,(R (R Z2008 u111 111) u119 119),(R u63 (R u55 Z2817 55) 63),Z3950⟩,⟨Z1076,(R u98 Z2154 98),(R (R Z3092 u59 59) u64 64),(R Z4048 u91 91)⟩⟩,⟨⟨⟨Z378,Z4149,Z378,Z378⟩,Z1503,Z2354,Z3683⟩,⟨Z600,(R u98 Z1840 98),Z2647,Z3878⟩,⟨Z816,Z2041,Z2898,(R Z3987 u96 96)⟩,⟨(R u55 Z1142 55),Z2211,(R (R Z3201 u61 61) u64 64),(R Z4067 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
