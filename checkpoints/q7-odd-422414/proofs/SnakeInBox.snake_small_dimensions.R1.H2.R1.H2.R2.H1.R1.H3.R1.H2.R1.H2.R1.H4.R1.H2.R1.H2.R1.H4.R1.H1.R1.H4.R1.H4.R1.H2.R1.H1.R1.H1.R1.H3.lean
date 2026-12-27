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
private def s2398284 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 136354072559706) (lf 548871) (lf 548871)) (lf 35737416622125) (lf 119311441666201) (lf 3408175)) (node (lf 114908697059469) (lf 35738222026797) (lf 123709823844560) (lf 3309933)) (node (lf 50031738724379) (lf 58829979639883) (lf 110016382146554406048989228) (lf 117658213859356)) (node (lf 10773348927599370633250) (lf 123709085524113) (lf 942167) (lf 16643981366))) (node (node (node (lf 13355835527) (lf 16242221170) (lf 13355835527) (lf 13355835527)) (lf 32439284441139) (lf 1558296054712582170) (lf 3473729)) (node (lf 14161191059) (lf 1441187618913452064) (lf 1941733) (lf 3391869)) (node (lf 121506572230805) (lf 1053962173263995018) (lf 9298226494919463764140) (lf 524323)) (node (lf 127004935774343) (lf 133605361377491) (lf 136905574121688) (lf 548928))) (node (node (node (lf 11476770955) (lf 138554572243056) (lf 11476770955) (lf 11476770955)) (lf 12148170901) (lf 68725987057693) (lf 3490127)) (node (lf 99516339658901) (lf 1630279) (lf 108807751456828358694338600) (lf 119856431841296)) (node (lf 87971266216078) (lf 1695823) (lf 7718330451) (lf 16644333688)) (node (lf 12416524425) (lf 16443416787) (lf 139104597409980) (lf 15704342595))) (node (node (lf 1171471) (lf 66524279136281) (lf 139103053652125) (lf 3539297)) (node (lf 84122774184073) (lf 5973352521) (lf 1630362445917274154) (lf 117657945423896)) (node (lf 15100813465) (lf 62128917192781) (lf 136905641320661) (lf 16241279022)) (node (lf 7315234829) (lf 118761685926038) (lf 3490065) (lf 119861129461846)))) (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 62126769446959) (lf 136903762026649) (lf 3162419)) (node (lf 114910844559497) (lf 68723570860077) (lf 1859683) (lf 3408241)) (node (lf 10537361547) (lf 129206509478091) (lf 132507057873101) (lf 126454307012636)) (node (lf 1417385) (lf 8265082710607389065360) (lf 712759) (lf 13825065018))) (node (node (node (lf 7305658333200028598407) (lf 16913309820) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 133602810945683) (lf 120960977617098) (lf 3178821)) (node (lf 12013756563) (lf 614467) (lf 7047274535) (lf 3539325)) (node (lf 8117414157133615939732) (lf 7315628109) (lf 1657386792527921200) (lf 14362632278)) (node (lf 7046766631) (lf 1089990970954121427) (lf 136904768684216) (lf 15033172032))) (node (node (lf 13624270987) (lf 16443187381) (lf 123709890977949) (lf 3342675)) (node (lf 1237015) (lf 118211393167559) (lf 136904835915977) (lf 128652524994576)) (node (lf 53328528777241) (lf 1504245711217672206) (lf 133605898215603) (lf 475182)) (node (lf 32438747504683) (lf 14564368533) (lf 3162371) (lf 16912449603))) (node (node (lf 9731956871) (lf 66524816023577) (lf 9298167940976811278492) (lf 3309923)) (node (lf 119309428007063) (lf 14027399367) (lf 129758144512202) (lf 126454038577176)) (node (lf 123705863938193) (lf 132505178595533) (lf 134706483601589) (lf 524342)) (node (lf 12685025453) (lf 66526963769431) (lf 3522841) (lf 126458199326806)))) (node (node (node (node (lf 89070240874630) (lf 136354475212896) (lf 89070240874630) (lf 89070240874630)) (lf 35737416572945) (lf 136903761928345) (lf 3473723)) (node (lf 7674638256168252850316) (lf 68723839311901) (lf 1089997568963535010) (lf 3539313)) (node (lf 14698111123) (lf 129206375243915) (lf 130307900154029) (lf 136349911810076)) (node (lf 1876141) (lf 8855446076609772716176) (lf 8121131065) (lf 827450))) (node (node (node (lf 900812294115631238) (lf 136354877866086) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825639475) (lf 120410617757850) (lf 3293509)) (node (lf 1220629) (lf 11953940565911115726914) (lf 127558852821158) (lf 10939924496)) (node (lf 10805797015) (lf 13758980237) (lf 132506789224625) (lf 1876131)) (node (lf 7046766601) (lf 5973385299) (lf 1711436585663037500) (lf 16107044928))) (node (node (lf 7453250302387237781643) (lf 3825655859) (lf 121510733389981) (lf 3490139)) (node (lf 14429659287) (lf 127008023109831) (lf 136904835670185) (lf 138548129792016)) (node (lf 35736342700049) (lf 114363102445710) (lf 1099011914909499570) (lf 14362001454)) (node (lf 128654404575394) (lf 9003002018649834406036) (lf 3293443) (lf 13825253454))) (node (node (lf 13892706439) (lf 136351858458792) (lf 53332287299617) (lf 3309929)) (node (lf 7969714099905612644488) (lf 14564335817) (lf 129207784521898) (lf 136349643374616)) (node (lf 417827) (lf 114912858284177) (lf 9150688575524852891828) (lf 14630469686)) (node (lf 15906218125) (lf 66526963769369) (lf 3227941) (lf 136353804124246)))) (node (node (node (node (lf 11208302727) (lf 15704342629) (lf 11208302727) (lf 11208302727)) (lf 132503030800529) (lf 9150593986187708924056) (lf 3350935)) (node (lf 3422773267) (lf 103915929829532) (lf 893029) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 129207314768011) (lf 139104127393965) (lf 442403)) (node (lf 30239724216359) (lf 133605092925651) (lf 66528306077785) (lf 16107044922))) (node (node (node (lf 5033287691) (lf 136355146301546) (lf 5033287691) (lf 5033287691)) (lf 7852204085) (lf 53332555816989) (lf 3162443)) (node (lf 10182981059645284720658) (lf 1745101) (lf 1908841) (lf 9664200720)) (node (lf 1319055) (lf 15906611405) (lf 132506722107568) (lf 16107462768)) (node (lf 15637749927) (lf 7852466261) (lf 139104664527037) (lf 13825065027))) (node (node (lf 112709673787531) (lf 35737953558581) (lf 139103322218701) (lf 3408225)) (node (lf 963853893275631750) (lf 963883583378350214) (lf 1925227) (lf 10200989720)) (node (lf 10805813401) (lf 62127843434569) (lf 68727329415221) (lf 1876014)) (node (lf 4094042157) (lf 119311441649815) (lf 3514795) (lf 131955220676686))) (node (node (lf 82209907429036952849072140) (lf 1414163272302936090) (lf 1585320401054597152) (lf 3457387)) (node (lf 1269787) (lf 14564270217) (lf 68726792478797) (lf 10469425180)) (node (lf 1466531) (lf 132506252353741) (lf 991335) (lf 15435874358)) (node (lf 1360113478899417102) (lf 123709622509769) (lf 3162407) (lf 126458467762266))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138553095848026) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416622121) (lf 136903762043033) (lf 3457327)) (node (lf 97316511015049) (lf 35738222026781) (lf 123709823844512) (lf 3342701)) (node (lf 50031738707987) (lf 99739700883462732043010058) (lf 110016824868412175078228012) (lf 119857237147676)) (node (lf 1384611) (lf 132505178546321) (lf 942135) (lf 16912449590))) (node (node (node (lf 11208417415) (lf 16643981413) (lf 11208417415) (lf 11208417415)) (lf 32439284424723) (lf 1558295504352788506) (lf 3506497)) (node (lf 10403111059) (lf 1441187618913386528) (lf 2007269) (lf 3416479)) (node (lf 103914386186381) (lf 1053962173398212746) (lf 9298240007367613317292) (lf 1335360)) (node (lf 92370185240710) (lf 120410953375891) (lf 136905574121656) (lf 13825065024))) (node (node (node (lf 13624254603) (lf 136355683172466) (lf 13624254603) (lf 13624254603)) (lf 16443154611) (lf 123709890978005) (lf 3539279)) (node (lf 117108525703317) (lf 56630151028807) (lf 136905372803303) (lf 123154966773776)) (node (lf 1318945) (lf 1504246261309063238) (lf 7718330419) (lf 16912449571)) (node (lf 15637881001) (lf 14295916693) (lf 139104597278908) (lf 16107044931))) (node (node (lf 43433863553039) (lf 35737953542169) (lf 9298167940976811344076) (lf 3162467)) (node (lf 101715094462613) (lf 7047159881) (lf 1630361895557480490) (lf 119856968712216)) (node (lf 15100813457) (lf 62128917192777) (lf 136905641320629) (lf 16643981358)) (node (lf 11879686315) (lf 118761685827734) (lf 3522833) (lf 123159664394326)))) (node (node (node (node (lf 1204363) (lf 128657893703776) (lf 1204363) (lf 1204363)) (lf 62125695688721) (lf 136904298930377) (lf 3309875)) (node (lf 114910844690577) (lf 68723570860061) (lf 106994141352965631956762658) (lf 3457393)) (node (lf 14698127515) (lf 113813212455051) (lf 132507057873069) (lf 128653330300956)) (node (lf 1482921) (lf 8855378520966094717072) (lf 2039929) (lf 14362001466))) (node (node (node (lf 84122371432583) (lf 128658296356966) (lf 84122371432583) (lf 84122371432583)) (lf 98968060313746) (lf 990912328639266970) (lf 3195205)) (node (lf 14161240211) (lf 680003) (lf 6912794663) (lf 3383707)) (node (lf 8117414157133615939724) (lf 14027432139) (lf 1657386792527724592) (lf 14631067738)) (node (lf 3825606697) (lf 981902380739747986) (lf 1121530463204868280) (lf 1876032))) (node (node (lf 11476885643) (lf 12685058197) (lf 139103053766869) (lf 3359067)) (node (lf 10268893331) (lf 127007486189767) (lf 136904835915945) (lf 131951059927056)) (node (lf 35736342732817) (lf 114912858300615) (lf 134156727894226) (lf 524334)) (node (lf 58827831894059) (lf 16443482325) (lf 3187075) (lf 117661569302606))) (node (node (lf 113809185431687) (lf 136901614280857) (lf 9298154428528259072156) (lf 3342691)) (node (lf 119309428007061) (lf 14564270279) (lf 129758144512170) (lf 128653061865496)) (node (lf 123705863905425) (lf 114912858316945) (lf 139104933028053) (lf 548918)) (node (lf 15906250925) (lf 53332287348761) (lf 3375389) (lf 128657222615126)))) (node (node (node (node (lf 2617368583) (lf 138553498501216) (lf 2617368583) (lf 2617368583)) (lf 62126769446953) (lf 9150593986187843240136) (lf 3506491)) (node (lf 7674638256168252850312) (lf 95509714816837451367415836) (lf 1089999767986790562) (lf 3309941)) (node (lf 14698111115) (lf 129207314800843) (lf 139104396091597) (lf 138548935098396)) (node (lf 1876149) (lf 1728595) (lf 8121032793) (lf 1876026))) (node (node (node (lf 900812294652502150) (lf 138553901154406) (lf 900812294652502150) (lf 900812294652502150)) (lf 7852171315) (lf 1810525) (lf 3342661)) (node (lf 15944596496403) (lf 1679561) (lf 1044962122311188646) (lf 9664053264)) (node (lf 1319067) (lf 14832771277) (lf 132506990739664) (lf 15436374118)) (node (lf 11879653543) (lf 7852433491) (lf 1711436585662906428) (lf 16241279040))) (node (node (lf 9887797121271134789642) (lf 3825655847) (lf 139103053766813) (lf 3539291)) (node (lf 118207768879239) (lf 118211393151111) (lf 8855486620552901755048) (lf 85772107743256)) (node (lf 53328528744465) (lf 113813011087502) (lf 133605831098546) (lf 14630469678)) (node (lf 128654337392778) (lf 1761367) (lf 3326211) (lf 15369617486))) (node (node (lf 927820697673220230) (lf 33539064422427) (lf 1585320401323098192) (lf 3342697)) (node (lf 7969822190145161576596) (lf 15638077641) (lf 1941613) (lf 138548666662936)) (node (lf 811043) (lf 132506252353743) (lf 9298262528114529304756) (lf 15033172022)) (node (lf 8707709976289488486540) (lf 123709622509781) (lf 3260709) (lf 138552827412566)))) (node (node (node (node (lf 13355786375) (lf 15705350250) (lf 13355786375) (lf 13355786375)) (lf 97318323159184) (lf 1794139) (lf 3375425)) (node (lf 5570256915) (lf 138551150149804) (lf 958565) (lf 3187075)) (node (lf 85837127663781805736280076) (lf 1053962173398221003) (lf 9298240007368016167116) (lf 1335350)) (node (lf 30239724199943) (lf 118211795902611) (lf 136905641238745) (lf 16241279034))) (node (node (node (lf 2885902347) (lf 138554169589866) (lf 2885902347) (lf 2885902347)) (lf 7852236853) (lf 68725718605853) (lf 3359055)) (node (lf 86321931657363) (lf 1876173) (lf 66528037642343) (lf 9664225296)) (node (lf 1269911) (lf 14832738445) (lf 1085497268139327664) (lf 16241279011)) (node (lf 12416589993) (lf 5973385237) (lf 139104664395965) (lf 14362001475))) (node (node (lf 112710479093899) (lf 35737953558569) (lf 123709890863261) (lf 3473761)) (node (lf 31337759285257) (lf 1035941177416278150) (lf 59930564976683) (lf 10201022488)) (node (lf 10805813393) (lf 62128917192783) (lf 68727597867061) (lf 15435874350)) (node (lf 3288702989) (lf 118211661586583) (lf 3547567) (lf 133054732320846))) (node (node (lf 82209907429036952849072136) (lf 1414162721943142426) (lf 12986944727638820388896) (lf 3506539)) (node (lf 32437539397651) (lf 15638012041) (lf 68726792478765) (lf 10469457948)) (node (lf 1859747) (lf 123709085556881) (lf 991319) (lf 15704342582)) (node (lf 1360113478899384334) (lf 136904298930391) (lf 3309863) (lf 128657491050586))))) (node (node (node (node (node (lf 1138823) (lf 15033213024) (lf 1138823) (lf 1138823)) (lf 62125695688745) (lf 136904298930389) (lf 3506479)) (node (lf 114908697059465) (lf 68723839311931) (lf 123709823778976) (lf 3285391)) (node (lf 50031738707979) (lf 99740291233316286277107722) (lf 110016824881924623227781164) (lf 123155772080156)) (node (lf 1417379) (lf 132506252353681) (lf 843863) (lf 524346))) (node (node (node (lf 13355901063) (lf 16644874360) (lf 13355901063) (lf 13355901063)) (lf 63225878470707) (lf 121510733439179) (lf 3522881)) (node (lf 12013723795) (lf 1441187618644951072) (lf 1892455) (lf 3473789)) (node (lf 6936696433977169445004) (lf 1679437) (lf 1974385) (lf 13825761358)) (node (lf 1384489) (lf 133605092909203) (lf 136905573990584) (lf 14362001472))) (node (node (node (lf 10403045515) (lf 138554706460786) (lf 10403045515) (lf 10403045515)) (lf 12685090997) (lf 123709890977997) (lf 3277139)) (node (lf 117110136348821) (lf 56630687948871) (lf 132506789404873) (lf 15369109520)) (node (lf 18143888220177) (lf 1504246261309063182) (lf 134706483716307) (lf 16912769148)) (node (lf 15637749897) (lf 14832836821) (lf 139104060407996) (lf 16241279043))) (node (node (lf 9731956875) (lf 35737953443865) (lf 8265136760400524181660) (lf 3195235)) (node (lf 119307280507029) (lf 7047028745) (lf 130307900334283) (lf 123155503644696)) (node (lf 88521223381137) (lf 62128917192721) (lf 139104664576213) (lf 16912449582)) (node (lf 12684992683) (lf 118211594469526) (lf 3277077) (lf 14362124374)))) (node (node (node (node (lf 1335435) (lf 131956428636256) (lf 1335435) (lf 1335435)) (lf 35737416605713) (lf 123709622395033) (lf 3359035)) (node (lf 6493974569610265067656) (lf 68723839311925) (lf 133606435250403) (lf 3482023)) (node (lf 120407060603027) (lf 129207314784459) (lf 139104127639757) (lf 131951865233436)) (node (lf 1876137) (lf 8855446076609906966672) (lf 8121131113) (lf 14630469690))) (node (node (node (lf 92919001391241) (lf 131956831289446) (lf 92919001391241) (lf 92919001391241)) (lf 133052988022946) (lf 120960977617050) (lf 3227973)) (node (lf 14161436819) (lf 811075) (lf 128108608643271) (lf 83572547584016)) (node (lf 8117414155484147122316) (lf 14832738507) (lf 1657386792259289136) (lf 15033172003)) (node (lf 7046832169) (lf 1089990970819895442) (lf 2072701) (lf 15435874368))) (node (node (lf 13624369291) (lf 16443220149) (lf 121510733455517) (lf 3391835)) (node (lf 118207768879251) (lf 127008023060679) (lf 136905372803273) (lf 133050571571216)) (node (lf 53328528777233) (lf 114363102478534) (lf 134156727894194) (lf 548910)) (node (lf 90068884478223274941366282) (lf 14832803989) (lf 3195139) (lf 119860592590926))) (node (node (lf 13892722831) (lf 136901614182553) (lf 9298167940976408625308) (lf 3178857)) (node (lf 101715631349897) (lf 15638012103) (lf 1062978719843958954) (lf 131951596797976)) (node (lf 319523) (lf 123709085573321) (lf 139104933028021) (lf 13825065014)) (node (lf 12684992653) (lf 53332287332377) (lf 3522845) (lf 131955757547606)))) (node (node (node (node (lf 4764852231) (lf 15435874405) (lf 4764852231) (lf 4764852231)) (lf 62126769446929) (lf 8265118743802991411352) (lf 3522875)) (node (lf 7674638256168252833928) (lf 139100905971869) (lf 827491) (lf 3342709)) (node (lf 981870491076804746) (lf 120410416439435) (lf 139104396091565) (lf 376867)) (node (lf 1026919682631073954) (lf 102158438002440724053245970) (lf 8121032761) (lf 15435874362))) (node (node (node (lf 5033271307) (lf 131957099724906) (lf 5033271307) (lf 5033271307)) (lf 4094107701) (lf 53332555817037) (lf 3211591)) (node (lf 29139004497941) (lf 1745097) (lf 127558852591782) (lf 9664118800)) (node (lf 10805764239) (lf 15906513101) (lf 132506990739632) (lf 15704809578)) (node (lf 12416524455) (lf 5704933397) (lf 1711436585126035516) (lf 16643981376))) (node (node (lf 86321394720907) (lf 3691405351) (lf 139103322218709) (lf 3318163)) (node (lf 14429642899) (lf 127007486173319) (lf 9150634525732254580904) (lf 10939990040)) (node (lf 53330676293657) (lf 1712209) (lf 2007157) (lf 15033172014)) (node (lf 1417261) (lf 119311441748167) (lf 3350935) (lf 126457662455886))) (node (node (lf 1187857) (lf 1414163272303001642) (lf 1585320401323098144) (lf 3359083)) (node (lf 7969822190145161576584) (lf 14027399305) (lf 68727060930667) (lf 10940022812)) (node (lf 1368227) (lf 123709085573265) (lf 9298276040562678857908) (lf 827446)) (node (lf 26941189349391) (lf 136903762043093) (lf 3309861) (lf 123159932829786)))) (node (node (node (node (lf 10134610055) (lf 16107044965) (lf 10134610055) (lf 10134610055)) (lf 131953275011240) (lf 1558296054712647754) (lf 3408193)) (node (lf 10403094675) (lf 35738221944865) (lf 1876195) (lf 3219847)) (node (lf 86322065875085) (lf 981897982156300426) (lf 9298240007368016167084) (lf 475171)) (node (lf 56628540203047) (lf 133605361361107) (lf 136905641238713) (lf 16643981370))) (node (node (node (lf 9597722763) (lf 133057014022256) (lf 9597722763) (lf 9597722763)) (lf 12416622771) (lf 68725987057749) (lf 3408207)) (node (lf 99516339626131) (lf 1876181) (lf 62129454243913) (lf 113259361976336)) (node (lf 1269903) (lf 15906480269) (lf 1990771) (lf 16241680498)) (node (lf 11879653513) (lf 14564368595) (lf 139104127525053) (lf 15033172035))) (node (node (lf 95118293082253) (lf 35737953558553) (lf 139103322218653) (lf 3490145)) (node (lf 48932092846101) (lf 1035945575462789254) (lf 1630362445917470794) (lf 10201071640)) (node (lf 15100813469) (lf 53331750412305) (lf 112434528969722038816768052) (lf 15704342574)) (node (lf 7315267629) (lf 118761685926086) (lf 3383707) (lf 136353267253326))) (node (node (lf 79724190736521) (lf 1548349) (lf 123709890961617) (lf 3539307)) (node (lf 50029725442067) (lf 8560262142083443769480) (lf 68727060930637) (lf 10469507100)) (node (lf 434217) (lf 132505178579089) (lf 991287) (lf 16107044918)) (node (lf 1360112928808026126) (lf 123709622509721) (lf 3244331) (lf 131956025983066))))) (node (node (node (node (node (lf 1204359) (lf 15369764960) (lf 1204359) (lf 1204359)) (lf 35737416622097) (lf 123709622493337) (lf 3522863)) (node (lf 114910844559501) (lf 68723570860085) (lf 123709555343520) (lf 3375473)) (node (lf 10537361555) (lf 120410416455883) (lf 139104396091627) (lf 15369207836)) (node (lf 1482915) (lf 8855446076609906966728) (lf 843831) (lf 548922))) (node (node (node (lf 13356032135) (lf 16912449637) (lf 13356032135) (lf 13356032135)) (lf 92487031301390908245950482) (lf 121510733373595) (lf 3547567)) (node (lf 14161207443) (lf 581699) (lf 7047274567) (lf 3506557)) (node (lf 8117288054694580748428) (lf 7315529805) (lf 1657386792527921232) (lf 14362001443)) (node (lf 3825541159) (lf 133605361344659) (lf 1121530463204868280) (lf 14630469696))) (node (node (node (lf 11476787339) (lf 138555109113976) (lf 11476787339) (lf 11476787339)) (lf 12416622741) (lf 139103322218715) (lf 3293523)) (node (lf 954862087250813074) (lf 98531217821732469624815622) (lf 132506789404841) (lf 126453501706256)) (node (lf 35736342732825) (lf 1504246261309030414) (lf 134706483585203) (lf 442414)) (node (lf 1400875) (lf 16443449557) (lf 1139544861982818492) (lf 16643981379))) (node (node (lf 113809185431691) (lf 66524816023593) (lf 9298167940976811344028) (lf 3228003)) (node (lf 101715631349911) (lf 99135754527527676485877768) (lf 130307900137643) (lf 15369175064)) (node (lf 123705863938201) (lf 123709085573325) (lf 139104664576181) (lf 475190)) (node (lf 15906218155) (lf 1777753) (lf 3424537) (lf 15369683030)))) (node (node (node (node (lf 1335443) (lf 133055940280416) (lf 1335443) (lf 1335443)) (lf 62126769446957) (lf 136904298930329) (lf 3391803)) (node (lf 7674566190327676371080) (lf 68723839311917) (lf 1053968771944571042) (lf 3506545)) (node (lf 120407060603019) (lf 120410282221707) (lf 139104127639725) (lf 133051376877596)) (node (lf 1482925) (lf 8855446076609906933904) (lf 8121131097) (lf 15033172026))) (node (node (node (lf 110511187435657) (lf 133056342933606) (lf 110511187435657) (lf 110511187435657)) (lf 1482805) (lf 120960977551514) (lf 3260741)) (node (lf 7748434236364146507923) (lf 696393) (lf 127558852821190) (lf 85771570872336)) (node (lf 8117414157133615890572) (lf 15906480331) (lf 132507057856721) (lf 15033720928)) (node (lf 7046897705) (lf 1089990970954113170) (lf 1711436585663037532) (lf 15704342592))) (node (node (lf 13624500363) (lf 16443154581) (lf 139103053766861) (lf 3473755)) (node (lf 10268893319) (lf 118210990497927) (lf 136905372803241) (lf 136349106503696)) (node (lf 53330676293661) (lf 114363102478478) (lf 134156727763122) (lf 13825065006)) (node (lf 94569476931722) (lf 16443416725) (lf 3260675) (lf 123159127523406))) (node (node (lf 13892706443) (lf 101716906541208) (lf 1843297) (lf 3211625)) (node (lf 6789122479188201341064) (lf 13490512009) (lf 129758144315562) (lf 133051108442136)) (node (lf 352291) (lf 132505178595529) (lf 139104664330421) (lf 14362001462)) (node (lf 15906349229) (lf 53332287234073) (lf 3178789) (lf 133055269191766)))) (node (node (node (node (lf 9597689991) (lf 15436914790) (lf 9597689991) (lf 9597689991)) (lf 132503030833297) (lf 9150562459341049888920) (lf 3277117)) (node (lf 5570207763) (lf 139100905906333) (lf 860261) (lf 3252619)) (node (lf 1286173) (lf 129206509461643) (lf 132507057627309) (lf 1335342)) (node (lf 1368103) (lf 120410953392339) (lf 8120901689) (lf 15704342586))) (node (node (node (lf 1812062219) (lf 133056611369066) (lf 1812062219) (lf 1812062219)) (lf 3825639445) (lf 68725987057755) (lf 3375433)) (node (lf 46731190542357) (lf 1876169) (lf 127008761233574) (lf 9664151568)) (node (lf 1319063) (lf 14027432077) (lf 132506990543024) (lf 16107044899)) (node (lf 11342766217) (lf 6241853525) (lf 139104664527069) (lf 16912449600))) (node (node (lf 95117487743115) (lf 1515577) (lf 123709890928797) (lf 3375457)) (node (lf 14429642887) (lf 127008023044231) (lf 9150666052578913616040) (lf 10200924184)) (node (lf 53330676293649) (lf 53331750412365) (lf 68727597867123) (lf 827438)) (node (lf 3288703019) (lf 119311441748119) (lf 3482023) (lf 128656685744206))) (node (node (lf 26940249612303) (lf 1414163272303001626) (lf 1585320401323032608) (lf 3391851)) (node (lf 7969822190145161560200) (lf 15638143177) (lf 62129722712141) (lf 10469359644)) (node (lf 1400995) (lf 132505178595473) (lf 991347) (lf 1876022)) (node (lf 1360113478899417126) (lf 119311441764505) (lf 3326245) (lf 15369715802)))) (node (node (node (node (lf 11208351879) (lf 16241279077) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 1558296054712647706) (lf 3440961)) (node (lf 12013707411) (lf 1441187618913452080) (lf 1908965) (lf 3375485)) (node (lf 103914386186389) (lf 1053955576194228362) (lf 8855504637150434525356) (lf 1335354)) (node (lf 88859811120682653817520134) (lf 133604958691475) (lf 136905641107641) (lf 16912449594))) (node (node (node (lf 10403029131) (lf 136355548954736) (lf 10403029131) (lf 10403029131)) (lf 12685058227) (lf 68725987057741) (lf 3457359)) (node (lf 117108525670547) (lf 125358554317000) (lf 66528037642281) (lf 117657408552976)) (node (lf 1237135) (lf 8707854109071898132620) (lf 7852679219) (lf 16643981347)) (node (lf 15637815465) (lf 14832804051) (lf 139104597410012) (lf 15435874371))) (node (node (lf 112710479126669) (lf 66524816023607) (lf 139103053717661) (lf 3514795)) (node (lf 84628054252200188107210772) (lf 1646665) (lf 1630362445917470762) (lf 113259898847256)) (node (lf 10805780625) (lf 62127843434513) (lf 139104933028083) (lf 16107044910)) (node (lf 7315365933) (lf 972895731106496662) (lf 3195149) (lf 138552290541646))) (node (node (lf 97316511015053) (lf 35738222026805) (lf 123709890896033) (lf 3244397)) (node (lf 32437539397643) (lf 1663051) (lf 68727060930605) (lf 113260167282716)) (node (lf 434221) (lf 132506252353737) (lf 942183) (lf 16241279030)) (node (lf 1450033) (lf 136903762043081) (lf 3359023) (lf 133055537627226))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d2a424c3a107b9 0x1ae2425c20b042a 0x212e42586b30412 0xafa426c35b0685) (w 0xba41a7484f85e2 0x1aac30d485186a6 0x21561b5834e90a7 0x12ba312c5db0c49)) (q (w 0x100415f4857891a 0x216e35585fe90b3 0x195c42ec6ab0c19 0x21860ab847890bf) (w 0x10a22ffc8530bfd 0x6e426b48638626 0x219e00e835090cb 0xd44434c32b109d))) (q (q (w 0x21b6355868690d7 0x21be1b58371057d 0x19fa438c30b057d 0xac4281862d0d2e) (w 0x178632f85e08a07 0x1a1a316c54509d1 0x824152487390b6 0x1ff421c870c90eb)) (q (w 0xd940a9847890ef 0x34e06983e290f3 0x21ee3b1857b0ea1 0x21f62bd85890f01) (w 0x21f43f8857d0edd 0x21ae435835290ff 0x22062bc857d0ef1 0x22043c085871061)))) (q (q (q (w 0x22060e581f89063 0x89c2f7869b0c11 0xa1414f46098302 0x221612485749107) (w 0x221e0fb85ff1105 0xf8a444c0190065 0x8aa445c2e905e2 0x79c2e0488d847a)) (q (w 0x217430d488f83ca 0x224e28385329123 0x121444ac3bd10d1 0x225e217842d0906) (w 0x121a44cc55f0a9d 0x1a8c32c489b881a 0x177434f489d8d42 0x34420080f0913f))) (q (q (w 0x228e32f865c9143 0x229e23b88a58c46 0x121a31fc68d0c7d 0x197c32048a986fe) (w 0x1a8c30e46418c0a 0x1aac32548ab8d42 0x184a457c657115b 0x1a8c30745d98bb2)) (q (w 0x17662ec86509163 0x1a7a395c72b0021 0x229c15148b3915a 0x22de3a28010916b) (w 0x4245cc7230021 0x1c7c008472f8e5e 0x179434285f28e3f 0x18ca05cc0b90302))))) (q (q (q (q (w 0x17962fb82b10baa 0xd3245dc36d057d 0x111445d48bd85a2 0x116422a82be9177) (w 0x113c183842e917f 0x21661fb88589183 0x7ec301c5d70c05 0xa642e048c38c42)) (q (w 0x6440c984a10946 0x231e1b382be918b 0x1cc615f87310021 0x232608881130021) (w 0x16fa465c21f04ed 0x1a42466c4a10946 0x1db2467c52d0bb6 0x1da2468c7dd0afa))) (q (q (w 0x42469c7a50b12 0x176c303471b8e36 0x1dbc12f87f091ab 0x16243c147f18f4a) (w 0x236622782be91af 0x1dcc3b783e90f01 0x237635186a091b7 0x204246fc4030b49)) (q (w 0x23863b987a904be 0x1ca63f387290329 0x1702471c6290561 0x652472c4a10946) (w 0x21fa3a2c8290e8a 0x17da473c3fd081e 0x10b22eac1810baa 0x157c2d245f7814e)))) (q (q (q (w 0x1532475c40f11d3 0xa8a476c49d0946 0x15f43da48ef914a 0x15f440848f18ed2) (w 0x157c2a648f38ee6 0x227e44f863a91eb 0x18ea47bc48d09d5 0x23ee32b88f98d56)) (q (w 0xd42326c6a30c99 0x157c2d048fd8592 0x1fb426187e891ff 0x240e28985369203) (w 0x1c4a482c3150851 0x1d92483c2850506 0x42484c6f70522 0x1c94008490b8e2e))) (q (q (w 0x243622881268e4b 0x243e24e84a30a95 0x14e2488c39b07c1 0x168a489c1b30372) (w 0x14e248ac49f0946 0x1a2a48bc2f105ee 0xfa43b149198bae 0x10ec3fa43e98ea2)) (q (w 0x13ba48dc7051026 0x148a48ec1e503de 0x19d248fc4a1066a 0x72c13c46758d56) (w 0x81c15249218516 0x230e46182a49247 0x24960c4818f04e1 0x1a7a493c8ab0541)))))) (q (q (q (q (q (w 0x35400849298cea 0x1284290492b81ae 0x24be30d82a0925b 0xa8a498c1cb03f9) (w 0xa499c1f90bfe 0x1a222e4c5cb0b92 0x941a845cb91ba 0x24de2aa85b0926b)) (q (w 0x180249cc1110e5d 0x183e307893b8d46 0x1bc249ec3bf08d9 0xa8249fc25d04be) (w 0x224413c49419122 0x1e740e587629123 0x251612e87669287 0xafa4a3c047039d))) (q (q (w 0x176c30a494986de 0x185627985b48bb7 0x12460bd849d0921 0x13c24a5c85d0d3d) (w 0xd4a4a6c04b009a 0x124278494f8626 0x141c2754951808e 0x18ee436863a92a7)) (q (w 0x175e34585d70c41 0x2362345c5070b7d 0xf1c2b8486d8896 0x2556346867891b3) (w 0x255e2e2824d0b7d 0x19da4acc1cb09c1 0x13cc2e2495b8d46 0x1314299495d84fa)))) (q (q (q (w 0x21ce43981f892bf 0x18e233bc93b0ced 0xc0c31486398d36 0x110c45d43038562) (w 0x22ee1b984808c53 0x170a49dc0711215 0x81c36549618ad6 0x259610489638ebe)) (q (w 0x16d24b1c84b12c5 0x24a42da496789ea 0x98613087b49253 0xf8a4b4c2cb06a1) (w 0x25b61fc896b8592 0x14aa4b7c3a10861 0xb441a9497189ea 0x25d6022834e92e7))) (q (q (w 0x1bf24bbc445057d 0x9c1f249798516 0xf1415f497b8046 0xccc44583e112fb) (w 0x2606164834c92ff 0x12024c1c32d0859 0x22541f1498585e6 0x14dc0df84d4912b)) (q (w 0xf1c15f44d58a66 0xfcc1fc82be930f 0x262e16983e49313 0xafa4c6c15d0909) (w 0x12041f1832b05d2 0xafc1e2842c931f 0x264e20582be9323 0xf7a4cac2eb057d))))) (q (q (q (q (w 0xf7e19684251312 0x15ca4cbc3bf057d 0x26662d085a90492 0xd3a4cdc44312ed) (w 0x4dc243499d8272 0x1c8e391892a933f 0x1682495c1370905 0x268e25c89a18aaa)) (q (w 0x134a4d2c23d04dd 0x269e2d085a50386 0xd424d4c3bf1255 0x68c25849ab827e) (w 0x231e1b688c6935b 0x42303c8cf0c0d 0x1a7c2da46d58daa 0x9342ba45dd8bba))) (q (q (w 0xefc24148cf8b76 0x60c00849af87c2 0x26c61bf82be8307 0x26ce24383330905) (w 0x120a2f2c5e50301 0x16fa4dac48505e2 0x127424749b7878e 0x26e617582d8891f)) (q (w 0x11a2477c8ef08e9 0x11e2233c4670572 0x197c347446986ca 0x26ee1d083e08d1f) (w 0x152a069c85901a5 0xe7421689bd8796 0x2706189834c937f 0x16824e1c4490859)))) (q (q (q (w 0x1692268c4d107fe 0xf824e2c5a10386 0x17924e3c3e505d6 0x139428f41e183c2) (w 0x16fc2a5832f03de 0x260c21844e58b86 0xbcc17484b48bcb 0x2726246854a9307)) (q (w 0x16fa4e5c3fb07c1 0x13418f49cd83de 0xa824e7c42d0852 0x5a41c549d18522) (w 0xae415a84810906 0x148619c852093a7 0x177620e85dd0c95 0xd6c1a288fb08e5))) (q (q (w 0x275e27a84dc93ab 0xbbe00d82ef0065 0x130c29c49d98382 0x2776142878293b7) (w 0x277e2068407057d 0x26c24c9c4051325 0x7ac29049b186f2 0x193a290c5390a66)) (q (w 0x138c20e86790d1a 0x145c15f46798602 0xc72346c9170a6a 0xca4f0c2bf072e) (w 0x5e04a8091002e 0x10824f1c2d107c9 0x1344ba49e5886e 0x107c457847492eb))))))) (q (q (q (q (q (q (w 0xc60e0803093cf 0x13a24f4c84b0549 0x1b41a849eb8a1a 0x1a3e347865c93db) (w 0x12fe25f82130a51 0x149a4f7c3a10ea5 0xd6c3af49f186b6 0x18ce31982b093e7)) (q (w 0x2944fac88d0b49 0x15841fa854f07c2 0x27e62c3874693ef 0x22ac2da49fb8eb6) (w 0x27dc2bc876293fb 0x16824fbc75b0e2e 0xa143a449ff8a5e 0x1a9c2da8a018e96))) (q (q (w 0x280e239865d0cbe 0x1d6c4fb85850ea1 0x28162c2875a93ef 0x120a503c43b0ded) (w 0x5ac2434a0982c2 0x8ac00581ce9417 0x232638b88c8941b 0x2742507c7170455)) (q (w 0xf82508c6610c4a 0xd32509c3dd004a 0x1d4250ac34f0042 0x8fc1154a05940a) (w 0x1d6438b88bf0b86 0x28661458276942f 0x286e293868f08e5 0x8aa50ec1430909)))) (q (q (q (w 0x15a438b83e1014a 0x12342a58553078e 0x152c2b0887b13ee 0xf722b4c9f7091a) (w 0x1aca4fbca1305b6 0x1dc0a181ff0122 0x285416e407780c2 0xd6c2954a1f869a)) (q (w 0x288e1fd89a69443 0x73a512c3fb0901 0x90c5064a278096 0x12342a5855309e2) (w 0xafc197851113f6 0x15a63ac87170ad2 0x10dc27983551405 0xce419a84809407))) (q (q (w 0xfec514c2bf141b 0x22342d34a2b8732 0x1a9c2d785550a9a 0x1974257865f07aa) (w 0xd6c50d84730972 0x1d9445e84370e9e 0x1d4c197850d066a 0xe641d283a1057e)) (q (w 0x15a427987590e2e 0x1d1a516c9fb091a 0x28c63a88a2f8b12 0x16a2516c75f145a) (w 0x28ce26584b1036a 0x6542b189f50a99 0x14443ac87171466 0x1d441cc83a5057e))))) (q (q (q (q (w 0x27ec24685690eb2 0x27d65168a2f07ce 0x2c516c1cf09e1 0xafc1d5832f0a22) (w 0x1d545158a30946b 0x27d62b4875913ea 0x14442788a27085d 0xe7415f832f0672)) (q (w 0xd3a513c753091a 0x1d3c3598a2b80da 0x1964239835b06ca 0x15542d786a10d46) (w 0x16ba51bc765086e 0x197432f86a70b1a 0x1d3c1ad8a1b08e6 0x153405683ab117a))) (q (q (w 0x123420d8763146e 0x3ca2c6c765086e 0x19641ed84770286 0x1a8426b86a3095e) (w 0x15d412785af0316 0x16ba350c555110a 0x68a351c5270b96 0x135c25784b105ae)) (q (w 0x22140c58a0e910b 0x1d3c1ad86a10a9a 0xfc41d288bd0dae 0x10dc2c683e707d2) (w 0xcbc28683350eca 0x13cc3ac8717057e 0x1d7c4fd848d0ad2 0xb622c6c9f50ec6)))) (q (q (q (w 0x12c40138011062e 0x79c26b84f1095e 0x9c16c46a18312 0x283e25788858962) (w 0x15a42c6839910f5 0x219425b458d93ea 0x16345134865895e 0x1d644fd85690e2e)) (q (w 0xe641ea8a288b1b 0x28d2514c5690eb2 0x28a420d85690e2e 0x1234432858d0eaa) (w 0x28d64fa89fb0eb2 0x1a842a68a170a45 0x28d415c839f0782 0x1d5451485690e2e))) (q (q (w 0x1d6424688650b1a 0x1c5c51389f513f6 0x16364fd85690eb2 0xd3a350c4c30b41) (w 0x4418b84f1128e 0x7c1a84947891a 0x12344a382d5096e 0x27d618e8a2c928f)) (q (w 0x1416c81a3096d 0x123450784c713ea 0x1d541f48a0293eb 0x142c38b88bb128e) (w 0x1a844fa85070eca 0xef41e083bf0ea6 0xafc1cf839d0732 0x1c5c2c6850b0a12)))))) (q (q (q (q (q (w 0xfa64fd85690eb2 0x16fa2b4ca0104e9 0x55c3a5458d8abe 0x27d60ab86b2928f) (w 0x1d2a501c309143d 0x120422d8a179212 0x120c0ae8a16943f 0x1d2250bca1f0666)) (q (w 0x15542d945698ad2 0x18c631882b0943f 0x152a513c30d0851 0x90c2ba4a298912) (w 0x1d2a516c54b0aa6 0xfec4fb4a3582aa 0x87c0e38568946f 0x194632f86508ad3))) (q (q (w 0x16ca325c8530c95 0x197c35388539402 0x4043a4465d8cba 0x120c099842c8cbf) (w 0x1d2622585be8267 0x11d2500c3f313ed 0x13c18e4a119422 0x16fa51cc4eb09d2)) (q (w 0x28f62b28a3b88aa 0x10cc21b85bf0ec9 0x12141e28486947f 0x62426b8a0e9483) (w 0x2a400881cf1426 0x290e027831d085a 0x73c0c484d71359 0x15844328a4305aa)))) (q (q (q (w 0x152c15c83c70796 0x73a4d6c04f0aa6 0x4cc18e4a4383ca 0xf2c4d688bb009e) (w 0x1d6438b82b9078e 0x166c50741338a96 0x28b44d6ca250902 0xcb4184832b0b8a)) (q (w 0x152c3ac8133057e 0x1234274804f1486 0x1c5c1f489fb11ee 0x44509887a8267) (w 0x154c38b89bf0152 0xc742a58561078e 0x214a522c2b9009e 0x15a430686ab0d3e))) (q (q (w 0xb441ee4569886e 0xc4c2b487528c1b 0x23dc2b28765148a 0x13a42a585530aaa) (w 0x1d544fd83e9091a 0x15a43b246ab8266 0x214e4a585b28ad3 0xcb43a985c50ad1)) (q (w 0x1d5435582bf061a 0x152c2aa87590266 0x154c274804f1486 0xfa44fd88f7091a) (w 0x130c29941338e2e 0x1aae12e82a48ad3 0x123a0dbc1b71111 0x5d40d1448f82f6))))) (q (q (q (q (w 0x15c625185708347 0x124a2b9c4a30ae5 0x5dc0e7449382f6 0x7460bb81d0839f) (w 0x8aa116c1790459 0x128c2ba422b82f2 0x74e0bb81d28aeb 0x134a28fc4a10a3d)) (q (w 0x127c26b44d3893e 0x148e250852289af 0x147228dc4a10a35 0x5e4446451d8942) (w 0x2226037893a8e2f 0x233a446c4a311b1 0x5e452148cf8796 0x7360b781cc91b3))) (q (q (w 0xc12163c2a7058d 0x125c26043058552 0x157624d855c8983 0x1412113c171044d) (w 0x126428045058932 0xaae15583948a03 0x122a0b6c16d033d 0x5c4304419f82e6)) (q (w 0xe5622b89d282e3 0xa245c5d10005 0x173400145d18ba6 0xe2e780028b9b) (w 0x6022e7c5ef0301 0x17cc0c045d38be2 0x6062fa81808bdf 0xac22f8c62b0561)))) (q (q (q (w 0x18dc17342b18c5e 0x179e34c85e685cf 0x17a22f1c6270bc5 0x189c2f645e98c4e) (w 0x17ce34d86628bdb 0x19922fac69b0bf1 0x1a742ef45f98d3a 0x173634e85cc8bbf)) (q (w 0x199a2f8c69d0be1 0x1a5c2e946098d2e 0xe34280028ba7 0xac22f7c6850bdd) (w 0x195432342b18d0a 0x122e32a848a8c4f 0x1742315c6550c61 0x5d400845d18c32))) (q (q (w 0x61e0c3801082eb 0x420bdc17b0021 0x5e4008417782ee 0x6160c2801082f3) (w 0x4230cc7330021 0x1ce4008462f8e7a 0x18de37a80108c63 0x42323c7410021)) (q (w 0x1ac400846558e6a 0x2600481948023 0x652006c00d0329 0xab40cf400f801e) (w 0x12742494195892a 0x124e25188ce833f 0x169224ac32d0901 0xb5443286638e2e)))))))) (q (q (q (q (q (q (q (w 0xc740bb854d1176 0xefc1cf83bd0782 0x199602782bf073a 0x2b40e7818f0455) (w 0x105e0b084168ccf 0x1d8c342c57d0e8d 0x199c2a689ad0d2f 0xcb4184832b009e)) (q (w 0x1d6409988f70cca 0x27ec1f4848d09d2 0x199e0808a188ccb 0x1a66006800902f1) (w 0x153234dc88906a1 0x14da34ec3ab015a 0x189415146b18672 0x1cce13984e08deb))) (q (q (w 0x26f239ac5d70a55 0xf042a94739877e 0x168434b473d8a9a 0x28bc3a883dd095a) (w 0xf141df83cb0e72 0x233e49583e08e83 0xfcc518492b9462 0x1d6415f87411256)) (q (w 0x7ac496474193f6 0x8aa495c5330a72 0x7bc28f493b847e 0x26f651d89ad8b86) (w 0xafc3a083991461 0x212c29547418eb2 0x16d4459842093a7 0x2866145843b0202)))) (q (q (q (w 0xa8a51dc5610d41 0x1832521c2850bae 0xe4c5144a458732 0xd7c48c852a9453) (w 0x16d4359884b0d4a 0x26cc2d68a1702c6 0x26cc0ae8a07142f 0x10cc27a8a16940f)) (q (w 0x242437a8652942f 0x7fc32f874b0842 0x1bdc50b875f0a6e 0x10cc19c845b0666) (w 0x26cc0a183010b5a 0x1d7c27a8a068cbf 0x197e32f848106f2 0x1bd633a848909b9))) (q (q (w 0x19943ae865f0e81 0x1204196899c8cbf 0xa8a332c3671366 0x19943a7499d93fa) (w 0xeaa32fc7410cbe 0x12244eb4665814e 0x285e2448552940f 0x291e0ca85d10cd5)) (q (w 0x116c1bd81690909 0x1cd639a82a29493 0x1a5a525c5cb0b61 0x197e32f8a3107f6) (w 0x3400780091215 0x293e1c9854e949b 0x65c25a4a51843e 0x29561608a538972))))) (q (q (q (q (w 0x285a08ac0070229 0x289250bc21f0726 0x28c434b858d066a 0x1d0432f876508b2) (w 0x148626185208cbf 0x14e427981ff1339 0x21ea4cec4c30a66 0x111419584290742)) (q (w 0x295e3a0865f0ea6 0x120424282b9082d 0x197c3a98a57088a 0xb5c48544178e82) (w 0xc3c098811107ca 0x105c1d085e50852 0x1d4c22289fb090a 0x4c652b87410cbe))) (q (q (w 0x28941d0832b0851 0x4c45188417888a 0x4c63a0865f0ea6 0xd0a32fc4051475) (w 0x15dc3b147418582 0x16bc44f834294af 0x177244fc4f50602 0x1d1a52cc4f50602)) (q (w 0x4c452dc7610b06 0x16d4279853694bb 0x5742414a5f83fe 0x1d063a083dc94c3) (w 0x13c4531c1e70a45 0x28e2533c4e914cb 0x18ac3404a698a0e 0x1bc19045018a02)))) (q (q (q (w 0x124485468186a2 0x284c051890a94d7 0x10a4216804d07c2 0x149a537c39714db) (w 0x9145264a7189ea 0x16942df85c30a1e 0x29ce3ac856b138a 0x15ac4d6c9ad0b7d)) (q (w 0xbfc07c842e94eb 0x29e62b585be94ef 0x299a53dc5810ea1 0x15543514a678626) (w 0x29fe2eb852c94fb 0x268c2964a81854a 0x2a1612685c49507 0x31a543c24d0ae1))) (q (q (w 0x2a26097812b013a 0x1712545c02107c9 0xf72543c5bf150e 0x2a3620e82c10726) (w 0xa8a547c32d09d1 0x14cc0ff837d13ea 0x228c43049f58a6a 0x27d41be86230d66)) (q (w 0x1d6452648618a66 0x14cc1aa886093eb 0xa5c3a589f5098e 0x28fc2e2856704fa) (w 0x10e437b84330a26 0x29360a788ee90c3 0x11ca163c015058d 0x3441f04a919146)))))) (q (q (q (q (q (w 0x117c23082be9527 0x2a5e1c9841c952b 0xe4c27482ff0839 0x1a0a54cc133091a) (w 0x71c47b46838baa 0x26de1e289b69537 0xa8254ec1550dad 0x13d42d74a9f82aa)) (q (w 0x2a36546884c9543 0xf8c1ee80a70759 0x12ba552c2cd1547 0x2a92553c2cd098a) (w 0xb342574aa5856a 0x2aae06883e29553 0xaaa556c48d154d 0xba42994aaf8136))) (q (q (w 0xbcc29a4ab185da 0x78c0e74ab38a6e 0xaac3138668956b 0x107426e809b032a) (w 0x1a7c456867513ca 0xa943a546278b5e 0x2abc20e4ab783fe 0xb1c1a149e593ca)) (q (w 0x2adc29b42c7868a 0x18fc163835508e2 0x2794329864f0c4a 0x17c415886350c8a) (w 0x1d343ab862709f2 0x123451642b18602 0x5404d8a4688e3 0x108420e84dd006e)))) (q (q (q (w 0xabc16344f9868a 0x173432286350556 0xdc00a809b0006 0xd0c1a28421083a) (w 0x11cc32b88f9115a 0x26e24684e88007 0x19162b283990a95 0x10ba4f2c14f0e95)) (q (w 0x2abe0878a478632 0x13a255bc10b0859 0x242a55cc509061a 0x10a421783a3021e) (w 0xd0c01c83049577 0xcc40474039868e 0x2ade1d08ab6860b 0x2af622086f70866))) (q (q (w 0x1bda536c3a114d9 0x175433949e593ca 0x2b0616683dc957f 0x16cc561c89d08e9) (w 0x2b1e4528474958b 0xbdc1ee4ac98542 0x2b2e09982cd10ae 0x25ba566c1b30345)) (q (w 0xacc291410f821e 0x26c27883e903ce 0x90c1154acf891a 0x12dc17684b095a3) (w 0x2b561418a4c95a7 0x123404d832d1471 0x2b6616b83e295af 0xf7256dc0d71215))))) (q (q (q (q (w 0xbdc4494ab19562 0x141c5588add85e2 0x2b7e4d884849563 0x2b8656f83f30905) (w 0x2b8e240837f14b9 0x2b9615a82e91545 0x2b9e15984c51255 0x21ea4e9c91913a5)) (q (w 0x175434a4ae987f2 0x114422682be95d7 0x13c419c8a6295db 0x15542d14a6389d2) (w 0x237415085b304ae 0x11dc33086590c4a 0x7324cec99d06aa 0x2b620e6c5d30bfa))) (q (q (w 0x15fc3ad45d381ae 0x2676261899c8bfb 0xe601c863911c5 0xa2c23b889d0b69) (w 0x9c0d146398882 0x2bbe28985be91c7 0x238e25888e3095d 0xd541ad85210ebd)) (q (w 0xffc1f14af18eb2 0x95c1524af3859a 0x2bde51988e295eb 0xafa57cc50909d1) (w 0xfd415f4afb899a 0x12c0e74afd87fe 0x144627484f10a22 0x2aa257fc4c9095d)))) (q (q (q (w 0xbac5074aa98992 0x189457a4a0f895e 0x104420482be95eb 0x2c061e589988813) (w 0x213a581c4c30d42 0x2662427c3c50666 0x14ca582c2b5099a 0x10943a04b078a12)) (q (w 0x6ec4fa474185fe 0x2c2e14282a09613 0x10b2586c6710981 0x242c1d1810d821a) (w 0xa8a587cabb061e 0x6d40d14b11850a 0xf8c25980231627 0xc344f544b38b52))) (q (q (w 0xad4179899893d7 0x2c5625c84ae9333 0x24642d789a30a4d 0x268e32c88dd0cb6) (w 0x143c58bc2970b89 0x14d40dd85a89633 0x27d258dc507099e 0x2a743a54b1d8ada)) (q (w 0x2c7e0f1821a953b 0x14b2590c2b514b9 0x27a43a54a439486 0xa5414b89f493d3) (w 0x2c9614288ee9647 0x10cc21c8b190ded 0x2c1e4d88b06964f 0x19341ad865908e5))))))) (q (q (q (q (q (q (w 0xfa42618a990ebe 0xf9c21b8b2993f6 0x26c3ad4b2b85ee 0xe8418687510b0a) (w 0xef415f8b2b0ea6 0x1d6417b813307d2 0x283c1ea81329657 0x27ec42b848d05d6)) (q (w 0x296c34b8b2b165b 0x1dc23b4b2b8682 0x246432c83450a5a 0x1934198832b0c7e) (w 0xd6c17f8a390c9e 0x1d7c56783e91532 0xd0424684c30992 0x12e43b284370836))) (q (q (w 0x2b3e17683dc80ef 0x1dc4fd41338266 0x16ca03bc69714b6 0x123457b4927924e) (w 0x161c598c75b165f 0x296c34b80770e8e 0x4ca03bc7651656 0x2b2c4fd41338742)) (q (w 0x1d4c5188b2b8742 0x1de52d875500ee 0xbdc1f48a3f1651 0x157c1a08b2d07ce) (w 0xfa456b858c947f 0x28fc2d089fb0992 0x157c3aa83410836 0xfa4436858c947f)))) (q (q (q (w 0x215c5024b298eb2 0x2cb617582f707fe 0x168409984c91409 0x28fc3a98b29165a) (w 0x1a5c52d80770abe 0xc26189f280ef 0x4ce38a874d0eb6 0x27ce1ad84f51435)) (q (w 0x14f41e989f90265 0xf9c21b830114b6 0x281250dc6970eba 0x27cc3af8a1b0986) (w 0xf9c3ae86970972 0x2bd42d14a05886e 0x27d423a85630cc2 0x7fc10b821902aa))) (q (q (w 0x1d7c35985390e96 0xc1aa835b06ba 0x296c29e87150e9a 0x1b5c4fc8a1b8d2e) (w 0x10dc1e986970806 0x28143ae830107ce 0x28fe142899c940b 0x1dc3b28a051461)) (q (w 0x2c8c37b4a058eaa 0x2bd621984390b86 0x4ce3ad81330996 0xa84594c8a508f1) (w 0x9f41ad874b02aa 0x10cc43085c30ebe 0x4cc2d18a1b04ae 0x100c36b89f90eb6))))) (q (q (q (q (w 0x14f43ac83d315fa 0x157c1f3875d0602 0x28145188a5b0d2e 0x2a32099c0770eaa) (w 0x1a1c502c8f9115a 0xc041ad84f50a4e 0x130c4fd4a8d886e 0x1a5c5468b2d8ebe)) (q (w 0x1072599c4b90eba 0x1a7c31388ad0762 0x268c2d784a708e6 0xd6c27a8a8d113e) (w 0xec61e984370602 0x14cc136851713e9 0x286c1aa86d71256 0x1a5c38a874d0006))) (q (q (w 0x1d741808a5b0a7a 0xac2001c765086e 0xfbc1f6862709e6 0x10dc1808a5b0a7a) (w 0x189e2a28a928563 0xac436b826d11c6 0x158c1e9875b0006 0xec43af85a904ae)) (q (w 0x1d9459985a10aaa 0x1a5c52d853d0eba 0x195a001ca3113f2 0x2c8c4f242b1940a) (w 0x1a1c37a87388763 0x13cc19c8527057e 0x11dc1d885c30b82 0x161c3ad84c90562)))) (q (q (q (w 0xc043ac835b0e8e 0x157c2d084b9138a 0x1d74596869714b6 0x296c001855f0b42) (w 0x271457a8a310d2e 0x296c09980030abe 0xe03b87550d2e 0x152c3af84c3091d)) (q (w 0x1d7425c859b13e6 0xabc260413387ce 0x2a411542af8aba 0x168c2a786f5847a) (w 0x28d432e847493cb 0xce419784288cbb 0x27942aa865c93e7 0x100c36b83e70266))) (q (q (w 0x1d6434b8afd0bca 0x1632099ca5b0742 0x4cc3b2865d889e 0x1d641d08afd13e6) (w 0x1d545188a5b0d2e 0x4ce001875300ee 0x110437b8ab71461 0x1d4c3aa8a5b0eca)) (q (w 0x279609984330006 0x27ce1d089f315f9 0x10cc4f2858d1462 0x1d4c34b87590266) (w 0x29f2099ca5b0006 0x12b43af854b09ea 0xbb44fb8af10986 0x1d943ae83410972)))))) (q (q (q (q (q (w 0x25ba4f2c3dd0866 0x1a7c47c87411192 0x10cc2d085550b5e 0xd6c1d08a1314da) (w 0xafa4fcc76509ea 0xb342908a1b8666 0x1d7c2d0856113f6 0xe841ee89e513f2)) (q (w 0x28c43ae875914da 0x21b24f2c69714b6 0x1d6453683a1159e 0x27942af85a11462) (w 0x1dc00187530266 0xe3aa869714b6 0x8aa03bc35b14e1 0x27cc32e41338316))) (q (q (w 0x9ac54e465d95fa 0x142c58449e593ea 0x16324f9c5330a72 0x21b44fac2bf0a26) (w 0x1a742a549f9873a 0x29c626489fa8d3b 0x1a5c52d80030262 0x2a362468aa894fb)) (q (w 0x296c54ec13113f6 0x2cc255bc6970006 0x102c55b87510b0a 0x1a5c52d80030262) (w 0x22b433a84f8956f 0x16bc253869f11f2 0x13d4180889f0d46 0x1c543a68ab70eba)))) (q (q (q (w 0x16842aa87650a7a 0x296c098840b14fa 0x129e3a986970006 0x13e63a58909124d) (w 0x10c2351ca9d1461 0x29b43a08a131192 0x1a7c47c8a310742 0x1a8c3ae84f50b5e)) (q (w 0x29f42d085550eca 0x1a5c52d81310816 0x13e2253c003094e 0x1acc243814302d2) (w 0x1d94253835506be 0x16a412b85a10aaa 0xc098840b14fa 0x27a2253c69714b6))) (q (q (w 0x27cc49544f98286 0x13342d085a90ac6 0x1d64253875f1362 0x4c420582b31642) (w 0x129e34b800314b6 0x296c098840b1309 0x13e2351c6970006 0x13e624084830702)) (q (w 0x129c21986a3156d 0xe044e986208d47 0x1d7427a848109f2 0x13e62d482570d46) (w 0x1a8e098840b15c5 0x12041aa82f309f1 0x129c21986a30ebe 0x296c098840b0eca))))) (q (q (q (q (w 0x1682253c6970006 0x4c4205855f14e2 0xc27cc69714b6 0xc245154003894e) (w 0x17f2253c75915fa 0x142415f45fd917a 0x1d0616884ae8d47 0x10223a5c3bd10c5)) (q (w 0xc2415f489f8a26 0x242606a89109193 0xf8a488c1e7039d 0xf8a4c2c2d11356) (w 0x269a433c2d310ce 0xafa4d5c2b50ad6 0xefc53949d38782 0x1ac033890a93d3))) (q (q (w 0x27ce444835280d7 0xa62538c41d05fe 0xc5c0e74a73848a 0x2a7609f835294fb) (w 0x168253aca75057d 0x29e415f4ab785e6 0x29ac1a84a7990da 0x29ae16888bd10ce)) (q (w 0x10ba567c68f0a55 0x29c1f14ae395da 0x29ae30682d114d6 0x2a1e15f850d150d) (w 0x13c4578c047069d 0xf143a54b09862e 0x2be61848af88e97 0x2c8e58488671215)))) (q (q (q (w 0x2cb643183a31111 0xb441a8801f0345 0x4442164b318372 0x2cd615a84649667) (w 0x2cde10782130ba9 0x2a6654683e91531 0x27ea118c23102e1 0x1d4c32b88ad1532)) (q (w 0x2a665188a5b1656 0x1d3c2538a6b13f5 0xd9435983550006 0x1d7c3aa8a9908e6) (w 0x28a420e44a79462 0x1a541574a2993ae 0x6b40ec85d50ce6 0x76611d85270a56))) (q (q (w 0x2bf451483070ea5 0xd5445e8a6b05fe 0x1d5c3ac84a503b2 0x22b43b1853d0e2a) (w 0x196c48c86570cea 0x23742d785550b6a 0x1d744fd84f50cb2 0x1d94001874f1462)) (q (w 0x29ac20186d683b3 0x1a4c2ae423b946a 0x8ec4fd42af8c56 0xd5451880030e9e) (w 0x129c0ec847508e6 0x1d8c3af8a5b0eaa 0xafc184809a83b3 0x1d64546864507d2))))))))) (q (q (q (q (q (q (q (q (w 0x27ec51884a7891a 0x21aa339c0030e9e 0x18344f183f5027e 0x29c2349c2d10eb2) (w 0x27bc1688657115a 0x1a4e3498393074a 0xdc42018a45057d 0x8ec35986d706d6)) (q (w 0x1a563ac8947146a 0xc3a7869313f5 0x23a38aca5b0ec6 0xe942e0806b03e2) (w 0x152c4f283b105f6 0x16942d089c5134e 0x8ec3598403091e 0x28d41aa83650dae))) (q (q (w 0x1c5423a84730286 0x1d7c001874f0eb2 0x1d8c0ec86730abe 0x25f2035c75514b6) (w 0x1ac51841d9865a 0xbdc591406b8d0a 0x215c43283a505e6 0xb443ac848d1596)) (q (w 0xec625c84b48477 0x29ac1aa869508ed 0x1ace030834e8ce7 0xd322aecaeb0ab9) (w 0xc5c1a7471585da 0x251e2b0854a8eaf 0x1a4c33949e58732 0xf9c3aa80030e9e)))) (q (q (q (w 0x27ec52d876300d6 0x2152035ca2f0ea2 0x1aa339c2bf0612 0xcbc299406b8d0a) (w 0xda426188bd0d27 0x1d6457e89fb10ab 0x1ac51880030e9e 0x28a6184834c93df)) (q (w 0x1d024a4c3691291 0x130c350860d0a8a 0xdbc266892a945f 0x28bc4fd4a35857e) (w 0x1d3c52d806b13de 0xdbc4c0406b8006 0x27be1d283e09303 0x280a517c4c3165d))) (q (q (w 0x1ac5184a038566 0x26dc15f406b8ec6 0x14e24dbc50715ba 0x1a0445e4a718376) (w 0x1a14035468185a2 0xacc15c841280d7 0x29ac1cc89488827 0x24aa342c7590c1a)) (q (w 0x8440b846938d26 0xcb44cb4171841a 0x84626485a0841b 0x152c34e83bd13d1) (w 0x16142af875b091a 0x11e24f4c75110f6 0x2b2e2938a998d1e 0x12dc25c8b3106aa))))) (q (q (q (q (w 0xd4a56ec2d10e82 0xc4c55d82d3165a 0x1d4c22086f70866 0x1d3c3aa806b086e) (w 0x2b743ad4aeb8006 0x1d740cf857f09ea 0x1d54001874f15d6 0x299a3aec75f0ec2)) (q (w 0x7456c84910a22 0x10bc55d82d306a6 0x2c3c15f44918626 0xf8c25b82f30046) (w 0xb443a08a6f14d6 0x12440cf857f0eb6 0x10cc3ac875d07ce 0x10dc3a984410dee))) (q (q (w 0x1d3c3aa806b0eca 0x238a248c7610006 0xdbc47e45118986 0xe5c1d182bf1112) (w 0xc1c21687590922 0x110437b810b085e 0x1d4c001874f0866 0x1d540358765086e)) (q (w 0x1d4c55e876114f6 0x1d540358765086e 0xe9c08644919462 0xf8c053860c821b) (w 0x28c4f146f785a2 0x29f4275475d8156 0x1d7e2838b2709d2 0x1d9625782f710c9)))) (q (q (q (w 0x23f6265826d0b51 0x29ae5938b1d15e9 0x2bfa4bdc97b0345 0x4444444a6f8596) (w 0x27a4253823a9113 0xc3a7848d0ebe 0x296c3aa875300d6 0x13441f4423b8922)) (q (w 0x1d8c2af858d14d6 0x1d4c21989e90af2 0x124452d823b0eb6 0x139211dc75500d6) (w 0x4fc1a9886b0aca 0xb443ac89e307ba 0x129e168869a87d3 0x68c3b1854509a1))) (q (q (w 0xbcc4c1857d0e82 0xc8415f8747000a 0x27cc1cc87590656 0xb441f483a5094e) (w 0x1ac21980030e9e 0xfa62488a5b0476 0x1a144308afd0d2d 0x1d3c3ac8a3107d2)) (q (w 0x296c03587550006 0xd321f4c7530922 0xafc1ea8335065e 0x2bd42a584d1138a) (w 0x1d8c322855f0b1a 0x1d642c285790ea2 0xfa43ad848f0866 0x124452d80030e9e)))))) (q (q (q (q (q (w 0x1d4c11d875500d6 0x157c4e28af48477 0x1d4c52d84910d2e 0x8ec1f3875500d6) (w 0x278c3ae8ada8477 0x242c06b83e487d3 0x154c20c80a90592 0x21641f4848f0c8a)) (q (w 0x24142168863060e 0x29b41d0865d0852 0x296c03584330eb2 0xc3a7823b0922) (w 0x1a3c296406b9462 0xfa61b284690477 0x502248c8591555 0x1a5434b44a7820e))) (q (q (w 0x1d5403589fb1462 0x1ae52d80030e9e 0x134616483a507b9 0x1ac59088c71319) (w 0x13963ac80030e9e 0x121c4c9898910f5 0x2c8446384e508b6 0x1d64001874f00d6)) (q (w 0x295a272c06b02ba 0x1a1653d806b07f6 0x1394235832d0bf9 0x2c8446386850902) (w 0x1ac001874f0eb2 0x1a162ec82788bfb 0x10aa2fec5fd14f5 0xd341a783d51112)))) (q (q (q (w 0x231c4c48445060e 0xc3a7806b1642 0x1a562fe8a7b0eb2 0xd441a6813507bd) (w 0x1d3c59088c70592 0x1ac52e87590006 0x12042438a7b07bf 0x1d6459088c70d2a)) (q (w 0x1ac2fe80030e9e 0xbac09c83508bfb 0x231c2358481090a 0x1d64001874f1642) (w 0x1d8409882b309ca 0x2ba2272c06b0bfa 0x17f43b081310816 0xf7c272413180d6))) (q (q (w 0x231c0988481090e 0xc3a787591642 0xf72001ca3100d6 0x2a1a098c3a10592) (w 0x13e400143df917e 0x15b42d2400380d6 0x13961e582be80d7 0x13e62df884f0b41)) (q (w 0x121c242840b117d 0xafc19c85328bfb 0xd9456784688d2b 0x1a6e080841e8d2f) (w 0x5d23a9c48d10c9 0x2c923aac023014e 0xb444184759886e 0x25c05c475b90fe))))) (q (q (q (q (w 0x76c06e83bb046e 0x46c08c841f0356 0x17b445682a10546 0xa0c33086570c4a) (w 0x2e6083871a812f 0x284206ec3fd07c5 0x1104477411b8882 0x13d43bd41db8522)) (q (w 0xeee1348780846f 0xa8a3aec0d10db1 0x229c588475f8506 0xfc43ae4763886e) (w 0x1d76237878111b6 0x21aa430c48d09e1 0x262c16983e3077a 0x2e608480b890f7))) (q (q (w 0x2b22444c5d712e1 0x16ca453c3f104d2 0x8e614682a10472 0x80e10082030b9d) (w 0xa3622d8457057d 0xa8246dc43915a9 0x2582131c27f04c6 0xdf4481490b88be)) (q (w 0x27640e285a89207 0x3438d496185de 0x2b324ecc777001e 0x10e44f349e9803e) (w 0x276600489d893e7 0x1da24fdc4891629 0xef42a54a1182aa 0x81c3b14a31878e)))) (q (q (q (w 0x12345184a5782ae 0x29761de83aa94b7 0x1da2535c23f0b85 0xf144bb4a6d82ae) (w 0x10bc055842892ef 0x1014583899294f7 0x19961de866494fb 0x1072543c32b0641)) (q (w 0xd12555c475115e 0x1ddc4ec4abb91f6 0x2440de82ee93b3 0x2740974abd811e) (w 0xbec00b409d8256 0x171200bc095038a 0x2992567c1e903d6 0xafa532c09b091a))) (q (q (w 0x296c5078adb85ee 0x16642d74add891a 0x2ba60f485368b33 0xd6c35a806d0ed9) (w 0xb2c15f4aeb86ca 0x252c4b34af59182 0x10b2490c28b1242 0x65c0fd494b90da)) (q (w 0x2c0658085a095ff 0xf8a587c36f0699 0x7ea58ac3dd0eaa 0x72c43946078c0e) (w 0xcac1c4487392e2 0x224644882a2963b 0x5e2590c0d70e5d 0xefc50d4b23814a))))))) (q (q (q (q (q (q (w 0x152a50dc431085e 0xd42592c55315a2 0x22541a84a87950e 0x2c9e17582da912b) (w 0x154a595c3e507c2 0x90c2a94b2d8742 0x154a598c3a10a96 0x2cc61d08b310456)) (q (w 0x2c424c8c5e51321 0x1caa444c2151112 0x68a59cc0d701aa 0x2cee25784b70372) (w 0xa8a59ec1550dc5 0xf8a59fc2830296 0x2d06169898b077a 0x264249cc1131271))) (q (q (w 0x2cea5a1c3e1138e 0x183c13a4b45859a 0x13c448884e88c1f 0x2d1e33b84e09223) (w 0x1b525a4c2f70969 0x12da5a5c6e101aa 0xba450d4b4d85a2 0xafa5a7c353069e)) (q (w 0xb4459d4b51859a 0x25c4347847a96a7 0x170419c846488f7 0x82c35b4b558b86) (w 0x1554525852896af 0x292e2d485a50972 0x205a1c8c3330721 0x1d0624e849f0e82)))) (q (q (q (w 0x278a355c2090d55 0x22561688973112a 0x12d25acc5ff03ed 0xbb41f14b5b85a2) (w 0x9141374b5d85ee 0x2c9a5afc5a5138a 0x2c9e1f283e10042 0x2d8600f8021096d)) (q (w 0xf941f082cd1321 0x2d8e16683e29323 0x10ba5b2c2071621 0x3625b3c10b08a6) (w 0x12c25b4c0050016 0xf1c2d14b6b8986 0x12c44718af7036a 0x884143827496db))) (q (q (w 0x121c22b88c68443 0x9743d34b6f8906 0x1a8e48b86a296e3 0x9743b84b738a6e) (w 0x2dde185834e96eb 0x2ce07e80b30231 0x168a07ec4cd0a65 0x8ac38b819315b6)) (q (w 0x152c056866315b7 0x17025bcc55f0a9a 0x2de25bdc50d1276 0x2b45bd86631462) (w 0x2de62af854d0a96 0x15342a580ad15b5 0xcbc2784adb9462 0xf5416c4b7b89d6))))) (q (q (q (q (w 0x73c0028b091676 0xacc19a850909a6 0x2dec115818f0316 0xc440e74b7d815a) (w 0x63c2d18b7d09d2 0x2b6c5bd822b0e2e 0x2b6e2a6854b015a 0x2b2a5bec35f0a59)) (q (w 0x2aec23c4acb86b6 0x110423a4abb86b6 0x1dc42c487e096ff 0x2b456d86629703) (w 0x169a331c54d0a96 0x18ba56dc2f105e6 0x2e0e410800d0012 0x24006800f1171))) (q (q (w 0xcd44964b858f56 0x12da5c3c5350a72 0x12342584b89891a 0x2e361df83aa9717) (w 0x2e3e1ae83650fb1 0x2e4621b84390e25 0x2e4e40083f10dc5 0xd125cac9b10a71)) (q (w 0x141c29a4b9791f2 0x175433581949733 0x19ae18083428bab 0x4ba5cdc3010689) (w 0x2e7622d8485066e 0x200a595c3a51655 0x2e465c887030882 0x2e7e24189b308d5)))) (q (q (q (w 0x18525d0c55f0b81 0xce428f461591ba 0x293e2aa8a4e8a3f 0x2e8e15982b508d5) (w 0x170a48dcb911235 0xafa28fc5c10a3e 0x11925c8c37b0702 0x2a5419988bf10da)) (q (w 0xacc1c74ba58796 0xae41c4438d871a 0x2e9e0dd8534871f 0x12025d4c35b08ed) (w 0x15325d5ca310e72 0x3c25d6c249047a 0x26c45734baf805e 0x2a143454ae7856a))) (q (q (w 0x2e942e2468b8a0e 0x130c29a45c18b82 0x2e9625683dc950b 0x16fa5d8c9b10901) (w 0xc042104bb38ada 0x2ede1c182be976b 0x89a5dcc2950b85 0x17ec305816d02fa)) (q (w 0x9e400980990916 0x21740fb81f904ea 0x72c14f861b10b6 0x7e401b827882fb) (w 0x186c113c85b10ba 0x5f60e5829f02fa 0x137a113c1cb044d 0xbac42b460b8396)))))) (q (q (q (q (q (w 0x135c4714bbb85ee 0x1c1d54bbd8312 0x131415f4bbf85b2 0x10cc2e24bc18a12) (w 0x2f1626482be9787 0x13925e3c313069d 0x121c4d9848305e6 0x1114187842a9793)) (q (w 0xf7417689f68857 0xe4c328869a888b 0xacc4ef88a89797 0x152c0528ad0979b) (w 0x1cf4518839907c2 0x168c1e386a295a3 0x2142351c5a9170e 0x2e1a5e7c2b30642))) (q (q (w 0xbb42d44bd1899e 0x40b64bd387ba 0x19b433785f50be2 0x624b81a90982) (w 0x1db22fac50d0b89 0x225a336c77d06b6 0x262424348978892 0x2f5e06080f697ab)) (q (w 0xcd42e1856f057d 0x120a2b7c18f123e 0x247e20285a50796 0x17042e18335130d) (w 0x22d25ecc2f1109e 0x4925edc283029e 0x2f5c07882450276 0xfe44bb4bd78182)))) (q (q (q (w 0x32c067871a92ef 0xacc15c841497bb 0x19961eb866497bf 0x1a623a4c5650e91) (w 0xdbc07e4699801e 0x2b961788ae497c3 0x2f02582c2b71609 0xffc5e94bc18942)) (q (w 0x28b64878a2c97a7 0xaba4d5c2bd1355 0x127c5e442af8936 0x76e0a781da9793) (w 0x2f5a5e8c18917a1 0x6443464bd782b2 0x15be250856e8d1b 0x25a453c155114d))) (q (q (w 0x15d42a640978202 0x745454be38e7a 0x2f9614889269517 0x221642b848d1109) (w 0x11d208ac0050229 0xd743684be79146 0xc0450c4be98fbe 0x2fb6195831c97d7)) (q (w 0x14d25f7c4a11471 0x1bf25f8c49f0942 0x2b4c26b4bf38292 0x13c0e74bf58962) (w 0x2ad25fbc4eb09d2 0x2ad647b809b009e 0x168a55fcabf0981 0xd7c3e74bf9849a))))) (q (q (q (q (w 0x2dec2914bfb8d86 0x3c32344eb89d6 0x2ff64128009001a 0x138a5ffc3010845) (w 0xcf44954c018602 0xf041f04c038a66 0x22ce45985b2980b 0x262217dc2fb0065)) (q (w 0x3c0bd4c0788b6 0x302624e8009001a 0x15ca605c00f02e9 0xd7c3ed45738782) (w 0x17bc30b4c0d8d9a 0x134c17987148bdf 0x1c561d08a128c2f 0x25c250fca1f0b49))) (q (q (w 0x25f22e5c9670b96 0x303e1f083e505d6 0x304617982f10b51 0x293e20f8a4f0b65) (w 0x130c57b8b6d1329 0x2db614586da932b 0x2d2e1e980d71695 0x1b9c006800f0da9)) (q (w 0x170a609c6e70012 0x2432a49cd939a 0x305640d800f001a 0x17fe0fc85ff053d) (w 0x305e007800902ed 0x3c00680090e49 0x2d1c4404c198fa6 0x157c2d14b478396)))) (q (q (q (w 0x1f3c18087f49837 0x265e4cb8a12983b 0x20ba60fc0630fb5 0x72c3bd482f8b0e) (w 0x243974c218ece 0x1db2611c00d001e 0x11ca612c77b1736 0x201c6114c2787e2)) (q (w 0x3c00486189847 0x2e0a614c817001a 0x19041a24b83801e 0xddc29c464183f2) (w 0x30b61d08b429857 0x30be17682f71091 0x30c617482f11091 0x2940bc83150889))) (q (q (w 0x1c54424854f095a 0xafc0ec83cb0e72 0x1794616896f185e 0xf82617c3a1085a) (w 0x8241514c339646 0x12a40d484c0986b 0x160c2c487ee8353 0x16945e485a88983)) (q (w 0x30de0b0840f1793 0x30e6251849f0b41 0x30ee4b2884b0f61 0x30f641d88830f5d) (w 0x8724fec9fd1105 0x2c1154c3f8376 0x159c2e288d91883 0x128c5168553117e)))))))) (q (q (q (q (q (q (q (w 0x23c0de821c9887 0xb141a34c458122 0x311e0b0889a858b 0x242624c6850841) (w 0x4aa0f8c1f103d6 0x189454f4c4b8866 0x183e30781f6989b 0x155e2ab855b0ba9)) (q (w 0xd8c29382e308f1 0x156e2cc847286c7 0x10fc21e835b0605 0x259c4b88363086e) (w 0x188c46e89191146 0x13d4151861d0c42 0xd8e02a81248607 0x161c260848d0fd1))) (q (q (w 0x17562798a9a8b33 0x11da281c3290a05 0xc4c53d4a9b886e 0x31461898a14989f) (w 0x249c353859717cd 0x163c5644c538b66 0x138a2c7cc530b22 0x217433a827914ee)) (q (w 0x2b2626185a294ef 0x1424629c30909dd 0x120c22b8b9098ab 0x29244ef8c57890e) (w 0x316610a8b7c93bf 0x316e2a9873d0755 0x31762da84db0841 0x293e46e864d149d)))) (q (q (q (w 0x121a54dc3651535 0x28ec15f4c5f9722 0x7fc1514c618812 0x2ace559886c98c7) (w 0x1a6a632c8c70901 0x23ac3f84c678872 0x101424147f184ae 0x101c5c848eb95be)) (q (w 0x170a634c483090a 0xe441a74c6b8abe 0x95413a439190a2 0xf1c346485183ee) (w 0x2a1456486a30b52 0x1fa43f387ed1202 0x198c27989368d1b 0x2be44ca46a391ee))) (q (q (w 0x1fa249bc48d10ae 0xdf42b449958b0e 0x24042d484090a12 0x31b625287e70fda) (w 0x16c2637c4f30c15 0x217446e88510baa 0xa1430d861d10b6 0x1b453786728bab)) (q (w 0x7241718abe8ce7 0x228c0fb852d08e6 0x1a9435388d51232 0x31c614285b30d52) (w 0x102415f84c90b51 0x1f84085842f061a 0xd6c6388433086e 0x1afc63686730f96))))) (q (q (q (q (w 0x96412987010dc2 0x5540ab825704b6 0x17545888883029e 0x162c39387e70fca) (w 0x13042cc8995094a 0x24042cf8af684b3 0x9640ff82090d1a 0x166433185550ac2)) (q (w 0x1fcc2608995094a 0x214212cc76f0ea2 0x183a12dc85b10ba 0x186c441825104a6) (w 0x9ba2eac28504b6 0xcd40c7838318c2 0x2a145e88b870a72 0x1a343f689010d7e))) (q (q (w 0x17540ff8209040e 0x130412c87eb0396 0x1f8c43f8995094a 0x1d443b7878b0fce) (w 0x121a12cc7a50fe6 0x58c1c28a4116e6 0x82410387ed0d7e 0xafa307c7e703fe)) (q (w 0x19ce29b89170672 0x19a427d81950c15 0x88c2e4848b0b9e 0x89c13a8221044a) (w 0x66c0cc885d0cea 0xa1444188870c36 0x237450f45c98396 0x1ca22e7c1f70c02)))) (q (q (q (w 0x12c40ea85630996 0x122c24681810cc6 0x66411282230fde 0x9e401b81970336) (w 0x17fc44382750442 0x1dbc39387e50f76 0x220c30d885d050a 0x130424686a2806f)) (q (w 0x187446e8037038e 0x1fa4142876f1106 0x97461b86e0806f 0x161c01b818184ae) (w 0xde3f9876f0c1e 0x103c24184330b9d 0x95c12e86e102c2 0x14ea0ccc285110e))) (q (q (w 0x103c19c833b002e 0xe1424384851326 0x81c3f686bf02c6 0x66e3f381ff0412) (w 0x6640ce81810b91 0xdc3f581cb0336 0x1eec3d2825910fe 0x1d443b787270fca)) (q (w 0x1faa01bc78b0fe6 0x240461541818396 0x13d429441998fda 0x231c4c98486833b) (w 0x264a0eac45708b6 0x88e242848708b6 0x1fb2112c5870edd 0x13cc0ff8209150a)))))) (q (q (q (q (q (w 0x1fac0e584df03ee 0xa7a12cc489091a 0xafa2e4c25b0c36 0x2a1448b83bd0a26) (w 0x7fc10487ed0d42 0x16643f581cb0b92 0x87c12888f50a9e 0x2de22e7c55f0fce)) (q (w 0x283a2ccc76f0b32 0x240435f86a10332 0x7fc10482070fda 0x180c4aa81f704b2) (w 0x1fac0e582750c22 0x1fa43b785cf0b32 0x227c37041998abe 0x1fb454f86a1150a))) (q (q (w 0x21740ff82090c36 0x1fac0e582750b92 0x6642e7859904a6 0x1dbc3c587e70abe) (w 0x1fa43f180370ea2 0x9662b589488333 0x6663b781990981 0x21fa2e4c48d16f1)) (q (w 0x6663d282250332 0x182c0aa8be70cf5 0xf9c20487eb0dc2 0x1a742d08489091a) (w 0x2a5423084530992 0x31ac279843308be 0x1f8c3f3855f1742 0x9f42c384c10fd2)))) (q (q (q (w 0x66443f82830e02 0x1d443b7878b0f4a 0x2b41154199806e 0x17fe2b285c28b9f) (w 0x1212301c5070a6d 0x19ca307c163070a 0x11743804611878a 0x19a613e828318d6)) (q (w 0x1dbc12e87f10dc1 0x60412d46738f4a 0x1dbc14f861b0b32 0xdc3c586690ce6) (w 0x1e9443f81990336 0x22fc24140378ea2 0x1dbc01b84c08303 0x78c0f584ee806f))) (q (q (w 0x89c18184e08333 0x186c33a81cb09ea 0x66e14282090546 0x14dc29c851715f5) (w 0x96e1be8bb6844f 0x72c13a4227844e 0x5fc11985010607 0x16cc19383b9055e)) (q (w 0xb8442e88dd0b6a 0x1d8c3ac861b0c3a 0x5fe21b82850546 0x9e413a80990461) (w 0x8c602e80908133 0x8ce48c835b0a59 0x138a170c6830a09 0xc044ac432792b6))))) (q (q (q (q (w 0x14064c984828773 0x7e20b5c16b18d1 0x10dc400451780c6 0xb0425a4599908e) (w 0x2764267877c8cd3 0xa4e2f782928ce7 0x198a2f7c4370b65 0x2a122a3c5470a92)) (q (w 0x1df22a4c1ef03d2 0x1b2a341c7790986 0x1a365c786bd06b6 0x1a8e2c485850ef1) (w 0x11e421b835d0f99 0xbdc20a46bf88ea 0x1c062d285a3078a 0xeee49f83bb0db1))) (q (q (w 0x98649f82610db9 0x24da334c1970cd1 0x3460b47278986 0x15b413585a48e53) (w 0x1dbe2868c528ea3 0x2354491825303f5 0x6cc471478b8c4a 0x85c10c86988f4b)) (q (w 0x1f8648788208f97 0x2e0a3f1c2091019 0x14ac3d847e59042 0x189448c82a30fcf) (w 0x24ca3f7c6610cb6 0x1ad23f8c20700c6 0x2882428c6cf04be 0x18c35c48878412)))) (q (q (q (w 0x1a3c5d4489f8f46 0x1a3c4f84901910e 0x8ec5d449379752 0x10dc360423b86b6) (w 0x229443a493f8da2 0xd7452b49599752 0x1bfa4cac6b50f06 0x9e24f8c7cd0202)) (q (w 0x188c30982a303ea 0x1be42be871083eb 0x288626185a8941f 0x4aa118c2170461) (w 0x874046405d80ba 0x7ce13e81f29483 0x49a57dc50f14e9 0xa5c02e4b7380be))) (q (q (w 0x2e0e28c85c480bb 0x2e3e06082950251 0x2e824a1c9431071 0x3ca5dbc50f052e) (w 0x55c3574be78182 0xc9c3004c17829e 0xc9e0cb81f70912 0x30ae3eb84f50fb1)) (q (w 0x2ff261bc84f024d 0x1fca12fc9d904be 0x8943f447f391ae 0x3c31b42258d46) (w 0x1bfa351c00d0012 0x10dc3fd47e9829e 0x7b409348d79076 0x2b438b4bfd8536))))))) (q (q (q (q (q (q (w 0xafa629c54b0a9a 0x1aa42d94c6196f6 0x31b621c86fc98d3 0x1ca2638c5130ad1) (w 0x31d60df8c7383c6 0x3400785830c5d 0x1de263bc9d90012 0x31ee2c18c798afe)) (q (w 0x20be63d882f0efd 0x31f6400857d0ee1 0x316a63fc1a317e9 0x72c41a4c818d32) (w 0x15f44234c838f32 0x2d5c3cc4c858f06 0x185630a853696af 0x1e72643c4a117ed))) (q (q (w 0x322e3b38c898afa 0x1ec2646c69f12cd 0x20fa647c6ed02aa 0x1ba241fc77d0afa) (w 0x3202648c6d90b0e 0x1f72640c00f1812 0x1ab2649c6df07e2 0x324c1ae86cf07e2)) (q (w 0x211a649c47508ee 0x2fa21f8c6f307e2 0x325623c8475086e 0x3254649843707e1) (w 0x1f3403186c087e3 0x325e61587de992b 0x32663ef8c2b0b69 0x49409583cd018d)))) (q (q (q (w 0x327634c88f49937 0x1afa64fc50717ed 0xfc449f88031726 0xccc23143f19926) (w 0x1e542bc879c8d7f 0x2e4e15c8418927f 0x20ea649c9210dfd 0x12ba650c79f0396)) (q (w 0xd745cb4ca3893e 0xb441f14ca58cae 0x340048c0a994f 0xf9417584189817) (w 0xb444354ca987c2 0x223460285709957 0x131e2638b868ae3 0x223601283d91371))) (q (q (w 0xd1a602c35b0dbd 0x235447c81fb0956 0x82c5be86910d0e 0xfa610583e88957) (w 0x1a8a5bec17709e1 0x15e440b46a38e0e 0x32b64b387fc8e0f 0x147428d833503e1)) (q (w 0x44c4878c2c8a3b 0xbd40194caf8742 0x1f72658c08d0122 0x1b32659c6cf00c6) (w 0x71417d4c1f983e 0xbee0688b4a838b 0x2b9a5a5c49f185d 0xaec5834ae7856e))))) (q (q (q (q (w 0x26f622a89bc960f 0x2afa4ccc2b71331 0x5cc2ab4497892e 0x140e24c850282e7) (w 0xb822abc16513bd 0x64411342e18932 0x1266621854a844f 0x26f24efc2b71799)) (q (w 0xbc44cc49bd8aca 0x5ce24d81729333 0x18424fec28513f9 0x85c113461197e2) (w 0x46e0a7811a844f 0xe3a55fc35d0689 0x79c394438f856a 0x1ca608089f283cf))) (q (q (w 0x1b224f9c1010e15 0x2f360e58c830416 0x2b7a617c1010e25 0x21ca203c483080e) (w 0x4043fc487386be 0x294434d4adf8e12 0x294642e88ad04ee 0x10a2439c20b10e5)) (q (w 0x26244d74c438742 0xafa4d7c37b1722 0x26cc5a84ac19582 0x1ce45164cb587c6) (w 0x2ea44578bb4945b 0x2ed2457c1010872 0xc043204cb78202 0x32ee05181769973)))) (q (q (q (w 0x1ae2275c17709d5 0x55436d4cbd82a6 0x2b0c2f74cbf8f0a 0x15e44194cc1886e) (w 0x33160b283629987 0x21d25accb590545 0x2a642964cc78c4a 0x332603387569533)) (q (w 0x2a643308595198d 0x21d22cac20908f2 0x164c2cb852d0bae 0x32f436e45978412) (w 0x2ec0b280ee997b 0x332e1cc854e998f 0x1e9a666c1650249 0x114c2164c6d98da))) (q (q (w 0x1e9c5ff87a2999f 0x9040964bff8f5e 0x2bc60278af08483 0x334621b82850b1d) (w 0x334e4a981e5193d 0x29aa559c5bd1565 0x25241a642438486 0x2a4055855294d7)) (q (w 0x55c0aa86ac99ab 0x33660a7863699af 0xafa66dc73908c5 0x53435c4cdd877a) (w 0x170a0a6cc170dfa 0xc0a60bc9cd0532 0xeb44c54cdf843e 0x321a4c5c0071682)))))) (q (q (q (q (q (w 0x332a5a0c49d0322 0x1241a84c878aca 0x33862b08a229997 0xe2a187c30f0851) (w 0x22ac5884ce39332 0x127c250853299cb 0x33a617682da99cf 0x1d5a3b2cca30ec9)) (q (w 0x5ec5a6475780de 0x1bde16886f7162a 0x10a2187c30f139d 0x13ba651c9cf0632) (w 0xc5c37b4ceb838e 0x68a676c867117a 0x12d417e89130032 0x7041374cef898a))) (q (q (w 0x16a42d0824901da 0x121c16584c905fa 0x22f4196868081db 0x39c4748ba299e3) (w 0xd7c44440e782ce 0x1db43bd86b50ece 0x21ca679c77d0f06 0xa443cf487380c6)) (q (w 0x33de0a586ac99eb 0x273a67cc143090d 0x1aba4e7c2b9073a 0x50267dc14702a2) (w 0xe941154cfd80de 0x27ba680c23f19ff 0x33dc36949ef81aa 0x13ae0c284ea99ef)))) (q (q (q (w 0x13aa681c2150b95 0x44c52344eb82f6 0x34165a88848948f 0x168412b8555124d) (w 0x26942a64d078b52 0x2452684c5a5138a 0x342e0c9818d04de 0x1db435a8c590ef9)) (q (w 0x12c40d98bd098b3 0x28da686c5110986 0x343e1fd8a3b0732 0x2d7e2af8b5f18d5) (w 0x2d4a688c28d0905 0xba41ee4d13833e 0x18be089862e9a2b 0xa7a681c2911a05))) (q (q (w 0x22243b34d178bae 0xa142e54d198d6a 0x27dc2468b249a37 0x347e1158be29a3b) (w 0x1e0c3be8a430ecd 0x348619a84e89487 0x32e267bccfb19ed 0x1f7c4018ca100c6)) (q (w 0x1da265cc83b0da2 0x24843be426184c2 0x24863c1877b0df2 0x20ec3ef8bb51005) (w 0x30be617880299f7 0x9e218dc32d0635 0x32b43fd49419282 0x8400e83e2995b))))) (q (q (q (q (w 0x1edc27a8bea9a47 0x1bf43d387af0f46 0xfc44794beb8f62 0xfc658886231146) (w 0xa840ff86150c39 0x23c414283bb07e2 0x18562c387ac87e3 0xd743b14d258ed2)) (q (w 0x349e40587af0d92 0x1ad2694c38f0d7d 0x22040318cb30afa 0xc0420e865311aa) (w 0x1dec2be88389a57 0x34be0e585d49a5b 0x34c63eb87a30eda 0x204c3db815708ed))) (q (q (w 0x1e8c0ab86bc9a67 0x55c3d34d358f9e 0x55c3644d378d82 0x22b446e8c5c9a73) (w 0x2504585861b0c3a 0x1b7c146826913e2 0xff41fc82850fba 0x1f4c3e687a307f6)) (q (w 0x10cc3e787d70fbe 0x1b7c0a386fe9a77 0x1e8c1fe83f9051a 0x2d1a69ec7cf0fa6) (w 0x1eac1464b478412 0xa2c6244d3f97d6 0x350e1808d418202 0x351664881551a49)))) (q (q (q (w 0x1baa59ecb3d0f4d 0x1bca6a3c7af02aa 0x99c13288470806 0x33ec13984e105c2) (w 0x18944568675054a 0x198432b828104fe 0x20ec1f3847511de 0xd6c23d42658e86)) (q (w 0x1572133c7590f62 0x1cdc40e83b309f6 0x259c2f785b50356 0x9ce14282391616) (w 0x1ec44b384f50e65 0xc0420e826704e6 0x22b43308625176a 0x196446e86570cea))) (q (q (w 0xa14656426788ea 0x2a4435342738f4e 0xb863fe827306b6 0x2ed21d9c66903f5) (w 0x19d445683010e66 0x199c2c3817088f7 0x176c59f82630166 0x1a6c32986250bda)) (q (w 0x1f5436f86bd0726 0x50c0b0816313ee 0x343c4d88b9f0a42 0x10cc5d186ff11a2) (w 0x1f343e987d10a7a 0x22a2059c7df050a 0x11aa0b8c28d02ba 0x2b5c24683390e72)))))))))) (q (q (q (q (q (w 0x98c2c387d484c7 0x5c43d180b30eda 0x350450740b38fa6 0xc69683010396) (w 0x35043f886ae89c3 0x13ee14283010396 0x138663e843309c1 0x1b2434d864b16c9)) (q (w 0x350a27dc4fb0e16 0x1ebc37e855d8396 0xa143f844fb89f6 0x1fec3d386c10396) (w 0x58c4fb839309f6 0x26c45cf85210286 0x10cc2708c391a1e 0x13865d180030166))) (q (q (w 0x328418089071891 0x20ec40187b7185e 0xc059843309c2 0xe1410d8b868167) (w 0x121c0c68191093e 0x2ce059815d02e2 0x13bc29b84cf163d 0x28341968b0709aa)) (q (w 0x11ac23f81630576 0x98c4fb83bf173e 0x30e468f44e19746 0x13840b88193093a) (w 0x2fba059c9ef0166 0x232c5274171893a 0x229c103817e89f7 0x5640ad86df0d7a)))) (q (q (q (w 0x17b614287b90fa2 0x265c0f880650309 0x192e29b8339125a 0xf2c3ee86a10fa9) (w 0xccc2318cd10b0e 0x7fc10386bd0c96 0x1f4c4f7876d0baa 0xc2f687d70396)) (q (w 0x2cc23387cf0f9a 0x17b6219853d0a4a 0x118a0bfccd102fd 0x17b4334c2b3056a) (w 0x7fc69845ed8166 0x27bc00187d30c96 0x2a4c1df84630666 0x50c69a81550dbe))) (q (q (w 0x2cc3e786690bda 0x7fc67245ed8f46 0xce42aa85370b66 0xefc24784631a12) (w 0x4dc1f883e10a42 0x564142843319ce 0xfc6233815b1a52 0x1fec36081cb0fe1)) (q (w 0xfc605983f08d5f 0x72c3f885d50d69 0xee2399c2851a4e 0x14dc36484f31252) (w 0xa1439981ff040e 0xa142198d290d5e 0x138c50b841c8d5f 0x217418081cb0606))))) (q (q (q (w 0x5fa399c675115a 0x126c399880b0f82 0x186c30e88dd0b66 0x1cde142853d1622) (w 0x4ec115823f06c5 0x1ce41f0854f02f6 0x265c1df83cd0796 0x2fc4325833308c6)) (q (w 0xd8e4f7866908ce 0x1cdc3fd8d2f0ee1 0x10cc357836303fe 0xc2f680b30a4a) (w 0x55c47043f187e2 0x95c2aa85a510a2 0x186c34f829f0b66 0x1abe69c880a8c97))) (w 0x1ccc34f8a5f0c95 0xa142198d290d5e 0xc97 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,46),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,70427603630808318149271692),(24,900821639964467334),(27,1753174),(28,454634856505781752285016908601761049657410),(46,76472675437228434505547921),(53,1139547609419415733),(59,111225787599529900205940815),(75,58654213782778251633642296189116481565),(76,52174511276858908223245567086349860904),(77,1094504467595583690),(78,8117414157133615882380),(89,41875611089513646519732341033422929979),(92,86322065752118),(105,8412683683694915035271),(110,1013428126947156118),(115,41377150551479012773752150068397547671),(118,75264155680201397312807113),(126,1121528814205796553),(134,1094495670428213395),(135,8966104026352293486731),(138,119857237680263),(141,4612122915974116999197),(152,8966104026902922125513),(153,12013871250),(166,85771571437601),(181,1026944424863801489),(182,10847144912192706764806),(184,1058471821144867020),(185,37783396502000237560561704),(186,91819019944070),(187,94018043199622),(188,98416089710726),(189,124804368777350),(190,1271288134118283426971757827006145081196797986),(191,1393951762278700316422382197580195337890816032),(192,9335079445721628868768),(193,92918531571846),(194,95117554827398),(195,99515601338502),(202,194621209362531),(204,129206173704365),(205,20771479611373918284407259527203119136),(206,13577366650333239771184),(207,16242262243),(209,11275657350),(212,1621361843598065703),(219,109962371203209),(226,128103306305670),(230,2150183021712667094620374800023562),(231,11544125578),(232,15704883371),(233,15704875146),(234,75264044999739703767072925),(236,1026942225639629000),(237,4612122915974116933661),(240,18112759891526742782501742838389424141),(243,1067478468093370536),(248,8744693534779314937998),(249,8707655931444491026493),(250,1059696320886729280101571313679),(257,117269494144196338226946082),(262,1026942225236975816),(264,1121530463137759433),(272,11585118260682304167978),(273,9187505493131415257245),(274,1884374),(275,1121528812594897041),(277,12081062034),(278,16241819827),(280,72845455256526777952116878),(281,15680241426592126591024),(283,1053911039865626678),(284,114859759342597481028821024),(285,34155991763780352463994912),(288,66497856869826268782346380),(289,139102986346675),(300,76473745672688417816322255),(301,1085492868750647441),(303,9150395803062139101241),(304,136349642915897),(305,623995230714383414939600142492),(306,12656071677512589657757257496745337687226847362253788933390368),(307,2676259584947867642633060516814774254036279328),(313,940906974040123966614305194043),(326,1026944424931295389),(329,2515266397298923014271456770277404),(341,12470512451469814947858),(343,297140974714950986839901093940),(344,7160225445169943149278860122120266),(354,12322888959833724805134),(355,827042477460455760500823244872),(368,39881586497174370317364903432239571003),(371,124523196739434889154707464),(375,109412682498185),(381,118207634554904),(385,11585037196439035723823),(386,62871706699349633019265160),(391,8634067138824709456011),(397,1053963823470985419),(403,68612701957576669935296554),(433,2810224689523245679551770859715891859100532881),(454,1080987069898670224),(455,1008923428546789520),(456,72543814313632103021019278),(458,8855450584058294812829),(472,127006881923177),(473,91282459710525253729247246),(476,109411771653779054783848495),(477,136349642924089),(495,626472622208501129055070486728),(500,34155991763778151293124625),(504,23021360656574428546033449827102018700357841412128),(515,8892357587952867737753),(516,1121521666105114777),(521,1117015867454570701),(523,9187573047126564462797),(533,8302021236950171861131),(546,8597218685024632193230),(563,1135030266232520860),(564,12987016787981636993041),(568,623996742166823858302160109778),(573,1022571117394871315027036971067),(581,14942159955973048975366),(583,15705358563),(584,1026938926232289433),(585,136355885326525),(586,1013428677374484683),(587,297137347494716228791800496162),(588,5030639291899669258963435803705515),(595,720662262109593742),(597,279805884750195533073965260814),(601,75264192600716640591208646),(607,13577348635934797078569),(608,16242098231),(611,76171219020334484220641449),(616,8966090515553747280019),(617,1080992019110232232),(618,74962293209726508034818248),(619,1117024664621220008),(624,343045006045320552299469554438119672627356),(626,1103507267864068296),(629,9298240006262598221958),(636,76473745668182069678473425),(637,8458542304514273427586987711750170),(640,9187505493132220924064),(641,307042076882487431396084695084),(642,13429788193594314162220),(648,1121528813870399656),(651,11142189231282564972561),(653,1135039063399416012),(654,76171182140358783877128334),(655,9335151511563211866284),(656,623997044324487282064988283088),(657,1135039063399170220),(675,1121529913650340019),(676,1121528813870096557),(683,1026944420635943057),(685,7708187196958688130282974519984208),(686,309517351981630540618521763869),(692,1121528814205984976),(695,72544293924475519219761333),(696,9150688575523980214422),(697,1135041812513841332),(698,1135043461982617780),(710,1139547611231781084),(711,37783396411922745173442592),(714,299615645240530850851462701088),(715,36574175408367542557073440),(716,9298276025712023183453),(736,9335115476167445512380),(740,1139547611231772903),(741,37783101309053563100954672),(742,14499438098204019736582),(743,14161445043),(744,15089733908562725388294),(745,127008090284167),(746,37781330205429361757511722),(747,3023169),(748,2842939),(749,3547451),(750,37782916774058281973399612),(751,3219725),(752,3514641),(753,3547409),(754,120410617782426),(755,3449113),(756,3547417),(758,2810224689523245672123223855847414392133632059),(759,14020088509750865256508),(760,14499591248083033849922),(761,3187043),(762,1139539913106628796),(763,990912324880752787),(764,3219811),(766,9335174022963675136160),(767,1139544311153205436),(769,1139543212648169648),(771,34155991687194967395319822),(772,3252579),(773,13355929156955920621615),(774,1040450275608510671),(775,132506252443793),(776,1085489020795486384),(778,15435563063),(779,8855486620551492485288),(780,1035908187906162790),(786,3547457),(787,9039999095636198351001),(788,8412728729038447321295),(789,14942313105852063088706),(790,9039999100585275711690),(791,8929210505215767265394),(792,1080944184179867760),(793,15052993570294320398402),(795,702641815480746012),(796,37782916796570231252451357),(797,3023183),(799,3481935),(800,24181431311148993462222862),(802,1139544311555875029),(803,1116972981198831736),(805,103678991274510393809537607289218256948964477334356462474283573281),(806,3416411),(808,3514715),(810,1053922586415644778),(814,76473745663674071132086487),(815,9187573055923462873301),(817,1121530463943221474),(818,119861331779735),(819,11585118278274758623261),(820,1135030266232520905),(821,12322906976431257542726),(822,1080977166776803382),(825,9187527986388124172342),(826,3383659),(827,2973999),(828,32342381650910976496230442),(832,70730683825120790760251596),(833,1121524407836917814),(834,1562782060006162458),(837,1139543212648267957),(838,1080977169931051089),(839,3023201),(841,9298244509318241714379),(842,72846340947973834312122568),(843,34156139337730741036646417),(844,1026919683100868776),(845,12765561280206010277917),(846,9003105606939157643476),(848,1121530463808970968),(849,810742502202245148),(853,96718234826095207838384153),(856,1085489020191482032),(857,114363102478351),(863,9298167940976811344081),(874,684627416971264024),(890,12416606363),(891,8523368657784717525126),(896,75264635291046463315312792),(899,15436914809),(906,1094495120471548039),(907,12416606354),(909,80273610948662),(911,80273610948666),(913,118207634554944),(914,927821796849270862),(915,75264598474127207284113615),(916,29319808829438023770046493),(917,981864992377716826),(919,1008886590141939808),(920,7822338331537795268742),(921,8377236837509392865375709563412527),(922,34156139261156903793066016),(923,22199165609065088373578709731807090479049883377696),(924,133605831188693),(926,133605831123122),(928,125908511481958),(930,1135006073687965820),(932,1139544312226996437),(933,1058466323519676623),(936,1139547609419391129),(937,614091710584585833374241325254),(938,116009685147786),(939,129206576603275),(940,309514329630174497402702397472),(941,16644694215),(942,1116975727226069046),(943,11806208973588706623517),(945,309514329630138468605683433504),(946,9150666051479267909830),(951,1139539912234213546),(965,1072075721095066102517565890574),(978,1044962122311016615),(997,8892357563211104788625),(1008,15369650290),(1009,8855446014478036377647),(1010,1089970077414260850),(1011,13577884561539796041776),(1012,7600761173241754034209),(1015,106696558504579149500645408),(1016,23878683284360327426474001),(1017,16913186940),(1047,1982694),(1048,2031846),(1055,16644964464),(1060,1094495120471548102),(1061,9664602161),(1062,12322934001327489499206),(1063,125359158403281),(1065,1418702609883824188),(1066,9187564043225576104141),(1067,1094503917638443206),(1068,1026940026482163865),(1069,3383599),(1070,3383611),(1071,2892091),(1072,1094503917571096746),(1073,1058466873409683663),(1074,74962256293719262832951494),(1075,972895730972352647),(1076,1026940026280878283),(1077,8412692695292820635790),(1078,1139536064883155144),(1079,1026937277300465809),(1080,8412670174545636294795),(1081,37783101309046414865981457),(1082,11806425149669892284448),(1083,8855419025868775497821),(1084,12987016787981636935697),(1085,8412683685340961161351),(1086,2031703),(1087,2031830),(1088,11142315338119512449038),(1089,11806479192865622130736),(1090,73450914556265487358607560),(1091,111225344855148633803726895),(1092,309519165923712737481087778833),(1093,118211527385238),(1094,119310837670039),(1095,139104596893867),(1096,19647258443765338347929626),(1097,1139543212648366288),(1098,8523422700980246069390),(1099,8412728727934975844506),(1100,1139547611231568050),(1101,1013424278857842841),(1102,3121505),(1103,927820692370874383),(1104,7933005263191407755400),(1105,3514721),(1106,2892097),(1108,1085491219751575712),(1109,3121473),(1110,3383643),(1111,279806791223248854758038175773),(1112,3416379),(1113,1562817797959680060),(1114,29319845686888028388589600),(1115,1134987379708313724),(1116,80273610948672),(1117,1085491220020134095),(1118,1040449725382910154),(1119,1139536065151606984),(1120,1139531116141191322),(1121,19647110820272602746191886),(1122,16980418716),(1123,1026944424327389391),(1124,8670996651920655474888),(1126,16980418780),(1127,1013430876934693074),(1128,16644685902),(1129,1753152),(1130,3547439),(1131,9298212975316300472413),(1132,103915862712458),(1133,29319808829428677921341469),(1134,3416445),(1135,1121530462063755417),(1137,127558852821160),(1138,16980418748),(1139,15101272217),(1140,1139547611231617208),(1141,9187564041576979857568),(1142,16309330098),(1143,29319845722916825407553568),(1144,2031680),(1145,16644833376),(1146,1139547611231699122),(1147,1094504467595583658),(1148,3383631),(1149,2892111),(1150,1121523315305160857),(1151,1139547611231748312),(1152,279807093454708262015361998880),(1153,1139543210634641553),(1154,990912328639307915),(1155,1134992872366907451),(1156,118761685950611),(1157,1139547609218121885),(1158,66196252509633430609363084),(1159,16309330130),(1160,129207784521866),(1161,132505111175335),(1162,16711983288),(1163,132505715417264),(1164,3481969),(1165,1135030266030686301),(1166,129206173802669),(1167,1121520016569073824),(1168,5111761502066994175337067939487770),(1169,11806208971939372072977),(1170,16644513965),(1171,37783211921949166198521888),(1173,9298244509318241714380),(1174,1135037413930401964),(1175,1855518784631537696),(1176,11142315338119445266446),(1177,19647258394225192691040270),(1178,936862532081139847),(1179,34156139369260889183739936),(1180,1008926723457204320),(1181,12685041810),(1182,9298167940976341516444),(1183,16644882490),(1184,19647258443769736394440730),(1185,136355146301483),(1186,35738020683801),(1187,1121529913046376658),(1188,1085492868750647503),(1189,9335079442422691332250),(1190,129207784136843),(1191,1058466322848465038),(1192,129207784038539),(1193,1139543212648317098),(1194,3481963),(1195,139104060407989),(1196,279803768724178326555694850080),(1197,3416427),(1198,139102985756733),(1199,1085497268072218825),(1200,1121515067826962569),(1201,131951059542065),(1202,1080943079768596527),(1203,14020088508102268911676),(1204,1040445877025054862),(1205,972895730905194646),(1206,1013428127551529110),(1207,1094495120404332698),(1208,13577366650333239574576),(1209,1040449725315760270),(1210,114363102093451),(1211,8412728729038447386839),(1212,702630265642000443),(1213,118211594223783),(1214,1026942225639637192),(1215,8412710711340798976150),(1216,1085485721589465289),(1217,127007620407462),(1218,1040450275608494287),(1219,1103507267595632840),(1220,1026944424662982860),(1221,8929206034605582499975),(1222,123709823778973),(1223,564568668109027016408521334934),(1224,69823878784448976383066262),(1225,1121521666642092236),(1226,5111523776171343925250159546908719),(1228,1135044011537080521),(1229,1026944424931451080),(1230,5050916748228279694518374927663136),(1231,123709555343511),(1232,136904768684149),(1233,874060931337305936670510252112),(1234,101716839432344),(1235,75264635363109006095352008),(1236,1013428677710078103),(1237,9335174029561080512725),(1238,9335151511563212128460),(1239,68917073721255861844885649),(1240,1085492869623087313),(1241,123709555318944),(1242,123709823721632),(1243,9335137998015148269772),(1244,977398780709625990),(1245,1094495120471548054),(1246,76473524289237686672859340),(1247,1094498968963555482),(1248,1058466322915647686),(1249,1013430326775750810),(1250,136905573990569),(1251,118211594494102),(1252,1099011915513651410),(1253,1121520016703504534),(1254,139104597278893),(1255,8966171583096624423118),(1256,11806479192865420607517),(1257,1103507267192979656),(1258,34155733486843123370377230),(1259,13356005721448725102666),(1260,98967590600758),(1261,1121528813870252208),(1262,1134942844319391798),(1263,1085491218744606873),(1264,564565645462391544464620978314),(1265,1040449725517127830),(1266,1121529913046393045),(1267,29319845736440270149648410),(1268,11879637135),(1269,1139539913509396685),(1270,114363102445713),(1271,133605160050835),(1272,8043708243427744768027),(1273,8633778846318163615771),(1274,626472924476876542457211945160),(1275,8486475169637500305608),(1276,626472924476876542457144828104),(1277,127006881423459),(1278,37782916774043986778587184),(1279,9187577559523492823249),(1280,69521536631065378811396296),(1281,8671005660219488985293),(1282,8377170021389043374715695199281226),(1283,13356465095208189386826),(1284,123709823844505),(1285,1013428677374058641),(1287,16644276252),(1288,53329938096153),(1289,118761685926023),(1290,114363102478471),(1292,4612172457219889520669),(1293,8412701700842472407194),(1294,123709823778849),(1295,114857140314817161924935740),(1296,1121528813870317752),(1297,616567892894588977933727752392),(1298,1121520017039089872),(1299,1058466873409683661),(1300,1058460275534569670),(1301,114363102478481),(1302,9298276039463033086162),(1303,9187573055923731357912),(1304,133605831155925),(1305,1121523315976634537),(1306,623997044324487280414646984908),(1307,75264118786712700272099528),(1308,8707921672962785788108),(1309,9187573055923462799573),(1310,1139544312227045589),(1311,5050916748228279694518374927654944),(1312,594263208866052625437004234888),(1313,623994319186291627339169529888),(1314,8966158070098450620623),(1315,129207382007947),(1316,123708816728209),(1317,616559428347343398083389521968),(1318,29319845722916825407553565),(1319,1032515441575152628765896966170),(1320,8377239354492949303023205873852442),(1321,127006881423399),(1322,127000640020519),(1323,309514329630138468605683425297),(1324,309519165923766794971811274812),(1325,1094503917571219669),(1326,981904030141407378),(1328,123709823844509),(1329,9298240006267967611082),(1330,76171292834334579537576138),(1331,76171182131347190535807180),(1332,76473450479738995181469900),(1333,8892357580805170086086),(1334,53329938096145),(1335,1121523315976560841),(1336,1085495067505270953),(1337,103916265373852),(1338,626472924366164552817562976456),(1339,1022604971449958754996294475818),(1340,76473745632148873740386504),(1341,120960977551507),(1342,75264524660127665212891353),(1343,1445717609772875824),(1344,34155991687204313848217632),(1345,111230362855936439955882032),(1346,1121528814205984944),(1347,70730204160228680669446282),(1348,544757697290793403921059741836),(1349,118211594018951),(1350,9187573052624927908041),(1351,1062978719844114637),(1353,118761685926041),(1354,1139536064882999453),(1355,1558361475721683018),(1356,34155991763778153507848224),(1357,106390084321065885076029457),(1358,113813011087511),(1359,11806353092076122865689),(1360,14020088509751939129436),(1361,8929206035155875692742),(1362,8929264583050610270409),(1363,1085494518957662409),(1364,1121523315976626377),(1365,29319845736440270149992480),(1366,8966203116541158547657),(1367,1058466873409249419),(1368,9335137998014275797193),(1369,76473450448211049077776560),(1370,1094504467595583665),(1371,1121530462131069129),(1372,1085496717980950733),(1373,34155733468823776722681870),(1374,62871485144761566481203340),(1375,12322861933837510909966),(1376,69823878770938177635631308),(1377,1715924790516842528),(1378,37783211944482009621430304),(1379,1445708812874612768),(1380,1121530463808970936),(1381,34156139369260888915304480),(1382,11879637126),(1383,139102986313901),(1384,133605831139541),(1385,127008761258150),(1386,29319845722916825340444701),(1387,73450951463264434129682638),(1388,1040450275608019079),(1389,1121530461661241528),(1390,601709892008019875145216278732),(1391,8486484144393913065499),(1392,8892357587952868188320),(1393,8412701696994047139994),(1394,1089990971021205705),(1395,9298244509318174744777),(1396,1085497266528559277),(1397,644076875631173686),(1398,1026942225773822109),(1399,1139544862318362829),(1400,114363102224523),(1401,1121523315238314134),(1402,626467483757186866425871523994),(1403,1121523866068074712),(1404,1085496717980852429),(1405,5132066196407730697145918160437421),(1406,1121521666105204940),(1407,1360178899908419598),(1408,76171514204269013838307544),(1409,623997044361412295409798979800),(1410,9298280542513911234761),(1411,8892389116998885998797),(1412,1058470171206344843),(1413,11806479192865622130720),(1414,14905509701243808317480),(1415,1085481323207401670),(1416,11806479192865622065184),(1417,12416508038),(1418,972895730300936330),(1419,1139540462862180509),(1420,1139539913106366621),(1421,9335174030111171870889),(1422,8265082710607321956496),(1423,97318256050320),(1424,8265109701964690702432),(1425,98416425255046),(1426,133605831098514),(1427,8486470663288824971407),(1428,1445708812606111776),(1429,73450730012249808406995078),(1430,1094498968963571890),(1431,9187573052624995147992),(1432,1094498968963571858),(1433,120960977617043),(1434,8265136760399987286172),(1435,123616834470152191827386402),(1436,981902926401323098),(1437,127008761233542),(1438,981868288160776225),(1439,11806208973588706598929),(1440,1925349),(1441,8412701704141543784598),(1442,1040455773166575750),(1443,279807093823562070999276314638),(1444,1040450824424702118),(1445,1094502817254269082),(1446,1040455773166624934),(1447,8412701699742960402574),(1448,8523422700980582056135),(1449,1040455773166624902),(1450,76473561110659443088392348),(1451,1080943079298834479),(1452,19647258394225192691089440),(1453,1044962121573064870),(1454,128107534688406),(1455,9335174031209676865688),(1456,127008760782983),(1457,1040450275608436886),(1458,96718677547955175890878481),(1459,139102919409821),(1460,117657945956491),(1461,1121528813870399654),(1462,684615866930929688),(1463,8412728726288862544029),(1464,981834200615673881),(1465,66498483964537087903039633),(1466,981834201152561177),(1467,936862535705018507),(1468,1139547611231772898),(1469,129207784546474),(1470,8670987639219748421766),(1471,12987070831177165439005),(1472,14631485530),(1473,1139531665762648237),(1474,98967590600768),(1475,9298244509318241452204),(1476,1094503917571063974),(1477,1094503917638443174),(1478,995415378779332754),(1479,76472675473257231524511897),(1480,1026944424327389329),(1481,9150593986187239162008),(1482,8892375604000980631728),(1483,1860030631871332366),(1484,1139543212648366256),(1485,12322906976431257542670),(1486,8301958174457740894356),(1487,76170628652458287555674268),(1488,1139547611231781052),(1489,1135028616763613340),(1490,8597223194671640666322),(1491,1085497268139139241),(1492,12987016787981905813536),(1493,1094498969366208720),(1494,133605830893749),(1495,65289410570967669760229521),(1496,8892357587952868196564),(1497,1139547610761887925),(1498,12765628834750780792858),(1499,9335174031210683146397),(1500,1139544860908757149),(1501,1094503917571219657),(1502,9150666051479267770541),(1503,65894353330339971014918343),(1504,8892398125847945208020),(1505,139104060145757),(1506,9187528014429429596364),(1507,1058466322915647630),(1508,1121520016770400416),(1509,15828256725347812728861),(1510,72544182901655031775617067),(1511,8634058125027780444298),(1512,9298280541963685331113),(1513,1121514518809747640),(1514,8412728725739174199456),(1515,7969808677697011941512),(1516,1139536064614637756),(1517,29319845686888028321480733),(1518,84122774093878),(1519,1008925627905581208),(1520,1121528814205788361),(1521,9298276039463032750258),(1522,37783211921949165929889821),(1523,65288783476248604570755222),(1524,9298086833846011830353),(1525,623994323983066660774645071931),(1526,981899631557959818),(1528,16175112368),(1529,702614872478982169),(1530,9150666051479267508390),(1531,129758144512172),(1532,1121523863249158325),(1533,8265069165717538734161),(1534,623988277693590458920372224148),(1535,104580717454789893650120730),(1536,13355924648408021327914),(1537,9298244509318241714317),(1538,7600743167640612773912),(1539,8412728729038313152669),(1540,124806650757288),(1541,1026919682631073959),(1542,8929151952371149840465),(1543,8412710711340798935190),(1544,136903225057464),(1545,810742502202212376),(1546,1053941280395296874),(1547,1139544860908748956),(1548,927840490828922958),(1549,1139547611231748280),(1550,8265123242997524987979),(1551,8929151952371149299727),(1552,128646484713515),(1553,1008905284121591904),(1554,100953939941839588544659470),(1555,12987052816778924785689),(1556,1035926881885814886),(1557,8855491110951476633678),(1558,8966144560948835467414),(1559,9298140883638609731611),(1560,1094495120404390089),(1561,7969961829223145488518),(1562,11806425149670160719904),(1563,564566249851307184059699069068),(1564,16711983320),(1565,131951059410991),(1566,96723363782084074471358512),(1567,131953811923116),(1568,12081062027),(1569,1094495670428688586),(1570,72543223797119520225738892),(1571,123709018415257),(1572,27808651491857247890653210),(1573,6936696433977169379421),(1574,15975317252734481530905),(1575,1058466873409659027),(1576,1058466322915647623),(1577,134156727894201),(1578,1085496716705767594),(1579,8412728726285708402833),(1580,111230030769521959713120310),(1581,8966135553199758000274),(1582,7708172341677700124820318760296474),(1583,8412728726289198088337),(1584,8670996659617572389034),(1585,1441249191900184608),(1586,8412728728488490205391),(1587,12765583798204147130397),(1588,1945623766286172220),(1589,1139547611231649980),(1590,981870487184056384),(1591,13356510121307851415599),(1592,9335174030110903369933),(1593,1026919682966642856),(1594,1049464069583937707),(1595,1089996466230231208),(1596,15435980854),(1597,1884275),(1598,16644784218),(1599,9150666051479267508358),(1600,73450656238788712510881960),(1601,1080992560945946667),(1602,16913465468),(1603,1139544310817661106),(1604,16643473463),(1605,2031674),(1606,15200680128819680215100),(1607,1080947480969617441),(1608,15436283928),(1609,34230785256878919311625955396861419546),(1610,8043708236831480209423),(1611,9298240005716868702286),(1612,940910601039015841510602686524),(1613,465519862336850895076083253388),(1614,626472924476817994559859818664),(1615,1139543212648317100),(1616,1135035757279698987),(1617,8117553796213143863435),(1618,13023838208638473871374),(1619,1040450275608486038),(1620,74961665925842512922214550),(1621,69823878775441777262977166),(1623,1094495120403906699),(1624,435805674616520401644369838214),(1625,9150512881256066572303),(1626,571997215223571449766892273814),(1627,104576031414278396255363101),(1628,5111746641952664380945539902341167),(1629,770200758566076550),(1630,684626314707599393),(1631,83569393745953),(1632,37783211944481459865616416),(1633,138553901154425),(1634,56825306493165181198278795),(1635,55616380669045303061651592),(1636,1058460275534078091),(1637,936862535571259531),(1638,56825306493165181198278796),(1639,1139531116342124698),(1641,1139543212648317117),(1642,133605830647955),(1643,684626314707607585),(1644,47153494035810483368894497),(1645,76171292771278136769462476),(1646,1026940026213728456),(1647,11585361481450796834863),(1648,5050921702712394336472547949453512),(1649,623997044361407779714067169424),(1651,16175112400),(1652,1049465170840576134),(1653,129758144315435),(1654,8671010164919097753807),(1655,8892371093803142553798),(1656,70730683838633239379574991),(1657,623994323983012583488149176352),(1658,1134942844319383581),(1659,702645114417717281),(1660,123709555343393),(1661,856730678146176996341057290266),(1662,932333094131908747),(1663,1094492921112461491),(1664,1094492921112535219),(1665,309519165923766788923356061713),(1666,601708682971479263127449272524),(1667,616564265231213465769741877280),(1668,9187577560622266253464),(1669,16711983256),(1670,9298280541963685781730),(1671,616567590700005037278085365960),(1672,8412728726288392781981),(1673,8929278100996250787974),(1674,972895731106586825),(1675,1661864000654606384),(1676,356564514415498566135972282400),(1677,309519165923766788923356307504),(1678,601709891454559002289946296466),(1680,1058470171273437386),(1681,118761685377159),(1682,1884224),(1685,337594338527394347242294023927839152537647),(1686,16644915306),(1687,37782879758955350617096239),(1689,106394770293975009414742033),(1690,1008919575892967457),(1691,981863890114265121),(1693,343043510258135009816670371979566976032800),(1694,66801158389023427873325089),(1695,41875550224953675014725739844515397691),(1697,309517351981630540618521722909),(1698,126454038536225),(1699,1053925882802741281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2398284,get4 s2398284 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2398284 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeec12f80d117cd 0x16cc12b85550b4a 0x97e30d869f053e 0x20ac41c826b1441) (w 0x5542c3857d0dd6 0x1ccc405877b182a 0x7fc10c821704be 0x119c219864b06c6)) (q (w 0xa1400185ed0166 0x175212fc3f10286 0x1dc41b1864b83fe 0x1fd43fd8d370396) (w 0x2cc1f8814304be 0x329423b425f8006 0x1a821f8c35d00c6 0x123c5d646af8ac6))) (q (q (w 0x2e142b186af0b4a 0x56c1b18219042e 0x1f4635c88f108ce 0x1ea4001843307e2) (w 0xfc63d387af0602 0x18f4549864d152d 0x18c0a98abf0dba 0x1ea418083f10fa2)) (q (w 0xc12f87a70f5e 0x97e2f680b30866 0x335c37281510d85 0x17b64f78d1c87e3) (w 0x1dd43b8817f0ee5 0x71c0ff864b0ed6 0xce419684ef0a6e 0x17b41df84630666)))) (q (q (q (w 0x19a4292853d0006 0x35120bfc25f0166 0x1694339877304d6 0x15140e381990c96) (w 0x13bc29b853309aa 0xce41968ad709d2 0xefc23182bb0666 0x19a429280030bda)) (q (w 0x5fe0bf825f0166 0x118c19c8ad70c29 0x19a43b485ed077e 0x5fe12f817f0166) (w 0x2fa436882071971 0x18562c3883284bf 0x85c3a286af1909 0x1e0c30a83630432))) (q (q (w 0x204c233825f02b6 0x5fc00187b70166 0xce456b861486c7 0x1e0c2f683bf08c6) (w 0x2cc0bf866906c6 0x2fa469986d08167 0xce466d417f9026 0x13ea1b1cad7091a)) (q (w 0x13ee30d861d10ba 0x1ac22f6c257143d 0x122451646158666 0x148451d86be8c97) (w 0xccc19c84d48ce7 0xcb40cc861489ab 0x1afe2c387708d63 0x1d163d182851931))))) (q (q (q (q (w 0x2d423e8c90f1581 0x243c1ee845708b6 0x296450c8393141e 0xa14696830109ea) (w 0x234421988f1107e 0x207663e88310166 0xf7447c82c10cd5 0x29644b383930d3e)) (q (w 0x23cc41f8d2d06b6 0x23c446882850866 0x24642c9807690a3 0x20043fd82e10d4a) (w 0x1fd43e687fd04e6 0x2cc219881d10a2 0xe4c17f85dc903b 0x207413188308bbb))) (q (q (w 0x299427985dc90a3 0x20c42198ad70fa2 0x2074428845708b6 0xa1447845dd8166) (w 0xd8c41845dd8bba 0x177663e881d0bba 0x116c61c8bc50b41 0x2adc111481d88ae)) (q (w 0x298a428ca2302ba 0x324c3eb48a78a8a 0x320c6a148cb8fb2 0x2f22470c8350e1a) (w 0xa7c58882570286 0x13ec46588e10412 0x1ccc34f48cb850a 0x1c2c386892992ce)))) (q (q (q (w 0xa14465810113e2 0x10cc5d182631a7e 0x265e2a284b29197 0xa343e884c9059a) (w 0x115c506c45b103a 0x30e405980031196 0x8cc35248cb8bba 0x12e427a85b31016)) (q (w 0x16942d48a4b0aaa 0x8ce104829f04ae 0x8244fe82571495 0x285e61587d90f46) (w 0x1c5c1f184ad0a99 0x95c5858c8f01a2 0x16cc2aa85a50b42 0x20d4399861b0d3e))) (q (q (w 0x287e00189ef101a 0x202c2d9835b1505 0x188439988dd1232 0x824119861b0c3a) (w 0x1eba119c003143e 0x285c11987b11252 0xb8c24b42338006 0x11cc2938205142f)) (q (w 0xd6c32b868712e2 0x1ebc3d484f508f6 0xa2439087a30f62 0xc1198285050e) (w 0x285a102c4a50b16 0x25c42398077035a 0x11ec1ad86570d0e 0x1ec43d787a909ea)))))) (q (q (q (q (q (w 0xa1c14487210f46 0xb044fd41ad850a 0x246433584dd00ee 0x1a7c35288f90cea) (w 0xc044b384f506b6 0x232c1b182048467 0x8162ee80b30866 0xa1e3ea85870ed9)) (q (w 0x3244679825d124d 0x50c0b081630aaa 0x2e8c5f58b9f134e 0x1dea144cc390866) (w 0xc0423dc82b0b0e 0x16cc34f88ad083a 0xe4c14488510aaa 0x10cc2478739164a))) (q (q (w 0x30e44f782870166 0x229a144c2050bba 0x2e8c51b89a7041a 0x177461c82050166) (w 0xbfc45346a58512 0x1a7c1c988ad083a 0x155417485b307ba 0xa340ae8851090e)) (q (w 0x2cc21982890d4a 0xa2610285dd1872 0xa24352c2851a49 0x29438b4289840a) (w 0xf845e985530e43 0xc04531847a9057 0x16cc34f88ad083a 0xe4c21985550a8a)))) (q (q (q (w 0xaec2ee80b3134e 0x27dc1df8463065a 0x8141448669050e 0x269a102c2050d4a) (w 0x12b42a542899872 0x161c3be46a58b42 0x161c35a482d905a 0x229e104800290a3)) (q (w 0xf72465c1431622 0x269e1df83cb0d4a 0x9cc35486251195 0x1ff42198263173e) (w 0x2cc4d38a0d0f4e 0x9ce10287f70bba 0xd6c3fd88a70b95 0x10cc13987f506c6))) (q (q (w 0xa1405987fd0f9a 0x1fe2139c2050f4e 0x81413985dd8d7e 0x31246508002840b) (w 0x30bc483883b0602 0x1f7c401843304c6 0x13244cb4273840a 0x1f441668c85103a)) (q (w 0x9cc22b845b051a 0xa139c2051052 0x97e409815b04be 0x5540a080d10de5) (w 0x195c0bf8ba900ca 0x22dc084825f140a 0x20ec18089ef0ba6 0x9cc233881306c6))))) (q (q (q (q (w 0x1edc40187df0866 0x2ce05982051082 0x5fe41985870f05 0x34ea059c2050166) (w 0x40427d42059a7a 0x7fc1428a0f1106 0x10cc30888f10776 0x13ec27a89f284bf)) (q (w 0x8241dd829f13fa 0x97c5f588e1050a 0xff423e84330006 0x11bc131820507f6) (w 0x2cc1fd8c7d0166 0x243c1ea84ae840b 0x814603849d093e 0xfec41842058166))) (q (q (w 0x2092102c2050166 0x16443c0425f8e0e 0x1a7c2ea88830bde 0xa1439981cb0c36) (w 0xc47988f11a5a 0x7fc46883630866 0x81423183330c22 0x346a139c0b3078a)) (q (w 0x23c4696835b0412 0x9cc001883f11e6 0x8141b1843311a2 0x554561427398fa) (w 0x1f3c3d186df0e8a 0x2034494880a88fb 0x1ccc6468c8e89f7 0x1d8a2c8c53d04ce)))) (q (q (q (w 0xd6c3d7820902aa 0x13ec2c888350dd6 0x1fd20d6c1ad09f7 0x6b400142e185c2) (w 0x100c290847d05c2 0x12941b182730b16 0xccc15d83e70866 0x81405983c508c6)) (q (w 0x9ce14287ac835b 0x20c215dc1cf09dd 0x176c66f42e1835a 0x155433080030a9a) (w 0xa140aa8ac508ea 0x1e8c36f87d708fb 0x176418145918f9e 0x15341c9821f083a))) (q (q (w 0x1a7c2d985550a96 0x202c14283010e66 0x351423a45d98f52 0x5a35fc7330cae) (w 0x81c29d86c902b6 0x1bac0aa873703fe 0x176429282850d7e 0x16440018d25091e)) (q (w 0x17640014017891e 0xa1427d80028bb3 0x100c2c583e70866 0x1ebc6a2826689f7) (w 0x14f400b85d909f6 0xcec19c833308ce 0x16442c583c508c6 0xb8420181ad091e))))))) (q (q (q (q (q (q (w 0x10cc05983e7040a 0x1fd423e87fa802f 0x10cc00b86e30f4e 0xb84201820507ce) (w 0x5e0d6848f0166 0x99e40485870ee5 0x33ac13a82510131 0x2c2c2da81ab03ba)) (q (w 0x126c31285db11ba 0x23bc56286610cb2 0x10cc6a2828508ea 0x99c692840307ce) (w 0x6b417080170a7a 0x8142318339065a 0xee200bc0b3078a 0x177c33741ad89ea))) (q (q (w 0xb8618089d6840b 0x22b467d82631985 0x9a40a382a10c36 0x30bc3898433120e) (w 0x301c42386f30f6e 0x20a405983fb07fa 0x5c642433b802e 0x152c2cd853a88fb)) (q (w 0x1484132848f03fe 0x10741c988290a4a 0x200c3ef883b0602 0x55423a8657115a) (w 0x10cc1f384030de6 0x37c1da82aa84cb 0x1e0c064864904ba 0xb0400a83e50ba2)))) (q (q (q (w 0x99442089d5109a 0x414081841d0726 0xf4c41d8cfb0602 0x1f7c3e487430a7a) (w 0x23e433085e91006 0x55423a8657115a 0x10cc1f384030de6 0x9941b1817e84cb)) (q (w 0x204c42787b708fa 0xce419280171052 0x2cc1e2833b08c6 0x9a40e58940802f) (w 0x1b7c3eb8283028e 0x1e8c3ee89f10dfe 0xf8c16688be8167 0x996243813719ce))) (q (q (w 0x20c2155c9ef1649 0x11544d8801704ca 0x99600b845d118a 0x34b219dc0b30005) (w 0xc61d8c7d1a56 0x20c43e88393076b 0xcea23ec1630676 0xba41ee8393076a)) (q (w 0x231423e84871722 0x311c17484908677 0x116421982650676 0x117446288bf08aa) (w 0xb346774265802e 0xed61c08a0a8677 0x319a069c2cf01a5 0x9e41c986130ca2))))) (q (q (q (q (w 0x2cc14181cb1526 0x1e8c4f886ff0fae 0x34b2059c7cf0f9a 0x22b463e8a0f196e) (w 0x23c43af8a0e88fb 0x283a24dc47d0c36 0x13ee47988f1029e 0x10cc30a81ff0936)) (q (w 0x1c141aa8c268937 0xa0c29c87110da6 0xeec15282a103fe 0x2a4c25688f109f6) (w 0x11941df873907ba 0x11f430d86570936 0xc05988310866 0xa940ff8bf08937))) (q (q (w 0x194c5538625057e 0xc0433c841d0912 0x23c41dd8d2d0396 0x127c471453b98fa) (w 0x1e9a0c6c49d031a 0x34b41f881cb0cf2 0x124424483830a76 0x2a541668aa70676)) (q (w 0x1f441c988d1031a 0x117c23080030866 0xcee00b82650936 0x20c21c1cd471015) (w 0x2cc001433b8676 0x34b445788f28167 0x312224dc83f141e 0x72c24fc1010506)))) (q (q (q (w 0x14ee4058705183a 0x13ec63e849b0165 0x2ea2059c33b04ca 0x34b447983010562) (w 0x1bc2158c433107e 0xf8c068875d0afa 0x18fc239884d0582 0x1074502864f0cae)) (q (w 0x23cc1ad830102aa 0xac441f88f11a5a 0x117c3e883930866 0x99463e88d108c2) (w 0x20c400b80b30676 0x2ec06680f08167 0x19145a282be819b 0x12342e984a10672))) (q (q (w 0x2cc00b883115ae 0xce432284648167 0x2cd2132cad7091a 0x99441842b18566) (w 0x126e4ac80028677 0x16463d3814f0e05 0x34222dac209053d 0x2d7424785fd01ce)) (q (w 0x30e445f84c905e6 0x9ba073c55f0b42 0x2d541f1824501a2 0x1c5c47a8c87095a) (w 0x157c4e285a111d2 0x1c5c2a645d193de 0x27bc2e8848f0bb3 0x2cc07388e90abe)))))) (q (q (q (q (q (w 0xe9438b40e7802e 0x132424784450a9a 0x30e447480e7152a 0x5c059855f0b42) (w 0x2d7409b85fc81cf 0x30e445f85d185e6 0xa622efc55f0b42 0x2d541068245123a)) (q (w 0x30e42af85df0562 0x2a022efc3bf11d2 0x17a63d4880d17f6 0x17a4416823b050d) (w 0xfc465e87a88477 0x15461d823b0bd3 0xa541238109024a 0x4dc5bc826f02f6))) (q (q (w 0x95c24880d70006 0xbb45ae83a50b92 0x11742308a95099a 0x39c2e484450bbe) (w 0x271461c88e90866 0x2cc2af85a10972 0xfe445f40b3802e 0x8ee46d86fe81cf)) (q (w 0x1e8a29dc53b0f51 0x11f432b45df8fd2 0x14ec27d88d108ea 0x39c00183e70866) (w 0x11f600b80b3118a 0xac6158826509a9 0xac423ec47d18f9 0xf1446280e708ca)))) (q (q (q (w 0x23ca158c0170166 0xc9c25a44d588ba 0xbdc1758aa703fe 0x6344278a950c22) (w 0x34b446881cb0602 0x2cc00b80031062 0x5c44db42f78562 0x13ee33a860a864f)) (q (w 0x118419382f718f9 0xac605980170562 0x236a17bc8c501cd 0x1ebc38588350412) (w 0xbdc19d847c864f 0x135417bc0b3002e 0x5bc271433b802e 0x40c2fc85cd032a))) (q (q (w 0xa9c00a8635020a 0x19d442682c7176a 0x11cc32b88f9115a 0x1294180835b13aa) (w 0x20c469688d1107e 0x10cc1e9841905be 0x561e283e70a7a 0x128c4878cff0a99)) (q (w 0x5442c8193093a 0x118422e82b10166 0x5619d801705ee 0xf1420c8bbb1061) (w 0x128456b825e8207 0x2cc00a810310b2 0x5c17b846108ba 0x1b8c134849a802b))))) (q (q (q (q (w 0x1fd43fe8859167a 0x1fdc3e688010f4e 0xbdc22e8461002a 0x2cc00b84330562) (w 0x40e1dd82a4802b 0x40462481cb0005 0xfec4058705183a 0x23d4680854a820b)) (q (w 0x2d542b4848f04bf 0xce419980170abe 0x541fd83c508ca 0x27c413c42698166) (w 0x198432b85db0e66 0xd6c64742b18396 0xb7e23a84730bbe 0xb7c00182b1064d))) (q (q (w 0x41420183e704d2 0x157c1e28b5504fa 0x5c059801507f6 0x40452841058866) (w 0x18945ba8a9e84d3 0x524158c4750cc2 0x1fd421983e70e06 0x157c1e28b5504fa)) (q (w 0x100c37183fb002e 0xbde3d380b3002a 0xf9c21982b10f4d 0x157c1e28b5504fa) (w 0x1b8c3818149002e 0xfec08287f50806 0x194a082c0b3002a 0x9f420e87ab189a)))) (q (q (q (w 0x23941c982570602 0x243c48a881b0dce 0x2a5440387f70fa6 0xfec00b8433020a) (w 0x2cc00a83ff0806 0x153c5e58612820b 0x308c0e3823f04f2 0x224c26784ef123a)) (q (w 0xac6080827d0abe 0xd6416184bd05cd 0xa8459b80db0c66 0x2dc158880d0546) (w 0x186c2f58119016a 0x1ea4080814714a2 0x1f3c37287051012 0xf9c40287bd0e5a))) (q (q (w 0x9f4201855f07f6 0x404342869a816b 0x5040a188ef0dfa 0x86c0e780650096) (w 0x8fc2a783930cca 0x24740ff8c09038e 0x180c26784e909de 0x9f42af83e71126)) (q (w 0x8240aa88ee816f 0x9a436986fd0e1a 0x2dc16f86570006 0x100c2af83e7016a) (w 0xce419682f704fa 0x2d5423283250666 0x414132855f078a 0x541fd8433002e)))))))) (q (q (q (q (q (q (q (w 0x5c454a40b58166 0xffc08280b508c2 0x5600b80b3002a 0xefc50040179916) (w 0x2d600a893e8167 0x2de2aa85d90b49 0x1074456869f0b66 0x1bec3c283010522)) (q (w 0x1e343c487970f3e 0xe4c24780150866 0x26c42908a37074a 0x2e8c1fd8c391a1e) (w 0x340a06dc01708ce 0x1e143cc86b706be 0x1e243cb879f0df6 0x36c00a843302c6))) (q (q (w 0x22ac61a410588ce 0x30e44d38ce08233 0x4145cf417187f6 0xfec5d180db02e2) (w 0x138406dc467002e 0x416233801707f6 0xce4082862d0511 0x28dc059820d08d6)) (q (w 0xfec61c80db04c6 0x2ce5d18467002e 0x19ca06dc189098d 0x2b9c14641059872) (w 0x1484427810482e3 0x543c98171002e 0x161c3b341058166 0x98e00a81718f2a)))) (q (q (q (w 0x12fc0b94105820a 0x255434f82e10b5e 0xa3c32788ad1232 0x13d41808a59083a) (w 0x116c60387d082e7 0x156c03b426588ae 0x19d445186870d3e 0x1de1ad84f50cf6)) (q (w 0x1e3c03b864b05c1 0x1e740b9839304ca 0x1e5c3cf87850f32 0x129421987930f12) (w 0x1de08280b3002a 0xa3426482cd0965 0x20743e88c390a8a 0x5ce22b845b07f6))) (q (q (w 0x1a1c5d4829d12e1 0xd6c33d86751146 0x1f5c61584de84cb 0x2b1c355428f8fbe) (w 0x1f643b686df02aa 0x281214ec7cf0f46 0x24043438cbf0806 0x8241ad84f512e2)) (q (w 0x1e643c780030602 0x1e243cb879f0f0a 0x46608c89668563 0x10cc03b81730561) (w 0x1de08280b3002a 0x1e32161c8a31751 0x2d403bc01500ee 0x1a7c05b85ae816b))))) (q (q (q (q (w 0xe4c1d2841d115a 0x10cc1fd828d1056 0x2dc21982b0816f 0x1e7c3cc830109ea) (w 0x123c3c987890f2e 0x1dc08280b3002a 0x1de00a878d016a 0x5c059817304c5)) (q (w 0x1dc1b18262802f 0x9744ac4017802e 0x17442d0407782aa 0x39c45f8c8b0abe) (w 0x2ce00a80170f26 0x313205ac5870f29 0x1b6c330827d04ba 0xf14201847516aa))) (q (q (w 0x1bec0a7843307ce 0x126c3cc40b78f1e 0x2dc47486a104ae 0x1d9c21986fb029e) (w 0x2de2af87850f1e 0x118454a8afd0421 0x322c2af80b5016e 0x1d9c3c48793002e)) (q (w 0x49200ac0150166 0x58c243401781c6 0x187a05ac3810167 0x177c3e740b78bce) (w 0x1c340a7880c81cf 0x5ce6048c9c820b 0x210a108c4cf0a65 0x1e02131c57d0b06)))) (q (q (q (w 0x98c3bf82b18aee 0xa346038aa485bf 0xb9e4ff85be85c3 0x14da17bc8cd13e9) (w 0x153a193c50b0332 0x15841df85a5134a 0x1c2414587948677 0xde42978a3886b3)) (q (w 0x67c58a8b4c86c7 0x2084183831315fa 0x35c4c543d385a2 0x1304131800507a6) (w 0x67c59d43d3905e 0x98c4108afd0612 0xf4c41784c105a2 0x1bdc18b8d1288b7))) (q (q (w 0x130441783d308b6 0x116e69186f687a7 0x82c54c8a5303f5 0x21e433088d50ec2) (w 0xdac41e86cd02a6 0x2bf44078a6b0dde 0xf9c1fd83f50806 0xd5416882631042)) (q (w 0xf4c4b98061117a 0x116a233c4c1105e 0xf4c4b9846700de 0x203a1e9c82f0982) (w 0x116e1aa835b090e 0x81c1a3878b0c85 0x307c40782c106ba 0x57c0b083e30d9a)))))) (q (q (q (q (q (w 0x100c1e987db01a2 0x50c3d982630982 0x2c443cd44678ec2 0x10dc171803888d7) (w 0x11dc23c84fd087a 0x228c4b8852d0a56 0x188431188f91232 0x1f1440f846b0c36)) (q (w 0x3441f182c10f66 0xd6c26082630806 0x1ecc45383d30fb6 0x120c1df8cb488d7) (w 0x2884124857288fb 0x11ac41e849b8d42 0x344549847d101e 0x1304201882f1042))) (q (q (w 0x11ae2d6846704c6 0x22fc259c44715c9 0x12f64108483090e 0x208415982cd0921) (w 0x20f225fc4c1105e 0x1ca42b480971752 0xafc3cd83330672 0x207c5498393077e)) (q (w 0xf4c3ed882f0e76 0x119c25e880f0f66 0x10cc26082630806 0x2a54387886d0ffe) (w 0x20842358845097e 0x14642a485c4812f 0x15b42b58c77057e 0x20bc13188210d42)))) (q (q (q (w 0xe8c317842e897f 0x10e442687ff05fe 0x1e6c30d8bdb11f2 0xa5c1048c350e1e) (w 0xd6c2e2876104fa 0x131c28c8afa898f 0xb0416684bf107a 0x174c0688a9307c6)) (q (w 0x203c04b875118ee 0x11ac42288fd097a 0xf4c3ed882f1042 0x1ecc13184c10806) (w 0x2e0c53a409788ce 0x31dc25f8b19052e 0xf8c1668751152a 0x203c0a7870f11fa))) (q (q (w 0x119c0688a9308fa 0x98c260882f0806 0x25e3d980971042 0x95c25c8a7f053d) (w 0xa7e10485a50b42 0x15cc135824f01e5 0xa1441e835b053e 0x1e6c04b88450936)) (q (w 0x2a4c23e880f0ec2 0x1f6c417882101a2 0x98c260840307a6 0xb8204bc4670f66) (w 0x2c32170c8210892 0x696137862b034a 0x10ba233c24904dd 0x18d408582c705fe))))) (q (q (q (q (w 0x10dc2f8870f0ffe 0xfbc2198441087e 0x198423c8ba907da 0x16242c387c5103e) (w 0x1f6c1ad80970dde 0x1aac00142c787a6 0x18943d980970dde 0x6942d442c7858e)) (q (w 0xf9c1f683ef1766 0x221c23c84f30652 0x10cc48c88a30972 0x1dc31086231502) (w 0x1ecc12e86ab0412 0x161c3e2881f0ec2 0xd6c04b86ef0afa 0x211413183d30fb6))) (q (q (w 0x18c0014077858e 0x20da0d2c3d30fb6 0xd0c33582ff14c6 0x1ffc1ee82c1095a) (w 0x2e44580899b077e 0x12f422d84870906 0x6943668163016a 0x208403b880f07f6)) (q (w 0xf4c3ed882f04c6 0x1d8203bc5250982 0x18940d2c7b30d56 0x25c37780770c86) (w 0xc040e5864080ef 0x203c1fd80b2858f 0x1f6c1aa8c0d06b6 0x7ec52a83468167)))) (q (q (q (w 0x82442d88f91502 0x1ecc3b0861b04ba 0x1f6c4178077034a 0xf4c05980970dde) (w 0x120a03bc2630982 0x203c38783fb05c2 0x1ecc0a18155028e 0x1bbc417826300ee)) (q (w 0x1a4a03bc4c1012e 0xe5c4348afd061a 0x42c216842f0936 0x10dc22087ff0e1e) (w 0x20844228a3f0866 0x2ca415240b38986 0x224c1f381ff06aa 0x2a120d2cb1b1732))) (q (q (w 0x28cc0d98afd0a26 0x20840d2819f0962 0x554059825d0986 0x1ecc3cd80970dde) (w 0x13044178077107a 0xf9c23c41a584c6 0x188c13788a31442 0xd5427c82a50ada)) (q (w 0x141c5cc889303fe 0x2cc0d28511033e 0x1ecc3cd825d02aa 0x25c37784c11042) (w 0x98c03b883d0986 0x6ec5ca40b3905e 0x696124856b04de 0x69424d8b03119d))))))) (q (q (q (q (q (q (w 0x203c1fd86a11442 0x1dc41e84c30166 0x98c260882f012e 0xde463840779042) (w 0x11dc194852a812f 0x2ce1b086570d0e 0x16a42d284cd13a5 0xd5c21a8476834b)) (q (w 0xb861b2807a84c7 0x2de43a80b701bd 0x1a8206fc51515d1 0x7ac4ed43298ad6) (w 0x165c2ca43618ad2 0x116e0d78496886b 0x4ba03bc0770efd 0xcd42774087810e))) (q (q (w 0x154084812688d7 0x125e0c584d688fb 0xd1a25ec25d0541 0xd6c25fc47911f6) (w 0xbc417589c08983 0x135631d8344898f 0x7b60f481ed0129 0x137e2618a7d0d41)) (q (w 0x2d9a270c32d0639 0x2a4c13744fd860e 0xafc2b48a028a33 0x29c229dcbe11292) (w 0x15ce2d4855b899e 0x9822cac2430455 0x13c19f42618776 0x2e4424240418082)))) (q (q (q (w 0x5a424143bb82c6 0x2d40c0459788ba 0x2c4c60845cd82c6 0x174617982e9096a) (w 0x29822ecc0730281 0x11142d045df88ba 0x22a40c045e78d42 0x13bc0cc81ce8303)) (q (w 0x15a425189b08bd7 0x28cc58d819e8be3 0x17c22fcc4cf11fe 0x11da2f8c6a10652) (w 0x248c31188a31786 0x1af43e78d350e9e 0x89c2a485f106aa 0x1e8c60c851506c2))) (q (q (w 0x1a842b685f90652 0x1cc22f8ca2104ae 0x34004851314de 0xd842b48c09001e) (w 0x128c2b685f11292 0x17c635083290bf2 0x15b43f2857f1851 0x16a42d085150ab6)) (q (w 0x1f922adc8ff0a66 0x1a6461488f50afe 0x339c28a86039812 0x180a30fc55b099e) (w 0x180e2ad84cf19ce 0x180c06f8ba1105d 0xcb450a40df8c3e 0x187e43685c28c07))))) (q (q (q (q (w 0xcec54a88bf16a9 0x91430f882f18d6 0x37c2b687510b4a 0x339c2ad84cd099e) (w 0x128c12c40df8be2 0x55c0ff88b484b3 0x1b145f8843304fa 0x1eac466880711ca)) (q (w 0x133c5d385aa8677 0x27642c38c288947 0x156c12285a48ab7 0x156e2de85bb0946) (w 0x8922d5c269125d 0x9bc4a483bf1526 0x63c2de84a311d2 0xd5419d85bb0ab6))) (q (q (w 0x128e417837706e6 0x156e12c89ff0b81 0x156a2dec5070b81 0xdcc19d836f0946) (w 0xb9a19dc35506ee 0x17c406f833b04b2 0x13a41958a3881bf 0x1ac40f285c484b3)) (q (w 0xa1a173c51512a6 0x14aa06fc5f101be 0x10ec527433b842a 0x156e18984308947) (w 0x101e4ef828d080d 0x9c22e0c43708e9 0x30da2cfc59f0492 0x2ec09345f18102)))) (q (q (q (w 0x1fac2c4877a8c5b 0x18ce1228bf88c5f 0x2354152825303ed 0x63c10e46358c4a) (w 0x119c2d4463f8316 0x102447444678b42 0xb941db81e08c83 0x14ac23b80790362)) (q (w 0x2cc17084690c0e 0x181445185e106ca 0x82c0fd885b0d0e 0x6c620683b48167) (w 0x11e20f0c16b117e 0x15b428f42e186b6 0x59c20343b5831e 0x101e1f3847482cf))) (q (q (w 0x2d5a206cc590ed1 0x147e0fd81fd179a 0x7622b6c37f1335 0x17861a7835105d6) (w 0x3122076c40b01d9 0x10ec3854605850a 0xdd451546079076 0x192e10481f68c93)) (q (w 0x1da335c9b701bd 0x142429d466f8afe 0x175e2eb88868a77 0xc1226ac4d50a55) (w 0x28c2fb43058656 0x175e2eb8c348bef 0xe1a339c165175d 0x5744da4387872a)))))) (q (q (q (q (q (w 0x3cc17c897c8cf3 0x22c043468581de 0x22e4378968810f 0x1af6217893d0861) (w 0x17ba308c84f0c21 0x25c235fc2a31156 0x5a428046c58412 0x11aa280c28d1492)) (q (w 0x554602446b8656 0x1bbe1e083ac8d9b 0x1c0e42082090f6d 0x1e8c3e682090d7d) (w 0x1afe3ec87df0f9e 0x1a363468bfb1019 0x2d344b98317033d 0x1bcc104819c8e0f))) (q (q (w 0x32c20cec6ed0dd6 0x1c1202bc00500ae 0x202c40987cf0aba 0x157648d878f0fea) (w 0x1eba387cc3918bd 0x149c381820909ea 0x26c420a45278a5a 0x28844ed83c7122e)) (q (w 0xd4220acbf11592 0x187a381c3530656 0x252a30fc2b50ad6 0x79a38bc2b5072e) (w 0x182c41a41e78942 0xf4e2c183d28943 0x152a394c2b9160d 0xdb4076472d8abe)))) (q (q (q (w 0x1cce15c89bc81db 0x187a23ec15b08f9 0x2414187461f857a 0x1cde4828ca2861f) (w 0x34a39dc43b1a85 0x2fc430840d38566 0x15e0c480568c23 0x2c0238bc2bd0e2d)) (q (w 0xad467047459872 0x5be0b781cc8e9f 0x22a056c0ad07c1 0x56c62b408b856a) (w 0xe1e15a8386839b 0x34a255c35f0955 0xaf43a740d3856e 0x2b605280ac857b))) (q (q (w 0xd8a045c2b70115 0xae41c342b786e6 0xe1e03184aa86c7 0xa119c4370465) (w 0x104435044ab90ea 0x2e823a7c55f13f2 0x5ea3a8c5c30672 0x30b41f2811105ae)) (q (w 0x1d923afc3a1195e 0x170a3b0c5d305ae 0x32ac58a4765802a 0x2d345b082d1000a) (w 0x15141ee477f96a6 0x107407c8c4a8f17 0x18c36547938846 0x18e627a86388d97))))) (q (q (q (q (w 0x1e3a3cac7210a9d 0x1584352479b997e 0x14dc63a85328d4b 0x1eae5bd850904b2) (w 0x36a3d9cbfd0251 0x1b0206dc1a30366 0x1adc35c86d10ec6 0x1b0642886c68d6f)) (q (w 0x2b61d280ad0aa5 0xc8a3e2cc41039d 0x25741dc47d18092 0x7bc34c47db8606) (w 0x1f9647a8c6b0b1a 0x275a3f4c7ab14d1 0x10dc180823304ca 0x31f464288d11a5a))) (q (q (w 0x1632132c8f1107e 0x23ca3f5cc6b03de 0x594066426584ca 0x20c42468264819b) (w 0x33d437d42658912 0x159c5dc47f7920e 0x1e7414285ee8ff3 0x17be3da8801108e)) (q (w 0x14b4294835b192d 0x13a40f384f08a53 0x44c08888b883cf 0x3b4272848089d3) (w 0xdcc39484df14fa 0x7fc30844df8986 0xf14427869489cb 0x114c462886c89e3)))) (q (q (q (w 0x1ea40a586c28d2b 0x1e8a0a6c14d0e0a 0x43a361c7b106b6 0x2a4099410f8632) (w 0xf2c2d3854f09a6 0x123415f86bd073a 0xc4c531849d15da 0x25bc65d83e08267)) (q (w 0x13bc50a8af10742 0x4cc19c83331406 0x4ce1898a63091a 0x2b5235ec7f70f09) (w 0x28cc0f3472983fe 0x142410847ff891a 0x20062b186628423 0x2c8c051817b0aa5))) (q (q (w 0x284c18c83e1085a 0x3c2402cc430742 0x79a407c02b02be 0x2a444c41e79002) (w 0x33742a740a98156 0x1cc2055c5670486 0x24604800f0e7a 0x26055800d0d32)) (q (w 0x2ae33086251869 0x1a661868afd1061 0x87c596848f100a 0x310c21680f904ee) (w 0x1c52398c3a1102e 0x2940bc883115fa 0x25bc61685e50632 0x123c10f827701f2))))))))) (q (q (q (q (q (q (q (q (w 0x16cc2aa854b0a9e 0x205c1d087310866 0x341a398c8dd1162 0x75c0b7481d850a) (w 0xee13b82750076 0xb244a48ccb1301 0xafc28985c483af 0xe04280481f952a)) (q (w 0xe141b143818446 0x29245ea89891722 0x165c4da898686c7 0xdd45ea450188ba) (w 0x2c0a410c3631492 0x14b2415c4c309e2 0xb1625d82c50c76 0x12ee179853109a5))) (q (q (w 0x18ee07a824701e1 0x257a007c1bb001d 0x132445f482f8a2a 0x20f62af89c4906f) (w 0x49a421cb710dc5 0x20f40b94845813e 0x21e668b852a90a3 0x14aa19dc35f0675)) (q (w 0xf9c2e048838412 0xd4402486f69153 0x2322455c867117a 0xd441a789ab0592) (w 0x22d61a080df19da 0x2caa462c96f0029 0x56c36748c9800e 0x14f458248cb8e22)))) (q (q (q (w 0x179457e85e6919b 0x2a1419a89da919f 0x14ee15c853a91c3 0x1d2c2a786f50b49) (w 0x252450d8561073a 0x6a237ac31306de 0x9140b945938b26 0x31ac474883d1872)) (q (w 0x24162468cd491df 0x24a61cc83f707c1 0xb345dd8b1515a5 0x28c4619492f891a) (w 0x1d9249ec3990e7a 0xf74677854506de 0xacc1668aa71a0a 0x117c2ff4765903e))) (q (q (w 0x13ee27d861a88bf 0x55427982a50006 0x2044299848903fe 0x2a9c48b82f11072) (w 0x1d9455683f9098a 0x1c44423845f103e 0x9f44128283050a 0x22f400a445f8f6a)) (q (w 0x144c2e2844f065a 0x14ce3408014865b 0x170c29983a112f5 0x12d44898c090ace) (w 0xb342628aa7105e 0x2f6419682bf136e 0x2ae43d5432d91ca 0x19f22b3cd0d0a67))))) (q (q (q (q (w 0x1f7c0aa8c010c6a 0x1bcc65087831076 0x314c2d245ff9006 0x1b940a786dc8f57) (w 0x51c38248118da6 0x1d2c26382be8e0b 0x20be4298278898f 0x1ca423c28d1319)) (q (w 0xe84545485396c2 0x6c60d8899a91cb 0x29a2477c7eb11dd 0x144248bc507151e) (w 0x6ce5b58a850366 0x190447489930e01 0x6ec61446418abe 0x2e54495850b0e03))) (q (q (w 0xad44d882b301fa 0x16842b185a9102e 0x23a62058b05099a 0x24fe52d8bbb057d) (w 0x10a22dec5bd1125 0xe841c48b1d0666 0xc0462443899862 0x1a406781409283)) (q (w 0x31c125812a9297 0x25c24acc00b00aa 0x3c24aec7b11876 0x157c3a8495f877a) (w 0x7b60f6829a8ea3 0x180a4b4c3091221 0xf3c15f46038666 0x24d21e7cc110b4a)))) (q (q (q (w 0x7fc0f94935803a 0x257a0f9c2a50542 0x247415d495f8786 0x25f61048a9892f7) (w 0x261e18b8af109dd 0x262e05380a30ab5 0x6941e0830b14d5 0x121a48ac91507ba)) (q (w 0x1424c6cc39135e 0x25d4185805915e2 0x354323406780ce 0x444598499781ae) (w 0x153a3afcc2d0ebe 0x20fa249c93b0926 0xdc15086ab08be 0x20c42c180770b12))) (q (q (w 0x1b3a4d2c57d0f6a 0x544479871106c6 0x18944d28155028e 0x1ed413084e30cfa) (w 0x1e7409b80031286 0xc5441c8b310912 0x44c21882ff0632 0x34406a89970de2)) (q (w 0x162401b83a10ebe 0x2094418858300ee 0x208436743638afa 0x51c0a888f30e22) (w 0x20942c4803702aa 0x120a218c1430afa 0xdc4738ca7002a 0x265e2c180770b12)))))) (q (q (q (q (q (w 0x269e08480650281 0x27bc05d8b7310b1 0x269c412894b0c8e 0x15144e649af81a2) (w 0x96c432821d04ca 0x17c0d0808d011e 0x34c42c83e50052 0x191c2e982d70056)) (q (w 0x544d7813d020e 0x1b3c4d38929104a 0x23cc0a7871102ae 0x3444188363132e) (w 0x15f43da84310de2 0x1dc2c480370286 0x1b444a42658b06 0x55c367826510cb))) (q (q (w 0x1bc4068899711e6 0x162401b81430862 0x1ed41b188251062 0x15542f742658afa) (w 0x20fc13488dd1206 0x7fc10486570cb2 0x10e414188db08ea 0x27bc50783e710b2)) (q (w 0x19409e8647135e 0xc3ce8c7d00d2 0x265c47982650f6a 0x20940688865002a) (w 0xdc1b188310afa 0x10c62c180770b12 0x1e7441c89431281 0x12344a686468bdf)))) (q (q (q (w 0x10e414185ef120a 0x160c03b8a0f022a 0x15f43ce8c7d1062 0x2c5c10e411581f2) (w 0x279c12d83350b32 0xe4c0d0808d011e 0x21641f2802900be 0x174c16b802b07ce)) (q (w 0x4544d381070c8e 0x54218814101f2 0x31f441288650fba 0x24a4132857d0f6a) (w 0x265c479858300ee 0xd8c2c4803701a2 0x327c3b044319062 0x3214323848d1632))) (q (q (w 0x295c08481071072 0x32cc1ae8115058e 0x4f444a87dd002a 0x160c03b8589006e) (w 0xd8c63e88251062 0xc36782070f3a 0x191a08ac57d0f6a 0x1666246895116c2)) (q (w 0x2cc41f832d0ec9 0x186c388892304a6 0x216c13e828304fe 0x34bc4408933190a) (w 0x162401b88391286 0x2094418858300ee 0x1e7439f87c71046 0x2ce00182070afa))))) (q (q (q (q (w 0x12344a8877f10a5 0x4540a080610166 0x265c47984310d9e 0x1ed41b188251062) (w 0x1dc49482650afa 0x162401b80d10b06 0x10e41ae8bda8167 0x1b3c50787dd040e)) (q (w 0x57c0ac889511e6 0x344059813902c2 0x20944188589006e 0xc3ce836318fa) (w 0x2182059c57d0f6a 0x7e417f8839038e 0x32cc1038abf1102 0x20c42c180770d9e))) (q (q (w 0x174a08ac57d0fba 0x269c323892f0832 0xe9463387111196 0x12345688ca90726) (w 0x1d603a846f0f3a 0x7dc64282550fb5 0x884282427f9a5e 0x17cc104867f0406)) (q (w 0x65413f81dd0c12 0x20e44a18c010772 0x161c131811500ea 0x31f439f88231062) (w 0x23e442e885b0f6a 0x228c30d8675115a 0x99413089a50c46 0x2cc378879d0006)))) (q (q (q (w 0xd8c00a857d0fba 0x160c03b8589006e 0x2b441dd86ce80eb 0x300413f8489040e) (w 0x162401b88391286 0x31f4412858300ee 0x217442d87b506c6 0x9844d2861b0cea)) (q (w 0x1bc43ce800304ca 0x318208ac57d0166 0x7e40cb81c715a6 0x1b3c65982071186) (w 0x4542468ad10776 0x1f7400a807511e6 0x1dc2c48037112a 0xd8c41288310b06))) (q (q (w 0x269430d885b0f6a 0x1e74001826504c2 0x1d62be80b30de2 0x45659d83db1649) (w 0x138c3ee82ff12e5 0x123441c89431802 0x35c06a81150912 0x1dc2c4803700ea)) (q (w 0xd8c63e88310b06 0x9844d2861b0cea 0x1bc43ce800304ca 0x9d203ac57d0166) (w 0x82412a883f08be 0x20e44a1888103fa 0x160c03b8589006e 0x1ed4001879d1062))))))) (q (q (q (q (q (q (w 0xeec20c41958afa 0x24bc4f7801500e6 0x1664568877f16c2 0x1840ca848d12a2) (w 0x186c42d885d00ea 0x2cc3788261134a 0xdc3ce800304ca 0x20c42c180770b12)) (q (w 0x1d61b1857d104a 0x7ea059c8a51615 0x656105852d0352 0x174c51780db1305) (w 0xcd457e82bf11de 0x341206dc18d071e 0x17944678afd0ac2 0x6a61d0875f0276))) (q (q (w 0x56c5648247025d 0x1cec37e86330ac6 0x72c6978c091806 0x342c0018d0d04b6) (w 0x100c2618219042e 0x106c00a81ff07ea 0x1dc2c480370682 0x227c44041dd8b06)) (q (w 0x34bc600867d11aa 0x7740ff83410396 0x77668680030912 0xc68684890bfd) (w 0x13640ee88130f6e 0xbdc0ff840307f6 0x1dc1a0841b002a 0xdc1ff83f50b06)))) (q (q (q (w 0x159a0eec0750b12 0x20a42468afd1002 0xb5c56641f99076 0x1eba0fec8571716) (w 0x7e440583830eb2 0x106c00a82f703ba 0x100c1ff83fb07ce 0x130c0fe81ff07ea)) (q (w 0xdc2c1807700ea 0x6a20eec3410b12 0x6a20fcc7fb1036 0xa0d4c3a1121e) (w 0x200c0ff87a71a5e 0x7e40d4801505ee 0xfd41ff834103ba 0x1dc03a84c303fa))) (q (q (w 0x7762c480370b06 0x1f7c3d181550eb1 0x6a427887cd05ee 0xf9c3e987cf0dbe) (w 0xfd420183ff07f6 0x2bf20fcc4c303fe 0x2bf2101c8550e82 0x7e43e9822191c2)) (q (w 0x7745f8822083f3 0xdc2c3820303f2 0x1d42c180770b12 0x276c12d80da83bb) (w 0x36e0d48015150a 0xafc174878b154d 0x2a4c23341f99256 0x6ec26186a10a8a))))) (q (q (q (q (w 0x23fc0fe8d0d1442 0x252406d41fd8986 0x30e40fe8b9513b6 0x1d426181dd1476) (w 0x160c03b8589006e 0xafc54681f881b7 0x2bf451d86a111fe 0x7762618bf111c2)) (q (w 0x7e66058c0916d5 0xafa0fecad1057d 0x2eec0ec42038e06 0xb441a688ab19e2) (w 0x213c5224221802a 0x91e00a82211292 0x3244132c4031525 0x20c42c480370292))) (q (q (w 0x18640f5800e8293 0x123c08780fd0a72 0x168412487150556 0x2bb42668bd307fe) (w 0x121a007c3a1102e 0x52440480fd87f6 0x162401b85870286 0x111c47441eb9062)) (q (w 0x11b213fc8171336 0xd3615982b51562 0xd344fb813f178d 0x26ec155848f04fe) (w 0x196213fc00f0742 0xd8e1ac834d8e62 0x1974404883308ea 0x7ac13f83e707f6)))) (q (q (q (w 0x161c40b800f0e12 0xe8421980db1062 0x160c03b8589006e 0x27dc37a848e801f) (w 0x3c4278c310556 0x1dc2c480370742 0x20c42c388170b06 0x1e542d2400f81b6)) (q (w 0x25fc4a4856103d7 0x844639427f909e 0x158c15f861518aa 0x1eb21dcc1eb0ac2) (w 0x161c20cc0031a5e 0x1542218c1ff01b6 0x185222fc5a50e42 0x117c2b082bf0862))) (q (q (w 0x20cc1dc847b091e 0xf741f080df0592 0x3c00a827f0682 0x36c4188587102e) (w 0x162401b858300ee 0x1cb421888328773 0x1dc308847b091e 0x20c41dc85870b06)) (q (w 0x261c0e7450581b6 0x141462a86b10aa3 0x9fc1dc8afd0672 0x36c4188587102e) (w 0x162401b800f002a 0x219a13fc58300ee 0xd3a1dcc60315fa 0x75c106850580de)))))) (q (q (q (q (q (w 0xe644a483b90c32 0x3c00a827f074a 0x160c03b8589006e 0x36c4188587102e) (w 0xda41858504801f 0x15840f583e084ff 0x141615f83b98732 0x159e57e83171302)) (q (w 0xe642b0845f07c1 0x159c2478a3508bf 0xdc13f8afd01be 0x205c2c180770b12) (w 0xd0406d88310b0e 0x219c268861884ff 0x2bf41dc8949057e 0xc9c0e74567902e))) (q (q (w 0xc9e1b48c550612 0x166c29c81ff0831 0x18641d280ad0a96 0xbdc4198369142a) (w 0x11ec159800f0572 0x161c2b38327091e 0x1dc2c4803704fe 0x2b606d88310b06)) (q (w 0x2b419784310a6d 0xacc15c82f71066 0xc9c23d800f06d2 0x20c413f85870ace) (w 0x160c03b8589006e 0x158c38040ad81b6 0x11142f385a90a72 0x1066267857284ff)))) (q (q (q (w 0x11d41f683ef055d 0xc9449386231146 0xafc6488d45153e 0x133412b826b050a) (w 0x158c2d085a50f5a 0x10dc20c8c29045e 0x9fc1d083990bba 0x2b43df88170afa)) (q (w 0x162401b8a251012 0x160c03b88ef1066 0x36c2c38831001e 0x154c05288c8845f) (w 0x3514404427f964a 0x1eb2218c587055f 0x20cc1f388090eb2 0x160c03b83f505ee))) (q (q (w 0x162401b83ff001e 0x7fc06d85871062 0x133c51385dc899f 0x9fc24785090a6e) (w 0x2b42c180770862 0x289440b8afd0806 0x20c40078589006e 0x73a218c58701b6)) (q (w 0x11ec28484ef0082 0x1f5455582ff0602 0x205c57e83e7015a 0xe842ee84370726) (w 0xfd417b88330862 0x8bc1ff858300ee 0x162401b8a251012 0x161c06d8831001e))))) (q (q (q (q (w 0x202411784031a8a 0x3c2c48037144a 0x1062c380db1062 0x289440484031a89) (w 0x20c40078589006e 0x1862117c58701b6 0x1c2411889a71a46 0x1eb40ab814f0d8e)) (q (w 0x161c4f78d4501a2 0x160c03b8589006e 0x2894404822f0286 0x20c40078589006e) (w 0x8be020858701b6 0x20740a08d2319d1 0xf8c07c8adf02b2 0x9da118c40301a2))) (q (q (w 0x18942ed8b0b04a2 0x10dc118841f0ca6 0x2a4c4dd83930bba 0x100c3d6828501a2) (w 0xdc5128809015a 0x1043f588330b12 0x160c03b8831001e 0x8c611780db0b0e)) (q (w 0x155445184070b49 0x9bc15089270c46 0x2894404828504ba 0x6240c78589006e) (w 0x3c02087eb1066 0x161c2c180771062 0x36c1188c91045e 0x9fc402848e845f)))) (q (q (q (w 0x162401b83a10862 0x3c06d858300ee 0x8bc3d64231815a 0x20cc11885dd086e) (w 0x20242c180770fd6 0x3c2c48037144a 0x10406d85871062 0x8be1cc89f68083)) (q (w 0x8c61fd89b106fe 0x8be15a83f5045d 0x1eb2137cd1513ed 0x107e2c3840782ae) (w 0x18940018b650f59 0x10dc20f84770cc2 0xd5400788ef1066 0x96c36082311012))) (q (q (w 0x1dc41880ad045e 0x1042c480370b06 0x107e06d8587102e 0x1eb4218c2850979) (w 0x133e3308625097b 0x32446a2883308f2 0xf9c1ff840305ee 0x20241aa800f083e)) (q (w 0x161c40b80410462 0x36c41880ad045e 0x162401b858300ee 0x3c1c485dc801f) (w 0x104118822f04b6 0x36c4188817015a 0x1dc2c480370b0e 0x21a4214400f8b06)))))))) (q (q (q (q (q (w 0x11ca020c26f109e 0x310c219845106c6 0x2bf432e830d1066 0x1f541ad881707ce) (w 0x123c007882d0b0e 0x1dc41883a104fe 0x2b62c480370b06 0x43c06dc9ef0c31)) (q (w 0x111415988ff08da 0x2b438a880513ee 0xe84418827f091e 0x160c03b8589006e) (w 0x1862056c5871012 0x156c4c5833312ea 0x4c424782bf10c6 0x205c4dd87150556))) (q (q (w 0xd345bf41318742 0x2bb438483590292 0x197418388331886 0x4c41f383ff15fa) (w 0xe8440b8831015a 0x160c03b8589006e 0x218a056c5871012 0x153c24787210266)) (q (w 0x26ac11789e51376 0x2b415a83f50ac2 0xdc1d08831001e 0x2b62c180770b12) (w 0x50c3848be50f59 0x121c12b84330892 0x1045e98833100a 0xafc2aa855f091e)))) (q (q (q (w 0x272c0f582ab0262 0x2b41fd8417057a 0x1dc2c480370742 0x205c418800f0b06) (w 0x22cc34d40418b0e 0x2b638483590876 0xbcc2d085550cf2 0xe4c47788330bba)) (q (w 0x10400a8a2504de 0xdc2c180771062 0x2b2098c5870b12 0x4c4511855502ba) (w 0x2894241826f0726 0x20cc2ee8817001e 0xdc020801511de 0x20c42c180770b12))) (q (q (w 0x269c48841318b0e 0x55c6a286c701a2 0x10745d482ff0286 0x1a9c23d88ad1146) (w 0xa142d98a590d3e 0x162401b85870f5a 0x177421b800f105a 0x189c6a241338082)) (q (w 0x1a9c4518ba90266 0x161c3d682850b66 0x160c03b8589006e 0x177421b800f105a) (w 0x20cc3ea85550082 0xdc020801511de 0x161c09888090b12 0x4ce418858300ee))))) (q (q (q (q (w 0x1b040a984cf1751 0x186464880c708fa 0x3c41689ef1526 0x202421b822f0faa) (w 0x23bc41985dd0262 0x158c2c38041002a 0x4cc1c98a131062 0x160c03b8589006e)) (q (w 0x1a9c0a482c28267 0xd6405685b30726 0x20b42aa81330e12 0x202421b87d5001e) (w 0x23bc41985dd0262 0x162401b8041002a 0x161c418858300ee 0xc142829e8267))) (q (q (w 0x3c416835b0f5a 0x20cc09888090266 0xdc020801511de 0x20c42c180770b12) (w 0xea098c5870faa 0x30d44b3821304a2 0xa143b182a10472 0x161c40a800f105a)) (q (w 0x1eb402085dd086e 0x196431285db11ba 0x12f4648403b8cc2 0x11cc33086250806) (w 0xf9c02085dd086e 0x1f54007882d06b6 0x20c409883fb1012 0x4ce2c38589006e)))) (q (q (w 0x100c2c383fb055d 0x5262c480371062 0x1cb42a6863319fd 0x1434565848f0972) (w 0x1634635855f09e6 0x20240a4813302fe 0x4c41f383fb15fa 0x162401b87d5002a)) (q (w 0x3c416858300ee 0x1042c388171062 0x4ce2af825e8263 0x13bc2c683330aa1) (w 0x123c184850d123a 0x160c03b81310266 0x205c2c4803715fa 0xa9c8310b0e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,46),(4,5132051337499854574891833459310760),(6,1026919682631073931),(7,16173719607),(8,657604719695413264),(10,1094496220117393614),(11,465521373494125413362618785932),(24,900821639964467334),(27,1753174),(28,454634856505781752285016908601761049657410),(29,7160260080289806370221180039127072),(32,126458534518839),(43,53199119357152700186869899),(46,76472675437228434505547921),(51,936862535705043083),(53,1139547609419415733),(58,2031671),(59,1982578),(67,66498631664601462463430801),(69,1040445326866129038),(75,9335174030110903509197),(76,52174511276858908223245567086349860904),(77,1094504467595583690),(78,8117414157133615882380),(84,1139547611231117459),(85,13023910258534991126560),(86,569499570790448389056774160443),(89,13023964301730452537376),(90,123709555286161),(91,2292130182306663800595177550299156),(92,86322065752118),(102,65289927066290934544212104),(105,118210990121095),(109,73450730016758355031277670),(110,1013428126947156118),(111,1139547611097399374),(115,1008919576698273825),(118,1121523315909451977),(126,1121520016703488160),(129,11807033183448947097632),(130,8855446047466539458593),(134,1094495670428213395),(135,8966176086146227085451),(138,73450766955282499596599430),(140,309519165923766780676683456544),(141,4612122915974116999197),(152,126457662103607),(153,9335174031210079510717),(164,126458400268321),(166,123155772473377),(169,9335088448521024004151),(179,1085492869622636697),(181,1026944424863801489),(182,10847144912192706764806),(183,262473513392659557448776220682),(184,1884218),(185,76473745663674068514472104),(186,91819019944070),(187,94018043199622),(188,98416089710726),(189,124804368777350),(190,1271288134118283426971757827006145081196797986),(191,16913318012),(192,9335137994166656237728),(193,92918531571846),(194,95117554827398),(195,99515601338502),(198,1892581),(202,61151790221315500427210358911792193550),(204,129206173704365),(205,20771479611373918284407259527203119136),(206,7464550728467797485379706511810584),(207,16242262243),(209,11275657350),(210,75264524628593670587252920),(212,75264598474125007455445198),(214,896306371543924372040243961903),(216,8412728729038446862481),(217,1121528814205984994),(219,109962371203209),(226,128103306305670),(230,1026944424595398801),(231,11544125578),(232,15704883371),(233,15704875146),(234,75264044999739703767072925),(235,72846193315469501341966475),(236,1026942225639629000),(237,4612122915974116933661),(238,9187573055923462791344),(240,1139536065151049873),(243,9187573052624592257192),(246,76170001332535597538091144),(248,8744693534779314937998),(249,792352958149339777467081490464),(250,1059696320886729280101571313679),(252,75264524642111064458494120),(254,8966144564797126574280),(257,8412670174545434951822),(258,2957581),(262,1026942225236975816),(264,9187564045424129581225),(272,73450766964293001883082960),(273,9187505493131415257245),(274,1884374),(275,1121528812594897041),(277,12081062034),(278,16241819827),(280,5050921703014625791376205243097294),(281,571966081251154743316013768764),(283,1053911039865626678),(285,4178562644964309975414727441342512),(288,66497856869826268782346380),(289,139102986346675),(291,73451135912689123448275159),(300,8707921672962785812686),(301,1085492868750647441),(304,16644243513),(305,12986944727088460570656),(306,136903627784345),(307,15436873824),(308,1022612225890252600466699935773),(311,8486475169637500330190),(313,1035896640617553979),(323,15436726350),(324,9187577558973267247304),(326,1026944424931295389),(327,896344759624742151614636867626),(329,2515266397298923014271456770277404),(334,594278926303624107280499851311),(341,1094498968762245330),(344,16643940406),(347,72846451650959024357851345),(349,1062978718233100426),(350,75264598469620858474914005),(354,299615645461887276137289482254),(355,264946674421302480245042307086),(367,2031858),(368,12987016787981637378080),(371,9335137998015013953709),(375,109412682498185),(381,118207634554904),(385,11585037196439035723823),(386,7564079388915934544008),(391,1053963273782313099),(397,1053963823470985419),(403,1085496716705767562),(404,9335174030110903435477),(406,626471111014315102174688477372),(413,13577312604387052888081),(432,1121528813870252205),(448,9187505493128194007185),(449,1053965468308422689),(451,4169432591649756012561),(454,1080987069898670224),(455,1008923428546789520),(456,72543814313632103021019278),(458,8855450584058294812829),(472,127006881923177),(473,91282459710525253729247246),(474,9335174029561348718773),(476,1121529912375304405),(477,1026944424864284817),(487,75264044959200709849841813),(489,16242040887),(495,626472622208501129055070486728),(500,34155991763778151293124625),(504,1008889889078911009),(515,1035883995898060817),(516,1121521666105114777),(518,13577884615420161097782),(521,1117015867454570701),(522,75264524642103368145567896),(523,9187573047126564462797),(524,1121528812863619241),(533,8302021236950171861131),(536,96718677547955176427749401),(538,36574175444396339576037408),(557,297137347494716231541116469282),(559,9187573047676118950101),(563,1121523865060966552),(564,12987016787981636993041),(565,129206643695786),(568,623996742166823858302160109778),(573,15705358442),(574,990878239617589387),(581,14942159955973048975366),(583,15705358563),(584,1026938926232289433),(585,9150679556779517911186),(586,1013428677374484683),(587,1117024664621220021),(588,5030639291899669258963435803705515),(589,76171514204273961841918163),(591,27808651491859996669722653),(592,896341132625372885811989012527),(593,1032515441575152628214060523546),(595,720662262109593742),(597,1441214007528063008),(601,76473487328188397346496713),(605,1049465171041722536),(607,29319698112943135964528654),(608,34155733468823776454246414),(611,8670996655769617293516),(615,874055185582251733284991270937),(616,8966090515553747280019),(617,1080992019110232232),(618,34156139261164601313984526),(619,1117024664621220008),(623,75264524660127115457077455),(624,995415378242396298),(626,132505983983665),(628,120406926213184),(629,9298240006262598221958),(632,8892375604000712237256),(636,76473745668182069678473425),(637,11843296142911737389103),(638,1139531116141191325),(640,626471714997582534824546246801),(641,307042076882487431396084695084),(642,75264598415569965693894856),(648,1121528813870399656),(651,11142189231282564972561),(652,7969961829223548485800),(653,1135039063399416012),(654,76171182140358783877128334),(655,91282754871981364071415822),(656,623997044324487282064988283088),(657,1135039063399170220),(659,911200040096166663786538336303),(660,7464550728467797728579036809797680),(665,72846451628441024945823924),(669,75264524660125465249964237),(675,1121529913650340019),(676,1121528813870096557),(683,1026944420635943057),(685,1058466323049865370),(686,623992510225402357356692242479),(692,1121528814205984976),(694,8892357587952935330001),(695,72544293924475519219761333),(696,9150688575523980214422),(698,1135043461982617780),(710,1139547611231781084),(711,37783396411922745173442592),(712,981870487184031777),(713,1621353596187115559),(714,139102986330258),(715,1139534415279661201),(719,134704738541736),(725,40546382724782094168732315915011751965),(730,11806425149670160793647),(734,76473450479742294387392700),(736,12987070831177367224352),(740,1139547611231772903),(741,37783101309053563100954672),(742,1139536065151565969),(743,14161445043),(744,1121523314835660934),(745,127008090284167),(746,37781330205429361757511722),(747,279807093454649707523289243680),(748,62265583361893805205831814),(749,3547451),(750,15436824666),(751,139103322177693),(752,8412710712440176369806),(753,3547409),(754,120410617782426),(755,75264635367604908268863694),(756,123155504037921),(757,1062978718233141386),(758,114857140314784724117061689),(760,4624926718781908451817054773846159),(762,1139539913106628796),(763,120960977133715),(764,9335174030110903435433),(766,9335174022963675136160),(770,309512818472836928721450778650),(771,9298212941231439978587),(773,13355929156955920621615),(774,1040450275608510671),(775,132506252443793),(776,132505983983792),(779,8855486620551492485288),(780,1035908187906162790),(783,1139547609620979900),(786,3547457),(788,8412728729038447321295),(789,14942313105852063088706),(790,66496823744058005826723980),(791,15705227370),(792,1080944184179867760),(793,136904768463029),(794,130868618297737561342558240),(795,702641815480746012),(796,309519165923789306921090285597),(797,7969808679346279465096),(799,16107610289),(800,626472924476817991813362712760),(802,1139544311555875029),(804,123708951314577),(805,11142342363015744405542),(806,3416411),(808,3514715),(810,1053922586415644778),(814,76473745663674071132086487),(815,9187573055923462873301),(817,1121530463943221474),(818,119861331779735),(819,11585118278274758623261),(820,1135030266232520905),(821,76473745654670720771915854),(822,1080977166776803382),(823,1982567),(825,65289410557456870878118033),(826,3383659),(827,2973999),(828,123709823721629),(832,70730683825120790760251596),(833,1121524407836917814),(834,564567458592767445992035500180),(837,1139543212648267957),(838,1080987069696835665),(839,3023201),(841,9298244509318241714379),(842,139103053766856),(843,34156139337730741036646417),(844,71032878431574496535830731),(846,9003105606939157643476),(848,1121530463808970968),(849,810742502202245148),(850,75264598429080764441837767),(853,96718234826095207838384153),(855,9187573055923462799541),(857,114363102478351),(859,623987671570099842215072497680),(862,138548934582330),(863,41875550200192758054972048994059280416),(864,15436218384),(865,1080977166776803392),(866,111225787599529898595065903),(869,8855085735304879267855),(870,62265288029311899844223009),(874,684627416971264024),(887,1103514964244193426),(891,8523368657784717525126),(897,113813212414094),(898,8264843959344669401113),(899,73148535450834849361936523),(903,9187491977384999256209),(906,1094495120471548039),(907,1139531116678127770),(909,80273610948662),(911,80273610948666),(913,118207634554944),(914,927821796849270862),(915,75264598474127207284113615),(916,53498546600677189226029085),(917,981864992377716826),(918,1139547611231699154),(919,1008886590141939808),(921,9335147007963584798933),(922,34156139261156903793066016),(923,990912328639283339),(924,133605831188693),(925,37782879876059936313393181),(926,133605831123122),(928,125908511481958),(930,9298280542513307295960),(932,1139544312226996437),(933,1058466323519676623),(935,5132066197314572649324677653225625),(936,1139547611231527100),(937,614091710584585833374241325254),(938,116009685147786),(939,129206576603275),(940,309514329630174497402702397472),(941,16644694215),(942,1116975727226069046),(943,8966158076695788839062),(944,9150666051479267893383),(945,309514329630138468605683433504),(951,1139539912234213546),(959,8523422707028097401039),(969,856711332602670283501880361034),(970,1099011913835552919),(973,123155503333409),(978,1044962122311016615),(981,1121530463943147736),(985,76170444013849974603464852),(994,98968060395691),(997,8892357563211104788625),(1000,1053962173398212751),(1008,15369650290),(1009,8855446014478036377647),(1010,626472924476817994562544238760),(1011,13577884561539796041776),(1012,626470506330030860124707995828),(1013,1139547611231649965),(1015,106696558504579149500645408),(1016,23878683284360327426474001),(1017,16913186940),(1019,138548934615101),(1020,1139544311152943261),(1023,75264598447103409489789108),(1024,1121529913650462901),(1031,7969682573058819367047),(1032,1008892088638775320),(1038,616564265231213465769741869088),(1039,76473450448206100000374941),(1040,8412728725735952588945),(1045,623997044361412295409798979784),(1046,16108011632),(1047,37783211921946417352228890),(1048,2031846),(1051,76473745618639724729868509),(1054,1139547611231617193),(1055,16644964464),(1057,981868287690743863),(1058,66497524733845255006347404),(1059,1026944424058880157),(1060,1094495120471548102),(1061,9664602161),(1062,12322934001327489499206),(1063,125359158403281),(1064,76473745663674070930456748),(1066,9187564043225576104141),(1067,1094503917638443206),(1068,1026940026482163865),(1069,3383599),(1070,3383611),(1071,2892091),(1072,1094503917571096746),(1073,1058466873409683663),(1074,8523422700980246069393),(1075,972895730972352647),(1076,1026940026280878283),(1077,8412692695292820635790),(1078,1139536064883155144),(1079,1026937277300465809),(1080,8412670174545636294795),(1081,37783101309046414865981457),(1082,11806425149669892284448),(1083,8855419025868775497821),(1084,34156139261156903793131568),(1085,8412683685340961161351),(1086,2031703),(1087,2031830),(1088,11142315338119512449038),(1089,13577312604387119996975),(1090,73450914556265487358607560),(1091,111225344855148633803726895),(1092,309519165923712737481087778833),(1093,118211527385238),(1094,119310837670039),(1095,139104596893867),(1096,19647258443765338347929626),(1097,1139543212648366288),(1098,8523422700980246069390),(1099,8412728727934975844506),(1100,1139547611231568050),(1101,1013424278857842841),(1102,3121505),(1104,7933005263191407755400),(1105,3514721),(1107,7583834161),(1108,12987485177736650776608),(1109,8523368657784785199302),(1110,3383643),(1111,279806791223248854758038175773),(1112,3416379),(1114,5132066194896241327188360881102990),(1115,1134987379708313724),(1116,80273610948672),(1117,1085491220020134095),(1118,1040449725382910154),(1119,1139536065151606984),(1120,1139531116141191322),(1122,8966113033551817031834),(1123,1026944424327389391),(1124,8966153565948462940307),(1126,9298280541962477576307),(1128,16644685902),(1129,1753152),(1130,3547439),(1131,9298212975316300472413),(1132,103915862712458),(1133,29319808829428677921341469),(1134,3416445),(1135,1121530462063755417),(1136,1121528813870227632),(1137,127558852821160),(1138,1094495120403849351),(1139,15101272217),(1141,9187564041576979857568),(1142,16309330098),(1143,1139547611231650008),(1144,2031680),(1145,16644833376),(1146,1139547611231699122),(1147,1094504467595583658),(1148,3383631),(1149,2892111),(1150,1121523315305160857),(1151,1139547611231748312),(1152,279807093454708262015361998880),(1154,1094503917570711699),(1155,1134992872366907451),(1156,118761685950611),(1157,1139547609218121885),(1158,66196252509633430609363084),(1159,16309330130),(1160,129207784521866),(1161,132505111175335),(1162,5050926654774266365506549070626955),(1163,76473450479738995382894798),(1164,3481969),(1165,1135030266030686301),(1166,129206173802669),(1167,1121520016569073824),(1168,5111761502066994175337067939487770),(1169,11806208971939372072977),(1170,16644513965),(1171,37783211921949166198521888),(1172,1094492921246458006),(1174,1135037413930401964),(1175,8966176092743297212554),(1176,11142315338119445266446),(1177,19647258394225192691040270),(1178,114363102060679),(1179,34156139369260889183739936),(1180,1008926723457204320),(1181,12685041810),(1182,8966135551550423122054),(1183,8966176092744169758924),(1186,35738020683801),(1187,1121529913046376658),(1188,1085492868750647503),(1189,720660613043462279),(1191,1058466322848465038),(1193,1139543212648317098),(1194,3481963),(1195,139104060407989),(1196,4462655047742850250367179798225035),(1197,3416427),(1198,911196409776442062087251296303),(1199,7859263322892843270280),(1200,1121515067826962569),(1201,131951059542065),(1202,1080943079768596527),(1203,14020088508102268911676),(1204,1058470171139219594),(1205,972895730905194646),(1206,1013428127551529110),(1207,1094495120404332698),(1208,13577366650333239574576),(1209,1040449725315760270),(1210,114363102093451),(1211,8412728729038447386839),(1212,702630265642000443),(1213,1062978718233239690),(1214,279805884528870633537433624608),(1217,127007620407462),(1218,1040450275608494287),(1219,1062978718636040331),(1220,1026944424662982860),(1221,1058466322848080019),(1222,75263934278739563174346897),(1223,564568668109027016408521334934),(1224,69823878784448976383066262),(1225,1121521666642092236),(1226,5111523776171343925250159546908719),(1228,1135044011537080521),(1229,1026944424931451080),(1230,5050916748228279694518374927663136),(1231,123709555343511),(1232,136904768684149),(1233,874060931337305936670510252112),(1235,720662262109577355),(1236,1013428677710078103),(1238,9335151511563212128460),(1240,1085492869623087313),(1241,123709555318944),(1244,977398780709625990),(1245,1094495120471548054),(1247,1094498968963555482),(1249,1013430326775750810),(1250,136905573990569),(1251,118211594494102),(1252,1099011915513651410),(1255,8966171583096624423118),(1256,11806479192865420607517),(1259,13356005721448725102666),(1260,98967590600758),(1261,1121528813870252208),(1262,1134942844319391798),(1264,564565645462391544464620978314),(1265,1040449725517127830),(1266,1121529913046393045),(1267,29319845736440270149648410),(1268,11879637135),(1269,1139539913509396685),(1270,114363102445713),(1271,133605160050835),(1283,13356465095208189386826),(1284,123709823844505),(1288,53329938096153),(1289,118761685926023),(1292,4612172457219889520669),(1294,123709823778849),(1296,1121528813870317752),(1297,616567892894588977933727752392),(1298,1121520017039089872),(1300,1058460275534569670),(1303,9187573055923731357912),(1304,133605831155925),(1305,1121523315976634537),(1306,623997044324487280414646984908),(1308,8707921672962785788108),(1309,9187573055923462799573),(1310,1139544312227045589),(1311,5050916748228279694518374927654944),(1312,594263208866052625437004234888),(1313,623994319186291627339169529888),(1315,129207382007947),(1316,123708816728209),(1317,616559428347343398083389521968),(1318,29319845722916825407553565),(1324,309519165923766794971811274812),(1325,1094503917571219669),(1326,981904030141407378),(1329,9298240006267967611082),(1330,76171292834334579537576138),(1331,76171182131347190535807180),(1333,8892357580805170086086),(1334,53329938096145),(1335,1121523315976560841),(1337,103916265373852),(1338,626472924366164552817562976456),(1339,1022604971449958754996294475818),(1340,76473745632148873740386504),(1341,120960977551507),(1344,34155991687204313848217632),(1346,1121528814205984944),(1347,70730204160228680669446282),(1348,544757697290793403921059741836),(1350,9187573052624927908041),(1353,118761685926041),(1354,1139536064882999453),(1356,34155991763778153507848224),(1357,106390084321065885076029457),(1358,113813011087511),(1360,14020088509751939129436),(1361,8929206035155875692742),(1362,8929264583050610270409),(1364,1121523315976626377),(1365,29319845736440270149992480),(1367,1058466873409249419),(1369,76473450448211049077776560),(1370,1094504467595583665),(1372,1085496717980950733),(1373,34155733468823776722681870),(1374,62871485144761566481203340),(1375,12322861933837510909966),(1378,37783211944482009621430304),(1380,1121530463808970936),(1381,34156139369260888915304480),(1383,139102986313901),(1384,133605831139541),(1385,127008761258150),(1387,73450951463264434129682638),(1388,1040450275608019079),(1389,1121530461661241528),(1390,601709892008019875145216278732),(1392,8892357587952868188320),(1393,8412701696994047139994),(1394,1089990971021205705),(1397,644076875631173686),(1398,1026942225773822109),(1399,1139544862318362829),(1401,1121523315238314134),(1402,626467483757186866425871523994),(1403,1121523866068074712),(1404,1085496717980852429),(1406,1121521666105204940),(1407,1360178899908419598),(1409,623997044361412295409798979800),(1412,1058470171206344843),(1413,11806479192865622130720),(1415,1085481323207401670),(1416,11806479192865622065184),(1420,1139539913106366621),(1423,97318256050320),(1424,8265109701964690702432),(1426,133605831098514),(1427,8486470663288824971407),(1430,1094498968963571890),(1431,9187573052624995147992),(1432,1094498968963571858),(1433,120960977617043),(1436,981902926401323098),(1437,127008761233542),(1438,981868288160776225),(1439,11806208973588706598929),(1440,1925349),(1441,8412701704141543784598),(1443,279807093823562070999276314638),(1444,1040450824424702118),(1445,1094502817254269082),(1447,8412701699742960402574),(1449,1040455773166624902),(1450,76473561110659443088392348),(1452,19647258394225192691089440),(1453,1044962121573064870),(1454,128107534688406),(1455,9335174031209676865688),(1456,127008760782983),(1457,1040450275608436886),(1459,139102919409821),(1460,117657945956491),(1462,684615866930929688),(1463,8412728726288862544029),(1465,66498483964537087903039633),(1467,936862535705018507),(1469,129207784546474),(1470,8670987639219748421766),(1471,12987070831177165439005),(1472,14631485530),(1475,9298244509318241452204),(1476,1094503917571063974),(1477,1094503917638443174),(1478,995415378779332754),(1479,76472675473257231524511897),(1480,1026944424327389329),(1481,9150593986187239162008),(1482,8892375604000980631728),(1483,1860030631871332366),(1485,12322906976431257542670),(1486,8301958174457740894356),(1487,76170628652458287555674268),(1488,1139547611231781052),(1489,1135028616763613340),(1490,8597223194671640666322),(1492,12987016787981905813536),(1493,1094498969366208720),(1496,8892357587952868196564),(1499,9335174031210683146397),(1502,9150666051479267770541),(1503,65894353330339971014918343),(1504,8892398125847945208020),(1511,8634058125027780444298),(1512,9298280541963685331113),(1514,8412728725739174199456),(1515,7969808677697011941512),(1516,1139536064614637756),(1517,29319845686888028321480733),(1518,84122774093878),(1519,1008925627905581208),(1521,9298276039463032750258),(1525,623994323983066660774645071931),(1526,981899631557959818),(1529,702614872478982169),(1530,9150666051479267508390),(1531,129758144512172),(1535,104580717454789893650120730),(1536,13355924648408021327914),(1539,8412728729038313152669),(1540,124806650757288),(1541,1026919682631073959),(1543,8412710711340798935190),(1544,136903225057464),(1545,810742502202212376),(1546,1053941280395296874),(1547,1139544860908748956),(1549,1139547611231748280),(1550,8265123242997524987979),(1552,128646484713515),(1554,100953939941839588544659470),(1558,8966144560948835467414),(1560,1094495120404390089),(1562,11806425149670160719904),(1565,131951059410991),(1566,96723363782084074471358512),(1567,131953811923116),(1569,1094495670428688586),(1570,72543223797119520225738892),(1571,123709018415257),(1572,27808651491857247890653210),(1575,1058466873409659027),(1576,1058466322915647623),(1581,8966135553199758000274),(1582,7708172341677700124820318760296474),(1585,1441249191900184608),(1586,8412728728488490205391),(1587,12765583798204147130397),(1588,1945623766286172220),(1589,1139547611231649980),(1590,981870487184056384),(1591,13356510121307851415599),(1592,9335174030110903369933),(1596,15435980854),(1597,1884275),(1598,16644784218),(1599,9150666051479267508358),(1600,73450656238788712510881960),(1601,1080992560945946667),(1602,16913465468),(1603,1139544310817661106),(1604,16643473463),(1605,2031674),(1607,1080947480969617441),(1608,15436283928),(1610,8043708236831480209423),(1613,465519862336850895076083253388),(1616,1135035757279698987),(1619,1040450275608486038),(1620,74961665925842512922214550),(1621,69823878775441777262977166),(1632,37783211944481459865616416),(1634,56825306493165181198278795),(1635,55616380669045303061651592),(1636,1058460275534078091),(1638,56825306493165181198278796),(1639,1139531116342124698),(1641,1139543212648317117),(1642,133605830647955),(1644,47153494035810483368894497),(1649,623997044361407779714067169424),(1655,8892371093803142553798),(1659,702645114417717281),(1660,123709555343393),(1662,932333094131908747),(1666,601708682971479263127449272524),(1670,9298280541963685781730),(1672,8412728726288392781981),(1676,356564514415498566135972282400),(1680,1058470171273437386),(1687,37782879758955350617096239),(1698,126454038536225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2398284 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54c6358a9516a9 0x162401b83ff07ea 0x157c0208587102e 0x11bc418858300ee) (w 0x123c09f88b482a7 0x1eac5ae82f303d7 0xdc0a988ff0512 0x161c40b800f0b12)) (q (w 0x160c03b855f0262 0x7ac4b641539062 0xaf44638a230f56 0x157c0a9880907f6) (w 0x160c03b8589006e 0x161c40b8831001e 0x5745d141538262 0x231c5118c65090e))) (q (q (w 0x16aa0f5c3fb057a 0xc5c2754213829e 0xbcc247861710ce 0x1eac4e285a109a2) (w 0x1dc2c480370512 0x4c4418800f0b06 0x133c648422f82a6 0xf9c201814908ea)) (q (w 0x7ac4048437045e 0x160c03b8589006e 0x177440b8831001e 0x54c41981310082) (w 0x2c2c3d641eb8b0e 0x16bc3548625045f 0x16a4219814304ae 0x4c440b8c65090e)))) (q (q (q (w 0x15542c381531066 0x1dc41881eb0ac2 0x8bc41942398b06 0x8be12b858702a6) (w 0x2b436389a70c31 0xf8c1c9815705a6 0x35140688a930f5a 0x1dc2c4803713de)) (q (w 0x4c402085dd0b06 0x15542c381531066 0x16a4117814303d6 0x16bc35486251062) (w 0x177411c8809086e 0x20cc0f585550082 0x36a056c58702a6 0x13d423d898710ce))) (q (q (w 0x162401b80ad09e6 0x20cc098800f105a 0x160c03b858702a6 0x20b44538a4a815b) (w 0x219c30c40db9062 0x36c27a847b0eae 0xdc4f787ad050a 0x20b42c180770b12)) (q (w 0x54c4198131001e 0x20c4056859d0b0e 0xec23b40ad83d6 0x231c404843706aa) (w 0x20c40f58561015a 0x4c440b858300ee 0x54c41980410bba 0x202436084070b0e))))) (q (q (q (q (w 0x205c05688c710de 0x7ac2b081310b0e 0xee2c180771062 0x52440482731981) (w 0x155401d83e707f6 0x17740a9883303d6 0xdc2c388310082 0x3544f1403b8b12)) (q (w 0x72c600828e8083 0x1f5c03186c8815b 0x1b4a056cc95015a 0x210c12e82770202) (w 0x18942ed82a104a2 0x2fac23a89070cc2 0x128206dc00f1236 0xa7432b89370cea))) (q (q (w 0x8ec3e6413188ea 0x21dc6368acb0412 0x18cc00184b90262 0x16346358c1709e6) (w 0x3c00a80db0abe 0x1d420183fb07ce 0x12342448589006e 0x4c601d858300ee)) (q (w 0x1bc0bd83a50081 0x10624e8cab00e2 0x35c06a811302f5 0x12741d0875f0bca) (w 0x8ac49d82408293 0x18c17f8b9682a7 0x1adc35f80510cae 0x9f414d81e508f2)))) (q (q (q (w 0xc09a868d1876 0x31c3d9847d025a 0x22642a785550ac6 0x100c1fd83e7001e) (w 0x16c084815307ae 0x5406a80d702f6 0x127457e81490262 0xec03a83f50082)) (q (w 0x162401b858300ee 0x22041298c3c80b7 0x235433a80ad0a3e 0x11e433086570c4a) (w 0x2b6007868d1876 0x20d2096c15b134d 0x19d448c860b0a56 0x163432b865b09e6))) (q (q (w 0x1a3461d80ad08f2 0xf9c0078003025a 0x4c4246848907f6 0x127457e8149002a) (w 0xec03a83f50082 0x160c03b8589006e 0x1fbc23c413580b6 0xa4034868d1876)) (q (w 0x132c0d085a30382 0x13cc604827d0006 0x16343f58c6b0ff2 0x4c41fd83e7001e) (w 0x127457e8149002a 0x151403a83f50082 0x4d40bd82d707ca 0x162401b805b0076)))))) (q (q (q (q (q (w 0x2102014c58300ee 0x3c0ce897d0862 0x196c48c86610c4a 0x7cc520415388f2) (w 0x12d412b81b7036a 0x2ffc0a984b90b46 0x198432b8625115a 0x3e419f835508f2)) (q (w 0x17c03481410a3a 0xc0e980ad02b6 0xf941c985450052 0xf9c007817b05ae) (w 0x122420183ff07f6 0xc8c02d80150262 0x12341fa8041026a 0x1d424e8afd0292))) (q (q (w 0xdc2c180770076 0x12fc35f40298b12 0x153c19f855506aa 0x9f414d81ef00c2) (w 0x4ac0a080bd013e 0x2b40ad805f024e 0x12241fd83e7001e 0x123409a8323002a)) (q (w 0x2bf40a48131020e 0x1d41fa8041093a 0xe941f282c10076 0x162401b805b0052) (w 0x1f9a056c58300ee 0x196c31289190542 0x1a3461d84790cc2 0x27c12b812702b6)))) (q (q (q (w 0x306c279833d04fa 0x2b42c68c6b1132 0x541fd83e7001e 0x2bf40a48131020e) (w 0x1d41fa8041093a 0xa41d283e5095a 0x1dc2c4803700b6 0xa6001803b0b06)) (q (w 0xa9442082150da1 0x2224356405b9616 0x97437686f30dd6 0x31aa02dc00f00b6) (w 0x21142a940ad8266 0x8aa098c3a5020e 0x7c2a6808d0c7e 0x12dc59d859b036e))) (q (q (w 0x4c459283d5095e 0xffc0c68afd00be 0x5406d815b0806 0xec007858300ee) (w 0x1d420183fb07ce 0x36e0148589006e 0x44448780d51321 0x238a098c3a11662)) (q (w 0x158c2cd87c50312 0x24fc4e4855316f6 0x2d4c39680db1682 0x4c403a8007074a) (w 0x160c03b803b0052 0x198a099c589006e 0x2c941ea84af0b36 0x54e3a0877e826b))))) (q (q (q (q (w 0x2b4099813501b5 0x161c1fa8153002a 0x1d4014803b0262 0x162401b858300ee) (w 0x6242cd88e281b7 0xe945bd81cf1392 0x2d0409a8afd0016 0x1edc4ae87ae8267)) (q (w 0x189448c813300b6 0x1a3423c86610cb6 0x54c00a80ad01b6 0x161c01480030262) (w 0xec007858300ee 0xfd420183fb07ce 0xa62c4803700ea 0x19f431286ab0f51))) (q (q (w 0x2b440981ad00b7 0xc0a987cf002a 0x3c40683f50b0e 0x1fd440584030dca) (w 0x160c03b803b0262 0xdc03a83fb0052 0x16c27140db8b12 0x52460e80030396)) (q (w 0x202c06d84890082 0xfd401d858300ee 0x100c372800f101a 0xfec014880715fa) (w 0xa603a8589006e 0xdc014848d0265 0xec2c180770b12 0x1d04101402980ea)))) (q (q (q (w 0x16e306839905a2 0x117a06dc7950b4d 0xf72098c399174a 0x4ce57e82bf0d4a) (w 0x4d61ee84ad0555 0x153c25680a507c9 0x166c09a418d8a96 0x5a44104135831a)) (q (w 0x2b842b68bd4833b 0x74e1658b0e839f 0x22020f5c5490535 0x15dc03b41f39876) (w 0x15f436c42038de2 0x8e61fd822f8de2 0x194c29b862518c5 0x2864080842109e6))) (q (q (w 0x9ba11dc2850876 0x22ec2408bb10732 0x13440eb86d48483 0x75e15a81d684a3) (w 0x1b72129c15d0da5 0x97e0a1862513a2 0x91a139c9ef0da9 0x33bc4cd427f9092)) (q (w 0xf741df827f1546 0x15dc378427f8902 0x88403b8b030513 0x120413f82cd1336) (w 0x9fe11c8c910dce 0x10ec12f8b6d18d1 0x8e424186f304a6 0x1a8458182570aaa))))))) (q (q (q (q (q (q (w 0x324437382031442 0x17dc36a42038472 0xe5c1f08a130e6e 0x8e410186e31336) (w 0xde41bf86e71362 0x28ec117420384fe 0x324413f89b10406 0x91a101c2390dce)) (q (w 0x294115422f888e 0x321c1cc824307c2 0x942117c22f1762 0x115423f801510ce) (w 0x8bc12088bf088e 0x8e437382030302 0x60433786e88303 0x284c05186d4845f))) (q (q (w 0xe5c38b873707c2 0x111c2408bb106f2 0x90610182390dce 0x22fc5d883290511) (w 0x8e410186e7154a 0x6041208077045e 0x79c00a898e8303 0x2d2c0988b53022a)) (q (w 0x14597848d1466 0x20dc47f41318016 0x34bc379820391de 0x1b5c10481310dd6) (w 0x32442c1807500ee 0x60437682390dce 0x4c636c86db0dba 0x1bca117cc311335)))) (q (q (q (w 0x543758b5f1a5e 0x324403a897310c2 0x160c03b86d70412 0x4c4089804d0096) (w 0x1bb436d86dd0db2 0x1da098c2390302 0x9464b782418b06 0xb1c37588610481)) (q (w 0x161c37482510dc6 0x1b5c4b1835f0db2 0x11402386ad0dbe 0x184024806500de) (w 0x1b740c086ed0262 0x174c13940458db6 0x4c62c1803b00ee 0x8e402286db0db2))) (q (q (w 0xa142f68b0a808b 0x338c259838a8303 0x2ae456e42398666 0x2e2403b4251891a) (w 0x97e21b860484a7 0x2562139c95908f9 0x9fe084847d0792 0x1b62144cb690259)) (q (w 0x1da147c6e10b12 0x160c57e829d8ea2 0x1b8437380750262 0xa7e36c81318b12) (w 0x4ac155c0150481 0x1b6414f80550512 0xa261a0841b0286 0x1b6414481090261))))) (q (q (q (q (w 0x95c27988788263 0x1b3410480150b1a 0x132c37680771836 0x1d400785830dc2) (w 0x1b5c36c85891922 0x304c13e83410836 0x1e6c0988297052a 0x4c61f886e51022)) (q (w 0x2a342468b7b03f9 0x8cc2ea86eb038e 0x160c37680770412 0x1b846488075001e) (w 0x1e6c36b82850b12 0x1b6437381310de6 0x2bf402d41318dca 0x25cc17d808b0616))) (q (q (w 0x161c03a86e1112a 0x1b9c2c483d31922 0x1412045c06d0db2 0x17c55e41fd95fa) (w 0x27b2144c36b0e06 0xa7e43782bf0592 0xfc4098808b0dbd 0xe8c03486d48117)) (q (w 0x1b9c17d8b430282 0x90608782408263 0x23437681c5170d 0x34bc0ff820900ae) (w 0xabe37580050de6 0xabc229871704e5 0x4c403280550482 0x42c36b828f0f36)))) (q (q (q (w 0x204436c808b0dc6 0x1da098c14307e2 0x4c436e4241965a 0x115c4d882228263) (w 0xabe1b9834e851f 0x12c2161c55300ed 0x2b5c03b42d38f4a 0xbee44c807685ef)) (q (w 0x1aa194c0150b19 0x232403b433d95fa 0xd8435781f8869b 0x22e40ab801086b3) (w 0xdae5f5878486c7 0xdfe24682b71109 0x1f6212ac25504f5 0x23dc03b427b8d96))) (q (q (w 0xf2624688008713 0x1da1d0c3a100ed 0x158c03b42298452 0xfc62a6807687a7) (w 0x1da203c54b00ed 0x123403b441b8a9e 0x67e29e819e883f 0xeb2210c54500ed)) (q (w 0x157c03b43ad8a7a 0x10c62b280768853 0x1da1ccc39900ed 0xe7c03b439d873a) (w 0xea629e83a8873f 0x1da1d7c53d075d 0xe9403b43a7874e 0x8b629e822c874b)))))) (q (q (q (q (q (w 0x1da222c56100ed 0x26fc03b444792de 0x115e2c6807688ab 0x1da22fca3d00ed) (w 0x105c03b446d8e66 0x11c62388076882f 0x1da239c65f00ed 0x215c03b447f8c8a)) (q (w 0x127639c8076891b 0x1da250c73d00ed 0x279403b44af8e92 0x12f629e8b028967) (w 0x1da25fca8d00ed 0x26c03b44cb945e 0x133e42480768137 0x2662268c65d00ed))) (q (q (w 0x14f457244eb8a7a 0x147634e80768a0b 0x1da1efc53d07bd 0x28c403b451f8ea6) (w 0x151652d80768a57 0x1da086c10d00ed 0x198c03b454b9662 0x153e53280768a9b)) (q (w 0x1da2a8c53d0e89 0x23d403b45539756 0x15865f180768abf 0x1da2b1c88500ed) (w 0x2e8403b45658e2a 0x15b656880768acf 0x1da2b9cc1b00ed 0x2c9403b44998932)))) (q (q (q (w 0x166661880768b1b 0x1da2cecc2d00ed 0x2ad403b45a398d6 0x16ae62d80768b4f) (w 0x1da2e4c5c900ed 0x218403b45ed8e4e 0x15c629e85708bdf 0x1da2f9c9c900ed)) (q (w 0x321c03b42bd857a 0x17fe66a80768bef 0x1da16fc53d05bd 0x273c03b4015802a) (w 0x181662180768c07 0x1da134c26900ed 0x1abc03b4609976e 0x185668280768c17))) (q (q (w 0x1da30bc9ef00ed 0x14f424d45478a8e 0x189e64080768937 0x1da322c72d00ed) (w 0x2e2c03b464791fe 0x128e25180768cbb 0x1c1a32fc74f00ed 0x23b403b46638a7a)) (q (w 0x19fe29e86ee8cdf 0x1da346c94700ed 0x2a403b469b8fd6 0x5ce0b980768153) (w 0x1da34ec85100ed 0x1ffc03b46a5918a 0x1aae40080768d53 0x1da356c7e500ed))))) (q (q (q (q (w 0x43c03b46af907a 0x260048076821f 0x1da0f3c1e700ed 0xcb403b4247848e) (w 0x2b60568076865b 0x1da109c21300ed 0x190403b46b1925e 0x88611080768c83)) (q (w 0x1da35bc53d1055 0x241403b46bf8ebe 0x6360c680768d93 0x1da365c93f00ed) (w 0x6a403b40418082 0x124e24980768353 0x1da099c13300ed 0x8c403b4115822a))) (q (q (w 0x36e06d80768463 0x1da02dc05b00ed 0xee403b46cd91de 0x1b4e49e80768773) (w 0x1da36bc9bb00ed 0x77403b46dd9252 0x5260a4807683bb 0x1da09ac13500ed)) (q (w 0x8bc03b46df91ca 0x80e1018076845f 0x1da11cc53d0471 0x7f403b425184a2) (w 0xca6194807683fb 0x1da1acc35900ed 0xf2403b437f86fe 0x6c60d8816a80ef)))) (q (q (q (w 0x9e20b2c1651219 0x40421d828b18ba 0x4441d189908793 0x9e442f84768877) (w 0x14f608082830872 0x1da2045c1550115 0x1df2370c08b0b06 0x267463d46e38b06)) (q (w 0x1df2373c2910882 0x51c3b446e991c2 0x144c0d98c7a8dd7 0x1bbe3c182df033e) (w 0x228c46082e10ed9 0x2244311877101f2 0x1df41048c3511b6 0xa0c1f3814f0dde))) (q (q (w 0x30843c187670df2 0xfec16f46ef8006 0x1bbe37786f18ee6 0xae415983fb07bd) (w 0x228c08081f487bf 0x1df41708abb0ee2 0x224c3b682ff061a 0x166c3b784ef08d6)) (q (w 0x17142df829903ca 0xb7c28683e712ae 0x1d9c37c8283029e 0x7fc10486e883cb) (w 0x7942198a4d18f6 0x1bbc1ef877305be 0xa0c1f387770006 0x7963c187670df2)))))))) (q (q (q (q (q (q (q (w 0x7d63bb8afd05bd 0x83c4b380ff02dd 0x237413a82770412 0x156429f877d0bb6) (w 0x6ac37386610cb2 0x76c16f8b7f158a 0x1dd40a784410236 0x1d9c37c828307ce)) (q (w 0x46e37881f503ca 0x1da20b7c2b31725 0x160401b411b8236 0x1ad208dc11b03b7) (w 0x42c44b41e583c2 0x101416f41f582ba 0x71c2358c20841f 0x1da400181510fe2))) (q (q (w 0x1ad433c82bf0db2 0x83c463876d0776 0x5743bb88e7090a 0x171c4ee42758236) (w 0x2e74544824f0ed2 0x239c3b3827504fa 0x83c15f8337066a 0x57424286790eee)) (q (w 0x88c158420f8236 0x5743bb820f109e 0x10cc5ed420f8236 0x1bac37c424f8df2) (w 0x28443b9845d04eb 0x7943b942b18db2 0x1da43bb814f0296 0x1dca1efc2b103cb)))) (q (q (q (w 0x1be422e853f94da 0x34c38d445d87be 0x34420080cd134e 0x2ec38d40cd805e) (w 0x5a069c9a70ce6 0x1e042d08c110b76 0x15404782f30af6 0x2e40698bdd00ca)) (q (w 0x2a540668037005e 0x48433940178eee 0x2a5400b894b019e 0x1545ee40178eee) (w 0x21fa069c141011e 0x2a5406680170822 0x15e43bc40178eee 0x117400b86b4819b))) (q (q (w 0x50c15883df0df2 0x2e4316871a802f 0x206040806500d2 0x3940df85a910fd) (w 0x50410e8c3f01a2 0x30c12d808100ba 0x30fc07a421d8eee 0x47c5ee8bd9159e)) (q (w 0x30c12d821d0212 0x6ec077421d8eee 0xa5414b8bdd13b2 0x23410e812f08fa) (w 0x2f64407421d8102 0x50405c811d0246 0x20410e805517ba 0x6ec2cf40818eee))))) (q (q (q (q (w 0x2f7440780ef0b86 0x15405c811d0246 0x204049808f01a6 0xd6c10482c48247) (w 0xdc25a877d0ef2 0x21644dc85390f02 0x9b40da81c300be 0x276409380f10376)) (q (w 0x1745c780bb198e 0x1db45ee80b90e36 0x1b403280690e8e 0x1dcc040812300c2) (w 0x2063b4877703c2 0x2e402e8b8f13b1 0x50c040802b005a 0x79437c405d802e))) (q (q (w 0x9d436c405d80ba 0x17cc066408180ba 0x83c3c083bd08da 0xe041dd860f0a02) (w 0x5543b98a490b2e 0x5c0a187770ed2 0x5e040805d0db2 0x1dcc36c88e70bbd)) (q (w 0x1ad43b4815702a2 0x52c3b4405d802e 0x5c35a805d0df2 0x1604134861a802f) (w 0xdc3a385b50ece 0xefc1e5877d1526 0x239c2438b9f070a 0x5ac219829104ae)))) (q (q (q (w 0x1b640d887830ee2 0x1ad40a18017028e 0x1da40a787730296 0x1a1202ec7770df2) (w 0x21fa040c2b9079a 0x2e7c1df891f1526 0x1b640d8816b11ce 0x1ad40a18017028e)) (q (w 0x1da40a787730296 0x17602e87770df2 0x50c091cbdd01dd 0x52c08e80d28297) (w 0x1740a1808f00aa 0x2ec4a5871a81a7 0x1540a1811d823a 0x1540a1812300ba))) (q (q (w 0x11f45ee412380ba 0x1ddc07b80ef109e 0xa6a077c05d0286 0x15ec3c040f783d2) (w 0xccc06883cf006e 0x1ddc0958141109e 0x17aa0b5c05d0286 0x172c15f877b066a)) (q (w 0x2fb407a843705e2 0x4240858bdd0ee2 0x3dc3b3828502d6 0x21bc12d877d0ed2) (w 0x1dcc07780c30182 0x48c04681ff0aae 0x50c3bb80d306aa 0x34e02e80170f06)))))) (q (q (q (q (q (w 0x3be03280690e35 0x1940a540f58176 0x17406980f501a6 0x23c12d8c3e81a7) (w 0x1b41a640f5811a 0x17c40b281270442 0x249407a80ef020e 0x21643c0805f0aee)) (q (w 0x50c3bb83f70806 0x34c07580e900ba 0x17c412281ec8247 0x3a40838141199a) (w 0x5c0a1877701d6 0x21a074c0d300ba 0x23c07a884f03d2 0xae407480ef011a))) (q (q (w 0x3ac02e81430eee 0x102443f408781a6 0x48c3bb808701d3 0x21c02f80e8810f) (w 0x21e091805d0eee 0x50c5ee811d01e1 0x3a602e8055010e 0x2345eb80f71999)) (q (w 0x50c5ee80650212 0x3a4043805d002e 0x8da075c0d301c6 0xa145f688790332) (w 0x269c0a087670216 0x21bc12d89d90efa 0x23c0ff81bb06aa 0x5c3c18777011a)))) (q (q (q (w 0x18ec07480d304ae 0x50c07580f10186 0x2ec077805d010e 0x21c0a180eb01e2) (w 0x49a043c76900ba 0x3bc2ce80bb002a 0x50c3bb857701a2 0x34e342841300ba)) (q (w 0x2ec03680f3024e 0x63c13880ef0196 0x1e0402e81430eee 0x32c06980f281d3) (w 0x49c12280ef00da 0x3a44ec80c1199a 0x1e0402e81430eee 0xb4015805d0172))) (q (q (w 0x2d1a069c08700fa 0x1dec3be84f50602 0x3a60f7891d0a6e 0x134c04d8a590ef5) (w 0xce41d483930efa 0x20446f80af0c22 0x93411f80f30d0a 0x3a44ec826b0c66)) (q (w 0x10cc57684e10ee2 0x1db46668127050a 0x32c05d87470ece 0x3bc032806d0172) (w 0x50c3bb80d30ed2 0xbc02e80170f06 0x214030802d0056 0x155c043807d0106))))) (q (q (q (q (w 0x24203ec05d0eee 0x276415f81e90666 0x106c249824d088a 0x2e342c0893b0eee) (w 0xdc23e805515da 0x3840688bdd0196 0x50c3bb80b90282 0xb4015802f00ba)) (q (w 0x2f72040c07d010e 0x2e40a080e1198a 0x21c015805d0286 0x2822015c08100fa) (w 0x1da40ab877311ce 0x135203ec02b0d6a 0x1232040c4f50602 0x1de4040877b0b02))) (q (q (w 0xdc3a380630b0a 0x1dc410a83550eda 0xdb417482f51142 0x11243be8c4705e6) (w 0x55c3b98167051a 0x1e0c0a187770ed2 0xac35a805d002e 0x1604129407d80fa)) (q (w 0x21cc2c2877b0ef2 0x59c06e877d006e 0x1da43b381570ee6 0x1e0c3bb8021003e) (w 0xac35a8bdd002e 0x1f405d871b0e8e 0x106a00fc76d00ba 0xff420783ab0aea)))) (q (q (q (w 0x55c3b98a09041e 0x48408587690456 0x50c5ee801f0282 0x30c01586b5002e) (w 0x17403e80bb0182 0x1242c085ee803f 0x15dc2384021808e 0x121c4d983cf0f02)) (q (w 0x840a080e501c6 0xdc1d585850ef2 0x225c03e80bb0186 0x1df4439877b0212) (w 0x1da40ab877302ce 0x50c02e87470eee 0x1ad400b87830ece 0x222c14640218056))) (q (q (w 0xff40688483090e 0x1da40ab87730042 0x1ad402e81430eee 0x7e3b6801f0056) (w 0x30c3bb88c71439 0x8600f805d00fa 0x231c010889b0519 0x1f406181430eee)) (q (w 0x1ad429f801f00ba 0x1ddc423401f8056 0xae10f841a8043 0x50c023c38110fd) (w 0x17602e8777033a 0x17435a81510ed1 0x344202ec01f0db2 0xbcc4d0407d89d6))))))) (q (q (q (q (q (q (w 0x10cc14688dd1542 0xd544b884830d12 0x17450887728103 0x11a02ec01f0db2) (w 0x11e3bb819d02d2 0xf744558399118d 0xfe41b388468107 0xb7c3ad80831312)) (q (w 0x20e3bb887f1062 0x49c3a380b1016d 0x2e457083370efa 0x1ddc0ae802101ae) (w 0x1da413080c900ba 0x301c4c483e70db2 0xf9443f83f90eee 0x18c163408590fe))) (q (q (w 0x1d1c4b1877b010f 0x1d9c1aa87690a3e 0x1ddc0ae802115c2 0x2141d087710d6a) (w 0x83c041876d008e 0xfe43bb8c071062 0x9f4150408590fe 0xcdc095876904c2)) (q (w 0x1740ae80210172 0x26241a486430c4a 0xb041fc8777180e 0x21fc042883105ae) (w 0x86041876d0602 0x574041c0b90281 0xc3c38d40b180c2 0x1dec0108771021a)))) (q (q (q (w 0xf543bb8c07041e 0x21416b83d90162 0x1262010c87f1062 0x107c2388b7b0a1a) (w 0xfcc04283d50042 0x21fc418898907f2 0x52010c20f0eee 0xdb4042c87f05be)) (q (w 0x120c243828d0892 0x82058c15d0eee 0x1da2010c0b111ce 0x89404d877b1112) (w 0x115c3c1805d0ece 0x21a41bc83350efa 0xfec4c98405109e 0x88c1aa80470d6a))) (q (q (w 0x2c63bb815d0042 0x1dec040820b0e8d 0x1e0c02386b50136 0x120c147877d0bbe) (w 0x2c43bb815d0446 0x26cc2a7851b0042 0x5401b85850ef2 0x177c241828f03aa)) (q (w 0x1ddc01081f50162 0x123418d404782ba 0xdc2c28779008e 0x75417982e9002a) (w 0x7d40588483051a 0x1ddc0ae80210446 0x83c2ef807c808f 0x5740108223008e))))) (q (q (q (q (w 0x130c20640218eee 0x23742d840478972 0x2c44142807d8c3a 0x1554214878309ea) (w 0x6ec233408180ba 0x106426684668163 0x20c41fd8224816f 0x3260078c8a8183)) (q (w 0x1a6c2b381e91565 0x1e3a065c5150322 0x34e3c286fb029e 0xf7206ec2eb1691) (w 0x3860478abd05f2 0x2c8200bc583002d 0x160c02e40e381aa 0x3a60aa870481cb))) (q (q (w 0x4c40748bf30f51 0x1ddc30a80cc81d3 0x3343658830819b 0x1e043bb844b089e) (w 0x17fc052859c819b 0x1ddc075c54b0482 0xb5c34c848e81df 0x3bc1d0877707ca)) (q (w 0x3c606b85650c0a 0x13407881110e35 0x3c61d08605085a 0x2b1413b85550055) (w 0x1e0c02e87670516 0x76437c86a501f2 0x10cc1d08aed10da 0x1dcc17086610bb6)))) (q (q (q (w 0x1db43bb80f112ee 0x1dea015c05d07ce 0x1e0c4eb8831083e 0x1d1a07ac77d0912) (w 0x3343bd84e30396 0x19d4077848901ea 0x25dc3b982e10cae 0xffc02e83e70eda)) (q (w 0x1d9c3bb80f10056 0x4ec35240cd8efa 0xacc60780cd05fe 0x3c41d0877d0056) (w 0x1ca43b4402b8eee 0x10cc08586f90c22 0x3c44bb877307ce 0x40a066c7670eee))) (q (q (w 0x2164308876903fe 0xe8406685e515fa 0x1dcc23a86610c4a 0xf9c02e877712ee) (w 0xae01580f10866 0x1674066c0d502f5 0x1ddc0778427062a 0x3d636f802b01e2)) (q (w 0x111c4ba811102f5 0x3bc2f086df01ea 0xac0788777109e 0x3d6089871a8057) (w 0x1834247855b1316 0x1b5c2b280ef0742 0x28c07a41038056 0x28e01586d70aca)))))) (q (q (q (q (q (w 0x28c22383190199 0xac36b856501de 0x1df40d4875c8147 0x2b1435388a31752) (w 0x1b5c219805d0b66 0x266c3b981030eda 0x1e0c57686f90516 0x3bc24782cd10da)) (q (w 0x3c43bb802b099e 0x1e042c78768819b 0xa2c066855501b6 0x10cc1d0805d0ece) (w 0x2bb437c84ad0dae 0x21b43c1899b0ee6 0x133c077848f059a 0x28c07887770056))) (q (q (w 0x16b468682de8057 0xda051c19f0efa 0x1ddc2c082df15fa 0x6bc11a8292819b) (w 0x21d461a897d03be 0x1984312835b110e 0x3be170865b1232 0x1e0c06684fd0235)) (q (w 0xb84055876881e3 0x15a42e2877d04fa 0x118402e832b065e 0x3c43b68b670157) (w 0x1dcc08d83e718f6 0x1e0c3a380cd041e 0x23ec61240f185be 0x1db41ae806308f2)))) (q (q (q (w 0x67c63d84a502a6 0x1df207ac74700ba 0x11e423483550422 0x81c15186231146) (w 0x17144ec827d0ed2 0x1742868b1912ae 0x1d1c15c80f508c2 0x15a463d40f58f06)) (q (w 0x1dcc1ad877d0a26 0x40e1aa80cd041e 0x4362bf815318f5 0x33415c8309033e) (w 0x47445e8c78823b 0xb7c1aa81030eda 0x67a081c78303b6 0x21bc08682d11452))) (q (q (w 0xaea086cc7b0572 0x1d1c2868b190156 0x9f43c940ab88c2 0x30042a185410606) (w 0x2ac3bd8c210602 0x4343b6815b04fe 0x31ec2ed88ad0cea 0x40c23c86610cae)) (q (w 0x100c07a86b500be 0x1d9c078877105be 0x1dcc3bb805d07ce 0x1e0c2308747041e) (w 0x2ae0ed80cd0236 0x23e4078c3b3068d 0x198432b806311aa 0xd541be84790d6a))))) (q (q (q (q (w 0x14243b681ff0ad2 0x1a0c051885511c2 0x1dcc02e83e70efa 0x2ac3a380cd041e) (w 0xdc63d857f05be 0x71c23540a38b02 0x12e425a819703ee 0xd6c3a381ff1532)) (q (w 0x174170866111aa 0x6dc1d8897c81eb 0x1840ad808d0ed2 0x1da2081c35b00ba) (w 0x1741f384b912fa 0x7ec1048768823b 0x3d408184b5032e 0x198446a87470566))) (q (q (w 0x3d619b805d05c2 0xd1c030815b0105 0x3d4160888d05ae 0x33408d838d023a) (w 0xdc2018c7b0e8e 0xd0429282df0b02 0xb8432b88f906b6 0x174051820f0ee6)) (q (w 0x6dc25a408387ce 0x25207acabd011e 0xb0425a89e9036e 0x56c07a80610982) (w 0xd6c159805f023a 0x65204ac3e700ba 0x13fc01a8053040a 0x1e403d8abf05ca)))) (q (q (q (w 0xfa4105869700c6 0x246404180950d6a 0x196c46a85e311f2 0xd6c17086610cae) (w 0x46c08b805d07ce 0x334192820f0ee6 0x100c2c580ab0e8e 0x28c16f8581006e)) (q (w 0x2bfc5ad403598f6 0x82c33084b911aa 0x18435a846907d2 0x1741f38cab021a) (w 0xae410787730eee 0xdc63d8747019a 0x1da2029c0a30b02 0x196c3bd89190d8a))) (q (q (w 0x1db41ad82e1006a 0x1741f380a300a6 0x2ac3a3820f0ee6 0x14e11f822c806b) (w 0x22e203cccd91171 0x46008872f02ae 0x1ee3fb89790f6d 0x1f82041c3fd1525)) (q (w 0x2560c9866f0b9e 0x25604a85830eed 0x29aa051c4331751 0x2ae04a81d710e2) (w 0x1294331898300b5 0x260c1ce82be819b 0x253c49a8703033e 0x7604a801d096e))))))))) (q (q (q (q (q (q (q (q (w 0x10e021804d024d 0x2cea03dc07b0d79 0xec0b840f5883e 0x2544a489348207) (w 0x231c1de89a8821b 0x266c52e411b812a 0x5846238487090a 0x47604a80a701b2)) (q (w 0x48608d83d7133d 0x46c09089350239 0x1e1431c87b68237 0x1bf43d487af0f62) (w 0x4862128b8c823b 0x48e08d85890ee5 0xafc4098a071551 0x10cc1cc86cd1012))) (q (q (w 0x10742c180750b0e 0x12ac30d88ad0cea 0xe620a5c0950726 0x2ae05581518b06) (w 0x1fd4405814b101a 0x38c18a83170616 0x48c01b83d707b6 0x1dcc3d486e504ba)) (q (w 0x1862091c2ff0236 0x2614024814b8b0e 0x5444a4416186a2 0x35c1eb83db02c2) (w 0xda0a8c095014e 0x5460a881618b12 0x10dc3ae80df0f05 0x1944451841d08f2)))) (q (q (q (w 0x188c491800282cb 0xd541bb86b502ca 0x1bc18a83510ee2 0x35c1eb83db0e36) (w 0xbfc05383930682 0xc842c0839c82cb 0x1c4012810d0e06 0x59401b80d916d2)) (q (w 0x54609180a702a2 0x43438183bd0349 0x29c06c8071004a 0x97436a410d812a) (w 0xf6c2d289150e36 0x98408680d707ae 0x436053815104ae 0x1da41ed80ab0e45))) (q (q (w 0x4343b48161021a 0x43612982248157 0x29c06c83af004a 0x2ac18b87550626) (w 0x1bdc0a5871a82a3 0x19940a880d70297 0x29c0558313062e 0x35c053814a8157)) (q (w 0x10d43c0415187ae 0x20fc0b3c8f102cb 0x68c0da8adb00ea 0x108402d83550006) (w 0x26140668b53033e 0x2a6a02dc06f094a 0x191c0bf89710d1e 0x21bc17986c11096))))) (q (q (q (q (w 0x25463d883106aa 0x31ec1cc82bf06a2 0x16c23d85dd105a 0x1bc18a83170616) (w 0x35c1eb83db02a2 0x16e04a80ab0246 0x8c112801d150d 0x29c06c802500e2)) (q (w 0xeaa00ec05b16d2 0x432055c2b9060e 0x9400e8313075e 0x29c02d80d90046) (w 0x60c0c38626803b 0xc4c18b83af030a 0x7406880cf014e 0x169443f405b812a))) (q (q (w 0x95c1418212819b 0x1dcc37c87670872 0x16244698b81019a 0xf0c1e081370086) (w 0x19941d783ab0642 0x2ac09080370236 0x16c053801d01a2 0xc542c4871a80b7)) (q (w 0x344067803700b6 0x2d3a00ec0a7003a 0x7404a813b027e 0x238c297856e80b7) (w 0x2c24115893b0316 0x107c04d81770942 0x11da055c2b50bde 0x1bc1a783551346)))) (q (q (q (w 0x1e0c38d843709ea 0x1a8436687730efa 0x21f45c085890c5e 0xad41e082dd0156) (w 0xdc5c683af0756 0x46c05383db004a 0x2a7402d8665003a 0xe643bf401d803a)) (q (w 0x16242c380370c32 0x174053817b0b06 0x582012c095003a 0x7402e802501ae) (w 0x8341e18042804b 0x17a40748371053e 0xf6c1a983510e06 0x740a1811b16d2))) (q (q (w 0x9604a802500de 0x17401280d102c1 0x124c092401d803a 0x10e1d68014804b) (w 0x16e57c80950a65 0x22fa053c095057d 0x25442c40cd812a 0x36604a88c6819f)) (q (w 0x2782086c0951311 0x2544d8411b812a 0x48e04a886a8243 0x11c20a8c0951445) (w 0x254290416b812a 0x3604a800c82ff 0x12f20c8c0951469 0x25453c4193812a)))))) (q (q (q (q (q (w 0x66604a8afc832b 0x13420cec09514e9 0x25442741a5812a 0x6be04a8aec8353) (w 0x17f20d8c09509f1 0x25420441b7812a 0x75604a851e8387 0x12420ebc0951685)) (q (w 0x25454a41d9812a 0x78604a887a83bf 0x2bd20f2c095169d 0x2545c841ed812a) (w 0x83604a8628840b 0x2e52107c0951291 0x2542ce4211812a 0x85604a85ec8427))) (q (q (w 0x2b8a10ec0951955 0x2545354221812a 0x8b604a87ca8447 0x266a11bc0950c29) (w 0x2546034241812a 0x93604a828c848b 0x173212dc09504b5 0x2540e64261812a)) (q (w 0x9a604a83ba839b 0x21ba135c09517a9 0x2542f8426d812a 0x9de04a866a84eb) (w 0x1dfa145c0951815 0x25432f428d812a 0x5ce04a81728523 0x1ab2149c0950d39)))) (q (q (q (w 0x25440f42b1812a 0xafe04a84f08577 0xe02162c09509bd 0x25429d42dd812a) (w 0x2604a800885cb 0x91a175c0950fd1 0x2543204247812a 0xc1e04a86b685eb)) (q (w 0x1b2a185c0950d7d 0x2542de430f812a 0x4ce04a81328637 0x8c20fcc09503f1) (w 0x2544324231812a 0xc9604a84c68643 0x23aa0e7c095039d 0x254101432f812a))) (q (q (w 0x7f604a81fc8407 0xd62117c095045d 0x25414f4353812a 0xa3e04a828e853f) (w 0xcf2128c09504a1 0x25421d433d812a 0x7d604a81f486b3 0x3aa1b3c09516dd)) (q (w 0x2544bb40eb812a 0x183400e8ca6812b 0xdc6007878686db 0x21541c0c19906d9) (w 0x107c57c830e870b 0xb443a582228753 0x6da111c31306da 0x1ef41aa86bb02c6))))) (q (q (q (q (w 0xd24426834300c6 0x8da0dbc2a9054e 0xca4257844f034a 0x256c26e84f30b7e) (w 0xaa421481b70c7a 0x34bc3e487b9055a 0x1f0c3a682090f0e 0x71c5bd41b786e2)) (q (w 0x1f2425985d5014e 0x1f042e484bf083e 0x1f1c3d08209036e 0x1f0c08185830afa) (w 0xd043c3874d06e2 0x6dc2c487ba836f 0x71e1fd836c836f 0x54a153c76116a5))) (q (q (w 0x1eec1b683f50082 0x161c2c1858900ea 0x54e0db87b90206 0x107c1b6852b0519) (w 0x676225819c836f 0x94626583a904a1 0x10a43668aef0331 0x60645481808553)) (q (w 0x46e186811b0859 0xb441b683f30245 0x54e0a9876a855b 0xd0e20f80070b19) (w 0x154c2a382b703a9 0x123420f82b50942 0x2f042d38536856f 0x1ac405381d506f2)))) (q (q (q (w 0x12341a182b70756 0x125215bc005000e 0x11142cd80a70656 0xadc2a684c903ce) (w 0x94c24681b9083e 0x16dc24040f581ea 0x2c1d5858c8373 0x29c16582cd063a)) (q (w 0x3d420f8b7b0bde 0x12842a3868c83cf 0x158a15bc41f03ce 0x135c0138175062e) (w 0x107c291818917ea 0xc7400282d8804f 0xe7c1cc80271176 0x2dec18785ef0712))) (q (q (w 0x79c24e82b501ea 0x1632013c2b7083e 0x9e0138175883e 0x2c18e834b0aa5) (w 0x3d45bd85ef004e 0xa62013c41f03ce 0x90c240834b072a 0x254c28784310b86)) (q (w 0x79c250849d004e 0xe242f78b7b061e 0x305a013c0f5083e 0xe2c05385970862) (w 0x79e240824305d2 0x12742db80150a39 0xe7c05541e783ce 0x29c06684310be6))))))) (q (q (q (q (q (q (w 0x107c0f382d50596 0xc3c283802709ce 0x29a055c0f50a1a 0xfc425081b905d2) (w 0x107c286830f0156 0x36412c40ab81ea 0x79e1ea8bbe8373 0x28e417b82b30902)) (q (w 0x3d4055845f0372 0xc2405342b7883e 0x236416143438596 0xd0c17b82b70b8a) (w 0x2ac22f809b009e 0x2ae01380f5083e 0x5ac512859b0ac5 0x3d420f81e7080e))) (q (q (w 0xacc0f3c4810156 0x6e41a18a3905ee 0x6e604d80f5083e 0x127451c834b0901) (w 0x26c0dc82b90a56 0x154a0dcc0f5083e 0x15b41bf42b7883e 0x12742a788bb056e)) (q (w 0x107c15a82b90a56 0x9c0dc84e70156 0x107c0c588e2856f 0xcd40f342f78456) (w 0xadc0dc80a70672 0x153c3d2821083cf 0x107c1598ad305da 0x6e427380ab01ea)))) (q (q (q (w 0x25a2013c2b7004e 0x107c05383351612 0xadc0dc802703ce 0x2ae1028a24804f) (w 0x14da07ac0150551 0x348462841b984b6 0x75a0f3ca670626 0x251436d42118746)) (q (w 0x19843128759054a 0x27ac18742b78b82 0x2d8a176c41f0dae 0x32121a1c0a7061e) (w 0x23cc63e8aab086e 0xc1458f85368693 0x96417f83490286 0x2dec0ea85090136))) (q (q (w 0x153212cc027083e 0x334c2e243498b36 0xd240ea82590a0e 0x6841c983a10086) (w 0x123412983e50032 0xf9c2a2830f043a 0x2b6416b8b610d62 0x6620f8005000e)) (q (w 0x2fdc15982e71779 0x143404d83090652 0x107c23f82ed0686 0xe94369816a8087) (w 0xbda0b5c41f0016 0x31fa0d0c22b092e 0xacc0d085610316 0x107c2c683990686))))) (q (q (q (q (w 0xf820d0c01902d6 0x75618783430732 0x26c0ea85090341 0x640b58177009e) (w 0x13e20f81d516f6 0x16341ea86ab0d51 0x6400583111676 0x10c027841f03aa)) (q (w 0x68c0c487c48137 0x4d4161865d0452 0x13c04d8177074a 0x107c0ea8b7b0032) (w 0x56c25340438086 0x26e48b868a809f 0xbaa09ac55507e1 0xccc033409b8136))) (q (q (w 0x33220b5c01508ca 0xb5c12941a184da 0x1fb200cc0190046 0x8e2c480290c2e) (w 0x7563f685890ef9 0x8763ec8b9b1069 0x57e0af806d0281 0x1d42c184030c2d)) (q (w 0x9663be81d504a7 0x10a161c5830045 0x278c41642e781aa 0xbae0ea86e3074a) (w 0xbae17580d503a9 0x3540a081430585 0x7563be810703aa 0x1ec438681470585)))) (q (q (q (w 0xb0e12c86ed0efa 0x8c16e8c8f1019 0x1df412c858300ea 0x2c00382eb00e6) (w 0x1e6416181d50272 0x9ac22c84848047 0x7560a9848a80e7 0xe212cc1530c55)) (q (w 0x54c0be403982a6 0x66e0a9819a82fb 0x22a0a9c1530a05 0xa3c197408b88de) (w 0xb0e2928526851f 0x1e5a118c3730461 0x1e143cc879f0232 0x1fcc68c877c8233))) (q (q (w 0xdc2c488d30c5e 0x257c01880f285d7 0x792018c3bd0786 0x8920f2c06f062a) (w 0x792176cc7b01d6 0x313c5be41e58226 0x29ec0f2817b03ca 0xc261d0842c85ef)) (q (w 0xc9a188c2070a2d 0xc561b48509130e 0x28a212cc2590ce1 0xadc3b443278352) (w 0xca63c1805d0ee2 0x116a1a1c0d506b1 0xa94170823505c6 0x8d630d86570546)))))) (q (q (q (q (q (w 0x10dc2d7889d08ed 0x2a141aa878309e6 0x15540dd84190bf2 0x1a0c3508a2108ce) (w 0xfd41dc42a58efa 0x8a41e9841a8693 0x1c440a286ce8453 0xd6620f88e28697)) (q (w 0x29a1b8c4030d5d 0x1d402e4379859a 0x17416b810286ff 0x1b1c0ab88088713) (w 0x100c03a41578f5a 0x35c02e838907c6 0xe2e081805c8713 0x24e04983370119))) (q (q (w 0x174c1cac3fb00e9 0x9540fb43a380ba 0x108c32988d50bb6 0x1fd44068c1d0412) (w 0x6620aac1cb02aa 0x1d413e87b7053a 0x176c4aa8279035a 0x1e9c5ff86530c9e)) (q (w 0x72c0aa87a30f62 0x4c43cd8383001e 0x78402e80030746 0xe4c1c480f9027a) (w 0xf941d080430ba6 0x4c607280d705ae 0x1a402e83950bd1 0x35c0a181310282)))) (q (q (q (w 0x1bf2098c5d30712 0x51667b86b9028a 0x842098c1310715 0xd2a088c0d50222) (w 0x8bc10282390aee 0x121c22181cf041a 0x1140a184831366 0x10ac67b88b882ab)) (q (w 0xfcc086809504d2 0x270c088813102aa 0x11204ac1d701a2 0x13a431b81470106) (w 0x4c404a81130216 0x3941d040958222 0x3940754095812a 0x556088813102f6))) (q (q (w 0x6b606880e50425 0x166411b82f9011d 0x113422881af091e 0x160c18480eb021e) (w 0x17a4032805500ba 0x2540a18155035a 0x19403c872e821f 0x3a40a680d10282)) (q (w 0x50c0888131021e 0x1e449c410f812a 0x25408781130216 0x1cba04ac1310222) (w 0x43e074813104a6 0x174087825300f1 0xd3a03cc0e90262 0x3c622410f84da))))) (q (q (q (q (w 0xbc053833f03e2 0x115c03a402f811e 0x1c2c119871282ab 0x2fac0a781050076) (w 0xcd4277815500f6 0xbc445825b014e 0x1b740b5810f01ce 0x34c04a85910b06)) (q (w 0x12c01f804d00ba 0x53403c80650282 0x39e0a180e901a2 0xcd427781550ab9) (w 0x5ac017888b014e 0xc04a810f0b06 0x12c01f804d00ba 0x53403c80650282))) (q (q (w 0x39c0a180e901a2 0x160c36e402f81a6 0x3a4068805d005e 0x160c1a48074805f) (w 0x78c02b403f80ba 0x154068805103a2 0x12e084812d00ca 0x34459c808b0e45)) (q (w 0x1741908102809b 0x9b4033829e80a3 0x15e04a8051009a 0x23c04881bd0065) (w 0x19e08482728067 0x118c33483330065 0x1540338015002e 0x50c068804d00ca)))) (q (q (q (w 0x160c17340178262 0x1b8417d404d8fa2 0x13419f81ef0536 0x28404f8b271952) (w 0xaac09581270496 0x22c01988b9027a 0x1740988143167a 0xfc02b8017025a)) (q (w 0xbc02f82b3012a 0x1e6083862c809b 0xa6c2c1817300e9 0x34e02e8143025e) (w 0x20bc02181cb0ca9 0x22dc16d8437050a 0xdfc201855f07c6 0xc098817b1172))) (q (q (w 0x5ec39582b3026a 0x50c02f807902f2 0x2542c18131025a 0x17c03c871f00ba) (w 0x15c098812d0286 0x16e42c183f081cf 0xa6c5bd8323067e 0x61407380f90256)) (q (w 0x5ec0bb818702f2 0x254098814300f2 0x17c096805700ba 0x5c02e804d0556) (w 0xbc04a803f00ae 0x1c7c03c879a809b 0x47c2e240e78286 0x34bc03088b70282)))))))) (q (q (q (q (q (q (w 0x30540018209058e 0x60c31884ed01a6 0x5dc3928187030a 0x50c39588b902f6) (w 0x4b402e80950262 0xbec11987b681a7 0x5bc04f83830f46 0x9f44bd8b3d0116)) (q (w 0x185c1d2834d024e 0x41c04e80790046 0xcd407380e501a6 0xd54199832b04b6) (w 0x4c40a1805f009a 0xfc02b8017025a 0xe92026c02f012a 0x17405389c70b06))) (q (q (w 0x39e4e380a681a7 0x76405382cd0205 0x34c39588b90116 0x4b402e80950262) (w 0x25401f8057002e 0x34a00bc04d005e 0x4c4096872f007e 0x34ba026c02f002e)) (q (w 0x202c40981eb0fc6 0x10c125809f05f6 0x1e404e812702de 0x5430b83a5069a) (w 0x41c026805f0b06 0x4c409680510e5e 0x1ea43c7805d012a 0x50c01780170006)))) (q (q (q (w 0xaac144829e809b 0x344071813f00ce 0x17401f8017009a 0x5e01780950286) (w 0x33a01fc10919f9 0xb441d2819f064e 0x55c4f18b5306da 0x1362f481310b0e)) (q (w 0xfc098872f003e 0x7e0a185e901a2 0x7c02e804d06c5 0x3440988143007e) (w 0x41c2ec401f8bd2 0x4c400881310286 0x52026c5e901a2 0x1d200fc01f01ca))) (q (q (w 0xa6c006858306e2 0x4ac125805d03de 0x3440a0803d024e 0x42404a801f0bd2) (w 0xbc0a18017009a 0x174154807480a3 0x124028833f071a 0x50c0848141007a)) (q (w 0x7c02685e901a2 0x15e00b8095005e 0x3dc03a8a850205 0x49c095824b00ba) (w 0x124028833f071a 0x50c0848141007a 0x7c02685e901a2 0x22e00b8095005e))))) (q (q (q (q (w 0x15c33f82650ae1 0xcfc1c6808b15de 0x92c024800b00a2 0x50401e81270256) (w 0x25400f85e901a2 0x50c00b804d0212 0x161c0ab4049805e 0x29c0ec82cd00a3)) (q (w 0xf409380c30092 0x134084814100ba 0x7c2f480d10286 0xf604a802f002e) (w 0xf841648031014d 0x344098814303b2 0x22f40284031819e 0x4403c8331066e))) (q (q (w 0xf401f805d0062 0x5c2f480d1003e 0x2540988143005e 0x50c1ca89b28023) (w 0x93200bc05d0022 0xd9c24180150a0a 0xefc053401f821a 0xbe06880831116)) (q (w 0x7c01781450089 0x9ac0a1810d0906 0x4404a8143002e 0xb40c38270802f) (w 0xf0c4af839b01e6 0x263409882051526 0x121c06883fd0286 0x121200fc14307fa)))) (q (q (q (w 0x1ed2016c143002a 0x15dc388402f8aee 0x2874122802f028e 0x11467c802d07f6) (w 0xcc4019402d803e 0x4c40a183f9021a 0xb40368649090e 0x1a8a016c01f0286)) (q (w 0x6140c18147039a 0x242409888b9030e 0xdec0868045040a 0x4404a801f005a) (w 0x824697401f802e 0x50c1558482805b 0xdec086805d012a 0x121a017c011002e))) (q (q (w 0x164019403187fa 0xc424383f9021a 0xc60a180650262 0x7c0188375005d) (w 0x32008c011002e 0x106a00bc297052a 0xf7200fc399088a 0x25b4164802f803a)) (q (w 0xf61bd810c8063 0x1cac1588763116d 0x61c0c1820906b6 0x160c31880eb002a) (w 0x1c6c0088075001e 0xc392817b0e3e 0x2d4c01d403f9172 0x1cbc38f817b007e)))))) (q (q (q (w 0x143422b403f8e36 0x2441be882c8093 0x12419481ff0412 0xf9c201819900be) (w 0x1363b4883118f6 0x207404781bf0975 0x7f421b805f0126 0x1b3400d82cf0f06)) (q (w 0x543b4801107c6 0x35c0a0810b03c2 0x1e0a00dc06902b6 0x123c18080ad04be) (w 0x6c0268c210ef6 0xa1c4188769002a 0xec13385dd18f6 0x42c07c81e10006))) (q (q (w 0x1a40ad80d70282 0x9f4196877c8037 0x176c32b827905c2 0x108c3c18653115a) (w 0x1dec4f38301086e 0x641c983bd1842 0xf943b887730eda 0xb5c1f38029006a)) (w 0xc008801b0ba6 0x50408580f903c2 0xfc034815b01ae 0x37))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,46),(4,626464158805286995980201558130),(6,98967590600843),(7,16173719607),(8,1761313),(10,995415378846400626),(11,1139514620849135755),(12,1058472920454586482),(13,67707778705516344468652091),(14,14161666199),(15,1121514519010885746),(16,15100780598),(17,16107331696),(18,41210550801837978404797286696919072882),(19,1058472921126355058),(20,119300971487264),(21,120410952581174),(22,37783101309038718284652591),(23,972895730905170071),(24,1013428677844263113),(25,515043508537341656271311437958),(26,14563565622),(27,1753174),(28,55497419007053436558229603100800909382),(29,15435522103),(30,1013429227600093329),(31,1008924523830001798),(32,69823841881953629843873906),(33,1058472920454709362),(34,123709487775768),(35,111230362932560312025612342),(36,9335174026811630264434),(37,70730093457222598023848075),(39,707147614735442062),(41,12685041779),(45,1085496717980836020),(46,442401),(51,66498742218954119702519947),(53,1139547609419415733),(57,1139534415212970144),(58,2031671),(59,1121525515335147634),(61,16912711741),(62,1445724207648178236),(64,5050926616387071076996054195290160),(66,136354274689230),(67,264946674421302480245042307089),(75,9335174030110903509197),(76,52174511276858908223245567086349860904),(77,9335137998015014060238),(81,12987503185538090393632),(83,14228750536),(84,1139547605325471858),(85,9187491979584224264337),(88,9187523502580579049624),(89,13023964301730452537376),(90,123709555286161),(91,9187564034978769084568),(92,86322065752118),(96,15436882137),(100,16644972599),(101,9335174030110097776754),(102,139103322218696),(103,119311441690777),(108,123709286916303),(109,75264635327072511286501490),(110,127008157278374),(111,1139547611097399374),(112,4361238062473167932601977978077324),(115,968390482211733654),(117,124259512541298),(118,1121523315909451977),(119,1382800026556064457905028199057750219362140188),(120,6775072593529606585026371066912782),(122,76473745654661374050680946),(123,138551150149809),(126,1121520016703488160),(129,1884215),(136,14698602643),(138,69823804979423094368157810),(140,623994323982499126950670753824),(141,4766911016672049768654339180806282),(142,623994323983093654879518326816),(144,132506252378321),(145,977397681265098894),(150,86321730297995),(153,75264155635162102235725938),(164,8523418199580179275890),(165,7969961827571663454342),(168,75264635363109005894017224),(169,37480722275694266527842348),(175,932329795529916561),(176,1753143),(178,614052415218981403631745884192),(179,74957570217160815134760992),(182,10847144912192706764806),(184,1884218),(186,1058472920119132274),(190,155186539809358292502740654338078587346978),(191,76171514199766513923891408),(192,517287690242628605853346771535619414253600),(198,73753072219680453824766066),(200,76171514199766512648708300),(201,76171514199764863985320051),(202,9335174027361318961352),(204,136903762043084),(205,2535581007247792759326507889188896),(206,626472924366164547869290889416),(207,15705333875),(208,1058462474557333643),(209,11275657350),(210,9335174018015335997554),(212,14832836817),(216,9335174031760506552529),(217,1121528814205984994),(219,1058472920455176306),(220,1085497266796888209),(225,136903761952921),(226,128103306305670),(227,1121523315909517519),(233,1085494517682487497),(234,1823976541990764550),(237,1753203),(238,9187564043225575850098),(239,139103053611165),(240,968387729405624455),(242,14698537099),(243,76171182131347190535807111),(246,76473081472792229632860314),(249,91282754466637057448337422),(250,15101288605),(252,9187564043223227007144),(254,1121514518407086194),(257,9335174024612942643314),(263,132505379938511),(266,9187564045425673101426),(270,827016490425814930981164548110),(272,986399382491603098),(273,8892389116448727556303),(274,1884374),(275,1121528812594897041),(276,1121511768084078706),(277,12081062034),(278,1085466478256726161),(280,75264524637605817912795250),(282,4594116865210905763658227894359473756846702624),(283,69823546729544850863652978),(284,5050914270538354700687120524247155),(285,4888575735318684794046332956573725),(288,123709890977992),(289,139102986346675),(291,8892371096552592826482),(295,547216649050131726051156869168),(296,75264524660127114853007474),(300,1625854446699905096),(301,132505379938449),(304,139103322177681),(305,12986944727088460570656),(308,123709823811729),(311,8486475169637500330190),(314,537329149327595157081480634511),(315,9335174030111171772494),(317,8855364976076176875535),(319,66498926686394856798036107),(325,98967590600871),(326,1040455773166665935),(327,1121528813467205789),(328,626472924403044525217693245554),(329,9335174016363585175666),(334,1139547608681250930),(338,41376907140259990364958654236685942816),(339,9150666051479267893455),(340,9335174030110165229682),(342,1040455223410811022),(343,1085491219147604110),(347,376371554453696786979661152288),(349,9335137985368885264541),(350,75264487744117670493724786),(351,1085495068377948360),(353,111230473617463475878625327),(354,9187564045425673248975),(355,264946674421302480245042307086),(361,127558852821169),(366,1121520013012082833),(367,2031731),(368,12987016787981637378080),(370,9187564045424532250829),(371,1058472920454684786),(373,76171182126836988804464672),(374,15436890331),(375,109412682498185),(378,76473745564587181741637746),(379,8670960626971927199878),(381,1139547609016713330),(385,11585037196439035723823),(386,7564079388915934544008),(387,76171514199764863985188979),(388,990912328974418034),(389,1040451924875460722),(391,1058472920589369458),(392,11142189240628413808657),(394,132506923425997),(397,9335137998015416565948),(402,1058466323519627468),(407,1121528813467697312),(413,13577312604387052888081),(414,9335174015815440072885),(417,127008291610771),(420,136903627808882),(425,75264524642104469267742834),(428,1058473471284412530),(432,1121528813870252205),(437,76171182126839191989092416),(438,127008090284239),(444,1040449725651321031),(448,1121523315238363340),(450,1121528813870309583),(451,4169432591649756012561),(455,1008923428546789520),(456,72543814313632103021019278),(460,118211795902578),(462,120410819158130),(463,117112149532786),(464,120410953375858),(466,118211661160562),(467,120410684416114),(474,9335174029561348718773),(484,940939013525403961419945697309),(522,75264524642103368145567896),(523,9187491979034468393074),(524,1121528812863619241),(527,129208120270962),(528,134705409843314),(532,139104933027954),(536,139104664330354),(538,36574175444396339576037408),(546,136905641074802),(554,1017933926604423282),(555,1139547610761887858),(563,1121523865060966552),(569,9187564043226247241842),(574,990878239617589387),(583,15705358563),(589,76171514199764863649734771),(591,27808651491859996669722653),(593,1032495794575179479080858001434),(608,34155733468823776454246414),(615,986407080079966322),(624,995415378242396298),(626,132505983983665),(637,11843296142911737389103),(648,1121528813870399656),(652,7969961829223548485800),(657,1135039063399170220),(660,7464550728467797728579036809797680),(670,240187873635531824351873859613),(676,1121528813870096557),(680,9298280537015010918515),(687,1139547610090455154),(691,1139547610761625714),(692,1121528814205984976),(697,1139547610493157490),(711,37783396411922745173442592),(713,1621353596187115559),(714,139102986330258),(721,1139547609687883890),(725,8338910223695174844530),(736,12987070831177367224352),(740,1139547610694869106),(743,14161445043),(744,1121523314835660934),(745,127008090284167),(747,279807093454649707523289243680),(755,75264635367604908268863694),(762,1139539913106628796),(763,1139528917520367730),(764,9335174030110903435433),(769,8634067138824910782578),(771,9298212941231439978587),(772,9335174026808475754610),(773,9187564043225642999922),(775,132506252443793),(779,118761685409906),(783,1139547609620979900),(786,3547457),(794,130868618297737561342558240),(799,16107610289),(802,1139547610090717298),(803,1139547610493419634),(805,11142342363015744405542),(806,3416411),(814,1058473471284396146),(819,11585118278274758623261),(822,1080977166776803382),(827,2973999),(832,70730683825120790760251596),(838,1121520566325100658),(841,9298244509318241714379),(842,139103053766856),(848,1121530463808970968),(857,114363102478351),(865,1080977166776803392),(868,1058472916428152946),(870,1139547609688113266),(881,16107069552),(903,9187491977384999256209),(907,1139531116678127770),(909,80273610948662),(922,34156139261156903793066016),(925,37782879876059936313393181),(939,129206576603275),(940,309514329630174497402702397472),(945,309514329630138468605683433504),(951,1139539912234213546),(1016,23878683284360327426474001),(1046,16108011632),(1048,2031846),(1055,16644964464),(1069,3383599),(1070,3383611),(1073,1058466873409683663),(1081,37783101309046414865981457),(1082,11806425149669892284448),(1087,2031830),(1089,13577312604387119996975),(1091,111225344855148633803726895),(1095,139104596893867),(1096,19647258443765338347929626),(1105,3514721),(1110,3383643),(1111,279806791223248854758038175773),(1112,3416379),(1126,9298280541962477576307),(1128,16644685902),(1129,1753152),(1131,9298212975316300472413),(1133,29319808829428677921341469),(1134,3416445),(1136,1121528813870227632),(1144,2031680),(1145,16644833376),(1148,3383631),(1150,1121523315305160857),(1152,279807093454708262015361998880),(1157,1139547609218121885),(1160,129207784521866),(1161,132505111175335),(1164,3481969),(1168,5111761502066994175337067939487770),(1171,37783211921949166198521888),(1174,1135037413930401964),(1176,11142315338119445266446),(1177,19647258394225192691040270),(1181,12685041810),(1197,3416427),(1200,1121515067826962569),(1202,1080943079768596527),(1204,1058470171139219594),(1205,972895730905194646),(1213,1062978718233239690),(1217,127007620407462),(1226,5111523776171343925250159546908719),(1238,9335151511563212128460),(1261,1121528813870252208),(1265,1040449725517127830),(1267,29319845736440270149648410),(1284,123709823844505),(1296,1121528813870317752),(1298,1121520017039089872),(1305,1121523315976634537),(1308,8707921672962785788108),(1311,5050916748228279694518374927654944),(1313,623994319186291627339169529888),(1315,129207382007947),(1326,981904030141407378),(1329,9298240006267967611082),(1335,1121523315976560841),(1337,103916265373852),(1339,1022604971449958754996294475818),(1344,34155991687204313848217632),(1346,1121528814205984944),(1367,1058466873409249419),(1380,1121530463808970936),(1397,644076875631173686),(1399,1139544862318362829),(1401,1121523315238314134),(1403,1121523866068074712),(1416,11806479192865622065184),(1427,8486470663288824971407),(1433,120960977617043),(1439,11806208973588706598929),(1449,1040455773166624902),(1452,19647258394225192691089440),(1454,128107534688406),(1459,139102919409821),(1465,66498483964537087903039633),(1467,936862535705018507),(1478,995415378779332754),(1492,12987016787981905813536),(1511,8634058125027780444298),(1512,9298280541963685331113),(1517,29319845686888028321480733),(1519,1008925627905581208),(1525,623994323983066660774645071931),(1531,129758144512172),(1536,13355924648408021327914),(1544,136903225057464),(1552,128646484713515),(1562,11806425149670160719904),(1565,131951059410991),(1567,131953811923116),(1572,27808651491857247890653210),(1587,12765583798204147130397),(1591,13356510121307851415599),(1592,9335174030110903369933),(1597,1884275),(1601,1080992560945946667),(1602,16913465468),(1604,16643473463),(1605,2031674),(1613,465519862336850895076083253388),(1616,1135035757279698987),(1620,74961665925842512922214550),(1639,1139531116342124698),(1670,9298280541963685781730),(1687,37782879758955350617096239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2398284 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1e7c07782a90f31 0xf941c989e7086e 0x174c16b801507ce 0x4464581710b06) (w 0x1d9c3c8871d01ae 0x1e143c7878d0f12 0x50407c810b0036 0xfc03480d703c2)) (q (w 0x6e001815b022e 0xfe18e84e116e5 0x29c02f8339024d 0x96c0dc853916ba) (w 0x8b411f8124809b 0x136073804d00be 0x276c113821903f1 0x2f405f8ca904b6))) (q (q (w 0x63429c40518176 0x4a4093805300fe 0x9d402683c5078e 0x13c0ad8051015e) (w 0x13606a83e1020e 0x1463c480290ed9 0x13043c780290ee5 0xf941f382c100a2)) (q (w 0x17d2028c01107c2 0x1dec0ef850d12f6 0x1d8c16380a70f06 0x2bac3b68af30412) (w 0x1da43b387710ee6 0x160c63d82df007e 0x1441d2839b0142 0x56c08880030022)))) (q (q (q (w 0x13c0368061020e 0x29a01fc01b01aa 0x15a424d80518a26 0xb7c12d803515e6) (w 0xe941cd858318f6 0x14c0268b2680a7 0x13c036803f0046 0xca00dc01b01aa)) (q (w 0x17dc496402381c2 0xb7c29a822b02ea 0x714044818b0312 0x9bc1be82ef12c2) (w 0x11f2019c3dd06ee 0x119c06282df004a 0x8642988217001a 0x4240058033011a))) (q (q (w 0x4b4068802304b6 0x56c002806500aa 0x56c0d4827e801b 0x2584182804a804b) (w 0x20b441f817503fa 0xf74174800b0dc6 0x4b40688023004a 0x56c002806500aa)) (q (w 0x16a416f85f68067 0x77c61f81bf00ce 0x326c07b81e9002e 0x2c0ad863f0456) (w 0x4b406880550212 0x23cc03a8166802f 0xcc00b808d12c2 0x941ee800d05d2))))) (q (q (q (q (w 0x56c008802306aa 0x15403280050006 0x3600d812d01a2 0x1e04468835b0869) (w 0x23cc03a883f11e2 0x16a40e084668047 0x2c46084025838a 0x234047801705e6)) (q (w 0x56c0088023004a 0x15403280050006 0x3400e83d701a2 0x119a00bc01b025a) (w 0x23404782190a62 0x2140334023804a 0x1d416f802b0732 0xf5c00e80170046))) (q (q (w 0x194002815b001a 0x6c09680d100aa 0x11f41e18066800b 0xad411b400d82b6) (w 0x8da00bc1990266 0x6e2c180290292 0x1b3432384c90d29 0xce14082a28047)) (q (w 0x26a01fc0b30b81 0x7542fd404b883e 0x23cc21b858e809b 0x23c43c08c85050a) (w 0x14e1b68036809f 0x1561ad82350a59 0x15e1ab843f08ed 0x166557811b0441)))) (q (q (q (w 0x186c019868700a9 0xe7436481748067 0x5b202ac41f08aa 0x19dc498404d809a) (w 0xd440cb84e300c2 0x74c1b784b505fe 0x21fa02fc2cb098a 0xaa032c0c90056)) (q (w 0xaea033c87f0afa 0xa0c2e186f90862 0x10e424f406984fa 0x13cc03e82a080f3) (w 0x33c4b580a680fb 0x276c489821a80ff 0x142c145408386c2 0x16c1878a391466))) (q (q (w 0x130c03b841f0cba 0x37415f800880b7 0x276c63880830376 0x130c2b9864706c2) (w 0x6c417880508013 0x10a43238009071e 0x10641a940098986 0x1de2b580a680a3)) (q (w 0x14e428484cd03f9 0x66436640838a6e 0x298c21740498092 0x10a40d285e68113) (w 0xb04267408b8742 0x1f603e8a84811b 0x143c2d2811f14e5 0x187c38b839707a2)))))) (q (q (q (q (q (w 0x1a5405381950ad6 0x1f5c1e486fe811f 0xe8420b80168123 0xf8c1cb8378802f) (w 0x22c4048409387c2 0x218a048c8dd0c9a 0xb9418383250936 0x256189822303a6)) (q (w 0xb24067802f00fd 0x2443ef402f814e 0x123c176407f8f9a 0xd42c080528123) (w 0x1be408089208137 0x1fe03f8788813b 0x82c03184a903f5 0x173c322409f870e))) (q (q (w 0x4401b40a18abe 0x132403b85a4815b 0xf9c1f5805280ef 0x10cc13e85a280a7) (w 0x2b62c480ac815f 0xc4c0f38a6305ed 0x2ce0b482dc8163 0x7f4107802f016d)) (q (w 0x602017c3490332 0x2174451861b0d3e 0x1435c40b78c26 0x2f60ae807a8177) (w 0x6402182e70229 0x1dc2d44019883e 0x291c4bd40438386 0x1434227830d0b8a)))) (q (q (q (w 0x2fe2918bf680ef 0xf82061c437147d 0x31620180d10936 0x582064c39f0d19) (w 0x33e2c181030032 0x2c0648969014d 0x63c15c80be8193 0x5d42d5822b0756)) (q (w 0x17240588a6f0192 0x44c04440b1883e 0x62405f40898632 0xc3405384c906b2) (w 0x172402a80891222 0xad40ce4055883e 0x98401e80728113 0x9ec10e403d82c6))) (q (q (w 0x28411f83b480e7 0x160c06780bf8abe 0x80c1fd81608193 0xc22069c0c9091e) (w 0x1041b640dd8216 0x228c051845681c3 0x30d42eb862309e6 0x10cc27989008147)) (q (w 0x28c13e85a30ace 0xd2407087890147 0x3242478589006e 0x1e1406785831912) (w 0x38e3c780030f32 0xa32072c2b70f19 0xe041b682b90082 0x10dc06e878c8083))))) (q (q (q (q (w 0x175c480807b0866 0x5c401b80410f12 0x15f427a879d0b12 0x160c3c780e30f3e) (w 0x1e643c280cf0f2e 0x34c3ce40dd8006 0x37406785830afa 0xd5405e873481a7)) (q (w 0xfec00a8483144a 0x162401b8017038e 0x15f427a879d0206 0x82406e80d30f3e) (w 0x33c3cb85830006 0xd1205ec7990f0a 0xcec031835f09b6 0x2b405e40d38622))) (q (q (w 0x160c0208160817b 0x33c03a80c9091e 0x1b34011801481bb 0x3742c48029006e) (w 0x3242478583017a 0x32605680cf00ea 0x472016c02d1025 0x1e8c36188730176)) (q (w 0x160c08188d30082 0x1ebc3d88075017a 0x1ea406487b7019e 0x4446940bb8006) (w 0x9642c940118176 0x216c17183b70c96 0xcc1708ba909ee 0x1043ef8529110e)))) (q (q (q (w 0x328431a86610d22 0x160c41d8743104e 0x1d42c580c9017a 0x82408184a5019e) (w 0x162401b80030022 0x235c04680388177 0xa43b182e3087a 0xd6c1708ba900ae)) (q (w 0x228c02087d70a52 0x188c40c88f91232 0x2c44697861b0c42 0x8242c480370176) (w 0x1d406480bd0b06 0x40c06780030022 0x1d42c180408073 0x12b422280da80af))) (q (q (w 0xe8418584cf0036 0x1c3439d87fd01d6 0x15c3ec8029000a 0x34bc4b28589006e) (w 0xe442088351906 0x32405e85830206 0x33c001801100ea 0x2034016880a8037)) (q (w 0x2f406780030036 0x4605680110192 0x6e41d80d30da1 0x34bc49386070ff5) (w 0x12e42d085550036 0x186c47c885b0586 0x6e15186211232 0x1fc00d80730ff9))))))) (q (q (q (q (q (q (w 0x97430d861d11f2 0x30ec03d8beb0546 0xd54022816302ba 0x545128a090906) (w 0xdc1018017038e 0x162401d80750052 0x2f42c180cf0006 0xbd2008c0ad0022)) (q (w 0x8fc121829d067a 0x6e2af80a1047a 0x6d402181990829 0x144416985130bf2) (w 0xa626184b10366 0xe14016c08b01e9 0xa40cf8589006e 0x1d400880cf0206))) (q (q (w 0xee0ae828e8073 0x10e008800f0f09 0x182c0dd84210a31 0x1160ee8a210d42) (w 0x100c0cc814901c9 0x7740ff804507ce 0x3c01b879f0f1e 0x34340cf80430b12)) (q (w 0x1d408180390022 0x3432007c0ad019e 0xe40818075033e 0x582021c011019e) (w 0x11cc090817f144a 0x1d406780390086 0x3e00780110206 0x10b2008c441147d)))) (q (q (q (w 0xae40444039873a 0x7b4054871a8087 0x794021812305aa 0xbfc11d40438046) (w 0xdcc01082af0df2 0x18403681f2808b 0x26c0db887e80af 0x20c2036c831001e)) (q (w 0x2cca039c00f0136 0x1d60f2871b074e 0x3841aa82b90d01 0x1e043be82a7086a) (w 0x278c06a859480ff 0xa32044c3990bee 0x1fc123808901c2 0x21fc0338771009e))) (q (q (w 0x1d9c3c0877300e6 0x20c4001800f0ed2 0x3845a9406780da 0xdb415683f300e2) (w 0x20c42bb857b006e 0x174007878100ce 0x6dc0584067801e 0x1ce49d83b480db)) (q (w 0xd40cf80df1a19 0x1194304829280ff 0xa62044c0490332 0x1dbc14e8461111e) (w 0x10a402483490112 0x2e34366408980ce 0x1a4c1a7408b94ba 0x1a4c3598932811b))))) (q (q (q (q (w 0x130c470836903fe 0x2b600787688143 0xc5c03781a10721 0x2f61d282288177) (w 0x32603880d703c1 0x22405d80bd0e35 0x3c1a4802b0092 0x52a024c0670192)) (q (w 0xd541f387570c2e 0x1243c187630eb2 0x82401587710192 0x1d9c3b9877d044a) (w 0x31ec0568003001e 0x66c05f87828093 0x1dd43b9877d0ef6 0xc00787690ece))) (q (q (w 0x1242478c7b00ce 0x1b4007809a8093 0x8aa036c04900ce 0x1c438d407380e6) (w 0xbec04581e50086 0x3c033804100e6 0x2bac667824e80e3 0x1df402183a700ea)) (q (w 0x236a003c0a9000e 0x57c37c86d900a6 0x2f7c4d6404382b6 0x1be40ef81590d9a) (w 0x10c35a83650a7a 0x10a43be87730282 0x7405282fa8087 0x1dc45e78042803b)))) (q (q (q (w 0x256c63785668087 0x15c499860104fa 0x1c00e804300c2 0x1224038800b0152) (w 0x1e0c04d801b0082 0x30843bd82090336 0x1d9c3ba87730efa 0x124033800f0ed2)) (q (w 0x9da003c00300da 0x2e0338341062a 0x85406180950ee1 0xc54017401d8f06) (w 0x2c00e822518f6 0x3c3b3876900ce 0xa8427984fa8017 0xafc12b845700d2))) (q (q (w 0x123c02f84c31592 0xd4214801b0912 0x1da4033834101be 0x3c3bd8c210ece) (w 0x83c5bb401b8006 0xc0c10f801f0322 0x1dc421b80b718f6 0xa143bd806f03ca)) (q (w 0x26200ec3850f06 0x10dc0d58201016e 0xf9c3b8803f0eb2 0x1c6c63d86170056) (w 0x1dd41c280c9003a 0xe200ec783050a 0x1dc40c886f90216 0x30c05084330882)))))) (q (q (q (q (q (w 0x74112807f147e 0x308400d8783050a 0x1da43b387730016 0x1c0018341001e) (w 0x3643ab400780ce 0xaf406486170296 0x31ec00382250182 0xc40a8400b80ce)) (q (w 0x82404082250182 0x1da43b3877d0ef6 0x31ec0038003001e 0x112005c00b00ce) (w 0x1dc438d878300de 0xac064861701be 0x1da43b382250182 0x1c0338341001e))) (q (q (w 0x76a005cc7b0016 0x19c003800b038e 0x69c009804c8037 0x2d640be80fb01fe) (w 0x30843bd88911266 0x1be405882090506 0x1d9c38c877d0042 0x1294001800f0ed2)) (q (w 0x19c003800b038e 0x4e404640138036 0x29c15f8097065e 0xb1400d847300a2) (w 0x3b400983730986 0x17403380070016 0x1dc0494007801e 0x1437c8c670ee2)))) (q (q (q (w 0xe4c1a380630d6a 0x1d9c1f183e10582 0x2e00780070eda 0x174426482cd05f9) (w 0x1dc04740138ba6 0x4a448580c68037 0x95c37c806b03be 0x30d443a827d0506)) (q (w 0x40e4864a803b 0xb841f683ef02a6 0x220c2968ba904c6 0x188431189191146) (w 0x4c00d8771003a 0x4dc09d86d9004a 0x16b400580d501a2 0x22b447c885b0ba6))) (q (q (w 0x1db43b3857f0066 0x136438c8209000e 0x1da401a878118f6 0x291c38d4001801e) (w 0x12e43b885510686 0x43c18a430ec6 0x31ec2e982090ece 0x1c33684350f02)) (q (w 0xd400187690efa 0x150c53b4001801e 0x2f6c3b883030866 0x1437c88af0506) (w 0x30843bd83110d6a 0xcc42d885d0002 0x1db438c87670afe 0xc33684350412))))) (q (q (q (q (w 0x3c3be8769000e 0x6007877303b6 0x20c43b180a30f05 0x19b401582090ee2) (w 0x3c3b487670eda 0x8940018001000e 0x3c33681648017 0x4e00180ad000e)) (q (w 0x1d8c3bd80550ee1 0x19b405187830336 0x3c3b387750eda 0x8240058001000e) (w 0x1df40098003015a 0x60078773001e 0x2e15e80150155 0x1de42bf802b0449))) (q (q (w 0x2c35a4013801e 0x4c418809f044a 0x30d430d885b0afe 0x1db43bc86f90506) (w 0x1da43b3877d0042 0xc0038001001e 0x308408088908017 0xac00c82830ee2)) (q (w 0xb7c43f82090df2 0x3c3b487670042 0x1df4001800b0002 0x8e42414013801e) (w 0x1ea00cc3fb01fa 0x1ec066827d0b46 0x2d412084828037 0x11c078401d82c6)))) (q (q (q (w 0x188442d88f91232 0xd7c0318b3f0c36 0x1d9c3b686b50df2 0x574003800f0ed2) (w 0x290a00ccc3b0032 0x154425c87690412 0xf407e848306aa 0xdc1fd800f02c6)) (q (w 0xc00080130b02 0x160401b80030032 0x4009800b000e 0x102c12082688033) (w 0x2a0200ec01d080a 0x16942d082570972 0xdac22283550412 0x1c101870f090e))) (q (q (w 0x9c059800302c6 0x400c8013003a 0x2743b8401f8016 0x6c21980cd0232) (w 0x7c202840b04d2 0x2cc001801d004e 0x4009800b001e 0xd7c175401f8032)) (q (w 0x3c3b686b500aa 0x4c00b801f000e 0x80c00580190002 0x2c00c80010026) (w 0x15461087f0802f 0x3c3b4876d0d6a 0x2c001801f000e 0x7d400b840b0036)))))))) (q (q (q (q (q (w 0x4e00080130032 0x1be461082830fe1 0x1d9c010876d0d6a 0x5e003800f0ed2) (w 0x4c013801b8006 0x2c0008019003e 0x172000c00f0efa 0x174000400b801e)) (q (w 0x31416c4001801e 0x152425a89830636 0x7e40d1819f06c2 0x130c00388fd15ee) (w 0xd451086a10492 0xb62009c001001e 0x64c5e884b500b2 0x17e40dd81b5119a))) (q (q (w 0x4c15284670ee2 0x31ec25284c31442 0x2c29280070172 0x416f803b0ee6) (w 0x31ea005c00f006a 0x3c01a80370ba6 0x1e0a005c00b0b02 0x119c2fc81bb00fa)) (q (w 0x160401b85d30026 0x288435082570aaa 0x1d9c01a86f90506 0x4261800f0ed2) (w 0x17463d800b05be 0x81c043400b801e 0x1be400286b506ba 0x1dec610830100f2)))) (q (q (q (w 0x1dc4027804b0006 0x1db43b9806510fe 0x1c00787690ece 0x4e00088310016) (w 0x6600580650001 0x9c042860f0035 0x2c00080070032 0x3c02e80131062)) (q (w 0x6612882248027 0x2c009800f0056 0xa44006401b8002 0x333c0048aef063e) (w 0x1c2148b6708a6 0x42c00580130002 0x1ad412d86928013 0x10cc3f88603085e))) (q (q (w 0x243c18a3f050a 0x6c61082250986 0x4015810b0006 0x1d9c3b4800b0026) (w 0x1dcc003876d00ba 0x144ca4009801e 0x4c0058001005a 0x1c3b687670ed2)) (q (w 0x3c00487710ee6 0x16c11240058006 0x4c0058001000e 0xa840578474801b) (w 0x19f433d86251146 0x122412b83e71802 0x1e0c01485730c8e 0x308411284c30186))))) (q (q (q (q (w 0xc002800d0ef6 0x2c00080090ee2 0x1743b387690026 0x3c3b980070eda) (w 0x168c272817c800b 0x8c2b98a7304ae 0x1be414187190196 0xc00787670ed2)) (q (w 0x400984c30016 0x2400887828013 0xdc3bd80910b0a 0x4c000802b0036) (w 0x1743b387690016 0x3c00286f90ee6 0x7fc1aa80828013 0x187432c8b1108ee))) (q (q (w 0x2dc333821f0946 0x16c112802d0f06 0x2c0098001000e 0x10e402e87690506) (w 0x243b881010ee6 0x3c00286f90ece 0x1e46108002801b 0x1dc4006877b0602)) (q (w 0x1dcc00286f90012 0x1c3b687670ed2 0x6400b4005801e 0x2c015801d0006) (w 0x4009800500ba 0x542404009801e 0x9c11280c10462 0x4c002800b000e)))) (q (w 0x3122005c0090002 0x5c610860f0866 0x2c3bd83010006 0xa0c00487710202) (w 0x1db4002803b0df2 0x3c3b4876700ba 0x98001000e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h59 h79 h95 h97
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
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
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u79 Z1589 79) 95) 127)
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u91 := (R u127 (R u95 (R u79 Z1598 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have good : Claims4 f s2398284 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4131,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1184,Z2258,Z3538⟩,⟨Z383,Z1502,(R (R Z2482 u111 111) u128 128),Z3816⟩,⟨Z628,Z1866,Z2776,Z3950⟩,⟨(R u18 (R Z900 u2 2) 18),Z2055,(R u63 (R u59 Z3030 59) 63),(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1236,(R (R Z2300 u47 47) u61 61),Z3617⟩,⟨(R u65 Z441 65),(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨Z704,(R Z1903 u97 97),Z2804,(R Z3987 u96 96)⟩,⟨Z953,Z2102,(R (R Z3118 u123 123) u128 128),(R Z4065 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4164,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1322 82),Z2345,Z3686⟩,⟨Z497,Z1746,Z2671,Z3908⟩,⟨(R (R u79 Z772 79) u111 111),Z1958,(R u59 Z2926 59),Z4014⟩,⟨(R u82 Z1010 82),(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128),Z4093⟩⟩,⟨⟨Z300,Z1404,Z2375,Z3764⟩,⟨Z593,(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),Z3929⟩,⟨(R u79 Z810 79),Z2025,Z2994,(R Z4031 u87 87)⟩,⟨(R u18 Z1095 18),(R (R Z2219 u111 111) u123 123),Z3397,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4135,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1191,Z2265,Z3553⟩,⟨Z398,Z1509,Z2488,Z3827⟩,⟨(R u79 Z646 79),Z1881,Z2782,Z3955⟩,⟨(R u82 Z906 82),Z2059,(R u63 (R u59 Z3037 59) 63),(R Z4053 u93 93)⟩⟩,⟨⟨⟨Z139,Z4152,Z139,Z139⟩,Z1271,(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1666 1) 34),(R u59 Z2603 59),Z3879⟩,⟨Z720,(R u34 Z1922 34),(R (R Z2881 u55 55) u64 64),Z3996⟩,⟨(R u18 Z974 18),(R Z2111 u97 97),(R (R Z3122 u123 123) u128 128),(R Z4070 u96 96)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1329 82),Z2359,Z3706⟩,⟨Z512,Z1777,Z2681,Z3913⟩,⟨Z790,(R (R Z1984 u47 47) u55 55),Z2958,(R (R Z4018 u87 87) u93 93)⟩,⟨Z1025,(R u98 Z2158 98),Z3317,Z4101⟩⟩,⟨⟨(R u79 Z331 79),Z1413,Z2379,Z3773⟩,⟨Z601,(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z3934⟩,⟨Z818,Z2040,Z3001,(R (R Z4035 u91 91) u96 96)⟩,⟨(R u82 Z1113 82),Z2229,Z3439,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4139,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1199,Z2269,Z3594⟩,⟨Z403,Z1516,(R Z2538 u97 97),Z3832⟩,⟨(R u79 Z657 79),Z1888,Z2789,Z3959⟩,⟨(R u82 Z912 82),Z2063,(R u59 Z3075 59),(R Z4057 u93 93)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4156,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨Z459,(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),Z3899⟩,⟨(R u79 Z751 79),(R u98 Z1938 98),Z2904,Z4004⟩,⟨(R u18 Z986 18),(R u34 Z2119 34),(R (R Z3199 u61 61) u64 64),(R Z4075 u96 96)⟩⟩,⟨⟨Z244,(R u59 Z1345 59),Z2364,Z3739⟩,⟨(R u79 Z545 79),Z1789,Z2693,Z3917⟩,⟨Z794,(R (R Z2009 u111 111) u119 119),(R Z2962 u123 123),(R Z4023 u87 87)⟩,⟨(R (R Z1071 u87 87) u93 93),Z2166,Z3325,Z4106⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1442 u91 91) u96 96),Z2453,Z3799⟩,⟨Z613,(R u98 Z1836 98),(R (R Z2752 u119 119) u125 125),Z3938⟩,⟨(R u18 (R u1 Z838 1) 18),Z2044,Z3015,(R Z4040 u91 91)⟩,⟨(R u82 Z1121 82),Z2242,Z3491,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4143,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1227,Z2275,Z3613⟩,⟨(R u1 Z423 1),(R (R Z1547 u93 93) u96 96),(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨Z694,Z1898,Z2799,(R Z3983 u91 91)⟩,⟨Z922,Z2093,Z3085,(R Z4061 u93 93)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4160,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1303 18),Z2333,Z3661⟩,⟨(R Z483 u2 2),(R u98 Z1739 98),Z2647,(R Z3903 u96 96)⟩,⟨(R u95 (R u79 Z758 79) 95),(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128),Z4010⟩,⟨(R u82 Z1000 82),(R u34 Z2131 34),Z3221,Z4079⟩⟩,⟨⟨Z277,Z1395,Z2369,Z3759⟩,⟨(R Z562 u91 91),(R Z1794 u97 97),Z2700,(R Z3923 u91 91)⟩,⟨(R u79 Z804 79),Z2017,Z2972,(R Z4027 u87 87)⟩,⟨(R u18 Z1087 18),Z2205,Z3337,Z4110⟩⟩,⟨⟨Z377,(R (R Z1471 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3806⟩,⟨Z618,(R u98 Z1840 98),Z2761,(R Z3944 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2051,(R u63 (R u59 Z3023 59) 63),(R Z4044 u91 91)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2254,Z3498,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4132,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1187,Z2259,Z3540⟩,⟨Z385,Z1503,(R (R Z2484 u111 111) u128 128),Z3817⟩,⟨Z637,Z1874,Z2778,Z3951⟩,⟨(R u82 Z901 82),Z2056,(R u63 (R u59 Z3031 59) 63),(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1247,(R (R Z2302 u47 47) u61 61),Z3618⟩,⟨(R u65 Z443 65),(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨Z705,(R Z1904 u97 97),Z2805,(R Z3988 u96 96)⟩,⟨(R (R Z964 u87 87) u91 91),Z2103,(R (R Z3119 u123 123) u128 128),(R Z4067 u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4165,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1323 82),Z2356,Z3688⟩,⟨Z498,Z1752,Z2678,Z3909⟩,⟨Z777,(R (R Z1979 u47 47) u55 55),(R u59 Z2927 59),Z4015⟩,⟨(R u82 Z1011 82),(R u98 Z2152 98),(R (R Z3226 u125 125) u128 128),Z4095⟩⟩,⟨⟨Z310,Z1406,Z2376,Z3765⟩,⟨Z594,(R u34 Z1813 34),(R (R Z2726 u55 55) u61 61),Z3930⟩,⟨(R u79 Z812 79),Z2028,Z2995,(R Z4032 u87 87)⟩,⟨(R u82 Z1103 82),(R (R Z2221 u111 111) u123 123),Z3399,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4136,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1192,Z2266,Z3560⟩,⟨Z399,Z1510,Z2512,Z3829⟩,⟨(R u79 Z648 79),Z1882,Z2783,Z3956⟩,⟨(R u82 Z907 82),Z2060,Z3071,(R Z4054 u93 93)⟩⟩,⟨⟨⟨Z172,Z4153,Z172,Z172⟩,(R (R Z1282 u91 91) u93 93),(R Z2324 u111 111),Z3633⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1668 1) 34),(R u59 Z2614 59),Z3881⟩,⟨Z721,(R u98 Z1932 98),(R (R Z2883 u55 55) u64 64),Z3998⟩,⟨(R u18 Z981 18),(R Z2112 u97 97),(R Z3123 u128 128),(R Z4072 u96 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1331 82),Z2361,Z3733⟩,⟨(R u79 Z539 79),Z1778,Z2682,Z3914⟩,⟨Z791,Z1985,(R (R Z2959 u123 123) u125 125),(R (R Z4019 u87 87) u96 96)⟩,⟨Z1038,(R u98 Z2160 98),Z3318,Z4103⟩⟩,⟨⟨Z333,Z1436,Z2380,Z3774⟩,⟨Z607,(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z3935⟩,⟨Z821,Z2041,Z3003,(R Z4036 u91 91)⟩,⟨(R u82 Z1115 82),Z2230,Z3451,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4140,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1200,Z2270,Z3595⟩,⟨Z404,Z1525,(R Z2539 u97 97),Z3848⟩,⟨(R u79 Z659 79),Z1892,Z2793,Z3960⟩,⟨(R u82 Z914 82),Z2064,(R u59 Z3079 59),(R Z4058 u93 93)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4157,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1297 18),Z2329,Z3641⟩,⟨Z460,(R u98 Z1735 98),(R Z2644 u123 123),(R Z3900 u87 87)⟩,⟨(R u95 (R u79 Z753 79) 95),(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128),Z4006⟩,⟨(R u82 Z997 82),(R u34 Z2125 34),(R (R Z3200 u61 61) u64 64),(R Z4076 u96 96)⟩⟩,⟨⟨(R Z272 u2 2),(R u59 Z1350 59),Z2365,Z3741⟩,⟨Z547,Z1790,Z2696,Z3918⟩,⟨Z795,(R (R Z2010 u111 111) u119 119),(R (R Z2964 u123 123) u125 125),(R Z4024 u87 87)⟩,⟨(R (R Z1075 u87 87) u93 93),Z2170,Z3327,Z4107⟩⟩,⟨⟨(R Z349 u87 87),Z1455,(R (R Z2456 u47 47) u64 64),Z3800⟩,⟨Z614,(R u98 Z1837 98),Z2753,Z3939⟩,⟨(R u18 (R u1 Z840 1) 18),Z2045,Z3016,(R Z4041 u91 91)⟩,⟨Z1126,Z2250,Z3493,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4144,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1229 u87 87) u96 96),Z2276,Z3614⟩,⟨(R u1 Z424 1),(R (R Z1548 u93 93) u96 96),(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨Z695,(R Z1899 u97 97),Z2800,(R Z3984 u91 91)⟩,⟨Z934,Z2094,Z3111,(R Z4062 u93 93)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4161,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1306 18),Z2339,Z3680⟩,⟨Z486,(R u98 Z1740 98),Z2652,Z3904⟩,⟨(R u95 (R u79 Z762 79) 95),(R u98 Z1949 98),(R Z2911 u128 128),Z4011⟩,⟨(R u82 Z1007 82),(R u34 Z2132 34),Z3222,Z4081⟩⟩,⟨⟨Z282,Z1399,Z2370,Z3761⟩,⟨Z579,(R Z1795 u97 97),Z2710,(R Z3924 u93 93)⟩,⟨(R u79 Z805 79),Z2019,Z2978,(R Z4028 u87 87)⟩,⟨(R u18 Z1088 18),Z2211,Z3339,Z4111⟩⟩,⟨⟨Z378,(R (R Z1473 u31 31) u61 61),(R Z2461 u64 64),Z3808⟩,⟨Z624,(R u98 Z1841 98),Z2762,(R Z3945 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2052,(R u63 (R u59 Z3024 59) 63),(R Z4045 u91 91)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2255,Z3505,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4133,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1189,Z2261,Z3542⟩,⟨Z386,Z1504,(R (R Z2485 u111 111) u128 128),Z3823⟩,⟨Z638,Z1877,Z2779,Z3952⟩,⟨(R u82 Z902 82),Z2057,(R u63 (R u59 Z3035 59) 63),(R (R Z4050 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4150,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1248,Z2307,Z3619⟩,⟨(R u65 Z446 65),(R (R Z1631 u31 31) u64 64),Z2594,Z3877⟩,⟨Z718,Z1905,Z2859,Z3994⟩,⟨Z970,Z2106,(R (R Z3120 u123 123) u128 128),(R Z4068 u96 96)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4166,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1325 82),Z2357,Z3703⟩,⟨Z504,Z1763,Z2679,Z3911⟩,⟨Z788,(R (R Z1982 u47 47) u55 55),Z2946,Z4016⟩,⟨(R u82 Z1012 82),(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128),Z4097⟩⟩,⟨⟨(R u79 Z328 79),Z1411,Z2377,Z3767⟩,⟨Z595,(R u34 Z1815 34),Z2732,Z3931⟩,⟨Z814,Z2031,Z2997,(R Z4033 u87 87)⟩,⟨(R u82 Z1107 82),(R (R Z2222 u111 111) u123 123),Z3417,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4137,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1196,Z2267,Z3589⟩,⟨Z400,Z1513,Z2525,Z3830⟩,⟨Z651,Z1886,Z2787,Z3957⟩,⟨(R u82 Z909 82),Z2061,(R u59 Z3073 59),(R Z4055 u93 93)⟩⟩,⟨⟨⟨Z184,Z4154,Z184,Z184⟩,(R (R Z1283 u91 91) u93 93),(R (R Z2325 u111 111) u125 125),Z3635⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1669 1) 34),Z2623,Z3895⟩,⟨Z722,(R u98 Z1936 98),(R (R Z2884 u55 55) u64 64),Z3999⟩,⟨(R u18 Z983 18),(R Z2115 u97 97),Z3177,(R Z4073 u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),Z2362,Z3735⟩,⟨Z542,Z1780,Z2690,Z3915⟩,⟨Z792,(R (R Z2005 u111 111) u119 119),(R (R Z2960 u123 123) u125 125),(R Z4020 u87 87)⟩,⟨Z1046,(R u98 Z2161 98),Z3319,Z4104⟩⟩,⟨⟨(R u79 Z335 79),Z1440,Z2381,Z3793⟩,⟨Z608,(R u98 Z1828 98),(R Z2749 u119 119),Z3936⟩,⟨(R u18 (R u1 Z833 1) 18),Z2042,Z3004,(R Z4038 u91 91)⟩,⟨(R u82 Z1119 82),Z2236,Z3458,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4141,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1202,Z2271,Z3596⟩,⟨Z405,Z1545,(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨(R Z669 u93 93),Z1893,Z2794,(R Z3981 u87 87)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2088,(R u59 Z3080 59),(R Z4059 u93 93)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4158,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1299 18),Z2331,Z3644⟩,⟨Z471,(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),(R Z3901 u91 91)⟩,⟨(R u79 Z755 79),(R u98 Z1943 98),(R (R Z2907 u119 119) u128 128),Z4008⟩,⟨(R u82 Z998 82),(R u34 Z2126 34),(R (R Z3201 u61 61) u64 64),(R Z4077 u96 96)⟩⟩,⟨⟨Z275,(R u59 Z1356 59),Z2367,Z3756⟩,⟨(R u79 Z551 79),Z1791,Z2697,Z3921⟩,⟨Z796,Z2011,Z2965,(R Z4025 u87 87)⟩,⟨Z1076,Z2198,Z3328,Z4108⟩⟩,⟨⟨Z353,(R (R Z1469 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3801⟩,⟨Z616,(R u98 Z1838 98),Z2755,Z3942⟩,⟨(R u82 (R u65 Z859 65) 82),Z2046,Z3017,(R Z4042 u91 91)⟩,⟨Z1132,Z2252,Z3495,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4145,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1230 u87 87) u96 96),(R (R Z2297 u47 47) u61 61),Z3615⟩,⟨(R u65 Z437 65),Z1620,(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨Z702,(R Z1900 u97 97),Z2801,(R Z3985 u93 93)⟩,⟨Z935,Z2096,Z3112,(R Z4063 u93 93)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4162,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1316 82),Z2341,Z3682⟩,⟨Z491,(R u98 Z1742 98),Z2653,Z3906⟩,⟨(R u95 (R u79 Z764 79) 95),(R u98 Z1950 98),Z2912,Z4012⟩,⟨(R u82 Z1008 82),(R u98 Z2145 98),Z3223,Z4085⟩⟩,⟨⟨Z287,Z1400,Z2371,Z3762⟩,⟨Z581,(R Z1796 u97 97),(R (R Z2721 u55 55) u61 61),(R Z3925 u96 96)⟩,⟨(R u79 Z807 79),Z2020,Z2989,(R Z4029 u87 87)⟩,⟨(R u18 Z1089 18),(R (R Z2217 u111 111) u123 123),Z3341,Z4112⟩⟩,⟨⟨Z380,Z1500,Z2472,Z3809⟩,⟨Z625,Z1850,Z2767,(R Z3946 u96 96)⟩,⟨(R u18 Z891 18),Z2053,(R u63 (R u59 Z3025 59) 63),(R Z4046 u91 91)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2256,Z3521,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1190,Z2262,Z3543⟩,⟨Z395,Z1507,(R (R Z2486 u111 111) u128 128),Z3826⟩,⟨(R u79 Z645 79),Z1880,Z2781,Z3954⟩,⟨(R u82 Z903 82),Z2058,(R u63 (R u59 Z3036 59) 63),(R Z4051 u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4151,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1259,Z2311,Z3620⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1663 1) 34),(R u59 Z2602 59),Z3878⟩,⟨Z719,(R u34 Z1917 34),(R (R Z2880 u55 55) u64 64),Z3995⟩,⟨(R u18 Z972 18),Z2109,(R Z3121 u123 123),(R Z4069 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4167,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1328 82),Z2358,Z3704⟩,⟨(R Z509 u66 66),Z1770,Z2680,Z3912⟩,⟨Z789,(R (R Z1983 u47 47) u55 55),Z2948,(R (R Z4017 u87 87) u91 91)⟩,⟨Z1023,(R u98 Z2157 98),(R Z3229 u128 128),Z4099⟩⟩,⟨⟨Z330,Z1412,Z2378,Z3769⟩,⟨Z597,Z1824,Z2736,Z3933⟩,⟨Z816,Z2039,Z2998,(R (R Z4034 u91 91) u93 93)⟩,⟨(R u82 Z1109 82),Z2223,Z3434,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1197,Z2268,Z3591⟩,⟨Z401,Z1515,(R Z2537 u97 97),Z3831⟩,⟨Z653,Z1887,Z2788,Z3958⟩,⟨(R u82 Z910 82),Z2062,(R u59 Z3074 59),(R Z4056 u93 93)⟩⟩,⟨⟨⟨Z185,Z4155,Z185,Z185⟩,Z1288,(R (R Z2326 u111 111) u125 125),Z3637⟩,⟨Z455,(R u34 Z1720 34),(R (R Z2641 u119 119) u123 123),Z3896⟩,⟨Z723,(R u98 Z1937 98),Z2897,Z4000⟩,⟨(R u18 Z985 18),(R Z2116 u97 97),(R (R Z3198 u61 61) u64 64),(R Z4074 u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1334 82),Z2363,Z3738⟩,⟨(R u79 Z543 79),Z1781,Z2691,Z3916⟩,⟨Z793,(R (R Z2008 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),(R Z4022 u87 87)⟩,⟨(R (R Z1070 u87 87) u93 93),(R u98 Z2163 98),Z3323,Z4105⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1441 u91 91) u96 96),Z2435,Z3794⟩,⟨Z612,(R u98 Z1829 98),(R (R Z2750 u119 119) u125 125),Z3937⟩,⟨(R u18 (R u1 Z836 1) 18),Z2043,Z3010,(R Z4039 u91 91)⟩,⟨(R u82 Z1120 82),Z2241,Z3488,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4142,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1224,Z2273,Z3602⟩,⟨(R u1 Z415 1),Z1546,(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨Z671,Z1894,Z2795,(R Z3982 u87 87)⟩,⟨Z917,Z2091,(R u59 Z3081 59),(R Z4060 u93 93)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4159,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1302 18),Z2332,Z3652⟩,⟨Z472,(R u98 Z1737 98),(R (R Z2646 u119 119) u123 123),(R Z3902 u93 93)⟩,⟨(R u95 (R u79 Z756 79) 95),(R u98 Z1944 98),(R (R Z2909 u119 119) u128 128),Z4009⟩,⟨(R u82 Z999 82),(R u34 Z2128 34),Z3220,(R Z4078 u96 96)⟩⟩,⟨⟨Z276,Z1394,Z2368,Z3758⟩,⟨(R u79 Z556 79),Z1792,Z2699,(R Z3922 u87 87)⟩,⟨Z797,Z2013,Z2966,(R Z4026 u87 87)⟩,⟨(R u18 Z1077 18),Z2200,Z3335,Z4109⟩⟩,⟨⟨Z361,(R (R Z1470 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3803⟩,⟨Z617,(R u98 Z1839 98),Z2756,(R Z3943 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2047,(R u63 (R u59 Z3019 59) 63),(R Z4043 u91 91)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2253,Z3496,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,(R (R Z2299 u47 47) u61 61),Z3616⟩,⟨(R u65 Z440 65),(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3873⟩,⟨Z703,(R Z1901 u97 97),Z2802,(R Z3986 u93 93)⟩,⟨Z941,Z2100,Z3113,(R Z4064 u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4163,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1319 82),Z2343,Z3684⟩,⟨Z492,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2665,Z3907⟩,⟨(R u95 (R u79 Z767 79) 95),Z1955,(R u59 Z2916 59),Z4013⟩,⟨(R u82 Z1009 82),(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128),Z4091⟩⟩,⟨⟨Z288,Z1401,Z2374,Z3763⟩,⟨Z588,Z1799,(R (R Z2722 u55 55) u61 61),Z3928⟩,⟨(R u79 Z808 79),Z2021,Z2992,(R Z4030 u87 87)⟩,⟨(R u18 Z1094 18),(R Z2218 u111 111),Z3373,Z4113⟩⟩,⟨⟨Z382,Z1501,Z2476,Z3813⟩,⟨Z626,Z1852,Z2768,Z3949⟩,⟨(R u18 Z894 18),Z2054,(R u63 (R u59 Z3029 59) 63),(R Z4047 u91 91)⟩,⟨Z1182,Z2257,Z3536,Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
