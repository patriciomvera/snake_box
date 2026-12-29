import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (lf 90119) (lf 1482805) (lf 53332287299617) (lf 3309923)) (node (lf 936845490254889096) (lf 811075) (lf 129758144315562) (lf 126454307012636)) (node (lf 120407060603027) (lf 14832738507) (lf 2039929) (lf 16643981358)) (node (lf 3288670217) (lf 5973401671) (lf 3457327) (lf 126458467762266))) (node (node (lf 2617434119) (lf 9002857885867424759956) (lf 958565) (lf 3408241)) (node (lf 14161240211) (lf 56630151012359) (lf 132507057627309) (lf 827422)) (node (lf 18144022454287) (lf 62127843434573) (lf 136904768684216) (lf 548928)) (node (lf 58827831877675) (lf 66526963769431) (lf 3440961) (lf 15704342629))) (node (node (lf 1006739467) (lf 11511308765289616048152) (lf 127558852821190) (lf 3187075)) (node (lf 10268893319) (lf 99135754527527676485877768) (lf 7852679267) (lf 1335374)) (node (lf 352291) (lf 118211795902611) (lf 3383707) (lf 786499)) (node (lf 7315365933) (lf 1117012018828214424) (lf 3244363) (lf 133056611369066))) (node (node (lf 10537246859) (lf 68723570860085) (lf 136904835915945) (lf 10201333784)) (node (lf 119309428072601) (lf 129207314784459) (lf 68727597867093) (lf 16644333688)) (node (lf 1482925) (lf 5973385237) (lf 3522847) (lf 16241279054)) (node (lf 62125695688749) (lf 68725987057755) (lf 3359067) (lf 62125695688749)))) (node (node (node (lf 9518817198302440800262) (lf 4094107701) (lf 1585320401054597152) (lf 3309929)) (node (lf 1812111379) (lf 1679561) (lf 68727060930667) (lf 136349911810076)) (node (lf 119857237680266) (lf 15906513101) (lf 8121032793) (lf 639034)) (node (lf 12416524455) (lf 12617969311018801217558) (lf 3309875) (lf 136354072559706))) (node (node (lf 11208351879) (lf 1515671) (lf 2007269) (lf 3539313)) (node (lf 86321931657363) (lf 127007083520135) (lf 1657386792527921232) (lf 16107044894)) (node (lf 1288046537603203086) (lf 62128917192781) (lf 1711436585126035516) (lf 786496)) (node (lf 90067113590792198824411146) (lf 66526963769417) (lf 3547567) (lf 16241279077))) (node (node (lf 2885902347) (lf 16711622825) (lf 127008761233574) (lf 3416479)) (node (lf 14429642887) (lf 13490512009) (lf 7718199347) (lf 14631067738)) (node (lf 1400995) (lf 120410953375891) (lf 3211543) (lf 16107044931)) (node (lf 12685025453) (lf 1558296054712647706) (lf 3457359) (lf 136355548954736))) (node (node (lf 25840603750411) (lf 68723839311917) (lf 9150634525732254580904) (lf 133051108442136)) (node (lf 7969822190145161576596) (lf 119860459298954) (lf 136905641320629) (lf 524334)) (node (lf 1368103) (lf 14564368595) (lf 3260709) (lf 14362083414)) (node (lf 62126769446957) (lf 53332555767837) (lf 3539291) (lf 62126769446957)))) (node (node (node (lf 1204363) (lf 7852236853) (lf 133606435250403) (lf 3457387)) (node (lf 3422773267) (lf 1876173) (lf 68727060930605) (lf 376862)) (node (lf 103914654638221) (lf 15906480269) (lf 13872496542763149099064) (lf 827450)) (node (lf 11879653513) (lf 118211661586583) (lf 3391803) (lf 15435874400))) (node (node (lf 13356032135) (lf 1368215) (lf 7047274535) (lf 3162487)) (node (lf 1237015) (lf 1646665) (lf 132507057660081) (lf 376867)) (node (lf 35736342749209) (lf 16174948553) (lf 3227907) (lf 15704342592)) (node (lf 94569476931722) (lf 136903762043093) (lf 3260741) (lf 1015909))) (node (node (lf 11476770955) (lf 1414163272303001626) (lf 66528037642281) (lf 3383707)) (node (lf 84628054144109948558278664) (lf 15638012041) (lf 134156727894226) (lf 15436374118)) (node (lf 434217) (lf 981902380739747986) (lf 3522841) (lf 14362001486)) (node (lf 15906218125) (lf 120960977617098) (lf 3162451) (lf 16644014200))) (node (node (lf 9597698182) (lf 35738222010417) (lf 1630362445917470794) (lf 10469359644)) (node (lf 32437673631771) (lf 5436448843) (lf 1117027413064843444) (lf 14630469678)) (node (lf 15503532199) (lf 14832836821) (lf 3211559) (lf 128657222615126)) (node (lf 131953275011240) (lf 105180088500219139439820828) (lf 3408225) (lf 131953275011240)))) (node (node (node (lf 1006706695) (lf 12416622741) (lf 1876069) (lf 3309933)) (node (lf 10403111059) (lf 56630151028807) (lf 110016824881924623227781164) (lf 639006)) (node (lf 8117414157133615939732) (lf 1504246261309030414) (lf 136905574121688) (lf 16107044922)) (node (lf 15637749897) (lf 118211594469526) (lf 3277117) (lf 16643981408))) (node (node (lf 11342651529) (lf 66524816023605) (lf 128108608643271) (lf 3309943)) (node (lf 47830836371475) (lf 4899528713) (lf 132506990543024) (lf 524323)) (node (lf 53330676293657) (lf 63228026183699) (lf 3350935) (lf 1015872)) (node (lf 7315234859) (lf 136903762043033) (lf 3342663) (lf 133056342933606))) (node (node (lf 13624270987) (lf 35738222026805) (lf 136905372803303) (lf 10201071640)) (node (lf 84122774184073) (lf 50033081278475) (lf 133605831098546) (lf 16107462768)) (node (lf 1482915) (lf 5973385299) (lf 3408159) (lf 1876046)) (node (lf 1360113478899384334) (lf 120410617757850) (lf 3539287) (lf 1360113478899384334))) (node (node (lf 792721504878035080) (lf 1441187618644951072) (lf 130307900334283) (lf 10469621788)) (node (lf 50029859659795) (lf 5436448781) (lf 942183) (lf 15435874350)) (node (lf 3288670247) (lf 16443416725) (lf 3244331) (lf 14362312790)) (node (lf 11289920812058490978322) (lf 121510666338460) (lf 3514795) (lf 11289920812058490978322))))) (node (node (node (node (lf 155655) (lf 3825639475) (lf 1585320401323098192) (lf 3342691)) (node (lf 936845490254872712) (lf 630857) (lf 1062978719843958954) (lf 128653330300956)) (node (lf 120407060603019) (lf 15906480331) (lf 8121131113) (lf 1015854)) (node (lf 7046832169) (lf 5973401623) (lf 3506479) (lf 128657491050586))) (node (node (lf 4764917767) (lf 1515699) (lf 1876195) (lf 3457393)) (node (lf 14161436819) (lf 98531217821732469624815622) (lf 1067481769849749676) (lf 1875998)) (node (lf 1288047087694594070) (lf 53331750412361) (lf 1711436585663037532) (lf 639040)) (node (lf 32438747488267) (lf 53332287348761) (lf 3473729) (lf 15705350250))) (node (node (lf 1812062219) (lf 12416622745) (lf 127558852821158) (lf 3219847)) (node (lf 118207768879239) (lf 14027399367) (lf 7852679251) (lf 14362001443)) (node (lf 417827) (lf 133605361361107) (lf 3178761) (lf 1876035)) (node (lf 11879686315) (lf 1794139) (lf 3342667) (lf 136355146301546))) (node (node (lf 11611119757) (lf 68723570860077) (lf 136905372803273) (lf 15369175064)) (node (lf 119309428007049) (lf 120410282221707) (lf 68727597867061) (lf 1015843)) (node (lf 1876141) (lf 7852499029) (lf 3178789) (lf 16643981390)) (node (lf 35737416622121) (lf 53332555816989) (lf 3391835) (lf 35737416622121)))) (node (node (node (lf 1138823) (lf 3825639445) (lf 12986944727638820388896) (lf 3342697)) (node (lf 1812127763) (lf 1745097) (lf 68726792478797) (lf 10469998620)) (node (lf 119857170497674) (lf 14027432077) (lf 8121032761) (lf 14362001466)) (node (lf 11342766217) (lf 119311441748167) (lf 3326259) (lf 14630748250))) (node (node (lf 13355835527) (lf 12416508055) (lf 1892455) (lf 3277173)) (node (lf 99516339658901) (lf 127008023044231) (lf 1657386792527921200) (lf 16241279006)) (node (lf 1318945) (lf 62128917192777) (lf 3162371) (lf 827456)) (node (lf 90068884478223274941366282) (lf 53332287234073) (lf 3178821) (lf 16242221170))) (node (node (lf 5033385995) (lf 16711622809) (lf 1908841) (lf 3473789)) (node (lf 963853893275631750) (lf 14564335817) (lf 134706483716307) (lf 1335392)) (node (lf 1466531) (lf 133605092909203) (lf 3277079) (lf 16241279043)) (node (lf 15906250925) (lf 1558296054712582170) (lf 3490127) (lf 16107143280))) (node (node (lf 43432789794827) (lf 68723839311901) (lf 9150666052578913616040) (lf 136349643374616)) (node (lf 7969822190145161576584) (lf 128656552321162) (lf 134706483601589) (lf 548910)) (node (lf 56628003282983) (lf 14832804051) (lf 3309861) (lf 14362124374)) (node (lf 62126769446953) (lf 68725987057741) (lf 3244381) (lf 62126769446953)))) (node (node (node (lf 1335435) (lf 12685058227) (lf 1053968771944571042) (lf 3506539)) (node (lf 5570256915) (lf 1876181) (lf 68726792233005) (lf 475166)) (node (lf 121506572181645) (lf 8707854109071898132620) (lf 136905641238745) (lf 1876026)) (node (lf 15637815465) (lf 118761685926086) (lf 3473723) (lf 15704342624))) (node (node (lf 40133852209159) (lf 101167016493206) (lf 6913024071) (lf 3211639)) (node (lf 17044108140563) (lf 5436416071) (lf 132506990739664) (lf 1335342)) (node (lf 53328528793625) (lf 131955422757064) (lf 3260675) (lf 16107044928)) (node (lf 1417261) (lf 119311441764505) (lf 3293509) (lf 1876092))) (node (node (lf 13624254603) (lf 1414163272302936090) (lf 62129453998121) (lf 10200793112)) (node (lf 84628054252200188107210772) (lf 8560262142083443769480) (lf 134156727894194) (lf 15704342563)) (node (lf 434221) (lf 1089988771796639890) (lf 3391773) (lf 14630469710)) (node (lf 26941189349391) (lf 990912328639266970) (lf 3277139) (lf 26941189349391))) (node (node (lf 14026907785) (lf 1441187618913452080) (lf 1630362445917470762) (lf 10469457948)) (node (lf 50029859676187) (lf 6241755211) (lf 991347) (lf 786478)) (node (lf 127004935774343) (lf 16443449557) (lf 3309863) (lf 131955757547606)) (node (lf 1466419) (lf 121510733455517) (lf 3440993) (lf 1466419)))) (node (node (node (lf 1543626759) (lf 16443187381) (lf 827491) (lf 3342701)) (node (lf 12013723795) (lf 43435608825863) (lf 132507057873101) (lf 14362001438)) (node (lf 8117414157133615939724) (lf 1504245711217672206) (lf 136905574121656) (lf 16241279034)) (node (lf 8560118009301034123400) (lf 1777753) (lf 3350935) (lf 1015904))) (node (node (lf 13490135177) (lf 35737953443865) (lf 128108608643239) (lf 3342711)) (node (lf 47830836371463) (lf 5973352521) (lf 132506722107568) (lf 1335360)) (node (lf 10805813401) (lf 102158438002440724053245970) (lf 3482023) (lf 639043)) (node (lf 4094042157) (lf 136903762026649) (lf 3424585) (lf 136354877866086))) (node (node (lf 11476885643) (lf 35738222026797) (lf 132506789404873) (lf 10201096216)) (node (lf 119307817394327) (lf 58829174300683) (lf 2007157) (lf 16241279011)) (node (lf 1417385) (lf 7852433491) (lf 3440927) (lf 15435874382)) (node (lf 1360112928808026126) (lf 1810525) (lf 3178841) (lf 1360112928808026126))) (node (node (lf 936836692953890952) (lf 581699) (lf 130307900137643) (lf 117658213859356)) (node (lf 32437673615371) (lf 7315628109) (lf 942167) (lf 15704342574)) (node (lf 3825541159) (lf 9003002018649834406036) (lf 3326251) (lf 14630518874)) (node (lf 16308936883) (lf 121510666272924) (lf 3539297) (lf 16308936883))))) (node (node (node (node (lf 548871) (lf 4094074931) (lf 1585320401323098144) (lf 3178857)) (node (lf 1204243) (lf 696393) (lf 129207784521898) (lf 131951865233436)) (node (lf 85772310036618) (lf 13758980237) (lf 8121131097) (lf 524346)) (node (lf 7046897705) (lf 5839151127) (lf 3522863) (lf 131956025983066))) (node (node (lf 13355786375) (lf 12416606359) (lf 1908965) (lf 3482023)) (node (lf 7748434236364146507923) (lf 127008023060679) (lf 1080994217999302828) (lf 15435874334)) (node (lf 1288047087694594062) (lf 62127843434569) (lf 1711436585663037500) (lf 14362001472)) (node (lf 58827831894059) (lf 66526963769429) (lf 3506497) (lf 16107044965))) (node (node (lf 2885804043) (lf 16711622837) (lf 1044962122311188646) (lf 3375485)) (node (lf 14429659287) (lf 14564270279) (lf 7852679219) (lf 14362632278)) (node (lf 811043) (lf 120410819158163) (lf 3277077) (lf 15435874371)) (node (lf 12684992683) (lf 50033349713947) (lf 3359055) (lf 15704490090))) (node (node (lf 13758603405) (lf 68723570860061) (lf 136905372803241) (lf 126454038577176)) (node (lf 6789122479188201341064) (lf 129206375243915) (lf 112434528969722038816768052) (lf 1335420)) (node (lf 1876149) (lf 6241820693) (lf 3195173) (lf 1015886)) (node (lf 62125695688745) (lf 68725718605853) (lf 3473755) (lf 62125695688745)))) (node (node (node (lf 1204359) (lf 7852204085) (lf 1859683) (lf 3359083)) (node (lf 3422740499) (lf 1876169) (lf 68726792478765) (lf 286750)) (node (lf 85837127663781805736280084) (lf 15906611405) (lf 8120901689) (lf 14630469690)) (node (lf 15637749927) (lf 119311441748119) (lf 3211577) (lf 827488))) (node (node (lf 11208417415) (lf 1466519) (lf 7047274595) (lf 3309941)) (node (lf 117108525703317) (lf 117661167575174) (lf 1657386792527724592) (lf 16643981342)) (node (lf 35736342749213) (lf 12396716465226540220488) (lf 3187075) (lf 1876032)) (node (lf 90068884532266470469812234) (lf 66526963769369) (lf 3195205) (lf 16643981413))) (node (node (lf 9597722763) (lf 33539064422427) (lf 66528037642343) (lf 3506557)) (node (lf 1253401) (lf 15638077641) (lf 134706483716275) (lf 1335397)) (node (lf 1859747) (lf 133605361344659) (lf 3375385) (lf 16643981379)) (node (lf 12684992653) (lf 1558295504352788506) (lf 3539279) (lf 136355683172466))) (node (node (lf 43432789794823) (lf 95509714816837451367415836) (lf 1925227) (lf 10201563160)) (node (lf 1269787) (lf 128657491845258) (lf 136905641074869) (lf 639022)) (node (lf 56628003266567) (lf 16443416787) (lf 3326245) (lf 15369683030)) (node (lf 16174686381) (lf 53332555702301) (lf 3318163) (lf 16174686381)))) (node (node (node (lf 1335443) (lf 16443154611) (lf 1089997568963535010) (lf 3539307)) (node (lf 5570453523) (lf 125358554317000) (lf 110016382146554406048989228) (lf 524318)) (node (lf 6936696433977169445004) (lf 1504246261309063238) (lf 136905641107641) (lf 15435874362)) (node (lf 12416524425) (lf 118761685926038) (lf 3506491) (lf 16107044960))) (node (node (lf 1188989886728839174) (lf 1515577) (lf 6913024039) (lf 3252619)) (node (lf 17044108140551) (lf 5973286983) (lf 132506990739632) (lf 475171)) (node (lf 53330676293663) (lf 1728595) (lf 3293443) (lf 16241279040)) (node (lf 3288703019) (lf 136903762043081) (lf 3342661) (lf 128658296356966))) (node (node (lf 10403045515) (lf 1414162721943142426) (lf 108807456308923179341512744) (lf 10200924184)) (node (lf 84628054252200188107210760) (lf 1663051) (lf 134156727763122) (lf 15704809578)) (node (lf 10773348927599370633250) (lf 1089990970819895442) (lf 3490077) (lf 786510)) (node (lf 1360113478899417126) (lf 120960977617050) (lf 3293523) (lf 1360113478899417126))) (node (node (lf 14027202701) (lf 1441187618913452064) (lf 1630362445917274154) (lf 10469507100)) (node (lf 50031738724379) (lf 6241787981) (lf 991335) (lf 827438)) (node (lf 15503515783) (lf 14564368533) (lf 3162411) (lf 133055269191766)) (node (lf 63225878454323) (lf 121510733389981) (lf 3473761) (lf 63225878454323)))) (node (node (node (lf 2617368583) (lf 16443220149) (lf 860261) (lf 3285391)) (node (lf 14161207443) (lf 56630687948871) (lf 132507057873069) (lf 14630469662)) (node (lf 8117414155484147122316) (lf 1712209) (lf 136905573990584) (lf 16643981370)) (node (lf 1400875) (lf 53332287348821) (lf 3375425) (lf 15435874405))) (node (node (lf 900812294652502150) (lf 66524816023593) (lf 128108608413863) (lf 3424633)) (node (lf 10256777027746147745798) (lf 7047094345) (lf 1085497268139327664) (lf 1335363)) (node (lf 10805805208) (lf 120410953392339) (lf 3514795) (lf 14362001475)) (node (lf 3288702989) (lf 136903761928345) (lf 3162443) (lf 15436054630))) (node (node (lf 13624369291) (lf 35738222026781) (lf 132506789404841) (lf 10201186328)) (node (lf 119307280507017) (lf 99739700883462732043010058) (lf 68727597867123) (lf 16241680498)) (node (lf 1482921) (lf 6241853525) (lf 3473695) (lf 15704342606)) (node (lf 1450033) (lf 53332555817045) (lf 3211609) (lf 1450033))) (node (node (lf 936845489046913160) (lf 614467) (lf 129758144512202) (lf 119857237147676)) (node (lf 50029859659787) (lf 7315496973) (lf 843863) (lf 16107044910)) (node (lf 7046766631) (lf 1761367) (lf 3359023) (lf 14630559834)) (node (lf 16308920467) (lf 121510263619740) (lf 3162467) (lf 16308920467))))) (node (node (node (node (lf 155659) (lf 7852171315) (lf 1585320401323032608) (lf 3211625)) (node (lf 1543675923) (lf 11953940565911115726914) (lf 1941613) (lf 133051376877596)) (node (lf 119857237680274) (lf 14832771277) (lf 8121131065) (lf 548922)) (node (lf 11879653543) (lf 5839052823) (lf 3162419) (lf 133055537627226))) (node (node (lf 10134610055) (lf 1515687) (lf 1941733) (lf 3506545)) (node (lf 10182981059645553156114) (lf 118210990497927) (lf 1974385) (lf 15704342558)) (node (lf 1288047087694561294) (lf 62128917192783) (lf 1711436585662906428) (lf 14630469696)) (node (lf 58827831861259) (lf 53332287332377) (lf 3522881) (lf 16108003440))) (node (node (lf 5033287691) (lf 12416524441) (lf 127558852591782) (lf 3391869)) (node (lf 14429642899) (lf 15638012103) (lf 64329148424243) (lf 14630469667)) (node (lf 1368227) (lf 133605361377491) (lf 3162391) (lf 15704342595)) (node (lf 15906218155) (lf 1558296054712647754) (lf 3408207) (lf 133057014022256))) (node (node (lf 1171471) (lf 68723839311925) (lf 8855486620552901755048) (lf 131951596797976)) (node (lf 7969714099905612644488) (lf 129207314768011) (lf 136905641320661) (lf 475182)) (node (lf 1026919682631073954) (lf 7852433429) (lf 3227941) (lf 119861129461846)) (node (lf 62126769446959) (lf 68725987057749) (lf 3490139) (lf 62126769446959)))) (node (node (node (lf 1335431) (lf 4094074901) (lf 106994141352965631956762658) (lf 3391851)) (node (lf 5570224147) (lf 1745101) (lf 68727060930637) (lf 1335326)) (node (lf 85837127663781805736280076) (lf 14832738445) (lf 66528306077785) (lf 786490)) (node (lf 12416589993) (lf 119311441649815) (lf 3359035) (lf 1876064))) (node (node (lf 13355901063) (lf 12013854871) (lf 7047274567) (lf 3342709)) (node (lf 954862087250813074) (lf 126457260597382) (lf 1657386792259289136) (lf 1015838)) (node (lf 53328528793629) (lf 16174948557) (lf 3195139) (lf 15435874368)) (node (lf 129204227498123) (lf 103972048106303450790821912) (lf 3227973) (lf 16644874360))) (node (node (lf 10403029131) (lf 1414163272303001642) (lf 66528037642313) (lf 3539325)) (node (lf 48932092846103) (lf 15638143177) (lf 134706483585203) (lf 15435874339)) (node (lf 434211) (lf 1089990970954121427) (lf 3424537) (lf 1015875)) (node (lf 15906349229) (lf 121510733439179) (lf 3211601) (lf 16241361010))) (node (node (lf 43433863667727) (lf 12685050028) (lf 59930564976683) (lf 10469228572)) (node (lf 17044376608779) (lf 1679437) (lf 1103514964915290292) (lf 14362001454)) (node (lf 10847144904496058220550) (lf 14295916693) (lf 3162407) (lf 126458199326806)) (node (lf 16174686377) (lf 68725987057693) (lf 3375457) (lf 16174686377)))) (node (node (node (lf 89070240874630) (lf 12685090997) (lf 1089999767986790562) (lf 3244397)) (node (lf 10403094675) (lf 1630279) (lf 110016824868412175078228012) (lf 548894)) (node (lf 8117288054694580748428) (lf 1504246261309063182) (lf 136904835801273) (lf 15704342586)) (node (lf 15637881001) (lf 118761685827734) (lf 3522875) (lf 16241279072))) (node (node (lf 10268778631) (lf 35737953542169) (lf 6912794663) (lf 3277175)) (node (lf 47830836387863) (lf 7047028807) (lf 1085497268139327664) (lf 1335354)) (node (lf 53330676293661) (lf 63228026200147) (lf 3326211) (lf 16643981376)) (node (lf 4094009387) (lf 119311441666201) (lf 3211591) (lf 131956831289446))) (node (node (lf 11476787339) (lf 1548349) (lf 108807751456828358694338600) (lf 10201022488)) (node (lf 84628054252200188107194376) (lf 58829979639883) (lf 1099011914909499570) (lf 16107044899)) (node (lf 1417379) (lf 1744981) (lf 3359007) (lf 827470)) (node (lf 1360113478899417102) (lf 120960977551514) (lf 3342675) (lf 1360113478899417102))) (node (node (lf 14027202721) (lf 1441187618913386528) (lf 1630361895557480490) (lf 10469531676)) (node (lf 32437673615379) (lf 7315529805) (lf 991319) (lf 1876014)) (node (lf 1035920284480454790) (lf 16443482325) (lf 3195179) (lf 136353804124246)) (node (lf 63225878437907) (lf 121510666338508) (lf 3490145) (lf 63225878437907)))) (node (node (node (lf 4764852231) (lf 16443154581) (lf 893029) (lf 3375473)) (node (lf 12013756563) (lf 47834057990151) (lf 130307900154029) (lf 786462)) (node (lf 8117414157133615890572) (lf 53331750412365) (lf 1121530463204868280) (lf 1015866)) (node (lf 32438747504683) (lf 53332287348809) (lf 3408193) (lf 15436914790))) (node (node (lf 1138699) (lf 66524816023577) (lf 127008828350631) (lf 3449251)) (node (lf 118207768879251) (lf 7047159881) (lf 1990771) (lf 639011)) (node (lf 319523) (lf 133605092925651) (lf 3547567) (lf 14630469699)) (node (lf 7315267629) (lf 977398781112287384) (lf 3195211) (lf 131957099724906))) (node (node (lf 13624500363) (lf 68723839311931) (lf 136904835915977) (lf 119856968712216)) (node (lf 119307280490633) (lf 99740291233316286277107722) (lf 68727329415221) (lf 16643981347)) (node (lf 1876137) (lf 7852466261) (lf 3490079) (lf 16107044942)) (node (lf 35737416622125) (lf 53332555817037) (lf 3277145) (lf 35737416622125))) (node (node (lf 936845490254889100) (lf 680003) (lf 129758144512170) (lf 10469769244)) (node (lf 50031738740763) (lf 14027432139) (lf 1684412238985478230) (lf 16241279022)) (node (lf 3825606697) (lf 5973401683) (lf 3408175) (lf 15369715802)) (node (lf 1089970077883973778) (lf 53332555800657) (lf 3195235) (lf 1089970077883973778))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5224bc41f092d 0xb2c14a47d3864e 0x1f5e32885568fab 0x1f6e09187d98b3a) (w 0x16723eec3ad0cc9 0xeb433347df8ca2 0x48a3f0c7c90f2a 0x14fc2d347e381fe)) (q (w 0x1eec3ee87908b4f 0x9e429e85a48fbb 0x18fc31e47e58abe 0x1f9e07f870e8c7b) (w 0xa523f4c4110881 0x19442be47eb876e 0x1fbe09a84088fdb 0x49c3f8c7d70bdd))) (q (q (w 0x163e328858e8fe7 0x1f7c2be47f58bde 0x1fde0c6846a8afb 0x187a3fcc2ff0fa9) (w 0x14fc2b047fb8ca2 0x1ff63f6861e8ac3 0x15723ffc1e704f1 0x1a12400c5810c4a)) (q (w 0x97433e480384ba 0x30c1cb480584ea 0x13d427b876e900f 0x1eec27e87769013) (w 0x3fc092480b9012 0x1bba407c135101b 0xf5a408c70109ee 0x6940eb481380aa)))) (q (q (q (w 0x158c3208586902b 0x9ca2c3c15503f2 0x2004092481784be 0x206e2c7859c9033) (w 0x4d412f8275049e 0x17ac31a85ae903b 0x14821f8c3f1050e 0x1f6409345eb8772)) (q (w 0x19242f8481f84ee 0x1b1400b48218c8e 0x20962a086449047 0x1694413c5f90bed) (w 0x9dc415c4071053 0x172631285c8905b 0x160c2e5c5f90b95 0x155a418c319105f))) (q (q (w 0x1fc42034825904a 0x191c324859e9067 0x4040818016906b 0x20e632885e0906f) (w 0x14f42ca483b8bde 0x20fe3248590907b 0x20f42f348418ab2 0x1adc41b870c907b)) (q (w 0x1b2636480169087 0x5a422c8390c89 0x1aec00b48478dca 0x1b2e36580168d77) (w 0x16d235bc6b7002d 0x21262b682870a72 0xe4a3f5c3b30fd5 0x14ec2c0484b868e))))) (q (q (q (q (w 0x21362d181d90b03 0x41e0848011020d 0x1612084c1f304a1 0x192432345858a7e) (w 0x14f629e855e909f 0x157e34a882d0d3d 0x5542c686430ac9 0x1da427b8798905b)) (q (w 0x1db4362816690a3 0x214e2d582868d8b 0x1b963d986e502cd 0x1ece38584f70e39) (w 0x215634d84f70d59 0x14e60aa85390ad9 0x82e143820b0b6a 0x134a2b6c09d07a9))) (q (q (w 0x17ba42bc4230852 0x20a413b48598fda 0x21761a4839490b7 0x217e39b84f30e69) (w 0x11fa430c09f002d 0x213413b48638822 0x219e32885c490cb 0x21ae18c88698bde)) (q (w 0x1f2a436c6490bc5 0x1572437c7bd08b2 0x21ce18c88718b92 0x21d63b984590edd) (w 0x1db2439c873024d 0x1a2a43bc7af09ee 0x1c6a43cc25f04ba 0x1c0a43dc68704ba)))) (q (q (q (w 0x49a43ec67104d6 0x20b412047e58fca 0x5a43fc7ad105b 0x1b0400b48818d66) (w 0x108c21484d08d83 0x76440081269107 0xd061a08394910b 0x51c0bb48878766)) (q (w 0x61c0c684ba82ef 0x13f427c87749113 0x1a9407886809117 0x10a428d488d8e2a) (w 0xb3c25d488f884a 0x14ec31148918596 0x17424084169127 0x1bbc1d08700912b))) (q (q (w 0x1e6c1f2877a912f 0xc2425248998cfe 0x1944306489b884e 0x9940d282528c1b) (w 0x14402b8078913b 0x228641a8274913f 0x128a169c19705a5 0x190429548a3884e)) (q (w 0x5540048563114b 0x22a60d281da914f 0x22ae0eb857d04ed 0x14ae296852b0011) (w 0x15fa296c84f0c41 0x22be2c888ad8c92 0x94a458c36b07f9 0x69438048b39036)))))) (q (q (q (q (q (w 0x14fc2cb48b58e3a 0x53421184148a7f 0x165e2c78644882b 0x22de02d805d0909) (w 0x121245cc4870a49 0x171245dc05700b2 0x14ec2d147fb8ff6 0x1894308453b8c46)) (q (w 0x11d245ec5930c47 0x22f412948bf834a 0x192430748bd88ea 0x1ff63fe81d69183) (w 0x1742307c8ad0c1d 0x16f22e8c5ab0c82 0xb742d585bd8c82 0x122429448ad850e))) (q (q (w 0x23161a383d89187 0x19d2463c4890959 0xc41cc48c984ca 0xdc414a402d805a) (w 0x12e40c984689197 0x69438244698966 0x233e1b58294919b 0x1464290821b09dd)) (q (w 0x164432485c691a3 0x112c26d85188b23 0x14740cb846691a7 0x1ff425641978a32) (w 0x1504322852891ab 0x2445285aa8a83 0x10a446845ab850e 0x112c28d48a58a32)))) (q (q (q (w 0x2126424815491af 0xab2209c4230825 0x216c20248d9858a 0xfe414783fa90b7) (w 0xfee2fc862687f3 0x201a46dc3470729 0xddc26848078fd6 0x237e1a183d511bb)) (q (w 0x23861cc82c50729 0xc3e183830f00f9 0xf52471c7f10809 0x94a472c3d90602) (w 0x19242ac48e784ca 0x23ae420825291d3 0xf541e8805d05d5 0x23be135827491db))) (q (q (w 0x1782251c30d0945 0xdea2a0c3c70a82 0x100a1bdc391071e 0xe46193831710d2) (w 0xf2478c48908e1 0x654479c0250592 0x23d622c84ba832b 0xf2a2f1c8e90bc5)) (q (w 0x128a474c2d701e6 0x128e25d84b30396 0xf1c30886250bc9 0x128414a461188ee) (w 0x1022312c891096a 0x23e609288f78fe2 0xba247dc0f10245 0xf2a47ec295067a))))) (q (q (q (q (w 0x20ec20248ff87c2 0x17da481c3c91203 0x7ac25543fb87f6 0xd1c378445188a2) (w 0x59c24e846a920b 0x13c2483c4eb09ce 0x242626884d9042a 0x242e20488690629)) (q (w 0x1a4247bc8f70245 0x13d437c490d8266 0x1174221490f8e02 0x1022489c1711223) (w 0xeb420249158646 0x246619386fc922f 0x1bba48dc3e10e05 0x247e37c891d89fa))) (q (q (w 0x1952490c4f50e01 0x246c20249238266 0x1f8c2ab86510bde 0x24962f884048aaf) (w 0x155e34885570dcd 0x24422dac5b5050d 0x5ce0b384a502e6 0x241c22080310885)) (q (w 0x1344275817302b6 0x155a488c28f0822 0x19522abc6910266 0x20d42944927818a) (w 0x97c09c82751253 0x1bcc2ab86549257 0xe4c058839b0766 0x1bc4157891d0732)))) (q (q (q (w 0xabc1c945578df2 0x9442cb8528925b 0x3b40f986e704ca 0x20de35988370ce2) (w 0x13523f8c7f10245 0xf6c1bb8703106e 0x121c2ab83d907a2 0xdcc496891e8aaf)) (q (w 0x155e2ab847909a2 0x20de34880ff11fd 0xec4497c0c90729 0x247c37c84f50e02) (w 0xfec20145578aae 0x1fec25449318952 0x59a3fdc3270fa6 0x71c25289339226))) (q (q (w 0x5c422149358822 0x1bf424e8932926f 0x191c32485c70fa6 0x1bdc35983e10a46) (w 0x121416a86f3090e 0xe4c14b86ed126a 0x136c35986f7051e 0x1344381837309d6)) (q (w 0x1102499c5570822 0x56c4838935855a 0x117449a49078822 0x24cc48384a502ce) (w 0x1bdc488828f0de2 0x104426884eb0d66 0x17443049078aae 0xddc48388df07a2))))))) (q (q (q (q (q (q (w 0x104448884d109b2 0x155e37b86b30aae 0xe6c430c92f1259 0x241e37683270806) (w 0x19c09581dd00fd 0xc6420384ad1223 0x1bbc376829d064e 0x17c42e38621120e)) (q (w 0x136c29186470c92 0xa7637c870309a2 0x1a4409980ff11ed 0xe6c1dc80b10caa) (w 0x241e37383930732 0x24bc1cd88d71261 0xc9c1248907055e 0x247437c89210dda))) (q (q (w 0x1acc26681fb02ce 0xf8437c86fd0dee 0x24b6124852091af 0x113438084e902ce) (w 0x100c254839b0896 0x17c431086ed064e 0x136c29186470c92 0x1acc14e88d709aa)) (q (w 0xc4424f8309090e 0xf8424d86f90dfa 0x1bdc2ab82950e06 0x113619384ac853b) (w 0x1bc214ec29d0de5 0xc34181829d07a2 0xa7637b8557052a 0x13c4323c461126d)))) (q (q (q (w 0x134426c821502ce 0xa5424f829d0822 0xa7637b86b30aae 0xf242abc83b080d) (w 0x1ba446bc0ff026a 0xc9c499c6e70d22 0xcd438183e10dda 0x247249ac6fd053a)) (q (w 0x1bca49bc295067e 0x126c49b4939926a 0x1be414e86f71272 0x1bc41a3891c926f) (w 0x24de37c829d126e 0x1ba407f81351205 0x6c249cc6e70d22 0x127c24283d700b6))) (q (q (w 0xd0c14a8303061a 0x624290493b8822 0x24ea0c4c4610886 0x24dc14e86f70d66) (w 0x24ec49a86f09277 0x7ec26949358de6 0x16bc143493b89d2 0x12a429685228b5f)) (q (w 0x24fe2848505127b 0xab24a0c1fb02cd 0x250e22084430062 0x1fde22087f70891) (w 0x25024a2c4590a31 0x134c208894308ba 0x126c14a833f06da 0x1bdc3598935093a))))) (q (q (q (q (w 0xa7649b8411053a 0x1ba249ac0ff0d21 0x2506127893784be 0x2fc491c9230d21) (w 0x241a4a3c6b3002e 0x14541194907855e 0xb54240494989aa 0x17144a087d3033a)) (q (w 0x17bc2fc86510b2a 0xc9c1f084030bee 0x1b9c4a481f30e06 0xb40648399052e) (w 0x1bb4193829d120e 0x171637e88610736 0x12040ce88e70dcd 0x100c2fb85f90b2a))) (q (q (w 0x1bb443083270736 0xf6c1fa86710e06 0x239417080ed07a2 0xa5414e85c50de2) (w 0x171637986fd0dee 0x1b9c2fbc0ff04a9 0x239e09786908ca3 0x119a2e2c5c5123d)) (q (w 0x7ec26a4907831a 0x92c1df494189d2 0x3fc1e549498a36 0xe6406283c09297) (w 0x16cc143494d8726 0x253e17083d08b67 0x171637c85c51241 0x216c0ee832f0971)))) (q (q (q (w 0x1ba4373813304be 0xee432a83e10d22 0x1be448e88610736 0x1bdc14e82950b8a) (w 0x243e381890f0de6 0xc1c0d881c30971 0x1acc47283d100b6 0xa1a4a8c2e10902)) (q (w 0x254437845d18ba2 0x1bdc14a85c5121e 0x21ac20445c5853a 0x243e1d8886090d7) (w 0x14724a8c1350dd1 0x17e42f349538776 0x1714487891e92ab 0x9d43ef85e08b8b))) (q (q (w 0x7cc0ce86508bc3 0x17c17446518d22 0x249a3efc47f08fa 0x2482493c6e9047e) (w 0x5a2e2c6f90b8a 0x20441ca892f0136 0xdcc273805f0d66 0x20da359c4d909a2)) (q (w 0x1b9c2ca85f90bce 0x1acc43145e78ca2 0x171414e841108fa 0x13642f387028ca3) (w 0x165e2cb85268bcf 0xa5417085e70de1 0xb5437b86f30ca2 0x1714431841108fa)))))) (q (q (q (q (q (w 0x116425945c5853a 0x104e0a684128bcf 0x13ba0ffc14b03fd 0x53420b44ef8852) (w 0x6c60a481b0882f 0x119a278c42909e1 0x10942354467884a 0x129621384a488d7)) (q (w 0x11520d5c1410355 0x9ec1514455883a 0xb7e13e82de8547 0x6b216ec27d05b9) (w 0x107422b41ad8282 0x139621084e488af 0x12620fcc14303f1 0x107c24a4499883e))) (q (q (w 0xcee13f833a892b 0x5ba0d4c1410351 0x514207416f827e 0x194605f8886881f) (w 0x21fa2c3c1430b0d 0x53444a46b38dbe 0x5ce0078172906f 0x2229ac5350011)) (q (w 0x14bc00445378a6e 0x14c629880088a5f 0x552004c5330011 0x15940aa45338ac6) (w 0x15962b381548ac7 0x5522b3c56902a9 0x16b414341558ad6 0xa1e2d882868ad3)))) (q (q (q (w 0x13fa160c5bb0581 0x18cc27f456b8c6e 0x16c631c84fe8b5b 0x13fa2ddc63b09fd) (w 0x19242a944ff8c62 0x153e31f854e8aa7 0x1552160c63f0581 0x16a42a845558bf2)) (q (w 0x16a632085fc8aa3 0x15ba2a3c6410a8d 0x19042ba456f8c82 0x13fe32084fe8aeb) (w 0x15da2fcc6430bfd 0x190c2df45778c86 0x14be321852e8b7f 0x15a22b1c6430ac5))) (q (q (w 0x18d429845698c86 0x159631a85648a63 0x222d7c6350b5d 0x18742b340098c3a) (w 0xa1e30e82868acf 0x14d22eac5ed0ba9 0x17b42d945358bda 0x15ee2cd857a8b67)) (q (w 0x14da2c5c59b0b15 0x51c00b45378b36 0x5660ac8016828f 0x5a0a6c14d002d) (w 0x52c00b41498292 0x55e0ab80168297 0x5a2cdc6bd002d 0x1a3c00b45ed8d9a))))) (q (q (q (q (w 0x17fe36880168bfb 0x5a30ec6dd002d 0x1b8400b46318db2 0x5e36a80168c67) (w 0x59a007c00f02cd 0x540b340138026 0x106c140840e802b 0x103e211841682cf)) (q (w 0x5ca20bc05b106d 0xaac1a84173884e 0x171a31ac0a30296 0x3c0a5463790da) (w 0x97413a46398026 0x18fe18684b88c77 0x2372320c24d08e9 0xdb426c464386d6))) (q (q (w 0x21c4092464989a6 0x228a35ec31b0d1f 0x1b3625984bb0396 0x49c05d80b90a6d) (w 0x1b4613485388173 0x3d429488450795 0x25121f2c26507ca 0x14ec13b46d589ce)) (q (w 0x24a413b46d984be 0x1b8604e83508dbb 0x136241bc0a306a1 0x14dc301487f881a) (w 0x3c440488782ce 0x135244ac013002a 0xcd443f48dd866a 0x1164251487f83e6)))) (q (q (q (w 0x121c0ee86dc9243 0x1b7622c84b30976 0x255e06380c91101 0xc524acc2ab0731) (w 0x169c13a495b852e 0x122416b854092bb 0x257e2f183c88a83 0x1a424b0c5c90635)) (q (w 0x256c1c949638246 0x25960e384a492b7 0x2c41cb4967890a 0x12542d9861892d3) (w 0x22024b6c1c112d7 0x25be1ca892f0132 0xf5404c805d1101 0x25c61ca892f07a2))) (q (q (w 0x213c2924973867a 0x25de24484a892eb 0x25e616a80ed07ad 0x250a4bdc2d507a1) (w 0xcd41ca497d88b2 0x8d426d851c92ff 0x260e11583949303 0xe624c2c4db1279)) (q (w 0xa1419d49878056 0x14dc2dc85d70546 0xf2c00f80430126 0x22522ebc7d3078e) (w 0x4dc42d48958dee 0x17462e8833a9313 0x1f4c4c5c01f0545 0x100a4c6c327062e)))))))) (q (q (q (q (q (q (q (w 0x2544348498f904e 0x16e24c9c4051323 0xce4021801f0a6e 0xf2c3e98317131a) (w 0x1a424cac327078e 0xb541e349978242 0x1714208833508fa 0x16e404985369333)) (q (w 0xf2c4cdc049003e 0xe444c687d3078e 0x1bec22782d708ea 0x1bac243829d1262) (w 0x24e2227c3270d62 0x225249cc39b066a 0x4e413a498d83da 0x171419a8932933b))) (q (q (w 0x1c0437d84f30dfe 0x267e37e832707c2 0xf1c14b83350725 0x13cc38049a18fa6) (w 0xe4c04e83549347 0x185c24a409d872e 0xa9422d8440934b 0x26a61528440934f)) (q (w 0x267c4d5c2890fbd 0x121c24486fb0822 0x1c0c27a893f0df2 0x268c37f83c30e02) (w 0x269a4cfc6fd064e 0x24c19d49ad8822 0x12e416684b4935f 0x26ce4d6829c9363)))) (q (q (q (w 0x59c19d85d50c01 0x23fc1e384710126 0x148c32288390c1a 0x1bec16b87030bab) (w 0x1be437f84871366 0xaac0ba8448936b 0xb941a58881136f 0x26b423e87df0b8a)) (q (w 0x9e437442e58822 0x26bc1e349b983ba 0x262c18a49af91fe 0x26e425c498b862e) (w 0x17244c5831d0802 0x26bc2f485e50b4e 0x15a414385b70ba6 0x1bac37a85d50916))) (q (q (w 0xb9437d870305ae 0x143428286f9136a 0xe841d483c309ea 0x268c37f8897074a) (w 0x262a200c99f0e02 0xf1c1e587d31336 0x1bec16b84750722 0xac4152844b0fd2)) (q (w 0x1bac243844f1262 0x113e37c83270d62 0xf0c20889ab1331 0xb5c2eb83908bab) (w 0x183422785d50df6 0x17bc37c88671072 0x100c27a881109ee 0x1c0435886eb064e))))) (q (q (q (q (w 0x113e20089a30dfe 0xb922eac4111211 0x24c44342e59366 0xf1c2388043003e) (w 0x183418a83170796 0x100c2f788671072 0x24d437345d785ae 0x148a4cdc3cb110f)) (q (w 0x180438185b309c2 0x188c322847102ce 0x1bd44cd85e51072 0xb9437d87010dd6) (w 0x121c1e186ff0df2 0x121c2eb8323063e 0xb5c20086b10dd6 0x13d437c82e50df6))) (q (q (w 0x113c37e88110e02 0x266e1e189a30dfe 0x16dc19d82851315 0x24c004852f0ba6) (w 0xf2c1e38043003e 0x219c41c8315062e 0x25322dbc4030bde 0x249c0fd8233087a)) (q (w 0x7b42888895046a 0x12cc25c844b08ba 0x264c2f9863d0e02 0xcd42e8835706b6) (w 0x1bd41e583c70126 0xb9437d82d70dd6 0x12ca049c3c30dfe 0x17bc41c809308b6)))) (q (q (q (w 0xc8c18f8991080a 0xb5c4cd85b7063a 0x13dc37c82e50df6 0x113c37e84f51022) (w 0x1c0435886eb0802 0x24e4d186ff0786 0xe5a172c41108f9 0x246c0494357818a)) (q (w 0xa541a185c48127 0xb8423e44018dee 0x40c440444f8936 0x246e1e883d70692) (w 0xc6418a804705bd 0x249e182807a808f 0x248e4a380c31245 0x1ea4a3c0c912b1))) (q (q (w 0x8cc18280e101c6 0x10fc3fc88ed0782 0xe641b98411058a 0x31c03884d509b2) (w 0x25bc4a38881013e 0xd1c1e883d500ba 0x13d427986f90dfe 0x20441ed87010dee)) (q (w 0x2202070c0930de2 0x2c44b140e38692 0x20461a38970887f 0x19c24acc5390c15) (w 0xb8420048e791ce 0x231408183fc8803 0x25be410840492c7 0x97c09a89718a4e)))))) (q (q (q (q (q (w 0x262e37486e70d22 0x264613a88290809 0x1ba4348825f026a 0x97c4ae85fa9327) (w 0x141c4c986e692bb 0x38638080e11316 0x116c4708231088d 0x3843814993854a)) (q (w 0xa24145896281c3 0x258e1a385c505ce 0x236a4cdc1031189 0x195427986ff018a) (w 0x3841cd8897075a 0x24e38080930de2 0x1292070c0390335 0x121414e81c70512))) (q (q (w 0x11220cdc41105ca 0x136c26948978552 0x225e0ba8896933f 0x268e22482c70885) (w 0x13c24c4c25d1311 0xc7425949ab843a 0xb9418087de935f 0xaac1cb49b38822)) (q (w 0x26e64198122936b 0xf5426a80ed0211 0xba400883509377 0x123e24784a8937b) (w 0x26fe144845b0d99 0x4405082eb07ad 0x267a4e0c8ed06a6 0x257c091499f881a)))) (q (q (q (w 0x270e29c862e92bf 0x271605a806b114d 0xa52049c0930de5 0x25924e3c3f507e6) (w 0x259623e8485061a 0x146a4e4c3b50529 0x9d4293823509b6 0x17ec2f885a7109e)) (q (w 0x272e36e831d080e 0x27362b285790355 0xe5a4e5c4591395 0x208429449cf854e) (w 0x27461f78265080e 0xc9c4e9c9210df9 0x19c24eac6f7063a 0x6a415889d1138e))) (q (q (w 0x182c2bc82db08ae 0x14e42b288f108e6 0x60c0dd84df0982 0x12a425685230a52) (w 0x1ac437a86f70912 0x17d444985ef0c1a 0xf6c20385f1109e 0xa941da83968c17)) (q (w 0x275e11a827893a3 0xd241a288d911a1 0x110422180311102 0xdb446843458dee) (w 0x1fe24ecc459128a 0x11e425989d906d2 0xf541eb82e7068a 0x14821a2c4590dee))))) (q (q (q (q (w 0xa524edc443044e 0xe2c1d883d105c2 0xc44ed88d9058a 0x26324eec4410886) (w 0xf4423c84b5031e 0x234429089d909da 0x1bdc22c89dd128a 0x9e411a851a931b)) (q (w 0x7743fc86e906e6 0x1bdc23c84b50966 0x126c19784b293b3 0x102441489d893bf) (w 0xd4a4ecc39b12a2 0xf4405083691392 0x11e44d789d886a7 0x26344ee89df06a6))) (q (q (w 0x24c37b8459068a 0x118c14a43458de6 0xed41d8829486a7 0x127c02d81b0931b) (w 0x22e24d7c47d090a 0x156426d8417109e 0x324091851d1102 0x10e41cb80b10452)) (q (w 0xf5c1a480ed135e 0x117c14a82e107a2 0x97c37b897311a2 0x8a637487030dce) (w 0x7a4101808d1389 0x48c092825103d6 0x14fc076827704ea 0x17ec1eb85a70ac2)))) (q (q (q (w 0xee43f782e10caa 0x97c114839b131a 0x1ba43738327026a 0x1bbc37c83450dfa) (w 0x1bd437b84fb09f2 0x1bfc04986b10dd6 0x1c0c37886910de6 0xd1622f89a88453)) (q (w 0x250a45cc0c91369 0x275a4d4c441058a 0xeec14a49af8b4e 0x13ec37749c5877a) (w 0x275e27c86f89393 0x23424ecc9a913b5 0x11644a289dd86ee 0xdc418387d493c3))) (q (q (w 0xa2c23188d08fab 0x1f5424d84b293c7 0x1be422c89e1131a 0x1bdc27d84f90dde) (w 0x23424f2c6ff0126 0x19c41f989c708be 0x9d24f3c6f7025e 0x260612f85271302)) (q (w 0x256a4f4c6e90dce 0x27a24adc2d5079e 0x17ec2f885a7109e 0x1c0c4f389e9880e) (w 0x279437e832707b6 0x3c412949eb8126 0x19c437486e710fa 0xc341fa8481033a))))))) (q (q (q (q (q (q (w 0x1bbc29f898d05c2 0xe6c20184fb0bf6 0x1bfc04986f713d6 0x279437e832707b6) (w 0x8a437f89d70de6 0x260a114c6f10d22 0x250c2908443067a 0x260e22c89e311a2)) (q (w 0xa5c17180e30725 0x112c22f87fb052a 0x25cc48d88d105aa 0x97c13a40e38dee) (w 0xfbc07186708ff7 0x13ec37788b9080e 0x1bfc0498703064e 0x112c4b988d081c7))) (q (q (w 0x38c2fa88930952 0xc9c27d86ef12a2 0x24c37b89830dfa 0x4041ea40e38dfe) (w 0xb8c440834912e7 0x1224071491b9236 0x1c0c37b89830dfa 0xfbc36e40e38126)) (q (w 0x1ba4338887d0ff2 0x2634381891b07a2 0x9da36ec3b10dee 0x4cc36e487d84be) (w 0xee41c582ab0caa 0x24c22c89a90882 0x1b7637d840f01c6 0xa5c1c5897b1215)))) (q (q (q (w 0x112c220891b8736 0x13ec44986ef0952 0xc9c1cd84090bea 0x19541dc89c892f7) (w 0x12244bd80930266 0x1bfc07186dd0dfa 0x275c38186fb081e 0x1a4437986f10dfe)) (q (w 0x11644ed40e38452 0x25ee0f982328dbb 0x260c4f3860b0df9 0x140437b842b13aa) (w 0x1bec20786ff0126 0x260e37f89d70e06 0x1954099860b13a5 0x275427d86ef0772))) (q (q (w 0x1bec04985010856 0x275c37b87d50e06 0x8a407186ff1306 0x38e34886f30de2) (w 0x8a614582cd11a1 0x272c37e832713d1 0x254437386e904be 0x24c34884f90df2)) (q (w 0x38c38183e10dfe 0x234c254460b8de6 0x213c2fa88930a46 0x91428e48d18be2) (w 0x260e230892c91a7 0x12ba4e4c03901d5 0x183447846d98db2 0x24f430f84c113a7))))) (q (q (q (q (w 0x1bf419384890952 0x112c27c86f908b2 0x1bec16b86ff0126 0x29a260c0e307c2) (w 0x48406a80d10412 0x29e058869101e6 0x149c00485450732 0xcdc19c82970572)) (q (w 0x7c02183350986 0x23fc1e38315132a 0x1bbc35886eb0722 0x219c2fd855109f6) (w 0x17c442785ef1072 0x3461f083270806 0x4861cc843908f9 0xf14090890d087d))) (q (q (w 0xf22090c2d5066a 0x20e40688121110e 0x17ec2f784870ac2 0x1bf419384031262) (w 0xe6c22584c108b2 0x195407183e10856 0x1bfc27d86ef0772 0x29a068c60b0126)) (q (w 0x149c2a288530572 0xce4004852b0732 0x10c19a84c3066e 0x23fc1e38297003e) (w 0x20e44278315062e 0x17bc2f8855110ce 0x1bac37a84030bf6 0x13ec37783e10d62)))) (q (q (q (w 0x29e12f86e6803f 0xe6c25d81dd10b6 0xee432a86e90272 0x48618e83270dfa) (w 0x7e1cd801f0dfd 0xcc14d84530581 0x15e429885af0aca 0x95424882610356)) (q (w 0x13241e285230a4e 0x1bd426183370672 0xb6416b86b10dd6 0x6ae12f885a8067) (w 0xbbc01989350791 0xee432a86f7131a 0x24c37f84fb0dde 0x20e42fd853f0be6))) (q (q (w 0x100c2f8884f0bde 0x182c1cd80e307c2 0xcc4ef86fc8067 0x7c16b86fb0dce) (w 0x195406883e10242 0x1bbc4c682ef0772 0x24c37b86ff09f6 0xf2a00fc0e30c16)) (q (w 0x7c38140339076 0x7e37f89d70de6 0xb3c2e283e11271 0x13f417286f881a3) (w 0x1bc41a382e10dde 0xa741b4829501a2 0x34637b82cf0b8a 0xb144d4838b0b89)))))) (q (q (q (q (q (w 0x1712071c7e90822 0x13f437783b51272 0x24c06880e30df2 0x171448283e1003e) (w 0x1be427e86ef076a 0x24c00f80d101c6 0x12bc488840681a3 0x172444985f1062e)) (q (w 0x1794436830505fe 0x266419382d50fbe 0x117c37e819b053a 0xf841e1841108b2) (w 0xe4a071c44b0e06 0xcd4090c5c5058e 0xb06193829b9266 0x234a16cc951080d))) (q (q (w 0x7b425c430589d2 0x17c416c4337863a 0xcdc14d42d990da 0xb0437e8465112a) (w 0xb0437e429b860a 0xf8414d829d08c6 0x7c38180d10e06 0x38c37c891d0126)) (q (w 0x149a071c01f0126 0x4e4053829b9142 0x8d412586e90caa 0xa7628c852109b6) (w 0x34404983e101c6 0xd1c09040e38e06 0x117c200819a8243 0x1bbc27e86f908b2)))) (q (q (q (w 0x255c1ca41218242 0x66e408834712c6 0x276a160c34d09b1 0x13f437c83398822) (w 0x1bc4090819b0dde 0x24c38180d101c6 0x2462068c01f0de6 0x1bac37c85b708b2)) (q (w 0x122449840e38d62 0x24e42684121864e 0xdf4071842b0826 0x144c16b801f097e) (w 0x24c37d839b07c2 0x38c22c891e81c7 0x24c22581210dfa 0x38e1f0839b0df6))) (q (q (w 0x13a42fd89af0a35 0x7bc09c8895080a 0x12ec37481dd03da 0x16dc18e83270dfa) (w 0x7c25f86b10dd6 0x274c2f7419b8126 0xc9c0908403085a 0x1ba409c81aa8723)) (q (w 0xe6c37b862503ba 0x10cc1268476878b 0x213c18a83cb0a4e 0x17c443388390c1a) (w 0xf8416b84030bde 0xc740f784ba8803 0x136c1e288950802 0x24e44a084d10dce))))) (q (q (q (q (w 0xe4437e83b1003e 0x24c1dc86550336 0xb5c1cd83e106fa 0x4e412f85e08723) (w 0xf1637483c70dce 0x1284200c1ed0979 0x10ac2098390885b 0xdf41dc86550336)) (q (w 0xe6c37d82d70126 0x175a0cdc0e307c2 0xe461f083270912 0x272a21fc25f1395) (w 0x1ba432a8139014e 0x24c28d84538496 0xb2c4df44c187c2 0x132626d898a8987))) (q (q (w 0xe4437e83e10982 0x1ac425f86fb0736 0x1be400f80e30dd6 0x1c0c0cd86ef09fa) (w 0x1022071c6f301a2 0x19520cdc2751052 0x8d41258335078a 0x24c00f851d09a2)) (q (w 0x265c1e5439187c2 0x187c4338839062e 0x122446884a9080e 0xf161f082d7064e) (w 0x1a4407f82d911fd 0x128419b83e10dce 0x22541c884e7052a 0x11942318413060a)))) (q (q (q (w 0x1bdc1e286fd08b2 0x1bec16b8093003e 0x10b436642d98896 0xa740494337863a) (w 0xa7638182d907c2 0xb6643388391341 0x34437980e30539 0x1bf422c841281c7)) (q (w 0x112c289812109a2 0x115a14ec39b0df6 0x181c21584e5050a 0x159c2b184130c56) (w 0x136c10881bb09a2 0x12b429185290306 0x17d42f88893109e 0xc9c24481210806))) (q (q (w 0x88c26a4285897e 0xc0c1e843918a36 0x10b444a43c5861a 0xc7425e842d83de) (w 0xa742648390897b 0x7c1a380930736 0x48437e429d8e06 0x115a260c44b08b2)) (q (w 0x92c30383bf0562 0x136c108851b0ac6 0x148c29481830376 0x17c4449884f095a) (w 0xa1420183690bea 0x140419384890242 0x114c04941218736 0x132428d42858e06))))))))) (q (q (q (q (q (q (q (q (w 0x1bd409086fd050a 0x1c0c260801f0d62 0xa7437784fd0df2 0x1bec1cd80e30de2) (w 0x48604986f301a2 0x1bf4058832711ed 0x104c21c84590732 0x4cc1cd851309a2)) (q (w 0xe62142c3b90caa 0xe6c48d88f70162 0x12f214ec3d501da 0xc9c37e839109d2) (w 0x1a440998285053a 0xf541e2865501da 0x1bdc1a3898d0772 0x1a443f786e8850b))) (q (q (w 0x112c2548627104e 0x122437983270736 0x66a14ec0d10df6 0x1ba4373813904be) (w 0x146c11a824b0caa 0x13344ec419b8126 0x220406081750466 0xa240818101077e)) (q (w 0x145427388ed07aa 0x1be40cdc39b0336 0x19c414286ef09fa 0x1bc409083db07de) (w 0x24c00f80d101c6 0xe4614e86f3064e 0x11cc12f82db0351 0x169c306827511e2)))) (q (q (q (w 0x18042fd85ef02ce 0x16d42d984090af6 0x225415881390366 0x92432a83bf0dd2) (w 0x1bd411a82450496 0xf9c1cd84bf0dd6 0xa1437784fd07d6 0x38c378812107b6)) (q (w 0x1bcc1938093003e 0x6a606886fb0912 0x6a428d84cb1351 0x13f437c839106d2) (w 0x4841ed82850dde 0x24c00f80e30de2 0x6a614e80d10de6 0x66a14ec1390811))) (q (q (w 0x1be40d486fd08b2 0x19c414286ef09fa 0x1bc409083db07de 0x7c37980d101c6) (w 0x10b425d419b8126 0x25040cd831d0d9a 0x1be40d486fd08b2 0x1c0c14286ef09fa)) (q (w 0x38c378812107b6 0x24c00f86f301a2 0xda426589488337 0x11644d484c30336) (w 0x13f437c81a90dfa 0x7c38182850dde 0x1bc406886f30126 0x48609083db01c6))))) (q (q (q (q (w 0x1bf426884891309 0x21844ea84590872 0x1c0c37d844b058e 0x239a0cdc39307b6) (w 0x219c4ad88c50206 0x101c29189230c8a 0xf6c28c88d109b6 0xc9c1a383951022)) (q (w 0xa520d4c7030912 0xa944908285860e 0x104c11284d88723 0x146429084e70722) (w 0xe4c0cd81a90dfa 0x1bdc4088347072a 0xe8c14e419b8df6 0x6a612586550dd2))) (q (q (w 0x136c29289370dcd 0x6a4310884f0a3a 0x12242548627104e 0x116437e83270896) (w 0x9d21c8c6f90126 0x17ec09c85a7014e 0x92c0d486550dd2 0x1484053c093046a)) (q (w 0x1bbc27e8391064e 0x1c0c049801f0336 0xcdc44a41a98df6 0x14844c18305014e) (w 0x1be41c881a90dfa 0x1c0c0cd86ef09fa 0x48437d8093003e 0x1bcc06880e30de2)))) (q (q (q (w 0x24e1938976803f 0x1e2053c2ff0965 0x20dc26940d180c6 0x10441a240e389a2) (w 0x66e24d82948243 0xa520d4c1c70361 0x271c1eb433786da 0x7a40f585388723)) (q (w 0x114e1018586885b 0x12f62d9862d09c9 0x1392260c3011195 0xd7c25e44c99386) (w 0x31c1ca42118422 0x139c26845318696 0x14a410885228a8b 0x15ee18184b28423))) (q (q (w 0x12ea19cc4590671 0x15ec36645b7831e 0x171618088ce8af7 0x12a42ebc3fb0811) (w 0xb7616e84708bc3 0x111a2f9c1a708ed 0xd344b9460b82ea 0x69e0d388a68c43)) (q (w 0x94a313c3fb095d 0x7c376462b907a 0x18b62e58612803f 0x195614a830d0965) (w 0x1fda338c37309dd 0xf840d546b18822 0xbe41b0820a8357 0x43c086817f037a)))))) (q (q (q (q (q (w 0x9ac1f7885a837b 0xf84415887c8417 0x1b9e208848486c3 0x1442376c92910f9) (w 0x6fc294445588aa 0x3dc07d85368a23 0x8e413382748de3 0x9d410685268de7)) (q (w 0x78c29946f584ce 0x22cc43e46f783be 0x3f429a46f984be 0xf8c4c446fb81f2) (w 0x96411b82748dfb 0x77c0f181548e07 0x6540cc85208fef 0xda4268419591e6))) (q (q (w 0xcc201481186e6 0x1044408403381fe 0x22061b48350906f 0x221e1eb80a107a1) (w 0x1b8244ac3db0809 0x20ec1e346e186d2 0x21a418b483b880a 0x46c04b811e9143)) (q (w 0xb942088966812f 0x26a41678294919f 0x148a469c411106e 0x3cc092450f8a1e) (w 0x24164ee851891cf 0x1ff646381a50ff9 0x243614a837107a9 0x52a488c8b304ed)))) (q (q (q (w 0xdac14249198136 0xaba142c3d907ae 0xe641ca891b858a 0x136248fc349123b) (w 0x6dc4534923868e 0x2436472890c9263 0x24ce24281a908f9 0x111a307c60f08e9)) (q (w 0x23844864935859e 0xa9414a4937872a 0x5b40b588a69273 0x231c1fd840a82d7) (w 0x14b629684ae8817 0x7522bac5750a65 0xac48d49498afa 0x112248dc399072a))) (q (q (w 0x24324a8c0290056 0x24361cc8395054a 0xe5a4abc44b0955 0x1164221495b854a) (w 0x66e448819a92c7 0x12124b3c4630965 0x1eda4b9c47f0606 0x17824c2c77309fa)) (q (w 0x228420445e1864e 0x3c433c48a1864e 0x1a124c4c7090d32 0x262e38c86a901e2) (w 0x11fa4cac3ef0809 0xc9c18b4997893a 0x1c8c03786949333 0x4c007861c9343))))) (q (q (q (q (w 0x3c35b461d8f56 0x4a35bc7130026 0x1a8c00749af8d46 0x26fc4d785fc937f) (w 0x1ade00a86b6935f 0x26be3518015135d 0x3c00980150d75 0xc2445149bf8e5a)) (q (w 0xab2451c4b50976 0x104422449c39346 0x2756208844293a7 0x1a2e1f083e30d15) (w 0x275e38783e30ce5 0x180e29c860302cd 0x247218ac2d70629 0x25842f249d98696))) (q (q (w 0x1e2a4b0c3c7052e 0x1a2e345867d07de 0x250a46ec4db11b9 0x22624eec28d084a) (w 0x71c4d7468b8d16 0x147416789069133 0x40c1eb49e58a36 0x101a4f4c2e713cf)) (q (w 0x7bc4d749eb864e 0xec07349ed83da 0x27c622c84b493df 0x1a724f9c05d0209) (w 0xb5c1e549f585ae 0x27e6198829493ef 0xd5404e800d055d 0x14744c68880813b)))) (q (q (q (w 0xc0c26980a30446 0x5440fc488188f2 0x14d42b9858902de 0x93c129801d0122) (w 0x1fb42c781d503ae 0x5460d282730b3a 0x163c0eb804304a5 0x5442ce80438fda)) (q (w 0x10a0a8c1a504e6 0x6942394043834a 0x27ee27e869a8ae7 0x1a944f28233071a) (w 0x145c26984d50822 0x65a4f2c6a30a26 0xc3a4fec4d30822 0xc0424081b100ae))) (q (q (w 0x1b64095889e861f 0x6c40288313063a 0x119c0ad81990326 0x79c34982e50902) (w 0x112c35486950d22 0xc9c2968526913f 0x1a6434e869f07c2 0x1a440f3889f05c2)) (q (w 0x1a5412f844b0d52 0x64c187452d8d26 0xb94233815b0332 0x1abc14a852d0602) (w 0x27944fe84db09ce 0xf8434e430f8d46 0xb3c16287e888cf 0x13a40b889ae913f))))))) (q (q (q (q (q (q (w 0x26ba4f2c41109a2 0x121446781c71226 0x19ba4fec41105ca 0xf940e881cf023a) (w 0xf963578487094a 0x7f42fe82ab10a9 0x341a849ff80be 0xd2c2fe4a01855a)) (q (w 0xb845004a038556 0xd342fe4a05852a 0x281414482a90fbe 0x27fc26c86491406) (w 0x1044351847b00be 0xd3417385fc88f7 0xaa448489bd937a 0x25cc351828b054a))) (q (q (w 0xab24ffc41108f6 0x3404f809b121a 0x56c4cb846a8137 0x17f415581731286) (w 0xd0c26884eb0136 0xa54324847f05ce 0x1a8c23d897313fe 0xf94349409b8822)) (q (w 0x190c23f89af132e 0x10443518973052a 0x56c48984a4921b 0x13442758379121a) (w 0x2c02e82ad067e 0xa5404d869d05d2 0x11ec23f897313fe 0x26e20886a305aa)))) (q (q (q (w 0xcfc26884eb13f9 0x157a174c411051e 0x99419381e7026e 0x19bc34f868b0d2a) (w 0x134c10e821f023a 0x1abc186869103f6 0x66403e447b8d52 0x5c422181930333)) (q (w 0x126c184847b135e 0xab434982e9052a 0x2c45d805b00a2 0xb940e386990d46) (w 0x11ee208809b090a 0x1a8c50182e91211 0x2422174c09b0822 0x5ca2afc4111402))) (q (q (w 0x121417281c703f6 0x157c2088649051e 0x1a8c23d82e9055a 0x13ac0b9447b8136) (w 0x5ce147834309a2 0xc24235819300f9 0x5cc14a844f0622 0x250c1568951004a)) (q (w 0x121417281c70d46 0x5ce23d84110136 0x5cc462805b05d1 0x104404d848508f6) (w 0x26c15288548137 0x71c0c489ae8137 0xaa44de82e5090a 0x139c2088289058a))))) (q (q (q (q (w 0x22620b9c09b09d2 0x250c4b982e508c2 0x280c0b98295140a 0x13a427384110d46) (w 0x279422141738136 0xb940e389af08c2 0x17f2174c09b0822 0x110c018847b83fa)) (q (w 0xc0418185e70a5a 0xa544b982e905fe 0x13a427384db0d46 0xba620884d90136) (w 0x136417482a908f5 0x5ce357841102e6 0x147449988371409 0x104426884d30446))) (q (q (w 0x280c05185fd0552 0x1a8c0b984d109a6 0x13420b9c09b0822 0x121417386a31102) (w 0x26c0b981af08fe 0xb2403e42a98822 0xaa427382950586 0x11fc4b980530396)) (q (w 0x191c4d781af090a 0x5cc45d86a303f6 0x1f2154c4110136 0x26bc44d81870316) (w 0x26f20c5c1c700a2 0x12144b98295054a 0x13640b9800b0d46 0xba620882a90c92)))) (q (q (q (w 0x17c17288bb0315 0x6bc4d784610886 0x134c274817305d2 0x62e208809b0552) (w 0x126c14a88910311 0x118422181870316 0x17c0d782e5135e 0x134c32484e905d2)) (q (w 0x1a8c04d81730552 0x116c14a409b8822 0xa2446741738936 0x1924274817308d6) (w 0xb944d781fb09a6 0x634351805f035e 0x26c3f484110892 0x6c20c5c1a9030f))) (q (q (w 0xaa60c381a982c2 0x13c422f8459061d 0xaa40c5836d099e 0x17f20c5c09b0fd2) (w 0xba605182a982ea 0x61c174818b09a5 0x62e04d84110892 0xaa622481fd0551)) (q (w 0x61c154818b09b1 0x1f20c3c09b0822 0x104404d82a91176 0xb3416884f109a6) (w 0x11240c6846b0516 0x72c0b0809b0fd2 0x11fc4b984a503a2 0xf920c5c411030e)))))) (q (q (q (q (q (w 0x1a7434982a900ba 0x1924268834306de 0x117c14a84e70c86 0x26c3f486a30316) (w 0x121416a897308fe 0x19220c5c411030e 0x265c0b989af03f6 0x11240c686a30316)) (q (w 0x61c23f809b0fd2 0x174085409b8822 0x61e118839682e7 0x133c051c0a303fd) (w 0xb5c3e2418b842a 0xe4c1638860831b 0x19a41d1879683ff 0xcfc1168394842b))) (q (q (w 0x1aaa116c6491022 0xdcc0cd42a98136 0x66e29088a30a36 0x5ba166c4651145) (w 0x181c2b78569000a 0x10740be84570c0a 0xb462768294800b 0x2282174c3270811)) (q (w 0xa3c1df430f80de 0xe34370436f8512 0x11ee212890687cb 0x105a267c0150c71) (w 0xa344f144178846 0x157e44189088a5b 0x12f22e8c27f0ba1 0x4dc10544bd8842)))) (q (q (q (w 0xb360ad82cc8417 0x5aa303c1630c49 0x1c4c35b416b827e 0x192427884d28c4b) (w 0x18e6013898689e3 0x1a46005800d0209 0x12d235bc8270809 0xe5a370c425084e)) (q (w 0x268c2354881855e 0x17c0d848838886 0x115a44cc47f08fa 0x87428d489b92b2) (w 0x11fc4b984a49143 0x4c00a863288ff 0x1122467c7af001e 0xb5c1e649079386))) (q (q (w 0x243616b84769213 0x24ce25983110d99 0x53226bc4eb09ad 0x108c0078013002a) (w 0x261e00a814692b3 0x1662277c36d09dd 0xd1c26845998ace 0x270e1a3892e937b)) (q (w 0x12ba4f1c0b50a6d 0x23444f549e59126 0xe6416288ca91a3 0xb141e048cb872a) (w 0x27fe062865293fb 0x280635284f50d59 0x23761e488dd0a4d 0x1ab2501c4f50d49))))) (q (q (q (q (w 0x121c2944a0589e6 0x1aac04d86a6940f 0x19c633885208137 0x9244ac4a098a36) (w 0x17c4624a0b848a 0xe1c0934a0d80b6 0x75c2be8272941f 0x5400781488afb)) (q (w 0x4c00786c09423 0x19f23acc759002a 0x4944068a1381e2 0x6943078814942b) (w 0x22f60d288bc8c1f 0x285e3aa82d70ef5 0x19ba509c0ff1425 0x1c2a50cc0f501fe))) (q (q (w 0x286e32b8693016e 0x17fa50ec4f30f11 0x1e7c0098015001e 0x187600a861c8bff) (w 0x1e7e0eb882f062d 0x212a417c347126d 0x7fa167c2c7059e 0x1304321884b0872)) (q (w 0x239446282cf052a 0x1fca167c34707aa 0x287e4f584c180de 0xe52510c06f0635) (w 0x1bc3aa4a239232 0x79c13b4a258d3e 0x10c40be8456944f 0x28a6037888488af)))) (q (q (q (w 0x46408a806507ed 0x13942c5862e9457 0x1462272c20703f2 0x205a214c429084a) (w 0x12242b9458b9252 0x18ae31583ca8c5f 0x13d412c823902a1 0x4d434d481789e6)) (q (w 0x16ca516c7691253 0x8fc4ce4a2f87ce 0x1b4613386d0933b 0x6b2247c329091d) (w 0xf9c2da4a31808a 0x28c40ec4a3387d6 0xea448a4a3183aa 0x28be1f58a2e922b))) (q (q (w 0x137626e84e30c05 0x7540eb801d02dd 0x12a415f8408803b 0x143c20146038656) (w 0xb544cc87508a1f 0xf9c19388ac946b 0x231c30183e107d6 0x213c44988271186)) (q (w 0x9dc2cf85a30b4a 0x1bc3a848ad8912 0x28e61af8404946f 0x76299856f0039) (w 0x202c27984110ee9 0x188433d45338eee 0xf6c1f083ef0ece 0x14dc2dc82a29477)))))))) (q (q (q (q (q (q (q (w 0x193428686b68547 0x26422dcc5270536 0x16e62dc85070a0a 0x1834129897908ed) (w 0x3ec29546b78b1e 0x264622c851a92f3 0x12024d2c5651349 0xd4251ec49b05c2)) (q (w 0x23721a8c4d90c92 0x4a246ec84f10da 0x16aa094c2531082 0xd9c043801b0576) (w 0x101c29382f90082 0x4340928123080a 0x14f44138645021e 0x9442ca858f0aaa))) (q (q (w 0x10613280f107de 0x21e07f83e11371 0x492086c5e311d1 0xf5c3b342f98fae) (w 0x47a1b3c0ed01fe 0x6840d3455586ea 0x69e18e85e68343 0xe6c29287ef090e)) (q (w 0x21d44c8852109b6 0x25122d5c76f0ee6 0x14943f784db0736 0x27c425d8487063a) (w 0x23a63b7877310ea 0x66c29083730c0d 0x1dcc43a89f11322 0x22aa43ac76f0eda)))) (q (q (q (w 0xc3414a4a3f80de 0x1492448c4b91122 0x25e24cfc573133e 0xea4201497981ee) (w 0x290e1f085269483 0x1bba522c1dd03b1 0x121c4ab4a47946e 0x22461b8889092af)) (q (w 0x2372524c80103ad 0x208a525c3e101fe 0xb841738295112e 0x494076836711be) (w 0x1c2c3b68533148e 0x69416f45339016 0x8401181db0636 0x214c07d86f10b7a))) (q (q (w 0x245409281271466 0xfac1f3875100de 0x219c41385b907c2 0x16742d287d70fda) (w 0x1dac39e813504ea 0x1c2c12f87690d86 0x1a6c3bc86ef0eee 0x225e51787f69047)) (q (w 0x16742f7887d122a 0x93c0ef8586948f 0x1dc404581a5102a 0x163c2998127024a) (w 0x1bc52387d70fda 0x1dac39e8a3b0ea2 0x12fc11c823d0d86 0xf843b383db0dde))))) (q (q (q (q (w 0x1a6c09a88230b72 0x1da4385825f0eee 0x13cc3bb45338ef2 0x14ce29987778eea) (w 0x208e07f81091495 0x1b1251dc2d71295 0x15aa523c2450492 0xd0c4a04a4b850e)) (q (w 0x119423182950d8a 0x12e425d849d0936 0x204428e4a4d8eda 0x17741d74a4f89ce) (w 0x72c24045dd8ad2 0x22b423a4a518386 0x18340d284890086 0x97c0f382770b3a))) (q (q (w 0xf6c243858a8087 0x4940ce83670902 0x9dc2ce87d70afa 0x11d63b4813504be) (w 0x149c1ad809509c9 0x21b442782510792 0x3fc4068559107e 0xb5423a457d87c2)) (q (w 0x5ac21b82370636 0x242a5856b017a 0x4940ec80f70042 0x67c3eb87ed10ce) (w 0x22ac40f859d0346 0x1b0c3b5873d04ee 0x4d4377875100de 0x14cc28084bf0d36)))) (q (q (q (w 0x1c2c3b4877904be 0x10243fa89ba8347 0x88c28e839b06e2 0xa54273834309aa) (w 0x293418e832f0662 0x1d9c3b681a303ba 0x1bbc3a8806f0afa 0x140425f869b026a)) (q (w 0x1da43bc825f0a66 0x271c35b41a38e16 0x121c21a867b1362 0x76c4cf88e901e2) (w 0x18344278827024a 0x167c2d287d70fda 0x8d411182750b3a 0x22ac0ee84a70eda))) (q (q (w 0x1d9c0d18771034a 0x1bbc3a8806f0afa 0x140425f869b026a 0x1da43bc825f0a66) (w 0x12841a942238e16 0x27e21a9c4b90976 0xd4e1a98435865e 0x104c49d86c5149e)) (q (w 0xb3411188750856 0x77425385330eda 0x69409a825f1156 0x1da43bc81a30ee2) (w 0x1a6c3a8806f0e16 0x23ac09241a38dde 0xb361ed83668447 0x209c0928a3513d6)))))) (q (q (q (q (q (w 0x16742d287d710ce 0x68c3b981e704ee 0x4d4377875100de 0x1da43bc825f0d36) (w 0x69412741a38e16 0x54c103896b06cf 0x149c17b835f097a 0xaec2c7884f0a52)) (q (w 0xd840d5859d0b3e 0x11d61f0825f04ee 0x94c127809108a5 0x209c27c88e88afb) (w 0x1da42cf85a5109e 0x222c43a458b84be 0x1b0e27c85aa8cf7 0x1fa3b6c4f90edd))) (q (q (w 0x7b452347f580c6 0x209c36187250a66 0x9dc2cf85a5109e 0x1de412f876903ba) (w 0x68c3ba85330e16 0x1b0e3b9869b0e4a 0x291c24e89f10ed9 0x19ec0d187750a66)) (q (w 0x68c29987730d86 0x28dc51a46c38e4a 0x27ac16681248edb 0x209c3b6875100de) (w 0x16742d287d710ce 0x1da436181e704ee 0x1bbc385877904be 0x162a166c69b0e4a)))) (q (q (q (w 0x8d4523827503da 0x14cc385877904be 0x162e3b981a30eea 0x222c42788270b55) (w 0x1da413b859f0b4a 0x77433d45ab84be 0x14cc3bc858b0b56 0x1dc4021870b0346)) (q (w 0x1dac39e869b059a 0x1bbc3bc87690e16 0x1da439289290e4a 0xb360b482328347) (w 0x14ce22d83310975 0x92c22f83bd0a41 0x162e037880c877b 0x94a2d5c2d7117d))) (q (q (w 0x19ee0d28815115e 0x1f320cdc19b0969 0x1022361c4f709f6 0x27ac3b146ef8fe6) (w 0x49c40081da8ed3 0x1db627c87ba8ed7 0x1fc23b8c4f70e6d 0xe164818405070a)) (q (w 0xe141bf838312bd 0x219c507831886ff 0xe162fd85ef0ac2 0x10241c1838110e5) (w 0x16641364385870a 0x1666028811c84db 0x27c23ddc2ef0529 0x49a3f8c1cf0392))))) (q (q (q (q (w 0x21ce05b87f380de 0x284243ac4f30f5d 0x7bc26748ad8026 0x1bec3fb48af83da) (w 0x18763d5861c917f 0x1f32226c1e70899 0x13e43c8476d8eda 0x11341fd89ea91d3)) (q (w 0x11360f389a087f7 0x189e193862713d5 0x1aba481c2d711fd 0x9ac3e5446788ce) (w 0x20a43ff49298d0a 0x434473495f93d6 0xfb41f485b4821b 0x267e1f785b891cf))) (q (q (w 0xbe62ce80ed05f1 0x1d8a1bfc0ff06fd 0x74c12949b189ee 0x16942ca827703a7) (w 0x27e622c85209377 0x148c29382f712d9 0x1fd60f687f485ef 0x14724b6c31d0105)) (q (w 0x19408b42d185a2 0xc4c04b81729423 0xfcc056811682e7 0x39605580e4946b) (w 0x28de08181010d81 0xdfa523c4fd0e29 0x22d43e1437f87c2 0x293612f8764916b)))) (q (q (q (w 0x2722527c4f30ec1 0xf843b249c9848e 0x15262a480bc94a7 0x149252ac3e10b71) (w 0x97c3cd420d841a 0x5ce0b9811a94af 0x29023bbc6c30eed 0x12243af4a418646)) (q (w 0x27ac3e44a598eba 0x1dbc27d87b894b7 0x1cfc424476f9116 0x228a424c77d0d8e) (w 0x1e0a25ac4b5039e 0x45a445c7c507c2 0x146a0e6c26f039a 0x13d43974a5d89d2))) (q (q (w 0x19d2530c73714bf 0x6942fb4a63825e 0x29961f186748bef 0x148a533c54710a5) (w 0x70c4564a69908a 0x3c409241c38326 0xd46267835094d7 0x29b638c81a50f7d)) (q (w 0x29be384806f0d25 0x23ea538c4f90f69 0x121c46a48fb825e 0x4cc32c48d5833a) (w 0x4e43294133826a 0x25641a84a73826a 0x3c3644351802a 0x1d8a364c0150026))))))) (q (q (q (q (q (q (w 0x1b2253ac65d075a 0xeb438e46c98efe 0x19b41d687d094ef 0x29de53b865694f3) (w 0x1d9253dc3ef0d11 0x1a1253ec67907de 0x1f4253fc7cb07de 0x293c3b14a7b94f6)) (q (w 0x1b1627b86c4949f 0x101c53a83270fc1 0x26c43a84a75880a 0x1d9c27e87808ea3) (w 0x1de427e87bc9363 0x1e2427b87669503 0x1dcc27b87c88ecf 0x1d9452c85289507))) (q (q (w 0x2a1e2c58722950b 0x2a2609285e313ed 0x2a2e38f80ff0f15 0x1c72546c30707ed) (w 0xf02547c71509ea 0x13d43dc4a91851e 0x1043444a9389e6 0x1d3436f87ad0fa2)) (q (w 0x6943e24a958e3a 0x27a43c44a978e3e 0x1f441ed83e114f6 0x1db6549876c9533) (w 0x1bbe03783270ddd 0x1eda549c4f30f91 0x13e43b04a9b89f2 0x3c4c34a9d8eb6)))) (q (q (q (w 0x3fc3a949878026 0x49c091806f14de 0xe544fe8398953f 0x275e4eb870c93fb) (w 0x2362281c5030a49 0x1c32017c02f071e 0x18ca079c67301e6 0xc40bb438f8202)) (q (w 0x1a6e27d869a8063 0x64e0b881930885 0x1e12221c81903ad 0xe8c38548199186) (w 0x1094167470b8cae 0x8a61468228859f 0x25aa146c41d1135 0x51426e489b883e))) (q (q (w 0x137620f89a4828b 0x1020a7c14f102d 0x58c1a94041825e 0x66e370819a86a7) (w 0x8a240bc41109a1 0x10840a242298596 0x22463708890828b 0x22b21a9c1ed06a5)) (q (w 0x1b1446741c7838e 0x236624487928d8b 0xf541e881fd13e5 0x51c483496b89b2) (w 0x560078013002a 0x1ef2483c3e10809 0xa5c4b449a589ea 0x2a8627a87b692d3))))) (q (q (q (q (w 0x1e4254aca950f31 0xd1c1e84aa389ea 0x2a9e0788250954b 0x1bc33d4aa984ca) (w 0x2ab6321855e9557 0x5ba4b5c34712d6 0x158c2c385710006 0x107c2b940038286)) (q (w 0x8140bc80030836 0x17dc12981db0376 0x1604001c1a5102a 0x15642ae883f1182) (w 0x284c34e414381fe 0x50c2c541799432 0x13cc3cc420580de 0x107e0a4847e8837))) (q (q (w 0x31c26a837313f9 0x11fe1a5853103fa 0x1a5242ec0c710b9 0x1f24fec13314e6) (w 0x76a088c0810222 0x195a0eac1d5089a 0x1f72226c7050272 0x209c17447dd89ea)) (q (w 0x97c4ce85a50eb6 0x1ef439787b70cca 0x1f744fe8a8f09ea 0x1f7612f871a8ccb) (w 0x6ac3c083471239 0x2a3c27a80c50f7a 0x202652f81e71012 0x2024501c1351405)))) (q (q (q (w 0x19943b6801f14be 0xf8414d48099542 0x1434282825f0f02 0x280c4d28a8f09ea) (w 0x3141ca834714be 0x20241cd83a10346 0x9da282c6650eda 0x169c3ff46659292)) (q (w 0x175e2eb84ae9013 0x175c2fd850b1011 0x1ffa285c1e70812 0x142428684af0a76) (w 0x298c34a453b83ce 0xe841ca81a29013 0x299439343a18736 0x4dc09a866e9293))) (q (q (w 0x4d434c48099012 0x4d43524a038e46 0x4d42fe4a198e5e 0x24243914a5f8d76) (w 0x1da2531c7310e4e 0x16943e188271532 0x1d343e8887d0086 0x94a3b4c1e70f5a)) (q (w 0x1da43804a65916a 0x141439b871d0f92 0x1a24054847e8ed3 0xe6c05287890dfa) (w 0x14c40fe834b105e 0x18cc405876d018e 0x1c040f3871d0ed2 0x141439b87c90f5e)))))) (q (q (q (q (w 0x836106827488ff 0xc52160c1fd0581 0x247440545318c6e 0x18cc31bc0a10132) (w 0x11fe282847f0ed2 0x11fc37ec1350d59 0x220223fc5050e6e 0x14161aa828b06d2)) (q (w 0x24723b4c4f50f01 0x97c2dc45058a0a 0x1ef4440c3e10f5f 0x29ce54784f50e5e) (w 0x5340ac814b09e1 0x29ce539876882b3 0x5da44bc6f3112d 0xd1c40541779112))) (q (q (w 0x2226539876d07aa 0x13d439787af0f79 0x77443e4a99951e 0x22241ed8a98955f) (w 0x1ce41f786749113 0x2ace0bb82329563 0x2ad604f80a109b1 0x248c0a5810312d5)) (q (w 0x104c5398ab51016 0x1aba4b5c8890eda 0xdc44304ab78b16 0xf441fe828b1573) (w 0x120424d880b068e 0x56402e805b0206 0x1db44b5847f1112 0x18de444863714e6)))) (q (q (q (w 0x22264f68135137d 0x18dc4b5c4f51431 0x2aee32183f68c6f 0x1cb635181350e59) (w 0x2af641f825f1045 0xd9a55fc0c7105d 0x7ec26b4ac183e6 0x7f41a584d889af)) (q (w 0x2b1617183d09587 0x2b1e21284270965 0x213248fc0c7123d 0x23b2426c7ff03ce) (w 0x79c2554ac5958a 0x19e455487089593 0xb9c1e84acb8d32 0xd0c4764acd91da))) (q (q (w 0x55c20f4acf851e 0x24e44254157829a 0x24e622c89a8883f 0x1e2a298c53113ed) (w 0x26a63e2876513ee 0xf2440cc8190f05 0x2b46427886d1352 0x10842e9817f0acd)) (w 0xcec43e86f5036a 0xcee13a852706b6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4036862325767564787853464871448045751810342926),(2,36271648864107700828045351),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,69823878815973622005727400),(11,1053922586415644778),(14,50180425894263872336332128754988285986),(15,46),(22,118211594215559),(23,14564253847),(24,126457193234599),(25,240188176272918691969226989599),(32,2535548817783202240660741470543901),(33,20771479611373918284407259527203119136),(35,827043686533867342118183862342),(67,309514329630138465305336471574),(73,111225787599529900205940815),(75,8117414157133615882380),(77,127001244287006),(78,599232500292505206097327055048),(81,133055068405939),(83,1085497268139303115),(92,8296213655892576140887563882840074),(104,6494033124652764741768),(112,8560118009301034123417),(113,9003105606939157643476),(114,55617266144289887205113992),(121,981870484566302747),(131,14631010459),(132,1414228693312036890),(134,264946977058585738679398146062),(136,7674696811760306995336),(144,9187573052624927908041),(148,18136064199188363872485390),(153,83569393541151),(161,5821333838919515698717910129434638),(162,37783396502000237560561704),(163,91819019944070),(164,94018043199622),(165,98416089710726),(166,124804368777350),(167,299613830707999702000601530415),(168,155186539809360769894013406616960666820642),(170,14905419600110310195234),(171,1080993112984207494),(172,1117026308049682566),(179,194621209362531),(181,2089335797133173826439968242941962),(183,1324114368224616454),(185,4787193425973211725245748555784332),(187,1085493967993495686),(188,119857236893723),(195,118761685827751),(196,1121523315976634537),(197,16443400371),(198,1053910488633172043),(201,127008761061545),(202,1121515067826962569),(203,75264635363109006095352008),(204,8597119583839509921932),(205,9187564043773251289260),(208,17780452848009533727295386665674227718),(209,1753174),(211,1121528814205984849),(212,12148105354),(213,309514329630174497402702397472),(214,10994736881380184383498),(216,11544125578),(222,212523165492200682788326650029407069528578917757329434),(225,1049464069583937707),(227,1067478468093370536),(230,66497893758800371213615252),(233,94902890714776554564698127),(234,1360149213027319846),(252,1378164161628233746),(255,1049465171511795922),(258,2312459644815663563120083462258719),(261,4612122915974116933661),(262,940931148534630622182609690656),(264,517249969341432039186687935647780430217282),(266,1089954680358510679),(273,18136064199188913963876366),(276,136905439715529),(278,133605831139541),(310,2515266397298923014271456770277404),(322,8412701700842472407194),(323,14794739153262386675778),(326,297137347494716228791800496162),(333,37783211921949166198521888),(334,12986944725439260139545),(337,2069018727022511956627962493747206),(340,129208119345182),(352,133605831172243),(358,101167016362023),(359,1094502817254269082),(360,75264044959197960802336949),(361,65289669010057027776749704),(364,8377170021389043374715695199281226),(366,7343049349592778218679346689310730),(367,12175328519691929477130),(370,1094504467595583690),(372,12987016787981637378080),(379,517249969260297448407461202620828797698114),(380,1445740694684819470),(386,136905506881717),(391,279803768576604378913216659487),(394,12322906976431257542726),(411,1103507267192979656),(412,9187573055923731357912),(413,284378989985798848779419333305396402693291713761640466),(416,972895731307430035),(418,1121523315976626377),(424,73450656238788712510881960),(425,136905372631213),(427,118761685827737),(432,309514329630138468605683433504),(435,11585037196439035723823),(439,119311374590104),(445,73752592532275843088703636),(447,37782510941182860168790047),(450,29319661219454985995280398),(455,74961481197161656525832312),(456,8412701696994047139994),(464,945838393240854617),(478,136904701452441),(482,130306826453197),(498,119861331779735),(504,2028478672963555933725056765018140),(508,14832844956),(509,279807093454708262015361998880),(512,1085497268139327661),(517,2535581007247682056356713288040480),(519,16242262243),(521,15705358563),(522,16242229475),(523,1090000867430719627),(525,16643940448),(527,601708682971479263127449272524),(532,16711983320),(534,123616834470152191827386402),(538,132506453704913),(543,5050916748228279694518374927654944),(545,14508844018487257410519054),(550,83569393745953),(551,1085496717980950733),(552,13577348635934797078569),(553,34458075464564892649193490),(554,62481017768964913116192491671568973864),(555,1621361843598065703),(563,119853277749278),(564,74962293209726508034818248),(565,1117024664621220008),(570,11419319741546961422224856298497859665496098856992),(573,1080992019110232231),(575,1117024664419352673),(583,13577366650333038387277),(586,13429734148749316948012),(587,13429788191944845393964),(588,13429788193594314162220),(593,8892384613399460028624),(594,131957301805228),(602,1085496168627544240),(606,297140974714950986839901093940),(608,13023757126250176700438),(609,1085496168560664777),(612,2434178864865468816020628893401122),(615,1026919683100868776),(619,1094498968560877749),(622,277331515939561726010775109666),(626,4427745561524495081490),(631,134706416476340),(632,1117026313418735794),(639,1751966233396035670),(641,14020088512500382638140),(642,73148498570861897797746822),(645,299615645240530850851462701088),(647,7708187196958688130282974519984208),(648,14020088496554242351149),(661,14351864145614343323654),(662,1121529364297220297),(663,14499438098204019736582),(664,32342160285472444838887450),(665,132506654941360),(666,14942159955973048975366),(667,15089733908562725388294),(668,15089887040847405711394),(669,36574175408367542557073440),(670,3514655),(671,3547451),(672,309519165923766794971811274812),(674,1121529913046376658),(675,3186967),(676,14462634676551925514246),(679,3449113),(680,3547417),(681,3416349),(682,66498926925102680015872140),(683,1562802403186180128),(687,1117026313418997970),(688,3547423),(689,14499591230488700059682),(690,14647165183078376472610),(692,14499591248083033849922),(693,1801505829297111126),(694,990912324880752787),(695,3186983),(697,13355929156955920621615),(698,11031603344631304355874),(699,3219755),(701,1085496168627699915),(702,6368958896100940945220405467365416),(704,3481903),(706,3547439),(707,34458075442046894512341010),(709,86441553765684210439553055),(711,3383611),(712,2744635),(715,1418702609883824188),(716,66497856824778177679360139),(717,80273610948675),(723,3547457),(724,3187043),(725,109411771653779054783848495),(726,1765477032278147158),(727,14647165200672710262850),(728,1819520227806593110),(729,14942313105852063088706),(730,15052993570294320398402),(731,1085495067505270953),(732,37783396411922745173442592),(733,1837534626316075094),(734,3187019),(735,3219787),(738,1026942225236975816),(740,3481935),(741,3514703),(744,282280555275775397087943393298),(746,74962366992199753001500882),(747,34155991763778153507848224),(750,2434136767347830231678982132613144),(752,34156139369260888915304480),(753,2842911),(755,1121528814205984976),(757,1121523864993988761),(758,80273610948709),(761,13355924648406880313355),(763,94904624852840169098043423),(764,3219811),(766,80273610948638),(767,1035926881885814886),(769,111234162421339913628229664),(771,8892375597952793968813),(773,127558852591751),(774,3383659),(775,32644945066125572801159182),(776,32342381650910976496189482),(782,1089970077414260850),(784,1094495670428213395),(785,3481963),(786,98967590600762),(787,34155991763780352463994912),(789,27808651491857247890653210),(790,2974031),(791,109412398870107956040917039),(792,1080944184179867760),(793,1116972981198831736),(794,69823509818040105039192202),(795,1117019160418656353),(796,118211594018951),(797,11806208973589243494429),(798,3449209),(799,1085489020191482032),(800,109411771653769707727052827),(801,133605831188693),(803,136904701657257),(804,133605831123122),(808,118211795427475),(810,72846340947973834312122568),(818,19647258394225192691089440),(824,9187582063672540201140),(829,32340979549718945017839630),(837,14631010397),(839,1508723469435748366),(840,10470252679),(845,14362239006),(856,614091710584585833374241325254),(857,74957828291418468139728920),(859,1022604971449958754996294475818),(861,80273610948672),(862,23879015370781403396653070),(864,80273610948686),(865,16644980823),(866,1117010367413059752),(868,981883686357368922),(869,80273610948704),(870,1085496168627699916),(872,123617277192009961460531234),(874,9187573055923462799573),(876,309519165813032273038830600224),(878,1121528813870399704),(880,16175112368),(882,98967590600828),(883,1094503917571096746),(886,309517654212968340240143351840),(887,279803768576604364068803043350),(888,123615100291544634567647238),(889,11806479223652350337056),(890,114859759342597481028821024),(891,117269494144196338226946082),(892,37781330205425513064038426),(893,122407096840658888262115334),(894,1116958684795641889),(897,11806208973589042167833),(901,963853889651286074),(918,15368724513),(936,16644751438),(940,98967590600782),(947,136354073329754),(948,126458467917914),(949,14206428078128464511811598),(950,16644980966),(951,16242229462),(952,16643711040),(955,16644980950),(975,24181431311148993462222862),(983,37783396411922745173434400),(985,16644751418),(989,125358554284109),(1001,12322934001327489499206),(1002,125359158403281),(1003,3383583),(1004,2629919),(1005,1445673074652561430),(1006,1089939836951339069),(1007,1062978719844090060),(1008,1117024659184681049),(1009,10551947470165694996502),(1010,19647110820264355939139598),(1011,52782665293851),(1012,1094503917638443206),(1013,1026940026482163865),(1014,3383599),(1015,12986944725439260139551),(1016,1121528813870096557),(1017,10551893420373096783894),(1018,8892267487368991449230),(1019,122105197422654854925770786),(1020,1026940026280878283),(1021,11806479192865622130720),(1022,309519165923712734181814820878),(1023,11806425149669892284448),(1024,2482463),(1025,8855139778499468304443),(1026,792347517355601883927392223264),(1027,8412683683694915035271),(1028,10469777441),(1029,16644882646),(1030,10551947470165694996494),(1031,86441775180659589822799886),(1032,133605831155925),(1033,990912328101912715),(1034,11142315338119512449038),(1035,1099011915513651410),(1036,940906974040123966614305194044),(1037,2629947),(1038,309514328670813196232205615135),(1039,19647258394216945615552526),(1040,3121505),(1041,8458542304514273450104985848602655),(1042,3121439),(1043,3514721),(1044,2892097),(1045,1445708812874547232),(1046,297135834677144667480610062360),(1047,8966144560948835467414),(1048,1364634672860545038),(1049,1292586425543950368),(1050,3121473),(1051,1094503917571219669),(1052,3383643),(1053,29319845736440270149992480),(1054,2842939),(1055,3416379),(1056,2580767),(1057,707150362641645626),(1058,3121499),(1059,80273610948732),(1060,539769061058762446553242501160),(1061,1094495120471548102),(1062,34154552733070276633559054),(1063,3416445),(1064,16644751456),(1065,14315123807345938333762),(1066,16644751390),(1067,16309330098),(1068,2892079),(1069,29319845722916825407553568),(1070,120411020517523),(1071,16644980800),(1072,1035946675981140168),(1073,1094504467595583658),(1074,19647258394225192422604814),(1075,3383631),(1076,2892111),(1077,29319698112943135964528654),(1078,3416411),(1079,1121524408642306150),(1080,2744607),(1081,86441406191725022686732313),(1082,16644874355),(1083,16644874454),(1084,85766269542459),(1085,1089956879381569597),(1086,11806479192865622065184),(1087,133597307232307),(1088,37783396411922195417620512),(1089,9150666051479267508390),(1090,14508844000472858901004302),(1091,120960977551507),(1092,72844422256879646534279201),(1093,1053962166686457949),(1094,126454307012635),(1095,16711983288),(1096,1085489020795486384),(1097,3481969),(1098,1585388571379564576),(1099,29231426707906249435325580566021436396928479019040),(1100,129758144512172),(1101,277331515939597768003812868140),(1102,94905289007684416478355482),(1103,1094503917571219657),(1104,1121523863249158325),(1105,1085496168627437740),(1106,1121529363693240532),(1107,2028404384168011861222355525255174),(1108,11142315338119445266446),(1109,19647258394225192691040270),(1110,1026919682631098536),(1111,1085492866602918065),(1112,121510196510876),(1113,1445688469694529562),(1114,136355146301483),(1115,129207784136843),(1116,127008090284167),(1117,129207784038539),(1118,32644945066126123295170586),(1119,136128068075627420567365118791552516448262),(1120,3416427),(1121,14020088508102268911676),(1122,1094495120404332698),(1123,13577366650333239574576),(1124,702630265642000443),(1125,8412710711340798935190),(1126,58828167438379),(1127,1116991675178483832),(1128,41376602678799061265625369024492331040),(1129,73450914551760238665187532),(1130,71635164107590728847581198),(1131,240188176272891670370858786847),(1132,1053911039865626720),(1133,1094495120471548054),(1134,1032515441575152628765896966170),(1135,1094498968963555482),(1136,118211594494102),(1137,1292586425544015904),(1138,120410617782426),(1139,123314123386407213708361757),(1140,15435980896),(1141,1292566082363932698),(1142,1053963273782313164),(1143,11806479192865420607517),(1144,13356005721448725102666),(1145,109412682498185),(1146,1121528813870252208),(1147,29319698112917294823981078),(1148,29319698112917294823981070),(1149,10551974491763392094230),(1150,68916704768357243251392650),(1151,12765709902292852490266),(1152,1562802403186245664),(1153,104576695564622343550132250),(1154,9187568547375831818456),(1155,12987070831177367224352),(1156,12765628834200420999194),(1157,29319698112943136233275424),(1158,13355924648408021327914),(1159,9187514494833447813320),(1160,19647258443765338347929626),(1161,132506655146153),(1162,12987052816778052313120),(1163,12987052816778924392473),(1164,98416425255046),(1165,1035946125889290383),(1166,1035946125889290374),(1167,1035948325248065670),(1168,75264524655623515829674192),(1169,1094498968963571890),(1170,1873550777474809888),(1171,7674768884197953224840),(1172,1080949679992610877),(1173,309517654397557380915957006361),(1174,136904768684201),(1175,118761685926023),(1176,16616688737389691836617105506075492358),(1177,1085496168627699853),(1178,1040450824424702118),(1179,8412701704141543784598),(1180,9187564043226314383574),(1181,136905506963637),(1182,37783212016548400826384464),(1183,37783396483989137116569680),(1184,136905506832565),(1185,1044962122311319752),(1186,1121530463808970968),(1187,127008023134343),(1188,981870487184056384),(1189,12765561280205473407007),(1190,9150553451042149302470),(1191,1058466873409683661),(1192,127008760782983),(1193,1121530461929537689),(1194,3514715),(1195,1657454970637525040),(1196,124806650757288),(1197,1040450275608436886),(1198,13023964301730452537376),(1199,279803768724178326555694850080),(1200,60147454136610015368790030),(1201,1121528813870399654),(1202,1080993118353596618),(1203,1121528814205796553),(1204,118761684787223),(1205,126451958161441),(1206,792721504743784529),(1207,1715924790516842528),(1208,37783211944482009621430304),(1209,129207784546474),(1210,1878069771875745852),(1211,13577366650333239771216),(1212,117570471193471488694116358),(1213,101166211055667),(1214,9187564043226314358984),(1215,118761685434451),(1216,7708108006276379231926934898696224),(1217,136904701575337),(1218,131956832125040),(1219,1026919682631073959),(1220,10469621787),(1221,131951865233435),(1222,1121521666105204940),(1223,1932097572630626384),(1224,1121530463808970936),(1225,1085494518219423945),(1226,12987070831177165439005),(1227,1085496717980573866),(1228,12322934001327489499150),(1229,8966104026352293486731),(1230,11806461196059701379097),(1231,37783396411907901430693917),(1232,4295352335),(1233,127008761258150),(1234,15436054649),(1235,1085494518957662409),(1236,12766200861174904094746),(1237,136355885252797),(1238,8966203116541158547657),(1239,98967590600734),(1240,126458468679770),(1241,8966180598543021744346),(1242,1040450275608019079),(1243,127008761372807),(1244,29319845686869884500394006),(1245,1059696320886729280101571313679),(1246,1099011914909573335),(1247,98967590600768),(1248,73148646153823890047664332),(1249,1094495120471548039),(1250,1121521666105114777),(1251,1026942225773822109),(1252,972870438983245974),(1253,5050916748228279694518374927663136),(1254,2150183021712667094620374800023562),(1255,972895730502123655),(1256,1121523315238314134),(1257,1094503917571063974),(1258,1094503917638443174),(1259,119857237172282),(1260,8966153565944704819334),(1261,1121523866068074712),(1262,127008962789590),(1263,132506923630797),(1264,75264561580636860640370904),(1265,1012654900665982928595003260938),(1266,1914091971019407408),(1267,990912328102027403),(1268,1058466873409249419),(1269,12987016787981905813536),(1270,132503232192542),(1271,7969898751338826875028),(1272,1121528814205984944),(1273,111610900471954),(1274,981843547941068830),(1275,12765628834750780792858),(1276,1121528813870317752),(1277,14362140702),(1278,10201341985),(1279,118207633670168),(1280,16644882462),(1281,6510198817),(1282,16643940382),(1283,1711498158918041660),(1284,1121529363692978356),(1285,136904432885932),(1286,1094495120404078731),(1287,10551929462364255281166),(1288,8117490718327281238164),(1289,981870484633411611),(1290,86446239585456102966550542),(1291,119853948862539),(1292,126450683093025),(1293,117657945194519),(1294,136354072518746),(1295,279803768724178316658479456278),(1296,12322780866295170981919),(1297,7969961829223145488518),(1298,6442835983),(1299,11806425149670160719904),(1300,23878056036510077672480790),(1301,65894279435249244284600468),(1302,117653516066849),(1303,122408351372412926619615298),(1304,747805852612901954708832616486),(1305,123315045737123898500644930),(1306,66196547657538609962229900),(1307,986374640459890766),(1308,12987034802380415344672),(1309,104576031414278396255363103),(1310,1085496717511073962),(1311,195614173465484308626752667679),(1312,12987052816778924777545),(1313,14020088509750865256508),(1314,1360184397399375886),(1315,15435751482),(1316,1292559484488859662),(1317,2434171433598455653919885563068482),(1318,42885316059195),(1319,16644980814),(1320,129206173704365),(1321,53332555817038),(1322,37783396411922195417628704),(1323,52780920709179),(1324,1080992561818869838),(1325,871584749912701461206173081632),(1326,1121529913448792245),(1327,657601420891791393),(1328,16644882496),(1329,12766200861172085293082),(1330,94909827478717237681414170),(1331,10293733599277256081474),(1332,1562817797959811164),(1333,10551803340134145040398),(1334,1080992560945946667),(1335,3892699151),(1336,128658296430698),(1337,9150621008329121210400),(1338,106394622792095407274688544),(1339,1116976276981882938),(1340,1116976278793887833),(1341,1116978477548707933),(1342,85768417288270),(1343,1080949679992873053),(1344,15436791932),(1345,136355549724784),(1346,14020606488578863251516),(1347,86441553698130216028995615),(1348,264946977058585738679398121486),(1349,119855089180699),(1350,121510666338513),(1351,16644882490),(1352,1117012018358452376),(1353,136355548913776),(1354,9150287688075860770847),(1355,128651182333995),(1356,9150620955001196609568),(1357,131956831314032),(1358,16242229326),(1359,10552519420721301282838),(1360,131956831363184),(1361,15436030048),(1362,1094495670428688586),(1363,11584825526706189361181),(1364,11585118260681968443421),(1365,264943046905883795369207521306),(1366,1117026313419071698),(1367,11806713413031996907552),(1368,85768417288256),(1369,72846267070905203679215750),(1370,133605830647955),(1371,86442771304847266720112672),(1372,8486497687635838517448),(1373,1094498969097814220),(1374,1032515439619671655611617468447),(1375,8966144560948835467411),(1376,11585361481450796834863),(1377,133605831139475),(1378,1053963273782313099),(1379,16175112400),(1380,13577312604388730609711),(1381,1414216053290549298),(1382,990912328639283339),(1383,1094503367077224661),(1384,1032514536947242088814227193882)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e0158027072d 0xf2204ac0950675 0x13d43ad456781fe 0x280c3aa45d38ec6) (w 0x1e4c09a87309407 0x2b5609a872695a7 0x161a298c0ff0a61 0x5fc0f48203011a)) (q (w 0x21f413a87e304a2 0x193c2d385610a7e 0x1c8c07f825f150a 0x1a643ab875f0ea6) (w 0x252c42288c295af 0x1e4c50b869f04be 0x211639487950ef6 0x1a9a56acad50d39))) (q (q (w 0x4b433e4ad995a6 0x69400f4adb8d3a 0x3fc56fc62b15bb 0x1ca450b869f04be) (w 0xf6c3cd877b0f26 0x3d4132862a95c3 0x27dc39340f585ae 0x19ec2bf825f10da)) (q (w 0xc9c205467b902a 0x1322205c1ab0e66 0x1b5c3d2835b091a 0x230c521852902fe) (w 0xd6e12f86f50ff6 0x1ccc46184890c81 0xb5c1e3840b06b6 0x20e42fd85a713ee)))) (q (q (q (w 0x17c442785ef0c1a 0x97c40c435b880a 0x263c326440b8e4e 0x1e1420583271033) (w 0x1c8c50181aa931f 0x1a520d5c7650ea6 0x21f439387311476 0x17ec2f785a71072)) (q (w 0x280c56b4ae3880a 0x220434a4ad78eca 0x20e416b835b1296 0xcea572c4050bde) (w 0x159c12f8253011e 0x1b4c39880ff0fc6 0x20e44278ae50d4e 0x17c42d385610a7e))) (q (q (w 0x23e20285fb0bde 0x1aa419388191185 0xca19dc25f026a 0xcec3998695064e) (w 0x263c0478ad905ae 0x1e1451d86a88067 0xb5c32089f6811f 0x3d219dc60d1072)) (q (w 0x42446e40f5834a 0x206644084748c83 0x2376144828b07ed 0xd9c23b887f078d) (w 0x20e42c782d7034a 0x1d1c40c487f8c1a 0x149c210887f0f26 0x21f42ce859f109e))))) (q (q (q (q (w 0x251240cc25f097e 0x16e43b14a3b89d2 0x22043564ae58eaa 0x2af42ac48818d3e) (w 0x2b94102858b0f26 0x7c12f84bf1102 0xf6c563892115cb 0x1b545724ae78856)) (q (w 0x10ac573830707ee 0x20643ac4ae587b6 0x7bc0f68305003e 0xc3425c846903ba) (w 0x190c1fb8291060e 0x129c1ed8ae50826 0x69451f475991ba 0xc3425c81dd003e))) (q (q (w 0x104c32183f7060e 0x1d4c2dc8789087e 0x1d643bd869d0f06 0x7a3acc3db04be) (w 0x17a42b08a3f8b16 0x1cc407f89f715cb 0x1d6439387230d2a 0x1fdc0a8475987b6)) (q (w 0x141c27084e30b66 0x122c4a286ad1482 0x1914293852909b6 0x1a9c00f887f0bde) (w 0x1a7c35086970d1a 0x1d6450184bf07b6 0x2b7a270c42b04be 0xf6c56980ff05ae)))) (q (q (q (w 0x11a449d89ec9483 0xfdc183830d0972 0x1a8c27084130c86 0x1d6450188dd1482) (w 0x9415744e184be 0xa351c39701d6 0x12fc215801f1342 0x2b4e34a80ff0e62)) (q (w 0x272418288890971 0xc1c1868353018a 0x190c27a83f70e6e 0x4ac56984130e5e) (w 0x14fc2c2872913fa 0x27dc2f286230bd2 0x1cc4501869501fe 0x13863ac84e107b6))) (q (q (w 0x1384444cad50ef5 0xc3455d44e18eb2 0x13523acc9b30822 0xdac1bb853f0212) (w 0xc3429483f70c9e 0x1902084c3db090e 0x19062ce859f0b1e 0x12e4232849d135d)) (q (w 0x8d43fd49c98976 0x17ec1bb85a70a3a 0xc74183840707ee 0x220418289ed1392) (w 0x162a440c3db0d3e 0x2aee00f859d0fae 0x2182569c1dd10fa 0xc1c56fc3f706d6)))))) (q (q (q (q (q (w 0x23742e98ad30972 0x1d5c39d847495cf 0x774569801f0eaa 0x206c3fd4475894e) (w 0x14740f9823504a2 0xfdc1b5837709aa 0x140423a84b9060e 0x220407f810915ce)) (q (w 0x97c2708759097e 0x11d618289ec8213 0xc141fb83071391 0x280423a886106d6) (w 0x11d6270875911ba 0x1a8e12580c50d45 0x1e4433084f50f32 0x4ac23a81350262))) (q (q (w 0x13843ac88dd0212 0xcd443685668213 0x7c2c588610ab2 0x1c8c46e83db08eb) (w 0x42434a84e10eb2 0x13d435187369037 0x1cbc40d812b13fa 0x1d6446e81090e52)) (q (w 0x7b4364410989c2 0xc1c31f46a383de 0xc143518adf0c7f 0x2b5412f85b90f12) (w 0xf6c084877b0e4e 0x426270875911ba 0x1e22270c06f003d 0x1dec3938ad50f5e)))) (q (q (q (w 0x22062068aac9037 0x272649086d51519 0x26a2234c30d08d1 0x3fc39c813515ca) (w 0x1e6c3b286af0f16 0x119449649a987b6 0x26a43ac8474925b 0x23741ed8739026a)) (q (w 0x1e2c35787650f36 0x1d644d241098212 0x1c8c12f8a8488eb 0x26a625f8ad6934b) (w 0xe4c43382970629 0x150446183350c8a 0xc9c49f4a8d864e 0x1a9c35486ad0912))) (q (q (w 0x16e42f88a5a955b 0xcc5568abd026a 0xdf412f89a9108a 0xca52dc3db097e) (w 0x1cc41938489127e 0x1c8c39487330e6e 0x12fc1ed837d14b6 0x224c2848092927f)) (q (w 0x1e243c1898f0c96 0x1dec3a987850816 0x142608483db127e 0x13d43c88a1914e5) (w 0x4d42f889ea8c97 0x1f2439b86ad157a 0x1d6432587990ec6 0x192e284810907b6))))) (q (q (q (q (w 0x192c3c487590ed1 0xafc14645098a12 0x94c04a82508c97 0x17ec2f8853f15a2) (w 0x2564f5882113d6 0x101c2e8c3230ba1 0x169441c8827078e 0x5fc264493f8b3a)) (q (w 0x24fc3fd887d0dea 0x123416b835b06be 0x122e29485270916 0x101c1ac831f0ba1) (w 0x193441c8827078e 0xb5c1ad848b0c8a 0x24c0c1864a86b3 0x17bc30f88c70806))) (q (q (w 0x1ca4244833b064e 0x1ae439187330e62 0x60e12f826104c6 0xd6429f808d04a1) (w 0x4d42f485590fc6 0x1aa404780ff157a 0x1ccc25f86d70f4a 0x252047c37d151a)) (q (w 0x1a9c07f81350c82 0x12fc36987bf0e62 0x211456b808f811e 0xdf421587590306) (w 0x140408484bf07b6 0x29a44fb40958a12 0x44c03f41838912 0xc7432e813b01d2)))) (q (q (q (w 0x77403380b1019e 0x1f8c2028407046a 0x17c43fd887d101e 0x3fc55e86410ab2) (w 0x1c8c34c8a0304be 0x2112089c3db0eaa 0x23e280837d011e 0xc0443084cb12c9)) (q (w 0xcee46e837707ee 0x2541fc8113011e 0x23e1ed81090a12 0x23c0cbc429032d) (w 0x42446e80950a12 0xd660ce8480811f 0xfdc14c82ef0979 0x190c298818306be))) (q (q (w 0xf6c20987310066 0xc9c3978721097e 0x1a5407f87290e66 0x65c084833a8307) (w 0x23c12f82610306 0x2541fc88dd0226 0x1424280810906fa 0x25641f8822811f)) (q (w 0x10e426841138ab2 0x2b544f541838a32 0x1d64205864d104e 0x1e143a983db0ef6) (w 0x15f219dc08f0212 0x7ac0f4835986b2 0x213c43e87fb0816 0x17ec2f885a70a7e))))))) (q (q (q (q (q (q (w 0x97c3c2877d080e 0xfdc1868ad50e4e 0xf6c430836b0b8a 0x237419d877f097e) (w 0x1e143a9877b064e 0x252a047c109011e 0xb5c35781350aae 0x1e6c3ac83270f8a)) (q (w 0x1ce43c5876507b6 0xcee084808f0f96 0xc9c19a88d70d5d 0xf6c46e879b10c2) (w 0x1f2c39c87650f16 0x23e19d8109011e 0xe6c44881dd0355 0xc1c1ed87551352))) (q (q (w 0x1d64047837107ee 0x141c3228a428213 0x1a34353815110fe 0x290457086970d5a) (w 0x10ac25f825f1032 0xc1c44881dd094e 0x1d64047837107ee 0x3fc33d415187b6)) (q (w 0x5444d087310d2a 0x4243ac83db003e 0xfdc183889103ba 0x21120a8c08f06e2) (w 0x4240a880338066 0xe6c25f83db06fa 0x2492084c08f0eb2 0x1e643568abd026a)))) (q (q (q (w 0x42440d41518e6e 0x4e44b7410987b6 0x1d54391865d134a 0xcee46c87948357) (w 0xee449080330355 0xf6c1be87590212 0xc1c148839b097e 0x426047837107ee)) (q (w 0x24920d5c7690f11 0x1c8c34c8a03157a 0x2a8c4b58a9886b7 0x6ac1cd83db02a2) (w 0x2b020a8c109011e 0x6ae00f84d30a7e 0x7cc1e3883d06cd 0x136c26884d3066a))) (q (q (w 0xb5c43f86450a4e 0xd7e394879304be 0xd6e3aa835b0ea5 0x22421afc35f003d) (w 0xd7c4fe8ae303ba 0xd7e1ed839b06b6 0x25c42fd84db0355 0x1e0c56a825f080a)) (q (w 0xcc1af87270ef6 0xf6c1be841306b6 0xfdc183839b097e 0x5441dc810906e2) (w 0x6fc1ac4033811e 0x213c3fd852902fe 0x17c421085a70a7e 0x101442d89710bf6))))) (q (q (q (q (w 0x79c00f410984be 0x77444887950357 0x3fc098864110fa 0x1ca434f866104be) (w 0xfdc18383db0ef6 0x4221acc3b906e2 0xf6c1cd8301061a 0x1c9c51f86948213)) (q (w 0x10142fd85610212 0xcc1ad835913fa 0x12fc1ed81510772 0x23c1b883f70736) (w 0x42624485aa8067 0x5463a983270f09 0x1a7a1acc2d711e1 0x252a1adc77b0b16))) (q (q (w 0xb5c35781351202 0x1e6c3c587650f8a 0xf6c3e884750e72 0xd7e019808f0736) (w 0x15843c58ab7003d 0x1d9409c84050bf6 0xe6c1ed83b90cda 0x23c3cd873906be)) (q (w 0x4b434f40338066 0x23e40487290cfe 0x39a1afcaa10f91 0x273a205c0a9017e) (w 0x200c39944218192 0xfdc148892088eb 0xf0646e83710782 0x1bea245c4291391)))) (q (q (q (w 0x2a7c09287f7016a 0x17ec2d3856104f2 0x29dc11f8267080a 0x1c3c32b871d0b72) (w 0x1c1c382869314de 0x4ec246c6b50e22 0x122c095803307b6 0x1bda264c01f07f2)) (q (w 0x132438645098dea 0x4ec1e044c98066 0x13241b883f7060e 0xf06019871f07f2) (w 0x1892264c1350d25 0x28aa2abc1ed03de 0x2ac11080e906e6 0x232a110c24303f6))) (q (q (w 0x155c31f829506d6 0x31454480ed0442 0x29bc24685b904ae 0xf041ed871d0d26) (w 0x1c7c3848717003e 0x1c4c38788dd0e0a 0x122a110c03307f2 0x1c4c11089210faa)) (q (w 0xcd44b042218066 0x1c321b9c395072e 0x1c3a110c0330442 0x8841e0c7050992) (w 0x237423442218066 0x190c1fb8291060e 0x18fa1fcc2210826 0xcc1fb893b0aae)))))) (q (q (q (q (q (w 0xfe411084130c86 0x148c22881448443 0x224c311864506b2 0xf1c13485e51072) (w 0x51624482d70a82 0x187c322850f0125 0x1224309860d104e 0x22041ac43f9864e)) (q (w 0x51419a870f07f2 0x1c7c38287190e3a 0x10ac1ed87090e2e 0x1e6a0a2c0330442) (w 0xee416c433b8676 0x231c1fd861f089a 0xb5c0f383270912 0x1c1438c870f003e))) (q (q (w 0x51438487170e3e 0x1c34110803307b6 0x10cc1ac41458066 0x17bc433860d0fa6) (w 0x1c14349813513d6 0x1c2438b82d707b6 0x1c54387871f0e32 0x1c340a282210066)) (q (w 0x1d6454741458066 0x2ae2110c033028a 0xa4c1fb42d986d6 0x132c0cb42918522) (w 0xddc0cb43f990c2 0xa4446e83f7131a 0x2c1f28ab2832f 0x6c40fd8941060a)))) (q (q (q (w 0x29442328a0b0c4a 0x18fc259847d0902 0xfdc183830d0602 0x2374110803305b2) (w 0x27aa148c1450eb2 0x67409a81d710b2 0xfe4241869314de 0x7c0f3870907b6)) (q (w 0x15d451843f98e32 0x124411d82370862 0xfec4af86270b0a 0x100c32b844d0bf6) (w 0x79c1fc839b0772 0x1ad423683db003e 0xc9c38287150e22 0x75a1fcc7090e32))) (q (q (w 0xfe21fdc1e714de 0xa440cb830d0602 0x884019871f0e1e 0xce0a2875911ba) (w 0x51633a810d0e61 0x4de34281370f29 0xdca0cbc6fd0f31 0x27d4353422185ae)) (q (w 0xc0623284b28523 0xcc43082d90139 0x100e54a86ac87f3 0x11364c884590ce1) (w 0x183a228c84f1509 0x434339446985ae 0x43638687090e2e 0x12bc25681c10519))))) (q (q (q (q (w 0x122e4b483188907 0x25144fc821b09dd 0x12460308116891b 0x13261d383ab0b69) (w 0x1324287c6d10f9d 0xb5c0d2879e8aeb 0x20343ec87fa8b57 0x17462ce887c8b8b)) (q (w 0x20b2307ca27003d 0x9e40e0817b0412 0x167425581d904ee 0x15743eb88930b02) (w 0x122c093462783ce 0x18fe3eb88670917 0x1f5c2c781d30249 0x21ec07882750b3a))) (q (q (w 0x1bfc38d87350d0e 0x1bc3b041d38d56 0x16743fd87ce8c83 0xc0c14a46438fae) (w 0x1e1c49b8391067a 0x49c40680ed0162 0x1eac0e98643024a 0x1c6c39a812b03a7)) (q (w 0x14943e746438d56 0x3c40928559109e 0x141c334813b0d0e 0x1904321823f04e2) (w 0x4ac3b687cd0a66 0x12e424386ab0e36 0x1cd437f81e70f8e 0x18744c682d08a0f)))) (q (q (q (w 0x6943e089970936 0x28a168c7ab033a 0x5ac11989370402 0x22c07d80b10f0e) (w 0x49c406816901da 0x160429e81db024a 0xb442be85930b2a 0x1ea43d5823504e2)) (q (w 0x78c355871b0e96 0x1bfc0f387c703be 0x1aac38d81d30e6a 0x1ee432080a38e6a) (w 0x11642318465082a 0x1f1c25c84bb0a0e 0x1cd437f86ab03ce 0x31c1a0416b8256))) (q (q (w 0xb460f3873483a7 0xd0603e80630279 0x1cd2283c4e10ec1 0x120a321c797026a) (w 0x5f400282090652 0xb4444286270ffe 0x224c2ce860f0dfe 0x1ea4093855d0fae)) (q (w 0x92c4fc87c70db6 0x141c3cb87350c86 0x13dc27e86ab0736 0x1e5c1ce83a3073e) (w 0x8541be876f0706 0xbec25640058d86 0xca42f7861f080e 0x8404580bc82fb)))))))) (q (q (q (q (q (q (q (w 0x85609381d9024a 0x5f43eb87ed0c82 0x176c2ef8547050e 0x1d2c3d480cd075e) (w 0x1aac39a8135000a 0x1aaa17dc5010f2e 0x8ec28743a38c82 0x1ffc51385b50a1f)) (q (w 0x1d2c3d4859d02fa 0x5f63cb87350db6 0x168c22b832913c9 0x14ac13c860510a6) (w 0x2cc05a80cf0092 0x49c0ec812503ae 0x5f43eb87ed0746 0x1ea428082fb0cd2))) (q (q (w 0x1cd409a86db0e96 0x1d82067c7970d56 0x1f3429d817d864e 0x1aac39a8135019e) (w 0xbc453340cf8f2e 0x1bc18d82150c7e 0x1fb443382970ec2 0x3142ce83970fae)) (q (w 0xeb4286866904f2 0xe6c3a587a90f9a 0x1cd409a80050eea 0xa1a10ac7970d56) (w 0x118c2ef836d0f76 0x17ac1d7851d072a 0xe6c066824b018a 0x118c19b40cd8a02)))) (q (q (q (w 0x18fa178c5210a3a 0x16743b0806f063e 0xbbc178823504f2 0x1e5c39a81350f56) (w 0x1bc18c42fb872a 0xa5c43387610653 0xe6c3558775072e 0x143c13b4337800a)) (q (w 0xdb636d87a904f2 0x62e28e818b0465 0x1bc18d846f03ad 0x1f3c1088495065a) (w 0x62c122861d0366 0xcdc42783ff0062 0x16742cf87ed10ce 0x16c42e7842b06da))) (q (q (w 0x16cc2b485b50c32 0xe541cb829705f6 0x1e5c3558735026a 0x19a41cd892d0a02) (w 0x33c3e38215019a 0x1ea43a580050eea 0x19043f242fb8f56 0x1e5c39a8135046a)) (q (w 0xbc40ff432d8162 0x16741b685b505de 0x1eac1d181270fae 0x1cd409a874b0f52) (w 0x27e433487970d56 0xbec058832d0a42 0x854066839b0d56 0x143ba80cf0f8e))))) (q (q (q (q (w 0x3363d587a90e96 0x33e18f83df080d 0x1f9210ac0b30a6d 0x2c406286ab13fa) (w 0x1aaa178c7350f2e 0x292409342fb826a 0xcde28386aa865b 0xdb639a82fb0f2d)) (q (w 0xc743b084c10811 0x2c437f87970976 0x47a1d1c6ab06da 0xa5406d8311061a) (w 0x28a43b040db877e 0x36c162844702d2 0x82c34384350bce 0x1f3c10e84ed043e))) (q (q (w 0x1874122899113f2 0xe8c0ee81ed03de 0x1cd43cb87ab08b2 0x1dbc1b680b10dfe) (w 0x1aac3ba80050eee 0x14377876081b7 0x1bfc058836d0d56 0x1dd406d87c70f2e)) (q (w 0xeac1d380cc81b7 0x292a105c6ff0f2e 0xeb41d58311874e 0xc5c204840705e6) (w 0xc461d683108747 0xebe069820f0fed 0x16c411f899d05e2 0x153c37f87350db6)))) (q (q (q (w 0xc7c188859d0ab6 0x1f5c2f783a30646 0x2c4093855d0b92 0x1d841b683370d56) (w 0xdf406286690856 0x1ea43a5879701b6 0xefc51787ce877f 0xc8c18f8311080a)) (q (w 0x1ea421587610746 0x19a41be87970e96 0x15742e480db018a 0xcdc09387d70bde) (w 0xc46355836d0162 0x17bc20283e70f9d 0x2c419b81270fae 0xe8e1b687970d56))) (q (q (w 0x55440f81b70659 0x6de11b823b0fee 0x6dc17883af04e9 0x1bfc39a86db0f52) (w 0x153c06d80c50cd2 0x49c3eb859d0ab6 0x1aac1b680b1066e 0x16cc1918760836f)) (q (w 0x101417a83a3036e 0x1e5c3a587a90812 0xcdc09387d70bde 0x6de355836d0162) (w 0x136c3e78a330a4d 0x8dc138851d0a72 0x1b6c3a587a9046a 0xcdc0938559109e)))))) (q (q (q (q (q (w 0xeac1cd836d0162 0x1cd40ef81e30f2e 0x31433481b70416 0x1db437f86ab01b6) (w 0xc7c3b042f18622 0xc5c3b042f58f2e 0x1e5c17a840705e6 0x1f5c2f7855d0b92)) (q (w 0xdb40588337024e 0xbc413a85750d56 0x16740db820b03c6 0x19a419b81270fae) (w 0x1d2c3d480db018a 0x1bfc39a87970db6 0x36e355836d0162 0x124010817b1261))) (q (q (w 0x4940ec81d70116 0x8242b08585024e 0x9e413b8641036f 0x1cd436d874b0f52) (w 0x10242fd85a70dfe 0xae401a42f18f2e 0x8dc13a820f01ae 0x150c37b854b017a)) (q (w 0x8c025852b0012 0xc5c092808b141e 0x1d8403787f30652 0x154443382f103c6) (w 0x17ec2f785a70ac2 0x1b6c3a587a90812 0x2637f87350f2e 0xd639a82670f9d)))) (q (q (q (w 0x10dc20288690635 0x76c136816f1466 0x14d402480ef0096 0x22c2c2806f12f2) (w 0x15bc29c85610fe6 0x76c126871a817b 0x1fdc37b80bd0042 0x1d2c3d48275006a)) (q (w 0x24191806f0db6 0x1cd40ef81e30f2e 0x1bfc2b087f30b0a 0x28cc2dc40358ec2) (w 0x1d2c3d487cf017b 0x1c6a06bc7350f2e 0x35c12080b512f2 0x1bdc29c85630b1a))) (q (q (w 0x78c36d874b0f52 0x1cd413886ff03be 0x3be018818a81af 0xee423281ff072e) (w 0x23d43b781ff8bd6 0x8e411b87cd0cd2 0x1fcc01a823501ae 0xc7406d87350ac2)) (q (w 0x243b083230dfe 0x12e201ac1dd0f2e 0x1dbc3dc84150146 0x119423181dd11ea) (w 0x12ec37f876100de 0x225c3e740a383ba 0x17ec20280a30f9a 0x1b6c3a587a9006a))))) (q (q (q (q (w 0xc8c18e86ff0e6a 0xd63cb80090ec2 0x182411c84e308a9 0x1f3c5198a2f0a72) (w 0x1ea43b687cd0856 0x129c3cb86db0e96 0x1cd437f81df03c6 0x35e0ee84b88147)) (q (w 0x5ac0e881cf0235 0x23d43b784650c3a 0x80406b84bb03ba 0x28cc4ca85390d0e) (w 0x78c36d874b0f52 0xf6c39a86ff03be 0x1f3c0ee8797080a 0x18f441384050146))) (q (q (w 0x3b401a85a10b4a 0x243b08323063a 0x1b4410640358f2e 0x121c3e78a330a72) (w 0x1e5c36d874b0f52 0x77c0f184b90e6a 0x1e5c20287350dfe 0x213c2ce85ef03ba)) (q (w 0xd409285590fae 0xc8c37f806f063a 0xd63cb80090ec2 0x22c01080490a6d) (w 0x1fcc09281d903ae 0x28e03787d70fda 0x1f3c39a887d0e35 0x28c51987ce81af)))) (q (q (q (w 0x1d2c3d480d70b3a 0x1d8419186ff0db6 0x2601a87970012 0x17ec2d381b704f1) (w 0xd4004840510b6 0x1d2c3d4876100de 0x1bfc39a87970db6 0xd0404040098d56)) (q (w 0x9c29682ae806b 0x92c30e8195006a 0xe54018818b048a 0x1db449680db072e) (w 0xe6c002877503ba 0x3bc1ca40318012 0x82c334824b072e 0x36c3b6892d0062))) (q (q (w 0x2400287750736 0xea41d280cc8063 0x1e5c1ca848d0f9a 0x1dd41cd80db0dfe) (w 0xf841104035800a 0xa543e0833d0f0e 0x1e5c3d584a1093a 0x2f2066c0db072a)) (q (w 0x187410085390fba 0x1e5c36d874b0f52 0x33425c40bd8e6a 0x1bfc355876100de) (w 0xd40ee8397054a 0x1dd4018839b01b6 0x382066c009000a 0x35e0b8845d048e))))))) (q (q (q (q (q (q (w 0x77c0f180bd0f9d 0xeb433480d70752 0x1bfc3cb88f50f9a 0x2401a81dd0e6a) (w 0x3343e740318062 0x6dc2e640318062 0x1674194827904ee 0x1ea41cb863f052e)) (q (w 0x36c39a86db0e96 0x1bc00287750736 0x101a01ac6ab0dfe 0xcf42f7878707c2) (w 0x36c3cb83950c7e 0x10d43e786ff00de 0x1dd43b08031063a 0x1aac004839b000a))) (q (q (w 0x21a420340058f56 0x179c0e588f48013 0x2f624e89f08063 0x3360d2887d092d) (w 0x1c6a070c53b0a15 0x14e4141861b019a 0x6140e0801d0906 0x9e413b84ad0412)) (q (w 0x17d42d385851126 0x1ea42eb84090bf6 0xb4439a87970db6 0x7637f80050f8e) (w 0x72066c1850519 0x143e3879702fa 0x5f4285401d8856 0x1f1c39a8797003a)))) (q (q (q (w 0xd200ec6ff000a 0x1f1c1688797064e 0x1d8400e86ff000a 0x9e40db8276803b) (w 0x22409140358b4e 0x62a044c0b301a6 0xe5429082c708f6 0x3be1dc824b072e)) (q (w 0x1bc01a85fb0811 0x1d2c3d486ab0416 0x1bfc16887350db6 0x1f1c3cb8761064e) (w 0x1dbc3b680ef0cd2 0xbec06d8005003a 0x47a002c7970e6a 0x37c041401d80ea))) (q (q (w 0x1af203ac065022e 0xc9c43540db80de 0x5f61f083c682d7 0x94a0c2c5e30799) (w 0xc4a0cac1c10372 0xd3a0dbc05100be 0x1a3c18b409d813a 0x3fc0c2880c8373)) (q (w 0x11f417f87de830b 0x82e1ed84068383 0x8364a182c30881 0x12ea110ca2d0e49) (w 0xcbc041424188ba 0x2a408b424780ca 0x4364eb810c84db 0x1462138c2171141))))) (q (q (q (q (w 0x5840f842838872 0xf844f541f182ba 0xb1e40287268573 0xb461ce839f0b69) (w 0x640dd820f114d 0x9e404480d30302 0xf5200cc12701aa 0x18ea044c3d113e6)) (q (w 0x6413a40d5825a 0x4b63ed82748033 0x18c20c0c1350f29 0x1c9a0ddc0c70192) (w 0x83e38682c715b6 0x1d1a099c1330e51 0xb1e13e828108e2 0x15b2178c2ff124d))) (q (q (w 0x4ec4f742f58132 0x7603b801c85f7 0x1de1eb88b107b1 0x198434f81310265) (w 0x20d4521413193fa 0x79c463413384ee 0xc6e27d80048623 0x32a19bc4fb0e49)) (q (w 0x2b22065c98d138a 0x24c39487950676 0x1ccc49482768127 0xd3e233869e8683) (w 0xdb63f988711441 0x1c8c3a981e70265 0xe8e3af87650eaa 0x1e21d2c72d0f1d)))) (q (q (q (w 0xe0418c43a98256 0xebe16b81b88703 0x3d433f43bf8f26 0x1dec3c9879b0eaa) (w 0x7a07ac68b0e1e 0x50c09240db81b6 0xdfc394414381fe 0x33222ac6950e0a)) (q (w 0x122418884ab057a 0x15e40b78001035a 0x5ec2b185650ae2 0x289c196888504ce) (w 0x157444981e70ffe 0x609387d70b3a 0x5c421d8a5d12b1 0xf94182417b9416))) (q (q (w 0xaf60fd89410466 0x1184017c02f088d 0x8cc266851a88af 0x117422b898288bb) (w 0x1c4c15e835108c2 0xba0bdc17b1416 0xf0c1f284d50a26 0x29bc000402f8466)) (q (w 0xbc4fc87190003 0xc6c11980b1003e 0x1ad434984fd0e2a 0xbe38884f70e3a) (w 0x1a4c27e8001003d 0x6cc38884f70d6a 0x1c744c887190162 0x627e871509ee)))))) (q (q (q (q (q (w 0x12ac3148a6f0069 0x117400f844b03ce 0x264438c84890002 0x1ad4349802f099a) (w 0x1c4438384f70e3a 0x1c5418d84110e2e 0x11ca000c1b309fa 0x18340938019008a)) (q (w 0x17bc2d385610aa2 0xf8438584050bf6 0x195c38887070d6a 0x286c11a84890e1e) (w 0xf0c0bd80010496 0x103418d84110e2e 0x1c5434984f70e3a 0xbe1be845509fa))) (q (q (w 0x169c2b085510031 0x101c4dc85fb01fa 0xc7438783e10e16 0x1c1c35a837d0062) (w 0x1c6200cc6570e22 0x92c50d8019005e 0x1a4c22a8001046a 0x1c5427b871d02f6)) (q (w 0xdf418d83c309fa 0x1c64537884c8003 0x8d41258a1b0032 0x1c740bd869308aa) (w 0xdf418d83c309ee 0x1c54000801f02d2 0xd430a400189fa 0x1a4c3848a6f06b2)))) (q (q (q (w 0x79c38887070d6a 0xc6c2088717081a 0x6600f84fd0e2a 0xc44c884e70869) (w 0x5ec00080190e32 0x11541e1831b06fa 0x13dc38e84fd0e2a 0xc431240018e26)) (q (w 0x116449c820d060a 0x13a44c840199226 0xae4387402f848a 0x1c2453780350bf6) (w 0x1c4438386b50d26 0x6438c801f03ce 0x1c741be84fd0e2a 0x1154000831b09ee))) (q (q (w 0x1a941bf87908003 0xadc254401989fa 0x27c0a4417b8566 0x26c400c87bc8367) (w 0x131c521401989fa 0x213c12882b38ace 0x3fc2ac883f10da 0x108215cc3e1101a)) (q (w 0x71a15ec295131a 0x3448f41c7884e 0x35e0f780d68637 0x24121a8cac70945) (w 0xa2c16c43e58852 0x10860a089cc85b3 0x18da03ac13b00e9 0x58422644298a02))))) (q (q (q (q (w 0x3be06280ee889b 0x270a001c0ff0005 0x132c1c944558772 0x29ac07888ea88af) (w 0x11be05b865e88bb 0xfbc1eb88430ce5 0x1a92239c3c307b6 0x64523447b93f6)) (q (w 0x120e11284d48033 0x5120c1c4e70305 0x1c9c39487231292 0x1a7c48b86ac828b) (w 0x97c089880e892b 0x12e40e184b28227 0x7064b9849b0382 0x42c083804f023d))) (q (q (w 0x41e0e68118809f 0x1f143c582050e3d 0x24220e1c7650d5e 0x3cc09241cd81fe) (w 0x22dc0854497942a 0x15602a810a8943 0x1c7c3e282d70309 0x128e3b286af0f16)) (q (w 0x19820c6c18d0f15 0x46c04744a9847e 0x65c39b44c18256 0x1dec1df8754898f) (w 0x230448643bf8d3e 0x18b418b44e38ab2 0x22fc01a447188e2 0x2a7c03780b5024a)))) (q (q (q (w 0x16e42fd82670ac2 0x195c53b83e1120e 0x1c2435a87070e22 0x102a133c5010e1a) (w 0x1bc3af44e98fd6 0x2fc05244ed8d52 0x141e1d68658814b 0x21e4339826b0e3d)) (q (w 0x13e027811884d7 0x46a285ca530ea5 0x1bb2287c13b00ca 0x71c242451984be) (w 0x4ec479453b88fa 0x19522a1c07f00fa 0x1c8a2a3c3710faa 0x266a2a5c733064e))) (q (q (w 0xc9c38c454f85ce 0xc0624d83008aa3 0x13622adc2030a71 0xf5448c8099029a) (w 0xd1c49782e7072a 0xc8c5194563954a 0x10822b6c4050812 0x1ab2003c587000e)) (q (w 0x6f2210c653047e 0x151c4f041bd8576 0x10f40c542bb88b2 0x3141258397072a) (w 0x3ac10c80e68317 0x3ce50980f28433 0x10f633c825d0e45 0xc4a2a3c2970651))))))))) (q (q (q (q (q (q (q (q (w 0x244c405456f80b2 0x15e61cd89068aeb 0x9d420381bd0809 0x154c2ce85ef04ee) (w 0x6f612e85590fae 0x27622c3c8c50065 0x12fc296458d801a 0x27c418488f48a5b)) (q (w 0x1cdc0f387008b43 0x218c4ab89d48b6b 0x110c314819d116a 0x202c00f806f006a) (w 0x1cdc3a687ad0eee 0x173e0d184f70dbe 0x173a2edc4111569 0x3b43e485b5032e))) (q (q (w 0x5d442a87510e6e 0x176c20888b70c66 0x9520cbc80b0eee 0x7c0ce8a210b22) (w 0x133c29d899705aa 0xd0c32484d703e6 0x65c2ba844f052a 0x1ecc3a888550942)) (q (w 0x5d44d18449052e 0x104445b85db0c66 0x3b443b87771016 0x97445980d4832f) (w 0xcfc1d983948893 0x19244088a228943 0x20a430744cf867e 0x70622781c089af)))) (q (q (q (w 0x18e22bac59704a5 0x23542424591868e 0x227c14a448588fa 0x3fc1e64597906e) (w 0x6060c086a8879b 0x16d63fd87d90fc5 0x39200cc0190345 0x79c2eb40e58486)) (q (w 0x175e24e84808b9f 0xa541618457134d 0x251414a81210d9a 0x1b842d0898d0daa) (w 0x25644b1445788b2 0x120c28e45df930e 0x120e19f84e7072a 0x119623285b70a41))) (q (q (w 0xa2c1d8833f10c1 0x5c02186ba8b6f 0x211c31885ed0b36 0xa0e1418392802f) (w 0xb541ed8009062d 0xf42004c3d907aa 0x1f5c16a85ef0416 0x2407681250372)) (q (w 0x6e64208a6a8013 0x854264420b9552 0x32406386ba842b 0x17b63f8826e8bc7) (w 0x234a112c2250a41 0x12302c411089e 0xf7c429460993a6 0x120c14a461987ba))))) (q (q (q (q (w 0x263420f4483931a 0x1230dc3f507e6 0x165c2b1461d9246 0x25604a80048c4f) (w 0x1226cc4d90009 0x1634002462d9366 0xc451d85de8b1b 0x3fc12f82508c6f)) (q (w 0x175427588168c7b 0x18fe12f82b889d7 0x24ea320c8630009 0xd1c00246438822) (w 0x7ee0fd8004868f 0x12269c4d30009 0x135400244d189a2 0x1046208800489ab))) (q (q (w 0x12207c4bf081d 0x132c00244cd899a 0xd5625f83548997 0x1219fc33f0009) (w 0xd3400243438686 0xd2e1a58004869b 0x12273c4e70009 0x12fc42f41fd83fa)) (q (w 0x105e25f84168c93 0x1052325c8c50009 0x12fc4524415897e 0x195e46f80048cab) (w 0x122afc55f0009 0x175400246619282 0x19a636a80048bab 0x12338c9ad0009)))) (q (q (q (w 0x12fc4f0467b8fd2 0x48609080048d0f 0x1219cc3390009 0x212c00242e585ca) (w 0x1aae25f89c08d1f 0x12114c4bf0451 0xc1400240e381c6 0x1ac63588004860b)) (q (w 0x12361c8370009 0x12fc1f246218c42 0x13c6278800487cb 0x12366c9c30009) (w 0x8b400246d3937a 0x1b565068004845b 0x12167c2cf0009 0x24ec00246db905e))) (q (q (w 0x1b9e37380048ddb 0x1dba37ec4bf0eed 0x12fc3b646ff897e 0x1c2e25f8a9c8e03) (w 0x1238dc4bf149d 0xb0400247259586 0x5660ac80048583 0x12282c4bf0a09)) (q (w 0xcc002472d957e 0x1cd656780048067 0x123a5caa50009 0x12fc246441f883e) (w 0x113625f844c891b 0x13ba04ec4bf0139 0x275400244ef897e 0xbe01780048eb3)))))) (q (q (q (q (q (w 0x123b0c4bf1411 0x215c002445588aa 0x60e0c180048edb 0x122a2c5450009) (w 0x161c00245638ac6 0x153e2a780048b0f 0xaea089c1130009 0x176c00242bb897e)) (q (w 0x165e2cb8004897f 0x12267c4cf0009 0x128400245db91b6 0x115e22b80048943) (w 0x122dbc5b70009 0x181400245918b22 0x120e24180048c0b 0x1230dc61b0009))) (q (q (w 0x18dc00246278c4e 0x13ae27580048c6f 0x1c62002c6430009 0x62c2f5447588ea) (w 0x3be12580ef0772 0x14922ccc05b0b31 0x104c3764643898a 0x42c08d476f805e)) (q (w 0xc9c4854097812e 0x1dde1448a908eeb 0x9ba3bfc0df00f5 0x13cc01947878392) (w 0x77424385188f2f 0x118c19884008f3f 0x7b403180828663 0xb1616289348803)))) (q (q (q (w 0x10144f583a705ed 0xbde2f78645080e 0x523d4c42313b9 0x1ea412482451416) (w 0x25f449c852c802b 0x9ac46487388f53 0x1ee61d2887c8f57 0x92c413829d0cc5)) (q (w 0xe6c11a82730b4a 0xa4c43a8655111e 0x26fc12f878f084a 0x5940b1815f0dca) (w 0x163c2ce87b884e7 0x97c3b681f306ce 0x58c0b2815f137e 0x22643d18273003e))) (q (q (w 0x12cc370831d03ba 0x1c4c21384250846 0x5940b1815f0dca 0x109c211889884e7) (w 0xe94021429382c6 0x1b9414987a3003e 0x26fc3a184190e26 0x1e3c0b1816502be)) (q (w 0x17aa0afc2730f4e 0x297c36541638496 0x14c02e811682cb 0x17609d849080a7) (w 0x1c12139ca650f65 0xf22135c7ab04d6 0x23a149c68b01e6 0xca029c12b00a6))))) (q (q (q (q (w 0xa7614783f506aa 0xa520e0c15f0381 0x57c3fc429582be 0xf260af87ea874b) (w 0x23f220cc15f100d 0x57c2ea442382be 0x4e0af8012884b 0x1a1a007c15f001d)) (q (w 0x57c4c6442782be 0x17560af87d48923 0x1ac22f5c15f138d 0x57c49b466382be) (w 0xa160af82848d0f 0x1b6a358c15f1195 0x57c45646db82be 0xe460af83908dc3))) (q (q (w 0x22ba389c15f0e59 0x57c20f472d82be 0x10d60af8434883f 0x32a3a1c15f130d) (w 0x57c15e40cb82be 0xaee0af82ba857b 0x177a2cbc15f0b2d 0x57c31345df82be)) (q (w 0x120e0af84828c4f 0x13aa30dc15f0c35 0x57c31b44eb82be 0x18160af86048c6f) (w 0xd420afc15f09d1 0x104c30e44e9860e 0x1e3e478874e8edb 0xa0413e857f1182)))) (q (q (q (w 0x15fc40a87068aff 0x172c510873a8aff 0x9f41e647a38c26 0xddc31343cd84fe) (w 0x19c422786d3052a 0x4d434b46278822 0x9fc13e817c8ce3 0x1e9e3e9874082fb)) (q (w 0x1d3c47886130b96 0x17243d345cb8e8e 0x2304140878e8c27 0x9f43a087d30b8e) (w 0xd0c2a247a784f6 0x166c0ba89a3052a 0x1bb429d82e105ce 0x1d1c20882c10c8e))) (q (q (w 0x1d343a2873b0f4e 0x1d2439e84f709fa 0x166c173853a8a8b 0x251c20882c10c8e) (w 0x19da3d3c3470cc2 0x153c34b870711f6 0x1d0448e859b0162 0x1dd218dc31b068e)) (q (w 0x11541cd865b0272 0x1c8413e827b0d9a 0x11563a485450e82 0xc6c32dc78f0e8d) (w 0x17342b085450502 0x1d043e985c71182 0x115413d874904fa 0xc6c3d3865a8637))))))) (q (q (q (q (q (q (w 0x171c46085450502 0x1d2413e87410fa6 0x9f42e5431b84f6 0x1156140874904f6) (w 0x166c36a82e70dcd 0x251c22a84110582 0xc6c3a684f50e8a 0xc6e39d8545068e)) (q (w 0x3b435e806f0dd5 0x1a5c09a827d04f6 0x1baa22ac7410e42 0x115436d80b106da) (w 0x9f413d8697026a 0x115639d87410e42 0x151622a84f70e79 0x11da2e5c6050671))) (q (q (w 0x172c3a381a50f46 0x1bac38384fd0e8a 0x1cf434b85450e9a 0x9f413d831b08aa) (w 0xd4c2ef431b8502 0x11560178669125a 0x16e22a2c3e10e81 0xc6c39f83e10ce2)) (q (w 0x1d3c3a0872104be 0x115622a874d0e0e 0x166c302c1750c11 0x6a427881fd0c6a) (w 0x18b40db85e7084a 0x1b0c24d8973086a 0x115418d84110b2e 0x9f42a286108353)))) (q (q (q (w 0x1cfc3a7827f0502 0x6de0d487470636 0x1bac0db81a50e0d 0x26020d4c1a90e8e) (w 0x4d448387070736 0x17a42d383e10e42 0x5f441c86450bde 0x5f634b831b0e7e)) (q (w 0x26020dbc4f50e89 0x5f43a641fd8af2 0x1d040d4874f036e 0xf3430985e482fb) (w 0xc6c39f827d04f6 0x5f43a4873b0e0e 0x974553417d8d2e 0x5f427c87448353))) (q (q (w 0xb8421183d4836f 0xe442f582e70503 0x1cfc33b831b93a2 0x1d3439e80ed01e2) (w 0x13ec05886bd030a 0x1cec1b6806f09e6 0x9fc13e827b0e0e 0x1c8434b813502fa)) (q (w 0x15fa13fc1b70e82 0x27c21e6c72103ce 0x258c2438169148a 0x16144608749058e) (w 0x17342e383cd0e9a 0x1cec510806f09e6 0x9ec13f8747081e 0x6dc34b817d04fa))))) (q (q (q (q (w 0x5c429d417d8dd6 0x6de208875903f6 0x1ae03580fd0249 0x9ee0be80b313c5) (w 0x188c51084331219 0x9f616b85e50b92 0x9f439c88ff0e51 0x694397869501fe)) (q (w 0x10d425c427d85ae 0x1184124876084ff 0x5c623081710eb2 0x2342090c1210905) (w 0x3bc09883e10a96 0x1ccc39c84870e52 0x127c2488723093a 0x17ac22f83e4858f))) (q (q (w 0x213c32143cd93d2 0x3c410581250ab2 0xf3433a808f04d6 0xb1c393885d0d76) (w 0x1ce424386951342 0x48424888b90e0a 0x5c44df86e9093e 0x27a442e86ba8243)) (q (w 0x24f41f08ab10e4e 0x136c18687290a96 0x147439984a50896 0x121c45c89f90a42) (w 0x48412281610e72 0x1a540bd832882c3 0x12b40f081e5051a 0x17bc2fa88671126)))) (q (q (q (w 0x152c09885e10812 0x1ca424d87330e46 0x5841cd84910772 0x121c35c81210402) (w 0x486374842b0a02 0x8c15b804b0545 0x1bbc0b588f90116 0x5f4193806f061e)) (q (w 0xe4417082948047 0x251c0ba82c5067a 0xcf414a404b9172 0xf5c44381048117) (w 0x5ae24a865282c3 0x5c61fb836b0d61 0x3fc0bdc8eb0245 0x241c41085228417))) (q (q (w 0x165c4ad428d87c2 0xaac30242a3852a 0xd2c2678424858f 0xe52186c4110022) (w 0xa8e2cb82a3067e 0x4c0db81930331 0x64e20888bb09e2 0x1bc0ed8801092d)) (q (w 0x13042cc826b0746 0x5a426d89ab043e 0x5740fd888309a6 0x7c24d82a90326) (w 0xb9418480510b0e 0x52402d805f035e 0x67414782c7061a 0x17e20882a312e6)))))) (q (q (q (q (q (w 0x104432386ed0025 0x10441518973035e 0x1c940a4405f80be 0xa8c4b982c700be) (w 0x6cc30e405f8822 0x25cc02f86d50db6 0x17e20882c70546 0x10220a4c3b90ccd)) (q (w 0x1cca0aec5cd0702 0x209429441818302 0x1aa409b8929024a 0xbf426e41938f96) (w 0x1b5c0c9810f0dea 0x156442785531252 0x1a143e588ef02fe 0x4943eb859d0682))) (q (q (w 0xd040c981bf0d52 0x1aa409287d70b3a 0xd7c54984be821f 0x136c26284d48327) (w 0x1f2c020826512e2 0x1244170816107b6 0x440c983950736 0x27c04c87a50dae)) (q (w 0x1e5409787190142 0x5f435481010d0a 0x261427d84be8083 0x1012020c0410ee6) (w 0x1f5c2f7809f94fe 0x94c0bf81a082c3 0x14fc06a82770e06 0x27a06ac17d0b4e)))) (q (q (q (w 0x1ccc23a80d50bf6 0x1e9436b8085016a 0x1a14097871901da 0x48a042c6a90202) (w 0xe541cd808502c2 0x28404c80ed0f7e 0x1aa40808685025e 0x29aa042c7950082)) (q (w 0x94c2ca853d09da 0x1aa407684bf14da 0x4dc23a86850e32 0x27e00f81010e66) (w 0x1dcc04281490729 0x28404c84fb1526 0x1042094085813e 0x2143db84f90582))) (q (q (w 0xf6420882ea8083 0x441a682c111ca 0x6ec34340858082 0x21427d87730692) (w 0x1c4a042c0410022 0x10602089851536 0x9dc13a817f0af9 0x10204cc5a70a7e)) (q (w 0x262c0874041810a 0xf8441587fa810b 0x3560be8534813f 0x2e2097c17d0a6d) (w 0x5f42d740b982fa 0x5260be8286826f 0x214a0b0c17d0b65 0x5f42b4419382fa))))) (q (q (q (q (w 0x6760be852a8333 0x8420d0c17d0a5d 0x5f425e41b382fa 0x6fe0be83f0836f) (w 0x1bc2108c17d0df5 0x5f444d426582fa 0xa8e0be8a2e850f 0x28ca0a7c17d029d)) (q (w 0x5f402142eb82fa 0xbf60be89788087 0xd2186c17d11cd 0x5f4264403582fa) (w 0x28e0be80a2861f 0xb421a0c17d0bb9 0x5f42b642d182fa 0x6f60be81bc8697))) (q (q (w 0x8521a6c17d0c31 0x5f417b421582fa 0xb6616c83fc82fb 0x93613b824d03ad) (w 0x68a17bc24b13f1 0xd1c1ea435f89fa 0xe0627c87bc86d7 0x1ce21d1c03705e1)) (q (w 0x1abc3cd83cd826a 0x198419a818487e3 0x1204372878b05aa 0x61624d8301147a) (w 0xfde19a83470945 0x6360c68a8b0d79 0x21bc1fec2ab0c15 0x6c40c244098f7a)))) (q (q (q (w 0x1bc1fb832f06a6 0x1e6c33681390d5e 0xee424883b1003e 0x3241cb83990e3e) (w 0x4e63b2800b0e72 0x13f43de886f0c15 0x4e625381390ef2 0x6341e280a707a1)) (q (w 0x1abc1f8806f07ee 0x16dc15e876509d2 0xa5c25384090856 0xe5428984d0814f) (w 0x1abc1f8806f07ee 0x104c05380c90eca 0x4e425384090856 0x24b41a986e4814f))) (q (q (w 0x1b920c2c38b060a 0x198419783530602 0x16dc15e8139030a 0x4e625384090856) (w 0x29e09c80a7003d 0x76409cc4370631 0x18a430f858510ce 0x10bc41881d8830b)) (q (w 0x6160c284af0862 0x1f420d8c1030721 0x114a18cc7bd09ea 0x17ca197c17f036a) (w 0x12412842db85b6 0x6542944049849e 0x2334398419584c6 0xf361e686ae84c7)))))))) (q (q (q (q (q (q (w 0x20321fbc3270011 0x332204c3e11066 0x9e41748209057e 0x3362ce85ef04ee) (w 0x8262d084911289 0x108e22c844d0335 0x10be2d0849113f1 0x10be217821b0411)) (q (w 0x207a120c1ef0481 0x1bd436881550a22 0x156442787d70b3a 0x1fdc00f4155824e) (w 0x91412486c88863 0x1c9c07f8704848b 0x11360d085488493 0x86606180370431))) (q (q (w 0xee4229c4f3098d 0xf361f083cc88ab 0x1e2230c2e30721 0x157a040c0810616) (w 0xe8c1e444758826 0x1b34095874b0262 0xedc09843a38b22 0x23c36683a30bd6)) (q (w 0xb4a1d1c13108aa 0x18c14a800f054e 0x9c03d42a780ca 0x3ac05682a7004f) (w 0xdc1d1821901ce 0x4ac098808f0186 0x4ac01b802685a7 0x2b415340278262)))) (q (q (q (w 0xdc10c80eb01ce 0x4ac01381310186 0x28643c84027811e 0x7bc072800e81cf) (w 0xdc04180c30802 0x23c1e480650256 0x1e1c04b400f804e 0x4ac04181f10016)) (q (w 0xa74007808f00ca 0x1ec169800d0c72 0xf24032812b006e 0x3e0988027011e) (w 0x131a013c0370261 0x39c09884f50496 0x9c06180eb136a 0x39a0f8c12b0262))) (q (q (w 0x131c155821989ea 0xa7609881f10772 0xa9e09880c30731 0x7c41dc84f5098d) (w 0xb5c56a42ab8262 0x11142068471142e 0x56c033802908d6 0x12243c3826f0102)) (q (w 0x17c08b8ad90156 0xc7409583550216 0xee4165808f004e 0x10d40c08a030616) (w 0x39c00583f10766 0x3400785d50556 0x7c41e4829d054e 0x1d2a006c1310186))))) (q (q (q (q (w 0x1754006802789e6 0xecc1d283b9098e 0x36007813103e2 0xc2c0068027012d) (w 0xecc1e484c7074a 0x23c0f885d50772 0x4ac005800f0262 0xd2408083d28017)) (q (w 0x344f38164801b 0x2742006c08f0016 0x13e426380e7018a 0x17ac081858709e6) (w 0x23c098800b02ca 0xf2417d400f801a 0x3c05f80a90bd6 0x23c098800d07ea))) (q (q (w 0x46c0558786801b 0xe4a007c06100ba 0x1e4161800f079e 0xf2414a803b00f6) (w 0x18402c82e3146a 0x9e04781310256 0xfd42f5803b02bd 0x46410981068053)) (q (w 0x2a41a480a50052 0x2c095802702ca 0x592013c08f0262 0x3401381030202) (w 0xf2006c00b011e 0x9e03d807f0322 0xf1a014c8e10529 0x171c43681cd069e)))) (q (q (q (w 0xd5201ec31505ae 0xa3c183830b04da 0x2b402e816480f3 0x1e414a817103a6) (w 0x314047800b0256 0x123422940818262 0x2841aa828f0666 0xf456c805f0102)) (q (w 0x3444483c1063a 0x2c15782971406 0xcd409880c50586 0x140c4bb403d8716) (w 0xfc412f81810912 0x219c427861f098e 0xf0418e83150b8e 0xa5c501800d1112))) (q (q (w 0xe541dc83b3086a 0x20609880c5007a 0x20456c84f300bd 0xf41ca83b9098e) (w 0x2c1578131018a 0x2841aa403d8586 0x22f400f407980f2 0x15041a780ff0103)) (q (w 0x17c56c82d70912 0x39c1f883351112 0xfc412f818109ea 0x1e409883b9098e) (w 0x10d4047812b0732 0x31409883c90766 0xf450183c1001a 0xcfc1c940798262)))))) (q (q (q (q (q (w 0x30e3208ad8814b 0x4c401e807906ad 0x45c0508394807b 0xbec0398295060e) (w 0x2a405f812b0816 0x2b641e6853080e7 0xabc32484bf00f3 0xf0418e800b052e)) (q (w 0x343948a031112 0xee41db803d0d2a 0xf2418585d5022e 0x23c09880a90256) (w 0xc2c08b80a10732 0x2a403983c90baa 0x23c098812b017e 0x4c41dc864880e7))) (q (q (w 0x16ac06180e68203 0x77400f89a109ea 0x37c02a805b0752 0x4c4095804f0982) (w 0x18450188890782 0x69437440c3811e 0x17a4083c53f04a6 0x42e3318ad914c6)) (q (w 0x11fc08583351299 0xc7408080c304ae 0x3412487290782 0x59401e84350d2a) (w 0x17541db800b00e6 0xf2418483b9098e 0x41c2e641018262 0xb9412b8ad9062a)))) (q (q (q (w 0x280c44483c10186 0x192426386950492 0xc240808297055e 0xee41d283c90baa) (w 0x34098831d076e 0x2c0398165007a 0xd5406283948187 0xb9403c4101801a)) (q (w 0xa5417f83090202 0xc7414b82c3055e 0x280c44483c10262 0xf434a800d0e52) (w 0xd5c061800b00e6 0x39a039c1310186 0xbdc324407989f2 0x1e609883b300f2))) (q (q (w 0xccc03c80c50941 0xf4039828b051e 0x2fc2c6403d8262 0x1e610c84c680e7) (w 0x20c03d8055001d 0xe5c15782c9001f 0x40606285048187 0xfe4144803b02be)) (q (w 0xee4047800b0066 0x402083c12b0262 0xbec04e41018016 0x2fc0548651123a) (w 0xee4047800b0202 0x284508409d8262 0x2a43288395052a 0x27403c4101817e))))) (q (q (q (w 0x15403f409d801a 0x184027805d0f0e 0x18406280c28217 0x41c04e807302ca) (w 0xee4047800d0016 0x1e4095803d0262 0x3e030800e80e7 0x85c3c3807100fd)) (q (w 0xe5407480a1022a 0x4401e800b0256 0xcc22a80a9017e 0x1944006829500ca) (w 0x2861db82fa813b 0x20618984870101 0x2b6417680c385ae 0x22240768011097e))) (q (w 0xf0426384f31406 0x45c08f83b904ae 0xa5404e80650202 0xf4006812b0142) (w 0x2a40398651017e 0x9d811e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,562999987039322144),(1,492781045625923436017268661065435272437774),(2,1121525515335147634),(3,2312457168329683110406533138440232),(4,542281209391555010140188172302),(5,14429511713),(6,14698602529),(7,4462669917530542204281819378049160),(9,98967590600843),(10,1121523315171074220),(11,4868357704945670780549982153203744),(12,126458468679712),(14,8117508748120295710868),(15,46),(17,153825078034754829045910159355506726273055),(19,62871522038249713698963590),(20,968390482211733654),(22,118211594215559),(23,1121528813870030962),(24,1121528813870252205),(25,121510666362994),(26,8782530966035846037480816169443342),(30,14430117921),(32,131956093378672),(33,2535581007247792759326507889188896),(35,827043686533867342118183862342),(36,1414163272303001611),(37,71032915284528044258312327),(39,66498963705985443386523794),(41,990903528384978977),(42,119857170497679),(46,8117274542246364086411),(47,1058472920454709362),(53,10551947481160811274251),(57,15436800033),(58,544759209186050283942687490201),(59,986400482137440410),(60,16644882465),(64,36557989132899218078769593152700899354),(66,594258371096495607142731218958),(67,309514329630138465305336471574),(68,990912328638890130),(69,986406530055766216),(71,1277985),(73,7464521016089444340984362906017839),(74,1032479775902164654429017956383),(75,66498963705985443386458250),(76,8782565638935674197615564604915744),(77,127001244287006),(78,118207768846369),(79,309514329630138468605683499040),(81,1022662088029581465168818470943),(82,972895731307823218),(83,9187564034424113692786),(92,1012721393541430119660534218762),(94,9187564045425672847533),(97,299483046976710394501280583678564860649498),(101,9187455941986816770182),(102,4594116865210905763658227894359473756846702624),(103,12986944727088460570656),(104,6494033124652764741768),(106,1823976541990764550),(107,132506654679193),(109,2914918868503589281818),(112,36574175444396339576037408),(113,9003029041347177382002),(114,6678442016945168629896),(115,15435874337),(119,136905305546905),(121,119857236664347),(122,1053962170041892911),(132,896306371543924372040243961903),(133,36558191964416246477273220180513800331),(134,70730203930465373939556366),(135,4868164576022492013713254145802254),(136,7674696811760306995336),(137,309519467786282299260091490318),(144,9187546031027163684928),(148,18136064199188363872485390),(150,19647258430245742634549270),(151,1841990940500246534),(152,1245217),(153,309520072249192106574746091552),(155,1787984033285242952),(156,12322888955985366671374),(161,2312459644815663473041492838440974),(162,70730203930468672474439694),(163,91819019944070),(164,1805998431794724936),(165,98416089710726),(166,124804368777350),(167,36573953939340721308172335),(168,1080983763846643793),(170,4561052310175672571901300630257953891300851726),(171,1080993112984207494),(172,1116972981198831730),(174,1069686582993754852333218693134),(176,1824012830304206920),(177,136904768675993),(178,80273610948641),(179,194621209362531),(181,12987624804168170209310),(183,1324114368224616454),(185,4787193425973211725245748555784332),(187,1085493967993495686),(188,119857236893723),(189,18136064199188913963876374),(190,560806112226162714636802317919660936527897),(192,16107044897),(193,75264155639667351533183090),(194,34155954793723862473629710),(195,118761685827751),(196,1121523315976634537),(197,9187528014428624314521),(198,579421829417875319078397403150),(201,1747451636638908488),(202,114859537981668596111482906),(203,1117021914566713464),(204,1769969634775760968),(205,9187564043773251289260),(206,1751918947952836614),(208,1769933346462318598),(209,1753174),(211,1121528814205984849),(212,11584848044704326213661),(213,7583834161),(214,10994736881380184383498),(216,986399382491603083),(217,63140865398124028221031242144504447048),(219,36272091640008665385730100),(220,11621714496409299034126),(221,1080982118203474032),(222,47688082829932397421023843468236267546),(223,247617025508246573941046968348),(224,1085496717980836020),(225,70730203786380976887029792),(227,130304208887976),(234,1360149213027319846),(252,1378164161628233746),(253,12148170866),(254,517287690242628605853346771535619414253600),(255,75264524637600318273822870),(258,2312459644815663563120083462258719),(260,9187577559523090161840),(261,27505276271257128777539606),(262,1044962122311319761),(263,1441271737995706424),(264,14942272545964605792262),(266,16617317561419300461217300369379508230),(272,14362001441),(273,18136064199188913963876366),(274,1121523865061056663),(276,136903225057395),(278,124259244089458),(288,132506654998697),(290,1121516166399230042),(291,8892253978219376779400),(292,119851062648859),(294,6491118808599484406086204083363854),(305,128647155802155),(306,15089702383366206349318),(307,36224546120920295996882709796574461983),(309,1278013),(312,136904768463029),(313,94909827478768918754459674),(317,15089589791725851959306),(318,69517182640943952485113903),(319,132506990575792),(320,581898317464849823625718743178),(321,75264635322574959376261330),(322,986403230916870298),(323,33853944816845430664527916),(326,37783211994024354503131168),(328,1053962164874338334),(329,12766128769493791031327),(330,14228750536),(333,37783211921949166198521888),(337,14942425704640249831496),(340,129208119345182),(345,517286689366230118061172669833153459150879),(348,2535585955985303143781221217329166),(349,9187564043225978699891),(350,1121514518943989895),(352,124259511984242),(354,127008157278374),(355,1058472920454586482),(358,101167016362023),(359,1049459124130234482),(360,15052993577442018517068),(364,1035949424760160412),(365,13355924648407215857675),(366,7343049349592778218679346689310730),(367,12175328519691929477130),(372,12987016787981637378080),(373,15053106169082507141192),(376,923349534779752584),(378,120960977133715),(380,1445740694684819470),(382,14351832620417824284678),(384,9187564045424129581225),(386,136903694655602),(390,15052993577442286829597),(391,15052993577442018426905),(392,111225787599529898595065903),(396,16644882556),(397,616565172479403904944022175894),(404,12322785372643577421855),(406,14508844018487257410486286),(407,34458075464564892984762386),(408,1121528814205739181),(411,14362239040),(412,9187564045425673175154),(413,131957099700320),(416,297135835857889432578000748568),(417,120410819158130),(418,1121523315976626377),(419,120410953375858),(421,1010265462141132823407404638240),(422,14315123814493904920648),(423,14630494238),(424,1085496168627806416),(425,136905372631213),(426,981901281160478835),(428,109412398870107956041179215),(429,86446239315251122252668960),(431,1753191),(432,309514329630138468605683433504),(435,11585037196439035723823),(437,990912328974418034),(438,23879015370789649801011222),(439,119311374590104),(441,534855082268526168386226962446),(445,73752592532275843088703636),(447,37782510941182860168790047),(448,15436054643),(450,29319661219454985995280398),(455,74961481197161656525832312),(456,986399382491603098),(464,945838393240854617),(468,792711609139134497),(471,264946674421302465400494309390),(478,136904701452441),(479,70730203660261490925191182),(480,475169),(482,130306826453197),(484,119311441690777),(498,1121523865396904051),(504,1015841),(507,542281209981927381692559122446),(509,11142342363016482644010),(510,127558852731015),(512,8892267487368991449224),(513,1116978477548322848),(516,309514329630138465305336471566),(519,15705333875),(520,129208120270962),(521,15705358563),(522,15436898419),(523,1062974317032202355),(524,968386083359498375),(525,16643940448),(527,69823546729544850863652978),(528,1116976274834137118),(529,9187564043223495475315),(530,9150643533480191475826),(531,9187564043225978830963),(532,126452830773345),(534,123616834470152191827386402),(535,9187564043225575891120),(536,14905419607257672720418),(538,16174973137),(542,85767141957691),(543,5050916748228279694518374927654944),(545,14508844018487257410519054),(548,19647221536763092773609498),(550,25993159608410576154345478),(551,1085496717980950733),(552,15385665550033370071100),(553,16643940385),(555,9187564043225575850098),(558,18136064199188913963900942),(560,8080597252170094690443),(562,1121528812863619241),(563,119853277749278),(564,267427390608980068933149515790),(567,8043465012764586795031),(569,66196141712057802028720186),(570,9150639029330808291442),(573,15436791838),(577,1121514518407086194),(578,581900130225930512271197724686),(581,6775032974612055878588697816588302),(582,9187564043225643245683),(583,13577366650333038387277),(584,136903762043084),(587,10552519480644684996622),(588,13429788193594314162220),(596,684613670256779321),(602,1085496168627544240),(608,990895282450432033),(609,1085496168560664777),(611,16643981345),(613,134705409843314),(614,134705409581170),(618,134154512908402),(619,1589832795231322144),(620,124258908258418),(624,5301854223),(625,10588913037351588585514),(626,4427745561524495081490),(627,136905641074802),(629,9150643533480057020530),(630,131948911910927),(631,134704335847539),(639,1751966233396035670),(643,684613670324084800),(644,528181378281776867204016186337521666637856),(645,119853277749326),(647,8117490733720444027033),(652,37782916774043986778521632),(662,1121528812863561843),(665,132506654941360),(668,15089887040847405711394),(669,1058470170803470504),(670,3514655),(671,3547451),(673,62871485216827957417459852),(675,12323321301549594304543),(677,131947905556544),(679,8670956121169920614514),(680,1080917242319331386),(682,66498926925102680015872140),(683,132503232192570),(685,123616354661143794283773986),(687,1117016966630621298),(688,3547423),(689,8670960626972531286130),(690,14647165183078376472610),(691,12765561280206010277919),(693,1801505829297111126),(695,71334740861516985543000203),(697,13355929156955920621615),(698,37783211921946417352228890),(699,3219755),(701,1085496168627699915),(702,6368958896100940945220405467365416),(704,3481903),(706,3547439),(709,86441553765684210439553055),(710,1035946121862733938),(711,3383611),(715,1058472920589369458),(720,1121528813870227632),(723,3547457),(724,3187043),(726,1765477032278147158),(728,1819520227806593110),(730,309512515282083774287235506198),(731,1121522765482598514),(732,37783396411922745173442592),(733,1837534626316075094),(734,3187019),(735,3219787),(738,309512515282083774287235506190),(740,3481935),(741,75264524660127114853007474),(743,279805884528870633537433624608),(744,15200680102428179562528),(745,16644882510),(746,14832836817),(747,1085496716369961130),(749,986407080079573106),(751,9187564043223227007144),(752,34156139369260888915304480),(753,118207634554944),(755,1121528814205984976),(757,121510733349021),(758,1121528813870096564),(763,94904624852840169098043423),(764,3219811),(766,80273610948638),(767,1035926881885814886),(769,111234162421339913628229664),(771,8892375597952793968813),(772,1058472919313989746),(774,3383659),(775,1441214007528095776),(781,75264155662188648540119154),(782,1017933926738837618),(784,990912325082046578),(785,3481963),(786,98967590600762),(787,8892389116448727556210),(789,27808651491857247890653210),(790,8707921675711766282354),(791,109412398870107956040917039),(792,1080944184179867760),(793,1116972981198831736),(795,75264524642104469267742834),(797,11806208973589243494429),(798,94905288935630121780789279),(799,2535585955985303166299219354181646),(803,136904701657257),(804,16643940416),(805,986406529451376754),(810,1121523865061326963),(811,1017933926604423282),(816,136903292002418),(818,19647258394225192691089440),(820,9187564043225643262066),(829,1058473471284658290),(837,14631010397),(839,986407080079966322),(840,10470252679),(845,14362239006),(849,1085487369044762714),(853,70730278001254219290083443),(857,74957828291418468139728920),(859,1022604971449958754996294475818),(861,80273610948672),(862,23879015370781403396653070),(864,80273610948686),(866,1117010367413059752),(869,80273610948704),(870,986407080079450226),(873,1099002568590942322),(874,986406527370879090),(876,309519165813032273038830600224),(877,986406526230118514),(878,1121528813870399704),(880,98967590625448),(882,98967590600828),(883,1058472919582457970),(886,136904365744242),(887,279803768576604364068803043350),(889,11806479223652350337056),(890,114859759342597481028821024),(891,117269494144196338226946082),(892,37781330205425513064038426),(894,16644751475),(895,15436791923),(896,16644882547),(897,11806208973589042167833),(901,15435980878),(905,986406526230093938),(909,16643940430),(918,132503232209073),(922,1053963273782337650),(929,98967590600871),(933,990912328974811250),(936,16644751438),(940,1058473471284396146),(947,136354073329754),(948,126458467917914),(949,14206428078128464511811598),(950,8634112174821318475890),(951,1121528814071357554),(952,16643711040),(955,136354006147224),(959,65591900280288358920470668),(963,12685050033),(971,121510666363001),(975,71635385522569407101362208),(980,9187564043226314358899),(983,37783396411922745173434400),(985,16644751418),(1003,3383583),(1007,1062978719844090060),(1008,1117024659184681049),(1009,10551947470165694996502),(1010,19647110820264355939139598),(1011,52782665293851),(1014,3383599),(1015,12986944725439260139551),(1016,1121528813870096557),(1017,10551893420373096783894),(1018,8892267487368991449230),(1019,122105197422654854925770786),(1021,11806479192865622130720),(1022,309519165923712734181814820878),(1029,16644882646),(1030,10551947470165694996494),(1033,990912328101912715),(1034,11142315338119512449038),(1038,309514328670813196232205615135),(1039,19647258394216945615552526),(1043,3514721),(1052,3383643),(1053,29319845736440270149992480),(1055,3416379),(1056,2580767),(1057,707150362641645626),(1060,539769061058762446553242501160),(1063,3416445),(1064,16644751456),(1066,16644751390),(1069,29319845722916825407553568),(1070,120411020517523),(1072,1035946675981140168),(1074,19647258394225192422604814),(1075,3383631),(1077,29319698112943135964528654),(1078,3416411),(1079,1121524408642306150),(1081,86441406191725022686732313),(1086,11806479192865622065184),(1090,14508844000472858901004302),(1091,120960977551507),(1092,14630469665),(1093,1053962166686457949),(1094,126454307012635),(1097,3481969),(1098,1585388571379564576),(1102,94905289007684416478355482),(1105,1085496168627437740),(1108,11142315338119445266446),(1109,19647258394225192691040270),(1114,136355146301483),(1115,129207784136843),(1116,127008090284167),(1117,129207784038539),(1120,3416427),(1121,14020088508102268911676),(1127,1116991675178483832),(1136,118211594494102),(1137,1292586425544015904),(1138,120410617782426),(1140,15435980896),(1142,1053963273782313164),(1146,1121528813870252208),(1147,29319698112917294823981078),(1148,29319698112917294823981070),(1153,104576695564622343550132250),(1155,12987070831177367224352),(1159,9187514494833447813320),(1160,19647258443765338347929626),(1161,132506655146153),(1162,12987052816778052313120),(1164,98416425255046),(1165,1035946125889290383),(1166,1035946125889290374),(1173,309517654397557380915957006361),(1174,136905372663977),(1175,118761685926023),(1177,1085496168627699853),(1185,1044962122311319752),(1186,1121530463808970968),(1187,127008023134343),(1191,1058466873409683661),(1192,127008760782983),(1193,1121530461929537689),(1194,3514715),(1198,13023964301730452537376),(1201,1121528813870399654),(1202,1080993118353596618),(1203,1121528814205796553),(1206,792721504743784529),(1209,129207784546474),(1210,1878069771875745852),(1211,13577366650333239771216),(1213,101166211055667),(1214,9187564043226314358984),(1215,118761685434451),(1218,131956832125040),(1220,10469621787),(1221,131951865233435),(1224,1121530463808970936),(1225,1085494518219423945),(1226,12987070831177165439005),(1228,12322934001327489499150),(1230,11806461196059701379097),(1231,37783396411907901430693917),(1232,4295352335),(1233,127008761258150),(1235,1085494518957662409),(1239,98967590600734),(1243,127008761372807),(1244,29319845686869884500394006),(1245,1059696320886729280101571313679),(1253,5050916748228279694518374927663136),(1256,1121523315238314134),(1261,1121523866068074712),(1263,132506923630797),(1268,1058466873409249419),(1269,12987016787981905813536),(1270,132503232192542),(1272,1121528814205984944),(1276,1121528813870317752),(1279,118207633670168),(1280,16644882462),(1281,639009),(1282,16643940382),(1283,1711498158918041660),(1285,136904432885932),(1294,136354072518746),(1295,279803768724178316658479456278),(1296,12322780866295170981919),(1298,6442835983),(1299,11806425149670160719904),(1306,66196547657538609962229900),(1307,986374640459890766),(1308,12987034802380415344672),(1310,1085496717511073962),(1311,10551947481162623221791),(1318,42885316059195),(1322,37783396411922195417628704),(1323,52780920709179),(1324,1080992561818869838),(1328,16644882496),(1333,10551803340134145040398),(1334,1080992560945946667),(1335,3892699151),(1336,128658296430698),(1338,106394622792095407274688544),(1339,1116976276981882938),(1340,1116976278793887833),(1341,1116978477548707933),(1342,85768417288270),(1343,1080949679992873053),(1344,15436791932),(1345,136355549724784),(1346,14020606488578863251516),(1347,86441553698130216028995615),(1348,264946977058585738679398121486),(1349,119855089180699),(1351,16644882490),(1353,136355548913776),(1355,128651182333995),(1357,131956831314032),(1359,10552519420721301282838),(1361,15436030048),(1364,11585118260681968443421),(1365,264943046905883795369207521306),(1367,11806713413031996907552),(1373,11843219566322291834911),(1378,1053963273782313099),(1381,1414216053290549298),(1382,990912328639283339),(1388,15704342561),(1390,7181131819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc229818b07c9 0x42a050c073001a 0x2b4074804f042e 0x4ac062839506aa) (w 0x594047803d001a 0x2a6050800b013a 0x292007c0d9001d 0x20414a40a586f6)) (q (w 0x87410b80e9014a 0x72456c801305ae 0x1fc37380390076 0x15402d825700f6) (w 0x45c029804f01da 0x22241e0803d0256 0x1840398a03001a 0x23c005809d02ca))) (q (q (w 0x3a027c0a90142 0x594006803d0256 0x13c050800b013a 0x63c075400f811e) (w 0x1fa040c0390106 0x4c3c381cf0ade 0xe5c15282950102 0x1cc01e812b001e)) (q (w 0x2c04e816500c2 0x13c05680ab0142 0x72c0b9400f811e 0xe401d8013052a) (w 0x130402a807b00fe 0x13c05580ad001e 0x23c0b280610142 0xf4006800b0256)))) (q (q (q (w 0x1543bf400f813a 0x23c09584c1023e 0x131c006803d0f2e 0x2740b280610772) (w 0x4e007808f0016 0x2b6424381dd08d1 0xcc373831300ea 0x154501801f09e6)) (q (w 0xf4033805900ae 0x3444483c100e6 0x131c1d983b7052a 0x2740b280610772) (w 0xe6007808f0016 0x14c56c80ed0185 0x2224019805f00ba 0x13cc501808f00c2))) (q (q (w 0xe403d80dd01be 0x131c030801304ae 0x23c1e08165052a 0x3c1d983b70772) (w 0x34005812b013a 0x2e0988073007a 0x2512006ca25077d 0x1fda007c9f90436)) (q (w 0x1fcc00f40138422 0x96c13b40398ac2 0x10c41b28160807b 0x9e40698405019e) (w 0x16742a685ef0e06 0x14e4ae8906809f 0x17bc38185390695 0x1f5c0ef81e30b3a))))) (q (q (q (q (w 0x2dc0378873103e 0x1b5c3d2805584be 0x16605b86ef0e32 0x155202ec37f0001) (w 0xd4c3f8866906e2 0xda414a407380c6 0x2063f3877a80eb 0x76a04ec0410c61)) (q (w 0x25b2050c141027e 0xf6c2f584070076 0x13f407340a58276 0xe0c1c3886a8153) (w 0x2de5438726815b 0x1a241f181bd147d 0x1b7c3c487990e3a 0x23c27986490f5a))) (q (q (w 0xf8c0de40bf81e6 0xc3d086830f26 0x20fc079810d028a 0x160405085591182) (w 0xe04784970aba 0x244c16a84eb0a75 0x1a2c14983cb066a 0x3cc21580030822)) (q (w 0x125c2ac886d003e 0x10c413b4003811e 0x6a410183ed02c2 0x6f448a83e904ba) (w 0x1c9c3c4867d041e 0xc3be877b0e1a 0x16042ce85ef0142 0x15642ae87d7107e)))) (q (q (q (w 0x23c00f806f092e 0x1f42001c0bf01e6 0x1c7400f806f0c7e 0x19243c48799098e) (w 0x143c1e440bf89e6 0x17c38b82d706e6 0x99c0198257018a 0x1c743d983e10b72)) (q (w 0x20412480ff1516 0x99a040c06f01da 0x1ecc38f805f018a 0x30e38787050e3a) (w 0x34e39b81130fa1 0x29e4336823f009d 0x17bc48a81130f62 0x1ce41d68906809f))) (q (q (w 0x2c4062804f0cb2 0x34c27b81a300be 0x314254404f8bde 0x1e643cd805f0b8a) (w 0x30c027872910a2 0x240c38b404f80de 0x222c3d740c38e1e 0x8143c987310f86)) (q (w 0x28402781c30186 0x15743eb886d0b02 0x1bc04081250ab2 0x2fc001842b003e) (w 0x88427b84c68007 0x2672001c0030016 0x2a7c32f87d70b3a 0x94a027c0b1018a)))))) (q (q (q (q (q (w 0x2a7c454802105fa 0x16743eb87ed0b1e 0x24540c988490de6 0x78c0ef80990bf6) (w 0x17c3c181a51156 0xfac00f806f009e 0x1e2c12f85b907ce 0x1c343be86c70ece)) (q (w 0x1dec44487270f12 0x25a001c0bf0006 0x142c2dc404f838a 0x97c3b187550eca) (w 0xc38487230eca 0x3cc135812c8103 0xc5018080812f 0x206279871c8007))) (q (q (w 0x2a4c3e883270811 0x1c6c00f806f09e6 0x20450e841b0006 0x30e05882cc817f) (w 0x1f2a05fc453017d 0x1f84333823f00a6 0x1f243ca87850e32 0x81400f40d98006)) (q (w 0x31402f87bf01bb 0x1d7c2158a8301b2 0x2fc00187850e32 0x37e070801e81b3) (w 0x1c7438780e7864e 0x33425740f38e12 0xb442dd40cd864e 0x96c12c80cd085a)))) (q (q (q (w 0xf7c449859d0c1e 0x26e447b855d0fae 0xc9c07f842b0fc6 0x41e21580dc8203) (w 0x42e0d184e10159 0x2c408387c300be 0x1d8c3cc83270202 0x183a08ac7ad0dbe)) (q (w 0x1f5c2ce80e714ae 0x45e07981150fc6 0x17c07380dd0f25 0x68c21581170162) (w 0x376079811509ee 0x39e2ce8a4d0c1d 0x2340fc80d50b11 0x79c03485f7029e))) (q (q (w 0x2c402f875d003e 0x163c40687e30036 0x37435f80e70fae 0x3cc08a84f70346) (w 0x1dec0a880de80d3 0x2fc00180690f12 0x314283406981b2 0x17bc02f872905d2)) (q (w 0x13dc39887d70346 0x10ac37482050b16 0x2fc39187050e4e 0xc03487330e6e) (w 0x4d400588508007 0x88205fc00300d3 0x1cdc06cc00b09ee 0xe00180bf01bb))))) (q (q (q (q (w 0xb9c1ed8a070901 0x2fe038805713d2 0x37e18f83eb080d 0x14e4073c30f0695) (w 0x10d2079c0df046e 0x4ec03187f5146a 0x35c10088cf00c7 0x2fc079866b0d66)) (q (w 0x77c3e8825f0ff6 0x16742f7824d03c6 0x15743eb884f0b02 0x7c36f87ad0ab2) (w 0x1fdc432411581da 0x45e11d823702de 0x37c08cc2150695 0x45c3fd85a5104e))) (q (q (w 0x9ec0d080d50ae2 0x29205ac25f016a 0x2fc4f4864d104e 0xf22026c071009a) (w 0xec074839105c2 0x233c07282430156 0x21940ee804d00c6 0x113406b813b0042)) (q (w 0x1f4412f80b50cd6 0x12c08a81270162 0x3c407d80f70d12 0x13ec38d842b01da) (w 0x1bf400f86df0f5a 0x3cc359402189e6 0x78c0ef81f50077 0x97c43e87fb04a2)))) (q (q (q (w 0x20fc2ce85ef0fa2 0x8409285590fae 0x7c36f87ad0e36 0x1e6400f806f09e6) (w 0xc279871b0e3a 0x27a414083908043 0x18e30f80cc809b 0x111a052c3490c65)) (q (w 0x112c2e681690a8e 0x97c36c803510ca 0x1f243e8832703ce 0x13cc03787ad0dbe) (w 0x1c6c0408021003e 0x189c3d940218836 0x2662055c0210006 0x121401a82d50b9a))) (q (q (w 0x1c4453780bf83ce 0x33600f83270d6a 0x104438780ab0e32 0x1842a140ab8042) (w 0x77417388bb00ee 0x5a40ba886502b2 0x116c4d1867b041a 0xb042278657052a)) (q (w 0x65c31384111226 0x1f4400f825f00de 0x68c05584f70c4e 0x18601080030c4e) (w 0x1b7c3e48327017d 0x109203bc06f0f5a 0x2ae2088347045a 0x2ac05fc4f70345))))))) (q (q (q (q (q (q (w 0x1044001801f00ee 0x18a03bc0610042 0x1f9201ec59d007a 0x17c05880c50952) (w 0x7c03781e710a2 0x1dc03087950f32 0x22dc16740618042 0x187411789190eb2)) (q (w 0x18e208805f058e 0x8403080030ea2 0x68a030c6490043 0x8400180630ee2) (w 0x374034802180c2 0x22d42ba40218042 0x1a2420180f1098a 0x9ac030c4f30fa2))) (q (q (w 0x1de1ed80210102 0x8420789a70df9 0x356021801e8157 0x1eb43cc87c30fa2) (w 0x2ac04084f31526 0x8400180770bd6 0x29ec3cc407788a6 0x20413584f300c2)) (q (w 0x118404540618042 0xf52040c10307aa 0x2040528947071e 0x29607987fa8117) (w 0x22a055c59d0bde 0x103c27986fd136e 0x376168834a8117 0x8403b808b00c1)))) (q (q (q (w 0x269c35540618006 0xc03082890516 0x18603b8021081e 0x79c01e87ed03ad) (w 0x1e643e488b500de 0x7c36f87630e3a 0x8421584f300ef 0x186324845300c2)) (q (w 0xa8c2938a390291 0x17ec327856b0b62 0xc8c18f81df0132 0x22d403780091156) (w 0xd1c3e8825f003e 0x1c743d6842b0346 0x9ca045c7630f32 0x3c412e8a6b1082))) (q (q (w 0x19418940e98e3a 0x116c2f58735052a 0xc7424382d5096e 0x18540ae857308ee) (w 0x7740ef80990bf6 0x1bc07488ab0d12 0x1f4412f801f116a 0x1f0c3cc871d0f5a)) (q (w 0x1034045837d0ec6 0xc0108061098e 0xb440b0815481ef 0x4561c1839d07fe) (w 0xb5401b881300e1 0x1b1423b84010fea 0x4ec300820102ce 0x19ac1ed82a30a72))))) (q (q (q (q (w 0x45402a84050696 0x57406f831d0646 0x78c04c85fb0c2a 0x3a4455868903be) (w 0x97c00f88b500de 0x1b7c3d6842b0fa2 0xdf43b187c30e3a 0x18404580f71226)) (q (w 0x843cc84c70006 0x84263842b00ee 0x1c7c135899e80ab 0x1de38780550ce6) (w 0x29dc20280390bf5 0xdac05880c507b6 0xd1c4a388430db6 0x1dc3d987090786))) (q (q (w 0xe6387800300c2 0xd203bca6f003d 0x22e00f806f03ce 0x1d2c47683030971) (w 0x9d4286840507b6 0xc740ee859d0bde 0x1fcc004881f0fae 0x84135801f00de)) (q (w 0xc030834700aa 0x10f456e817a81d3 0x84074875d1312 0x22543a540e98072) (w 0x1af43eb82d50bde 0xe8400f806f024a 0xa5c36d80ed00aa 0xd1c07480b10732)))) (q (q (q (w 0x15ca07bc0610006 0x26540b382ef0932 0x209c2d483c90c2e 0x1bdc32e85650c46) (w 0x8e42c9859503be 0x94c488823d047e 0x10f400f81a50892 0x1d5c35f875d0cf2)) (q (w 0x1b6c1d080ed01ee 0x10ac07480b10bb6 0x129c01c80550042 0x3a60308003068e) (w 0x1884562814d0abd 0x238c3f940f78e6a 0x238420f80b10736 0xf6c2f583f307ea))) (q (q (w 0x45e1a3894701ee 0xdac1ed87af0ec9 0x3a400f8117146e 0x251c01c80550042) (w 0x3a60308003068e 0x7c51281b91139 0x1daa08dc67f01e2 0x238422380b102d2)) (q (w 0x28940d2845b054a 0x46c07b801f0bd6 0x251c07487930f36 0x1840018021068e) (w 0x3a602a80bf0072 0x22453583db0379 0x1e9402086851316 0x1bc00483270dae)))))) (q (q (q (q (q (w 0x6940f38910823f 0x1d744c4843d0ebe 0x29345424135823e 0x17c42b0884f0fe6) (w 0x2c40628a750bf6 0x3dc1ed85eb11c2 0x68c1a38947026a 0xc010801f09ee)) (q (w 0x3a401c805500c2 0x2c407686da80ab 0x79c196844310a2 0x1e5400f8a25034a) (w 0xe407480550f26 0x1a403080210006 0x9ac22e86748073 0x1ca40018061022e))) (q (q (w 0x843988705034a 0xe437489a10e46 0x36401c8737017e 0x18f2001c0390e6e) (w 0x163c41c884f0566 0x8612f859d0b3e 0xc6201cc0030e01 0x32421440558006)) (q (w 0x612034c6db00c3 0x52a06cc1e700de 0x1af2074c4d9158a 0x17ac14b874b05aa) (w 0x18434888e10732 0x1861a3842900d2 0x27ac1cd83db0ac5 0x1384069411785d2)))) (q (q (q (w 0x1a069c7890f32 0x289c10181e903d6 0x20fc2ce863d10fa 0x1f8c0bd85590fae) (w 0x1e07f825f0b6a 0x4fe3eb859d0c1d 0x34e01c80d30e39 0x1fec43e808d065d)) (q (w 0x20fc2ce863d04a6 0x3fc12f85590fae 0x34e06987628283 0x1da412f8a551545) (w 0xc02a80d3151e 0x5160018a8e81a7 0x11d20a4c9750ab1 0x1a2431983f305ce))) (q (q (w 0x52c0348aa28297 0x1b6c325836b0192 0x202c07683470e26 0x34c01c800301e2) (w 0x6d401d4069828a 0x94443e820302fe 0x1f5c41f859d0bde 0x48c096817b0ab2)) (q (w 0xee36f87ad04be 0xa5c3a582d501b5 0x23841cc86910bd6 0xec05886db123a) (w 0xee3cc8763068e 0x1e442e984e100c1 0x1a4405803b09ea 0x15401c8003028a))))) (q (q (q (q (w 0x6f4092403981a6 0x22451e82d88077 0xd1c00886d50a9e 0xc01c8a608023) (w 0x3a001c00300f2 0x90424d85df0922 0x177a007c0310bce 0x17b4496801d017a)) (q (w 0x8d410d8379012e 0xe544fc89450162 0x10d415d83b1091a 0x13ec0d1800f0452) (w 0x216c07a401d8006 0x63201cc68b04d6 0x2aaa02ac76500de 0x1c343a9878304be))) (q (q (w 0x289412f886480c3 0x154030828d0e1e 0x87c01c811d01da 0x89c1cd899109b6) (w 0x121c138801f13b6 0x24cc12085df03ba 0x5a401888f50bce 0x1164220829712c6)) (q (w 0x103c3d483450576 0xe5201cc003003a 0x10d41d8848d0462 0x103c4b187a90072) (w 0x1d0a00ec003003a 0x165c3ef8189093a 0x1420887590382 0x119431b403988b2)))) (q (q (q (w 0x1a6266823280c3 0xc4120802f0bbd 0x52018c003003a 0x272c07a401583da) (w 0x11ba03cc68b04d6 0x3b400688f700ba 0x7c0e18079023a 0x27c445184b503a2)) (q (w 0x146c1cd81a3002a 0xec41b883bb06ea 0xc7421a84e70cd2 0x116400e80390062) (w 0xd2006c42b0006 0x94200ac5850142 0x138415c401d92f6 0xc9c3e5871904be))) (q (q (w 0x97c010860e8063 0x1d7c38487650a16 0xc60a880310043 0x1e5412f8abb0c1d) (w 0x1c3c3aa877b0f36 0x101c04585fa80bb 0x1c3438f871907c2 0x102203cc7110d6a)) (q (w 0x1e143e5808989c2 0x1f5c371803c8117 0x7c0f3858b06c2 0x49a04bc42b0a02) (w 0x3ec132827b00da 0x1b6415b82ea817b 0x7c0f380a30652 0x16944338827080e)))))))) (q (q (q (q (q (q (q (w 0x1e2c12f860f0b3a 0x22c04b86c70efa 0x843a9407980f2 0x22e27d81a28043) (w 0x17401880790041 0x1c22010c00d0006 0x13b408940318aa2 0x167a03cc7cb003e)) (q (w 0x97c3078097812a 0xc403c83270eca 0xfec00f40d382a2 0x1ac1ac8269035a) (w 0x16142b0860d0c1e 0x17ec2f781670b4e 0x16b420385f90aee 0x1c2438c83e10002))) (q (q (w 0x10ac00185010e3e 0x1ec41d5834c8003 0x21c47b89b90cda 0x1ae07f80b1018a) (w 0x17c08380890f89 0xdf421584ff00d6 0x1ae0d5836080bf 0x1b8c02f810b0201)) (q (w 0x1e403587650f62 0x600185010002 0xad415f8977008d 0x48a023c5bf0332) (w 0xe0c036819305fa 0x11c2d6815d073e 0x1fbc20380df07ce 0x1f5c4338893104e)))) (q (q (q (w 0x16742d185a50b4e 0x1e2c3c2825f0c1e 0x1c34363877d0ea6 0x140402e80d30002) (w 0xc00680210856 0x3627c87148003 0x97c15c84e10e15 0x1892010c00d0702)) (q (w 0xd2023c92d060a 0x126c2fd84b903ba 0x11c1cd8491120e 0x1c4400f835314de) (w 0x142202ec31d0d6a 0x213c2ce8885033a 0x15643eb84370542 0x44202fca9f06da))) (q (q (w 0x247448d8399004a 0x2bc0328335023a 0xe6c1dc84911076 0x17c058858d06e6) (w 0x2a2407680fd01f2 0xb5c00f8a6f021a 0x1743b787170aae 0x1c5435a8711063a)) (q (w 0xcc38f83e10e12 0x4a019c0190b6e 0xca401a81250542 0x1c2435a871114de) (w 0x213c37a801f0ac2 0x17bc2f885a710ce 0x1c5401984070bf6 0x1b92009c71f07c2))))) (q (q (q (q (w 0x8ca019c92d060a 0x145c33081fb071a 0x124418089df0dca 0xd4c05381770066) (w 0x162c21984e28067 0x1f1400f8a9700aa 0xca02ac7bd0eca 0x1fda019c5b7063a)) (q (w 0xd040b081d90e06 0x23e41ee84370532 0x33c01984070652 0x16042e4859d0bde) (w 0x1bc2c5855d0fae 0x13f400c8055003e 0x1ef43b280ff0a02 0x159a02ac6e30f62))) (q (q (w 0x2554058839b12fe 0x17c44dd87e3120e 0x44c04a801f0ab2 0x68c1f0825f01fe) (w 0x84009805506fe 0x1e02009c0030002 0x4c000802189f2 0x126c231848280ab)) (q (w 0x30a02ec4b90976 0x1a8c40f886503f6 0xd4c122805d03ba 0x17e00f806f063a) (w 0x5443285cd0271 0x10d402e406b80de 0x17c035806d83ba 0x1d4c3be87810b6e)))) (q (q (q (w 0x7c386878b04be 0x31c2c6405f8032 0x1e606281fe80d7 0x1b1c11a80f30cbe) (w 0x99408c40878efa 0x23407d816d089a 0x1fb454f81251152 0x1fec40e859d0fae)) (q (w 0x2642fd80df010e 0x69445581e303be 0x1e041be801f00de 0x97c3a9877d0d8e) (w 0x17c3c1870d0f16 0x4c001800100aa 0xf2009c0010032 0x13e454d86cf03ce))) (q (q (w 0x140400f858b0fae 0xc000870b001a 0x6600080210026 0x219c2fd85610915) (w 0x79c0c240218bde 0x7c38c870914de 0xf202ac7150062 0x1f2c19381e7030a)) (q (w 0x1f5c08985810142 0x14042c5806f0aba 0x97c04b887c80bf 0x17c3af81e70eca) (w 0x40018055003e 0x7a00cc0190026 0x5443a9878501b2 0x400980190f02)))))) (q (q (q (q (q (w 0x1e6c036887c8027 0x13f42ce81a30b6e 0x23a400f835b0fae 0x43c8870f0006) (w 0x7a00cc0130eaa 0x1e6c003814106b6 0x11b400c879509f2 0x1e3400087910e1e)) (q (w 0x1e009877b0eaa 0xd6c0d281410415 0x1c3c3cd825f003e 0x1e4c3bd87550f1a) (w 0x4009800711d2 0xaec1da84268003 0x4e1708490800f 0x1c1ea83d7091a))) (q (q (w 0xe6c45c88428033 0x1c7c4e5840504d6 0x19cc1fe884280ab 0x1f5c2f7805507de) (w 0xf0c00c80ed024a 0x22c38f800308b2 0x15403185ca80ab 0x156001801f14de)) (q (w 0x241e8831d0af5 0x116436e838b00bf 0x1244277839480db 0x1b2043c5a10412) (w 0x11642078441000e 0x7c53787a900db 0x1540018709081e 0xbc2ab84568113)))) (q (q (q (w 0x2562658944811b 0xc7410685d50012 0x2204bc45906a2 0x251403084cb063a) (w 0x228c106860700c3 0x25c39a855711ea 0xbc00f8a6f011a 0xc22c80550112)) (q (w 0x22e423940558e12 0x1fbc20382d50736 0xd42e685fb062e 0x1ad4388801f03ce) (w 0x1c2438f80770e32 0x1de00080550062 0x79c18880350c51 0x1de03b808a806b))) (q (q (w 0x22638484110199 0x1c7c00f8a6f0069 0xc403b80890e2e 0x1c4435a80550e32) (w 0x61c22340318002 0xca43f782970736 0x3a01ac5cd0bf6 0x4942b08035063a)) (q (w 0x64076801f00de 0x1bc036403588b2 0x40458035003e 0xff451b40358006) (w 0x21a02ac4590032 0x774211842f0456 0x7c0d2806d8cca 0x103c3ae896302d2))))) (q (q (q (q (w 0x97c21f8a7d00aa 0x401a808b0eca 0x1a1201ac0310006 0x1de4c580558076) (w 0x226220838b13b5 0x2161ed85eb0109 0x2364c58a7f021d 0x156441f85170039)) (q (w 0x6ec07688b9024a 0x234040804d013a 0x97c22f846d010a 0x10ec270842b10de) (w 0x22dc4b283d6803b 0x744db815705ce 0x9ac26b401d8082 0x2161ed85eb13d6))) (q (q (w 0x12bc3d880150c51 0x28603781e70db2 0x112c00e8327003e 0x136c0be401d8006) (w 0x8ac3f9851f0fae 0xa944e884470162 0x11b41ed85eb076a 0x199c04689e9014f)) (q (w 0x18c400f816300de 0xc8c02087a50f96 0x2be1fe846d064e 0x27a40d882b1014d) (w 0x58c0378667011a 0x1f2c31882e7003e 0xff423680410f4a 0x16f40c940418006)))) (q (q (q (w 0xad417982df06ba 0xca418b87ef080e 0x55c2e685fb007e 0xfdc20e8349002a) (w 0x7c03781e70142 0x741fe80af0082 0xd401880030786 0x1da00ec00108da)) (q (w 0x1e9436b83db0bd6 0x262c53f80548083 0x27202ac7a50dae 0x2cc05a4077936e) (w 0x1540408076811b 0xc22f840f0082 0xd400e801f00de 0x282040c0010062))) (q (q (w 0x112c00f8081064e 0x1f5c05540818062 0x2340f181df0fe6 0x199c12f803f1156) (w 0x1e9453687cb00ee 0x1bc207842b0dae 0xca414b844080ef 0x28420e80150b9a)) (q (w 0x1bc03b832703ce 0x204207801f02c6 0xc40008003003a 0x221a00ec08b006a) (w 0x2b2a009c85d0026 0x17ac03bc527098a 0x1344c4408187b6 0xcac2e7404d81da))))))) (q (q (q (q (q (q (w 0x854293801f05d6 0x13140fb812f089a 0x48c12880450036 0x204026812504a6) (w 0x1d5c225845f091e 0x163c3eb837d0d7e 0x224c2cf884f0b3a 0x1d9412f860f0b46)) (q (w 0x111c115851e8037 0xed415289d109b6 0x1d941ed80810a4e 0x27a453e8076808b) (w 0xff4022801302ae 0x167c2c7884f0036 0x1d9412f860f0b3a 0x3543b2401b8ebe))) (q (q (w 0x1d7c3ab801b0eba 0xc01a801d0116 0x2200dc0310002 0x120c03783c5034e) (w 0x761a38993003e 0xd1c30d8135003d 0xfda01ac00300c6 0xd4562809d09c2)) (q (w 0x18c1a38947003a 0xd0c0c140358006 0x5d430489a3052a 0xb9c2cb833902ae) (w 0xb04376853b05c2 0x2642022c4110c8e 0x184265836f0496 0x17c39a8943052a)))) (q (q (q (w 0x116400f806f012e 0x18436e404d808a 0x7c037804d0986 0x214020404d808a) (w 0x17e08184608083 0x20c03f803700e2 0x45402c86670276 0x17ec0ae831d0646)) (q (w 0x78c0ef80650132 0x15412f88ab03ba 0x1b5c3d287cb14da 0x156177801f00de) (w 0x107400a85fb02b9 0x16619381e70142 0x10439a829500aa 0x1140d1801f00de))) (q (q (w 0x6c01a8003009a 0x1012020c0010062 0x17ec0ae80df022a 0x22ac0f181df0132) (w 0x1e943e58a6d04be 0x287a02ac06f0dae 0x1bc02a8327015a 0x2e4420857c80ab)) (q (w 0x18542ce82db04ea 0x77c0b380990d6e 0xa8c455860103c6 0x1f2c53682eb04be) (w 0x1bc36b87a50f7e 0x1bc02c805507b6 0x13402082b1003e 0x68c2158003008a))))) (q (q (q (q (w 0x4018801b006a 0xdac4a38a36806b 0x7742e84041868e 0xa5420685a10d6e) (w 0x1b7202ac25f12fa 0xa2426188ed012a 0x29f439a804100aa 0x7c21f81a507b6)) (q (w 0x106022875d0eca 0x81c0b3804905b9 0x4dc0db86010b82 0x180c1f583e70546) (w 0x224c4138a850a4a 0x16942c7860d109e 0x183c2ce859f0b46 0x1d7c3b2825f14b2))) (q (q (w 0xd43ae87570082 0x10ac018801b008a 0x41e180030a02 0x1a04446803a8037) (w 0x243a018c79d0d9e 0xfbc3404035867a 0xed429640318062 0xf5c181827e8077)) (q (w 0x88c07682950bd6 0x97c01888ab03ba 0x13e453887bd034a 0xec01a8295089e) (w 0xc00f806f082a 0xd6000801b001a 0xee3ce80dd0f79 0xd600d80350dfd)))) (q (q (q (w 0x27ac07d82f305bd 0x49440a89990b86 0x1fb443380a30bf6 0x79c01e80150fae) (w 0x1e74367801f00de 0xc28084f91536 0x6c01a800d0786 0x3600d870b0002)) (q (w 0x239406480cb0449 0x561a386db059e 0x121c023833110c1 0xd620285230736) (w 0x1b3418185130965 0xf6c3a580e911da 0x1f5c42785ef006a 0x5407681250ab2))) (q (q (w 0x1b4c26c84db0e3e 0xc742ab805d0826 0x19841fb80090e32 0x1c541af834700d6) (w 0xa5c347403580de 0x2c406480cb06da 0xf6436d88e505aa 0x2abc019403d868e)) (q (w 0x2a5a019c31d00ba 0x7cc128825504be 0xd1c019841309b2 0x1d2c16a8a208067) (w 0xaf41cc83f5052e 0x40c04e81bb0083 0x17242ce8033023e 0x15642ae87d7107e)))))) (q (q (q (q (q (w 0x2401e80ed024a 0xd1c03585b707ee 0x17fa019c03500de 0x11e25d835303de) (w 0x13f41f985eb08c6 0x156c01d4049863a 0x17bc0cf817f04a2 0x4a4096881f107e)) (q (w 0x4941c385590fae 0xf5416a80ed0d7a 0x1e74330804907a2 0x1bc1c2831f0d9e) (w 0x12ea024c25f09fa 0x17ac23189670f3e 0x11e4376405587b6 0xa542318967008e))) (q (q (w 0x11e02a83d705c2 0x99414f80bb0711 0x2642ec85fb0076 0x22ac0f181df022a) (w 0x3b402387b5034a 0xc7c18e86cf0f3a 0x13f403783850646 0x78c2ad404784be)) (q (w 0x9dc13a803b033e 0x16742f7825104a6 0x4942ac87d7107e 0x12419a8343008e) (w 0x2614540825f0062 0x1e743678327063e 0xd403784fd070a 0xc00f80330346)))) (q (q (q (w 0xc6000800d0036 0x187436080110825 0x1ac36d80150192 0x77402e875c8067) (w 0x16741298277034a 0x1c242ac87d7107e 0xb84396876c806b 0xfd4032874b00fa)) (q (w 0xe640148691004a 0x4940588067123a 0x3b421a80350246 0x7c3b2825f0066) (w 0xd1c33085b70e12 0x15642a78450804b 0x3241ed81270d82 0x262436d836b0162))) (q (q (w 0x4fc092402981da 0x1d9412f875f0052 0x153c3ae40298e12 0x32400f86c10086) (w 0x1d5c07689890db6 0xce3b2806b0e12 0x1354016851500d1 0x7cc48e83950c3a)) (q (w 0x163c09182510162 0x289c4dd859d0a7a 0x97c0148033003e 0x1ac012875f0eca) (w 0xd7c3848003068e 0x6c00680310eb6 0x282c0cd400d8002 0x105c00785d70962))))) (q (q (q (q (w 0x1b2c02d82e7116e 0x116400c83fd0026 0x2c4043400f800e 0x5a40ee876b085e) (w 0x103c0d289631156 0x7c512800f0f26 0xc000879b04be 0x1e4a007c00d0e1e)) (q (w 0x2c4076867f0636 0x1fcc0928a6b102a 0x1fb400f8a2503ce 0x97c307859d0fae) (w 0xc00787950f36 0x343aa870f0002 0x3e00688e90116 0x14cc21a85eb0e69))) (q (q (w 0x69445581dd11ea 0x7c12f811b144a 0x6e02287930f36 0x6dc0df82071551) (w 0x961b183250642 0x14940128311003d 0x163c42788931186 0x183c2ce859f0b46)) (q (w 0x1e543cd833b04be 0x140402287930036 0x1d543c6870f0786 0x77402e87928037) (w 0x1674129887d034a 0x15643eb8435107e 0x16dc01e80ed024a 0x97c512875500d6)))) (q (q (q (w 0x3c00d801f0f36 0x3438780030002 0x3c00d879106be 0x9600680030002) (w 0x289401e82f9144d 0x1ac3cd825f003e 0x1e5400d87550e1e 0x6c3c8802506be)) (q (w 0x4001800d001e 0xbd4566814c8003 0xa0c1ca892f06ee 0x117c14a400d867a) (w 0x254a006c00d0caa 0x54c143400f89ce 0x2c110401b836e 0x1c140008692804b))) (q (q (w 0x167432281fc8053 0xb62ca858f104e 0x32018c2870365 0xf04014400d8922) (w 0xd627d80248067 0x258a01dc3e1087d 0x1b2a023c14d028e 0x4f40134017802e)) (q (w 0x1441448391050a 0x1204006841700ae 0xb9c077812108fa 0x12c33a400d82ae) (w 0xe6c47c80ed01e2 0x1cbc1a4800d1172 0x1c9c00484f9066e 0x268400187390812))))))))) (q (q (q (q (q (q (w 0x1a5439187290a96 0x17f2006c01f0066 0xfbc009866f13d2 0x209c1fe89eb07b6) (w 0x1a942d2869d0896 0x1a6c43e83610db2 0x38435686af09f2 0x1aa434f832703ce)) (q (w 0xcc00680010d32 0xd1c1fb400d803e 0x1ce42048727004f 0x152c4d083850346) (w 0x1ccc34a87230e52 0x126006801f0e0a 0x169434e8827022d 0x1abc23d887d06c2))) (q (q (w 0x1a7c154832703ce 0x434986990d52 0x3600f800d0092 0x1c8c12483af0e4d) (w 0x137c13081488093 0x12e13d8539024e 0xe6c187802101bd 0x8e01185e08043)) (q (w 0x196401f804b0041 0x217407788b9002e 0x7940f080230736 0x12439c84890ffa) (w 0xe1427c83370e5e 0x152c00186e91342 0x1a5439187290e62 0xa435c872b0e66)))) (q (q (q (w 0x10c3574017801a 0x1a7c353801f0043 0x5c00086a10d52 0x68a00bc00d0052) (w 0x26841c28049004e 0x1c8c39487310a96 0x5c00680010e66 0x843534017803e)) (q (w 0x1a8434a86a90d3e 0x3400f80170d26 0x5e0018a00801b 0x8638280b70d29) (w 0x268439381430e61 0x2152011c7050d2a 0xc00680278016 0x3405480248053))) (q (q (w 0x10e01a800c807f 0x1b8431681af009d 0x144b98647038e 0x1609580450822) (w 0x5a4223844b0125 0x18342c2861f03aa 0x6941f88a030c2a 0x11600683c115b2)) (q (w 0x2224160805f02c9 0x1143178109081a 0x23c501800b055a 0x3456c83f10782) (w 0x18a429f82548093 0x77414284ab01da 0x112c1d4807b05e2 0x2c095894312a2))))) (q (q (q (q (w 0xdc04780650782 0x92c060823303e6 0x112025c1750262 0x1a42b9851b0872) (w 0x4c412583c1081a 0xfc40c08ad90912 0x144c0714045801a 0x3ac02289430096)) (q (w 0x1240ba80c1006e 0x1456c81a50912 0xef4007829500ca 0x92c00f804307e2) (w 0x4ac098808f0782 0xa40c0803f0016 0xc5024005801a 0xd3c1a380f68017))) (q (q (w 0x97c42a85b907b6 0x1a5434986ad0d5e 0x2c15480030d3e 0x2fa005c003002e) (w 0x91c068802b0832 0xdc07289ed135e 0x5c06b800b0182 0x3600186ad000a)) (q (w 0x5d43bb82c500e9 0x215400588b9128e 0xc006800b802e 0x3409d800a801b) (w 0x1b6c0bc400b8006 0x14e4186400d81da 0x9d42868239080a 0x78c413859d122a)))) (q (q (q (w 0x24442ca858f03be 0x69434f800d04a6 0x13cc42a809b018a 0x1a64350868d0d5a) (w 0x1a4c34a866f04ba 0xf6c0b5400d8006 0x94c076817906d6 0x163c413809b034a)) (q (w 0x16742d284f310aa 0x5c00684210c76 0x2c337825d003e 0xc34a86930d5a) (w 0x7fa001c003004e 0x1e40d1400b8496 0x4397824b09fa 0x102006c003000a))) (q (q (w 0xd1c08186bb0bc6 0x22740088730801f 0x17240078675020a 0x4942ac855d107e) (w 0x1c8c382803d01da 0x1ce403585b71342 0x4002872f09f2 0xc2007c003003e)) (q (w 0x65418f8323074e 0x20fc42785ef080a 0x1f5c13e83e10812 0x8412487270ab2) (w 0x129c27c8739001e 0x1cac3828501000a 0x19644d087290e46 0x7c000872f001a)))))) (q (q (q (q (q (w 0x4397835f0006 0x194c4ff800a801b 0x253c1fa86908017 0x17f406482bd0db6) (w 0xc2db80050022 0x292007c34700d6 0x209c2ce81df03c6 0x3b42ca858f0df2)) (q (w 0x6940f98015049e 0x3c20986a70c3a 0x2c34c86a10d1a 0x1abc12f806b003e) (w 0x14352869f09f2 0x3434a86930006 0xe9c18f801a801f 0x27c495829b0756))) (q (q (w 0x6da008c25f00a6 0x4cc1d583a70926 0x97c0ef885b0a32 0x774243827e802b) (w 0x169c427887d0a52 0x5407985fb0be2 0x11b4008823b046e 0x97c350868d094e)) (q (w 0xa6c1d384e48023 0x15f200bc25f00a6 0x5c11d8237002a 0x6941b3862b0122) (w 0xb400886a70522 0x97c007869d08ce 0x1a7c27c85b70d5e 0x1a5435086930a02)))) (q (q (q (w 0x7c00586a50d32 0x11ec0028003001a 0x105c044400b801a 0x4c00c8009008e) (w 0x179c18e84090e4e 0x1c8c22c812107fa 0x1419b80070e72 0x2f406f80e68013)) (q (w 0x160c29e8827024a 0x98c4b1816903b6 0x58c32c8009081e 0x1ca44d08739066e) (w 0x116435c872b0e46 0x2c00f8033000a 0x8a004c0010006 0x3621580050072))) (q (q (w 0x1ca4006801d0099 0x2400f80010e46 0x60058003000a 0xff400989e9008d) (w 0x5a4036400988b2 0x1a9c20781a512c6 0x19ba006c6af04be 0x10fc1f7834f0012)) (q (w 0x3400386af0d3e 0x2c002801f0d36 0x434a86930006 0x1cd401d869c800f) (w 0x10d434f866906e2 0xbc35789ed11ea 0x1a4c34a80070552 0xc002800b0002))))) (q (w 0x177a003c0350003 0x2a4017807301ae 0x94003808f0262 0x1400180010256) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h59 h72 h79 h91 h95 h97 h103 h112 h126
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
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
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1288,Z2453,Z3773⟩,⟨(R u72 Z404 72),(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨Z651,(R u98 Z1936 98),Z3071,(R Z4032 u87 87)⟩,⟨(R u18 Z982 18),(R u59 Z2178 59),Z3540,Z4127⟩⟩,⟨⟨(R u1 Z102 1),Z1337,(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨(R u65 Z450 65),Z1765,Z2795,(R Z3973 u79 79)⟩,⟨Z726,Z2014,(R (R Z3122 u123 123) u128 128),(R Z4065 u96 96)⟩,⟨Z1032,Z2229,Z3616,Z4143⟩⟩,⟨⟨(R u1 Z195 1),(R Z1418 u27 27),(R (R Z2641 u119 119) u123 123),Z3866⟩,⟨(R u91 Z546 91),Z1824,(R u59 Z2914 59),(R Z3994 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2094,Z3341,(R Z4085 u112 112)⟩,⟨(R u18 Z1094 18),(R Z2275 u112 112),Z3665,Z4159⟩⟩,⟨⟨(R u72 Z275 72),Z1507,Z2682,(R Z3931 u112 112)⟩,⟨Z610,Z1886,Z2977,Z4014⟩,⟨(R u82 Z910 82),(R u34 Z2132 34),Z3467,(R Z4111 u103 103)⟩,⟨Z1186,Z2332,Z3733,Z1186⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1299 18),(R (R Z2460 u47 47) u64 64),Z3799⟩,⟨(R u1 Z411 1),(R u98 Z1735 98),Z2755,Z3959⟩,⟨(R (R Z668 u79 79) u93 93),(R u98 Z1943 98),(R u59 Z3079 59),(R (R Z4053 u93 93) u103 103)⟩,⟨(R u82 Z998 82),(R Z2192 u47 47),Z3560,Z4131⟩⟩,⟨⟨(R u65 Z126 65),(R u95 (R u91 Z1373 91) 95),(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨Z486,Z1782,(R (R Z2880 u55 55) u64 64),(R Z3977 u79 79)⟩,⟨(R (R Z750 u31 31) u47 47),Z2025,(R (R Z3201 u61 61) u64 64),(R (R Z4070 u96 96) u112 112)⟩,⟨Z1044,Z2240,Z3620,Z4147⟩⟩,⟨⟨(R u1 Z211 1),(R u91 Z1429 91),(R (R Z2646 u119 119) u123 123),Z3875⟩,⟨(R u91 Z558 91),(R u98 Z1829 98),(R u59 Z2928 59),Z3998⟩,⟨(R u82 (R u65 Z862 65) 82),Z2103,Z3424,Z4095⟩,⟨(R u82 Z1113 82),(R (R Z2299 u47 47) u61 61),Z3684,Z4163⟩⟩,⟨⟨Z314,Z1515,Z2697,Z3937⟩,⟨Z614,(R (R Z1900 u97 97) u103 103),Z2995,(R (R Z4019 u87 87) u96 96)⟩,⟨Z917,(R u98 Z2145 98),Z3493,(R Z4115 u112 112)⟩,⟨Z1197,Z2342,Z3741,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1306 18),Z2525,Z3806⟩,⟨(R u1 Z423 1),(R u98 Z1740 98),Z2768,(R (R Z3963 u79 79) u87 87)⟩,⟨Z711,(R u98 Z1950 98),(R Z3097 u64 64),(R Z4057 u93 93)⟩,⟨(R u82 Z1008 82),Z2211,Z3591,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R u95 (R u91 Z1384 91) 95),(R u59 Z2603 59),Z3850⟩,⟨Z512,Z1799,Z2901,(R Z3981 u87 87)⟩,⟨Z783,(R u72 Z2056 72),Z3321,(R Z4074 u96 96)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2252,Z3637,(R Z4151 u126 126)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1470 u31 31) u61 61),Z2665,Z3881⟩,⟨Z587,(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),Z4006⟩,⟨(R u18 Z891 18),(R Z2112 u97 97),Z3439,(R Z4103 u103 103)⟩,⟨(R u82 Z1121 82),(R (R Z2323 u111 111) u125 125),Z3697,(R Z4167 u126 126)⟩⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z1617,(R (R Z2721 u55 55) u61 61),(R Z3943 u87 87)⟩,⟨Z621,(R u34 Z1906 34),(R Z3017 u126 126),(R Z4024 u87 87)⟩,⟨(R u91 Z952 91),(R u98 Z2154 98),Z3500,Z4119⟩,⟨(R (R Z1230 u87 87) u96 96),Z2351,Z3759,(R (R Z1230 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1328 82),Z2541,Z3816⟩,⟨(R u65 Z443 65),Z1752,Z2779,(R (R Z3969 u79 79) u103 103)⟩,⟨Z720,(R (R Z1983 u47 47) u55 55),(R (R Z3118 u123 123) u128 128),(R Z4061 u93 93)⟩,⟨(R u82 Z1012 82),(R (R Z2222 u111 111) u123 123),Z3602,(R Z4139 u112 112)⟩⟩,⟨⟨(R u72 Z184 72),Z1407,Z2623,Z3856⟩,⟨Z525,(R u34 Z1803 34),(R (R Z2909 u119 119) u128 128),(R Z3987 u96 96)⟩,⟨Z796,Z2083,Z3328,(R (R Z4078 u96 96) u126 126)⟩,⟨(R u18 Z1083 18),Z2259,Z3651,Z4155⟩⟩,⟨⟨(R u65 Z233 65),Z1501,Z2678,(R Z3925 u96 96)⟩,⟨Z593,Z1867,(R (R Z2964 u123 123) u125 125),Z4010⟩,⟨(R u82 Z903 82),(R u34 Z2119 34),Z3462,(R Z4107 u103 103)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3724,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u72 Z400 72),(R (R Z1631 u31 31) u64 64),Z2732,(R Z3949 u103 103)⟩,⟨Z631,(R u34 Z1918 34),(R u63 (R u59 Z3029 59) 63),(R Z4028 u87 87)⟩,⟨(R u18 Z971 18),(R u98 Z2163 98),Z3521,(R Z4123 u126 126)⟩,⟨(R Z1259 u27 27),(R (R Z2378 u112 112) u126 126),Z3763,(R Z1259 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1290 18),(R (R Z2456 u47 47) u64 64),Z3774⟩,⟨(R u72 Z405 72),(R u34 Z1719 34),(R Z2751 u125 125),Z3956⟩,⟨Z653,(R u98 Z1937 98),(R u59 Z3073 59),(R (R Z4033 u87 87) u126 126)⟩,⟨(R u18 Z983 18),(R u59 Z2180 59),Z3542,Z4128⟩⟩,⟨⟨(R u1 Z103 1),(R u95 (R u91 Z1368 91) 95),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨(R u65 Z452 65),Z1770,(R Z2804 u126 126),(R Z3974 u79 79)⟩,⟨(R (R Z747 u31 31) u47 47),Z2016,(R (R Z3198 u61 61) u64 64),(R (R Z4067 u96 96) u103 103)⟩,⟨Z1037,Z2230,Z3617,Z4144⟩⟩,⟨⟨(R u1 Z205 1),(R u91 Z1423 91),(R (R Z2642 u119 119) u123 123),Z3868⟩,⟨Z547,(R u98 Z1826 98),(R u59 Z2915 59),Z3995⟩,⟨(R u18 (R u1 Z838 1) 18),Z2096,Z3351,Z4088⟩,⟨(R u82 Z1103 82),Z2276,Z3670,Z4160⟩⟩,⟨⟨(R u72 Z287 72),Z1509,Z2690,Z3933⟩,⟨Z611,Z1887,Z2978,(R Z4015 u126 126)⟩,⟨(R u82 Z912 82),(R u34 Z2134 34),Z3488,(R Z4112 u103 103)⟩,⟨Z1187,Z2333,Z3735,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u18 Z1302 18),(R Z2461 u64 64),Z3800⟩,⟨(R u1 Z417 1),(R u98 Z1736 98),Z2761,(R Z3960 u126 126)⟩,⟨(R (R Z670 u79 79) u93 93),(R u98 Z1944 98),(R u59 Z3080 59),(R Z4054 u93 93)⟩,⟨(R u82 Z999 82),Z2198,Z3561,(R Z4132 u126 126)⟩⟩,⟨⟨(R u65 Z127 65),(R u91 Z1375 91),Z2594,Z3847⟩,⟨Z497,Z1792,(R (R Z2881 u55 55) u64 64),(R Z3978 u79 79)⟩,⟨Z777,Z2028,Z3317,(R Z4071 u96 96)⟩,⟨Z1046,Z2241,Z3632,Z4148⟩⟩,⟨⟨(R u1 Z212 1),(R u91 Z1430 91),Z2647,Z3877⟩,⟨(R Z560 u79 79),(R u98 Z1836 98),Z2946,(R Z4000 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2106,Z3427,Z4097⟩,⟨(R u82 Z1115 82),(R (R Z2300 u47 47) u61 61),Z3686,(R Z4164 u126 126)⟩⟩,⟨⟨Z315,Z1516,Z2699,Z3938⟩,⟨Z616,(R (R Z1901 u97 97) u103 103),Z3001,(R Z4020 u87 87)⟩,⟨Z924,(R u98 Z2148 98),Z3495,Z4116⟩,⟨Z1200,Z2343,Z3745,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1319 82),(R Z2537 u97 97),Z3808⟩,⟨(R u1 Z424 1),(R u98 Z1742 98),Z2773,(R (R Z3965 u79 79) u93 93)⟩,⟨Z715,Z1955,Z3111,(R Z4058 u93 93)⟩,⟨(R u82 Z1009 82),(R (R Z2217 u111 111) u123 123),Z3594,(R Z4136 u112 112)⟩⟩,⟨⟨Z150,(R (R u91 Z1391 91) u123 123),(R u59 Z2608 59),Z3852⟩,⟨Z513,(R u34 Z1800 34),(R (R Z2906 u119 119) u128 128),(R Z3982 u87 87)⟩,⟨Z784,(R (R Z2058 u103 103) u112 112),Z3323,(R Z4075 u96 96)⟩,⟨Z1076,Z2253,Z3639,(R Z4152 u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1471 u31 31) u61 61),Z2666,(R Z3919 u79 79)⟩,⟨Z588,Z1850,(R (R Z2960 u123 123) u125 125),Z4007⟩,⟨(R u18 Z894 18),(R Z2114 u97 97),Z3452,(R Z4104 u103 103)⟩,⟨Z1132,(R Z2324 u111 111),Z3703,Z1132⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z1628 u31 31) u64 64),(R (R Z2722 u55 55) u61 61),(R Z3945 u93 93)⟩,⟨Z622,(R u34 Z1910 34),(R u63 (R u59 Z3019 59) 63),(R (R Z4025 u87 87) u112 112)⟩,⟨Z953,(R u98 Z2157 98),Z3505,Z4120⟩,⟨Z1235,Z2362,Z3760,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),Z3817⟩,⟨(R u65 Z446 65),Z1753,Z2782,(R Z3970 u79 79)⟩,⟨Z721,(R (R Z1984 u47 47) u55 55),(R (R Z3119 u123 123) u128 128),(R Z4062 u93 93)⟩,⟨Z1021,Z2223,Z3613,(R (R Z4140 u112 112) u126 126)⟩⟩,⟨⟨(R u72 Z185 72),Z1411,Z2624,Z3857⟩,⟨Z530,(R u34 Z1810 34),(R (R Z2910 u119 119) u128 128),(R Z3988 u96 96)⟩,⟨(R u72 Z814 72),Z2088,Z3335,(R Z4079 u103 103)⟩,⟨(R u18 Z1087 18),Z2265,Z3654,Z4156⟩⟩,⟨⟨(R u65 Z237 65),Z1502,Z2679,Z3926⟩,⟨Z598,Z1868,Z2965,Z4011⟩,⟨(R u82 Z906 82),(R u34 Z2125 34),Z3463,(R Z4108 u103 103)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2329,Z3725,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u72 Z401 72),(R u34 (R u1 Z1663 1) 34),Z2736,Z3950⟩,⟨Z632,(R u34 Z1922 34),(R u63 (R u59 Z3030 59) 63),(R Z4029 u87 87)⟩,⟨(R u18 Z972 18),Z2166,Z3525,(R Z4124 u112 112)⟩,⟨(R u91 Z1265 91),(R (R Z2379 u112 112) u126 126),Z3764,(R u91 Z1265 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1293 18),(R (R Z2458 u47 47) u64 64),Z3793⟩,⟨Z406,(R u34 Z1720 34),(R (R Z2752 u119 119) u125 125),Z3957⟩,⟨(R (R Z665 u79 79) u93 93),(R u98 Z1938 98),(R u59 Z3074 59),(R (R Z4050 u93 93) u96 96)⟩,⟨(R u18 Z985 18),(R u59 Z2186 59),Z3543,Z4129⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1370 91),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨Z455,Z1780,(R Z2805 u126 126),(R Z3975 u79 79)⟩,⟨(R (R Z748 u31 31) u47 47),Z2017,(R (R Z3199 u61 61) u64 64),(R Z4068 u96 96)⟩,⟨Z1038,Z2235,Z3618,Z4145⟩⟩,⟨⟨(R u1 Z206 1),(R u91 Z1424 91),(R Z2644 u123 123),Z3873⟩,⟨(R u91 Z548 91),(R u98 Z1827 98),(R u59 Z2916 59),Z3996⟩,⟨(R u18 (R u1 Z840 1) 18),Z2097,Z3417,Z4091⟩,⟨(R u82 Z1107 82),Z2294,Z3680,(R Z4161 u126 126)⟩⟩,⟨⟨(R u72 Z288 72),Z1510,Z2691,Z3934⟩,⟨Z612,Z1888,Z2989,(R Z4016 u126 126)⟩,⟨(R u82 Z914 82),(R u34 Z2135 34),Z3489,(R (R Z4113 u103 103) u126 126)⟩,⟨Z1189,Z2339,Z3738,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1303 18),Z2488,Z3801⟩,⟨(R u1 Z420 1),(R u98 Z1737 98),Z2762,(R Z3961 u79 79)⟩,⟨Z694,(R u98 Z1948 98),(R u59 Z3081 59),(R Z4055 u93 93)⟩,⟨(R u82 Z1000 82),Z2200,Z3582,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),(R u95 (R u91 Z1379 91) 95),(R u59 Z2596 59),Z3848⟩,⟨Z498,(R (R Z1794 u97 97) u103 103),(R (R Z2883 u55 55) u64 64),(R Z3979 u79 79)⟩,⟨Z780,(R Z2034 u8 8),Z3318,(R Z4072 u96 96)⟩,⟨Z1048,Z2242,Z3633,Z4149⟩⟩,⟨⟨(R u65 Z221 65),Z1455,Z2652,Z3878⟩,⟨Z565,(R u98 Z1837 98),Z2947,Z4003⟩,⟨(R u82 (R u65 Z866 65) 82),Z2109,Z3432,Z4099⟩,⟨(R u82 Z1119 82),(R (R Z2302 u47 47) u61 61),Z3688,Z4165⟩⟩,⟨⟨Z318,Z1525,Z2700,(R Z3939 u126 126)⟩,⟨Z618,(R (R Z1904 u97 97) u103 103),Z3007,(R (R Z4022 u87 87) u103 103)⟩,⟨Z936,(R u98 Z2151 98),Z3496,Z4117⟩,⟨(R u72 Z1224 72),Z2344,Z3756,(R u72 Z1224 72)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1323 82),(R Z2538 u97 97),Z3809⟩,⟨(R u1 Z426 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2776,(R (R Z3966 u79 79) u96 96)⟩,⟨Z718,(R (R Z1979 u47 47) u55 55),Z3113,(R Z4059 u93 93)⟩,⟨(R u82 Z1010 82),(R (R Z2219 u111 111) u123 123),Z3595,(R Z4137 u112 112)⟩⟩,⟨⟨(R (R Z164 u2 2) u8 8),Z1394,(R u59 Z2609 59),Z3854⟩,⟨Z517,(R u34 Z1801 34),(R (R Z2907 u119 119) u128 128),(R Z3985 u93 93)⟩,⟨Z787,Z2064,Z3325,(R Z4076 u96 96)⟩,⟨(R u18 Z1077 18),Z2257,Z3641,Z4153⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1473 u31 31) u61 61),Z2670,(R Z3922 u87 87)⟩,⟨Z590,Z1852,(R (R Z2961 u123 123) u125 125),Z4008⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2115 u97 97),Z3456,(R (R Z4105 u103 103) u112 112)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3704,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u72 Z395 72),(R (R Z1629 u31 31) u64 64),(R (R Z2724 u55 55) u61 61),(R Z3946 u96 96)⟩,⟨Z628,(R u34 Z1916 34),(R u63 (R u59 Z3023 59) 63),(R Z4026 u87 87)⟩,⟨(R u91 Z963 91),(R u98 Z2158 98),Z3517,Z4121⟩,⟨Z1242,Z2364,Z3761,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1332 82),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R u65 Z447 65),Z1763,Z2783,(R Z3971 u79 79)⟩,⟨Z722,Z2011,(R (R Z3120 u123 123) u128 128),(R Z4063 u93 93)⟩,⟨Z1023,Z2224,Z3614,Z4141⟩⟩,⟨⟨(R Z191 u66 66),Z1412,Z2630,Z3860⟩,⟨(R Z536 u27 27),(R u34 Z1811 34),(R Z2911 u128 128),Z3991⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z2091,Z3337,Z4081⟩,⟨(R u18 Z1088 18),Z2269,Z3661,(R Z4157 u126 126)⟩⟩,⟨⟨(R u65 Z238 65),Z1503,Z2680,(R Z3928 u103 103)⟩,⟨Z600,Z1874,Z2966,Z4012⟩,⟨(R u82 Z907 82),(R u34 Z2128 34),Z3464,(R Z4109 u103 103)⟩,⟨Z1182,Z2330,Z3726,Z1182⟩⟩,⟨⟨(R u72 Z402 72),(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z3951⟩,⟨Z633,(R u34 Z1924 34),(R u63 (R u59 Z3035 59) 63),(R Z4030 u87 87)⟩,⟨(R u18 Z974 18),Z2170,Z3536,Z4125⟩,⟨(R u91 Z1277 91),(R (R Z2381 u112 112) u126 126),Z3765,(R u91 Z1277 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u18 Z1297 18),(R (R Z2459 u47 47) u64 64),Z3794⟩,⟨(R u1 Z408 1),(R u34 (R Z1729 u2 2) 34),Z2753,Z3958⟩,⟨(R (R Z667 u79 79) u93 93),(R u98 Z1942 98),(R u59 Z3075 59),(R Z4051 u93 93)⟩,⟨(R u82 Z997 82),(R u59 Z2190 59),Z3553,Z4130⟩⟩,⟨⟨(R u65 Z125 65),(R u95 (R u91 Z1372 91) 95),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨(R Z484 u2 2),Z1781,Z2859,(R Z3976 u79 79)⟩,⟨(R (R Z749 u31 31) u47 47),Z2019,(R (R Z3200 u61 61) u64 64),(R Z4069 u96 96)⟩,⟨Z1043,Z2236,Z3619,Z4146⟩⟩,⟨⟨(R u1 Z207 1),(R u91 Z1428 91),(R (R Z2645 u119 119) u123 123),Z3874⟩,⟨(R u91 Z554 91),(R u98 Z1828 98),Z2922,Z3997⟩,⟨(R u82 (R u65 Z859 65) 82),Z2102,Z3422,Z4093⟩,⟨(R u82 Z1109 82),(R (R Z2297 u47 47) u61 61),Z3682,Z4162⟩⟩,⟨⟨Z300,Z1513,Z2696,Z3936⟩,⟨Z613,Z1898,Z2994,(R (R Z4018 u87 87) u93 93)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2137 34),Z3491,Z4114⟩,⟨Z1191,Z2341,Z3739,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1305 18),Z2512,Z3803⟩,⟨(R u1 Z421 1),(R u98 Z1739 98),Z2767,(R Z3962 u79 79)⟩,⟨Z695,(R u98 Z1949 98),Z3085,(R (R Z4056 u93 93) u112 112)⟩,⟨(R u82 Z1007 82),Z2205,Z3589,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1381 91),(R u59 Z2602 59),Z3849⟩,⟨(R Z509 u66 66),(R (R Z1795 u97 97) u103 103),(R (R Z2884 u55 55) u64 64),(R (R Z3980 u79 79) u126 126)⟩,⟨Z781,(R u72 Z2053 72),Z3319,(R Z4073 u96 96)⟩,⟨Z1059,Z2247,Z3635,Z4150⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1469 u31 31) u61 61),Z2664,Z3879⟩,⟨Z575,(R u98 Z1839 98),Z2948,Z4005⟩,⟨(R u18 Z887 18),(R Z2111 u97 97),Z3434,(R Z4101 u126 126)⟩,⟨(R u82 Z1120 82),Z2307,Z3690,(R Z4166 u126 126)⟩⟩,⟨⟨Z320,(R (R (R Z1548 u93 93) u96 96) u126 126),Z2710,(R Z3940 u79 79)⟩,⟨Z620,Z1905,(R Z3016 u126 126),(R Z4023 u87 87)⟩,⟨(R Z941 u27 27),(R u98 Z2152 98),Z3498,Z4118⟩,⟨(R u72 Z1227 72),Z2345,Z3758,(R u72 Z1227 72)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1325 82),(R Z2539 u97 97),Z3813⟩,⟨(R u65 Z437 65),Z1746,Z2778,(R Z3967 u79 79)⟩,⟨Z719,(R (R Z1982 u47 47) u55 55),Z3117,(R Z4060 u93 93)⟩,⟨(R u82 Z1011 82),(R (R Z2221 u111 111) u123 123),Z3596,(R Z4138 u112 112)⟩⟩,⟨⟨(R u72 Z172 72),Z1406,(R u59 Z2614 59),Z3855⟩,⟨Z519,(R u34 Z1802 34),(R Z2908 u119 119),(R Z3986 u93 93)⟩,⟨Z793,Z2070,Z3327,(R Z4077 u96 96)⟩,⟨(R u18 Z1081 18),Z2258,Z3644,Z4154⟩⟩,⟨⟨(R u65 Z232 65),Z1500,Z2671,(R Z3924 u93 93)⟩,⟨Z591,Z1866,(R Z2962 u123 123),Z4009⟩,⟨(R u82 Z902 82),Z2117,Z3460,(R Z4106 u103 103)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3706,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u72 Z399 72),(R (R Z1630 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),Z3947⟩,⟨Z630,(R u34 Z1917 34),(R u63 (R u59 Z3024 59) 63),(R Z4027 u87 87)⟩,⟨(R Z966 u87 87),(R u98 Z2160 98),Z3519,Z4122⟩,⟨Z1254,(R (R Z2376 u112 112) u126 126),Z3762,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1334 82),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R u65 Z449 65),Z1764,Z2789,(R (R Z3972 u79 79) u112 112)⟩,⟨Z723,Z2013,(R Z3121 u123 123),(R (R Z4064 u93 93) u126 126)⟩,⟨Z1025,Z2228,Z3615,Z4142⟩⟩,⟨⟨Z194,Z1413,Z2636,Z3861⟩,⟨Z542,(R u34 Z1813 34),Z2912,(R Z3993 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2093,Z3339,Z4083⟩,⟨(R u18 Z1089 18),(R Z2271 u112 112),Z3663,Z4158⟩⟩,⟨⟨(R u65 Z239 65),Z1504,Z2681,Z3930⟩,⟨Z606,Z1877,Z2972,Z4013⟩,⟨(R u82 Z909 82),(R u34 Z2131 34),Z3465,(R Z4110 u103 103)⟩,⟨Z1184,Z2331,Z3729,Z1184⟩⟩,⟨⟨(R u72 Z403 72),(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),(R Z3952 u112 112)⟩,⟨Z634,(R u98 Z1932 98),(R u59 (R Z3042 u27 27) 59),(R Z4031 u87 87)⟩,⟨(R u18 Z981 18),(R u59 Z2173 59),Z3538,Z4126⟩,⟨(R Z1286 u93 93),Z2446,Z3767,(R Z1286 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
