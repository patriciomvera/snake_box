import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2568089 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (lf 1859747) (lf 139100905906333) (lf 1080992019110232232)) (node (node (lf 95117487743115) (lf 100066027552796) (lf 95117487743115) (lf 95117487743115)) (lf 129204227498123) (lf 14564270217) (lf 134156727894194)) (node (node (lf 117108257235091) (lf 11677728814) (lf 117108257235091) (lf 117108257235091)) (lf 132503030800529) (lf 133605092909203) (lf 139104060407996)) (node (node (lf 10404224881745549475850) (lf 126458199326806) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 35737953542169) (lf 14094516378) (lf 3211577))) (node (node (node (lf 4764852231) (lf 3342711) (lf 4764852231) (lf 4764852231)) (lf 88859811120682653817520134) (lf 1441187618913386528) (lf 129758144315562)) (node (node (lf 25840603750411) (lf 11677319198) (lf 25840603750411) (lf 25840603750411)) (lf 12684992683) (lf 7315529805) (lf 136905641074869)) (node (node (lf 47832447049751) (lf 128655075131446) (lf 47832447049751) (lf 47832447049751)) (lf 133602945163411) (lf 14564368533) (lf 3178761)) (node (node (lf 103914386186381) (lf 16643981413) (lf 103914386186381) (lf 103914386186381)) (lf 106115288604825) (lf 1135028616360984732) (lf 3195205))) (node (node (node (lf 9740205152083657170950) (lf 95667175669776) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7046766631) (lf 14228750536) (lf 139104127639725)) (node (node (lf 114909770817679) (lf 11678277678) (lf 114909770817679) (lf 114909770817679)) (lf 11879702699) (lf 44535523139599) (lf 712759)) (node (node (lf 84626873552489231146975240) (lf 138550948364346) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12148170901) (lf 118761685827734) (lf 3490077)) (node (node (lf 1288046537603203086) (lf 138555109113976) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 12550824107) (lf 893029) (lf 3490127))) (node (node (node (lf 2885902347) (lf 100065759117336) (lf 2885902347) (lf 2885902347)) (lf 15637749897) (lf 7047028807) (lf 132506990739664)) (node (node (lf 3422740499) (lf 15436374118) (lf 3422740499) (lf 3422740499)) (lf 62126769446953) (lf 62128917192721) (lf 136905573990584)) (node (node (lf 119309428072601) (lf 15704342595) (lf 119309428072601) (lf 119309428072601)) (lf 11437233557518980268054) (lf 136903762043081) (lf 3309863)) (node (lf 53328528744465) (lf 68723839311901) (lf 1908841) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 1581243) (lf 59930565173323)) (node (node (lf 95118293082253) (lf 10469621788) (lf 95118293082253) (lf 95118293082253)) (lf 6862972516324592599178) (lf 58829174300683) (lf 2007157)) (node (node (lf 954862087250813074) (lf 131953073193006) (lf 954862087250813074) (lf 954862087250813074)) (lf 8855234388183685070992) (lf 6241853525) (lf 3187075)) (node (node (lf 10537361547) (lf 136353804124246) (lf 10537361547) (lf 10537361547)) (lf 66524816023577) (lf 68725987057741) (lf 3506491))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (lf 127004935774343) (lf 12953526449) (lf 68727060930667)) (node (node (lf 43433863667727) (lf 548894) (lf 43433863667727) (lf 43433863667727)) (lf 11879686285) (lf 7315496973) (lf 1117027414004367540)) (node (node (lf 100615582834823) (lf 138550679928886) (lf 100615582834823) (lf 100615582834823)) (lf 8929061900174174208146) (lf 9003002018649834406036) (lf 3195149)) (node (node (lf 121508719730829) (lf 133056342933606) (lf 121508719730829) (lf 121508719730829)) (lf 7084382990303170461848) (lf 1585320401323098144) (lf 3342661))) (node (node (node (lf 110511187370119) (lf 9664315408) (lf 110511187370119) (lf 110511187370119)) (lf 3825541129) (lf 56630687948871) (lf 132507057627309)) (node (node (lf 114910844559497) (lf 12483584058) (lf 114910844559497) (lf 114910844559497)) (lf 792729753094504590) (lf 1504245711217672206) (lf 8121131065)) (node (node (lf 84122774184073) (lf 12885688384) (lf 84122774184073) (lf 84122774184073)) (lf 16443187381) (lf 53332287348809) (lf 3440927)) (node (lf 35736342749213) (lf 846779546229620890) (lf 7047274535) (lf 3539287))) (node (node (node (lf 11476770955) (lf 10201186328) (lf 11476770955) (lf 11476770955)) (lf 58827026571307) (lf 5436416009) (lf 132506722107568)) (node (node (lf 12013707411) (lf 16241279011) (lf 12013707411) (lf 12013707411)) (lf 132503030849709) (lf 131955422757064) (lf 68726792364093)) (node (node (lf 7969822190145161576596) (lf 16912449603) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416639127) (lf 136903761928345) (lf 3326251)) (node (lf 106113677893785) (lf 106115557187741) (lf 108807456308923179341512744) (lf 3342691)))) (node (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (lf 1482925) (lf 1532079) (lf 1630362445917274154)) (node (node (lf 918828891648401546) (lf 126454307012636) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094009387) (lf 13758980235) (lf 139104933028083)) (node (node (lf 17044108140551) (lf 102266795671606) (lf 17044108140551) (lf 17044108140551)) (lf 63225878470707) (lf 6241820693) (lf 3293443)) (node (node (lf 837755303000948874) (lf 15704342624) (lf 837755303000948874) (lf 837755303000948874)) (lf 106115288719513) (lf 12839492372788570325020) (lf 3375425))) (node (node (node (lf 10134610055) (lf 3473789) (lf 10134610055) (lf 10134610055)) (lf 6715398561535624495238) (lf 614467) (lf 68727060930605)) (node (node (lf 95667176464518) (lf 827422) (lf 95667176464518) (lf 95667176464518)) (lf 15906218125) (lf 13758980237) (lf 991335)) (node (node (lf 118209782145159) (lf 117660227125306) (lf 118209782145159) (lf 118209782145159)) (lf 7852171315) (lf 5839052823) (lf 3162391)) (node (node (lf 8117414157133615939724) (lf 133056611369066) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 33539064422427) (lf 1859683) (lf 3162443))) (node (node (node (lf 900812294115631238) (lf 131951059927056) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416524455) (lf 118210990497927) (lf 1135039063399170220)) (node (node (lf 7674638247921714299016) (lf 639011) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 53331750412361) (lf 66527500640313)) (node (node (lf 119307817394327) (lf 131954281152576) (lf 119307817394327) (lf 119307817394327)) (lf 9002857885867424759956) (lf 66526963769429) (lf 3178789)) (node (lf 53328528793625) (lf 35738222026781) (lf 128108608643239) (lf 3244381))) (node (node (node (lf 13624270987) (lf 131951596797976) (lf 13624270987) (lf 13624270987)) (lf 58827026554891) (lf 14027399367) (lf 7852679219)) (node (node (lf 14161207443) (lf 16912449571) (lf 14161207443) (lf 14161207443)) (lf 106114751783057) (lf 1728595) (lf 1711436585126035516)) (node (node (lf 1269787) (lf 15435874382) (lf 1269787) (lf 1269787)) (lf 12282290327) (lf 14832787659) (lf 3457327)) (node (lf 105563922038928) (lf 139100906021037) (lf 132506789404841) (lf 3342697)))) (node (node (node (node (lf 2617319431) (lf 3211639) (lf 2617319431) (lf 2617319431)) (lf 56628003282983) (lf 35738222010417) (lf 130307900137643)) (node (node (lf 17043571204103) (lf 136349911810076) (lf 17043571204103) (lf 17043571204103)) (lf 7315267629) (lf 5436448843) (lf 139104664576181)) (node (node (lf 30238650327059) (lf 117659958689846) (lf 30238650327059) (lf 30238650327059)) (lf 102816485367955) (lf 16443416787) (lf 3482023)) (node (node (lf 85837127663781805736280084) (lf 16912449632) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297241) (lf 14832738461) (lf 3506497))) (node (node (node (lf 13355901063) (lf 83572547584016) (lf 13355901063) (lf 13355901063)) (lf 8486322024707295297670) (lf 11953940565911115726914) (lf 139104396091627)) (node (node (lf 82209907429036952849072140) (lf 16241279006) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1360113478899417126) (lf 15906611405) (lf 942167)) (node (node (lf 1253401) (lf 128655343566906) (lf 1253401) (lf 1253401)) (lf 4094074901) (lf 118211661586583) (lf 3522841)) (node (node (lf 17044242358287) (lf 136355548954736) (lf 17044242358287) (lf 17044242358287)) (lf 1414162721943142426) (lf 133056343859362) (lf 3342667))) (node (node (node (lf 1812045835) (lf 85772107743256) (lf 1812045835) (lf 1812045835)) (lf 11879653513) (lf 126457260597382) (lf 1657386792527724592)) (node (node (lf 1204243) (lf 786467) (lf 1204243) (lf 1204243)) (lf 62125695688721) (lf 62127843434513) (lf 136905641107641)) (node (node (lf 101715631349909) (lf 639043) (lf 101715631349909) (lf 101715631349909)) (lf 3825655831) (lf 66526963769369) (lf 3309861)) (node (lf 53328528777241) (lf 68723570860077) (lf 127558852821158) (lf 3440993))) (node (node (node (lf 7453250302387237781643) (lf 10469228572) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 90068884532266470469812234) (lf 14564335817) (lf 134706483716275)) (node (node (lf 7748434236364146507923) (lf 105564793733166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607917) (lf 16309199059) (lf 139104127525053)) (node (node (lf 32437539397651) (lf 16643981390) (lf 32437539397651) (lf 32437539397651)) (lf 35737953558569) (lf 120960373571738) (lf 3309875)) (node (lf 811043) (lf 106115557073053) (lf 136905372803273) (lf 3506539))))) (node (node (node (node (node (lf 548871) (lf 3285391) (lf 548871) (lf 548871)) (lf 434217) (lf 7084401006900703232156) (lf 1117020816129196200)) (node (node (lf 112709673787531) (lf 102265050841116) (lf 112709673787531) (lf 112709673787531)) (lf 129205167055019) (lf 15638012041) (lf 134156727763122)) (node (node (lf 99516339658901) (lf 11677769774) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607889) (lf 16309182611) (lf 1139544861982818492)) (node (node (lf 102814874558611) (lf 128657222615126) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023605) (lf 1810525) (lf 3359035))) (node (node (node (lf 2617434119) (lf 3424633) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 1441187618644951072) (lf 1062978719843958954)) (node (node (lf 43432789794827) (lf 12214255646) (lf 43432789794827) (lf 43432789794827)) (lf 11611234445) (lf 5436448781) (lf 139104664330421)) (node (node (lf 84023517546404981246148614) (lf 131953610063926) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 133603213598867) (lf 16443482325) (lf 3211529)) (node (node (lf 103914386137229) (lf 16912449637) (lf 103914386137229) (lf 103914386137229)) (lf 136902151184553) (lf 53332555800657) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 100065222246416) (lf 84122371432583) (lf 84122371432583)) (lf 3825606697) (lf 1630279) (lf 130307900154029)) (node (node (lf 114910844559503) (lf 12214255651) (lf 114910844559503) (lf 114910844559503)) (lf 11879702695) (lf 1504246261309063238) (lf 13798705061769037660214)) (node (node (lf 84628054252200188107210772) (lf 12885450816) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16443154611) (lf 118211594469526) (lf 3522845)) (node (lf 1318945) (lf 12550824091) (lf 958565) (lf 3539279))) (node (node (node (lf 5033385995) (lf 102264782405656) (lf 5033385995) (lf 5033385995)) (lf 8560118009301034123400) (lf 4899528713) (lf 132506990739632)) (node (node (lf 3422773267) (lf 15704809578) (lf 3422773267) (lf 3422773267)) (lf 62126769446929) (lf 101553901283135817486237712) (lf 1121530463204868280)) (node (node (lf 119309428007049) (lf 16107044931) (lf 119309428007049) (lf 119309428007049)) (lf 12416639155) (lf 119311441666201) (lf 3326247)) (node (lf 53330676293657) (lf 95509714816837451367415836) (lf 66528037642343) (lf 3162467)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (lf 1482915) (lf 1581239) (lf 59930564976683)) (node (node (lf 112710479126669) (lf 117658213859356) (lf 112710479126669) (lf 112710479126669)) (lf 8633913991695816810658) (lf 12175202411205714526218) (lf 68727329415221)) (node (node (lf 954862087519248530) (lf 133052584837166) (lf 954862087519248530) (lf 954862087519248530)) (lf 1466419) (lf 7852466261) (lf 3195139)) (node (node (lf 12550643867) (lf 138552827412566) (lf 12550643867) (lf 12550643867)) (lf 94300641405253634983526424) (lf 53332555702301) (lf 3522875))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 12953460897) (lf 62129722712141)) (node (node (lf 96216999387275) (lf 639006) (lf 96216999387275) (lf 96216999387275)) (lf 15906250925) (lf 14027432139) (lf 1135041812513849524)) (node (node (lf 118207768879239) (lf 105565599039546) (lf 118207768879239) (lf 118207768879239)) (lf 8929061901273685835922) (lf 1761367) (lf 3457297)) (node (node (lf 6936696433977169445004) (lf 136354877866086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9150418326558640242840) (lf 1585320401323032608) (lf 3162439))) (node (node (node (lf 92919001391241) (lf 117657408552976) (lf 92919001391241) (lf 92919001391241)) (lf 7046897705) (lf 47834057990151) (lf 139104127393965)) (node (node (lf 114910844690577) (lf 12885426211) (lf 114910844690577) (lf 114910844690577)) (lf 1450033) (lf 1712209) (lf 8121032793)) (node (node (lf 101715094462613) (lf 12885729344) (lf 101715094462613) (lf 101715094462613)) (lf 12685058197) (lf 66526963769431) (lf 3473695)) (node (lf 53328528793629) (lf 1548349) (lf 6913024039) (lf 3178841))) (node (node (node (lf 13624254603) (lf 117657945423896) (lf 13624254603) (lf 13624254603)) (lf 58827831877675) (lf 7047159881) (lf 1085497268139327664)) (node (node (lf 14161191059) (lf 16241680498) (lf 14161191059) (lf 14161191059)) (lf 106114751783081) (lf 114912656949392) (lf 1711436585663037532)) (node (node (lf 7969822186296669536392) (lf 14362001486) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107859607) (lf 1117012018962530504) (lf 3359023)) (node (lf 106113677893777) (lf 103916399665309) (lf 108807751456828358694338600) (lf 3178857)))) (node (node (node (node (lf 89070240874630) (lf 3277173) (lf 89070240874630) (lf 89070240874630)) (lf 98967590600866) (lf 1499311) (lf 1630361895557480490)) (node (node (lf 918828892453707914) (lf 128653330300956) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315234859) (lf 15772246155) (lf 136905641320661)) (node (node (lf 30238650343447) (lf 105565330604086) (lf 30238650343447) (lf 30238650343447)) (lf 63225878437907) (lf 7852433429) (lf 3326211)) (node (node (lf 1286173) (lf 16107044960) (lf 1286173) (lf 1286173)) (lf 136902151184567) (lf 16980353237) (lf 3408193))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (lf 8486322024707362447522) (lf 811075) (lf 110016382146554406048989228)) (node (node (lf 95667109314694) (lf 15435874334) (lf 95667109314694) (lf 95667109314694)) (lf 8707709976289488486540) (lf 14832771277) (lf 991319)) (node (node (lf 819738705199775878) (lf 12483035194) (lf 819738705199775878) (lf 819738705199775878)) (lf 4094107701) (lf 12617969311018801217558) (lf 3211543)) (node (node (lf 8117414155484147122316) (lf 136355146301546) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1414163272303001642) (lf 106994141352965631956762658) (lf 3195211))) (node (node (node (lf 900812294652502150) (lf 133050571571216) (lf 900812294652502150) (lf 900812294652502150)) (lf 11342766217) (lf 127007083520135) (lf 1974385)) (node (node (lf 7674638256168252850316) (lf 1335374) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695688745) (lf 62127843434569) (lf 13872496542763149099064)) (node (node (lf 101715094462601) (lf 133053792796736) (lf 101715094462601) (lf 101715094462601)) (lf 1499191) (lf 53332287332377) (lf 3195173)) (node (lf 35736342749201) (lf 68723839311931) (lf 128108608413863) (lf 3318163))) (node (node (node (lf 11476885643) (lf 133051108442136) (lf 11476885643) (lf 11476885643)) (lf 58827831861259) (lf 14564270279) (lf 7718330419)) (node (node (lf 12013756563) (lf 16912769148) (lf 12013756563) (lf 12013756563)) (lf 132504104607919) (lf 14430150867) (lf 139104664527069)) (node (node (lf 17044376608787) (lf 15704342606) (lf 17044376608787) (lf 17044376608787)) (lf 828762948696850582) (lf 14832787611) (lf 3506479)) (node (lf 319523) (lf 139100906021021) (lf 136904835915977) (lf 3359083)))) (node (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (lf 30239724199943) (lf 11806208974138999439392) (lf 129207851638955)) (node (node (lf 25840603766799) (lf 138548935098396) (lf 25840603766799) (lf 25840603766799)) (lf 7315365933) (lf 6241755211) (lf 134706483601589)) (node (node (lf 47830836371475) (lf 12214599734) (lf 47830836371475) (lf 47830836371475)) (lf 133603213615283) (lf 14295916693) (lf 3514795)) (node (node (lf 85837127663781805736280076) (lf 15435874405) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115288703129) (lf 16980353181) (lf 3522881))) (node (node (node (lf 13356032135) (lf 85771570872336) (lf 13356032135) (lf 13356032135)) (lf 1384489) (lf 1679561) (lf 132507057873101)) (node (node (lf 82209907429036952849072136) (lf 16643981342) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1360113478899417102) (lf 14832738445) (lf 942135)) (node (node (lf 31337759301653) (lf 131953878499386) (lf 31337759301653) (lf 31337759301653)) (lf 7852236853) (lf 118761685926086) (lf 3244315)) (node (node (lf 1288047087694594070) (lf 138554572243056) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 12685107379) (lf 133056612294818) (lf 3359055))) (node (node (node (lf 5033271307) (lf 10200793112) (lf 5033271307) (lf 5033271307)) (lf 15637815465) (lf 1646665) (lf 1657386792259289136)) (node (node (lf 1543675923) (lf 1335392) (lf 1543675923) (lf 1543675923)) (lf 35737416605713) (lf 62128917192781) (lf 136904835801273)) (node (node (lf 101715094446217) (lf 14362001475) (lf 101715094446217) (lf 101715094446217)) (lf 3691405351) (lf 103972048106303450790821912) (lf 3326245)) (node (lf 35736342732817) (lf 68723570860061) (lf 1044962122311188646) (lf 3473761))) (node (node (node (lf 1155085) (lf 10469269532) (lf 1155085) (lf 1155085)) (lf 129204361732267) (lf 15638077641) (lf 134706483585203)) (node (node (lf 1220629) (lf 11677491246) (lf 1220629) (lf 1220629)) (lf 132503030833297) (lf 14295916691) (lf 139104597410012)) (node (node (lf 32437539397643) (lf 16912449614) (lf 32437539397643) (lf 32437539397643)) (lf 35737953558553) (lf 14765670554) (lf 3359031)) (node (lf 1368227) (lf 139101174472877) (lf 136905372803241) (lf 3539307))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3375473) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10773348927599370633250) (lf 9298023808194401697964) (lf 1117024664621220008)) (node (node (lf 95118293049483) (lf 105563585773596) (lf 95118293049483) (lf 95118293049483)) (lf 129204361715851) (lf 8560262142083443769480) (lf 1099011914909499570)) (node (node (lf 117108525703317) (lf 126455514972206) (lf 117108525703317) (lf 117108525703317)) (lf 7084346957107568115856) (lf 1089988771796639890) (lf 1139544861982818492)) (node (node (lf 10537361555) (lf 131955757547606) (lf 10537361555) (lf 10537361555)) (lf 35737953443865) (lf 68725987057749) (lf 3391803))) (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 12953559225) (lf 129207784521898)) (node (node (lf 25840603750407) (lf 12482723870) (lf 25840603750407) (lf 25840603750407)) (lf 15906218155) (lf 7315628109) (lf 1135043461982863572)) (node (node (lf 100615582834835) (lf 133053121708086) (lf 100615582834835) (lf 100615582834835)) (lf 6863008549520194945170) (lf 14832803989) (lf 3326217)) (node (node (lf 121506572181645) (lf 128658296356966) (lf 121506572181645) (lf 121506572181645)) (lf 136902151184537) (lf 53332555735073) (lf 3260741))) (node (node (node (lf 92918464454791) (lf 102264245534736) (lf 92918464454791) (lf 92918464454791)) (lf 3288670217) (lf 47834058006599) (lf 139104396091597)) (node (node (lf 97316510998665) (lf 12215148598) (lf 97316510998665) (lf 97316510998665)) (lf 97318524477583) (lf 1504246261309063182) (lf 2039929)) (node (node (lf 84628054252200188107210760) (lf 12885540928) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12685090997) (lf 1777753) (lf 3359007)) (node (lf 18144022470681) (lf 12550758555) (lf 1892455) (lf 3211601))) (node (node (node (lf 9597722763) (lf 105563317338136) (lf 9597722763) (lf 9597722763)) (lf 1400875) (lf 5973352521) (lf 1085497268139327664)) (node (node (lf 10134659219) (lf 16107044899) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 132505178579089) (lf 136904768684216)) (node (node (lf 6789122479188201341064) (lf 16241279043) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107957911) (lf 136903762043033) (lf 3162411)) (node (lf 53330676293649) (lf 95509714830349899516968988) (lf 66528037642313) (lf 3195235)))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (lf 1417385) (lf 1581231) (lf 1630362445917470794)) (node (node (lf 112711552868493) (lf 10469769244) (lf 112711552868493) (lf 112711552868493)) (lf 1417261) (lf 12175328511995280900106) (lf 68727597867061)) (node (node (lf 1237015) (lf 136351119769646) (lf 1237015) (lf 1237015)) (lf 32439284441139) (lf 5973385237) (lf 3227907)) (node (node (lf 12550627475) (lf 827488) (lf 12550627475) (lf 12550627475)) (lf 101717107974297) (lf 68725987057693) (lf 3277117))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 869298094524989600) (lf 62129722712109)) (node (node (lf 96216999387271) (lf 14362001438) (lf 96216999387271) (lf 96216999387271)) (lf 12684992653) (lf 14832738507) (lf 1135043461982617780)) (node (node (lf 118209782161559) (lf 12482797626) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 5973401671) (lf 3490065)) (node (node (lf 8117288054694580748428) (lf 138553901154406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1531963) (lf 1585320401054597152) (lf 3211591))) (node (node (node (lf 110511187435657) (lf 9664462864) (lf 110511187435657) (lf 110511187435657)) (lf 7046766601) (lf 98531217821732469624815622) (lf 1080994218401956012)) (node (node (lf 6493974569610265067656) (lf 12886237248) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622125) (lf 53331750412365) (lf 8121032761)) (node (node (lf 119307280507029) (lf 126456722931776) (lf 119307280507029) (lf 119307280507029)) (lf 16443220149) (lf 53332287348761) (lf 3490079)) (node (lf 18144022437905) (lf 35738222026805) (lf 6912794663) (lf 3211609))) (node (node (node (lf 10403045515) (lf 10201333784) (lf 10403045515) (lf 10403045515)) (lf 32438747488267) (lf 5973286921) (lf 1990771)) (node (node (lf 10403111059) (lf 16643981347) (lf 10403111059) (lf 10403111059)) (lf 97318524493969) (lf 131955422757008) (lf 1711436585663037500)) (node (node (lf 7969822190145161576584) (lf 786510) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12282388631) (lf 977398781112287384) (lf 3408175)) (node (lf 106113677861009) (lf 139100906021045) (lf 136905372803303) (lf 3211625)))) (node (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 105565600006318) (lf 130307900334283)) (node (node (lf 1171471) (lf 131951865233436) (lf 1171471) (lf 1171471)) (lf 4094042157) (lf 128656552321162) (lf 136905641320629)) (node (node (lf 47830836387863) (lf 12214362166) (lf 47830836387863) (lf 47830836387863)) (lf 92487031301390908245950482) (lf 14564368595) (lf 3350935)) (node (node (lf 33537051025429) (lf 16241279072) (lf 33537051025429) (lf 33537051025429)) (lf 101717107875993) (lf 14832803997) (lf 3440961))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (lf 8486285992611741450374) (lf 630857) (lf 110016824868412175078228012)) (node (node (lf 1187857) (lf 15704342558) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 15906513101) (lf 991287)) (node (node (lf 963853893275631750) (lf 12483076154) (lf 963853893275631750) (lf 963853893275631750)) (lf 3825639445) (lf 119311441748167) (lf 3277079)) (node (node (lf 8117414157133615890572) (lf 138554169589866) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1414163272303001626) (lf 133606435250403) (lf 3244363))) (node (node (node (lf 1138699) (lf 136349106503696) (lf 1138699) (lf 1138699)) (lf 15637749927) (lf 127008023044231) (lf 1657386792527921232)) (node (node (lf 7674638256168252850312) (lf 14362001443) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622097) (lf 62128917192783) (lf 136905641238745)) (node (node (lf 119307280507017) (lf 136352327729216) (lf 119307280507017) (lf 119307280507017)) (lf 3825655859) (lf 66526963769417) (lf 3227941)) (node (lf 53328528793617) (lf 33539064504349) (lf 127008828350631) (lf 3375457))) (node (node (node (lf 13624369291) (lf 136349643374616) (lf 13624369291) (lf 13624369291)) (lf 90067113590792198824411146) (lf 15638012103) (lf 13651113095330339110962)) (node (node (lf 14161240211) (lf 100067235512366) (lf 14161240211) (lf 14161240211)) (lf 132503030849681) (lf 133605092925651) (lf 139104664527037)) (node (node (lf 17044376608779) (lf 16107044942) (lf 17044376608779) (lf 17044376608779)) (lf 1515577) (lf 14832722075) (lf 3522863)) (node (lf 352291) (lf 106115557138589) (lf 136904835915945) (lf 3391851)))) (node (node (node (node (lf 1543626759) (lf 3277175) (lf 1543626759) (lf 1543626759)) (lf 56628540203047) (lf 1441187618913452080) (lf 129758144512202)) (node (node (lf 43432789811215) (lf 286750) (lf 43432789811215) (lf 43432789811215)) (lf 7315234829) (lf 7315497035) (lf 139104933028053)) (node (node (lf 30238650327047) (lf 12214640694) (lf 30238650327047) (lf 30238650327047)) (lf 133602810945683) (lf 14832836821) (lf 3547567)) (node (node (lf 86322065875085) (lf 16107044965) (lf 86322065875085) (lf 86322065875085)) (lf 136902151184565) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 9663922192) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825541159) (lf 1745097) (lf 132507057873069)) (node (node (lf 97316511015053) (lf 16912449566) (lf 97316511015053) (lf 97316511015053)) (lf 1360113478899384334) (lf 15906480269) (lf 843863)) (node (node (lf 48929945346057) (lf 133053390143546) (lf 48929945346057) (lf 48929945346057)) (lf 12416622771) (lf 972895731106496662) (lf 3277083)) (node (node (lf 1288047087694594062) (lf 136355683172466) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 12685107355) (lf 827491) (lf 3408207))) (node (node (node (lf 1812062219) (lf 10939990040) (lf 1812062219) (lf 1812062219)) (lf 12416524425) (lf 5436416071) (lf 132507057856689)) (node (node (lf 1812111379) (lf 1335397) (lf 1812111379) (lf 1812111379)) (lf 62126769446957) (lf 53331750395921) (lf 136905574121688)) (node (node (lf 119307280490633) (lf 786499) (lf 119307280490633) (lf 119307280490633)) (lf 3691405335) (lf 136903762043093) (lf 3162407)) (node (lf 53328528777233) (lf 68723839311925) (lf 127558852591782) (lf 3490145))) (node (node (node (lf 9887797121271134789642) (lf 10940022812) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 102815948431499) (lf 14027399305) (lf 133605898215603)) (node (node (lf 29138736029715) (lf 11677581358) (lf 29138736029715) (lf 29138736029715)) (lf 106114751733905) (lf 16309215443) (lf 139104597409980)) (node (node (lf 32437673615379) (lf 14362083414) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023607) (lf 14765605018) (lf 3424567)) (node (lf 1400995) (lf 139101174472861) (lf 132506789159081) (lf 3244397))))) (node (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (lf 1384611) (lf 9298010295745849426076) (lf 1925227)) (node (node (lf 112710479093899) (lf 10469531676) (lf 112710479093899) (lf 112710479093899)) (lf 129205167022219) (lf 1663051) (lf 133605831098546)) (node (node (lf 117110136348821) (lf 128654538260526) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827497320616) (lf 1744981) (lf 3162371)) (node (node (lf 102814874558603) (lf 133055269191766) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023593) (lf 53332555767837) (lf 3473723))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 12953559217) (lf 1941613)) (node (node (lf 43432789794823) (lf 12885426206) (lf 43432789794823) (lf 43432789794823)) (lf 12685025453) (lf 6241755149) (lf 1135043461982863540)) (node (node (lf 118207768879251) (lf 136351656640566) (lf 118207768879251) (lf 118207768879251)) (lf 8929043885775664726162) (lf 16443416725) (lf 3178765)) (node (node (lf 121508719730837) (lf 131956831289446) (lf 121508719730837) (lf 121508719730837)) (lf 136901614182553) (lf 1585320401323098192) (lf 3293509))) (node (node (node (lf 92919001325703) (lf 105562780467216) (lf 92919001325703) (lf 92919001325703)) (lf 7046832169) (lf 43435608825863) (lf 139104396091565)) (node (node (lf 114910844559501) (lf 12482723875) (lf 114910844559501) (lf 114910844559501)) (lf 11745419407) (lf 1504246261309030414) (lf 8121131097)) (node (node (lf 84628054252200188107194376) (lf 117660629778496) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12416622741) (lf 53332287348821) (lf 3408159)) (node (lf 18144022470673) (lf 102816351084699) (lf 7047274567) (lf 3359063))) (node (node (node (lf 10403029131) (lf 10201096216) (lf 10403029131) (lf 10403029131)) (lf 32438747504683) (lf 7047094345) (lf 132506990543024)) (node (node (lf 10403094675) (lf 16107462768) (lf 10403094675) (lf 10403094675)) (lf 97318524526737) (lf 132505178546321) (lf 2072701)) (node (node (lf 7969714099905612644488) (lf 16643981379) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416639143) (lf 136903762026649) (lf 3244331)) (node (lf 88521223381137) (lf 106115557187757) (lf 66528037642281) (lf 3309923)))) (node (node (node (node (lf 1335435) (lf 3539313) (lf 1335435) (lf 1335435)) (lf 1482921) (lf 1532087) (lf 1630362445917470762)) (node (node (lf 112711552966797) (lf 10469810204) (lf 112711552966797) (lf 112711552966797)) (lf 3288703019) (lf 15772262603) (lf 112434528969722038816768052)) (node (node (lf 17044108140563) (lf 138550143057966) (lf 17044108140563) (lf 17044108140563)) (lf 63225878454323) (lf 7852499029) (lf 3260675)) (node (node (lf 12550627467) (lf 15435874400) (lf 12550627467) (lf 12550627467)) (lf 136901614297269) (lf 12839366271999003951132) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 581699) (lf 68727060930637)) (node (node (lf 95667176464522) (lf 786462) (lf 95667176464522) (lf 95667176464522)) (lf 15906349229) (lf 15906480331) (lf 991347)) (node (node (lf 118209782145171) (lf 12482887738) (lf 118209782145171) (lf 118209782145171)) (lf 3825639475) (lf 5973401623) (lf 3522833)) (node (node (lf 8117414157133615939732) (lf 131957099724906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064487963) (lf 12986944727638820388896) (lf 3342663))) (node (node (node (lf 110512261243017) (lf 126453501706256) (lf 110512261243017) (lf 110512261243017)) (lf 11879653543) (lf 127008023060679) (lf 1135037413930401964)) (node (node (lf 7674566190327676371080) (lf 1335363) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695688749) (lf 62127843434573) (lf 8120901689)) (node (node (lf 101715631349911) (lf 128655746220096) (lf 101715631349911) (lf 101715631349911)) (lf 16443154581) (lf 66526426882073) (lf 3522847)) (node (lf 35736342749209) (lf 35738222026797) (lf 128108608643271) (lf 3277145))) (node (node (node (lf 11476787339) (lf 126454038577176) (lf 11476787339) (lf 11476787339)) (lf 58827831894059) (lf 7047028745) (lf 7852679267)) (node (node (lf 12013723795) (lf 16644333688) (lf 12013723795) (lf 12013723795)) (lf 132503030849705) (lf 131955422724240) (lf 1711436585662906428)) (node (node (lf 7969822190145161560200) (lf 827470) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 100617327796375) (lf 1117012018828214424) (lf 3440943)) (node (lf 105563922071704) (lf 103916399599773) (lf 132506789404873) (lf 3309929)))) (node (node (node (node (lf 1006706695) (lf 3162487) (lf 1006706695) (lf 1006706695)) (lf 30239724216359) (lf 1581121) (lf 130307900334251)) (node (node (lf 17043571204107) (lf 133051376877596) (lf 17043571204107) (lf 17043571204107)) (lf 3288702989) (lf 1679437) (lf 139104664576213)) (node (node (lf 47832447000599) (lf 12214452278) (lf 47832447000599) (lf 47832447000599)) (lf 133602945179827) (lf 14832804051) (lf 3449251)) (node (node (lf 51131384569877) (lf 16643981408) (lf 51131384569877) (lf 51131384569877)) (lf 136901614297257) (lf 16980353229) (lf 3473729))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (lf 8486322021408760414342) (lf 696393) (lf 110016824881924623227781164)) (node (node (lf 44532435656719) (lf 16107044894) (lf 44532435656719) (lf 44532435656719)) (lf 26941189349391) (lf 14027432077) (lf 942183)) (node (node (lf 963870385950048390) (lf 126456320278586) (lf 963870385950048390) (lf 963870385950048390)) (lf 7852204085) (lf 119311441748119) (lf 3424537)) (node (node (lf 18144022454287) (lf 133057014022256) (lf 18144022454287) (lf 18144022454287)) (lf 1414163272302936090) (lf 128658297348258) (lf 3293515))) (node (node (node (lf 1006739467) (lf 138548129792016) (lf 1006739467) (lf 1006739467)) (lf 12416589993) (lf 117661167575174) (lf 1657386792527921200)) (node (node (lf 7674638256168252833928) (lf 14362632278) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 53331750412305) (lf 136905641238713)) (node (node (lf 119309428007063) (lf 138551351017536) (lf 119309428007063) (lf 119309428007063)) (lf 3825655847) (lf 53332287234073) (lf 3260709)) (node (lf 53330676293663) (lf 68723570860085) (lf 127558852821190) (lf 3408225))) (node (node (node (lf 13624500363) (lf 138548666662936) (lf 13624500363) (lf 13624500363)) (lf 90068884478223274941366282) (lf 13490512009) (lf 134706483716307)) (node (node (lf 14161436819) (lf 102266258800686) (lf 14161436819) (lf 14161436819)) (lf 106114751766673) (lf 118211795902611) (lf 139104664395965)) (node (node (lf 32437673631771) (lf 16241279054) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558581) (lf 14765670602) (lf 3162419)) (node (lf 417827) (lf 139101174472885) (lf 128108608430249) (lf 3457387)))) (node (node (node (node (lf 2617368583) (lf 3309943) (lf 2617368583) (lf 2617368583)) (lf 56628003266567) (lf 1441187618913452064) (lf 129758144512170)) (node (node (lf 43433863553039) (lf 1335326) (lf 43433863553039) (lf 43433863553039)) (lf 11879686315) (lf 6241787981) (lf 139104933028021)) (node (node (lf 47830836371463) (lf 126456051843126) (lf 47830836371463) (lf 47830836371463)) (lf 133603213631667) (lf 16443449557) (lf 3383707)) (node (node (lf 103914386186389) (lf 16241279077) (lf 103914386186389) (lf 103914386186389)) (lf 136901614280857) (lf 139103053652125) (lf 3178821))) (node (node (node (lf 9740205152083120300038) (lf 10939924496) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 2751782921) (lf 1745101) (lf 139104127639757)) (node (node (lf 114908697059469) (lf 11677319203) (lf 114908697059469) (lf 114908697059469)) (lf 1360112928808026126) (lf 8707854109071898132620) (lf 843831)) (node (node (lf 48932092846103) (lf 136351925076026) (lf 48932092846103) (lf 48932092846103)) (lf 12685058227) (lf 118761685926038) (lf 3391773)) (node (node (lf 1288047087694561294) (lf 138554706460786) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 103916399648939) (lf 860261) (lf 3457359))) (node (node (node (lf 2885804043) (lf 95667712540696) (lf 2885804043) (lf 2885804043)) (lf 15637881001) (lf 5973286983) (lf 132507057660081)) (node (node (lf 1812127763) (lf 15435874339) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 62128917192777) (lf 136905574121656)) (node (node (lf 119309428007061) (lf 15435874371) (lf 119309428007061) (lf 119309428007061)) (lf 3691307031) (lf 119311441764505) (lf 3211559)) (node (lf 53330676293661) (lf 68723839311917) (lf 127008761233574) (lf 3514795))) (node (node (node (lf 86321394720907) (lf 95667980976156) (lf 86321394720907) (lf 86321394720907)) (lf 129205167038635) (lf 15638143177) (lf 134156727894226)) (node (node (lf 86321931657363) (lf 117659421818926) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 14430134419) (lf 139104597278908)) (node (node (lf 32437673615371) (lf 14362124374) (lf 32437673615371) (lf 32437673615371)) (lf 66524279136281) (lf 120960373571738) (lf 3522871)) (node (lf 1466531) (lf 139100905971869) (lf 136904835670185) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e24e1c5c10c69 0x211a4e2c2d905c6 0x27164e2884105ae 0x11024e3c4d50985) (w 0x20dc3a249c988f2 0x6ec4e6c7911397 0x27462ac886e939f 0x21c24e9c8370f21)) (q (w 0x27564dc89930ab2 0x108c3cdc71d0f35 0x26ac4e8898e93af 0x108c38d879893a3) (w 0x209441149d98e9a 0x276e2da85d69047 0x1daa4eec5630881 0x75c2d649df906e))) (q (q (w 0x278e4e587d493c3 0x20dc3c149e5837e 0x1daa4f3c7d50f07 0x95430249d393a6) (w 0x27ae25589c893d3 0x1d3a4f6c8371009 0x27be0de874f8e3a 0x18d43d1881b0ff9)) (q (w 0x1f7c39646358872 0x27c64ef88048e5b 0x1d2a4f9c2d70845 0x22524fac7711016) (w 0x4ac2a049f787a2 0x1ac4359898093f3 0x26ac35e898893f7 0x1acc47f49fd93f6)))) (q (q (q (w 0x1b0449349ff921a 0x1ad448c4a018d66 0x28165008a039312 0x281e35886b5123d) (w 0x281c49386bf1355 0x2826036857c940f 0x2294505c26f0575 0x74c4264a0d9142)) (q (w 0x1b4432d4a0f83ae 0x1f5440284230b5a 0xc8c00946d18f22 0x209c3bb4a1183fe) (w 0x81418a87510eef 0x28561e9841c9427 0x150250bc02d00a5 0x6f250cc47108f2))) (q (q (w 0x44c0df4a1b93ea 0xcf41924a1d83a2 0xa8415286fc943f 0x288e3c187909443) (w 0xf4c512c41f0766 0x18e43304a2783ae 0x1f4440d87a29453 0x17622c7c58f0872)) (q (w 0x15943724a2b8456 0x10844e681be945b 0x20b441787d6945f 0x28ce2fc86dc9463) (w 0x4a51ac40d1141 0x1c7c4154a3791ae 0x229c1fe88bc9473 0x28f63ef87dc9477))))) (q (q (q (q (w 0x29062d58a3f8f32 0x1f023dfc80b0f7d 0x290e3b987c18fbe 0x1d1238bc7170ef9) (w 0x278c2d547459472 0x20b441787928efb 0x6140c480129473 0x291e4178784948b)) (q (w 0x23245224a498e8e 0x29042104a4b8316 0x293647980129483 0x4a466c8cd0025) (w 0x232400948db91b6 0x10e438a87a89193 0x157c4ee4a4f8eb6 0x294627e853a93bb))) (q (q (w 0x1dc2529ca3f0841 0x1e5c15e87718e32 0x1c7c3b582bc94ab 0x1dae41b877a8e3f) (w 0x1f1a3bdc30b0769 0x1c7440747c7906e 0x1ad448b4a578cb6 0x3b409b4a5992f2)) (q (w 0x251c360891294b7 0x228c36088ac94bb 0x2316462801294bf 0x2622530c71d0ee9) (w 0x298e4a3891906fa 0x1102532c6c11251 0x1f1c3ea4a678b2e 0x20b6417882c8f8f)))) (q (q (q (w 0x1b8238dc71b0e99 0xdf44cb474d8aca 0x1d4a534c91b1292 0x29ae10287811052) (w 0x29b64be86b3132d 0x10e246bc8d70425 0x23cc1094a6f8f3e 0x24c4359893e91e7)) (q (w 0x22b435988ba94e3 0x29d635a88ba94e7 0x1c543ad4a779146 0xcd43d48715840a) (w 0x3c42bd43358872 0x29e634886e08eb7 0x188253dc4ff0a7d 0x1abc4a942838506))) (q (q (w 0x1ad44aa4a7d92aa 0x1ad44cb4a7f9226 0x1ae44a94a819236 0x3cc0094a83928e) (w 0x2a1e3488680950b 0x1082544c5b50c3d 0x20dc3dd4a5594aa 0x26ea546c7d51517)) (q (w 0x1b72547c9ad0bda 0x1efc3a54a918d22 0x260254ac4c71527 0x199a54bc9850bda) (w 0x69c0854a998c8a 0x177254dc34b0a4a 0xf4444d4a9d8456 0xf444484a9f87a6)))))) (q (q (q (q (q (w 0xf4449e4aa1926e 0xf844874aa3912e 0x27640df4aa590fe 0x29ae535838a954f) (w 0x23040094aa99342 0x234e46980129557 0x6fa556c5990359 0x6ca557c2bd13ea)) (q (w 0x8d2558c59f0802 0x954334423583f6 0x11ec3014ab3849e 0x261a55ac6670cc6) (w 0x2ae635e8ab78d6e 0x24dc45981771121 0x11e423f86689577 0x2afe38c8808957b))) (q (q (w 0x2b0603a86210b75 0x2b0e47f854b1219 0x2b1615082af0c41 0x1fca563c4b50ca1) (w 0x9bc1db47f3906e 0x8441d5483787b6 0xb5421143ab841a 0x2b2e4f886569593)) (q (w 0x14f2566c25f1569 0x95c182453d89e6 0x8ce1288232959f 0x1102568ca39083d) (w 0x97c2424ad389e6 0x2b5e51183b495ab 0x209c3834ad9883e 0x814002875115b7)))) (q (q (q (w 0x2b7e134827115bb 0x142570c26f057d 0x274c2104ae38902 0xb541e98ae58576) (w 0x1c24383800495cf 0x16be2ac85ae8e0f 0x1db2384c82d100d 0x2bae3c28ae9905e)) (q (w 0x21d2576c5170b41 0xeda577c37b06fa 0x9bc4864a239446 0xdf447c4af1927e) (w 0x1c743c54af391ea 0x16e610085b88e3b 0x18923c5c7831055 0x1bb257ac07300ea))) (q (q (w 0x1c43124af78c4e 0x18e430f4af980de 0x1eee4f687ba95f7 0x1c6640487190f2d) (w 0x299a404c6390df5 0x299e2bb89ed8b26 0x1fda57ec18d0af5 0x2bfe3c387f79016)) (q (w 0x2c06380834d0df5 0x2bfe3088aff076d 0x1c02581c82f0fe9 0x1982582c3cb0c4e) (w 0x27c415d4b078bde 0x1fd657487f493e3 0x1c02574c6270cc1 0x209c3d84b098a46))))) (q (q (q (q (w 0x10e4245879f0f63 0x2c3634e86fe9617 0x2c3e23b847504c5 0x2c4648482d510a1) (w 0x2c42589c2b505ae 0x18a43784b11938a 0xdfe1bf8954962b 0x196258bc4fd0b01)) (q (w 0x2b2c15e4b198c52 0x2c6e1ed88849597 0x2c7601b803b0a85 0x14fc58fc51d0881) (w 0x180a590c4b31432 0x180e330866704b6 0x1252591c51f0881 0xa9c2014b2580ea))) (q (q (w 0x2ca62398440964f 0x1102595c26f1255 0xd243554b2d8a2e 0x100a597c6dd0dca) (w 0x20bc3de4b31867e 0x1a2436e47858f0a 0x17843724b338bc2 0x2cde4f88658966b)) (q (w 0x4a3baca570ee9 0x2b6c3cf485d90ba 0x1ab252bc439000a 0x6aa56dc6f7069a) (w 0x4a59cc08507f2 0x178436f4207840e 0x293e52782049677 0x115a59ec51f0df5)))) (q (q (q (w 0x294c2d44b3f88e6 0x2d0e27085ac9683 0x14fa5a2c7df1019 0x123c2be4b4789fa) (w 0x27744fc4b498b2e 0x2d36291867e9697 0x1b825a7c4f90af6 0x14fa5a8c6dd04be)) (q (w 0x210a5a9c54308e6 0x293a5aac8f50136 0x12b42bd429d853a 0x4540dd4b578b02) (w 0x2d6e1ed83b696b3 0x6f25aec31f0d0d 0xf4c0e983b51492 0x11ec23885dc96bf))) (q (q (w 0x15ec592857696c3 0x2d8e1f0841e964b 0x198a5b2c4b90c9d 0x18a43064b6785fe) (w 0xbc23b805296d3 0x19a212ec25d16d7 0x2d540df4b6d8bda 0x2dc629785a896df)) (q (w 0x19a433082ab16c9 0x198c324844096cb 0x278c2d64b73957a 0x135c5bbc1bd16eb) (w 0x5dc0dd4b79813a 0x34c014805296f7 0x18fc30e402981ae 0x2d165a287dc96fb))))))) (q (q (q (q (q (q (w 0x18125bfc31f0d01 0x1a6c34982130c7a 0x2e0e24986249703 0x16b45c2ca8d0985) (w 0x2e265ba81ba970f 0x17625c5c4d50ca9 0x2e3e1138b8d8be2 0x217a5c8c4d10b59)) (q (w 0x1ea421c4b9383a2 0x2e5602181648f53 0x84c32882291719 0x175c01d85d8971b) (w 0x1a5c5c6820d1702 0x10fc2da867f0d36 0x2e5e096885e9703 0x28425ccca390de1))) (q (q (w 0x116429d4287850e 0xed43c586f09737 0x4c0c788f707b6 0x21fc0b8830b01e6) (w 0x243c34188c1148a 0x15dc2c185930a46 0x15ea522c6270b02 0x1a1c2918493150a)) (q (w 0x291430a88c10cfe 0x1f843cd8b62948b 0x1dfe3ce877e973b 0x2e7e29d80390a7d) (w 0x2400383c30321 0x15dc2ca85230d06 0x27f25d0ca450b02 0x19fc28f8693173e)))) (q (q (q (w 0x29165228ba10c2a 0x2e8632a8b450b4d 0x19521e3c3c70511 0x13544e38ba38f76) (w 0x15dc03a8a84974b 0x19fc3438523169e 0x230452285b51702 0x17842a286e4948b)) (q (w 0x2e065cf8b9a950b 0x19625cdc40b11f1 0x1cc1e34ba789aa 0x12e42578576878f) (w 0x291652284411753 0x23fa5d5c1210375 0x291427e8bad8d7a 0x209c3cf4baf920a))) (q (q (w 0x11023cfc4390fc6 0x9443724bb189f2 0x84a5d9c5f50bb2 0x146434a84410c86) (w 0x2ede11385d8976b 0xc5c3404bb98bea 0xf1c2be4bbb8d2a 0x12bc25c86430c4a)) (q (w 0xf1e2da84f90882 0x4a3d1c7a30871 0x17d403985d90452 0x12e45da86250afa) (w 0xf1c2208681095e 0x291446084f90a06 0x1baa1e3cbaf0b6a 0x115a5d7c6550e12))))) (q (q (q (q (w 0x175c5dac5d90076 0x175c4f485de977b 0x291427e89fe93d3 0x17b436e43c7878e) (w 0x2efe34886fa948b 0x49c5c9cb931141 0x23da5e0c8c10026 0x188413283c516b6)) (q (w 0x169c3ee87df0f12 0x23f45c084d50a8a 0x16644f6887f121e 0x123c0b885770b06) (w 0x242422083c716ae 0x28d447c47dd9202 0x2f0e0e588a096b7 0x1f745e2cbad1209))) (q (q (w 0x2f1e4f68bbe8fbb 0x1bba5e4c2550c01 0xc5c3414bcb8d12 0xe642b64bcd8d2a) (w 0x4b42b74bcf8dbe 0x10e25e8c53b0a86 0x123c2bb47a78f4e 0x1a1c1a186ac97a7)) (q (w 0x2a342d54bd58cfe 0x2745ecc4c517af 0xa2414f866697b7 0x15dc1e280730966) (w 0x123c31088c116ae 0x1f761e384410fba 0x75447c83031081 0x159c3704bdd83ae)))) (q (q (q (w 0x2f860c7858097bf 0x2eb45f1c55d1701 0x24323eec7dd120a 0x1f7648287dd0d62) (w 0x2d6e0e881e316b5 0x1bea5d6c1050a51 0x2e742d44be58b26 0x2bcc1c48b96973b)) (q (w 0xc2c1d94af391f2 0x4c5cf89fe972f 0x1a1c4608b4f01e6 0x1dc33f86930a3e) (w 0xf1c2da861d1512 0x1e2c37748c18fba 0x2fa6247844097cf 0x1f742da861d1182))) (q (q (w 0x17b433047dd878e 0x2fae04e81bc9183 0x108a5f6c443098d 0x2a540de4bef86f6) (w 0x94c50b4a95813a 0x16de10085b6942f 0x8c2194c1ff0651 0x7ec11c423183f6)) (q (w 0x16ee10085ba8473 0xa22193c1ff064d 0x7f4145428983fa 0x8de0fd82368517) (w 0xc92195c1ff0655 0x7fc50f432583fe 0x2c4620b8b10943f 0x2b6a119c1fb0465)))))) (q (q (q (q (q (w 0x7d413b4adb8a46 0x17a62df85e884ef 0x1232226c42f0899 0x10c4245448d8862) (w 0x9e60fa82788917 0x1a3a2f5c5bf0bd5 0x7dc18a468f8b86 0x18de2e08636862b)) (q (w 0x9d2319c5c10c65 0x7cc110427583ea 0x7e60fc85b28443 0x284a2d9c08f1561) (w 0x23b455441f783ee 0x2aa61008ac09427 0x2e32558c1f515bd 0x1c440024ac18016))) (q (q (w 0x1c4e38980048e23 0x12385c70b0009 0x1c3c002470d8e1a 0x1c3e3a88204800b) (w 0x8123a8c7530409 0x1d5c10247538eaa 0x8163ac82048eab 0x10e23abc7a10871)) (q (w 0x207436144398f4a 0x1e8640c86c28eb3 0x1b0a3d2c81f0d85 0x205c36148199042) (w 0x1cfe417873e8d87 0x1caa39bc8250e6d 0x1f7c3a0472b9016 0x1cbe3ce872e8e83)))) (q (q (q (w 0x1d0a39cc79d0e71 0x209c3f147438f3a 0x1eae41387aa8f3b 0x1d72398c8270e61) (w 0x209c3b2475d904e 0x1b0e41386c28ecb 0x1ca23efc8290fc9 0x20a43d947299052)) (q (w 0x1c2e414870a8f67 0x1d5a3a8c8290ea1 0x206c38647579052 0x1d4e40d87528e1b) (w 0x123d1c81b0f45 0x200c3aa40059006 0x10e640184388eab 0x1c423dbc7d30f6d))) (q (q (w 0x1f4c3d347118fa6 0x1c963c787248f4f 0x1da23b1c78f0ec5 0x1e3c38947698f1e) (w 0x7ee0fd80128e27 0x4a105c20b0025 0x7f400942018402 0x7fe0ff801283fb)) (q (w 0x4a104c2090025 0x2374009478f919e 0x1f8e44f80128fa7 0x4a3f2c8e10025) (w 0x239c009480391d6 0x205e43e80129017 0x4a40dc8ef0025 0x20fc009481d91c6))))) (q (q (q (q (w 0x2e00582128027 0x84a007c00f0425 0x10cc0fc40118022 0x1cc55441f98b7a) (w 0x16f60ea8b788427 0x287a40fc22f0649 0x2c0ff482186ca 0xf4420f4825801e)) (q (w 0x20a625c8666904f 0x2d32417c7190cb1 0x1464343483f8a2e 0x2a4c0de487d8d02) (w 0x193a467c4c9113f 0x237633086690556 0x238637f82af0c99 0x6fc08f811b0e25))) (q (q (w 0x239e1ef871491c7 0x295a475c6931489 0x1082477c44b088a 0x1962554c3d30e32) (w 0x2e642104adf957e 0x20be4178420969b 0x3c008800b1555 0x2e3610a85dc96f3)) (q (w 0x2d325f8c5ed16c9 0x198433486270596 0xa9c1824b4d8bda 0x198433387010be2) (w 0x4c45554bf38c8a 0x11542a14bf5825e 0x2fe622184c297ef 0x130a5fdc79b083d)))) (q (q (q (w 0x14ea3ddc6550f76 0xa943284bfd97f2 0x1502600c62517ff 0x189c32a4c03821a) (w 0x1e9c3ff4c058df6 0x302614d8c078c66 0x14fc5cf80ed1555 0x3b403a8aaa9817)) (q (w 0x14fc5cf85770af6 0x293a607c4f3181b 0x1952527c6310c5e 0xd145bc4c118c52) (w 0x1b8437d86ff0c82 0x1bea609c69d16a2 0x305634e88e191c2 0x121c60bc1710af9))) (q (q (w 0x306e34e86fa9833 0x2ef260ec4870aed 0x1a243704c1f8bda 0xdac29f4c2186ea) (w 0x30963448bae9847 0x309e21187190cb5 0x1aa2614c34d0e01 0x39c0844c2b869a)) (q (w 0x150a616c1b50362 0x30ac3804c2f806a 0x77c5a04c2b8df6 0x2de41fb88f91863) (w 0x21fc2f882cb054e 0x167c1e586610cce 0x191437d86fd0966 0x86010844c9867)))))))) (q (q (q (q (q (q (q (w 0x110261ac0a714ad 0x1c0461bc59d0b3e 0x1a5c27a8bac9873 0x30ee130816c975b) (w 0x2de259ec51d1679 0x78c20f4c3d85f6 0x31063fe8632987f 0x113c621c5ef0bad)) (q (w 0x311e22785d6988b 0x1982624c5b51889 0x198a625c47508e2 0x130a626c66708f6) (w 0x27e2010c4c50042 0xc0c33449f988aa 0x31462da8bd4989f 0xc5c1b985d317a1))) (q (q (w 0x1b4c5bc837515e6 0x17842f882fb0606 0x2bce48686610cce 0x19fa629c5b50c39) (w 0x89c2ee4c5589ea 0x315634b8c5498af 0x1a0262cc44f0bb9 0x19145924c5b8d32)) (q (w 0x110c2eb4c5d8c72 0x624249857c98bf 0x110427c87dc98c3 0x1e8c3e8859098c7) (w 0x13f462487dc8b23 0x3196247861c8fa3 0x6245554c678c76 0x31a62bb857d09fe)))) (q (q (q (w 0x33a635c3f5001d 0x4ac5c94c6d8962 0x4c45fb4b939782 0x5840b180ce9783) (w 0x2c942b783730962 0x11cc2ea884113d6 0x150c2de851f0b6a 0x228405986830d0e)) (q (w 0x2f0455580f3025e 0x15ec0b880751816 0x23d448584fd0aee 0x1ac435a86af120a) (w 0x5864ff8583121a 0x11320b1c4ff1555 0x13f460645d58002 0x2fdc357890a97ef))) (q (q (w 0x160c4ff81610a8a 0xc0c2164161921a 0x31be5e1887e981b 0x318a638c7150fe1) (w 0x6242d04c63891e 0x1bcc3304c73962e 0x1bbc51885a898eb 0x22841e981d718ef)) (q (w 0x102c20788f911ee 0x107c51f85a898f3 0x22841e981d718f7 0xc7c47b840b11f2) (w 0x31e434486c90d06 0x242c27e86b511ea 0x27fc48681610d5e 0x10fc3228af298fb))))) (q (q (q (q (w 0xdc42ee4af38876 0x31fe22785ef16a6 0x12ac5f9868915e5 0x27b459285771866) (w 0x16a43ec882318fe 0x102c47c88a103ae 0x14ea3e8c4fd0fa2 0x1f7422789db08fe)) (q (w 0x121c5fc8bd08fb3 0x2c942bb843b087e 0x2fce20788f695e7 0x217c45081d116f6) (w 0x14ec2a189dd021a 0x165c2cd844f10fe 0x2a2c3ec8af313da 0x169c3f087d50e9e))) (q (q (w 0x243c3e8890909aa 0x23d448584fd18fa 0x1ac435a86af120a 0x5860b0890d13fe) (w 0x124c21d843d18e5 0xa223e8c4fd0fba 0x113c4f649ff8542 0x2fe60c48b1695e7)) (q (w 0x23d4485812d168d 0x156442f86b50d5e 0x24340b085451586 0x2b0e025826282c3) (w 0xf1c152843b0ca1 0x30ce2da8c530c4a 0x1a02639c4530bbd 0x8bc6394c7d8d12)))) (q (q (q (w 0x177c23a85d898e7 0x320e1de87009903 0x150a642c4cb0cc1 0x11542a04c87821a) (w 0x322e22885409913 0x6ea646cc4b0a75 0x11fc5144c8f8efa 0x18e46468c9188f2)) (q (w 0x15f407a8504991b 0x1a0c0b8877a9927 0x18bc32a477b8af6 0x10ec2f788dc992b) (w 0x3266243857c992f 0x3407a84950af9 0x31f264dcb250a0a 0x3940854c7d8b62))) (q (q (w 0x2b72072c16d02de 0x2402085c1110146 0x10f4597416182c2 0x327e1ba841e993b) (w 0x1664650c5950881 0x189425c8bfe9947 0x15842204bff8c3a 0x329e34486de994b)) (q (w 0x20b420f86ef06ea 0x16ac3f087d70f36 0x9da654cb4d0996 0x32a213bc7530ece) (w 0x28c43784ca98bda 0x28c62c683db0b56 0x1bea655c03b0461 0x32ac2eb4cad8c8a)))))) (q (q (q (q (q (w 0x2fc44844cab8bb2 0x32c626584d5195f 0x116c5188ca310fd 0x1d9c24485eb04ea) (w 0x1d4c5b4860f0fe2 0xa54345866f0e2a 0x196437586f1048e 0x22fc48186290caa)) (q (w 0x1f6c55f87d50fe6 0x160c2d587d7105a 0x113c2b085408ecf 0x13ec59f8b2e9967) (w 0x176401d8aab09fe 0x146459744fb8bae 0x27aa65ac5ed148a 0x18543308cb50a2a))) (q (q (w 0x15ec2be849309f6 0xd9c65544fb8bda 0x32de2ec8bb30dca 0x14d42ae8be90aed) (w 0xec65b8b3f08e6 0x13aa59fc5d70bb2 0x198c3308257187a 0x10fc35085770c2a)) (q (w 0x2cbc3728cb5087a 0x30f62f68b3f148a 0x108c65cc3750dbd 0xc0c4f588f90a3e) (w 0x185433186610596 0x18ec27286609977 0x16b451f8cba997b 0x151430a866317ba)))) (q (q (q (w 0x1454652850497bb 0x2f72652c57701ea 0x32f46528615190a 0x5c42a285bd1082) (w 0x17b427d8c3d167e 0x110227dc90102c2 0x15742204b3f8bf2 0x1cc1444bdd8ac2)) (q (w 0x30f630e86250c86 0x1a24109882d15ed 0x6ec3708aab0e8e 0x150408683690262) (w 0x13fc0b88c3d0b9e 0x110424785770afa 0xf4c6078b2f0be6 0x23e4487840f11ee))) (q (q (w 0x3840854c3d8816 0xed417082dd065e 0x108420f81bb037a 0x1e6c3a7871d02e2) (w 0x123c42f87e10afa 0x15145ee856513c2 0x13540eb83d3187a 0x103c48488f911ee)) (q (w 0x241447a84fb0816 0x1ae435b86bb11fe 0x58445f88fb1206 0x243c45089011216) (w 0x13ee2f98c468217 0x2aaa61ec1311911 0x15f431284ff00e6 0x13ec220848f0aee))))) (q (q (q (q (w 0x113c27f853a988f 0x123c24984411556 0x16142a385a6990b 0x175c2398bbc994b) (w 0x15a42b384409977 0x30d60518c34997f 0x2cba660ccbb196d 0x17b45228cc38a46)) (q (w 0x147425989c8998b 0x10f42fc8b2e9393 0x272431d8660998f 0x24142f68cc517ba) (w 0x58435c86b711fe 0x17cc5974cc99216 0x72c43f85951946 0x1bbc610841e9997))) (q (q (w 0x103c47c88f707a6 0x15c45fe4ccd8816 0x333447a4bfd890e 0x1f5c3cd882d0d76) (w 0x242c66585ab0fc2 0x242426a8583121e 0xeda666c1611992 0x23e447b8aa502ee)) (q (w 0x99443f840b081e 0x123c25c85990c42 0x23fc47a871d17ba 0x169c35c86bb0fc2) (w 0x242c0b08ccd0a8a 0x332448484d50b06 0x1adc4824cc99202 0x42c4858cc9199b)))) (q (q (q (w 0x324c2bb410b9142 0x17cc01b85dc9927 0x32142208c8908aa 0x2b143804c85891e) (w 0xda42a04cc98c82 0x17cc22786e5199f 0x644109863f0882 0x311c634840f09fe)) (q (w 0x321461e85770afa 0x1ae435d88ff11ea 0x304e0b0890b1826 0xa22623c63f0881) (w 0x3324310861d0426 0x123c5a4863f081e 0x1aec47f88f517ba 0x5844858c130d72))) (q (q (w 0x32161d286e49827 0x42c4858c131999 0x23d42278cce9827 0x1b9435c86bb11fe) (w 0x333e0b089ed0be6 0x1584668c6b911fd 0x333c6664cd382c2 0x42c60989ed19a6)) (q (w 0x13cc611410b9216 0x2ef437285d91956 0x17b46638bb3165e 0x12440b1853a9827) (w 0x17cc5d284410886 0x31a459784870bc2 0x4f40df4163981e 0xf4c20f413d8176))))))) (q (q (q (q (q (q (w 0x333e3f785ea9847 0x16ac2c6816310fd 0x23fc35d88f5187a 0x58448784d50d72) (w 0x75c5cd41639216 0x17846078b2e99a7 0x58c3ed8abf0caa 0x23fc35d88f519a6)) (q (w 0x304c48484d50d72 0x15ea0b1c90b02c2 0x2aac27f8cd5830a 0x58a634cc690922) (w 0x243c60989090c52 0x16345a6416382c2 0x23e443f8aa513d6 0x243c2058c690aee))) (q (q (w 0x1082552c55d17ba 0x2a9447a4b4d87a6 0x115442f81d10d76 0x32ec2eb85650a6a) (w 0x58c0b0890b0bda 0x2e1a552c9070b76 0x15142218535183a 0x19542f085d7183b)) (q (w 0x1f6c35c8abf11fe 0x335e26a85450b5a 0x74442f856519a1 0x18a466b8cd182c2) (w 0x242c0b18aa51212 0x333448789070b76 0x42c45089011216 0x2a962f68cb682c7)))) (q (q (q (w 0xdc128836b0461 0x302a66bc5410bb6 0x302e2bb857b0922 0x29c66cc31315b9) (w 0x107c0de83b5065e 0x336e3cd874f0e3a 0x29c33a830f19b1 0x13544e384c70c12)) (q (w 0x14c06646098c5a 0x110c2a0812d03de 0x336c3e188110c12 0x271447b82e102ee) (w 0xfec15683f111f2 0x1a2434f83cb16f2 0x18b416586fb0e02 0x240c32a865b0c4e))) (q (q (w 0x13540b088bf11f6 0xdca304c87f1202 0xed41ba86758616 0x102c47c83d1083e) (w 0x2dec08685410ba6 0x23dc3cd874f0e3a 0x18240b8818f101e 0x154248857d00da)) (q (w 0x302c27884ff1556 0x17d42208c6910fe 0x30f460785e10be6 0x32dc0b0890119a6) (w 0x241447a8aa51212 0x1ae435b86bb11fe 0x16ec48388a11216 0x18260b181610216))))) (q (q (q (q (w 0x15dc32289eb0cc1 0x32ec29a8bdd0aba 0x16b2408c5ed0bae 0x302e26a854519a2) (w 0x30162f086d51809 0x303e34f838f0dbd 0x1084170827319b5 0x23e447b8177076e)) (q (w 0x1c041e583fb07e2 0x303c5bc828d0c96 0x8bc1138c6910fe 0x74460e8c050bb6) (w 0x23d45ee856510be 0x2afc35c86bb11fe 0x1f843ed879b0e3a 0x204448484d51816))) (q (q (w 0x58445f88fb1206 0x242c0b18609199a 0x241c2dd88a11202 0x1d9c48441638216) (w 0x17146588c131996 0x16ec48581610d8a 0x242c666890f120e 0x7443b38cae8c13)) (q (w 0x1ae447f856510be 0x58436285c51962 0x33344e4890f120e 0x1b92304c90b0c12) (w 0x2046227876799ae 0x23fc4828bdd0be6 0x27b42cb86b90d6e 0x42c2dd81630c12)))) (q (q (q (w 0x2284480890b02c2 0x58e2478b7c8217 0x182632083f10e01 0x2df634f83ed0dfd) (w 0x302e5a4863f1905 0x304e21e847b165d 0x2afc3758b330ca9 0x2cce3eb882d0fb6)) (q (w 0x1a84634c38f0dc1 0x32be1a686aa9907 0x1904665c4010e01 0x33461cb8b78999b) (w 0x17d4669c3970dc9 0x198c12b86e499af 0x5b266cc6390bf6 0x2aa432d4cdb8096))) (q (q (w 0xffc2008b789553 0x1af4629890499bb 0x110427e848f11fe 0x11fc3ee83c70a2a) (w 0x32ec29a87dc99bf 0x33864ed85b508e6 0x23fc2b084fd0fb9 0x337c67089050d7a)) (q (w 0x14ea66fc1610216 0x1f763ee8ce188ea 0x1bba634c69518d1 0xf4c5f94ad195a2) (w 0x338e5d98caa97e7 0x30ca3eec4fd0fb9 0x24142f685f318c6 0x30ce3ee88ff0d7a)))))) (q (q (q (q (q (w 0x24145fa86bf11e9 0x13f43e887d90a7e 0x140c34347d197ee 0x2fd62da8cb68fb3) (w 0x1f4447f86bd120a 0x42c0b08cdf1866 0xf1e1e38bc68fa3 0x11fc2b089db1789)) (q (w 0x17cc5e24c3388e6 0xf1c61986dd0fba 0x58408587d10d22 0x13543148ba0878f) (w 0x1f7617d866a8fa3 0xf4c6544bc58c92 0x318e23c8c969867 0x325e20f8a3f0b59))) (q (q (w 0x16aa66fc2af0dfd 0x2f144204ce5968a 0x339e26584d711ba 0x16da674c3cb17f5) (w 0x1f4433f89090bda 0x151448385e10daa 0x1a3c21b85ea99d7 0x16dc40987ed0b8a)) (q (w 0xa5433f87550ea2 0x1bc412386890676 0x2afc41686590dd6 0x1f442d387db0fae) (w 0x10de33684d50c52 0x3cc1b183c30649 0x204e36f8683067a 0x2284676c1130375)))) (q (q (q (w 0x23d42d487e10e9e 0x2de25adcc7916b6 0x21064208301178a 0x2f1626584d70cd6) (w 0x33ac409868916b5 0x5c42b2885f0a8a 0x13f40b08bdd16ae 0x165c5df4b5b8216)) (q (w 0x2ea45ad890f19d7 0x42c0b084fd17ba 0x17b43e8890896b7 0x116c2f54cef8bc2) (w 0x1d441cc87ed0ada 0xa54344833b0dbe 0x196437586f1048e 0x1f6c3eb8abf105a))) (q (q (w 0x1f4421b85a70a2a 0x151436284d50c52 0x78c5f98ca8848f 0xe641c9885f11f2) (w 0x31e221bc90f02c2 0x242421b86df0d12 0x42c45f8903048e 0x243c67786c111ea)) (q (w 0x2d6c47f86bd120a 0x24041e389070a8a 0x189c5d0424782c2 0x27b44848bbf09aa) (w 0x15142f0847f0bda 0x2c440f780d6886f 0x272432382b10902 0x1bfc37e89ed0b36))))) (q (q (q (q (w 0x108c20f82cb0796 0x78c2d487e10f36 0xe5c42f88f916f2 0x1b7c1ba83990726) (w 0x91c3488437181e 0x1b0435e88f5120a 0x24040b08b5b11fe 0x91e2a2810b078e)) (q (w 0x242408684d51711 0x16dc2e785ed0a86 0x7442a286d50cfe 0x2e2221bc56510be) (w 0x5c42a28c1d190e 0x1a545e247d18af6 0x1f4426a89091026 0x5c445081d1086e))) (q (q (w 0x15942bd8ba910be 0x7e221bc4fd17ba 0x2da4222879f8f3e 0x2e6a222c6290f76) (w 0x203451e88a113c2 0x23d42a285e10caa 0x160c21b88ff0d82 0x13540b0810b048e)) (q (w 0xf1c48386291202 0x78c1e98c968f77 0xc7c42f88f911ee 0x1a0c1ba83990726) (w 0x1f460b0810b0dbe 0x8bc1b986791981 0x6142b68aab0252 0x2c942bd843b0312)))) (q (q (q (w 0x6b2409c6d90d26 0x204c3e848bf8312 0x1f4636088f50a8a 0x10dc47f86bd120a) (w 0x91c2c1858d10fe 0x13540b0810b078e 0x9d2409c7bb1202 0x2da430783d30912)) (q (w 0x7e43cd87f3083e 0x1da43f387e10faa 0xa343d487a70b5a 0x23e45bc845b03c6) (w 0xe4c1cb885f0ada 0x240c1ba838f0732 0x16142a2866d11f6 0x1b0447a86bd0b12))) (q (q (w 0x91c2c1843711fe 0x240426a81610216 0x9d61e389070c52 0x9d436f86771975) (w 0x1af448288130a2a 0x91c2c1843711fe 0xf1c48081610216 0x78c2d642758f76)) (q (w 0x24242f687d08ed3 0x23fc35e890504ea 0x160c2c6887f086e 0x42c48083c7048e) (w 0x210433447bb82c2 0x1eec26584d711ba 0x17b436088f5179a 0x1af448282751212))))))))) (q (q (q (q (q (q (q (q (w 0x160c487843711fe 0x42c48083c7048e 0x19dc5e747bb82c2 0x32ec63187bb0a2a) (w 0x241413a89090bda 0x23fc36086bd11ea 0x584085890f086e 0x91c2c183c71202)) (q (w 0x13f45d48bdc84eb 0x2f0c51e85ac886f 0x1354602887f101a 0x17b42fa890919ba) (w 0x334436f47bb8a8a 0x23d448287bb181e 0x10dc47f86c10d7a 0x1a445df86ff055e))) (q (q (w 0x584123858304ea 0x3092123c10b1202 0x173c484867f0c52 0x11d45c08cb10bda) (w 0x160c48789070bc2 0x62463742758a76 0x20ac5458bfd162e 0x1a242d586eb1726)) (q (w 0x2fdc2c186dd1666 0x18a426a84fd0a7e 0x12cc22047bb921e 0x204e2278bf10fa3) (w 0x1afc343836511e9 0x1a4c40989050b6e 0x1eec48486dd0dca 0x13f429f853b04ea)))) (q (q (q (w 0x1b8213ac90717ee 0x1534344885f0732 0x13542f08cef175e 0xd962f689090c52) (w 0x111424385830aed 0x23ec48183650b12 0x20143f9810b0cda 0x19544068a3d194a)) (q (w 0x242426a85e10c52 0x1eee48281610bda 0x217c47c854d0ed1 0x2e6a3b4c3990726) (w 0x15f40c588f707a6 0x21fc37086890dda 0x20b41b285830b1a 0x203451e8769100e))) (q (q (w 0x13542f086290caa 0x305a1b2c5ed1212 0x121c1b248138b06 0x13e42208497088a) (w 0x1fcc51e8ca50f76 0x18a432a8805101a 0x17cc2f6890909aa 0x19b447d89030bc2)) (q (w 0xd96482810b02c2 0x78c3cd8bf3083d 0x1da442f88f90fc2 0x5841ba83990726) (w 0xd9426a86e5088b 0x23fc35e86c111ea 0x243c0b0810b04ea 0x339c5bc4769920e))))) (q (q (q (q (w 0x1b9466b8c69088a 0x24141b287691212 0x23fc36086bd11ea 0x584085890f04ea) (w 0x33844f64275920e 0x2efa1b2cbf709fa 0x17cc5bc89ed19be 0x1af447a890518d2)) (q (w 0x2d441b288ff0d82 0x91c13a86910dba 0x24040b0810b078e 0x58626a8c108217) (w 0x91e34a831b0d05 0x9d65ee843719d5 0x19821b2c4cb15d1 0x22406643c78956))) (q (q (w 0x111632386fc886f 0x1da62208645177d 0x13ea3ddc4f913da 0x1c09948418b6a) (w 0x21fe31d844090bf 0xa2247bc645197d 0x1a843704901854a 0x241628c84409207)) (q (w 0x1102483cc150881 0x1962484c9ed1836 0x2aae2d5890f968a 0x15aa574cca30af9) (w 0x2cce31c8c91167a 0x1c525adc10101f1 0x6fa5c9c2dd05c2 0xcbc0fb4b9b8242)))) (q (q (q (w 0x1e9c40a868e9743 0x20562568b1e8d1f 0x1a3a5e1c0f30af5 0x14fa19dc33b0a16) (w 0x19fa5e2c501025e 0xcec3754bcf8d26 0x12bc330433b8de2 0x2fd62f68bf497e7)) (q (w 0x11025fbc4f90cfd 0x2ff631c8c91167a 0x19a24ebc9d70fc1 0x11fc2b54c0584ae) (w 0x306e19f8324982b 0x16b25f9cbf311b9 0x309632a8c1d968a 0x184a637c48b0c19))) (q (q (w 0x8bc2ee4c7984e6 0x32962818cd4992f 0x32c621f86451855 0x33062fa83a70dc9) (w 0x8c2668c27315b9 0xe5c36f4cd5849e 0x2d1432d4cdd8bea 0x23f2670c4e11686)) (q (w 0x1a7c370410b8216 0x1bec4e486dc99cf 0x33be34c86fe99d7 0x33c622084b90cc1) (w 0x1982679c3a30dc9 0x191437d8cf58daa 0x33e628f86aa99ef 0x243c5a14cfb8dbe)))))) (q (q (q (q (q (w 0x12c4048490f89c2 0x27a62da89e899fb 0x33fe01b80f103f5 0xa5c251850d0669) (w 0xcd60cd81990486 0x2e72680c1d71145 0x16345a04b9d8b1a 0xe244934d0387c2)) (q (w 0x2a2c5f685409a0b 0x341e2da862497db 0x293a684c3db0de1 0x2d32527c5e50bce) (w 0x1c6458c4d0b9732 0x343e05489169a1b 0x31ea2f4c5e90da5 0xaea688c5590712))) (q (q (w 0x5fc3894d1393a6 0xf7420f4d1582fa 0x1bba68cc3831a2f 0x346e1ee841f066e) (w 0x347616682d10e1d 0x347e1e98a231699 0x34861e68381083d 0x2a62691c59d1619)) (q (w 0xb441024a9989ca 0x9843724d25859a 0x231212ecb6b04ba 0x1c52693c011001e) (w 0xb1466a4d29870e 0x2c69342c58066 0x349e16185dc99ab 0x34ae28f85150cfd)))) (q (q (q (w 0xcfc37f4d2d8b6a 0x15f407a85769a5f 0x34ce20689129a63 0x131269ac5830b51) (w 0x74448d4d37951a 0x9645b54d399146 0x335269dc0cf01a6 0x6d269ec3f907ea)) (q (w 0xa2073c1b101ce 0x34fe06b82610906 0x350615382ab0e01 0x245a11bc255046d) (w 0x16d46004d4389aa 0x11fc2204c0198a6 0x16d46968cbb1a8b 0x231450887d89a8f))) (q (q (w 0xc6c34a86809a93 0x353615386669a97 0x353e1cd83a119a9 0xdec534856510d9) (w 0x35460ee887894d3 0xf6c41b878b1629 0x35564f6857a9aa7 0x1502661ccc30db9)) (q (w 0xaf267fc53b19fe 0x9bc4f847758eea 0x12ac27549f19632 0x110428e857a9aaf) (w 0x356e51184209ab3 0x1f426aec0ef03fd 0x1f462c0857d0a2e 0x19fc6afc3430649))))) (q (q (q (q (w 0x11cc22c4d618d0e 0x13fc6b1c5430a7e 0x359e27e86869acb 0x13f433f83430d0d) (w 0x35ae1488adc9ad3 0x13f46b483250d0d 0x35665ab8d589adb 0x34361718d0d1699)) (q (w 0x8c26b7c4950af1 0x35c62eb85df04aa 0x76e1e881db0841 0xeca534ca691235) (w 0x240430e4aeb95d6 0x1fd430849018c4a 0x35ce23f85dc8feb 0x35d629f8b531ab1))) (q (q (w 0xf446bbc59b1115 0x35ee22784409af3 0x86610f821915b9 0x87e34485450db9) (w 0xae25f7c2d717dd 0x11d42a04d7d93a6 0xd42ef4d7f88fe 0x113c6ac4d818066)) (q (w 0x195a6acc5430a7e 0x113c2a04d838bc2 0x361e10e898e9b0b 0xeca6c4c5ed0bb1) (w 0x21fa186c30d07ae 0x1a445bf487f957a 0x362e2fc866096ff 0xf0430f86411049)))) (q (q (q (w 0x1b845a88a1f067a 0x18942b886fe9b1b 0x19fc34083c10776 0x351436f4d8f8d22) (w 0x36346c78d45943e 0x1a44340867f01ee 0x188c1df83249b1b 0x1bec37e84ad067e)) (q (w 0xfc437e43bf8c7e 0x287c19e88250c82 0x3632311c6e116a2 0x3dc1df86231a56) (w 0xefe34886810cfe 0x83412b86690ca1 0x27ac23f86df0752 0x187c3128cbf0882))) (q (q (w 0x35141e08d4b0812 0x1a0433f80f7077e 0x12bc31246239a56 0x2745af4d458c3e) (w 0x24ec45b89511376 0x22f26c6c97510a2 0x13641718a951552 0x25ec1718d1e9b1f)) (q (w 0x136454a4d919092 0x2a564978845114a 0x8b42ef84550ad9 0xc9410881fd0512) (w 0x115a6c9c0f70782 0x1c1428d710a6a 0x212c36088429b2b 0x2a5452e8d911b1e))))))) (q (q (q (q (q (q (w 0x364c0b281c31b1a 0xd0450f82650616 0x34422a80390886 0x5c46c082c1005e) (w 0x7f411685df0afa 0xf0419282110512 0x3654144840d01ee 0x12bc25e863b0c02)) (q (w 0x83c21d84b9096a 0x35141e083250422 0x1b7c63285e101ee 0x188c6a283c1143e) (w 0x1a0433f80f7077e 0x2a441e42c19a56 0x26c4244623813e 0x196a54ac6231156))) (q (q (w 0x13546124c6589b2 0x361e6c3891a984b 0x34de26a8d370b59 0x252445381d5108d) (w 0x22ac0bb88889b1b 0x5dc44a4d8f925e 0x16a26c8c93b116e 0x18f430f4d938b1a)) (q (w 0x9fc6a28bb09b2b 0x1b8419e8825143e 0x19fc07b82c116a2 0x11245d24bb18d02) (w 0x22cc45588af0893 0x36325d2c8ad116e 0x365e0e180d7141e 0x2c4401e810d154d)))) (q (q (q (w 0xf61ba8a95015e 0x195c4918b9b1309 0x1e443cb89cb157e 0x1af44d34b118846) (w 0x2c4416b8d99930a 0xdd401e80d1012a 0xf66cb82330216 0x25144a384491291)) (q (w 0x2e9401e8951129a 0x124c208840903fe 0x1a0433f80f7143e 0x11ec27e8627090e) (w 0x2ec42f984750906 0x189430f82b10556 0x287c13f8d950bc2 0x2d44370833d104a))) (q (q (w 0x19fc07b82c10dba 0x13f433f403d8d02 0xb0626a84c48467 0x11264a280a9114d) (w 0x2c46007800b1005 0x2326007800b1191 0x2e96005800f0fc5 0x23225d8cbed0fa9)) (q (w 0x445d248c98022 0x1bf429186a8974b 0x3c00888cc97db 0x12d43274d978016) (w 0x366e33186690c9f 0x177a6cec4d70b55 0x16d42ec4d9f8b6a 0x19045f686089b43))))) (q (q (q (q (w 0x2c24354460987e2 0x2fb602481669613 0x1a9a66fccdf0df5 0x13844ba46a79612) (w 0x18e43314b0989ae 0x36962808d629b47 0x369e2c08b570929 0x19326d4c6910df9)) (q (w 0x18a445a4dab8972 0x1bf46d586fe9b5b 0x14fc5cf81329b57 0x1ae45df88b89b5f) (w 0x2e926d8c8ad14e6 0x27b43804db3854a 0x36de13d8d949b6b 0x1026dcc1890af9))) (q (q (w 0x13aa6ddc46d0032 0x13ba6dec43d087e 0x198a276c4ed0876 0x13542d544ef84ae) (w 0x22e46d488ba9b7f 0x2e926e0c6b70d62 0x59a6e1c2fb0602 0x371e0f68dc5809a)) (q (w 0x19a4323824f1749 0x93c2164dc98cc2 0xbe46264dcb84a2 0x28ec6e58ba50c8e) (w 0x7740f28879114e 0x22b20eec6e70386 0x1ae445c4dcb8d66 0x22b46e588bb0d22)))) (q (q (q (w 0xccc3d5870e9b97 0x1084124801b089a 0x1e4405d84c70846 0x1dcc4ef872d0f82) (w 0x132c4558a95057a 0x17bc6e58dc90a56 0x854458889d08b6 0x102124c5c5107a)) (q (w 0x16b4263846d0036 0x202200dc4d70176 0x19aa020c6391852 0x370445d82a70bf2) (w 0x191c58388b30d62 0x22e43488cea8f57 0x30a635886b71176 0x228437e8249114d))) (q (q (w 0xb2c17482a705f2 0x22cc2ee8c4d03ba 0x11c4273883d1852 0xa3410887ab08f6) (w 0x12ac22041dd8c8e 0x92627e86970aee 0x22cc3d5c5ed0cc5 0x30a635786b71176)) (q (w 0x36d437b82491b61 0x36c64f686fa8493 0xa9c61488b90492 0x3532124c6471b6a) (w 0x191c6da82490c8e 0x9240ee88ae8493 0x92603a819083bb 0x30a634f83ed0df9)))))) (q (q (q (q (q (w 0x229c0f189d70b51 0x32fc1ba839d10b6 0x1a7c36e86df0a8a 0x1bcc2774d4d8b06) (w 0x13be2fd8b510dca 0x37064e485fb1809 0x27246e08c750dbd 0x228a277c5fb09de)) (q (w 0xe5c63ac8b90d76 0x2d442fd86e50d22 0x372e34f86dc9b83 0xd146e6c9ed0dfd) (w 0x1bf26e7c5f90d3e 0x373c3704dd18c72 0x37045d2869f1b96 0x372e35e88ac9b83))) (q (q (w 0x1b5437d864517ba 0x17e44f685ed1166 0xb2c6a64dcf9b82 0x272432288af0cd2) (w 0x2e926a6c9c90cc2 0x373c6e08d4d09de 0x353660286de89df 0x17645ee8ab91165)) (q (w 0x1a442dd8cf71b92 0x16b26a6ca291a9a 0xf2c45781e514a6 0x11e426585451b6a) (w 0xbfc32f883d114e 0x294e6a682cb1b86 0x1f843cd8cb9083d 0x1b7a65cc1e30b5a)))) (q (q (q (w 0x32e44538dc98746 0x22bc34e86ff0796 0x191465f844110b6 0x132c2a28a530cc6) (w 0x37045d28d4d08f2 0x1b7a529c4ef1b9e 0x294c34f86ff068a 0x1102277cdcf09de)) (q (w 0x62c2bd4a5389ce 0x35361ff86fe9973 0x18126e0c5970df5 0x373e36d825f08fe) (w 0x1de411082030629 0x7c07187110ec2 0xae415d83b3076e 0x10743c889df0f06))) (q (q (w 0x1741db476184de 0x374e4ef87830576 0x9bc20e87610f22 0x374e1378dd28ec3) (w 0x276a6eac26f0c1d 0x24026ebc47f08e6 0x89c1118325001a 0x1a541438ba51bb3)) (q (w 0x376e2da867f0d0e 0x17626eec5f50bb1 0xa1c5d285f11bb2 0x314c3128c01054a) (w 0x356422b4dd98b6a 0xa241118c811bbf 0x378603b85b5174a 0x9ec65584751bbd))))) (q (q (q (q (w 0x3cc0778de1041a 0x2407b831d0642 0x104c1444de18b6a 0x11545394de3841a) (w 0xf0403b8de10fc6 0x115428087e28783 0x114c28187e29bc3 0xf04343887d17d2)) (q (w 0x1f8a1e0c5b500ee 0xaf26f2c5030926 0x188c4e284c91486 0x1ac19280d10812) (w 0x379e243800d15f2 0x22846f38bc30fc5 0x2e9412782270446 0x18e432086f3116e))) (q (q (w 0x19fc3438bd50686 0x11dc64082151bca 0x110c21e847108a6 0x16d41e0861f1156) (w 0x3cc0778dde8de7 0x36543024bc38012 0x11545608bbd041a 0x1a6c34b8bc30fc6)) (q (w 0x187c24984f90cfe 0x3514379844110fa 0x37621e0c5b50782 0x13d462a867f0d36) (w 0x1bce2da843f10fa 0x37843798c4717a9 0xf0462985b508aa 0x18945398b1700e6)))) (q (q (q (w 0x3421e0c5b50782 0xafc15c8a950596 0x131c26b88ae8de7 0x188e068883d0c46) (w 0xf061e0844f14e5 0x18941528bb31749 0x11cc2298de518a6 0x2b061e086950b6a)) (q (w 0x351462985f51b65 0x2b042208be9177a 0x1a5434985b51bc2 0xec6ed4ac18782) (w 0xa945d285f50bb2 0x123c1e085b518a6 0x1a5434984411a8a 0x228a5e1c5b50782))) (q (q (w 0x22b43f183210d82 0x1a1c5e1844f08a6 0xf2560c5b51582 0x16d45e1c681062e) (w 0x24046968be8988f 0xc941b184130dc2 0x16d433f868101ee 0x240418f803c9203)) (q (w 0x3dc3f18453188e 0x16d4560867f0d02 0x288454444538782 0xc5c5dc8ba50c82) (w 0x16d434883bf0d02 0x114c1408b829203 0xc5c5dc8ba50b6a 0x338a510c5b50782)))))))) (q (q (q (q (q (q (q (w 0x110423985f30822 0x1a5419282871a8a 0x3400385b50d26 0xf451083c108a6) (w 0xa1e1e085b51442 0x94c3118a430de5 0x2e9456388a1049e 0x994152828500d2)) (q (w 0x1892129c2151156 0x1a1c22980071bca 0x94a311c5b5050e 0x1dc6298af90886) (w 0xa045d285f50bb2 0x1a5448084530c46 0x16d41e082870d02 0x110455e8bb284a7))) (q (q (w 0x176412782530c76 0xa046298ba50bea 0x21f434a862300ee 0xf0422982870d02) (w 0x17bc22042538b6a 0x10ec60042878c76 0xf0634c82870c0a 0xc5c340887d0d2a)) (q (w 0xa046298d71174a 0x9540038077050a 0x94c4ed85b50bbe 0x3dc11687e288a7) (w 0x352c33f86810512 0x8b414446238d2a 0x1a0407b831b0fc6 0x1a6c1e0431b8cfe)))) (q (q (q (w 0x18645d286230636 0x16d42ef8255054a 0xc6e229825313b6 0x29dc115840f0511) (w 0x177c22982110c46 0x1f8a1e0c5b504a6 0x188e07b8619903e 0x1ab4379c5f317d1)) (q (w 0x114c311868110fa 0x1b9c13f831b18a6 0x177c12a83c1174a 0xc6e12989db0b6a) (w 0x186400483211ae1 0x160c38046198bbe 0x9ec30c87d88c47 0xf045d2827f08a6))) (q (q (w 0x276c2da85df04aa 0x3194455481f84a6 0xb6415c89df100a 0x1f8c6c080d1107a) (w 0x181440f847b0906 0x22f434881dd116e 0x186434086870636 0xa8c13d827f1142)) (q (w 0x114c1e08ba5053e 0x95410a85e104ca 0x94c4ed85b50bbe 0x1a0418b8a7684ff) (w 0x24043208ba50d32 0x94c4ed85df04aa 0xa8e2da827f0c3e 0x84411584110649))))) (q (q (q (q (w 0x2a5416c8aca8637 0x186457c80d1107a 0x177c10a89db0bc2 0x9fc30f862704a6) (w 0x29da1e0c8a10b6a 0x1a0418d83c1063e 0x10f423d84830d5a 0x276c2ef82550c0a)) (q (w 0xaac10888b704a6 0xa8c6a286510562 0xa8e2da827f0c3e 0x17cc220869317ed) (w 0x351412989db0546 0x2fda151c5b504fe 0x36541438ba50d36 0x276c2ef82550546))) (q (q (w 0x16d413f861f04a6 0x2e9418e887c8547 0x177c12a8d95050e 0x9fc30f825313b6) (w 0x27a2143c2a30b6a 0x110218dc43d0d26 0xc6c5ea831f8be6 0xc7433f8ba50c82)) (q (w 0x276c2ef825501ee 0x9fc6a2861f04a6 0xa8e14382a30b6a 0xc6e5d286410d59) (w 0xc6c10886990ca1 0x1a0443e84410be6 0x187c6a282870546 0x276c2ef825504fe)))) (q (q (q (w 0x1502129c5b504a6 0x1004382425586e2 0x153c436427f986e 0x15344cb42878a96) (w 0x21aa143c28710ea 0xca2151c97d0ab2 0xd0c33d831b81ee 0xa1c151898886e3)) (q (w 0x21a42a6896a850f 0x14ec23a8b808547 0x21cc2a689948783 0xfe41fa8ba488a7) (w 0x186652786588a9f 0x19fc077836d1abd 0x21f469584f50a7e 0xe8c1ce8ba486db))) (q (q (w 0x228612988b8903f 0x1ac435789019166 0x28860f28ae693d3 0x366c36f851f10fd) (w 0x17ec6cd487f8dca 0x2b060e28cec949f 0x2b1e29d84750dc9 0x1d743ab80030441)) (q (w 0x9042f587eb0fda 0x79445740038b7e 0x5ba507ca0f107a 0x2b2e04580c513ba) (w 0x2802573c6991a99 0x2b2c0b78919197e 0x296a500c08b018a 0x12040b280cf0062)))))) (q (q (q (q (q (w 0x328c0da456b8ad6 0xbf40458cd50206 0x296e213842b05ee 0x6f405c872b0e95) (w 0x6bc0da817100f6 0x245a565c1d51946 0x246c2b48acb09ae 0x2fde2b48ca29597)) (q (w 0x300617f82f919a9 0x2e40b8807b0361 0x1f843a7872f037a 0x300449184e11686) (w 0x754565810317ee 0xb2c52d8b551086 0x228c213840d0856 0x246c65f85690a8a))) (q (q (w 0x2b2e68788f494b7 0x24a45fbc63f0e01 0x9bc2c1858d1242 0x1dc43ea82bb0b52) (w 0x15140de874b1396 0x343c623c1cb02ee 0x32fc48d8a5b1102 0x103447a84270596)) (q (w 0x296e20489111146 0x18ec676c48f0c41 0x228c2068aca9a97 0xb2c623891a9597) (w 0x228c20688f5084e 0x311e56584091222 0x18ec6a6cd431245 0x24842d6848f0c42)))) (q (q (q (w 0x1f5415d826504de 0x15143a589cb0ee2 0x15f425881b09abf 0x328c6af81bd02e2) (w 0x311c440891b03a2 0x10ac165843b1596 0x228c20688f5084e 0x296c43084091222)) (q (w 0x18045448924988f 0x24418186b90ca2 0x6d412d80670552 0x348c29086df035e) (w 0x10a421584410a3e 0x9945ee8919084e 0x103447a826f1242 0x247a6afc4091222))) (q (q (w 0x11cc2ee8db38d7a 0x1dc415d8d5f08fe 0x6fc557874b042a 0x45420688f50596) (w 0x246c0e88bdd1232 0x228c52d8861188e 0x228c20688f51a1e 0x272c3ea85a89abf)) (q (w 0x160c56581bf1bb3 0x24626edc5451146 0x364c4944ddf9b66 0x37862a286d50dfe) (w 0x1b7c2ee851f1651 0x2abc10a8ddf1bc2 0x1f546ed840d11ea 0x10244888b7b1396))))) (q (q (q (q (w 0x246408a891b03a2 0x220468788a317ba 0x4540e88ddb1abe 0x311c5ee89191236) (w 0x23d421384290596 0x296c43088a3081a 0x5dc4f7880e94b7 0x75427088810cb6)) (q (w 0xaa45aa8843036a 0x1a842938cd505ee 0x22024f7c2cb0a46 0x5c40bb8c478362) (w 0x196c407874f037a 0xc240ea84e10552 0x248c1658b551086 0x350e6a1865a9abf))) (q (q (w 0x1a546efc6b71249 0x196a6f0c91f19aa 0x3396270858319ca 0xbdc4218d5f03aa) (w 0x11042f98de11bcb 0x109c165892313de 0x102448888a3081a 0x1b9412d85e10dc2)) (q (w 0x10ac52d891b0852 0x3786350844093df 0x1b844f78c010bf2 0x27be2148a5b0dca) (w 0x17b434a8ddf123d 0x328c0d74ddf9802 0x6f40b881771102 0x10ec2138acb1bcf)))) (q (q (q (w 0x1b84215834f13de 0x1024488842914b6 0x2afc6a14de99146 0x2a40e04d438e96) (w 0x6ac086891702e2 0x2204430808b02d2 0x350c6f481cb03a2 0xb2c108834f0612)) (q (w 0x96c4f785e1084e 0x10ac48d8ddf1246 0x10a452d86e10dca 0x27be20688f51146) (w 0x248c4f78de519a9 0x178412d891b1bbe 0xb2c52d86e10dca 0x103421384290856))) (q (q (w 0x27be20489111146 0xbdc4218ce51abd 0x300449182cb19aa 0x11b428487a894b7) (w 0x16ac0118d15094e 0x6f405c80bb1686 0x1cbc51e82bd16de 0x203c4068a610e9e)) (q (w 0x2d5442184e10cb6 0x230c48a8a5b05fa 0x300449182cb123a 0x160c623446d91ea) (w 0x16ac03d817102ee 0x1c6c51e80b9037a 0x1abc492407b8e5a 0x189c4908a89094f))))))) (q (q (q (q (q (w 0xaec32c826504de 0x138403d8773101a 0x1ee47a8b551086 0x296e17b82fd19a9) (w 0x11b403d85e3123d 0x296c60089230596 0x2444213842b1236 0x228c4f789270812)) (q (w 0x75448d407b881a 0x210c451807b08db 0xac028407b94b6 0x5bc0b480c916df) (w 0x248c30c865a8193 0x2afc6f38b550606 0x16bc3f087db0e9e 0x2474461891503a2))) (q (q (w 0x32443046198596 0x10f428385250c32 0x3264e484cb0b06 0x246230cc10302dd) (w 0x2d5608681151432 0x1d3c5aa8d0f037d 0x21840e885af0fc2 0x11042d0847d0c32)) (q (w 0x109c21489290192 0x1024488840d11ea 0x1ec196820f124e 0x246c2c1842b1146) (w 0x12cc4e484cb13de 0x16be2cd88808193 0x5b44304c0182ee 0x2d5623e810d16aa)))) (q (q (q (w 0x72c43086191101 0x11f45aa8c8f03a2 0x72c5554b558996 0x189c32f88811246) (w 0x30045aa8db5186e 0xb2c26589c90192 0x102448884270852 0x160c21588a300f6)) (q (w 0x343c0de40c99236 0x248c18188429557 0x2d562d58dbf09ae 0x3ec185868906a1) (w 0x20b40cc83b50dde 0x30061ed873f148e 0x246c2c18b55122d 0x1f843a78aaa96ab))) (q (q (w 0x228c20688f516aa 0x376c0868d749557 0x24942278a5109fa 0x328c3578a07140a) (w 0x2aac0b881771102 0x228c49384091222 0x15aa555c9ef1236 0x10f402686190ac6)) (q (w 0x28040d58ca30206 0x210c43088810206 0x2aac0ea81d10396 0x109c214891b0192) (w 0x10ac451807b13de 0x5a45008b6e8193 0x83c0818619036a 0x210c2de89168ad7))))) (q (q (q (q (w 0x2aae0b8891b1146 0x32ac13785b51241 0x1abc50382bb124a 0x2b2c0de874b0ee2) (w 0x74420489110596 0xc0c107860502e2 0x246c43085591556 0x228c03d89ef124e)) (q (w 0x1ec2b5840d11ea 0x10ac0648429084e 0x1104258857c8ad7 0x15ac0d781b1020e) (w 0x10ac064807b084e 0x1484081856e820f 0x2c946968a068ad7 0x14541a880f30656))) (q (q (w 0x2804045856f0a3e 0x15ac0d781b51556 0x109c21481070a8a 0x10ac064807b0812) (w 0x2b2c0de410793de 0x24a42c68c010e8e 0x109c214834f0dfe 0x1024488817700f6)) (q (w 0x32448d88a30396 0x15640b488608ad7 0x6ec2d4810d0a8a 0x163460087470fae) (w 0x129a555c1cb02ee 0x2aac49486ff0d32 0x41c440856b094f 0x102448884270852)))) (q (q (q (w 0x246c451807b124e 0x41e4f7842b0192 0x24442138429094d 0x228c03d89270812) (w 0x27bc21580c91236 0x2a426a8b76894f 0x21842ac81d1122e 0x2441818a011246)) (q (w 0x6bc0da817100ce 0x109c21484a71102 0x844493840d11ea 0x32448d88a300f6) (w 0x41c21d89ef0856 0x129e26a85ac8853 0xc0c3ea8a019246 0x16f40de88431396))) (q (q (w 0x103447a89170152 0x7444f789270ab2 0x15ac440810310c2 0x228c48d842900f6) (w 0x2b2e0548d369557 0x2441818923122e 0x6c42be848700d6 0x15640e88aab02e2)) (q (w 0x15ac440810310c2 0x246c083843b0852 0x249c20688f5084e 0x228c03d821113de) (w 0x3dc0c90856 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,297137347494770285183347638311),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(13,3925385817382702699704222881551757502893400078),(16,827042477460455760500823244872),(20,515043509127709532471063355532),(30,9187577560622870315190),(32,1139543212648267957),(61,106115087343670),(114,534854176828936409132123234440),(115,8117414157133615882380),(133,1425454),(158,47525417885100442990887960881211252750),(176,111225787599529900205940815),(177,139103993348301),(237,11806208973588706598929),(238,139104395567134),(251,282280554095039643588122443794),(252,194621209362531),(253,91819019944070),(254,94018043199622),(255,98416089710726),(256,124804368777350),(258,14905419600110310195234),(259,92918531571846),(260,95117554827398),(261,99515601338502),(265,1090000867430719627),(268,17115838850114959986196219847254360074),(271,136904767873113),(272,10847144912192706764806),(280,819750800968704134),(281,134156727894231),(282,1035923583082487942),(283,1049465169229701254),(284,1035927981531652230),(291,1121529911972421813),(292,914332989407846546),(297,133606435250206),(298,972895730301067431),(302,1121515067826962569),(314,1139547611231625431),(315,2150183021712667094620374800023562),(316,10994736881380184383498),(319,9335151509361906786461),(321,1062978718233223343),(323,136353804386393),(324,837765199746654346),(325,1053944579064430763),(334,18112759891526742782501742838389424141),(337,963853889651286094),(352,12322934001327489499150),(354,100067437764751),(390,11585118260682304167978),(394,11289920813158069854226),(397,1089987120784113843),(399,1121524415823773900),(402,837769598330101906),(403,1089971177462849682),(404,1089973376486105234),(405,1089973376620322962),(410,212523165492200682788326650029407069528578917757329434),(413,517249969341432039186687935647780430217282),(434,132506721296465),(438,1094498968695120058),(440,134704335896755),(447,9150449786876590481433),(469,1116994424628682904),(479,9335174031210683580598),(480,1049465171511795922),(483,1085497268139303115),(539,53199119357155448965939336),(540,14794739153262386675778),(546,1139544862318100653),(548,105557411618831),(550,12027736550504451858438),(553,1089954680358510679),(566,819684821210226705),(581,1486230763086635018),(582,1486246156249423882),(595,12987016787981637378080),(630,16107839632),(631,1139547611097038878),(637,1121523315976626377),(670,972895731307823254),(679,869298643206905886),(711,247617025508219547944967749660),(712,307039356319737415769300418588),(727,1139532213973860380),(729,9334975834338937225364),(731,15705358563),(732,16242229475),(733,16242262243),(734,3579064710499651502097),(746,12027736550504451858443),(756,62481017768964913116192491671568973864),(757,13282196222757367775272),(769,9150670557827942711496),(772,76473708765686170228523181),(780,65288783476248604570755208),(785,139104060145757),(793,13429734148749316948012),(794,2515288693821595292415957181939756),(795,13429788193594314162220),(807,1135037413930442924),(826,828762947891413043),(839,2434178864865468816033824912195636),(851,9150688575525389566132),(865,14352107383980324208694),(872,1020099166546597742856454406176),(889,9187537022728397291723),(899,14351864145614343323654),(900,3121521),(901,14499438098204019736582),(902,14647012050793696149510),(903,14315123789751604543522),(904,14942159955973048975366),(905,15089733908562725388294),(906,15089887040847405711394),(907,3449143),(908,3023169),(909,3514655),(910,3547451),(911,1860013037537509390),(914,3350793),(916,3219725),(917,3481873),(918,3514641),(919,3547409),(920,3186967),(923,3449113),(924,3547417),(927,3416349),(928,3514653),(929,3547421),(930,3121439),(934,1121530462063755417),(935,3547423),(936,14499591230488700059682),(937,14647165183078376472610),(938,14794739135668052885538),(939,14499591248083033849922),(940,14757935753601934344246),(941,120956615057555),(942,3186983),(944,1271288134118283426971757827006145081196797986),(945,3350823),(946,3186987),(947,616564265785070719723181228206),(948,76473745663681218024734920),(949,3383607),(952,3481903),(954,34155991687194967395319822),(955,3186995),(957,94909679945352030299062331),(958,1292586425543950368),(959,3547447),(961,3383611),(962,2744635),(965,3121467),(967,80273610948675),(973,3547457),(974,3187043),(975,282281160255261593010564563010),(976,14462787848422581518390),(977,14647165200672710262850),(978,14905509706191610757174),(979,14942313105852063088706),(980,15052993570294320398402),(981,1121528814205984944),(984,3187019),(985,3219787),(987,3318091),(989,9335174031211086110920),(991,3481935),(992,3514703),(995,2892119),(1000,114912522731674),(1001,80273610948709),(1004,133605830836371),(1006,8892393620597372199057),(1007,3219811),(1009,80273610948638),(1010,1035908187906162790),(1017,3383659),(1018,1364650067902414890),(1019,3481963),(1025,1089951383434608754),(1028,1139544862318485724),(1029,1080944184179867760),(1032,616564265785070719723181252782),(1033,13556752411),(1034,121510599155912),(1035,702641815480746012),(1036,15053083658781287170102),(1037,1116972981198831736),(1038,1053922586415644778),(1039,1121502422503882782),(1040,837771247530205330),(1041,3449209),(1042,810746350761476242),(1043,11806208973589243494429),(1044,1085489020191482032),(1046,3416445),(1047,34156139261156903793066016),(1051,94905289007684416478355482),(1055,133605831188693),(1056,9187573052624927908041),(1070,684627416971264024),(1071,819738705199775883),(1086,133605831123122),(1087,623997044324500793410673049772),(1103,1508723469435748366),(1104,129208119345182),(1119,8117288054694178029707),(1120,1121528814205984976),(1122,819735405792378934),(1124,837768498281513018),(1126,864771402066083904),(1127,23879015370781403396653070),(1129,80273610948686),(1131,963869287847886934),(1133,80273610948704),(1134,9298244509318241714380),(1136,9335151511563212128460),(1137,8296213655892576140887563882840074),(1139,1012672734756945604285477224482),(1141,9187573055923462799573),(1143,16617114724944771795730637837180223498),(1145,1135006073687965820),(1147,9335174030111306096793),(1152,129200267509790),(1153,1121515068766748853),(1154,134704336044232),(1155,76473745650166570851860680),(1156,1139547610761756872),(1159,34156139337730741036646417),(1249,13429788191944845393964),(1250,864786795631353905),(1251,12322934001327489499206),(1252,14832836817),(1253,3383583),(1254,2629919),(1255,1445673074652561430),(1256,1117019161626460249),(1257,2629935),(1258,1117024659184681049),(1259,1589806406348177440),(1260,1292568830941724704),(1261,1094503917638443206),(1262,119311441690777),(1263,3383599),(1264,12986944725439260139551),(1265,2892063),(1266,1589788262728384526),(1267,2892091),(1268,15771574302),(1269,119311240405195),(1270,16980353224),(1272,309519165923712734181814820878),(1273,11806425149669892284448),(1274,2482463),(1275,8855139778499468304443),(1276,1040450275608043655),(1277,15436791929),(1278,16644882646),(1279,851282595832750218),(1280,871582329921136331657411215392),(1281,136353804632150),(1282,16644751542),(1283,16644882614),(1284,120959836217483),(1285,11142315338119512449038),(1286,91280762353385084899541006),(1287,9664208929),(1288,1094477525801844870),(1289,614054529363309102598229131288),(1290,11806479192865622130736),(1291,109962371203209),(1292,118211527385238),(1293,1364608281359892494),(1294,10551974489564368805902),(1295,837771247731761298),(1296,309514328670813191283866214414),(1297,1445688469694529562),(1298,19647258443769736931393568),(1299,309514328670813196232205615135),(1300,1139543212648366288),(1301,1044962122311065775),(1302,1121523864993988761),(1303,19647258394216945615552526),(1304,37782916796570231252451357),(1305,1121530463808848073),(1306,12952387614),(1307,963850593868234838),(1308,3121473),(1309,851266649557827614),(1310,3514721),(1311,2892097),(1312,29319845686888028388589600),(1313,2744623),(1314,1121530463808970968),(1315,3416379),(1316,2580767),(1317,86322065752122),(1318,1134987379708313724),(1319,76171514199766510232502441),(1320,133605160050886),(1321,1085484072456257681),(1322,19647258394225192422604814),(1323,2028448957264014187361744988487686),(1324,16644489294),(1325,7121262966551994310710),(1326,117660630564928),(1327,14362787870),(1328,3547439),(1329,9150548936445525671993),(1330,138550679928919),(1331,139102315430088),(1332,65592158678836518291251257),(1333,2434136757675242939008448914014232),(1334,16644751456),(1335,14315123807345938333762),(1336,136353804664890),(1337,16644751390),(1338,16643448862),(1339,16644489246),(1340,1139547611231617208),(1341,118761685434515),(1342,136355683762240),(1343,136352328237120),(1344,16644489312),(1345,133055269830720),(1346,136901546549337),(1347,1139547611231699122),(1348,1094504467595583658),(1349,3383631),(1350,2892111),(1351,9298280537558256320614),(1352,1139547611231748312),(1353,2744607),(1354,9664061455),(1355,9187528005075795230806),(1356,1139543210634641553),(1357,121508719665298),(1358,1044962120432017583),(1359,1134992872366907451),(1360,8486340029205837258813),(1361,8929061886975671803965),(1362,9187564043226314375342),(1363,19647110820264355939139598),(1364,309519165813032273038830600224),(1366,7563885732483294199948),(1367,14508844000472858901004302),(1368,2170465435547780508135207559380998),(1369,132505111175335),(1370,9150670557827942449320),(1371,133055269101654),(1372,16242098279),(1373,1035930179346415643),(1374,132505715417264),(1375,3481969),(1376,10551785325185745502233),(1377,70124486732194071539032209),(1378,129206173802669),(1379,9187451444438463226040),(1380,11806208971939372072977),(1381,279803768576604378913216659487),(1382,74962293209728157436289200),(1383,7084382987553988771984),(1384,37783211921949166198521888),(1385,118211661627592),(1386,65289669010057027776749704),(1387,1445688469694595098),(1388,19647258443769736931311642),(1389,136355885326525),(1390,2028404384168011861222355525255174),(1391,1914091971287842864),(1392,11142315338119445266446),(1393,977373487780929670),(1394,19647258394225192691040270),(1395,1139544311152943261),(1396,111064097464474),(1397,1364623676401926186),(1398,1135028616293875868),(1399,1116976274834137143),(1400,9150422825756194070571),(1401,1139537714150564039),(1402,129207784136843),(1403,1711498158918238268),(1404,129207784038539),(1405,1139543212648317098),(1406,120960373448851),(1407,32644945066126123295129626),(1408,139104060407989),(1409,3416427),(1410,139102985756733),(1411,1085497268072218825),(1412,131947905556497),(1413,247613398177322352499382304778),(1414,1139547609688088764),(1415,7416487435123968778406),(1416,8929034874177625145458),(1417,1080943079768596527),(1418,14020088508102268911676),(1419,133605092835482),(1420,13577366650333239574576),(1421,7084252354570109820987),(1422,118211594215559),(1423,121510599164104),(1424,995413729243439254),(1425,134704738697416),(1426,128657626120396),(1427,7084401006900703273116),(1428,119311240364231),(1429,7084387452663326171179),(1430,121510196510920),(1431,9298280542513307254996),(1432,7084401006900636123292),(1433,9335169526511544508630),(1434,136903694680169),(1435,34156139261147557071765518),(1436,58337054090517623562469515),(1437,136905573728361),(1438,139104060383445),(1439,1121528814004502732),(1440,29319845722916825407553568),(1441,12987016787981636993041),(1442,3023201),(1443,133605160050838),(1444,139103993176218),(1445,968386083359498375),(1446,11806479192865622065184),(1447,133605831123098),(1448,136905573990569),(1449,118211594494102),(1451,14094540954),(1452,10551929440923711389721),(1453,64383048328715367900954771),(1454,1094498968359362743),(1455,309504657042854804172140847118),(1456,127007620407462),(1457,11806479192865420607517),(1458,9298244509318241820880),(1459,1085497268139204777),(1460,13356005721448725102666),(1461,109412682498185),(1462,1121528813870252208),(1464,12986944727638752886807),(1465,8892375597952793968813),(1466,1292586425275514912),(1467,29319698112917294823981070),(1468,810743601982406702),(1469,10551803340134145040406),(1470,1139547609687875765),(1471,9335174031210079281335),(1472,1035946675981140168),(1473,129207784259723),(1474,1589814654229102662),(1475,29319698112943136233275424),(1476,29319698112917294823981078),(1477,13577312604388730871887),(1478,127558852591655),(1479,1085494518957400233),(1480,12986944725439193096224),(1481,123616834470152191827386402),(1482,55616491349509745386070151),(1483,1414228693312036906),(1484,1445724207111176252),(1485,10551929453568162258958),(1486,37782510927659966457446429),(1487,118761685926023),(1488,282280554205729115229634494482),(1489,1508768004824694864),(1490,98967590600734),(1491,13577312604388260962352),(1492,15906521293),(1493,10551929453568162258970),(1494,626471110239484295984830455961),(1495,37783212016548400826384464),(1496,106695673542787255820214286),(1497,1121523315976634537),(1498,8560329705974331408583),(1499,1044962122311065769),(1500,1121523315976364201),(1501,1121529913046130869),(1502,1044962122311319752),(1503,1139547611231781084),(1504,1040449725516931207),(1505,9187577560622870315189),(1506,1094493471136735379),(1507,1139547611231781064),(1508,1080992019110232231),(1509,1711502556964552764),(1510,1121529911972389045),(1511,1121529913046376658),(1512,74961333870937287085834423),(1513,129207381934285),(1514,9298276039463033012434),(1515,1508759207657734176),(1516,29319845686895725909377038),(1517,240188175867049786649616834577),(1518,136903762043084),(1519,1121530461929537689),(1520,115462278439051),(1521,9187514494833447813320),(1522,139104597410005),(1523,1418702609883824188),(1524,129206845006024),(1525,10551893412126692425745),(1526,65289410570967669760229511),(1527,96718234826095207838384153),(1528,76171514199766513923891408),(1529,9298244509318241714379),(1530,75264598474127207284015278),(1531,1139539913106628796),(1532,1094492920508293259),(1533,1950094376806318112),(1534,1139543212648243404),(1535,9298240006267967611082),(1537,118761685827607),(1538,1085495067505270953),(1539,2271899778577775247328590166507564),(1540,2271899778577775247328590166507581),(1541,1139539913106628795),(1542,8892199941622528737425),(1543,1139547610493149365),(1544,13577366650333239771216),(1545,9298280542512233455817),(1546,1117020815256895700),(1547,14765604891),(1548,14764564507),(1549,851282596369686674),(1550,1661881594719895584),(1551,9187564043226314358984),(1552,136903694131257),(1553,11806479192865622130720),(1554,34156139369260888915304480),(1555,34155991687204313848217632),(1556,1139547610761617589),(1557,9335169527061367455956),(1558,544757697290793403921059741836),(1559,968389378673074311),(1560,29319845722916825407553565),(1561,5050916748228279694518374927654944),(1562,16617053865335653605904364094353457167),(1563,139103053611165),(1564,1139540461520126109),(1565,70427898814747242860322966),(1566,1040450275608289415),(1567,11806353092076122865689),(1568,14610325769466728251436),(1569,1085494518957547718),(1570,1085494518957662409),(1572,8966203116541158547657),(1573,132506990485703),(1574,132506990485680),(1575,1085495067505336465),(1576,76171477315286115515269330),(1577,1094504467595583690),(1578,1139544311555875029),(1579,1044962120432017577),(1580,1044962121573015718),(1581,1139544311555596466),(1582,1139543212782485714),(1583,127558852821063),(1584,129207381500043),(1585,9298244509318174679241),(1586,13577312602188029493265),(1587,132506923581645),(1588,1121529912375042229),(1589,7121294487350735511691),(1590,62871706699349633019265160),(1591,896368328807712184896575864842),(1592,13318999609771288756258),(1593,1040455772226904199),(1594,16241836062),(1595,37783211944482009621430304),(1596,13355924648406880313355),(1597,29319845722916825407619104),(1598,133602609111139),(1599,8892371093253520957623),(1600,127008761258150),(1601,1121515068766740661),(1602,1121523865061171353),(1603,118211594469399),(1604,1040450275608019079),(1605,972895730502123655),(1606,9335137998014275797193),(1607,29319845686869884500394006),(1608,1139543212648243401),(1609,1089992070465749194),(1610,13577366650333038248013),(1611,1044962120432017543),(1612,14765211723),(1613,8929278094948869767372),(1614,9298280542513307254985),(1615,1441253589946695712),(1616,121509726716061),(1617,14832697501),(1618,133605428011155),(1619,136904768422005),(1620,5050916748228279694518374927663136),(1621,8560329705972183711912),(1622,1139544862318362829),(1623,1135041812513849533),(1624,9335169527061703000269),(1625,1121523315238314134),(1626,76171514204273961841918163),(1627,9187523510829668040878),(1628,120960373448861),(1629,1044962122311344342),(1630,1085496718383489169),(1631,136903761952921),(1632,1121523315305160857),(1633,9298280542513307295960),(1634,76171514204273961841959128),(1635,9298280542513911234761),(1636,1139539913106604205),(1637,1139540462862180509),(1638,1139539913106366621),(1639,14905509701243808317480),(1640,145657469730894100294040714567449183404038),(1641,1121523865061089449),(1642,819754099772031030),(1643,1121523315305275561),(1644,9335174030111171870889),(1645,65288783422205408773849233),(1646,1121530463137489065),(1647,139104597278893),(1648,34155991763778151360233489),(1649,75264192600716640590938286),(1651,1139547609419415733),(1652,1950162546862784544),(1653,9335174031760506552529),(1654,129758144340138),(1655,1139544311153000629),(1656,8892375600151817486536),(1657,1121523865061171369),(1658,9187582063123053093072),(1659,76473745654662473696542925),(1660,1135041812513890484),(1661,76171514204269013099806900),(1662,914325292021031050),(1663,972895730300936330),(1664,819708462857895969),(1665,37782510927659965920575517),(1666,9150404751430072582169),(1667,1094503917571096746),(1668,14020088505352482938909),(1669,309517654212968340240143351840),(1670,309519165923712737481087778833),(1671,819684822149750799),(1672,36573585126059736060657689),(1673,1445681871819456526),(1674,123615100291544634567647238),(1675,11806479192865420779552),(1676,11806479223652350337056),(1677,114859759342597481028821024),(1678,117269494144196338226946082),(1679,37781330205425513064038426),(1680,11806208973589042167833),(1681,1139547609218121885),(1682,122105197422654854925770786),(1683,1044962120431968431),(1684,1012671525831125987457279295522),(1685,133605831155925),(1686,1094503917571219669),(1687,1139544860908757171),(1688,14765605011),(1689,100067302703158),(1690,1585388571379564576),(1692,100059182276633),(1693,62871485144761566481203340),(1694,7121294492848293650486),(1695,70427603630808318149271692),(1696,139102986313901),(1698,129207784546474),(1699,8966176092743431536844),(1700,73450582312183234219262006),(1701,132506923409578),(1702,1080963972637270070),(1703,7121276478450052571190),(1704,702614870398582801),(1705,309519165923766777377276010522),(1706,139102315413658),(1707,114912589840528),(1708,1040449725516693654),(1709,19647258443765338347929626),(1710,98416425255046),(1712,8966135548799832473746),(1713,1035946125889290374),(1714,1035946121862733958),(1715,133605831139506),(1716,133605831139509),(1717,16616688737389691836617105506075492358),(1718,8966135551548611543186),(1719,8634067133876504051850),(1720,8523413684433464967302),(1721,1040450824424702118),(1722,118211594109078),(1723,1139532216121606172),(1724,76472712515323478541836347),(1725,1040449725651321031),(1726,1445681871819456550),(1727,128107534688406),(1728,127008760782983),(1729,1657452763561164848),(1730,1040450275608436886),(1731,1035927976296177703),(1732,1121528813870399654),(1733,1121528814205796553),(1734,105562780467233),(1735,102265051004955),(1736,1080966175620202523),(1737,12987070831177165439005),(1738,1085496717980573866),(1739,864790096045736000),(1740,131956832125040),(1741,9298244509318241452204),(1742,12986944727638216015889),(1743,1094503917571063974),(1744,1094503917638443174),(1745,1139543212648366256),(1746,8966153565944704819334),(1747,128656954572938),(1748,1139547611231781052),(1749,9335151511563211866284),(1750,1053911039865626654),(1751,7969961829223346929810),(1752,139104597409992),(1753,126456051720246),(1754,139104060244156),(1755,1085496717980590253),(1756,120959836332171),(1757,9740281713278329225225),(1758,14295900304),(1759,12987016787981905813536),(1760,139104597409997),(1761,1085466478122246174),(1762,65289410570967669760229521),(1763,65289410719586457463455889),(1764,1121530463204679849),(1765,14362140702),(1766,139104597115068),(1767,131957033476281),(1768,1139544862318485692),(1769,124825538748690652589318155),(1770,13355929156955920621615),(1771,1094503917571219657),(1772,1292586425544015904),(1774,1121523315976249510),(1776,1121531011081502901),(1777,837770147481854090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568089,get4 s2568089 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568089 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228a064c6a30881 0x12d4591410788da 0x11e44e48db50dfe 0xf440ef8a408853) (w 0x22c20187008857 0x10fc2b6446d897a 0x1ac67e456b8876 0x1ee205807a8d47)) (q (w 0x36321c8c3911a9d 0x8fc6dd49ef941e 0x283e34b8be4847f 0x2eb2412c0111049) (w 0x105c5344a418abe 0x1826108860894d3 0x1a3a555c561158d 0x77c68145c38b86))) (q (q (w 0x293e1068a4e8d1f 0x11b210cc1f30431 0x1c058408d811a 0x167452040af815e) (w 0x11b60f18d108163 0x2322cec5971815 0x72c44d408d8976 0x1ab43404a419332)) (q (w 0xc46174ac790fa 0x1c00481909647 0x276c2da8bb496ab 0xec2e9823696df) (w 0x2eb651e85a8846f 0x2ed64bd84d710ad 0x1f5c5f2c82d1629 0x302e314860e9803)))) (q (q (q (w 0x18162ec8c810c09 0x263a617c4d51155 0x1dc1444c4789aa 0x33f630f8ce58c3a) (w 0x314c03b829f0511 0x31c42f54d039512 0x213426c896c98e3 0x187c6a286509a23)) (q (w 0x3c008881a9a6f 0x1a6c3424d438016 0x1a6e2cd86fe8d0b 0x15ea6a7c0ed0265) (w 0x1a9c2224d5f9392 0x441004d8d8c8e 0x7ea6ddc00b001e 0x14643554ddb8022))) (q (q (w 0x214c26c89768d57 0x379604e89169bbf 0x2e7a6f3c7550f19 0x5cc3894de989fa) (w 0x30046df4deb82ea 0x37b608887129803 0x2f926f7c18b0af9 0x2e926f8c7d70b1a)) (q (w 0x2afc32d4df385fa 0x37de2498be09beb 0x2c625e5cbcb0dc1 0x1ea26fccb150e12) (w 0x11cc58f4dfb9726 0x15ba58fc53f0a86 0x12bc2be4dfd88e6 0x16dc22a85dc9bff))))) (q (q (q (q (w 0x1a7428e86e09c03 0x11ec23c86e49c07 0x381e038857c9c0b 0x187a704c12d10b5) (w 0x20f2705cd370556 0x3b43f14e0d85b2 0x22e412988b49c1f 0x33e667c86e484a7)) (q (w 0xe8c2fa8e118dbe 0x37241ce8dba9c27 0xe5c6dd4dc98dbe 0x1dc58b4e15871e) (w 0x14c40df4e1780e6 0xaec4e9841c9c33 0x4400581fc93a7 0x3c00588d29c37))) (q (q (w 0x1bd43314e1d8022 0x10a43344e1f8dbe 0xbfc2fd8e218dca 0x11043228db49c47) (w 0x380c2204e258d3a 0x389437e86ff0c8a 0x1b7a701ce210bf2 0x282a710c6fd0cba)) (q (w 0x380a3fac26f0fea 0x17b46554e219c42 0x2c4435d807a9c4b 0x3884348869f0022) (w 0x380e70182f91c46 0x2c425bcc40d16f1 0x36ec4128a870d76 0xfdc1fd8e218022)))) (q (q (q (w 0x102c66a4e239c06 0x380c1fb83fb1c46 0x389e34886de9c47 0x388c17f85fb1c3d) (w 0x9bc57f4e039c06 0x387e272844095ff 0x3352711c6bb1005 0xe4c1ce86471c42)) (q (w 0x1f92710ce030746 0xe8c1c98cd50d7e 0xe740058e03073a 0xe8c0078e030746) (w 0xe740088e03073a 0xad47128e030746 0xe741d18dbb0726 0xe8c1ce8b791c06))) (q (q (w 0x1afc4d443939c06 0x484089886a96f3 0x1bf436b86629c53 0xe4c1fd82f91c06) (w 0x9bc49043939c42 0x2c46d4e039222 0x242710c00f0022 0x2460da81af00ce)) (q (w 0x38a443081151231 0x7340e8884c9c53 0x4400587e49c57 0x445884e2d801e) (w 0xaec52184c49623 0x38c627e8d749c5f 0x38ce23a847f14a1 0x38d6238847914a1)))))) (q (q (q (q (q (w 0x20fc52885cf0781 0x2c5c7198441102a 0x38de27e857b16ae 0x36fc71cc0a913c9) (w 0x38f60bb8ac09c77 0x25b271fc1c9115d 0xae2720c8af0152 0xb5c2104e4384ca)) (q (w 0xdec0e7841e9c8b 0x172412085ea9c8f 0x392e2fa8cf29c93 0x2a22726c0a9155d) (w 0x26c5534e4f8c4e 0x1a6c4454e5185aa 0x1b044c3469b9316 0x27144a84e538d76))) (q (q (w 0x2e6450a49c59626 0x2e6612b83069627 0x1d8272ac6291ba9 0x1ad435883cd0706) (w 0x34c4254e578d5e 0x2de0e184cb016e 0x22b272cc4d512d5 0x39764be8e5b83ae)) (q (w 0x30fa72fc5850f4d 0xf744734e618712 0x239e72c865a87bb 0x170a64ac4db1929) (w 0x107c2c48585066e 0x398e3148b150dda 0x39962c485850f51 0x397a5c8c5551721)))) (q (q (q (w 0x2bac15c4e5f8b12 0x399e5c987e895d7 0x25aa734c24b18e1 0x7c1104e6b9b7e) (w 0x1e7a736c2b90576 0x16242c2866f09be 0x2afc58a86ed1632 0x10843c98797105a)) (q (w 0x195423585ac8cdf 0x18a4337479f89be 0x39be14989c28cdf 0x27cc1e783cd1a51) (w 0x25aa694c2d70842 0x2c2a738c4870582 0x1e7c2c4858509aa 0x2afc51e8b151632))) (q (q (w 0x1e4c3cb8799105a 0x25aa585c6290842 0x25405b4e738152 0x39d66408440816f) (w 0x39de387875d1cd9 0x39b273cc54513c1 0x1e9c3b187ff1cde 0x17942a884a50f52)) (q (w 0x19642d685ab0bce 0x1e6455f8a3d0cb6 0x16d44c045e58f2e 0x261a2f3c6bf1ca6) (w 0x26244fe86af0b6a 0x39ee2818afc9cdf 0x222a31ac4a50c69 0x39f62c1858d194a))))) (q (q (q (q (w 0x39fe38987af0899 0x2eb2740c24f1955 0x1bbc56888330d9e 0x1b243638c7a975b) (w 0x306430946c7975a 0x2eb63c187f3076e 0x1b7a63dc17f0e0d 0x30944b54e838bda)) (q (w 0x24642f386809d0b 0x88c6ee4e879306 0x2602744c5b51bbb 0x235c7448e8b8d7e) (w 0x24647438a050d2a 0x310213dc98304f6 0x9ec7294c418ea6 0x17842ec427b9232))) (q (q (w 0x1eac1528d9a9d0f 0x3a362e28985152e 0x14542b6839f11ad 0x291417782e918c6) (w 0x3a3e4c28e8d1d06 0x2014415879f1cc5 0x1fe43f9879b147a 0x3a3c314860f0ff6)) (q (w 0x994373895b03ae 0x281435a897d0c0e 0x1a0434185b10b6e 0x22b44a383d31232) (w 0x19b4498827b0c0e 0xbbc17488d69cc7 0x3a364c28e8d1d1f 0xd540fc8e671429)))) (q (q (q (w 0x1fcc1d9830d0c1e 0x20d4415879b0e3a 0x260474686290dda 0x1a2450286bf0d2a) (w 0x246446a897f1cc6 0x9944a383d30dce 0x19b4498827b0c0e 0x132213dc9191ca6)) (q (w 0xdd420f84c3016e 0x1b943cd8a8b0886 0xac4155896b13b6 0x375c2f988351056) (w 0x121c22086ed11ae 0x3a2434486950c4e 0x351430f862510fa 0x1afc2f38981007a))) (q (q (w 0x251c1e98919140a 0x394c48c430d9306 0x235a186c30d1cc7 0x2462733c64905de) (w 0x39e45224e899d16 0x1bb4425868909ae 0x2304334862705ea 0x3a3c3d54e8b8bda)) (q (w 0x1a2434a86ed0c4e 0x132c4f08545148a 0x87c4f04e8b9d16 0x58426a86ed0bc2) (w 0x87e74589850c52 0x20b455f8a3d12d6 0x28143c987970f32 0xf4c4be81d7083e))))))) (q (q (q (q (q (q (w 0x399c3344e8d915a 0x15fa733c5ed1182 0x132c4f58b8902e2 0x32fc65d86771cce) (w 0x160c34986950a8a 0x17b46548e830dca 0x1514742457f83ae 0x1b7c733c6e10bc2)) (q (w 0x122c5b44e8f83ae 0x1ee45c58c9503f2 0x2e4c02e8c710fd2 0x6fc0dd879f05ba) (w 0x1fcc55f8a3d0842 0x20c4419879b0e9e 0x1a2437688351056 0x15fc4c286291d1e))) (q (q (w 0x25fc4be81d706b2 0x171433683d311aa 0xddc1bc837d06ea 0x3a34531837b10d6) (w 0x22b44a389191d12 0x246413d8e53061a 0x75c4be427b9262 0x15fe1718c64861b)) (q (w 0x170a13dc40d04f5 0x1bbc25084650a26 0x16a437885ab0332 0x29240e048318b1a) (w 0x1b82746c3b718cb 0x4da747c695073a 0xcf40b486190056 0x2b72748c31d0682)))) (q (q (q (w 0x4641bc837705b6 0x1e440dd841f0842 0x1e0c04c80970e36 0xf4c1da8b5f0f12) (w 0x260c2f38e0a812f 0x2604373821f1d16 0x3a2e502896b0d7e 0x1e4c416891912fa)) (q (w 0x1e6451e8797157e 0x9940e182cb0842 0x10843c887830766 0xf4c13d830b0596) (w 0x70c49888ad128e 0x287c1b88e829d27 0x30cc2c18e7d0af6 0x39f46b04e959262))) (q (q (w 0x179c01e85ab06e2 0x34343cc8983147a 0x261417184e10842 0x281435f89811d2a) (w 0x25f4425809702e2 0x23544bf895b03ce 0xf4c13d830b1232 0xb22686c1c31262)) (q (w 0x25410a8e9584ca 0x1e0c0df83610766 0x391c3c889cb0ed6 0x24644358e2906f6) (w 0x25f274bc3d30ed7 0x107c1be83771062 0x1d0451e87911056 0x5dc1da87890f06))))) (q (q (q (q (w 0x3a4c74b8d0d1116 0xc2c48c895b0386 0x22b44a383d304f6 0x2462686c9310cda) (w 0x2afc3c9882d1d16 0x9943cc8a3d0f2e 0x10843c887830766 0x9ec18583d30596)) (q (w 0x260a745c97d1262 0x87c32c82651c9e 0x20b455f8a3d0766 0x1e4c3cb87990f06) (w 0x13541e984210f22 0x393e0538706843f 0x12d41928cbf1d21 0x30cc3d586691cfa))) (q (q (w 0x25aa749c9310bda 0x260450282e3043e 0x246413d830b0d7e 0x134651421f9262) (w 0x3bc0748ca502ce 0xc92074ce91064a 0x32940d881ad0696 0x15a465f8ca30116)) (q (w 0x281410f884b01d2 0x332074c27b115a 0x2b40218cbf0116 0xc9451b884b1d22) (w 0x5c40798189012e 0x24c446a897f12b6 0x22b413d830b1232 0x3a47498984812f)))) (q (q (q (w 0x281435f8981012e 0x3434745827b1232 0x20c204bc947115a 0x28f43c8882b1a36) (w 0xed43c487830e82 0x1ad444581770b1a 0xc2c48c895b012e 0x22b44a383d304f6)) (q (w 0xc344be89310cda 0x3a5a04bc8ad128e 0x25c43581cf1d16 0x251c13d830b1262) (w 0x25e48c8e53115a 0x36c00e846514ad 0x1bbc25180570a26 0x6f40dd85a90b56))) (q (q (w 0x28f4415819b0332 0x1e243c187410e36 0xf6c0bb858d076a 0x25e206809681b7) (w 0x3a61ff840111ad 0x164210fc5f11b45 0x19642848555094a 0x13844c485ab1686)) (q (w 0x26147138abf147a 0x96c12b87970f32 0xf2c074842105de 0x64c4c5897f12b6) (w 0x189c311427b8596 0x2afc51e86590b56 0x2812289c7970f32 0x1a445024831977e)))))) (q (q (q (q (q (w 0x37ea745c6ff1a1b 0x15443d44dfb89b6 0x3a4e62689ec9d23 0x9ec42546f98df2) (w 0x25f44c580e905da 0x1a4435a898884f7 0x166c13d86ff1d2f 0x2b0213dc9191316)) (q (w 0x5dc20d87911396 0xb2c13d888b07a2 0x9ee48c837b115a 0x25f471e89cd187d) (w 0x260a20dc3d106f6 0x16c424386150c1a 0xd741da4e3d8c4e 0x38f460b81bb0f06))) (q (q (w 0x107c3c889cb0fe6 0x343434086fb0796 0x3a6645689471232 0x32fc74dc63f0b6d) (w 0x389c3708bbf0bea 0xdd45318691150e 0x3a662cd80e91d32 0x24c474c859b1d15)) (q (w 0x1bea74cc0971316 0x305c74b86811c7a 0x1e444e587f30376 0x391c1e58e8a9c7b) (w 0x24644358e291c7a 0x166c04b88ad1316 0x25c4c589471d32 0x16dc7418a049c7b)))) (q (q (q (w 0x399c7134e979012 0xd1474b8985140a 0x1bec31382af0806 0x262c745897d0d02) (w 0x1bd44184681812e 0x25c4c58e8b0d02 0x128c52b46819c7a 0x46408e80570a1a)) (q (w 0x66c0cc85ab0b52 0x1cfc51e8b7b037a 0x1e443c987991396 0x15a437044a382ee) (w 0x128c20f837514c6 0x256c4be89ed08b6 0x22b448c88d512fe 0x34342c1894707a2))) (q (q (w 0x222c04b898b0d02 0x21aa251c9311c7a 0x38f444584a30836 0x22b44a389191262) (w 0xed2251ce630837 0x17d474d450d82ee 0x3dc7138cbf0cfe 0x3a419283a716a2)) (q (w 0x1a445df86ff07fe 0x128c4c58e63140a 0xabc5984681812e 0x280c3488bbf0dfe) (w 0x128c4c586811cc6 0x106c4c344a3812e 0x2464498830b0622 0x21ac13d8e528837))))) (q (q (q (q (w 0x9ee456876b1232 0x9ec1e58e8b1315 0x25c20d84a3128e 0x8b4164427b9262) (w 0x246413d8e528947 0x1a060bb8ad684f7 0x46408e80570e0d 0x1c3c0bb8b7b037a)) (q (w 0x1d0438d819b052e 0xde41bb83b50f12 0x25fc4ad8421083e 0x160c4a3891911aa) (w 0x166c445868102ee 0x9ec4a38d79115a 0x25c4c589310836 0x15e4a388ad061a))) (q (q (w 0x334204bc5210369 0x1a4437f411984d6 0x107c1aa83b484f7 0x15e2068056852f) (w 0x235a186c5d50919 0x19bc72a441b87f6 0x3992290c2d707a6 0x27840a28d1508d2)) (q (w 0x28740dd8545014a 0x21ac7148a451952 0x8441a4839f1732 0x272c46a897f12b6) (w 0x28f43ca87370f22 0x75c1658b4d0f32 0xf4c1ba86bf1302 0x11a648c88ff128e)))) (q (q (q (w 0x9bc15c835b144d 0xa7c7318a891306 0x260423488d70556 0x24641ba82570d7e) (w 0x2d343c889df11fe 0x251c45681d70596 0x175626588c088d3 0x151437689e10c4e)) (q (w 0x2a5c74186e50d12 0xeca337c981130a 0x1d0615c868186b6 0x260c2f38e0b04ca) (w 0x1afc33786530a42 0x1fcc4168a3d08d2 0x1e4c3cc89df0f06 0x256c1658b4d0f22))) (q (q (w 0xf4c47f891912fe 0x251c45681d71316 0x1a242a28a4488d3 0x189c26586ed13c2) (w 0x261454b87ab0cd2 0x1b5c671476b9302 0x260c2f3803d0db2 0x20b451e876b0a42)) (q (w 0x1e4c3cc89810fe6 0x107c35f8e630f22 0x24644bf895b06ea 0x22b40eb83d311fe) (w 0x147c5b94831928e 0x1eac741887f0dca 0x280e4c08985152e 0x9944b580a915c9)))))))) (q (q (q (q (q (q (q (w 0x1a2437686271512 0x14844c185e7007a 0x1e4c72987f3105a 0x280c16b8b4d0f22) (w 0x11a441886bf1302 0x256c4be81d7140a 0xf4c47f891912fe 0x24c4456898b128e)) (q (w 0x1e0c3a0446980ae 0xd5c575452193be 0x14843c88a1506aa 0x12e4220474187a6) (w 0x25aa418c667157a 0x314c2d28487098a 0x1bbc1ae8627037e 0x1c6c3e083b30dda))) (q (q (w 0x1db43b98a47105a 0x6c22d2c6bf1302 0xfe40448ca303d6 0xb6446b888b1096) (w 0x2a5c2fa817102ee 0xd7c64085d91d1a 0x169415d82bf042a 0x39cc35f89810bce)) (q (w 0x179c01e86890d2a 0x262c02b88ff1262 0x1bb22d2c91908d2 0x280a50acdd518fa) (w 0x285431489850606 0x6fc1d281d51096 0x2874185835d10d6 0x2c0c416871b0766)))) (q (q (q (w 0x262c3b68773148e 0xe945014a278d7e 0x7e450e8e5510d6 0x1e243f487f70e36) (w 0x3a341d98d150f0e 0xb2c10d835f06b6 0x256c51382bb057e 0x1afc336898b11aa)) (q (w 0xcb426f8c70944f 0x235c3148b190cae 0xc0c17e82f7130a 0x289a52bc8d512fe) (w 0x23fc2d289831ce6 0x2464234893100ae 0x10b40f5884a8b4b 0x176454b86d705b2))) (q (q (w 0xaec15f82cb042a 0x32ec7254a279302 0x340c15588d704b6 0x21ac1d281e9085a) (w 0x289c3b9871b143a 0x11a402b88ff1232 0x39cc01e86951302 0x1afc02b88ff0bce)) (q (w 0x5f463d4a279232 0x298c63283b894c7 0xd7c1ad82170e1e 0xd740e04ad78436) (w 0x19dc2c043af875e 0x26142438e831c4a 0x7e411d8e550c26 0x345453187e90e1e))))) (q (q (q (q (w 0x23fc46a897f12b6 0x2bae0b889810cda 0x261412586290cad 0x754425830314ae) (w 0x2bac08e8361155e 0x10b416583af0772 0x287443583a503d2 0x2c0c38b871b100a)) (q (w 0x1dbc3b989df148e 0x256c56b82bf0eda 0x1b1447f88d512fe 0xf641e589190d7e) (w 0x39cc1ed888b07ae 0xf6c4458a271306 0x15c47f85a50796 0x47623489311316))) (q (q (w 0x11042f98dd719c5 0x260401e86931a8a 0x9bc4c186bf0bce 0x2464498811d04ca) (w 0x4764be805711fe 0x394a1d7ca630e1d 0x22b448c8a05023a 0xf6635f8918823b)) (q (w 0xb2c16b87ab1309 0x9bc30782b90c4e 0x11a62d885b51306 0x107629087910839) (w 0x1454290c6450881 0x261452287ab157a 0x9bc20e82cb05ae 0x2a1c34185e71306)))) (q (q (q (w 0x1696348830b06aa 0x179e48c85e7077d 0x261454b8cbb1489 0x1fdc15c846905ae) (w 0x9bc1d987870ee2 0x24642d285e71306 0x21aa234c6911302 0x30fc52287ab11ee)) (q (w 0xb2c16b8791130a 0x9bc1d9841d0f06 0x16942f383571306 0x2464498869108d2) (w 0x25f408e805711fe 0x107648c8e531302 0x28121dfc5b5077d 0x10764a383d9083a))) (q (q (w 0x394c234c59b04f5 0x28141e8888b0796 0x24644988947083a 0x6e4456441d823a) (w 0x106e1fb841a8b4b 0x387a38bcb61160d 0xb2c15e476f941e 0x289e73988fe91ef)) (q (w 0xfec20d85f51b91 0x16a405b85a68837 0x298451e8545057e 0x17cc3fd87f90dba) (w 0x11046ea82ab0562 0x12e428b86270c9a 0x106c37f8da90b06 0xe4c54386830b62)))))) (q (q (q (q (q (w 0x260c13786911302 0x37543138da8816f 0x106e34885b10836 0xfdc52bc5f31b99) (w 0x3dc50f83251c4e 0x1e1c3fb841b0cfe 0x9bc348830b0766 0x24c408e83bf1306)) (q (w 0x1a0254bc05711fe 0x2dc20d87fb0e3a 0x260c1378a97150e 0xf644c08919077e) (w 0x23fc08e897d083a 0x1a06502893100ae 0x394a54bc6271b05 0x1c42340c9190d02))) (q (q (w 0x81445680a50142 0xafc15c82cf05a6 0x261446a897f12b6 0x3dc1924ad78726) (w 0x1934543867f0422 0x9ec4c184b90836 0x24c41df86911b52 0x1a041e5805711fe)) (q (w 0x281420e811d0726 0x10b207bc3d91302 0x22b471483a503da 0xaec16582d91096) (w 0xd6c05b441b8b4a 0x2b5a2d2ce530616 0xd84192833301b2 0x1934108877f016e)))) (q (q (q (w 0x106c6d4827b0972 0x1c744be85a50772 0x29842f3898304de 0x246472980f70ff6) (w 0x4741ec8393130a 0x107434083cb140a 0x2de498805711fe 0xf940bd81790e21)) (q (w 0xd8610287550f1a 0x85c1b083d50d35 0x16941dc80b70436 0x9bc326871d051a) (w 0x3dc4c184b90ff6 0x179c3488da904f6 0xf6450283931ca6 0x24c446a897f12b6))) (q (q (w 0x1b9c02b88ff1232 0x107420b897d023a 0x199a02bc6810796 0x1a5c73a40b78c72) (w 0x38a445640f78b6a 0xd8628e8830823b 0x15a1ecc9f50575 0x31cc51b43e58826)) (q (w 0x2d3c24784930882 0x289c0de8171182e 0x106e4fe80571cde 0xafc264826f0919) (w 0x34543d88023004a 0x6fc7328a6f02fe 0x25ac0548b91037a 0x28f436385890b0a))))) (q (q (q (q (w 0x1e644e589df1516 0x256c0eb841f0f22 0xf4c4be88d512fe 0xf9447f89891262) (w 0x349220ec8ad1316 0x2d345c885a59cbe 0x7da2f3c7910faa 0x9bc50583b3059a)) (q (w 0x6fc0de898301be 0x272c4ef87830836 0x39f44b580a90bce 0xd4c46a897f12b6) (w 0x19b41c1838700ae 0xf94363858311fe 0x262445681d7083a 0x262c4be893107a6))) (q (q (w 0x261c35789888837 0x235a20dc41b083b 0x1d622f3c38f072e 0x13e45e6464d8872) (w 0x17ec2fc844111ae 0x199c334863d0c76 0x1a4c69586e08d03 0x1d5c3e6855a8d37)) (q (w 0x374c58586108eab 0x1e443f9826f0c52 0x1dfe1e982d70842 0x18842c186271625) (w 0x274c0de8265182e 0xf4c21087911396 0x1324243897d03ae 0x48c10c85cd0702)))) (q (q (q (w 0x8c00287350eb2 0x2a2c0de82bd02fa 0x9b413389cb13be 0x10845728a2f0f22) (w 0x2a446a897f12b6 0x75c1f288ff12d6 0x106c362866d115a 0xd4c4be898b07a6)) (q (w 0x1dea3c6c93100ae 0x151428e85ad13ce 0x13e434183630dc2 0x139427384410d26) (w 0xb54340884b0996 0xf9447f878d0596 0xf4c20d88ad03ae 0x24c402b897d1316))) (q (q (w 0x31346518bac8d03 0x5dc31385cb1116 0x6f415f8a150ed6 0x277c3f9882d147a) (w 0x1e443c987991396 0x194c1ba8363083e 0x260c1378ae50596 0x23fc4b580a90d02)) (q (w 0x106c45681d707ca 0x15c4be898b07a6 0x192459f43639262 0x294a2e5c6670cd2) (w 0x172e2e5878d89ca 0x16dc5dd88d70d36 0x293c1b18a030b8a 0xb2c32980570836))))))) (q (q (q (q (q (q (w 0x212c0eb83d315ca 0x1a044c1826f1442 0x2a4498897d1316 0xf9447f88ad12d6) (w 0x39c44098dbe86c7 0x272c5458a3d037a 0xb5c21087910f32 0x25ac0548363130a)) (q (w 0x22b40eb83e511fe 0x24c44be898b07a6 0xf9613783b286c7 0x212c18082fb11ad) (w 0x1a061658ae5013e 0xedc1d980e31741 0x28f435b876a8d37 0x25f43c98799105a))) (q (q (w 0x104c47f476b87a6 0x22406947cd80ae 0x16e42c18c329063 0x5dc4458d950362) (w 0x7c404d81bd02e2 0xa7c15382a91096 0x15c1cc85e705f6 0x22b43e683630836)) (q (w 0xb2c21087911396 0x25f4498898b07a6 0x1adc33741f1928e 0x1e644168a3d03e2) (w 0x25f416584210f26 0x106c498898b07a6 0x22b44a38363130e 0x1adc4c041f1930a)))) (q (q (q (w 0x15c2f3863d0f56 0x23fe1b189870836 0x23fc4e9cab91405 0xd8c20d898503e2) (w 0x39cc73841f1928e 0x204e40981bc91ff 0x23fc4b580a91b7e 0x1e644e58a8b147a)) (q (w 0x7c416b84210f22 0x24c44c583d312fa 0x7c645689470f9a 0xbec505809b1095) (w 0x1e443b589df0596 0x15c1ba85e7083e 0x106c498898b07a6 0x1dae4c28363130e))) (q (q (w 0x2ae44168a3d0cdd 0x25f421087930f32 0xb2c4e9466f87a6 0x106c4c5876b0cde) (w 0x1f34498898306c6 0x22b40f889830efe 0x25f4498897f12b6 0x396c4a387cd1316)) (q (w 0x25aa0f8c97d128e 0xd1437e43639b3a 0x106a337c6990837 0x2af43dd441b8692) (w 0x1dae3488a790cfe 0x30da4e9c6af130d 0x29e4713827b08fe 0x1c042c1836293cf))))) (q (q (q (q (w 0x235c17d82a71096 0x1adc51e89870cde 0xb2c12b84230f32 0x368a1b1c63906ea) (w 0x18e44c08363159a 0x235c1538d8c86c7 0x18e420d82571a06 0xa847378afa8cdf)) (q (w 0x313410f8db511ae 0x18e41b1841b0cde 0x178c4734363856a 0x2afc16b89891302) (w 0xd8c4c289f30f2e 0x34d220dc37512fa 0xd141c686ff050e 0x97c5db42878692))) (q (q (w 0x8547218a8884bf 0x97c46b86050c82 0xa1c4e980570b6a 0x1e644ef8a3d0836) (w 0x261416b89f30f22 0x25f402b837506c6 0x1340b5425f9312 0x272c5bd89ed021a)) (q (w 0x1084445886b0f22 0x3a41a588ad08da 0x24c434c86fd0796 0x2bea074c583041e) (w 0xb2c07485b919ca 0x8440208ab5060a 0x262415a897d041e 0x2ccc31c894704be)))) (q (q (q (w 0x1312074c7cd03e2 0x16444b5849b013e 0x16ac2d685550aa2 0x1e443cc8a8b147a) (w 0xf2c20184210326 0x251c4be897f12b6 0x5ae26581f10dce 0x1c042c1842b1aed)) (q (w 0x212c51484cb02d6 0x24c446b830104b6 0x7c431c894712fa 0x135c215425f8596) (w 0x160c2cd888b12d6 0xa9c17d87011096 0x25f449882cb04be 0x1f340f88639128e))) (q (q (w 0x212c16a816a84bf 0x202434b844109ca 0x8346da8403186e 0x97c05b8ab5189a) (w 0x7c431c89471312 0x36320b5c0e90f9a 0x187403b82890542 0x3a40b585b915f6)) (q (w 0x7c431c87cd056a 0x3a618b8c5a80ef 0x139c583416b8b6a 0x18e418289ed04bf) (w 0x83c10880411d26 0x7c431c87cd056a 0x235c1508db4850f 0x340c544821f189a)))))) (q (q (q (q (q (w 0x1dc14389d30c72 0x7c43e68989056a 0xa1e2c186fe80ef 0x1e444ef8e590bc9) (w 0x15c1a9897f12b6 0x3da1a5c5c50c0e 0x30dc38086ff0c7e 0x10841e583d11116)) (q (w 0x235c1138c810696 0x16d416b86e71262 0x3a4207bc05702d6 0x16a469484db09be) (w 0x160c51e87910da2 0xae4380877313be 0x2a2410a82650542 0x3dc10686410c0a))) (q (q (w 0x23544bf895b0b6a 0x261416b89891262 0x25f403b89fd13a6 0x26243e681f1128e) (w 0x13043d9848a80ef 0x16b4309875f0932 0x1fcc6e98a3d1cda 0x1e641c386cf13be)) (q (w 0x108457287610f22 0xd4c46a895b0796 0x3de498826f00ae 0x28f421186cf0b51) (w 0x37543fd87f90f36 0x1bf437f86270b06 0x1a6407485b101ee 0x3de33680571262)))) (q (q (q (w 0x28f42d683651ba9 0x1e443cc86cf0fe6 0x18da0b5c4210ec2 0xd2e6ea8613093a) (w 0x1d7c736876d1606 0xf3c38a87511002 0x89c2ec85b102d6 0x3dc46b823b0be2)) (q (w 0x23544bf895b1cae 0x2624373897d06a6 0x15c2e2893104de 0x1a6a07bc66d0ca6) (w 0x1d843c883870f06 0x1c020b5c26f0842 0x5ac1e583d11aee 0x19b407b828d0c8e))) (q (q (w 0xd4c46a897f12b6 0x1714498898900ae 0x7da07bc98913a6 0x5e61d983b702f2) (w 0x5e43c387f70695 0x1c542d8888b1002 0x25fc19680e907fe 0x1b9c02b835311aa)) (q (w 0x5e6336893104de 0x1fec131879b193d 0x115c2d88dd5008a 0x17642ee862716c2) (w 0x17c411386630cd2 0x17bc2738668808b 0x1bfc3228b2c8697 0x1a640bc86830dfa))))) (q (q (q (q (w 0x24c402288d7062e 0x5e61a5865300ae 0x1bfc32286970881 0xf444458c370e02) (w 0x1dbc33343638796 0x24c41b181790c8e 0xb3442589d30696 0x3dc16582d505a2)) (q (w 0x3de4fe89831312 0x1d8431686cd0cad 0x1e5c3578abf02d6 0x1c020b5c2d70842) (w 0x108c31386cf1a6a 0x2c0c51e87911baa 0x39b43b6877313be 0x1d443f4875f03f2))) (q (q (w 0x5e6336826f0e2a 0x108c1b1ce590a25 0xf2c16b8179070e 0x17140b583cd079e) (w 0x15c1a98989130a 0x256c4bf88d51262 0x260c4fe80f713a6 0x25f44a3898900ee)) (q (w 0x2da03bc7cd03e2 0x16ac2f384cb054e 0x1e642a28a3d14f2 0xf2c2c184211682) (w 0x18e402b8da9177e 0x242207bc9811572 0x2dc626884b09ca 0x18e407b82cb05aa)))) (q (q (q (w 0x1e0c5cb8a8681ef 0x5ae21087911572 0x1a444f384450bcd 0xf2c1e8888b1572) (w 0x9bc02b816b02f3 0xdd451243659262 0x24c4543876b0616 0xb2c498826f1572)) (q (w 0x260c2db817906ca 0x15c498898101ee 0x1b944f5862081ef 0xa9c34085e704ca) (w 0x275a0bcc96b0796 0x160c70285ab06ea 0x1a740bc87011b6a 0x368c2658ceb0596))) (q (q (w 0x17b460786391452 0x20620bcc05701ee 0x176438985bb0cda 0xecc10a801f01c6) (w 0x1e0c6e982b9076e 0x1084572879113be 0x235a1b2c26f0b8a 0x1eac4258647008a)) (q (w 0x256c1b282cb05aa 0x1b141a9893111aa 0x260c02b85ed181e 0x191c6258bbc808b) (w 0x16ec5dc85d711ae 0xf2c1e8888b08d2 0x17b46078179008a 0x15c4be893101ee))))))))) (q (q (q (q (q (q (q (q (w 0x160c3138bbe808b 0x15142f08b410cae 0x39aa07bca791c4e 0x179c3208bbf0b06) (w 0x260435b898701ee 0x1e5c55f898500ae 0xf2c2108799147a 0x39642d6417992fa)) (q (w 0xad41838cd70a8a 0xf2c2108799147a 0x1144c282d702f2 0x251c4be81f10f9a) (w 0x212a20dc05700ee 0x2c3c5a1856d0096 0x17741318545167a 0x25f42fa822719ae))) (q (q (w 0x1a7c2f98db0888b 0x106c22288d7181e 0xf2c2108799147a 0x1144c282d702f2) (w 0x179c4a381f10f9a 0x195a0bcc05700ee 0x5e431386f51676 0x1e5c55f80570bce)) (q (w 0x261416b83cb0842 0x1f340f88077008a 0x23fc4564179928e 0x1e445458179158a) (w 0xb5c4be83cb0842 0x251c03b8045130a 0x261a0bcc1f10f9a 0x1e5c35b8abf01ee)))) (q (q (q (w 0x279c55b40f78842 0x179c07b83d11116 0x260402b897d1262 0x19046d48ab881ef) (w 0x261416b898101ee 0x151466b40f7808a 0x1a7c2c188d70b52 0x25f220dc6fd0e02)) (q (w 0x11cc2ee444586c6 0x17cc1138cd70983 0x1c0434f89ed11ae 0x15b2289c0570dfa) (w 0x1a7465f82270982 0x303c36f86e511ae 0x30dc58644c18bce 0x13042f985e58882))) (q (q (w 0xf4444585130c7e 0x15c49884450842 0xb5c1b18420888b 0x111432087011af2) (w 0x25f4498817901ee 0x1dc022898505ae 0x3de3e6894703e2 0x5ae4c085b702d5)) (q (w 0x184c31584d50915 0x178433986570cb6 0x5ac2e283650f4a 0x38c388870d0f6a) (w 0xae41db83b3003e 0x1e0c3f98dd3157e 0x2b943c8879713be 0x23544ad83cb0842))))) (q (q (q (q (w 0xb5c02b86c506a6 0x5e6498898304de 0xf4444584691571 0x261416b898102d6) (w 0x106a0b5c98304de 0x2afc51e86570c4e 0xd943cb87990bc2 0xd4c46a895b0842)) (q (w 0x24c44c182d70d8a 0x3a121b1c05702f2 0x30dc2a287050c4e 0x1a7c2f085f30dc2) (w 0x16ec5dc88d7181e 0xd8c1e8888b08d2 0x26140bc816b0bce 0x24c44be8057008a))) (q (q (w 0x19cc245861286c7 0x1c4438687a50f6a 0x7c071862b09aa 0xedc1d986570cb6) (w 0x1fcc6e98abf0572 0x1e5c2f089df0f06 0x108457283650f22 0x7e2e2826f05ae)) (q (w 0x108c1ba8cbb0dc9 0x85415c89df0f22 0x1144c282d70bb2 0x38c2f98c3881c7) (w 0x195c3cf8e6881c7 0x28f43c888050846 0x17921b2c77313be 0xd9415c82151902)))) (q (q (q (w 0x16ec07186270c96 0xf441e6888b08d2 0x17141b1828d003e 0x260c137817902d6) (w 0x1144c282d701ee 0x256c3e680770d8a 0xd4c49888d512fe 0x7c44a3897d00ae)) (q (w 0x11612f8c38803f 0xe642f985690dc9 0x25f472d801e80ef 0x8c531401f928e) (w 0x3de5818dd481c7 0x6d20b5c3210fb1 0x21fc33141798112 0x1acc35c89bc83e3))) (q (q (w 0xd8e4f285ac84bf 0x17721b2c09d12f1 0x36fc4bc441b8886 0x1c3439d8180888b) (w 0x6fc4fa82be88d3 0xf8e6f383e28917 0x2222260c09b145d 0x125c220451387c2)) (q (w 0xabc15387aa8ad3 0x130616a84c08bcb 0x179e48f85ed1245 0x2142241c48300a1) (w 0x18ae584884909aa 0x36ca316c5f50bb9 0x11fc2b6466f8d82 0x1a0637086df0a3a)))))) (q (q (q (q (q (w 0x2182368cd0f1145 0x2192382caef1a0a 0x106a1bfcaef06fe 0x45c42d441b842a) (w 0x6fa08bc52b1c52 0x1cee08a870d8152 0x1b823b0c00f1c35 0x20923b5c69f073e)) (q (w 0x2b923b7c2fb0602 0x1d2a3d9c2d5013e 0xb5c5d347cd95be 0x1fa624986208fb3) (w 0x20663ec8b451b7d 0x13aa43fc2d70891 0xf844dd488b8966 0x28fc4f948d5912a))) (q (q (w 0x161c3d448e79b7e 0x1e041c548ff8b16 0xade15b83b69263 0x25fe3cc87890842) (w 0x262644086b51131 0x1b9200dc7230035 0x128460447238bda 0x20c2250c6eb0dde)) (q (w 0x2240d8483185f6 0x275e26580d693a7 0x225a4f2c3dd1cc9 0xf2c15949f58b1a) (w 0x28566f086e09407 0x6b24e9c40113a5 0x592510c595020a 0x6144694a258206)))) (q (q (q (w 0xd342014a278312 0x2bc44d94a378df6 0xd5c1ac8e4c94a7 0x1e441af871e956b) (w 0x2ade2f886688e3f 0x336a562c6af12ed 0x1ccc0914acd872a 0x291c3c8829695af)) (q (w 0x349214bc7471396 0xcdc3764aeb865a 0x2bc603f80ce866f 0x1072583cdbf1245) (w 0x1aec480441d84be 0x1a5437049018d7e 0x18a44ba4b09873e 0x28fc6df4b0b92e6))) (q (q (w 0x2996532898a961b 0x205a587c66f1d11 0x205e007800b0022 0x2c4e1d385f50dbd) (w 0x2ae44c086b91351 0x2cb635888b29303 0x444054b319176 0x366a599c00f0016)) (q (w 0x6b259ec663055e 0x33259fc405055a 0x5560aa8cbf0106 0x1b7a5b0cd571181) (w 0x72c4424b978d2a 0x2e8632288c09733 0x1d825d3c73114dd 0x447114bb7853e))))) (q (q (q (q (w 0x302666a800b001e 0x30e635d86b7123d 0x2de661c8b791249 0x36ea629c1cb1105) (w 0x1ad46a14c5b85f2 0x31961cd83a10722 0x31ce0e581d51075 0x31ee1fd83f71a85)) (q (w 0x31f610883f71b55 0x20da668ce0d116d 0x270444c88bb02ee 0x290445e4cdb927e) (w 0x24ec13789ae9483 0x24a435a89c099c7 0x31cc6a8883c99cb 0x24bc05488a498e7))) (q (q (w 0x341635b89a49a07 0x228a686c1cb16f5 0x1ad449f49019202 0x189c59b4d0f9222) (w 0x71c4464b3784ca 0x34a63598978838f 0x2192695c493040d 0x216a6a8c1d703a2)) (q (w 0x26e26bbc1d703c6 0x21ba6bcc9230d6a 0x21626c1c8610d7e 0x21e26cec1d10396) (w 0x36766ce885b03b2 0x36c6434855912f1 0x4f26d9c559127d 0x339a09ec74f0e5e)))) (q (q (q (w 0x36cc4314dc9871e 0x374e2c688989b67 0x3786444858d12f5 0x379e4dd858d1129) (w 0x235a6e9cdd31381 0x13544ea48d78d66 0x27562d485ab1b62 0x36c60ea81e110b5)) (q (w 0x36c441e81d11071 0x34a6694896a9073 0x262e4c586bd1359 0x1bc26d8cb0b12f5) (w 0x10b2702c97b1616 0x2a1a705c1eb05ee 0x18e467e4e0d904a 0x386e2b0860099fb))) (q (q (w 0x199a705c3f91c15 0x1ac449f4e1f895e 0x10fc2b74e23926e 0x4bc09882009c7b) (w 0x1abc35889a89c87 0x31ae1fc8c6a9caf 0x26f266dccdb1365 0x1abc42a4e598d6e)) (q (w 0x25dc26b88529cb7 0x270406d88989cc7 0x24fc4b388ed1342 0x250413789b49ccf) (w 0x160c6dc8dd2936b 0x39644d54e698926 0x13541b14e599cae 0x39ae35789b886c7))))))) (q (q (q (q (q (q (w 0x269a562cac512f1 0x1adc4bb4e6f8d6e 0x7ac2164e7192e2 0x2c6ed4e7387d2) (w 0x37f42a14ddb801e 0x110c5e84dfd8a7e 0xbfc2f88d9a97a3 0x30bc45b4e75841a)) (q (w 0x7a4635842c985f 0x3a160c481aa9cfb 0x61440d4e8980fe 0x3a4605980d29d17) (w 0x338201dc03b0469 0x286c15d4ce185b2 0x3a4e35c88ac9437 0x20ee41d84e11129))) (q (q (w 0x14a74bc6b11365 0x11f606680d308fa 0x45a4e2c2b51389 0xe94632411786a6) (w 0x384e1078e1298cb 0x3632638c5bf18e1 0x17046034d8d8422 0x31062e08c40980f)) (q (w 0x130231ac5c10c69 0x74c72844c183a6 0x36e0e580da9ca3 0x304a09ec1cd0279) (w 0xbec2e54c1388f2 0x2e760ef8b9c8b97 0x13120aac15102a9 0xa943b04e9989ae)))) (q (q (q (w 0x212c3598854854b 0x235e46b8d429d37 0x92274ec6291321 0x1a1c2bd85770642) (w 0x3a861fa8e209d3f 0x369a751c1c516f5 0x71c4574ea581e2 0x22320e3cc73109a)) (q (w 0x110c60141c5838a 0x31ce04d88b69807 0x350a733ce67132d 0x1ac44c74ea79ad2) (w 0x3aae27e85769d53 0x2f52756c3db0a19 0x13f474f8eaf907e 0x283650688b49d3f))) (q (q (w 0x34da758c2650765 0x147c6fe4d3783fa 0x2f14190812f0d06 0x4bc53d43218a02) (w 0x35960978d649d67 0x229a75ac6b10fc9 0xafa6a8cd511aee 0x15ea43fc2b910fe)) (q (w 0x160c44884fd0312 0xf4c16b846d0d1e 0x26b44a689a710de 0xc8475a8e230d62) (w 0x27f472c840b0216 0x2742190c413081e 0xc8619089d18d62 0x253275ac3d31279))))) (q (q (q (q (w 0x13f46b14eb78d62 0x2cb275cc9fb025a 0x3ae472c4b2d83ae 0x1ac44d343218642) (w 0x3aee26a89449d73 0x1082381c6270e05 0x6344054d7d9afa 0x11241b14ebd831e)) (q (w 0x1e6c4f94363928a 0x307660e865a9d7f 0x30743f086cd1d7d 0x27ca75fc2d70b5a) (w 0x1b3c32d8ec18e32 0x2d02761c2d70d96 0x3b162c1859b1542 0x15f42438acb12e1))) (q (q (w 0x3b0a763c2d71d8a 0x3b1c764c97109aa 0x102c75b86b11166 0x3b1e207810b0642) (w 0x3b1c596cb2d1d6d 0x79c0b24ec78816 0x14fc00f4ecb81fe 0x229a766c5450a96)) (q (w 0x13f472b4b999732 0xb5c762857713f6 0x3b1c75b86b100ea 0xc84085840b081e) (w 0x3adc08586b11d92 0x358c4fd43218816 0x1ac43f280ed01ea 0x21e2190c3211d8e)))) (q (q (q (w 0xc840eb81df0312 0x3b162058ec71d6e 0x3b143f1818510f1 0x3adc19081d703be) (w 0x25d2190c40b1d8e 0xc8475c4ec58152 0x21bc550846c8643 0x15ec09685830b36)) (q (w 0x2e0a236c4fd1c62 0x1b3432d4b83850a 0x13d434146cd8846 0x3b260f381aa9d8f) (w 0x21e2190c4130641 0x2e665cc81df03ae 0x22aa767c1d70fc5 0x15ea768c94503ae))) (q (q (w 0x75c4594ed38b36 0x3b3c4664ed5929a 0x5a457181649d9f 0x28f4734844495c7) (w 0x2d343bf87991366 0xb5c4d089671382 0x39a652983b6888b 0x22ec26a80a91c5d)) (q (w 0x121c249897914a6 0xb5c4fe8e59162e 0x255420789b9121a 0x38c2717c3210816) (w 0x27f472c8ed7825e 0x104c1908e2f1036 0xcde19b841e9c5f 0xb5c486c4131219)))))) (q (q (q (q (q (w 0x3b6e0c78e2e9db3 0x299c686810d16a5 0x39643c884fd1396 0x26e416b84450842) (w 0x22ec486889907a2 0x3b6c49f89fd0312 0x102c190895500ea 0x358c4fe44459c5e)) (q (w 0x206c486c0ed01ea 0x11167178321088a 0x1114717c1d71175 0xc86205832112aa) (w 0x2b1a222c3d30d8d 0x7f410581ff15f6 0xa8467e4ac78402 0x34642d24edb95f6))) (q (q (w 0x346626b88448b4b 0x34ba11acab30469 0x13f44fe43438686 0x26b2697ce590af6) (w 0x388c358894d088a 0x102c6978583081e 0x3b761658b4c9a5f 0x27ec358846d1299)) (q (w 0x102c72c8d2f081e 0x255c2c6888488db 0x3b7e1a284029a5f 0x3b8607980f50d0d) (w 0x1f843a781bb1661 0x43409689d10b52 0x3a7c2c18597163e 0x7fc03a81890aee)))) (q (q (q (w 0x27f427e8d6716ba 0x39642db8ee102e2 0x14745c049d188da 0x15dc2d0843d16bb) (w 0x18e431d89fd09fa 0x1d403981890c42 0x2744190846d158e 0x2cb4236890d1cb2)) (q (w 0x1454220446d8816 0x274634b8ec6921b 0x1602342c3170d09 0x12442bb4b2d8a72) (w 0x12440c7857c9d3f 0x2bf627f8afc9d8f 0x195a74fce9f1649 0x3ab44974ee385ae))) (q (q (w 0x1772772c8ab1112 0x3b9e227825584aa 0x124c2bb4ee98bde 0x3b46b74eeb964a) (w 0x9bc3094d6f801a 0x45e08b811c9ddb 0x2acc161802d0461 0x17bc33485dd090a)) (q (w 0x10fc27c8b24805b 0x34de1048d36823b 0x3bbe0fd82070c09 0x24a69bc2011a6d) (w 0x24e06780d50552 0x2942154c3e11629 0x17b465d4ef19af6 0x17641278a4e9de7))))) (q (q (q (q (w 0x1b9277ace250bda 0x2ecc2f686a10752 0x11c429d4ef7948a 0x3bee0b883b49df3) (w 0x2442084c0eb0211 0x3bf649489231552 0x15021bfc37f1225 0x25c277fc0350062)) (q (w 0x2532780c9790d62 0x22ba781c9130d7e 0x20e641c886d1c56 0x253a715ced112d9) (w 0x2122768c99103ae 0x7964b6894503ca 0xaf2768ced11169 0x44c4e7441b8836))) (q (q (w 0x1a5452249cf9c8e 0x20a625988289e0b 0x2552669c5fb19a5 0x1afc48b4eb79d6e) (w 0x3bc4104f0792e2 0x1b742e7867e9043 0x7440898e3a9e13 0x36b66d688b69e17)) (q (w 0x3c364d386bf1245 0x264a787c6bf1085 0xa243104e9d9d3a 0x3c4e2058a809e23) (w 0x24a2394c7290fd9 0x3a5c4d247ed8d7e 0x3c562288b4a9d2f 0x2e644a48e3f1119)))) (q (q (q (w 0x358407786869733 0xbd41a54e3f8a7e 0x3ae675c89b89e2f 0x3c6607f812702cd) (w 0x322a78dc6391899 0x1afc48d4c8b8262 0xc9450f86189e3b 0x27de4fb8950943f)) (q (w 0x25ea78fc6bf1101 0xdec49145138a26 0x28e47224f2190e2 0x2f6e26b8bda9473) (w 0x3c8e17d83011191 0x183a78ecf1d131d 0x3c964bd89731616 0x177a316c2230c59))) (q (q (w 0x2662793c455045a 0x28e458a4f299d3a 0x3cae095856e9473 0xa0a5edc1d517b5) (w 0x2d72141c4b9095a 0x4345d845178a2e 0x2d7626a8e3b1b7e 0x2ec604e82e3154d)) (q (w 0x3cb644a81df1325 0x246a717ce2f132d 0x1d3c3fd4d019a02 0x3cc631c8db49e5f) (w 0x1982706cdbb1c19 0x61c0d54f338bf6 0x3cde2f08c249e6b 0x3ce635a86bb1379)))))))) (q (q (q (q (q (q (w 0x249479dc6af124d 0x399c45d4f3d9e72 0x17b43238cf89ccf 0x33ca67cc7ab1d06) (w 0xe744814cf38bf6 0xe8c67d8cf29207 0x33ce1c9820f0bf6 0x45e71481171145)) (q (w 0x33ee44883db126d 0x31c279fc09d037d 0x3d0632d86590536 0x3c2c7a1c40d0215) (w 0x265463a887312ee 0x2e327a2c35303da 0x278c50e4b8d8bc2 0x27cc38f8aa693c7))) (q (q (w 0x75c4ca4f4785ae 0xb5c55a8f469e93 0x1d3c3864f478152 0x1dd432d835f101e) (w 0x214c6ef82d91e97 0x26527a6c9770152 0x2a47a54f4f89aa 0x26fc2c68b5c9e97)) (q (w 0x382c1fd8995112e 0xb2c216834d1812 0x3d340f68f4f1e96 0x1b8472589770152) (w 0x1c8c4db8c850bc2 0x2de47298565074a 0xeba5aecf3906a6 0x1d3c15d81c104ce)))) (q (q (q (w 0x86c407832d14c2 0x196c604835f042e 0x267c16582f70eea 0x2a41a988e912ca) (w 0x72c44b41c192ee 0xd346048e0b132a 0x102449e81c1085a 0x3d3c64285e10dc2)) (q (w 0x392c63a8b5d0386 0x2de41d28723136e 0x25dc79c856506a6 0x7544ca42179ca6) (w 0x31d45ae821710a6 0x393a10bcf4306a6 0x6fc387817502e6 0x5ce1ac83770376))) (q (q (w 0x86e1ae835915b1 0x2a8c0bb829716f6 0x3cfa1aec93d112e 0x309c40783590e9e) (w 0x214c6ef82e30afe 0x104463a835d03ce 0x1c8c37289b70bc2 0x15944bb835316f2)) (q (w 0x85c4a98f391ca6 0x308c4df43778386 0x11043e185b30f36 0x110c22784f3098e) (w 0xd4c5bc85410a7e 0x3ce4729856512ee 0x24f21d7c21712a6 0x5c41d7857f8822))))) (q (q (q (q (w 0xebe4bb809d17d6 0x117c24d85090ea9 0x131c26289e10b56 0x1d2c4e587bf0faa) (w 0x398c63a809d075e 0x267c0f3899510a6 0x1b0435a835312ca 0x85c4a9813912ee)) (q (w 0x10441ae43af8386 0x2b6610b89530b67 0x56460483af1172 0xddc1ba839f029e) (w 0xd4c5bc8cc10386 0x53e79c8e530aca 0x566553871f0845 0x302431e87ab0596))) (q (q (w 0x38941a483750b76 0x3d1c4db8a450e46 0x53c4858c750152 0x25dc1a98b791982) (w 0x254c79c8e530aca 0x131a0a7c1c3042e 0x1df40b943779806 0x6a0b9c3790b1a)) (q (w 0x1cac3df87d50ea2 0x28bc3a589cb07be 0x6e04e82e31e7e 0xa84401806d0591) (w 0xebe0d681b501ea 0x56c40180ab0199 0x33a43f043df81d6 0x160c2b985ab0356)))) (q (q (q (w 0x214c04483df075e 0x8dc61382cb05c6 0x159456c86dd0bc2 0x42c26a814f1ca6) (w 0x25dc10b89531e8e 0x3ce41d38c0906ea 0x159465a89b706a6 0x31d479c8b791ca6)) (q (w 0x1b8437386ab06a6 0x14fc2a08c890d56 0x2de472985650dce 0x1b8211bc3531e72) (w 0x8dc1cf8169069e 0x53c79c8e530aca 0x107c58689b6846f 0xd4c5bc8f391952))) (q (q (w 0x21445f43af92ee 0xf7e2c1858d112e 0x225c49e80851e69 0xebc1e583e107a6) (w 0xe9c0a58c0907be 0x3ce41a98375073e 0x200c0a7821712a6 0x394c11b812b024e)) (q (w 0xf7e1e9857e874f 0xebc42983790035 0x6bc0d5858300fe 0x53c09c88e9133e) (w 0x3d1c08583df021a 0x31d45bc8723136e 0x49c40183a712ee 0x85c4a982370256)))))) (q (q (q (q (q (w 0xd4c79c8e530aca 0xde603f81ac8037 0x1b8c2f980511946 0x49c401801b069a) (w 0xd4c5bc82370256 0x1864081832d041e 0x394c2b283a7029e 0x49c40181891e72)) (q (w 0x6e72982370256 0x1f6c31882dd15bd 0x16341d78dbf02e6 0x13544748965133e) (w 0x20b45e5417392ee 0x42c1ef8dbf0fae 0x2de439189b71e8e 0x254c1d3897718ea))) (q (q (w 0x3ce47298565042e 0xbb460443af86a6 0x6b40a480cd05ce 0x28ba38fc07f0156) (w 0x1c7c429809d05c6 0x6c1d785830312 0x42c1ef8173112e 0xe9c39189b71e8e)) (q (w 0x434093812b1006 0x15944bb8b79046e 0x85c4a98f391ca6 0x26541a98c75029e) (w 0x166c2d982308037 0x330410b89531e2a 0x17742b2801b137e 0x113c63a8f390be6)))) (q (q (q (w 0xd4c21d8e5316f2 0x53e00d89bf13da 0x110432585e50e01 0x291434f869d1812) (w 0x5ce1a98b791e72 0x302420083f106b9 0xd4c38086fb069a 0x53c10b8953046f)) (q (w 0x26fc1a98b791982 0x394c79c85650036 0x192c3208906874f 0x30240a78173074e) (w 0x6c4df8cc10ed6 0x394c2b2835316f2 0x190411b41739e72 0x254c0b984fb0b76))) (q (q (w 0x1dac604814f042e 0x2de400d89bf1982 0x3ce4729856506a6 0x3d2463a401b9172) (w 0xd4c10b89530036 0x155c4f289be8037 0x16ac4f08a450d3a 0x12d42658bdd0882)) (q (w 0xd2c3d586691c8e 0xb2c16887910faa 0x2a9c42989cb0bda 0x2a4728870d136e) (w 0x23a44b2899f1e8e 0xd4c5bc8e531e72 0x73c1bd811312ee 0x53e4ca801b10e6))))) (q (q (q (w 0x30405f80e71b5d 0x1044164835d080a 0xea431e86170446 0x1a7435085190b76) (w 0x291439185231dee 0x19a425a8bdd0882 0x17b478b82f50f56 0x73c20b8e531e72)) (q (w 0x53c085801b10e6 0x2fe1a98b7918ea 0x3ec0ca81b3112d 0x1ce472381430796) (w 0x12dc0b887e10f36 0x2f744e48b890b5a 0x44c7298f390a8a 0x6c43981cf06f6))) (q (w 0xfc07e81408183 0x1ea43928b930e26 0x28c05385530aae 0x1cdc51e8a1d13c2) (w 0x1e443ca87991396 0x13540e7837b0226 0xe785c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,297137347494770285183347638311),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(13,133051175551031),(15,117660630597718),(16,827042477460455760500823244872),(20,515043509127709532471063355532),(22,72846304000435343800713398),(29,1035937327380496551),(30,9187577560622870315190),(32,1139543212648267957),(34,76473450484245341574242449),(43,117660227911766),(59,1121523314298642585),(61,12953460790),(70,76472122120488911333630093),(72,544755279439118145865691332752),(73,515044717463179285298995609736),(75,66498926925102680015872140),(87,11678122127),(88,9335146994218279608473),(91,1139543212648169648),(95,8929309578907863228471),(96,4908880453231334467040869869871135),(100,1139545409590984885),(109,2535548817783202240660741470543901),(113,963137300016940955029874106391),(114,534854176828936409132123234440),(115,240211040069091508527036389284981340054211652401438736),(116,1139544311555612853),(123,15385071005063971299375),(131,100059182276625),(132,954879131560116373),(133,1425454),(139,117659959230487),(140,17780452848009533727295386665674227718),(142,133606368051413),(158,1072082975572320985181528924174),(167,8928737577770762493983),(170,616559730283776518244101374091),(172,160949132097932087276167487502),(176,111225787599529900205940815),(177,139103993348301),(181,133605830877331),(188,66497856833787026402869393),(224,22107364527489397352131483671488258625182770782239),(226,702614320642777113),(227,10470162465),(237,11806208973588706598929),(238,139104395567134),(242,105562780581921),(248,76171514199765411257778348),(251,282280554095039643588122443794),(252,194621209362531),(253,91819019944070),(254,94018043199622),(255,98416089710726),(256,124804368777350),(258,14905419600110310195234),(259,92918531571846),(260,95117554827398),(261,99515601338502),(265,1090000867430719627),(268,2089335797133173826439968242941962),(269,19647258443769185967489047),(271,9335137998015349260457),(272,10847144912192706764806),(280,819750800968704134),(281,134156727894231),(282,8892366585803186692230),(284,1035927981531652230),(287,1188999232510689289),(291,1121529911972421813),(292,914332989407846546),(297,127001244287006),(298,8560329700476840362167),(302,1121515067826962569),(303,16644980823),(314,1139547611231625431),(315,2150183021712667094620374800023562),(316,10994736881380184383498),(317,1139547611231649980),(319,9335151509361906786461),(321,1058467422225785007),(323,139104597016669),(324,837765199746654346),(325,1053944579064430763),(331,86742825904327642453377050),(334,18112759891526742782501742838389424141),(337,963853889651286094),(338,130304208887976),(340,114852565058373786924490781),(347,94902890714776554564698127),(352,12322934001327489499150),(354,100067437764751),(390,6694002338150963050771891461095495),(394,11289920813158069854226),(397,1089987120784113843),(399,1121524415823773900),(400,9150666050926625734753),(402,837769598330101906),(403,1089971177462849682),(404,1089973376486105234),(405,1089973376620322962),(410,212523165492200682788326650029407069528578917757329434),(411,940931148534630622182609690656),(413,517249969341432039186687935647780430217282),(417,139102986346675),(421,1085494517279621265),(432,1085489020795486384),(433,3894502447669697258207946639400982),(434,1116958680366063631),(438,1094498968695120058),(440,134704335896755),(443,100953275899579284265820174),(444,66496823744058005491163275),(447,9150449851754151936057),(456,869296444452053046),(457,139104932995265),(469,1116994424628682904),(479,9335174031210683621558),(480,1049465171511795922),(483,1085497268139303115),(492,1292559484488859662),(494,123617277192009961460531234),(497,2515266397298923014271456770277404),(498,11585037196439035723823),(525,91282459710525253729247246),(526,16644980950),(532,139102785249468),(533,29319845686888028321480733),(539,53199119357155448965939336),(540,14794739153262386675778),(546,37783396411922745173434400),(548,105557411618831),(550,12027736550504451858438),(553,1089954680358510679),(564,163425615864559321056148537350),(566,9150620989088540336225),(574,435805674616520401644369838214),(577,1049431081818857606),(581,14206428078128464511811598),(582,1486246156249423882),(592,517249969260297448407461202620828797698114),(593,8523188491806907154567),(595,12987016787981637378080),(608,2398346971400487747601),(630,16107839632),(631,1139547611097038878),(637,1121523315976626377),(646,11584825526706189361181),(649,1134992873239355453),(651,1035949424760234184),(656,1139543212782420168),(670,972895731307823254),(679,869298643206905886),(692,14228717645),(693,119311374590104),(703,133052651946042),(711,247617025508219547944967749660),(712,307039356319737415769300418588),(718,139103993176251),(722,29231426707906249435325580566021436396928479019040),(727,1139532213973860380),(731,15705358563),(732,16242229475),(733,16242262243),(734,3579064710499651502097),(737,297140974714950986839901093940),(741,1121528812594897041),(746,1121528814205984849),(754,1121528813870096557),(755,9187527987483609186358),(756,62481017768964913116192491671568973864),(757,13282196222757367775272),(769,9150670557827942711496),(770,9150666051479267508390),(772,9335169527061300076717),(780,65288783476248604570755208),(785,139104060145757),(789,131951059804241),(790,1121523314097250473),(793,13429734148749316948012),(794,307042076882487431396084695084),(795,13429788193594314162220),(806,19940732384038548716911702532657004598),(807,1135037413930442924),(823,15436529751),(826,828762947891413043),(832,9187577548526832779416),(834,8966135550450710536373),(839,4612122915974116933661),(845,52174511276858908223245567086349860904),(849,111611974123661),(851,9150688575525389566132),(853,1135041812513841332),(865,14352107383980324208694),(867,37783396411922745173442592),(870,911220587444230069240163860512),(872,100059182391311),(889,9187537022728397291723),(892,1139543211708489904),(897,1139544860908814445),(898,1116992773347090489),(899,14351864145614343323654),(900,3121521),(901,14499438098204019736582),(902,10551893420373096783894),(903,14315123789751604543522),(904,14942159955973048975366),(905,15089733908562725388294),(906,15089887040847405711394),(907,1085497268072161446),(908,3023169),(909,3514655),(910,3547451),(913,1121528813870317752),(914,3350793),(916,2957581),(917,3481873),(918,3514641),(919,3547409),(920,3186967),(923,3449113),(924,3547417),(925,86441406191725022686732313),(927,3416349),(928,37781330205429361757511722),(929,3547421),(930,3121439),(934,1121530462063755417),(935,3547423),(936,14499591230488700059682),(937,14647165183078376472610),(938,2434136767347830231678982132613144),(939,14499591248083033849922),(940,14757935753601934344246),(941,120956615057555),(942,3186983),(944,98967590625448),(945,3350823),(946,3186987),(947,616564265785070719723181228206),(948,76473745663681218024734920),(949,1139547609419391129),(951,1085466478256726161),(952,3481903),(954,34155991687194967395319822),(955,3186995),(957,94909679945352030299062331),(959,20771479611373918284407259527203119136),(961,3383611),(962,2744635),(965,3121467),(966,132505379938449),(967,80273610948675),(973,3547457),(974,3187043),(975,111234162421339913628229664),(976,14462787848422581518390),(977,14647165200672710262850),(978,14905509706191610757174),(979,14942313105852063088706),(980,15052993570294320398402),(981,1121528814205984944),(984,3187019),(985,23878683284360327426474001),(987,3318091),(989,9335174031211086110920),(991,3481935),(992,3514703),(995,2892119),(998,1292595222710714416),(1000,114912522731674),(1001,80273610948709),(1004,111225344855148633803726895),(1006,8892393620597372199057),(1007,3219811),(1009,80273610948638),(1010,1035908187906162790),(1012,129758144053387),(1014,138550679928935),(1017,3383659),(1018,32644945066125572801159182),(1019,3481963),(1025,1089951383434608754),(1028,1139544862318485724),(1029,1080944184179867760),(1032,616564265785070719723181252782),(1033,10552447388416030793742),(1034,121510599155912),(1035,810742502202245148),(1036,279807093454708262015361998880),(1037,1116972981198831736),(1038,1053922586415644778),(1039,1121502422503882782),(1040,102266997989527),(1041,3449209),(1042,98968060395688),(1043,11806208973589243494429),(1044,132505983885488),(1046,3416445),(1047,34156139261156903793066016),(1048,72845455256526777952116878),(1051,94905289007684416478355482),(1052,10201727009),(1053,8855139796093801996316),(1055,133605831188693),(1056,9187573052624927908041),(1070,684627416971264024),(1071,819738705199775883),(1086,133605831123122),(1087,11142698173774585741350),(1093,121510062260368),(1103,1508723469435748366),(1104,129208119345182),(1120,1121528814205984976),(1122,819735405792378934),(1124,837768498281513018),(1126,864771402066083904),(1127,23879015370781403396653070),(1129,80273610948686),(1130,9298239962829606625341),(1131,1117010367413059752),(1133,80273610948704),(1134,9298244509318241714380),(1136,9335151511563212128460),(1137,8296213655892576140887563882840074),(1139,279803768724178326555694850080),(1141,9187573055923462799573),(1143,16617114724944771795730637837180223498),(1145,1135006073687965820),(1147,1360184397399375886),(1151,123314123386407213708361757),(1152,15772074014),(1153,1121515068766822581),(1154,134704336044232),(1155,76473745650166570851860680),(1156,1139547610761756872),(1158,119311173255368),(1159,34156139337730741036646417),(1176,118479157797546218477649944),(1215,1059696320886729280101571313679),(1216,16242229462),(1220,136351656935452),(1221,138553901891708),(1242,9298212957725321977899),(1249,13429788191944845393964),(1250,1080969473349263407),(1251,12322934001327489499206),(1252,14832836817),(1253,3383583),(1254,2629919),(1255,19647258425742143007178777),(1256,1139544310817661106),(1257,76472675437228434505547921),(1258,106394622792095407274688544),(1259,6493974569610130817105),(1260,1292568830941724704),(1261,1094503917638443206),(1262,119311441690777),(1263,3383599),(1264,12986944725439260139551),(1265,13023838195441448722446),(1267,9335174031207529119901),(1268,15771574302),(1269,119311240405195),(1270,16980353224),(1271,12886081569),(1272,309519165923712734181814820878),(1273,11806425149669892284448),(1274,8928926761944420720733),(1275,8855301932278463569979),(1276,1040450275608043655),(1277,15436791929),(1278,16644882646),(1279,851282595832750218),(1280,871582329921136331657411215392),(1281,8707655931444491026493),(1282,16644751542),(1283,16644882614),(1284,120959836217483),(1285,11142315338119512449038),(1286,91282533294896190184472590),(1287,139104530301141),(1288,1094477525801844870),(1289,614054529363309102598229131288),(1290,9187451438390478045365),(1291,109962371203209),(1292,118211527385238),(1293,14508844018487257410519054),(1294,10551974489564368805902),(1295,4381461043096104420541146531512456),(1296,7859033637662647066764),(1297,1445688469694529562),(1298,55617266144289887205113992),(1299,86322065752142),(1300,1139543212648366288),(1301,1044962122311065775),(1302,1121523864993988761),(1303,19647258394216945615552526),(1304,37782916796570231252451357),(1305,1121530463808848073),(1306,12952387614),(1307,626468994619191869697254850716),(1308,309519165923766780676683456544),(1309,851266649557827614),(1310,3514721),(1311,2892097),(1312,138548935098401),(1313,2744623),(1314,1121530463808970968),(1315,3416379),(1316,2580767),(1317,86322065752122),(1318,1134987379708313724),(1319,9298280541963685331113),(1320,133605160050886),(1321,9150639005139001606187),(1322,19647258394225192422604814),(1323,9335174031760305217724),(1324,16644489294),(1325,7121262966551994310710),(1326,117660630564928),(1327,14362787870),(1328,3547439),(1329,117570471193471488694116358),(1330,138552827887740),(1331,139102315430088),(1332,8006855301971831169081),(1333,2434136757675242939008448914014232),(1334,16644751456),(1335,14315123807345938333762),(1336,136353804664890),(1337,16644751390),(1338,16643448862),(1339,16644489246),(1340,1139547611231617208),(1341,118761685434515),(1342,136355683762240),(1343,136352328237120),(1344,16644489312),(1345,133055269830720),(1346,136901546549337),(1347,1139547611231699122),(1348,1094504467595583658),(1349,3383631),(1350,2892111),(1351,9298280537558256320614),(1352,1139547611231748312),(1353,2744607),(1354,9664061455),(1355,1657454970637525040),(1356,1139543210634641553),(1357,121508719665298),(1358,1044962120432017583),(1359,1134992872366907451),(1360,8486340029205837258813),(1361,8929061886975671803965),(1362,9187564043226314375342),(1363,19647110820264355939139598),(1364,309519165813032273038830600224),(1365,1121514518809747640),(1366,7563885732483294199948),(1367,14508844000472858901004302),(1368,2170465435547780508135207559380998),(1369,132505111175335),(1370,23878388113937700028153887),(1371,1085494517749383337),(1372,16242098279),(1373,1035930179346415643),(1374,132505715417264),(1375,3481969),(1376,10551785325185745502233),(1377,70124486732194071539032209),(1378,16644980814),(1379,74962367019223544285446278),(1380,11806208971939372072977),(1381,279803768576604378913216659487),(1382,65288746528717261354746001),(1383,7084382987553988771984),(1384,37783211921949166198521888),(1385,118211661627592),(1386,65289669010057027776749704),(1387,118477903405421912725274630),(1389,136355885326525),(1390,2028404384168011861222355525255174),(1392,11142315338119445266446),(1393,455612715245090992391564951686),(1394,19647258394225192691040270),(1395,1139544311152943261),(1396,111064097464474),(1397,122108185952827929656680482),(1398,1135028616293875868),(1399,1116976274834137143),(1400,62870046285209169762017416),(1401,1139537714150564039),(1402,129207784136843),(1403,1711498158918238268),(1404,129207784038539),(1405,1139543212648317098),(1406,120960708993171),(1407,32644945066126123295170586),(1408,139104060407989),(1409,3416427),(1410,139102985756733),(1411,871582329921136333856434470944),(1412,1121529912375025817),(1413,1080992561818869838),(1415,15436791990),(1416,1089970077414260850),(1417,1121530463137374361),(1418,14020088508102268911676),(1419,133605092835482),(1420,13577366650333239574576),(1421,7084252354570109820987),(1422,118211594215559),(1423,995413729243398294),(1424,995413729243439254),(1425,118211594018951),(1426,128657626120396),(1427,7084401006900703273116),(1428,119311240364231),(1429,7084387452663326171179),(1430,968384983914987671),(1431,9298280542513307254996),(1432,16644882462),(1433,1080962878159519856),(1434,136903694680169),(1435,71635164107590728847581198),(1436,58337054090517623562469515),(1437,136905573728361),(1438,9298244509318241558704),(1439,41875144472763757057525538908229812372),(1440,29319845722916825407553568),(1441,12987016787981636993041),(1442,3023201),(1443,133605160050838),(1444,139103993176218),(1445,968386083359498375),(1446,11806479192865622065184),(1447,133605831123098),(1448,136905573990569),(1449,118211594494102),(1450,102265051635847),(1451,14094540954),(1452,10551929440923711389721),(1453,64383048328715367900954771),(1455,309504657042854804172140847118),(1456,75264524664630713406521488),(1457,11806479192865420607517),(1458,9298244509318241820880),(1459,1085497268139204777),(1460,13356005721448725102666),(1461,109412682498185),(1462,1121528813870252208),(1463,8966176093294126874824),(1464,12986944727638752886807),(1465,8892375597952793968813),(1466,1292586425275514912),(1467,29319698112917294823981070),(1468,16242229430),(1469,10551803340134145040406),(1470,1139547609687875765),(1471,9335174031210079281335),(1472,1035946675981140168),(1473,129207784300683),(1474,1589814654229102662),(1475,29319698112943136233275424),(1476,29319698112917294823981078),(1477,13577312604388730871887),(1478,127006881423399),(1479,1085494518957400233),(1480,12987052816778052313120),(1481,123616834470152191827386402),(1482,55616491349509745386070151),(1483,1121529913448792245),(1484,12886179873),(1485,10551929453568162258958),(1486,4612122915974116999197),(1487,118761685926023),(1488,9335174030110903369933),(1489,1508768004824694864),(1490,98967590600734),(1491,10293733599277256081474),(1492,15906521293),(1493,10551929453568162258970),(1494,124829707924541934716543018),(1495,37783212016548400826384464),(1496,279798327561762279809043578897),(1497,1121523315976634537),(1498,1134986279256858705),(1499,98967926169768),(1500,1121523315976364201),(1501,1121529913046130869),(1502,1044962122311319752),(1503,1139547611231781084),(1504,1040449725516931207),(1505,9187577560622870315189),(1506,1094493471136735379),(1507,1139547611231781064),(1508,1080992019110232231),(1510,1121529911972389045),(1511,1121529913046376658),(1512,74961333870937287085711431),(1513,129207381934285),(1514,9298276039463033012434),(1515,1508759207657734176),(1516,29319845686895725909377038),(1517,3579082724901046706193),(1518,136903762043084),(1519,1121530461929537689),(1520,115462278439051),(1521,9187514494833447813320),(1522,15385147569556775731260),(1523,1418702609883824188),(1524,129206845006024),(1525,10551893412126692425745),(1526,65289410570967669760229511),(1527,96718234826095207838384153),(1528,76171514199766513923891408),(1529,9298244509318241714379),(1530,75264598474127207284015278),(1531,1139539913106628796),(1532,1094492920508293259),(1533,1950094376806318112),(1534,1139543212648243404),(1535,9298240006267967611082),(1536,309519165923789313519502458912),(1537,118761684787223),(1538,1085495067505270953),(1539,277331515939597768003812868140),(1540,1089971177462792360),(1541,13356005721448725102634),(1542,8892199941622528737425),(1543,1139547610493149365),(1544,13577366650333239771216),(1545,1135044011537080521),(1546,1117020815256895700),(1547,14765604891),(1548,14764564507),(1549,851282596369686674),(1550,34155991763778153507848224),(1551,9187564043226314358984),(1552,136903694131257),(1553,11806479192865622130720),(1554,34156139369260888915304480),(1555,34155991687204313848217632),(1556,1139547610761617589),(1557,9335169527061367455956),(1558,544757697290793403921059741836),(1559,131947905556510),(1560,29319845722916825407553565),(1561,5050916748228279694518374927654944),(1562,16617053865335653605904364094353457167),(1563,139103053611165),(1564,15436529779),(1565,70427898814747242860322966),(1566,1040450275608289415),(1567,11806353092076122865689),(1568,277331515939561726010775109666),(1569,1085494518957547718),(1570,1085494518957662409),(1571,1035890043547951183),(1572,8966203116541158547657),(1573,132506990485703),(1574,132506990485680),(1575,1085495067505336465),(1576,76171477315286115515269330),(1577,6862891410292029530143),(1578,1139544311555875029),(1579,1044962120432017577),(1580,1044962121573015718),(1581,8892353066758370107560),(1582,1139543212782485714),(1583,127558852821063),(1584,129207381500043),(1585,9298244509318174679241),(1586,106115288629401),(1587,132506923581645),(1588,1121529912375042229),(1589,869298643206905995),(1590,62871706699349633019265160),(1591,896368328807712184896575864842),(1592,297137347494716228791800496162),(1593,1080925486374330383),(1594,16241836062),(1595,37783211944482009621430304),(1596,13355924648406880313355),(1597,9335169500120178032760),(1598,9335151511563211907253),(1599,8892371093253520957623),(1600,127008761258150),(1601,1121515068766740661),(1602,1121523865061171353),(1603,118211594469399),(1604,1040450275608019079),(1605,972895730502393991),(1606,9335137998014275797193),(1607,29319845686869884500394006),(1608,1139543212648243401),(1609,1089992070465749194),(1610,13577366650333038387277),(1611,1044962120432017543),(1612,14765211723),(1613,8929278094948869767372),(1614,9298280542513307254985),(1615,1441253589946695712),(1616,121509726716061),(1617,14832697501),(1618,133605428011155),(1619,136904768422005),(1620,5050916748228279694518374927663136),(1621,8560329705972183711912),(1622,1139544862318362829),(1623,1135041812513849533),(1624,9335169527061703000269),(1625,1121523315238314134),(1626,76171514204273961841918163),(1627,9187523510829668040878),(1628,120960373448861),(1629,1044962122311344342),(1630,1085496718383489169),(1631,136903761952921),(1633,9298280542513307295960),(1634,76171514204273961841959128),(1635,9298280542513911234761),(1636,1139539913106604205),(1637,1139540462862180509),(1638,1139539913106366621),(1639,14905509701243808317480),(1640,1080943078694838302),(1641,1121528812863414441),(1642,819754099772031030),(1643,1121523315305275561),(1644,9335174030111171870889),(1645,777502516148493539412450148399),(1646,1121530463137489065),(1647,139104597278893),(1648,34155991763778151293124625),(1649,8855491099955487432747),(1650,138555109589116),(1651,1139547609419415733),(1653,9335174031760506552529),(1654,129758144340138),(1655,1139544311153000629),(1656,8892375600151817486536),(1657,1121529364297031849),(1658,9187582063123053093072),(1659,76473745654662473696542925),(1660,616567288468577138173910843565),(1661,8486340029207381065789),(1662,76473450479738993033724076),(1663,972895730300936330),(1664,100059920646177),(1665,102258474082319),(1666,128658296430698),(1667,1094503917571096746),(1668,14020088505352482938909),(1669,309517654212968340240143351840),(1670,10551974491763392094230),(1671,136351925583930),(1672,79172421288017),(1673,1445681871819456526),(1674,123615100291544634567647238),(1675,11806479192865420779552),(1676,6862837367098044964922),(1677,114859759342597481028821024),(1678,117269494144196338226946082),(1679,37781330205425513064038426),(1680,11806208973589042167833),(1681,1139547609218121885),(1682,122105197422654854925770786),(1683,1044962120431968431),(1684,16644751438),(1685,1058457524204880006),(1686,1094503917571219669),(1687,9298023790046486437952),(1688,14765605011),(1689,100067302703158),(1690,1585388571379564576),(1691,9298240006262598221958),(1692,100059182276633),(1693,62871485144761566481203340),(1694,7121294492848293650486),(1695,70427603630808318149271692),(1696,139102986313901),(1697,1116991675178483832),(1698,129207784546474),(1699,8966176092743431536844),(1700,73450582312183234219262006),(1701,132506923409578),(1702,1080963972637270070),(1703,819740354534367366),(1704,105563317608481),(1705,309519165923766777377276010522),(1706,139102315413658),(1707,114912589840528),(1708,1040449725516693654),(1709,19647258443765338347929626),(1710,98416425255046),(1711,119311106187418),(1712,8966135548799832473746),(1713,1035946125889290374),(1714,1035946124077326470),(1715,133605831139506),(1716,133605831139509),(1717,16616688737389691836617105506075492358),(1718,8966135551548611543186),(1719,8634067133876504027283),(1720,8523413684433464967302),(1721,1040450824424702118),(1722,118211594109078),(1723,83569393803297),(1724,136355549462640),(1725,1040449725651321031),(1726,19647258394225192691089440),(1727,128107534688406),(1728,127008760782983),(1729,126456052252696),(1730,1040450275608436886),(1731,1035927976296177703),(1732,1121528813870399654),(1733,1121528814205796553),(1734,9335169527061702738093),(1735,102265051004955),(1736,1080966175620202523),(1737,12987070831177165439005),(1738,1085496717980573866),(1739,864790096045736000),(1740,131956832125040),(1741,9298244509318241452204),(1742,85772108308513),(1743,1094503917571063974),(1744,1094503917638443174),(1745,1139543212648366256),(1746,8966153565944704819334),(1747,128656954572938),(1748,1139547611231781052),(1749,9335151511563211866284),(1750,1080992561818869790),(1751,7969961829223346929810),(1752,1135039063197065294),(1753,9150422813660022513722),(1754,139104060244156),(1755,1085496717980590253),(1756,120959836332171),(1757,124806650757288),(1758,14295900304),(1759,12987016787981905813536),(1760,139104597409997),(1761,1085466478122246174),(1762,65289410570967669760229521),(1763,65289410719586457463455889),(1764,1139547609419407541),(1765,14362140702),(1766,139104597115068),(1767,131957033476281),(1768,1139544862318485692),(1769,9298275991627162722397),(1770,13355929156955920621615),(1771,1094503917571219657),(1772,1292586425544015904),(1773,98967590600871),(1774,1121523315976298665),(1776,1134992874514653262),(1777,837770147481854090),(1778,819684821075894287),(1779,9298239962829606887517),(1780,133605160050823),(1781,123615100178952994481725446),(1782,1012654900665982928595003260938),(1783,120959836577949),(1784,106692315775975040330727453),(1785,7121253957703136583710),(1786,1914091971019407408),(1787,129206710657163),(1788,37783101309053563100954672),(1789,153824247165813226898073070772647151149090),(1790,9150553451042148909206),(1791,130306893521050),(1792,8634121186418619629703),(1793,8633913996085943459883),(1794,114857251103395480815124540),(1795,120956614992011),(1796,968374535332282392),(1797,869295894763380881),(1798,9335174031206992150696),(1799,698140964632444958),(1800,9298280542513306992820),(1801,9298280542513239957673),(1802,1121521114201645228),(1803,133605092581515),(1804,10551929462364255281166),(1805,75264487757631218289139880),(1806,98967590600782),(1807,1085481873164558512),(1808,98967590600800),(1809,136354878406714),(1810,75264524642109965081100456),(1811,1139547611231748280),(1812,963870386016215063),(1813,12885540897),(1814,1035926881885814886),(1815,136347495440417),(1816,133605092442262),(1817,133606300901577),(1818,133605092892873),(1819,133606300901530),(1820,13023757126250176700438),(1821,279803768724178316658479456278),(1822,1117012018358452376),(1823,73450582442805770187129014),(1824,6442835983),(1825,1022435325195247754),(1826,11806425149670160719904),(1827,11806208974138932191257),(1828,1621361843598065703),(1829,1121523315305357481),(1830,23878056036510077672480790),(1832,2398328957001978265617),(1833,16242098231),(1834,109412398870107956040917039),(1835,16242229369),(1836,16644980966),(1837,136349106462736),(1838,117653516066849),(1839,122408351372412926619615298),(1840,11806461196059701379097),(1841,1089950282312065105),(1842,123315045737123898500644930),(1843,76171477058537498595442720),(1844,6369290704535133481679323430084634),(1845,136355548913776),(1846,747804643539490373091471999016),(1847,131956831314032),(1848,16242229326),(1849,7121285486749087408273),(1850,9298244509318174482601),(1851,411078048925814595148352666896638757109794),(1852,12987485162342346924063),(1853,133605428256915),(1854,58337459990950886725853323),(1855,2069018727022511956627962493747206),(1856,70126220951324129169359015),(1857,1121530463808970936),(1858,6936696433976766726283),(1859,127008760971369),(1860,6936696433976766767243),(1861,9150292210922848043128),(1862,18136064199188363872485390),(1863,1121529912375124149),(1864,515036255498968831357015376006),(1865,14362239006),(1866,792729752825872427),(1867,136355147202666),(1868,12322861933837510909966),(1869,136353804320784),(1870,1080992561818869856),(1871,128657626120331),(1872,7121294487350735511648),(1873,10551803339584254976022),(1874,1053926985334677642),(1875,74962366951658556503687288),(1876,15436030048),(1877,133605428486346),(1878,11585118260681968443421),(1879,9298276039463033086162),(1880,1414224295265525810),(1881,118761685704851),(1882,8929061869933241573437),(1883,136354878455872),(1884,136355549855856),(1885,864753257372328000),(1886,1080966725309087856),(1887,299615645240530850851462701088),(1888,13614206068893428342816),(1889,36574175408367542557073440),(1890,1080925486374445071),(1891,120960037904523),(1892,56825306493165181198278796),(1893,55616380669045303061651592),(1894,63475689917244338323857497),(1895,7084207325725359611937),(1896,128655746220065),(1897,139102315061402),(1898,1035933474257379361),(1899,1094492919233200275),(1900,9150409285270027903025),(1901,76473450479738993235148974),(1902,11806713413031996907552),(1903,7084401006901038776476),(1904,133605830647955),(1905,13577312604388730609711),(1906,11585393033590585540658),(1907,8560329700476840386743),(1908,8892371093803612315831),(1909,120960373588107),(1910,13355924648406880313391),(1911,74962256293718157952106630),(1912,8966158070098450612428),(1913,9187564043226314383574),(1914,623997044324487282064853745838),(1916,972895731106586825),(1917,1414215499172503602),(1918,41875550106098430973608688668591390752),(1919,118761685377159),(1920,16644882510),(1921,126456723587136),(1922,9187573055923462799541),(1923,15436529742),(1924,75264635376620353927921863),(1925,279803768724178321057532600345),(1926,131956831862896),(1927,100065222647824),(1928,71335294236807155785498762),(1929,16644579424),(1930,968386083560824967),(1931,1085494517279613073),(1932,65289927079803932852248712),(1933,1139543212648112304),(1934,15436529760),(1935,100066027954204),(1936,8855256894083166642233),(1937,8892168412026620747834),(1938,109417084915129649931599914),(1939,1040455773166362759),(1940,1135039063197065312),(1941,74961407671425480317395079),(1942,1080949679992610849),(1943,2973983),(1944,1139543212648104124),(1945,1121528814205796521),(1947,70424098443154899761487904),(1948,16644980791),(1949,136351656599606),(1950,16644980918),(1951,10551893412126692392977),(1952,500915584819723041118006952914951292125218),(1953,1581102),(1954,599221315625425135269046878263),(1955,34155069282441135797829663),(1957,2292169800922241342583818955259935),(1958,4908699685273573723696596567457823),(1959,1089933789570408527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568089 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ee2a985570f51 0x29c19c80dd15b9 0x1ce450e81430146 0x2e242d687e10e9e) (w 0xf342bf40fd8226 0x3ec0cacb9302e7 0xb840738e4701fa 0x23a44b2899f05ba)) (q (w 0x6c43981cf06f6 0x265426a814f0216 0x16420d9c49712ee 0x3ec5978deb0dce) (w 0x27842a285530aae 0x272c51e81bb1b7e 0x29c3c887990bc2 0x6cc5538423184e))) (q (q (w 0x25944cf843f092e 0xdec0898f3911d2 0x135400d8873039e 0x333a0d9c977132a) (w 0x155c1d487a70476 0x27841a484a50aa6 0x1b9436e86591b7e 0x1e642f08abf147a)) (q (w 0x105c2118c270f2e 0x391a10bc4d5039e 0x23a407380fb032a 0x2f7410b814f0216) (w 0xdec4ca8e530366 0x1ad44bb801b10e6 0x25941a986bf1e72 0x12745c540e7933e)))) (q (q (q (w 0x1f6c5458abf0042 0x820cac4d50faa 0x36fc24d84a51746 0x1ebc3f885eb032a) (w 0x5cc723402189aa 0x845c9814f0216 0x23a436081cf05c2 0x26dc7298bdd042e)) (q (w 0x6c439837b132a 0x1afc79c86b512ee 0x5ce4cf896506a6 0x1c4c01f80dd0281) (w 0x28740dd80a3014e 0x1e443ca89cb0e6e 0x39c010872502e6 0x44c36088e90aae))) (q (q (w 0x2f7410b82e1039e 0xdec4ca8e530366 0x1ad44bb801b10e6 0x25941a986bf1e72) (w 0x391a010c9b7133e 0x16b407e87e10f36 0x85c16e82e10042 0x26dc26a81b317ba)) (q (w 0x25944cf80b5017e 0x394c79c86bf11d2 0x73c1bd89770d6a 0x31d44ca801b10e6) (w 0xd241d4402186a6 0x2914391862d017f 0x19a426380c10886 0x1d2c16585ed0f7e))))) (q (q (q (q (w 0x2ec479f8aa7136e 0x844298e63013a 0x73c4ca814f0216 0x2de479c841706f6) (w 0xd4c63a811312ee 0x15da010c01b10e6 0x121c2c18545196a 0x135c74c85ab0b5a)) (q (w 0xd4c5bc8f3912ee 0x272c3df87d5132a 0x2740e681bf0e96 0x6c439811312ee) (w 0x16ec2068e248183 0x2f744818c090c7a 0xd2c3d584e50882 0x3044298303189e))) (q (q (w 0x3ce42f6839319e6 0x3061a98b791ca6 0x304c597843f09d1 0x254c06084e881cf) (w 0x3f61a98c750042 0x5064a980a91e85 0x1d5c3da87ad0619 0x16b42c285570f46)) (q (w 0x58426384c51b7e 0x272c55f87bf0faa 0x53e0e881bf0e96 0x5ce0f589f51e89) (w 0x125c4ca8141029d 0x304c07385e101fa 0x1afc4b2899f0996 0x21cc08989770d82)))) (q (q (q (w 0x31d406089b70036 0x844a983531e72 0x34fc64e40e7937e 0x10344a940fd8052) (w 0x26542c68f0a829f 0x10b20cac089112e 0xe7448186e1195e 0x25dc07e81951812)) (q (w 0x3044db801b10e6 0xd4c5bc8f391c96 0x74449940fd937e 0x17847a581c10812) (w 0xbdc604839d0dca 0x6c43980fd0596 0xd4c5bc8f391c96 0x25dc06089b71e9e))) (q (q (w 0x3f40a7810a81fb 0x265207ec95310a6 0x26fc07380fd02e6 0x844a980c1136e) (w 0x39e429835318ea 0x17ac5c5860b1385 0x393424582d3059e 0x1eb422680271e86)) (q (w 0x1e9c3ab87ef0ffe 0x16b424d85530aae 0x1f5426384c51b7e 0x1d2c4e58abf0f7e) (w 0x5044ca8a1d03a2 0x267c07386e71e9e 0x1b0435a86bf12ca 0x6c439811312ee)))))) (q (q (q (q (q (w 0x844a980c1136e 0x3d0a013c35318ea 0x16b43f0874f0e1a 0x15144ca81d109aa) (w 0x21cc0898977004e 0x254c06089b70036 0x9e1a98c750042 0x3932073c021029d)) (q (w 0x242c16c8f4d171a 0x1efc263844301ce 0x13640e681bf0e96 0x26dc01380b5013a) (w 0x2de401089530182 0xd4c63a811312ee 0x11f200dc01b10e6 0x2d32010c2cb00ce))) (q (q (w 0x104c08540278f22 0x1232073ce450183 0x133c2f586570c16 0x112c26384c909a6) (w 0x1fc43ae82210002 0xa4438a870f0f72 0x2afc3b887bf0576 0x2a9c3a5823d0666)) (q (w 0x45439d8e4d145e 0x29aa07ec2d70152 0x108c14d823d0666 0x1e4432b82bd0842) (w 0x1d2c4e58abf0ee2 0x27340de414185ae 0x5ce0bb81db029f 0x6fa0caca43098d)))) (q (q (q (w 0x272c54581b386ee 0x1e0c15b81bc8383 0x5dc20f87911396 0x102c4a988971546) (w 0x104c485840f127a 0x73600d89251172 0x26fa0edc0a912ed 0x16a434483cb050e)) (q (w 0x1f54369841f1846 0x1d244e588230f22 0x12bc2204217932a 0x4346ba8ae909e6) (w 0x88e0de81bf02e2 0x79c4398559042e 0x254c0e18995039a 0x22e4207893d0816))) (q (q (w 0x26fa10bc01b124a 0x375437689b1016e 0x6f43a38b03105a 0x1e7444b81f902ee) (w 0x1b244398d1d03ce 0x85c1c484190706 0x26f42e2834b03b6 0x70c474899f1cb2)) (q (w 0x189c45c840f127a 0x26dc33485e10cce 0x254c209890b05ae 0x85e00d89250816) (w 0x18ec5888bdd1429 0x99413789b11b2a 0x35d4196831a846f 0x5fc086821906e6))))) (q (q (q (q (w 0x6fc10a817101be 0x1dc438d82bf037a 0x8dc34d87870f12 0x25944cf83750832) (w 0xb4445c840f127a 0x242c16b89b7059a 0x249420589530826 0x348c29042198036)) (q (w 0x107c61183cb137e 0x73411189cb0f22 0x22e4207893d0432 0x104c48582d7136e) (w 0x6c492840b12a6 0x16e44d481db039b 0x85c2f685f90bf6 0xb5c4db86670cd2))) (q (q (w 0x104c4a9890b1172 0x70c00d89250816 0x102c16b8952842f 0x7ba10cc01b124a) (w 0x302111c0d10112 0x24944bb82378152 0x102c4a942878036 0x24944ca81d7056f)) (q (w 0x104c492430d8036 0x136c7a0431b8036 0x27cc12080030666 0x242c10c8aaf0282) (w 0x2afc3c880e70636 0x267c0df874b1396 0xe6439189b711d2 0x26542058953061a)))) (q (q (q (w 0x1514143801b124a 0x152435986bd1172 0x14bc4ca85470a9a 0x97c229852b1302) (w 0x16ac25286588283 0x90626d87d5100a 0x6f401180df0245 0x76c12fc1bf057a)) (q (w 0x10e412089cb13be 0x156c3e587cf0e62 0x5044b2899f0272 0x2494205895303ae) (w 0x1b144ca88b90036 0xd760ed88b8861b 0x81414d8b350cad 0x1e9c1ba8381070a))) (q (q (w 0x201412089f31c8a 0x23a44b2899f0f22 0x6c492840b12a6 0x136c6fa43a7932a) (w 0x1fac53787971c92 0x4fc03087070846 0x6f415d810f0222 0x277c1ae81bf057a)) (q (w 0xc3443983a71396 0x23a44b2899f0d8a 0x102c4a981d70a8a 0x265445c801b124a) (w 0xc3626a8976827f 0x75c09f89bd1d86 0x6c492840b12a6 0x2e9a09fc9951172))))))) (q (q (q (q (q (q (w 0x132412f81c10932 0x2a2c22189770152 0x1e442a089cb13be 0x1b3c4398423025a) (w 0x25944cf89bd0ab2 0x75c0a089870a8a 0x6c492840b12a6 0x10e212fc9951172)) (q (w 0x17e43e785190ad2 0x28b42ad86e10a7e 0x151409c8399025a 0x17e448243a78d8a) (w 0x7021d7c6e50dc2 0x1e444bb80a9099a 0x125c1d783750846 0x2494205895303ae))) (q (q (w 0xf7e29f89950036 0x25dc229c0a9098d 0x261c2a084431516 0x12660a085451172) (w 0x26fc34f828d1621 0xe141ee86e10e2a 0x108c21083750702 0xdc224ec8e9133e)) (q (w 0xdc63708373081e 0x191c33582fb1cc5 0x136626586d70d56 0x1b742fc89ed19bd) (w 0x1c1a2adc9b709b7 0xaec087811104e2 0xaea2b4c09b1ca2 0x138c05484c90c16)))) (q (q (q (w 0x26fc19d86330ad2 0x2c4414684d90ab6 0xec1b88375071e 0x2a2c24c882d0b46) (w 0x12743c8879313be 0x1ffc3d287c50b8a 0x1e9c53787570f52 0x14fc2a0844307be)) (q (w 0x102c4a981d711d2 0x334c36289951172 0x97c1d388730a8a 0x261c15a813f136e) (w 0x259400d89250282 0x76c55343df933e 0x102c4a981d706ea 0x4344ca801b124a))) (q (q (w 0x125c1d783c08933 0x272c3c8849d0f52 0x25944cf835d037e 0x22e4205895303ae) (w 0x6c4928cd3132a 0x1264372872310e6 0x151445c83df021a 0x4fc4db825f074e)) (q (w 0x6c4928141130e 0x2ea09fc99f12ca 0xadc492425f89c2 0x4bc40142b78036) (w 0xe9e25584e886bb 0xd721efca930581 0x398c2d6435d8262 0x12760bb81bc8933))))) (q (q (q (q (w 0x2a9a26cc10f0e25 0x43409688b91aa2 0x105c4ca801b124a 0x75c45c44e3856e) (w 0xf661ec81be8ab7 0xe240a245698136 0x2f7200cc0190ab2 0x334c33181f10c8a)) (q (w 0x15fe10685fb072e 0x1c8a143c2871171 0x86442989b702aa 0x242c15b82cb05aa) (w 0x16ce20e89810636 0x26dc2f0830d1839 0x185e4ca87230dca 0x159c65f850516ad))) (q (q (w 0x1bc03985b30c2e 0xda4092812903fa 0x261c0a0841d1302 0x4d2092c01b124a) (w 0x25da2d9c007001a 0xa7c67c89b701fa 0x21cc2d982890422 0x260420e86b3024a)) (q (w 0x23a44cf89871572 0x103c18d890b056e 0x6c49288b906d2 0x11f4265821681fb) (w 0x39642e6857f08a6 0x6c49288b91352 0xadc16a88530596 0xc6c4858219136e)))) (q (q (q (w 0x1b0c00c8220824b 0x34743ae81250b8a 0x1e4415d8d2105a2 0x272c39b87710f7e) (w 0x1c3424587490e96 0x1a443989770152 0xd74098812d00de 0x24f445c80fd0a56)) (q (w 0x2494474899f081e 0x242c15b89950036 0x66132810d0636 0x3f615b855b1329) (w 0x38e42d640198032 0x265433484cb12ee 0x3f4086831b1216 0x12e40da41259172))) (q (q (w 0x15b42208151097a 0x854726897682a3 0x23040a884730bba 0xd3c34788970f1a) (w 0x1c8c4df834d0d42 0x2c441c78c0f1d06 0x49416582fb0602 0x265400d89250bda)) (q (w 0x43418d890b056e 0x50420e898101fa 0x2dd2092c8b9130e 0x25dc0a8c70d09aa) (w 0x43407e88b90282 0x26dc4ca831b1216 0x4fa092c987024a 0x242c4ca85570aa6)))))) (q (q (q (q (q (w 0x154c32642898636 0x126c2ac8557097b 0x15fe26285ad0b56 0x349225ec5590979) (w 0x138c2d9c1430672 0x23a43d283891cc2 0x1cdc18d890b056e 0x133425e87910e92)) (q (w 0x272c3ea857f09a2 0x4340df874b0f7e 0x25dc07e82871172 0x249409688730b8a) (w 0x6c4ca81250a56 0x1c8a30bc99f12ca 0xe244de8ed30a6e 0x225c0a1818906ea))) (q (q (w 0x397c2c38511137e 0x12f42d486170f4e 0x135426884cd136e 0x267c2e289770afe) (w 0x14ac15b899512ca 0x494096887306ba 0x1d2439b801b124a 0x272c3ea874b0f7e)) (q (w 0x3f40868287037e 0xebc4db44bd9172 0x14dc4bb849102a2 0x62476983750afa) (w 0x161444b8143137e 0xc6c48585870a22 0x494096887306ba 0x1d2439b801b124a)))) (q (q (q (w 0x16a42c184bd1cb2 0xa1c0df89cb0faa 0x3f44ca88b9021a 0x28bc14883d8875f) (w 0xe041c28d25040a 0x138c2d9841e8a23 0xadc474899f0a22 0x4b4439831b1216)) (q (w 0x1cdc00d8925024a 0x6fc4e587910e92 0x22e407e810d050e 0x1e9c268897689c7) (w 0x16a424f83af09c6 0x26544b2899f0b5a 0xa1c0df89cb0faa 0xebe45c80fd021a))) (q (q (w 0x1a744df8e650ddd 0x17e434484970882 0x1b9437087150f4e 0xdd41c085110832) (w 0x20b44748965133e 0x43414381bf0e8e 0x154c2ab854501fa 0xadc16682d1132a)) (q (w 0xebc1448219136e 0x2494092812d10e6 0xc6c48588b90036 0x25da24fc4bd1cb2) (w 0x25da271c995099a 0x138c2d5849b098a 0x1f543a587bf132a 0x43414381bf1396))))) (q (q (q (q (w 0xaca271c8b901fa 0x26fc58886470102 0x3ec38a83dd065a 0x127c20f83cb09c6) (w 0xb4416689b719a6 0x151414482cb0432 0x1e4425e8e59075e 0x21cc14381bf1396)) (q (w 0x267c092835d025a 0x6c49288e912ca 0xc6c48582b7132a 0x22e400c80fd021a) (w 0x21cc14484988033 0x265400d8925025a 0x272c3ea82b705aa 0x64429809b037e))) (q (q (w 0x3f4086831b1216 0x50424c41259172 0x1f544ca8125130e 0x3f404d81bf1396) (w 0x43445c801910a6 0x35aa00cc31b1216 0x37c0308023047a 0x6fc0de82bd0576)) (q (w 0x3f6199874f14c2 0x267c211842103b6 0x242c15b88e912ca 0x16b43f0879b0636) (w 0x118c01f4125932a 0xe0420f8339028e 0x1c8468e87350246 0x940318707000a)))) (q (q (q (w 0x13140de80df1c32 0x25dc054870d08a6 0x2a2c09282d505a2 0x1f543cd874f0e72) (w 0x25944cf85ad0fc2 0xadc4ca801b11d2 0x24f201fc31b1216 0x24941e68125881e)) (q (w 0x13220a3c2b70036 0x39942e685a9151a 0x18c15f83e30442 0x298c388806102ea) (w 0x1c3406f8a610152 0x5d63ae87150e9e 0x8c15f83b10249 0x51c6928d1d02ea))) (q (q (w 0x23a44b2899f083e 0x1344054801b124a 0xb341688995007e 0x1d3c3868a61056e) (w 0x51e4bb831b1216 0x14820bace650d8d 0x5d44df86670696 0x26544b2899f1cae)) (q (w 0x298c09241db856e 0x141c0ed838b0222 0x1c543a887a70f02 0x25944cf8d251a3a) (w 0xb2c00d892511d2 0xc6c48582cd05a2 0xdc20edc2b70832 0xf042a082878076)))))))) (q (q (q (q (q (q (q (w 0x260451685650bf6 0xe044de887316da 0x51c1ba81db0706 0x6c492874f0e1a) (w 0x398c2658019056e 0x1334268831b1216 0xb2c4ca803f12ee 0x16e40e68666828f)) (q (w 0xb2c5b689811352 0x25dc05485fb0bf2 0xb2c334831b1216 0x2c443d38aea839b) (w 0x191422085f10a0e 0x199c1a586690c8e 0x26f42d289bf03b7 0x1f842d481cd1cb2))) (q (q (w 0x23a44b2899f028e 0x132c18d890b056e 0x25dc26684d11cc6 0x51e1658995007e) (w 0x23a44b2899f03b5 0xb2c18d890b056e 0xe0c34685e8839b 0x399472f87150fde)) (q (w 0x26f42e281cd137e 0x23a44b2899f1cb2 0xb341688653132a 0x73615b831b1216) (w 0x6c20edc2cb0ccd 0x2c4410b82b1055e 0xb2c5b689810bf6 0x225c19681db0cd2)))) (q (q (q (w 0x267c7328d930e2a 0xb3416888e912ca 0x160c15b831b1216 0x76e16589950b52) (w 0x2c445ee8c830881 0x199c10bc6470c8a 0x26fc33485f90bf6 0x7345b6898103b6)) (q (w 0x1e644118a3d0b52 0x24940b881470f2a 0x134473184cb0036 0x265401f8977099a) (w 0x85c49241478596 0x76e2fd85f90036 0x399438a83dd066d 0x267c31381db137e))) (q (q (w 0xadc4ca88e912ca 0x242c16682d10cce 0x26542d482b70636 0x19a41658b6d1302) (w 0x1e443ea85a9039a 0x1d244e5882d1046 0xb2c0a381bd0e8e 0x242c0548e630996)) (q (w 0x25dc26684d10636 0x286a0a3c995007e 0xf8c13787f51832 0x160c4ca871511fe) (w 0x108c21083330dce 0x23a418d890b056e 0x1daa0e6c99f12ca 0x2c4443989bd197e))))) (q (q (q (q (w 0xadc11d8385070e 0x286c60c861083b7 0x1fec0ed81cd0522 0x267c211842101fa) (w 0x2a415b88e912ca 0x7362c1831b1216 0x1c4c39e88ff0301 0x37c0118061000a)) (q (w 0x6f415e82bb1416 0x1e444e589df0e1a 0x191c32289b1039a 0x23a44b2899f0c72) (w 0xc6c48580a9132a 0x18438940058c4e 0xaf415d80df0046 0x272c4ef870d037a))) (q (q (w 0x2d3409241818152 0x39940c08791039b 0x25944cf8005137e 0xadc00d892511d2) (w 0x25dc268831b1216 0x160a38995007e 0xadc00d81cd1249 0x10841e58701137e)) (q (w 0x16e20e6c583056e 0x26c46158afb1182 0x141c4df84691416 0x37c011826500c2) (w 0xaec3d488ff1cca 0x60438681bd057a 0x7343c889cb13be 0x25944cf8583000a)))) (q (q (q (w 0x242c05484cb11d2 0x25dc26684d10636 0x160a38995007e 0x1f843cd80fd0845) (w 0x51c00285a91682 0x25944cf89770152 0x242c15b899511d2 0x2ee458840058636)) (q (w 0x18e43238c0f0b76 0x22e201fc8c10bda 0x88c06a4005800a 0x11642fc8668828f) (w 0x2c4412e81471dfe 0xec1b8838f0732 0x6420b85410a7e 0x6c4928e5919a6))) (q (q (w 0x242c16a88530596 0x5044c382b70636 0x14fa0a3c0050a8a 0x21cc1cc8541050e) (w 0x396466981470512 0x6418d801b124a 0x140a089870a8a 0x249401f8cb4828f)) (q (w 0x154409f403f8036 0x14fc01f89bd0aaa 0x6418d890b132a 0xfe0a089870a8a) (w 0x6429f864915a5 0x103c75a8174827f 0x267c588832d0e2a 0x6c49288e912ca)))))) (q (q (q (q (q (w 0x199a0bac2b7132a 0xb2c2a0844f027e 0x51c2a28019007e 0x4fe0028141130e) (w 0x89c2f883951585 0x199c3228ad2839b 0xb341688175137e 0x1504227853f0aaa)) (q (w 0x5044c385450032 0x26f42ac8873039a 0xb54429899516da 0xb2c15b831b1216) (w 0x24940a38005007e 0x1f0a01fc13f0036 0x114c211842101fa 0x15040e084430f22))) (q (q (w 0xadc4748965133e 0x5044c385450032 0x22e418d890b0152 0x64279853e827f) (w 0x1e340a089870a8a 0x132c09f82d510a6 0xc6c485800512ee 0x2912002c03f056e)) (q (w 0xaac5b6403f8d3a 0x2d344e141419182 0x3b0c75f414784de 0x20040a3812482eb) (w 0x39dc7a08715086a 0x1964199824b0536 0x298455f84230842 0x16b43f087db0f36)))) (q (q (q (w 0x2494474899f183a 0x86415b89950036 0xc6c4858005136e 0x51e1258c70824b) (w 0x26dc4ca830d0249 0x3afa092c5c5000a 0xadc4ca8125061a 0xc6c4858005136e)) (q (w 0x265426a813e824b 0x242c00289b70432 0x4964bb81250636 0x1e6c21180fd0841) (w 0x50c06e81ba81fb 0x2f241b840dd821e 0x150429f86e508ea 0x16b209fc5650732))) (q (q (w 0xa2405480fd0fc2 0x23a44b2899f1172 0x13544858219056e 0x21cc4db899512ee) (w 0x4944c08e59027e 0x249418d8019000a 0x265415b855b0036 0x6b44e4816e800b)) (q (w 0x59c4e480d68033 0x70606381b4824b 0x35a0edc4b50c41 0x14a0aec1ad02ba) (w 0x2a446742178902 0x99460b8a1a8433 0x16b454684c68447 0x1c0a12ec4d50477))))) (q (q (q (q (w 0x2afc21087d90796 0x16b43f087db0f36 0x3912143c4d505ae 0x15c45ff428987c2) (w 0xade2ac85a88563 0x177a186c18d1d49 0xa9c37c422b8456 0x1b841a286fe8637)) (q (w 0xc2c1dc43378d3e 0xa4c1db435d84de 0x1c141bf42938536 0xe561e086dc86ff) (w 0x227c26243af948a 0x35542438171079b 0x5c446744198aee 0x10d62bb8d55090e))) (q (q (w 0x332a231c1710379 0x73c4a444758c8e 0x33642dd44819aa2 0x12662fd8a911766) (w 0x1e6451e86230b55 0x79417488fd1592 0x1eac265884912da 0x191c0a085cb0bca)) (q (w 0x126401f89451c3a 0x1c8c1ba8a450d3e 0x127e52483b683cb 0x334c6e484db1c39) (w 0x12f43488e70897b 0x7960f28f0703ca 0x273a25ec5830b55 0xb5c61344db839e)))) (q (q (q (w 0x2ef423885d689c7 0x14460e78b588a0f 0x15a2a8c4110215 0x251c20485558816) (w 0x155400f45599cba 0x6740188166803f 0x67602180d701aa 0x155604584e501ad)) (q (w 0x24822adc37511cd 0x1b722bfc9830d82 0x278c2d645a58b9e 0x23ac2b3854510d6) (w 0x212c265878d12fa 0x156416582d516da 0x17a655a81588b67 0x2a47a389850b66))) (q (q (w 0x22b44a3810b12d6 0x156402b84090822 0x24647298a05161e 0x16ce1ce8b9680af) (w 0x1b92308ccbb1765 0x1a0205fc6dd017e 0x344a30bca79197e 0x188e16b89f30152)) (q (w 0xa72319ccbf14f1 0x2e4126846f0a12 0x2d0c3ba86590b56 0x1cb4270824104be) (w 0x277c4028773147a 0x16aa120c2d9057a 0x1a7c6d5424d89c2 0xf0c2bd429d8422))))))) (q (q (q (q (q (q (w 0x15243d446498cf6 0xce456e45498a8e 0x50c1228017052a 0x6fc0a2842301ba) (w 0x16b439587da802f 0x9242bd41458172 0x72441342458aee 0x5e00b841e8493)) (q (w 0x202a14ac1d71325 0x2de219cc12f0262 0xb5c15c464d89fa 0x19ee5248eac8573) (w 0x10c4219860d12c1 0x1a3638c87d88d03 0x187e38082a10c3d 0x6f20a7c14f0841))) (q (q (w 0x1a8604d84e10f9a 0x1b0e3a7810d0375 0x1d6a369c4ab18d9 0x1a3472246d781da) (w 0x1c0e0f38dc48d1b 0x2de05b825b1451 0x2a9a38cc43b1e29 0x121238fc37b0226)) (q (w 0xb2c10f45f78bee 0x1cae0c181aa8e4b 0x1b92065c0cb0381 0x70636f869d1652) (w 0x35a396c0a90991 0x2bb42c0473183da 0x27241b047358afa 0x263c0e8886e86c3)))) (q (q (q (w 0x1204457473d9166 0x2c62240cd5110da 0x12ac0ed475b85ae 0x2f7465f813483b7) (w 0x264c7948ee2826b 0x2eba3b5c1611292 0x2354210477d985e 0x2a4c39647a992a2)) (q (w 0x34444c947af8e1a 0x11ec1d3462b8c56 0x70c06689ee874f 0x1c040847c88f7) (w 0x14b629684c68103 0xea210cc2190215 0x1a4c4758e830ace 0xea610682110b96))) (q (q (w 0x3a0a233c467028d 0x15b23e2c38f0d2a 0x3a0c391851f157a 0x117423086548f97) (w 0x7f607981fc88bb 0x255232ac67b16f5 0x165c658467b8d66 0x1f3e1168c808f9b)) (q (w 0x1fae21e869d1b99 0x35523f8c54b0b51 0x322a3fac43d09e6 0x7ba3ffc44117ba) (w 0x200e06980d10086 0x1a5e34b84f90d05 0x10b2411ced31731 0x6a425c2fd0742))))) (q (q (q (q (w 0x1a4433f401b8d76 0x7961c981e490a7 0x35920f6c1ed1095 0xc040e6484b8012) (w 0xc36006830c839b 0x2020e7c1cf0e3d 0x3c46b74081841a 0x145e21e85168e3f)) (q (w 0x5ca13bc1f504ed 0x79c0ce41738392 0x7263228700833b 0x1062350c2d90d41) (w 0x1b14236441993da 0x21ae1088cf888db 0x53a09fc12d027d 0x37a20a7c09b05aa))) (q (q (w 0xe6c00548738aca 0x2a408548978742 0x2db41d4864e913f 0x28f425343a98f56) (w 0xfc41f68dba8c9f 0x1bfc25c8da8915b 0xf7e1ef81be9173 0x15ea45fc8ad0dfd)) (q (w 0x14ea37bc3bd0dee 0x5dc24f48e78cee 0xfdc67748e9893a 0x23f63148a3087ef) (w 0x292c441490389aa 0x24162c1858d0afa 0x1a0a485cdcb1165 0x1a4c78449199042)))) (q (q (q (w 0x36740e2886c924b 0x22bc15b88ba838b 0x4ee09d8198856f 0x6ba0ccc3431049) (w 0x3c3c427493d967e 0x14041918686928f 0x254e4ef8a0a8a03 0x21b23f6c7ed1359)) (q (w 0xabc41249658712 0x25de543827b177e 0x26e24bece2f12a9 0x260e491895106fa) (w 0x19143c6847109d5 0x264a4c3c6630cd2 0x188e457896d0c46 0x265654a89c51435))) (q (q (w 0x267e48886bf126d 0x26a613d82af177d 0x136a4d8c3591845 0x49c76549b787a6) (w 0x26fe4ee8f18937b 0x25224e2cec5116d 0x1a644e049b7936e 0x49c07c49cf8d2a)) (q (w 0x220c1f0894081f3 0x13546d849e3953e 0x342a4f2c65b0cae 0xa9431249f587a6) (w 0x79c5b542a58c3a 0x2f7250ac0d301a2 0x1cc64986210c7e 0x124c2bb857d0a2a)))))) (q (q (q (q (q (w 0x1c044ff86209463 0x165c518848f0c7e 0x14744e48cf093ff 0xac6158867e9463) (w 0x2fe2521cebb12a1 0x159429f4a6b8926 0x2a4e05381be951b 0x3cca54fc4d51275)) (q (w 0x1a545e14aa38c76 0x2ad61978714955f 0x357407682010d0d 0x2e7c249853f0af6) (w 0xa9255cceab09fa 0x24343414ac3955e 0x110256cc6990686 0x2b644128dbb10fa))) (q (q (w 0x1f843cd8e4495b3 0x16b42688e6495bb 0x390c5034adf8b52 0x27745ee851f1bfa) (w 0x359c2db8ab9091e 0x1d40b883b50616 0x13f4755857b0ef6 0x281c5ee8de88ef7)) (q (w 0x124c0778e4303fe 0x5c458b8e3116ae 0x1a0c2db830b076a 0x160c37786890cfe) (w 0x20b452384fd0ef6 0x18414782768ef7 0x22ea575c3b50766 0xcd2576c85b0712)))) (q (q (q (w 0x383c29f433588ca 0x7242204b0d973e 0x37a400f41c9986e 0x22ba588c5450a96) (w 0x3fc3954b199b3a 0x17b45188cc48e57 0x14fc2e983709653 0x2cd609683990a82)) (q (w 0xd1e0b6834702cd 0x2d4259fc2570021 0xf444a24b518d22 0x110c2294b599112) (w 0x2e3c4fe4b5d8bba 0xcd42d44b6b940a 0x1f54210841f0b56 0x1d1c4e5873f0f22))) (q (q (w 0x246d24b7987a2 0x2e5e3368cc6971b 0x2db230fc6410c3d 0x246a5d1c7ab096a) (w 0x102c75682bd06b6 0x1d2c4a48a470ee2 0x26c24e81730e8e 0x264c44688af05b2)) (q (w 0x2e9e05a81c71332 0x13843ea8d931375 0x5dc24e8b771396 0x102c4804bb18136) (w 0x243c4538dad1767 0x334445e88b70d1e 0x1c9a5d8c0b51762 0x1f415e81bf01c6))))) (q (q (q (q (w 0x2ddc530874f00b2 0x1f84318862f028a 0x2d0c16c890f0136 0x21e444d888710f6) (w 0x2e9c5d888951076 0x301a02cc0b5038e 0x258c28584dd08ca 0x342437785ab04ce)) (q (w 0x163441b83b7049a 0x20b4523817707b6 0x12744e587d50e8e 0x11ac31a40e38136) (w 0x196c50582930b0e 0x138416c86a1049a 0x1f5407189691376 0x272c5238abf0ee2))) (q (q (w 0x5dc24e87470e96 0x2ecc45340e38136 0x13846fc842b116a 0x22f445b83db0b1a) (w 0x38e05a80e319a2 0x8fc0118a630e41 0xaf40df81bd04be 0x29843a7872f027a)) (q (w 0x3c7a09ec09b05b2 0x80c44285eb0816 0x1fbc724824114aa 0x1b2c23586e91cbe) (w 0x203c126865b0cb2 0xb6404d813d0fc2 0x226c443888f10f6 0x38c44a883b10f2)))) (q (q (q (w 0x2d40e38ba700b2 0x25240b9893280b3 0x383205ac88d115e 0x9ec53c8b51068a) (w 0x102c76c895481c7 0x2a2454b8da0827b 0x286c407826514a6 0x27f408580a901fa)) (q (w 0x25544b389a1083a 0x1acc4768a050816 0x16d47704145803e 0xb24717814482e7) (w 0x181409e825b1bc6 0x102c4aa81711372 0x29cc6948da11b02 0x206c502822f081e))) (q (q (w 0x10740b985b515ea 0x1e141dc413d93fa 0x121c08582650e5a 0x20941528db71b2a) (w 0x13e443e86850616 0x4f45b58c670882 0x103c5388d2914e6 0x8bc64085df0886)) (q (w 0x16d457a81731036 0x5c420e89fd140a 0xf445118248827b 0x13d42af853e828b) (w 0x19142cb87008407 0x2c7463f8230847f 0x177455982c309fa 0x110422785ef157a))))))))) (q (q (q (q (q (q (q (q (w 0x316a118c429047e 0x9bc3a042419cea 0x9ec5bf8402849b 0x2ff212fc0e91352) (w 0x2f9c1db43458f9a 0x137627e8b2288cb 0x3892071c9a901c5 0x13866c487ab049e)) (q (w 0x18922f5c6910c2d 0x120a302c61d166e 0x375c220448384c2 0x26c07e46179a5a) (w 0x31cc428462585aa 0xa5614a88b68d0b 0x280a350c6911171 0x1b2e211841f0596))) (q (q (w 0x6c2374c38d1449 0xace04782b30972 0x1502390c2d71839 0x18f4310403b8076) (w 0x1abc088838a8c7b 0x1d440fb87110f02 0x7de070832f040a 0x9cc0fb8de516bd)) (q (w 0xb7c48a88c3123a 0x2fac48b42db85b6 0xedc3c4871b0e4f 0x48a16dc3d305b6) (w 0x1de439983150d72 0x7dc388870b070a 0xed404c80e1065e 0x9ac4e58783037a)))) (q (q (q (w 0x108468f879104e6 0x230c48e83d305b6 0x272c3934099922a 0x26420f40e18f22) (w 0x366a04cc3d301c2 0x30e479e85ed10d6 0x14ac3d040e18cda 0x48e36285c50f96)) (q (w 0x48c2db8d6d161d 0x1e04362838b0272 0x1b9c1ba80e1000a 0x2c8c16441238c0e) (w 0x13f474f88c5045a 0x281c36486ef0b06 0x3640918927140a 0x1ddc0708005062a))) (q (q (w 0xdd438787511246 0xcbc16582df05c6 0x2d3420f826504d6 0x20b43c883b7076a) (w 0x6ec3a389cb148e 0xeb448e88c30132 0x53c08586e70c0e 0x86c0dd409987a6)) (q (w 0x2661e98099052e 0xb6432d8e490579 0x11c44738c4481c3 0x110442088dd0882) (w 0x2f744758a451522 0x3622091c5ed1746 0x10520fbcddb1b76 0x95c0fb82e905f2))))) (q (q (q (q (w 0x105210dc7231e0a 0x902116c3ad06a6 0x1da42da822d0b66 0x15842ae85ed1462) (w 0x141d681230436 0xd4c36080570d76 0x9ae74085d8845b 0x1409185ed045a)) (q (w 0xd4c36080570d76 0x1a0c29a8d26845b 0x7dc34a8e83067a 0x86c11682ef05d2) (w 0x1b0402b85ed0246 0xeb435d800506a6 0x160c2d48a808437 0x1e640b88a3d0af6))) (q (q (w 0x15141a98b4d0132 0x1474118422d83a6 0x1a0c18e8c1b0686 0x25541168ce5139e) (w 0xba417988551a86 0x1b0402b82f505de 0xeb435d800506a6 0xb2c35a821b1176)) (q (w 0x8c428e83f6845b 0xbfc17c84271a86 0x328c7554273882a 0x2c0c66d8613090e) (w 0x26c505876d148e 0x29fc1818c6310aa 0x15c1398ce5049a 0xb2c45d83530d82)))) (q (q (q (w 0x294c08589b30b62 0x1aec00285b50436 0x8b2139c6b5075a 0x1b0402b827309fa) (w 0x142da89b306a6 0x8b635a821b0d76 0x32b432e8c590881 0x350c4e886991602)) (q (w 0x350417782c30332 0xbfc1fb8d4284e7 0x9ce6a08273082a 0x1bf43b6862701ed) (w 0x350c04d86991416 0xbe463d810b10aa 0xb2c206830305fe 0x197457985dc81ef))) (q (q (w 0xa5c38b89ec852f 0x9cc07b84150586 0xeb41a986c100ae 0x16d44d985b11176) (w 0x1ad410d86bb000a 0x15ec2278ca081ef 0x226427e8a5116ae 0x74c04c817102ee)) (q (w 0xbd4179885512aa 0x26cc45d86c100ae 0x1ad435d80050b6a 0xd4c07b8ce5045a) (w 0x10f477840998436 0x1b0402b8ca30876 0x336c35d800506a6 0x26c505876d148e)))))) (q (q (q (q (q (w 0x86c35a89b31176 0x184c2438eab075a 0x26c505876d1606 0x93453f830310aa) (w 0x339404c810b14a6 0x16d44d9822d01ee 0xd4c36080570b62 0x22ec1d686bb000a)) (q (w 0x26616586b50436 0x294c6a2836d0881 0x3a9a04dcc4504ca 0x1d0453f82ff05f2) (w 0x15c1398ce50136 0x1aec00283530d82 0xb2c35a821b075a 0x3aba04dc10b0132))) (q (q (w 0x1404d84fd13da 0x264622821b0d76 0x26e1a986c100ae 0x26c17782e91d4d) (w 0xd4c36080570132 0x1ad410d86bb000a 0x35b4770857a8133 0xd4c360805709fa)) (q (w 0x26e1d686bb000a 0x173c4f58ba90cc9 0x2d1c2a1811d164a 0x15dc2bd85b501da) (w 0x4742b740f789fa 0x17742a18e330256 0x206c22a8de9163a 0x15c27e8e9f01ee)))) (q (q (q (w 0x16d435a83530d82 0x86c04d86bb000a 0x2641b0409b8132 0x173c33440f78136) (w 0xeb407b8a511c7e 0x1b0402b84fd0132 0x3de35d800506a6 0x4344c48177191d)) (q (w 0x38d45908ca31502 0x160c45d80f70996 0x1ad410d809b09fa 0x141a986c100ae) (w 0xd2c65140f78d76 0x72c0ea889910aa 0x26404d80f71502 0xd4c35a821b1176))) (q (q (w 0x1afc0e588b28133 0x1f941558b3e8137 0x16dc5358d8b0cd2 0x1b741a48de91c7e) (w 0x328c2fc8aab0ac2 0x26c4c740f789fa 0x32342d0409b8d7e 0x16dc5c0843b087a)) (q (w 0x74e07b84fd1c7e 0x86e67d877b0fad 0x9d44c789ad0b52 0x224404d81d30a8a) (w 0x281c35f83ad01ee 0x1b0402b85830132 0x26e35d800506a6 0x26c4e48e351701))))) (q (q (q (q (w 0x14360805709fa 0x26e1a980990d76 0x1a4c29f89190dc1 0x301437240f789ea) (w 0x3bc5c641d38bf6 0x16da116cd610d0e 0x1aec002822d17a6 0x1b0402b8bdd075a)) (q (w 0x2641a98a070136 0x8b455c85b6849b 0x1b0402b84fd049a 0xd4c1d686bb000a) (w 0x2e0204cc09b0132 0x26e21e855d09ea 0x169a126cef91701 0x3aac2c185990436))) (q (q (w 0x2f7413a848f135a 0x1afc4b884d50a8a 0x8b42db80991e1a 0x141d68a0709fa) (w 0xd4c36080570d76 0x36fc2438b848437 0x49c0c2873d162e 0x2a442d08a6b0fca)) (q (w 0xf0422185830876 0x29446f48ab91702 0x13542db821b168e 0x3c341d68971045a) (w 0x15c27e8a070132 0x1aec00283530d82 0x281c04d86bf131e 0x141a986c100ae)))) (q (q (q (w 0x1dfc466421b8d76 0x202c3e9878f103a 0x169429d422d949a 0xa5e48c86e284e7) (w 0x14ea155c4fd0489 0xb6e5ee8441124a 0x57216fc1130e19 0x160c5ec415d83ce)) (q (w 0xc562c0857b090e 0x121c3ea84bd0aed 0x5c40de83cd1396 0x292424e4315862a) (w 0x20221b0cead063b 0x3c6c798438b8df2 0x5042f68506879b 0x12f626c80fa884f))) (q (q (w 0x1366205841311f1 0x23322b7c629121d 0x16962058131025e 0x3cfa2d3c8210dc9) (w 0x351a1bbc09d06ee 0x1232ec5b518ce 0x1a8400246c99b3e 0x2f7407b84408d43)) (q (w 0x1bf66bb886c8df3 0x6240998e310035 0x102c4308007001a 0x16545ee8ef08e4f) (w 0xac36947338b32 0x137422a8bdd0a86 0x15dc652885d1b5e 0x21d400d84fd0e66))))))) (q (q (q (q (q (q (w 0x6e6c188610d6a 0x2ae2015cd670009 0x1c9c00d473d8c2e 0x102c42d81c51072) (w 0x6e0e186fd10ca 0x215237ecde51085 0x2ddc4b6436586ca 0x7544cb47279156)) (q (w 0x25623a0c8bb10aa 0x10bc218876d8e5a 0x16ea3bcc7bf0eef 0x102c2f68ef50b66) (w 0x1a1e34380048ef7 0xed23c0c69918f9 0x37021eac3d5061e 0x20e23c2c63f0daa))) (q (q (w 0x339a3e9c1c3181a 0x2e3400247ef97ba 0x50478281f69013 0x20860e588fc903b) (w 0x2a52412c35b0771 0x2a24002483b85ee 0x25ec0f0856e90bb 0x21244b6886912e6)) (q (w 0x15946d08e270d0a 0x95c17f82fd0a8a 0xb2c725825b049e 0x6d41a0868283c3) (w 0x13f40f5808b07ea 0x364c2d488890b06 0x21a40e888aa849f 0x15be2da8aae8683)))) (q (q (q (w 0x25ec4068a3d049d 0xd042b7878113ca 0x2f74184897512da 0x1d3474185e10a8a) (w 0xe7434a85b31d1e 0x1b0402b81e11c3a 0xad448b8f0714b2 0x78641d82cb0816)) (q (w 0x16c46818e551169 0x15bc27e8d69048e 0x20143f98a5f117a 0x1784054840b13ca) (w 0x11fc10786010ade 0xb2c45b85b31d1e 0x251a127c1e10152 0xd0620583030bda))) (q (q (w 0x1804127856f0f01 0x16cc747847f0682 0x29dc10781e1013e 0x22bc0f080a90816) (w 0x2a52127c1e10152 0x784054824f1be6 0x2a463a41e19076 0x78400286bb122e)) (q (w 0x13f400241e18816 0xca63368328849f 0x1218bc3170009 0x1a6400243418d2a) (w 0x13f633f800488ff 0x1233fc6830009 0x19b435245b58b6a 0x1a1633686a88d07))))) (q (q (q (q (w 0x16ea34aca110009 0x19e400245bb8cda 0x19f633e80048cf3 0xc9a33bc6770009) (w 0x1a4400243278cda 0x13d627a80048d23 0x141227cc4f90009 0x140c00245058cda)) (q (w 0xcae336832a8a07 0x12349c6930009 0x19b454143238646 0x1a963368a7c8d33) (w 0x12109c66d0425 0x19b42dc46a9962e 0x1e063368b2e8b73 0x12406cb4f0009))) (q (q (w 0x2efc002483b97aa 0x21f65e6800490f7 0x30aa447cc510009 0x23ac002489b8cda) (w 0x237662a80049173 0x12473cc490009 0x2c400248eb93b6 0x20fe41f80048163)) (q (w 0x331247cca0f0009 0x210400249198cda 0x251e5fa80049083 0x326a4e7ca510009) (w 0x9d400249db8cda 0x280e3368c9284eb 0x123ddc7bb0009 0x31a40024a0f978a)))) (q (q (q (w 0x288e65280049423 0x12512cd6d0009 0xf40024a519ad2 0x29e66a48004807b) (w 0x1a9a53ec66d1985 0x19b430446a78cda 0x2a0e54380048c13 0x12543cb6f0009)) (q (w 0x8cc0024a899bd2 0x2a5e3368d8c8467 0x1255ecda90009 0x19b4709436d86da) (w 0x2c5e713800495e7 0x12123c2470009 0x385c0024b219ac2 0x2cde5e38004965f))) (q (q (w 0x1259fce370009 0x38c40024b439c6a 0x2d7e7198004969f 0x1213dc27b0009) (w 0x3a400249e793ce 0x2dae5dd800481d3 0x121dfc3bf0009 0x39ec0024b6f9a0e)) (q (w 0x1076336841c96ff 0x26025c6c66d1811 0x19b472c49818cda 0x2ec63368e70974f) (w 0x12562c66d1589 0x2744002416b82d6 0x1f3633687cc93a3 0x12563cac70009)))))) (q (q (q (q (q (w 0x3b840024bbb9dae 0x2f0e3368f3c977f 0x1208ec11d0009 0x3bc40024bc59d56) (w 0x2f263368cb4978f 0x12435c66d10d5 0x2a44002485390a6 0x1da63b480049523)) (q (w 0x1aaa5e5ce8f0009 0x18cc00246ab8cda 0x2f366d080048c67 0x122d9c5b30009) (w 0x1f1400246498c92 0xea61d480048f8b 0x125eac66d1c21 0x1a5c002487390e6))) (q (q (w 0x249649280048d2f 0x125e7cbcf0009 0x383400249a99352 0x2ae655c800497b3) (w 0x121fbc3f70009 0x2abc0024ae795ce 0x25de4bb8004955f 0x125a8cb510009)) (q (w 0x29ac0024b119622 0x1406280800494d7 0x27fa158c2b10009 0x2b6400249ff8cda) (w 0x2b0e561800495b3 0x12118c2310009 0x17ac00242ab8556 0x2ca63368b288bd7)))) (q (q (q (w 0x120b9c1730009 0xb6c00246178c2e 0xa5e14b800485b7 0x12071c0e30009) (w 0x2d1c00240f781ee 0x80e1018004968f 0x12091c1230009 0x26c002425f84be)) (q (w 0xd1633683448137 0x1226ec4dd0009 0x1be4002465d8cba 0x1be639980048cdb) (w 0x12399c73d0009 0x2c24002473d903a 0x162b78004903b 0x28b22b7c9f71275))) (q (q (w 0xe6409f8565166a 0x27de1278da6827f 0x246a584c6270de1 0x19140644b3589aa) (w 0x1bb2064c7010dfe 0x19c4376478b8f16 0x1964233865697cf 0x2fae26f8dfa88cf)) (q (w 0x2e1a13fc64b04fd 0x1aec4884bf589aa 0x224c0e588b497f3 0xff40bc83909127) (w 0x19c4758862082f3 0xf6c47e8c771242 0x245c26a85971252 0x1f84460871d1246))))) (q (q (q (q (w 0x246c0ec85a91872 0x2f7443084b9095a 0x160c4888bc30aca 0x301644089c90a8a) (w 0xa24603c4091225 0xa0e14182898216 0xa0c49082a9180d 0x24a461c88c11246)) (q (w 0x1e6c5ee84b91392 0x16a43eb882d0fc2 0x22042b2886103b2 0x165c48d85450b06) (w 0x30e2141cbc317ba 0xaa61f0858d1952 0x1b5429a85d71871 0x16ec38086ff1752))) (q (q (w 0x245a604cbdd0b3a 0x191437a8923050e 0x115411485dc981b 0x1bec36a8c390453) (w 0x30241f88cd5181a 0x3b1c46284091226 0x246c085854515fa 0x248a1f8cbdd16fa)) (q (w 0xa0c1f84afd9746 0x218448d81d90822 0x244a141c8810aca 0x248c1548ba300f6) (w 0xa0c4948c3917ba 0x1594430891b03b2 0x1f843cd82891102 0x76414189291b26)))) (q (q (q (w 0x15142b288611236 0xa0e5e184111102 0x16ec32284e11871 0x245a144c9291786) (w 0x39143cc8a3d094e 0x15140ef82891246 0xa0c488888107a2 0x33b2144c91b0216)) (q (w 0x2c0438084030542 0x2df631f841707e3 0x30e416582d715f9 0x2f0c5be85831862) (w 0x151408582891236 0xa0c488888107a2 0xa0c60242899252 0x18fc20b828307e2))) (q (q (w 0x1c042f28a3687e3 0x16f44214a378c8a 0x17641638917019a 0x335415382ad0daa) (w 0x151458087010df6 0x175a156c8a31bba 0x2ea429a89171e6e 0x28dc49182ad0c4e)) (q (w 0x228c0f7805302ee 0x160c61c8f271bba 0x10ec20b89110a8a 0x22040ef83f10b76) (w 0xab61418bc30aca 0x228c0bb813b1a19 0x1e6c3a78743083e 0x218415685a90fc2)))))))) (q (q (q (q (q (q (w 0x15140ef8bc30aca 0xa0c488888107a2 0x4ee49482891236 0x9da144cbdd1785) (w 0xb5c16e8b1502f6 0x1c7441683b3076a 0x1f5c34586711246 0x31dc12182a90fc2)) (q (w 0x2e743478bc31b26 0x151448e81df0b1a 0xa0c488888107a2 0x4ee48d82890276) (w 0x37520bdc43b1c79 0x9de3f98bad160a 0xf2c0b88dff0e01 0x9dc33983b30772))) (q (q (w 0x129c3f087d50e3a 0x10340858e03122e 0x2484488854513da 0xf6c6f88d9284ef) (w 0x24442a282771252 0x76409d89130506 0x15845ee88811236 0x3bd213bc9211786)) (q (w 0xa261c98ba305e6 0x16ec14482771245 0x4ec4898bc317ba 0x10344ff42779872) (w 0x2f7409d89130506 0x228a09dc2771786 0x31dc38e86711d5a 0xf6c6c9858d0fc2)))) (q (q (q (w 0x15140ec813b1252 0x246c14189111102 0x7662b28bc28277 0x15a09dc13b10c2) (w 0x4ee09d82778d72 0x3cea03dc07b0859 0x12c4075850517ba 0x4ec0c581b1035e)) (q (w 0x12c45ee40eb8a2a 0xfac08481ad1e76 0x37bc65c851501d6 0x2f0a075c13b0316) (w 0x9dc0758ca30ac2 0x3ae13b81d90276 0x1ae400f859917b9 0x1ea075c0eb0276))) (q (q (w 0x75c4308913074a 0x3ac5e1410983a2 0xb2c16e8afc81d7 0x32ec33b857683b3) (w 0x280c33785f50dbe 0x15c39889c90956 0x32fc2b285670116 0xe942168d3d0096)) (q (w 0x11042558ae88507 0x67c0d181050e62 0xa0c372816f0bfe 0x72c4408d3d0096) (w 0x70c1d2842d1146 0x1cec2a68b748507 0x2ae45fe84e88513 0x2d0c12784ab164a))))) (q (q (q (q (w 0x52c50c42a9978a 0x10b425a81790882 0xfdc0588a5b0e02 0x149c34240b187fa) (w 0x1ec37f839b02f2 0x210c1fe80b10212 0x754489888110c2 0x246c68081cb03a2)) (q (w 0x2182058c1c31146 0x72c48d42ad9a72 0xe4e2d782c79146 0x22439880b11409) (w 0x5e41c88a5b02b6 0xff4084807b0736 0x70c4518d011226 0x2202058c91b0726))) (q (q (w 0xab40588109858e 0x41e08388428163 0x32fc50240b18162 0x5e60e1816f13ba) (w 0x296c163cd011225 0x5e41f8c1030727 0x70c06780d50116 0x10b416340d58212)) (q (w 0x5e608481c30346 0x244c21681a11abd 0x11e42208d010a2a 0x12dc0e1817902de) (w 0x296a063c0c70212 0x32c16383f787ea 0x4240e1816f1392 0x35406380cd07e2)))) (q (q (q (w 0x2f12065c1090386 0x5b41d38c151786 0x34f4019803104c6 0x3404489842d0212) (w 0x381c46240338386 0xa0c0d3819f0066 0x1e346808913085a 0x32c061810501fe)) (q (w 0xce0e181091236 0x1b407680311189 0xcc00c81650187 0x32c08481c3018e) (w 0x35c1fb8ec88033 0x15ea019c1090386 0xcc05e842d0352 0x3c40768d011226))) (q (q (w 0xc400c8109118a 0xce06581c302ca 0x4dc0d680eb0d51 0x3403f807100da) (w 0x5bc0b280310066 0xc606581090386 0x640e1817901ad 0xc408183930062)) (q (w 0x4940da40198212 0xe6c1d08a5b1a7a 0x57c0ab81090386 0x42416383910112) (w 0xe4416340318032 0xce00c81090112 0x6aa05ec2a70809 0x296c69e80cd0186)))))) (q (q (q (w 0x4240e1839b0742 0x6401982c70296 0xe9477f8a048187 0x244c52d80cd0032) (w 0x30c01983471a02 0x15a063c0310386 0xacc2208a190d66 0x31c462806f00da)) (q (w 0x249c69e80d7019a 0xe941d0839114b6 0x41407f8d011226 0xcc0618167068e) (w 0x4240e180190062 0x42469e82c68033 0x422018c0190096 0xce00c804d1946))) (q (q (w 0x40c0ad8a5b0859 0x10b2061c1090386 0x6d404480c50722 0x340448980c30066) (w 0x4240e180190062 0xc2c33f4019820e 0x6600c82ac8063 0xce489837f002d)) (q (w 0x64489837f1845 0xb2c31389f48187 0x272c5458376818b 0x32e41686ec818f) (w 0x26468740d58f26 0x26a418d8abc81d7 0x1078c8e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,297137347494770285183347638311),(2,1121525515335147634),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,239478555724302879372056982676053456799775627191435274),(12,12214255649),(13,118207700803608),(15,14362820694),(16,3407841001077535926276414782881841),(19,15200680102428179562528),(20,515043509127709532471063355532),(21,124259243802738),(22,72846304000435343800713398),(24,134154512384051),(25,131654728311047647039731663673276369076508685232656145234966790154),(29,69521204589650608743833750),(30,9187577556224219463794),(31,9335174030110903435477),(32,1139543212648267957),(34,76473450484245341574242449),(43,14362787926),(44,9298239962826049708049),(59,1121523314298642585),(61,869298094524858422),(64,53199119357152700186869899),(70,76472122120488911333630093),(72,544755279439118145865691332752),(73,515044717463179285298995609736),(75,66498926925102680015872140),(76,16173719607),(77,1121522765482598514),(87,11678122127),(88,139100435169313),(90,58035302232911941988392974),(91,1139543212648169641),(94,9298023808194401697969),(95,75264192533143952200892568),(96,1499182),(97,792356585627828945952193339446),(98,71635385522569407101362208),(99,1022603762376443580140264611857),(100,9335137989766931775669),(101,1878069771875745852),(106,1445724207648178236),(109,2535548817783202240660741470543901),(110,708186330525489717430808944659),(112,61151790221315500427210358911792193550),(113,1139547609688113266),(114,534854176828936409132123234440),(115,11806740428032691372064),(116,1139534962821079154),(117,1117025211222769719),(123,9187451444438664429682),(124,64987511238522682488291475),(125,123314123386405014953541657),(126,71946493676246668789299004826024402958),(131,1139547611097047154),(133,1425454),(139,117659959230487),(140,17780452848009533727295386665674227718),(142,128657626144882),(145,9187564043225575850098),(146,4482848325663525781442146834940040),(154,9187455941986816770182),(157,977381185167450166),(158,1117021914566713464),(159,1121528263040491673),(160,1121528813870252205),(162,19647221536763092773609498),(163,297137347494716231541116469282),(167,19647258389713345988214801),(168,279803768576604364068803043350),(170,616559730283776518244101374091),(172,160949132097932087276167487502),(174,4462667441651053929332178511077516),(176,111225787599529900205940815),(177,139103993348301),(181,124257096065138),(185,1058472916428152946),(186,36574175444396339576037408),(189,136354006147224),(192,8377647825138995449960361045000223),(202,1364634672860545038),(204,1139531664017686696),(206,534852967607865303783185719431),(217,6775032974612055878588697816588302),(224,9335174025161289031864),(226,85772107784223),(227,10470162465),(228,9335137985368885264541),(230,8892371075658583056529),(231,2398324453952106733582),(233,1121528812863619241),(236,616563962594186882825452920877),(237,129206643695786),(238,139104395567134),(240,106114750734351),(242,1139547611097399374),(246,869298093518168209),(248,76171514199765411257778348),(251,9187564043223227007144),(252,194621209362531),(253,91819019944070),(254,806238351946498182),(255,98416089710726),(256,124804368777350),(257,968391028141899890),(258,14905419600110310195234),(259,92918531571846),(260,95117554827398),(261,99515601338502),(265,1062974317032202355),(267,977373488317800582),(268,52591188072104872689000474),(269,15435522103),(271,9335137998015349260457),(272,10847144912192706764806),(273,544754674348460531560388747278),(276,1044962121572753543),(277,1040455772025577647),(278,343044507442738779007729504566237886537760),(280,626470506182407361891413753970),(281,134155586953330),(282,8892366585803186692230),(283,100610615795727),(284,1035927981531652230),(285,29319698112943135964528654),(287,139104395829436),(288,623994626214580122774450634929),(290,990907379225952402),(291,1121511768487010418),(292,11806208973589243486237),(294,1035946675981140177),(295,14430134386),(297,127001244287006),(298,8560329700476840362167),(302,34155733468823776454246414),(303,626472923849592648565219623026),(309,8560329705972183736494),(313,75264635322574959376261330),(314,1139547609486778482),(315,14362787955),(316,10994736881380184383498),(317,1139547609687883890),(319,9335151492319476555933),(323,42041784819369028507202486142413168672),(324,240186664709775253519741476889),(325,1053944579064430763),(329,1414190210337841178),(330,131948912058401),(331,616567892599378012461369319538),(334,9335174029561348718773),(337,963853889651286094),(338,1058470170803470504),(340,1139531666433908850),(341,8117535768617138929778),(344,76171329727822726621274226),(347,12987624771178794827801),(348,11142342363015744405542),(352,12322934001327489499150),(354,100067437764751),(365,75264155635162102235725938),(367,86441110935733452277014553),(390,128655411044499),(394,63472184558449734371762190),(395,100617462112370),(398,11621714496409299034126),(399,1121524415823773900),(400,9150666050926625734753),(401,102816350888050),(402,837769598330101906),(403,819754100241612915),(404,837768498751094899),(405,837769598262722675),(410,25942769225122153660669548427196984680334556897306),(411,1139547609688113333),(412,8855405529915917942896),(413,517249969341432039186687935647780430217282),(416,136905640812658),(417,139102986346675),(418,9335169526511544508531),(419,7969808679346279465096),(421,1085494517279621265),(430,11585361481450729627674),(432,37781108803955435071840270),(433,3894502447669697258207946639400982),(434,1116971880478400527),(438,1017931727581429874),(440,75263602214811197378969750),(444,66496823744058005491163275),(453,9335151512113034797232),(458,9187577553474769576146),(468,41875732783973988881666786822137716850),(469,1116994424628682904),(471,9187577559522083528914),(479,9335174026812368273522),(480,1049465171511795922),(483,1085497268139303115),(486,1139543212648005808),(490,11585073224685896048666),(492,14508844018487257410486286),(494,123617277192009961460531234),(495,279803768244540444497489870862),(497,2515266397298923014271456770277404),(498,11585037196439035723823),(524,626461135862990148017496252430),(525,91282459710525253729247246),(526,16644751475),(531,9187564043226314358957),(532,139102785249468),(533,29319845686888028321480733),(538,5131994386817142767799981299720206),(539,53199119357155448965939336),(540,14794739153262386675778),(546,37783396411922745173434400),(548,105557411618831),(550,12027736550504451858438),(553,12322785372643577421855),(558,1657386792527667271),(561,1288114707726852110),(562,37783211921946417352228890),(563,61146921975065661993044060364001869858),(564,163425615864559321056148537350),(566,1035928528602734689),(570,1139543211641249949),(573,7084342435913606955041),(574,435805674616520401644369838214),(575,139104664068210),(576,12886147105),(577,128102769434758),(581,14206428078128464511811598),(582,1486246156249423882),(588,9335174030110903435433),(590,10551803340134145040398),(591,1292566082363932698),(592,517249969260297448407461202620828797698114),(593,8523188491806907154567),(595,12987016787981637378080),(606,136129065463146919049809389030130734678022),(608,2398346971400487747601),(620,12281446446),(621,2398346975798534291481),(622,118207097659506),(624,75264524664630714949877934),(625,34155991687204313848209440),(630,16107839632),(631,1139547611097038878),(634,118211795902578),(636,14295916658),(637,1121523315976626377),(638,134155586912370),(640,1017931725836279922),(641,14161174642),(643,1044962122311319761),(646,11584825526706189361181),(648,10551929459065653248025),(649,1134992873239355453),(651,126458670014677),(656,1139543212782420168),(662,12322825909438941618190),(670,972895731307823254),(676,123314123386405015691821122),(679,869298643206905886),(680,1531950),(682,72845344589573134576918664),(684,14362001441),(685,458071970269077539887304269856),(692,14508844018487257410486289),(693,119311374590104),(695,8855301948774091194429),(703,128657223237738),(711,247617025508219547944967749660),(712,307039356319737415769300418588),(718,139103993176251),(722,968374535333167168),(723,9187523502580646174871),(729,1121523863517569138),(730,129208120270962),(731,15705358563),(732,15436898419),(733,15705333875),(734,3579064710499651502097),(737,297140974714950986839901093940),(741,1121528812594897041),(746,1121528814205984849),(754,1121528813870096557),(755,9187527987483609186358),(756,195614173281016867888986054670),(757,76473745564587181741637746),(763,69823436013043914066174088),(769,9150670557827942711496),(770,581900130225930512271197724686),(772,9335169523209788039283),(776,9187523510829668024489),(779,1058472920589369458),(780,65288783476248604570755208),(783,1139539913509404845),(785,72539091244504667975401504),(786,8782530966338704681682979587874833),(789,16107307089),(790,1121523314097250473),(793,9335174009766783688818),(794,307042076882487431396084695084),(795,13429788193594314162220),(798,1085496716369961130),(804,1103502867535650930),(806,126458267328694),(807,15827815375332908326944),(810,37781108803955435071840278),(814,8892389116448593330290),(822,9187446934790850691186),(826,828762947891413043),(827,134705409843314),(828,134705409581170),(829,136352327458880),(830,124808731189362),(831,134154512908402),(832,199027308986435),(833,1135043461982617715),(835,124258908258418),(838,279807093454649707523289243680),(839,4612122915974116933661),(840,139104933027954),(841,136905641074802),(842,842271545871089778),(843,139102516559986),(844,117660630016064),(845,52174511276858908223245567086349860904),(848,1139547608681250930),(849,111611974123661),(850,136352327688256),(851,9150688572223633391731),(852,118211057238130),(853,1135041810433212531),(865,1950141653927059482),(867,37783396411922745173442592),(868,1058472919313989746),(869,792352958149339777467081490464),(870,911220587444230069240163860512),(872,100059182391311),(873,7564079388915934544008),(875,14765187219),(884,55315034689386229911437448),(889,9187537022728397291723),(891,1139545409993547963),(892,9187519001731743850610),(894,819734300642762767),(897,65289410557456870878118033),(898,1116992773347090489),(899,14351864145614343323654),(900,3121521),(901,14499438098204019736582),(902,10551893420373096783894),(903,14315123789751604543522),(904,14942159955973048975366),(905,15089733908562725388294),(906,15089887040847405711394),(907,1085497268072161446),(908,118210990121095),(909,3514655),(910,3547451),(911,1053963272775196819),(912,279805884528870633537433624608),(913,1121528813870317752),(914,9335137998015349202993),(915,3246987287826171904014),(916,2957581),(917,56826413324833400894414988),(918,12322780866295170981919),(919,3547409),(921,8671010167118120976498),(922,1135019269840666778),(923,3449113),(924,3547417),(925,86441406191725022686732313),(926,75264524642104469267742834),(927,3416349),(928,136349106503713),(930,3121439),(934,1121530462063755417),(935,3547423),(936,14499591230488700059682),(937,14647165183078376472610),(938,2434136767347830231678982132613144),(939,14499591248083033849922),(940,14757935753601934344246),(941,111225787599529898595065903),(942,3186983),(944,98967590625448),(945,3350823),(946,3186987),(947,616564265785070719723181228206),(948,76473745654662473360932978),(949,500937519657846361915921888264171255619631),(950,12322758346097809547295),(951,1085466478256726161),(952,3481903),(954,34155991687194967395319822),(955,183622938517535),(956,233650717581343),(957,623997044324487282062639145134),(958,4868087824949240466246910385815582),(959,20771479611373918284407259527203119136),(960,9298280537014675341427),(961,3383611),(962,9335174026812502778061),(965,1418702609883955260),(966,132505379938449),(967,80273610948675),(973,3547457),(974,3187043),(975,111234162421339913628229664),(976,14462787848422581518390),(977,14647165200672710262850),(978,14905509706191610757174),(979,14942313105852063088706),(980,792357796324581029851909455904),(981,1121528814205984944),(983,23879015370789649801011222),(984,3187019),(985,23878683284360327426474001),(987,3318091),(989,9335174030109561127026),(991,3481935),(992,3514703),(994,9187564043223428407410),(995,2892119),(997,75264524642103368145567896),(998,1139547061341495411),(999,1040455772226838663),(1000,114912522731674),(1001,8892199941622528671777),(1004,111225344855148633803726895),(1006,8892393620597372199057),(1007,3219811),(1009,80273610948638),(1010,1035908187906162790),(1012,129758144053387),(1013,139104932765884),(1014,138553901629564),(1015,9335174015815440072885),(1016,12987052816778924843040),(1017,3383659),(1018,139102651064474),(1019,3481963),(1023,9187446939189165613191),(1025,515041091276016251770177159303),(1028,1035946121862733938),(1029,1080944184179867760),(1030,124259109388402),(1032,616564265785070719723181252782),(1033,10552447388416030793742),(1034,121510599155912),(1035,810742502202245148),(1036,279807093454708262015361998880),(1037,1116972981198831736),(1038,1121515066619011186),(1039,1121502422503882782),(1040,309519165923789306921090277405),(1041,1139526167331815457),(1042,11584821020907001929754),(1043,11806208973589243494429),(1044,132505983885488),(1046,3416445),(1047,34156139261156903793066016),(1048,72845455256526777952116878),(1051,94905289007684416478355482),(1052,10201727009),(1053,9298276030116244635762),(1055,124259646742642),(1056,9187537021627811831922),(1061,126458267099283),(1065,1139547610090717298),(1070,1062978720179241074),(1071,819738705199775883),(1077,75264524642086874934255731),(1081,1121514514984001650),(1085,1139547610761887858),(1086,1121511768218574962),(1087,11142698173774585741350),(1093,121510062260368),(1095,76171477279255118197964914),(1097,1053928081825996833),(1099,869296444452053127),(1101,9335169523761758765171),(1103,95662813470735),(1104,129208119345182),(1110,1139535512979595432),(1116,9187564043225643262066),(1119,9335151504415446753448),(1120,1121528814205984976),(1122,819735405792378934),(1124,837768498281513018),(1126,864771402066083904),(1127,23879015370781403396653070),(1129,80273610948686),(1130,9298239962829606625341),(1131,1117010367413059752),(1133,80273610948704),(1134,1139534964968824946),(1136,9335151511563212128460),(1137,8296213655892576140887563882840074),(1139,8892389116448459006066),(1140,18136064199188913963900942),(1141,1058473471284658290),(1143,16617114724944771795730637837180223498),(1145,1135006073687965820),(1147,1360184397399375886),(1148,139104060350578),(1150,309519165923789306921090285597),(1151,123314123386407213708361757),(1152,15772074014),(1153,309519165923789306371334471709),(1154,61057616682885269330567226),(1155,76473745650166570851860680),(1156,1139547610761756872),(1157,15436791838),(1158,119311173255368),(1159,34156139337730741036646417),(1164,76171514199764863985320051),(1170,75264155639667351533183090),(1176,118479157797546218477649944),(1182,5111711971772808855189187672096916),(1187,75264524660127114651353202),(1193,15237492522483032907790),(1202,684613670256779321),(1211,76473745587108476802629746),(1214,136352327729185),(1215,1059696320886729280101571313679),(1216,15436791923),(1217,9150666030035837517881),(1219,9335137996364806938800),(1220,136351656935452),(1221,138553901891708),(1226,594269252609198019654694723610),(1231,126456320933946),(1236,1139547609687761010),(1240,96718677547955176427749399),(1242,9298212957725321977899),(1243,475406757559489587491872391193),(1246,64986551913254707258335368),(1247,64987289796530653948436616),(1249,13429788191944845393964),(1250,131948911910927),(1251,12322934001327489499206),(1252,14832836817),(1253,3383583),(1254,2629919),(1255,118761685827698),(1256,1139528917520367730),(1257,76472675437228434505547921),(1258,106394622792095407274688544),(1259,6493974569610130817105),(1260,1292568830941724704),(1261,8634067136076064587891),(1262,119311441690777),(1263,3383599),(1264,12986944725439260139551),(1265,1135009371148263485),(1266,911200040096166663786538475568),(1267,9335174000970690699378),(1268,15771574302),(1269,119311240405195),(1270,16980353224),(1271,12886081569),(1272,309519165923712734181814820878),(1273,11806425149669892284448),(1275,1053960520640577650),(1276,1040450275608043655),(1277,15436791929),(1278,16644882646),(1280,871582329921136331657411215392),(1282,16644751542),(1283,16644882614),(1284,120959836217483),(1285,11142315338119512449038),(1286,91282533294896190184472590),(1287,972895729294139506),(1288,1121515066753458290),(1289,614054529363309102598229131288),(1290,515043206896254627164032450700),(1291,109962371203209),(1292,118211527385238),(1293,14508844018487257410519054),(1294,10551974489564368805902),(1295,4381461043096104420541146531512456),(1296,7859033637662647066764),(1297,120956816351346),(1298,8338896697503398379634),(1299,86322065752142),(1300,1139543212648366288),(1301,1044962122311065775),(1302,1121523864993988761),(1303,19647258394216945615552526),(1304,1085495068377948360),(1305,1121530463808848073),(1306,12952387614),(1308,309519165923766780676683456544),(1309,851266649557827614),(1310,3514721),(1311,2892097),(1312,138548935098401),(1313,1080969470195408960),(1314,1121530463808970968),(1315,3416379),(1316,2580767),(1317,86322065752122),(1318,1134987379708313724),(1319,9298280541963685331113),(1320,124259243827314),(1321,9150639005139001606187),(1322,19647258394225192422604814),(1323,9335174031760305217724),(1324,16644489294),(1325,7121262966551994310710),(1326,117660630564928),(1327,14362787870),(1328,3547439),(1329,117570471193471488694116358),(1330,138552827887740),(1331,139102315430088),(1332,8006855301971831169081),(1333,1058464120469282930),(1334,16644751456),(1335,14315123807345938333762),(1336,136353804664890),(1337,16644751390),(1338,16643448862),(1339,16644489246),(1340,68311208710241123220471862),(1341,118761685434515),(1342,9298280537015010918515),(1343,136352328237120),(1344,16644489312),(1345,1139547610090455154),(1346,136901546549337),(1347,8671014676764995158130),(1348,118761685311602),(1349,3383631),(1350,1121514518809354390),(1351,9298280537558256320614),(1352,1139547610493419634),(1353,10551893412126692392967),(1354,9664061455),(1355,9335169526508390031475),(1356,1139543210634641553),(1357,121508719665298),(1358,1044962120432017583),(1359,8855274878243026100282),(1360,8486340029205837258813),(1361,9187564045424129581225),(1362,9187564043226314375342),(1363,19647110820264355939139598),(1364,309519165813032273038830600224),(1365,1121514518809747640),(1366,7563885732483294199948),(1367,1121525514999603314),(1368,2170465435547780508135207559380998),(1369,132505111175335),(1370,123616354661143794283773986),(1371,1085494517749383337),(1372,1058466873208397938),(1373,1035930179346415643),(1374,1139547610761625714),(1375,3481969),(1376,10551785325185745502233),(1377,9187537018878160076914),(1378,16643940430),(1379,74962293205176722878677106),(1380,11806208971939372072977),(1381,279803768576604378913216659487),(1382,65288746528717261354746001),(1383,7084382987553988771984),(1384,37783211921949166198521888),(1385,118211661627592),(1386,65289669010057027776749704),(1387,118477903405421912725274630),(1388,626464158805286995980201558130),(1389,136355885326525),(1390,13023910258534991126560),(1391,8276094665860160089353458796740640),(1392,11142315338119445266446),(1393,455612715245090992391564951686),(1394,19647258394225192691040270),(1395,1139531664151781490),(1396,111064097464474),(1397,52174349017582079009859655311515041832),(1398,1116976274834137118),(1399,1116976274834137143),(1400,62870046285209169762017416),(1401,9298280536463375671411),(1402,129207784136843),(1403,1711498158918238268),(1404,129207784038539),(1405,1139543212648317098),(1407,32644945066126123295170586),(1408,139104060407989),(1409,3416427),(1411,871582329921136333856434470944),(1412,1711498158918041660),(1413,1080992561818869838),(1414,7969961829221534875678),(1415,15436791990),(1416,6862796847897752903769),(1417,1121530463137374361),(1418,14020088508102268911676),(1419,1139547610493157490),(1420,85772107784222),(1421,7084252354570109820987),(1422,118211594215559),(1423,995413729243398294),(1424,8338874179505261527154),(1425,118211594018951),(1426,128657626120396),(1427,7084401006900703273116),(1428,76171514199764863985188979),(1429,7084387452663326171179),(1430,968384983914987671),(1431,118208976740466),(1432,16644882462),(1433,1080962878159519856),(1434,819717260024864822),(1435,1139547610761724018),(1436,58337054090517623562469515),(1437,136905573728361),(1438,9298244509318241558704),(1439,128107534303346),(1440,29319845722916825407553568),(1441,118211527385202),(1442,3023201),(1443,118761685434482),(1444,139103993176218),(1445,968386083359498375),(1446,11806479192865622065184),(1447,118207835979890),(1448,1139547609419292786),(1449,118211594494102),(1450,102265051635847),(1451,14094540954),(1452,864776895597092923),(1453,64383048328715367900954771),(1454,827014072463315075702471385119),(1455,128107534688370),(1456,75264524664630713406521488),(1457,11806479192865420607517),(1458,9298244509318241820880),(1459,1085497268139204777),(1460,13356005721448725102666),(1461,1121520564311597170),(1462,1121528813870252208),(1463,1058472919582457970),(1464,12986944727638752886807),(1465,8892375597952793968813),(1467,29319698112917294823981070),(1468,390660774542806199975480254115423709274138),(1469,10551803340134145040406),(1471,120958829617266),(1472,1035946675981140168),(1473,129207784300683),(1474,1589814654229102662),(1475,29319698112943136233275424),(1476,29319698112917294823981078),(1477,13577312604388730871887),(1478,819754099772031091),(1479,1085494518957400233),(1480,12987052816778052313120),(1481,123616834470152191827386402),(1482,55616491349509745386070151),(1483,9298280541962477576307),(1484,12886179873),(1485,10551929453568162258958),(1486,4612122915974116999197),(1487,118761685926023),(1488,9335174030110903369933),(1489,1121528813870227632),(1490,98967590600734),(1491,16644882547),(1492,15906521293),(1493,10551929453568162258970),(1494,124829707924541934716543018),(1495,37783212016548400826384464),(1496,15435980878),(1497,15772164126),(1498,1134986279256858705),(1499,98967926169768),(1500,1121523315976364201),(1501,968374535534567538),(1502,1044962122311319752),(1503,124255217016946),(1504,1040449725516931207),(1505,16644489331),(1506,120960709116018),(1507,8523368657785053610098),(1508,76171514199764863649734771),(1509,1121515067424546930),(1510,1058473471284396146),(1511,1121520566325100658),(1512,74961333870937287085711431),(1513,129207381934285),(1514,9298280537012527595635),(1515,1508759207657734176),(1516,9335173996571838972018),(1517,3579082724901046706193),(1518,136903762043084),(1519,1121530461929537689),(1520,115462278439051),(1521,9187514494833447813320),(1522,15385147569556775731260),(1523,14020088509201847386163),(1524,129206845006024),(1525,18777373921608059924054163248659177506),(1526,65289410570967669760229511),(1527,96718234826095207838384153),(1528,76171514199766513923891408),(1529,9298244509318241714379),(1530,34155733468823776722993184),(1531,1139539913106628796),(1532,102266796138554),(1533,1950094376806318112),(1535,9298240006267967611082),(1536,309519165923789313519502458912),(1537,118761684787223),(1539,102816551534646),(1541,13356005721448725102634),(1543,1139547610493149365),(1544,13577366650333239771216),(1547,14765604891),(1549,851282596369686674),(1550,34155991763778153507848224),(1551,9187564043226314358984),(1552,136903694131257),(1553,11806479192865622130720),(1554,34156139369260888915304480),(1556,1139547610761617589),(1558,544757697290793403921059741836),(1559,131947905556510),(1561,5050916748228279694518374927654944),(1562,16617053865335653605904364094353457167),(1563,139103053611165),(1564,15436529779),(1565,70427898814747242860322966),(1566,1040450275608289415),(1567,11806353092076122865689),(1568,277331515939561726010775109666),(1569,1085494518957547718),(1570,1085494518957662409),(1571,1035890043547951183),(1573,132506990485703),(1574,132506990485680),(1575,1085495067505336465),(1577,6862891410292029530143),(1579,1044962120432017577),(1580,1044962121573015718),(1582,1139543212782485714),(1583,127558852821063),(1584,129207381500043),(1585,9298244509318174679241),(1586,106115288629401),(1587,132506923581645),(1589,869298643206905995),(1591,896368328807712184896575864842),(1592,297137347494716228791800496162),(1595,37783211944482009621430304),(1596,13355924648406880313355),(1599,8892371093253520957623),(1600,127008761258150),(1602,1121523865061171353),(1603,118211594469399),(1604,1040450275608019079),(1606,9335137998014275797193),(1607,29319845686869884500394006),(1608,1139543212648243401),(1610,13577366650333038387277),(1611,1044962120432017543),(1612,14765211723),(1615,1441253589946695712),(1617,14832697501),(1619,136904768422005),(1620,5050916748228279694518374927663136),(1621,8560329705972183711912),(1622,1139544862318362829),(1625,1121523315238314134),(1627,9187523510829668040878),(1630,1085496718383489169),(1631,136903761952921),(1636,1139539913106604205),(1638,1139539913106366621),(1641,1121528812863414441),(1642,819754099772031030),(1643,1121523315305275561),(1644,9335174030111171870889),(1646,1121530463137489065),(1648,34155991763778151293124625),(1649,8855491099955487432747),(1650,138555109589116),(1653,9335174031760506552529),(1658,9187582063123053093072),(1659,76473745654662473696542925),(1662,76473450479738993033724076),(1663,972895730300936330),(1665,102258474082319),(1666,128658296430698),(1668,14020088505352482938909),(1670,10551974491763392094230),(1671,136351925583930),(1674,123615100291544634567647238),(1675,11806479192865420779552),(1676,6862837367098044964922),(1677,114859759342597481028821024),(1678,117269494144196338226946082),(1679,37781330205425513064038426),(1680,11806208973589042167833),(1682,122105197422654854925770786),(1684,16644751438),(1685,1058457524204880006),(1687,9298023790046486437952),(1688,14765605011),(1689,100067302703158),(1690,1585388571379564576),(1691,9298240006262598221958),(1693,62871485144761566481203340),(1694,7121294492848293650486),(1695,70427603630808318149271692),(1696,139102986313901),(1697,1116991675178483832),(1698,129207784546474),(1701,132506923409578),(1702,1080963972637270070),(1703,819740354534367366),(1705,309519165923766777377276010522),(1706,139102315413658),(1707,114912589840528),(1708,1040449725516693654),(1709,19647258443765338347929626),(1710,98416425255046),(1713,1035946125889290374),(1720,8523413684433464967302),(1721,1040450824424702118),(1722,118211594109078),(1724,136355549462640),(1725,1040449725651321031),(1726,19647258394225192691089440),(1727,128107534688406),(1728,127008760782983),(1729,126456052252696),(1730,1040450275608436886),(1731,1035927976296177703),(1732,1121528813870399654),(1733,1121528814205796553),(1735,102265051004955),(1736,1080966175620202523),(1737,12987070831177165439005),(1739,864790096045736000),(1740,131956832125040),(1741,9298244509318241452204),(1742,85772108308513),(1745,1139543212648366256),(1747,128656954572938),(1750,1080992561818869790),(1751,7969961829223346929810),(1753,9150422813660022513722),(1754,139104060244156),(1756,120959836332171),(1757,124806650757288),(1758,14295900304),(1759,12987016787981905813536),(1761,1085466478122246174),(1763,65289410719586457463455889),(1764,1139547609419407541),(1767,131957033476281),(1768,1139544862318485692),(1769,9298275991627162722397),(1770,13355929156955920621615),(1772,1292586425544015904),(1773,98967590600871),(1774,1121523315976298665),(1776,1134992874514653262),(1779,9298239962829606887517),(1782,1012654900665982928595003260938),(1783,120959836577949),(1787,129206710657163),(1792,8634121186418619629703),(1794,114857251103395480815124540),(1795,120956614992011),(1796,968374535332282392),(1797,869295894763380881),(1802,1121521114201645228),(1805,75264487757631218289139880),(1806,98967590600782),(1807,1085481873164558512),(1808,98967590600800),(1809,136354878406714),(1810,75264524642109965081100456),(1812,963870386016215063),(1813,12885540897),(1814,1035926881885814886),(1821,279803768724178316658479456278),(1824,6442835983),(1826,11806425149670160719904),(1830,23878056036510077672480790),(1832,2398328957001978265617),(1834,109412398870107956040917039),(1837,136349106462736),(1839,122408351372412926619615298),(1842,123315045737123898500644930),(1843,76171477058537498595442720),(1844,6369290704535133481679323430084634),(1845,136355548913776),(1846,747804643539490373091471999016),(1847,131956831314032),(1849,7121285486749087408273),(1852,12987485162342346924063),(1854,58337459990950886725853323),(1855,2069018727022511956627962493747206),(1857,1121530463808970936),(1858,6936696433976766726283),(1859,127008760971369),(1860,6936696433976766767243),(1861,9150292210922848043128),(1862,18136064199188363872485390),(1864,515036255498968831357015376006),(1865,14362239006),(1866,792729752825872427),(1867,136355147202666),(1868,12322861933837510909966),(1869,136353804320784),(1870,1080992561818869856),(1871,128657626120331),(1872,7121294487350735511648),(1873,10551803339584254976022),(1876,15436030048),(1878,11585118260681968443421),(1881,118761685704851),(1883,136354878455872),(1884,136355549855856),(1886,1080966725309087856),(1888,13614206068893428342816),(1891,120960037904523),(1894,63475689917244338323857497),(1895,7084207325725359611937),(1896,128655746220065),(1897,139102315061402),(1898,1035933474257379361),(1901,76473450479738993235148974),(1902,11806713413031996907552),(1903,7084401006901038776476),(1905,13577312604388730609711),(1906,11585393033590585540658),(1907,8560329700476840386743),(1908,8892371093803612315831),(1909,120960373588107),(1910,13355924648406880313391),(1911,74962256293718157952106630),(1913,9187564043226314383574),(1914,623997044324487282064853745838),(1917,1414215499172503602),(1918,41875550106098430973608688668591390752),(1919,118761685377159),(1920,16644882510),(1921,126456723587136),(1923,15436529742),(1925,279803768724178321057532600345),(1926,131956831862896),(1928,71335294236807155785498762),(1929,16644579424),(1931,1085494517279613073),(1933,1139543212648112304),(1934,15436529760),(1936,8855256894083166642233),(1937,8892168412026620747834),(1938,109417084915129649931599914),(1939,1040455773166362759),(1940,1135039063197065312),(1941,74961407671425480317395079),(1942,1080949679992610849),(1943,2973983),(1951,10551893412126692392977),(1955,34155069282441135797829663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568089 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e4084c4e70fb9 0x55c61b847482af 0x312c62141798c8e 0xbec04480d68353) (w 0xe6c1d0800e8507 0x236c0ea8012855b 0x1c6bd8d708027 0xb1e2398d728567)) (q (w 0x2c620586bb0161 0xb5c3cb8abf0cad 0x1ac448f431b9c8a 0x185c5034377978e) (w 0x164c2cb837706ff 0x3bc5a74377924e 0x2894077c02b177e 0xe4e5ee8a068723))) (q (q (w 0x3421d3c24f16ae 0x135c49188430ede 0x2e142d543f189aa 0x1ac48d801907e2) (w 0x110c23b891700e2 0xe9c54489cf118a 0x11042c184871686 0x20342bd86a916ae)) (q (w 0xac1918a51049e 0x8ca1d3c5b70722 0xfc61c8802b0c92 0x2f1c4628df7074d) (w 0x93c5ab8bdd1512 0xfde1c8802b0646 0x33c0688a5b03dd 0x2542a1802f0dfa)))) (q (q (q (w 0x640dd81bd021a 0x16a43ea89cb1146 0x12ec54488730a8a 0x63c2d08a790966) (w 0x20ec1fb81710316 0xe44528824f0032 0x2c7a202c83f0b06 0x16a42cb87e10d86)) (q (w 0x2a242a2891b080a 0x640c78a791146 0x10162c18391049e 0xe42ed8377074d) (w 0x20ec5a78b3f163a 0xfde127883f07ee 0x10446fb82b3074d 0x93c5ab83f7118a))) (q (q (w 0x20fc1c8802b0646 0xc8c0b884048647 0x16d4592432387e2 0x13543018922874f) (w 0x246c5ee8b870996 0x245c2db848f0c2a 0x150c221845108aa 0x121c191824f0032)) (q (w 0xfc65448545178a 0x2f14364848f0725 0xfc401c8a89163a 0x23045004393849e) (w 0xe9c5d4817b122e 0x2e2426583930b6e 0x6ec4e5891b0faa 0xfc4086812b1146))))) (q (q (q (q (w 0xc8c00c8a890a8a 0xe4e127857b02e2 0x19844918bf51235 0x2ea448b84590b9e) (w 0x151428f89eb0882 0x2d1c33f844308e6 0x231407680f30a86 0x15ec24380750726)) (q (w 0xc8c1278019178a 0xed434480308727 0x6448883db18ee 0x104447a40319252) (w 0x9741f8c6d1074f 0x321c48b80190886 0x5c401888a3191e 0x27b440a88810d52))) (q (q (w 0x13542c1824f1946 0x246c25387e10e3a 0x642a289170726 0x80458e8e0087ef) (w 0x217c4fb4405831e 0x16841bb830d080a 0x2d7c28e83230326 0x10ec58f85610ac6)) (q (w 0xdde127839307ee 0x121c5b4837f1241 0x166c0c589290d52 0xc8c2d883771102) (w 0x246c25387d50fe6 0x10ec00c8545122e 0xdde1fb85610726 0x2da450385b51241)))) (q (q (q (w 0xdfe49185b11252 0x166c4408ea31145 0x1f843a7832306fe 0x246c25387d50fe6) (w 0x158400c8545122e 0x2c7c086856310c2 0x93c1c983f70876 0xdde49183771222)) (q (w 0x1aa40b88c8f1145 0x2c7c0868377090e 0x248c26a83f70876 0x246c2c1824f0032) (w 0x22021bbc9170726 0x2c7c2cc85970062 0x5c445181bb021a 0x1f8438e874f049e))) (q (q (w 0x151400c891b0b52 0x24a2018c3930b06 0x210c2cd8c4f0186 0x645bd8bdb1102) (w 0x2f744ee88a30b06 0x1aa45ab810d090e 0x24440188b3f169e 0x1d3c3cd89c9049e)) (q (w 0x6448d85a90fc2 0x245c1c985830a8a 0x313c019403186ee 0x2f6c0df805d1086) (w 0x277408688610376 0x12b459f8b4f17ba 0x230c48e84870aea 0x1d3c3cd89c9122a)))))) (q (q (q (q (q (w 0x246c2d487e10e72 0xe4c2c185450032 0xce1bb88a3122e 0x1aa40b883f10379) (w 0x1d3c01888a30066 0x6448d85a90fc2 0xc61c985830a8a 0x24a45148b071235)) (q (w 0x272c41687d51a12 0x18845bd86270e8e 0x2cbc48888a31102 0x3b44628df714d6) (w 0xe4c2c180190aea 0x245c5a3810d1512 0xc8c2da824d0782 0x3ea019c24f0062))) (q (q (w 0x133405380a30e26 0x1f5426184c90b52 0x30e3a589cb0f7e 0x16a46df85530941) (w 0xdde3ea882b0b56 0x271c5038d8b1245 0x166c49483771516 0x10444888b7b1102)) (q (w 0x2474061870d11ea 0x160c00c89151186 0x181c08684430726 0x116422d8917049a) (w 0x185424389cf0b6a 0x228c093886101b2 0x19fc34483230402 0xcc35484931aba)))) (q (q (q (w 0x93c0188a89168e 0x30e41686ee8067 0x228a019c0331235 0x1bbc41a874f16f6) (w 0x2d1c08685830032 0x24a4651888107b6 0xc8c2db844f13da 0x9361c98031139e)) (q (w 0x19fc18580db1145 0x2474488824d0d12 0x220412789151186 0x27b4494891b1946) (w 0x273c19185b7089e 0x93601983930062 0x2f8424387af074d 0x93418688a3118a))) (q (q (w 0x2a2412780190066 0x2d1c08689cf0886 0x1102018c9170062 0x319c31c88f90352) (w 0xdd461140338b6a 0x1a446488a32849b 0x2f0a191c639166e 0x16ec49186e71dea)) (q (w 0x2f0c5ee805686ff 0x33dc3e643938d72 0x92c19983e2874f 0x27cc72287210536) (w 0x1f843cd84d50fb2 0x301c25387db157e 0x31846668f108497 0xa6e2cf848f0c7e))))) (q (q (q (q (w 0x228c368817116ed 0x244a1e0c01915d2 0xf2c1fe84a715ba 0x12bc46087011246) (w 0xf8e2cf80190956 0x1354491864509c1 0xa6c2dd83e30782 0x4ec2a28c39122e)) (q (w 0x23d41c9843b1236 0x92a14dcbc31252 0xeb400c88c3123a 0x10fc0e48923122e) (w 0x64c48d88f50876 0x4ec14d83f30a8a 0x131a125c3931252 0xf06545829b8836))) (q (q (w 0x1f843ea809f14c2 0x132c27285ad1086 0x18ec48b82cb1182 0x248c2f3837f1746) (w 0xe4c48d80190a8a 0x1adc5e1824b11ea 0x7ac03d437f9872 0x17d439089131a7a)) (q (w 0x642a285e11b9e 0x9940ed407b8ca6 0x1b442ee8215057e 0x129c3f08a6111ea) (w 0x1b4426343e38032 0x13b403d83e30886 0x30e447a83930276 0x2a2c26a86531786)))) (q (q (q (w 0xdfc48d84a70faa 0x17721f1c5450032 0xfc669d80cf142e 0x17741628a1701ad) (w 0xfc404a825d0886 0x1b4416b80fc858b 0xb140f589131146 0x230c48e808b00f6)) (q (w 0x1f8426a843b122a 0x1ee2a28019094e 0x16c03e872901c1 0x2ec74c846f0c62) (w 0xb64487809f0172 0xf8c03d884319c2 0x29843978a8b157e 0x129c3f087d50fb6))) (q (q (w 0x64c00c854509aa 0xe4c24b891b0276 0x1594362824b11ea 0xdfc5e186b900ae) (w 0x2bcc655405b9872 0x5843ad85e11226 0x1f6c49085bb157e 0x245c26a84a700b6)) (q (w 0x642a28c3906fe 0x92c37388f51236 0xbd45d1405b9786 0x1f6208805a80f7) (w 0x135c491807b1085 0x231204fc91709aa 0x244a05cc1850312 0x24a416582f3169a))))))) (q (q (q (q (q (q (w 0x166400c83a71746 0x2ee02d83930276 0x38600c8b4d1a65 0x1bb20c9c40d00b5) (w 0x58431485e1194e 0x1f5c41687db157e 0x19c457b84be83d7 0x24744908aeb091e)) (q (w 0xdd4421808b03d6 0xf4c61182e105c6 0x3840c989131a42 0x159443082b51252) (w 0x20b438e813b0b32 0x2ec49189170fae 0x27c2d687e10f36 0x641c9805b04ee))) (q (q (w 0x244461c891b0a8a 0x44453140e180fa 0x34404a8b77037e 0x764421870f0116) (w 0x10841c282cb05c6 0x2454461891d187e 0x1f843cd8d210e9e 0x2e320c9c0190b5a)) (q (w 0xf2c380829d0c96 0x3c9c6ee82170326 0x159443088a30b76 0x2ec491813b0b32) (w 0x27c2d687e10f36 0x246c2a280190726 0x1034489807d1222 0x16c61c827701c2)))) (q (q (q (w 0x2fdc0d084be8177 0x2ec5a4848f0c7e 0xe4c09d859901c2 0x10043168cd48177) (w 0x2c045338db50a6a 0x25413284a281c3 0x2ddc1db88c50596 0x5c40c48b4d07a6)) (q (w 0x10343e88d311226 0x16b43f0871d0f36 0x12ac07089290032 0x30e404f80bb096a) (w 0x16c21d891b0a8a 0x166403e89111146 0x2f0c13b83930276 0x11e023816480b7))) (q (q (w 0x7da03ec2a312d9 0xba43918a450692 0x3bcc5cb409f85de 0x2c6c4ab40bb983e) (w 0x160c6df40e193c6 0x64e1cc8a2c8277 0x6b20d0cecf11b5 0xde203ac06b00ea)) (q (w 0x39a453841d983ce 0x3844f1892a842f 0x92e0f481ac81c3 0x218a009c0130fc5) (w 0x2e6213bc8a503a2 0x267a03ac1c300ea 0x23f44ab42a38436 0x25244a789511256))))) (q (q (q (q (w 0x1f1c29942c5910a 0x193458742d98b5a 0x1ab450f867e85d3 0x6ac29281490206) (w 0x7a455642ef8362 0x6244ee82f3810e 0x1c0998137029a 0x328c775414d8816)) (q (w 0xbcc027844109e6 0x102c0038133026e 0x166c341835085e7 0x1024195c9cf0656) (w 0x10f423b8c850816 0x7a40d780510906 0x6ac042800f00fe 0x4dc0a982f318d6))) (q (q (w 0x102c003813303d2 0x2ce41564153829a 0x4cc0f4815302de 0x54e0a6840b000e) (w 0xace2dd82b31871 0xacc5128bc70b6d 0x1e425684930812 0xa7c70580af0362)) (q (w 0x10b420582e5010a 0x321417742e583d2 0x1aa42048ed300d6 0x1ae0f4840b049e) (w 0x1c2488d2b0565 0x6942be42b38816 0x13b45968484834b 0xacc0d281b11946)))) (q (q (q (w 0x7b4082814900d6 0x40c00782eb04b6 0xb940f4814b085a 0x4140a5814d026e) (w 0x102c003813302a6 0x121429c857a80d7 0x17fc50341a584b6 0x102c11c81a504c6)) (q (w 0x6962768c6b000e 0x31ac0d2844f0bed 0xa2c03c41a589da 0x110403ccc610922) (w 0xfa41fc80af034a 0x52c0a68137081a 0x1c09981050292 0x1ac0d181a70816))) (q (q (w 0x381c066414d82a6 0x69c0d1814d05fa 0x54c0a4806b18d6 0x102c003813303d2) (w 0x17ec516406b8312 0x13c02584ea8293 0x5bc0d38c60829b 0x19a431d89dd029a)) (q (w 0x10b41fe8b67167a 0x5360f483a105fe 0x11045c0851b02dd 0x62403c415393ba) (w 0x21c2aa80af1052 0x17c42fe826102a6 0xe8417f8409029a 0x1e620681e9041a)))))) (q (q (q (q (q (w 0x18644ee80871d09 0x2be08180070906 0x277451880870369 0x40c00380510c32) (w 0x5bc23b832a80a3 0x10ec21e85630122 0x40c0578a2d00a2 0x102418182f9001e)) (q (w 0x31ac0f4840b1cfa 0xab40428e8480a3 0x1e463580510296 0x4dc09981e900d6) (w 0x822028c40b000e 0x2f746d7406b8256 0x2162598b6480f3 0x15a043c6c11235))) (q (q (w 0x16dc0154091849e 0x4de3e0876c815f 0x52e218842f0ee6 0xd7c0a6c40f1229) (w 0x2a9c1ab814c82a7 0xaf4204894302a6 0x52e0a58a0b125a 0x250a09bc1370ff1)) (q (w 0x52c16b814d8812 0x1c8c1ba815882a7 0x73c4b388670aca 0x257c360895b0d6a) (w 0x1dec12041598d7e 0x5320d2cef50f56 0x5360a9896302b2 0x10240a9c0991259)))) (q (q (q (w 0x54e208815282b3 0x5340d3c1d712b9 0x48c45482cb0152 0x1b04496896712b6) (w 0x250c04c86bb0d6a 0x5644ac81530216 0x56656d867e829b 0x7a66518185035d)) (q (w 0x83620885b50721 0x1cca11cc6c112b5 0x319c11984410a46 0x48a120c5b511ce) (w 0x259c4ad85ed04d6 0x1aec35a86c10b6a 0x54c0a6896106a6 0x53435f895e829b))) (q (q (w 0x250c0d388a8829b 0x108c3bc879682a7 0x5344b182d7034e 0x259c1be88a904b7) (w 0x98e545877684c3 0x196c4ae84d512b1 0x2562145ca2d0bc2 0xa2c4ad81210f5e)) (q (w 0x96c5f7837510ce 0xb5c218842f034e 0x20143c8814d12c6 0x250c45488fb04c6) (w 0x102447d894304c2 0x16d47768960834f 0x1cb43de8b030722 0x24b42198431085e))))) (q (q (q (q (w 0x69c15186bb1152 0x256411c835311f6 0x13540ef8bd6834f 0x166c4ae8887138e) (w 0x77e218842f0b06 0x2da42e78a9112d1 0x1ef42a28b03139e 0x25844ac89c717ea)) (q (w 0x10341c881530b6a 0x10cc218842f0822 0x69c0a6896306a6 0x1ad44b386bf12be) (w 0x257435d86c112b6 0x54e2c98906829b 0x25a431381df10f5 0x250c2198b690c1a))) (q (q (w 0x2c0c0a689150816 0x10c44ae89c70f7a 0x13e45e741a7885e 0x8bc64084410473) (w 0xa9424784930f1e 0x16d40b58bb916d6 0x257c4ac81a712c2 0x256c35986bd12ce)) (q (w 0x69e4b1814d122a 0x2ee43c784930549 0x21f45e085b502d6 0x96e0a68915049e) (w 0x22a44968d0d110d 0x1e3c086840f14d6 0x212c127895d1ac6 0x2fd2130c14d122a)))) (q (q (q (w 0x21cc2a2886703c6 0x250c218842f1512 0x25740a689150816 0x25a20f1c963034e) (w 0x25842db8b6910a6 0x69c127843304c2 0x1ef458187c30e9e 0x258c218895d138e)) (q (w 0x38a0f1c1e3085e 0x2da44b4827503be 0x10cc0f1825b12c2 0x53448a840b1286) (w 0x271c3de8b03034e 0x10bc4b1843112ba 0x22a473c8a0e83c7 0x25a40ef8e9f0f1e))) (q (q (w 0x102c4a1896116d2 0x1f543de8b0309aa 0x1ac44af8bc11516 0x25744e381e312ce) (w 0x10cc4b1842f0862 0x69c127814d122a 0x2cbc2498b6e83bf 0x77c2da816b0f1e)) (q (w 0x259c358895f1782 0x93c0a6891503c6 0x23ea0d3c959034e 0x233c05481df8826) (w 0x75c218842f02e2 0x245420589431152 0x77a0f1c95d029a 0x78c5a7810d0f5e)))))))) (q (q (q (q (q (q (q (w 0x10c421788a903ae 0x53448a840b1286 0x24520efc95912ba 0x256a0f1c14d0826) (w 0x251a12dc1df0d66 0x4dc30942618cba 0x257c130896104de 0x103c47d892d0d7a)) (q (w 0x22a412d89670826 0x10bc0d381df12b6 0x53448a84330862 0x69e1e8850c826f) (w 0x77e09b86b712bd 0x96e2478ad30af5 0x98e6598ae91946 0x256c0b88177110e))) (q (q (w 0x1ae408688cf12ce 0x25643d780a90d5e 0x4dc218842f125a 0x102c4a188a903ae) (w 0x53448a81df12ba 0xa2e0a68915081e 0x22a40eb82d70295 0x53448a840b1286)) (q (w 0x23dc3d5414b92ba 0x1a046c48627042a 0x259c5308b0312c6 0x1abc3e187bd0296) (w 0x16ec4ac872d0152 0x10c4217828b12c2 0x4de0ef88a9026e 0x4de09b81e311f5)))) (q (q (q (w 0x12044368115154d 0x22bc20b83750732 0x4dc0878dec8297 0x77e3c68666829b) (w 0x2f746e48cd71b2d 0x2f520f1c6410c7e 0x89c5e685f5072e 0x210433642278bea)) (q (w 0x328c2f98a7c8517 0x20b45f342ad98c2 0x5dc1b081bd0e8e 0xab44428b9901c2) (w 0x229c2248eb3119a 0x24ac0f189570c4e 0x190c1458bdd187a 0x89c6cb84d9081e))) (q (q (w 0x3acc466422783c6 0x290c5d78d2f18c2 0x178434484b91292 0x1b9437089510ca2) (w 0x255c3138c3d0e46 0x89c1c7821103c6 0x229c22e845283c7 0x196416782d318e2)) (q (w 0x1f543ed8a8b157e 0x290c2408c250b5a 0x252431d8951128a 0x78c2a28bdd0aca) (w 0x189c4658227065a 0x78e26c85c50d8a 0x9423080631cfd 0x54412e8b7701be))))) (q (q (q (q (w 0x4dc26a80a91596 0xa41538306804b 0x6ec4e6841e8053 0x21a4288896a80c7) (w 0xa2e4ec81bc844f 0x8541e587171b69 0x2662153c2bd0842 0x2fa457442ad83a2)) (q (w 0x2f0411782c709e6 0x34c40c842b3987a 0x7bc04942e58afa 0xbae27b8b5a8127) (w 0x6ea15bc2b710b5 0xab445e42ef893e 0x110430b8d84855b 0x1154127854285e7))) (q (q (w 0xbcc27a853e85f3 0x7f401542f38c2e 0xbcc6a28b2f169e 0x21c20fec5b505f2) (w 0x2cec5c542f38aca 0x16b217fc6270dea 0x16f4428432b8a96 0x14b42d643519b22)) (q (w 0x36f43c043578f86 0x4dc477435f96da 0x49c2b28a7a86c3 0xdf66bf8c5886f3) (w 0x16d447585390d0d 0x1154364437f83fa 0x8a201bc2f9006e 0x1d1437842298bea)))) (q (q (q (w 0x22dc79688d5037a 0x12a4620438f9376 0x23941c7819b1a36 0x1d1c416873f11aa) (w 0x22544dd8b630486 0x6f44e587910f52 0xe3c14c8417116e 0x6f44e587910f52)) (q (w 0x264a0cdc8b7082e 0xe3e44a88b70396 0xe4e75c8e6b02e5 0x31dc34486710cfd) (w 0x160c4dd80db07b6 0x2f7424782e514ce 0xe4c29f8b530a8a 0x3b44ce88e5001a))) (q (q (w 0x63449d80f501e6 0x61444a89930396 0x5ca06dc137116e 0x36c4c28d990d72) (w 0xedc121811881b7 0x1c7412484211a42 0x862079c1370f36 0x299c08cc4870826)) (q (w 0x3cc3f085a91bce 0x248c20589510ade 0x239406c81130222 0x24ec07a8171133a) (w 0x61444a81cb031a 0x30d421a40f3916e 0x16a42c18de70b0e 0x272c26884cd0faa)))))) (q (q (q (q (q (w 0x25d407981bb1712 0x14fc5a984430a8a 0x239406c89af0a86 0x3d40768171133a) (w 0x22dc0c288950396 0x3664c980db026e 0x3ce4a8856f09b5 0x260a10cc8b7081a)) (q (w 0x2eac1248985151a 0x1e243c1871b0f22 0x10344a88f2d034e 0x3b40b8821910e2) (w 0x61444a88b701ea 0x248c0c6893b0622 0x1c6c4e2849c8433 0x5cc67183b70f12))) (q (q (w 0x225449d88b702e2 0x2544796818d0ade 0x14fa188c10b030a 0x39ac4c280d905e6) (w 0xc4407a80ed0d72 0x5ac06d85b68623 0x36e78689a70d6e 0x261406c82f3168d)) (q (w 0x248c07686c11af2 0x102c49186bb0816 0xbce2b28b4681b3 0x21c43608d79130a) (w 0x104c10c892301e6 0x3b40b880d90622 0x61406d88b7031a 0x36e2da849481b3)))) (q (q (q (w 0x140c0b58b570b02 0x35d2079c0d9001a 0x1ae44c284ff0672 0x364006892301e6) (w 0x1aa45ab80da81e7 0x1aec4c285030722 0x3407983530d82 0x39bc5dd40db81b2)) (q (w 0x3ce06c8d991e1a 0x108420f82430d35 0x2b920c6c79b0e3a 0xce46ac42198596) (w 0x1ae4491898509fe 0x36c07943118d76 0x364006831081b7 0x27dc4c2431181e6))) (q (q (w 0x16d420789230d82 0xc4434a85030d0e 0x3cc06c800d0012 0xa544a8400981b6) (w 0x22541c7865481b3 0x36440cd40db916e 0xc460938b1e81e7 0xe3e6868a49034d)) (q (w 0xe4e54185d1162d 0x2ac21d3c1270a7d 0x4dc38843e3826e 0xfce09b871287e3) (w 0x16421fbc13711c5 0x4dc3d14405826e 0x106e09b84388823 0x29ba217c1370f4d))))) (q (q (q (q (w 0x4dc3ab4431826e 0x10e609b87068867 0xcea22cc1370e15 0x4dc2e1433b826e) (w 0x118609b858e88bb 0x397a237c1371a29 0x4dc7324473826e 0x128609b877e890b)) (q (w 0x23fa251c1370c69 0x4dc23444a9826e 0x3f609b80fc88d3 0x60207dc13701f5) (w 0x4dc00b4181826e 0x12ce09b8754802f 0x2faa25ac1370a91 0x4dc19a44b7826e))) (q (q (w 0x12e609b8ade866b 0x189225dc13716f1 0x4dc25e44c3826e 0x4de09b8376897b) (w 0x1e440b889cb0379 0x1326004880a86ef 0x2d3a273c5170b41 0x1740dd44eb9d7a)) (q (w 0x1d3c39c8017143a 0x16a457787e10f36 0x160c03c892310e2 0x2d5c08681310256) (w 0x23944ce8b4f0af6 0x2a242a28009049e 0x65c2d4401783ae 0x272c39b87d50286)))) (q (q (q (w 0x44c26d8ac10e92 0x2cca02ec1d706f6 0x42c17382ed14a2 0x123c4e288030b6e) (w 0x299c42884350962 0x26ec2de85970552 0x2e744ba844308aa 0x4ac4ee89830a86)) (q (w 0x174438871910e6 0x5c0b8818b112a 0x264c204895103ae 0x248c544854509ba) (w 0x5e45b824f081e 0x14ec22187af0aa1 0x22dc14a813313ba 0x434243840f12ea))) (q (q (w 0x3af4275858116ae 0x93c2048951002e 0xd4c15140178012 0x146006805080bb) (w 0x2c6203cc35301d5 0x102c12f40eb838a 0x65e0e882888287 0xaea0e2c40b1d99)) (q (w 0x283212fc4210762 0x42c453883d05aa 0x21340a788ae8513 0x208448d42959292) (w 0x248448888811252 0x30e41c88b0e8547 0xbb608681be8553 0xe421d8c24f0af5))))))) (q (q (q (q (q (q (w 0x61452044b18a02 0x2d3c0368b23149a 0x10c36944eb849e 0x215c5e28a4d09db) (w 0x29040ea8ca3030a 0x2d1c5a989dd1332 0x70c12784eb169e 0x13ae1568877117a)) (q (w 0x13de27586af1381 0x1b840b4834f0d55 0x13dc2b283a50a7e 0x75c0e8895710ee) (w 0x13ac45e81c31332 0x104c17c87ec869f 0x2e240b88da685f3 0x14ec2a2899909aa))) (q (q (w 0x2644dd897b049e 0x22f443b8929055a 0x43409580390262 0xe64a0800705f2) (w 0xe401b84130fd9 0x130c3f089e08073 0x23c44d18857176a 0xbe622a8c96855b)) (q (w 0x15da275c9ad151e 0x2141278ba9078e 0x13ac2e2809b0ffe 0x1b5427e43c78ca6) (w 0xf1c098824f0a7e 0x194c27585c50b6e 0x172c55188f2878f 0x15144cc82ad09ca)))) (q (q (q (w 0xd3c127853f10fa 0x255c209810b117a 0x1ffc09880070816 0x194c27585c50136) (w 0x17342634007878e 0x20145308a8b057a 0x65415e42ad901e 0xab432d85c90b8e)) (q (w 0xab60c48ae8832b 0xaf62f6809f06bd 0xed21afc48918f1 0x253a030c3b300c2) (w 0x10e438743c79656 0x12262da8b208873 0x139649581d71149 0x13ae45e81d712ad))) (q (q (w 0xc5227bcdbb0549 0x1416054850189aa 0x51a142c2850fd1 0x108c253833308d6) (w 0x51e3c887d50842 0x108e5d18bdd1489 0x14362f6886b03e1 0x14465d18bdd0e45)) (q (w 0x144628883490845 0x322020c04119a9 0x2ada064c3ff186e 0xa6437845158602) (w 0x346c1ee8205145e 0x1d1c41689cb0f22 0x155c2514299837e 0x129c2d587d90aa6))))) (q (q (q (q (w 0xb5c07e87e1101e 0x2b5a28bc4d50152 0x11542ef451b88b2 0x10c1a3451f845e) (w 0x314c45243478256 0x640e88a748a4b 0x157407b45278816 0x1a4c2ff844081ef)) (q (w 0x2f2c37086e5174a 0x7844f8452d97ba 0x10ec45e860104a6 0x207c29689e70b66) (w 0x22dc1658ba50a9e 0x10b43e98c2f0d76 0x9dc20580190a9e 0x70c6ce8a350812))) (q (q (w 0x78629381d1103e 0x102c296c6bb0031 0x16c45d6882a8a93 0x1a241c886f90dda) (w 0x36b42fa826f0dbe 0x240402e8099116a 0x10b41e58a3b0a92 0x105c40f81e105fa)) (q (w 0x102413b840b0032 0x149c41c8d9d146a 0x3a420e8c1d10386 0x2f745a18a6b1512) (w 0x1be42cc8ca30b6e 0x3de07b8c2d0722 0xfe404482f70d76 0x102420681d10422)))) (q (q (q (w 0x70c29388391b3a 0x382a0e8c40b0032 0x19fa0f0c40b0756 0x6a13bc349067a) (w 0x93c13b401b83a2 0x38841fa842d0d76 0x22407b41d183c2 0xe7421286bb1c42)) (q (w 0x3de20581d10812 0x3dc2168e0b1d41 0x6400d840d0386 0xe8c78940f78816) (w 0xd6c0db82be83a3 0x298438e83e5076e 0x1b7c34486ed106a 0x293c7948f1d0bea))) (q (q (w 0xf2c457840b0032 0x264413781c3085a 0x24cc1fe8a811332 0x70c0e88e73085a) (w 0x1034085801b0816 0x17d41bf41b781ee 0x7840288d5c83c3 0x3c74579803703fa)) (q (w 0xff4205801b1e26 0x6dc07b81c3085a 0x3de00d80f703a2 0x2f2c2d980051c35) (w 0x298472082ba800b 0x3ca432b826f101e 0x144f385e11322 0x42c4c9839d0b66)))))) (q (q (q (q (q (w 0x1aec789893307ea 0xbf417b8e210812 0x6407b82cb0606 0x6e206801b0816) (w 0x3aa07bc5b51955 0x81a00dc8390036 0x1f42075c12b00a2 0x5742b189dd0956)) (q (w 0x67c0b68a9b0346 0xe844de80eb02ca 0x6c17e81ed0096 0x57c77f415d8386) (w 0x57e0448209036a 0x68e6dd86bb0721 0x68a0dbc40b0032 0x102c00c83f507f2))) (q (q (w 0x319421641a382ba 0x74600d81c30346 0x1c6421b8ca302bd 0x35a0afc2090086) (w 0x6ac651815b1432 0x57c02881890362 0x10b400d81d10112 0x371a0adc1c30346)) (q (w 0x49c07f81e90ac6 0x70c00d81a302b6 0x57e137810a82b7 0x2e520adc40902b5) (w 0x1340f441a38256 0x82a0e8c103137a 0x40c0d181d11d12 0x6c20481b70736)))) (q (q (q (w 0x56c17b815d0386 0xfa41fa81b68347 0x5740ad82f70346 0x2e940e58e2082b7) (w 0x72c789415d902e 0x57417b842d074a 0x6c0e1815b03da 0xe9420589888347)) (q (w 0x5740e182f7085a 0x68c0ad801b03da 0x49c4f682448347 0x93c4e78b47089e) (w 0xe940d18a74836f 0x7b40ae82f7085a 0x6c20580190386 0x74621281a382b6))) (q (q (w 0x1b842f086890ef9 0x159464288b71b5a 0x163453a89010132 0xfec1f38a410a4a) (w 0x68c00d840b0032 0x7440ad8879115e 0x7862b28b5083a3 0x5bc4e881011835)) (q (w 0x78453a40e581ca 0x1024203840b0032 0x7440d1815b174a 0x102c00c86bb0036) (w 0x5be44989908203 0x57420381e11e25 0x68c00d815b0a92 0x160c2438bc483a3))))) (q (q (q (q (w 0x3ca46a98aff03d3 0x29044c9888d02de 0x7b442e8f1c83db 0x7441fd82a1055e) (w 0x24cc0bb840d0216 0xf2c0ad840b111a 0x7462a481010346 0x102c00c885d00b9)) (q (w 0x1bb43848b8a8413 0x321434488890bc2 0x26242b283a50e9a 0x8240b786290816) (w 0xfec15082af1482 0x72c44a83cb0036 0x101c0f0898882df 0x7440e5816f02ba))) (q (q (w 0x68c0ad801b0816 0x40620485490202 0xdb429d85cf1701 0x199c3c6855f09ea) (w 0x68c1578663189a 0x40420483030a92 0x2774072416f8036 0x101c02583a11532)) (q (w 0xc0c204816f02ba 0x70c0d185490202 0x3960ad801b0816 0x22ea080c24f0cfd) (w 0x1524080415d8d5e 0x406216834d067e 0x70c00d839b0606 0x70c080416f81ca)))) (q (q (q (w 0x40600d80e50736 0x72c205874d1311 0x56c00d80e50736 0x72e0e589888347) (w 0x68c0e586bb0681 0x3940ad840b0032 0x11fc3a68f128347 0x2c600d839b0162)) (q (w 0x1aec0f680051e25 0x5dc0588a4107b6 0x640d1888d1266 0x5bc072820f0816) (w 0x404178810b02b6 0x159435d881c800b 0x6c205801914ea 0x1620480e5000a))) (q (q (w 0x102c00c80991265 0x84410783090812 0x70c1cd83f5085a 0x2c600d8005038e) (w 0x3960ea80991089 0x394080c0991149 0xc2420480b10032 0x10b4108820f0816)) (q (w 0xe6c00281c707ea 0x2c620681c30036 0x4ac44b80470015 0x49c0288012808f) (w 0x39600281c70036 0x71c0c481850025 0x92c3518ae882b7 0x2b8c0b2804f02b6))))))))) (q (q (q (q (q (q (q (q (w 0xfe402380e5084a 0x140e3801b0386 0x14f4220404f8162 0x27740b38049005e) (w 0x56c0958047011e 0x70c02781af036a 0x2c400281c70036 0x158c0958bec808f)) (q (w 0x59c23b85408093 0x328c2b1804901ca 0x140e3801b0386 0x3c0094047808e) (w 0x3ac61d40138016 0x1262b28c85074a 0x5b42a0802f0905 0x13c028806a809f))) (q (q (w 0xe9464280490026 0x3fc05881c30aca 0x140e3801b008e 0x6e2488ae88027) (w 0x102c00c86b50e81 0x20ea002c0050026 0x13b44ee40138b6e 0x70c5e2848113de)) (q (w 0x11e26e8a89000a 0x11c65185630901 0x11e0028b991512 0x1594024c6af12f9) (w 0x11e0028481008e 0x1104005845115a9 0x33a005c08b0112 0x5b4082800b1dfe)))) (q (q (q (w 0x10c023834702ce 0x12045cc89ef0256 0x263a005c0050386 0x139449940479daa) (w 0x14600289ee809f 0x1402880430901 0x25f41cc801880a3 0x11c24086b10d7e)) (q (w 0x144095816d1912 0x1460e180050902 0x25f44e486af1789 0x1442af89eb0aca) (w 0x2e002800b0902 0x14627f81850af1 0x2c0288db90341 0x32ca028c0051732))) (q (q (w 0x25f40238019025a 0x1aa435786b70d76 0x2c0d08ca30312 0x1440028b990902) (w 0x328c4ee870280d7 0x1664035812701fe 0x27bc5cc848100a2 0x208c1a74051800a)) (q (w 0x3409384ff030a 0x1ae0028b990902 0x14b2047c4eb1331 0x33412b816d025a) (w 0x2774220800f009a 0xec4081810513a6 0x1d40c480710922 0x23c0d0859b00fe))))) (q (q (q (q (w 0x120400581c300d6 0x14400289ef1732 0x6c408180bc80d7 0x14ea03ac07f03b2) (w 0x33423880750ae2 0x2774220804d019e 0x1fc03884911442 0x27bc5cc84810386)) (q (w 0x26fa03ac6e7000a 0x2c62cc8ca3009a 0x2c40d7833f1279 0x68407f84ff01f2) (w 0x120400581c300ea 0x1b9c00289ef1732 0x6240c281a080eb 0x2e64028806b00ea))) (q (q (w 0x14a028c00b000a 0x1ae06780d304b2 0x76203acb530881 0x1c457840b1820a) (w 0x328c0d0804d1686 0xec43548b570622 0x2c0e1818b049e 0x144f78b990902)) (q (w 0xfac0d5407180a2 0xc9c1e440bd8206 0x6840c3827d081e 0x84404483ef0e56) (w 0x1204028800b0386 0x1c400289ef1732 0x158c00d89dc819b 0x2e640288481030e)))) (q (q (q (w 0x14b403840e5800a 0x1c40968acc80e3 0x12044f780cd001e 0x2f407281c3000a) (w 0x1442408b99030e 0x492007c0050386 0x4402589bd04ae 0x49c07f80bd035a)) (q (w 0x70c00781a10306 0x2e6424080510016 0x3e066800513de 0x1104008831905d5) (w 0x49c07f87030096 0x6844ee89bf0306 0x334007807f0116 0x70c2408b9913de))) (q (q (w 0x16028800b000a 0x14005c40b0afd 0x2a418a400f9da2 0x12e25881328023) (w 0x22d2028c5831d3d 0x93c4d784d50022 0x102449c86bb0132 0x102c490800f0016)) (q (w 0x2e206810b12e6 0x3e39183491489 0x38c54885f313d9 0x1d3c386810a8023) (w 0x2f61e7842080e3 0x1f5469087150971 0x272c16682d10f22 0x454054873b145e)))))) (q (q (q (q (q (w 0x28fc07340cd87a6 0x3962cd888c81c7 0x24ec472899d0199 0x25a075c11502a2) (w 0x172c2f288b90a3a 0x2c4c840978112 0x7d40f982be8017 0x2484481892281f3)) (q (w 0x3fe48b89111102 0x328c2d5804d13ad 0xd5a082c1e70b06 0x4564e5874f0faa) (w 0x210c26b8f3f013a 0x14c411d409d8d82 0x1bf426b81258a5e 0xc12095c1211086))) (q (q (w 0x374402286a7041e 0x11631c8a97079a 0x100421087251a85 0x11602283cb07fe) (w 0x54623a8b011b75 0x1c0433183cb0431 0x4840fe801e82b7 0x28f44bf4165821a)) (q (w 0x11d45738dba82cf 0x16b41e5816682db 0x25b426584290e4e 0x5be2f88c5682cf) (w 0x51e26a81470cb5 0xf44209814f0215 0x130c085418382ee 0x17bc22787e1153a)))) (q (q (q (w 0x6162c18ca30b56 0xacc2a281710b79 0x614630881b187a 0xc5427f81831132) (w 0x24fc4cb836509ae 0x2b1472d89a111da 0x18820c1c6af083a 0x318424985831612)) (q (w 0x16aa0c2c0b300de 0x12e20c3c4cd0b12 0xe0438a81a381f6 0x28843c641ab830e) (w 0x2260f380891062 0x284c0e6832d1a86 0x308c0c281ab10ea 0xb4416689c107a6))) (q (q (w 0x1e443ea825f008a 0x1d2c4e5882d0ee2 0x23b44d083530e8e 0x226a0d6c1710216) (w 0x10742cd86390fea 0x8846928a54835f 0x12e20d8c3850702 0x1e6451e8187097a)) (q (w 0xfc43af81b11846 0xf4c088814d08b2 0x20cc51e81048363 0x2cc032818518c2) (w 0x2ba424789dc80cb 0xe34081804d02d2 0x1940448d430dd2 0x79c0118a550596))))) (q (q (q (q (w 0x6c443a851b039a 0x4340d789c107a6 0x226415981ad037e 0x5c40bb817f02fa) (w 0x1ae456283530b8a 0x104c08588ed1342 0x233a011c6af083a 0xfc4217848d088e)) (q (w 0x161c2c5826d0f6e 0xedc2108d250626 0xf441ea81a70976 0x272c3c88747148e) (w 0x6ac509404d837a 0xb44166830f00cb 0xf4c5a68c23076a 0x13444c80451382))) (q (q (w 0x272c52387910faa 0x181c01181bd0e8e 0x23b44d08ac506a6 0x2a435784130216) (w 0x24fc4cb84130216 0x8e0c186af158a 0x11041c585191aa9 0x1163e683cd1e36)) (q (w 0x2f0a026c25b15d1 0x1abc49f40238046 0x40e40281468113 0xacc082c4ff1035) (w 0x6f20a3cc610af6 0x10740a38171046e 0x22642cd81031396 0x23b42e283cf07a2)))) (q (q (q (w 0x5dc14941479372 0x142425284a3080a 0x196c6df84a708d6 0x1e643c18abf147a) (w 0x39c41787910f2e 0x26843738607028e 0x3020a3c9b909aa 0x1abc4dc814705ae)) (q (w 0x2b145e180890046 0x1f0c10a8b5c828f 0x2aa407e8a550bc2 0x270426a82d707a6) (w 0x2a44d088ed1372 0x2f0c209810b0d5e 0x2b140a380890046 0x8c35789968047))) (q (q (w 0x8c1208a708047 0x121c3e182c0828f 0x5a616b860501fa 0x135446389351a06) (w 0x104c1068a048307 0x51c49d81830216 0x51e01185b51266 0x215439a807f1429)) (q (w 0xb2c16a849315f2 0x8541178a55158e 0x17bc64088eb0a0e 0x5ac633880d0882) (w 0xcc12085b5171e 0x42c1e980a9027a 0x90401984131382 0x90400f81470d66))))))) (q (q (q (q (q (q (w 0x8c1208a050046 0x26e426a81688067 0x1fe05489a111da 0x7a09ec8dd178d) (w 0x185c09e81478d66 0x223a09ec5b502c6 0x51c2da824f06da 0x104c085807f027a)) (q (w 0x1fe01980230b6a 0x2f63c880bd0205 0x16d403f83911409 0x2594553407f8046) (w 0x29b40fe810d025a 0x104c08580a905ae 0xcc5408993132e 0x2cfa019c02300fe))) (q (q (w 0xdbc6ae8bcd15ea 0x16d40fe80370056 0x8c0198d2900ff 0x1a94011c03314b2) (w 0x1fc33d801e8067 0x8c53f80330046 0x13e40b984888047 0x29b2019c5b5101a)) (q (w 0x8c09ec1d7000a 0x14359855882d3 0x8c0b48955030b 0x5a6622841c8047) (w 0x11920d6c5bb13da 0x5dc338841314a6 0x1abc4e088991cce 0x2240d680e1035f)))) (q (q (q (w 0x227a0d6c5830046 0x5dc25d849d0456 0x23b44cb8899089e 0x1abc20e8ac51342) (w 0x27b447e89c0836b 0x265c4d9889909aa 0x1abc5628e6b036a 0x8c2dd81ad0112)) (q (w 0x5a20d6cbc30b06 0x42a0b4c0230b76 0x270422784a10456 0x39ac4d089971366) (w 0x2242dd86af083a 0x166c65181691786 0x1260248023035a 0x11020b4c4f30839))) (q (q (w 0x2c940b489db188a 0x5a601185bb0f9a 0x1abc0d78dd3132d 0x8c044816901c2) (w 0x31144ed40898092 0x6c5694169887a 0x15ea0d6c1890af6 0x6b40828bc11d16)) (q (w 0x6be0d58c22820b 0x4120dac7910faa 0x16ec357841d0a3e 0x71e25a84b8820b) (w 0x8c02481050111 0x22421d81688113 0x2f0c02480230b76 0x2f44ef82ba8093))))) (q (q (q (q (w 0x26e452980a905ae 0x23b44bc893f132e 0x104c35780898216 0x2f0c02480230b8a) (w 0x124002841c8093 0x2f4421a40498d4a 0x42c4f680a9023a 0x416127841318fe)) (q (w 0x1bbc20d850b0b51 0x20d43ac87a508e6 0x1334166818d0fc2 0x2a418a8ae509a2) (w 0xf4c209810b14a6 0x7c12781051382 0x265c49f89a10b8a 0x85a0b4c97906a6))) (q (q (w 0x5dc1e8849d1492 0x3f43fd41cb927e 0x261c31382cb0c1e 0x5b42f8816f02b6) (w 0x72c44c859b023a 0x104c0858a530152 0x25e44d988ed1342 0x56e2d881690a56)) (q (w 0x474220808b097d 0x121c33285ef1946 0x375430984cb0c4e 0x6343f087fb06ae) (w 0x3a6c44c82cb059a 0x2a43d981cb15ca 0xf4c209810b14a6 0x24fc4d0815b1382)))) (q (q (q (w 0x25e41a989b3132e 0x25f42d881690a56 0x22620adc0230092 0x6a40e589ed08ea) (w 0x235c08586470152 0x3a65c780e90826 0x168c25a842f0531 0x2ca0b6c52f0a8e)) (q (w 0x20c424380431412 0x7e446b86130506 0x1c540f387e7065a 0x12e443a858308e6) (w 0x13440b680cd0b52 0x1fec1ab81870996 0xb34168818d0fc2 0x3a6c0e58ae51132))) (q (q (w 0x42c52987b30152 0x3a44e0841307a6 0x24fc47689a10b8a 0x14ac4bc83531366) (w 0x1240b4815b171e 0x336011899712fa 0x171406684130111 0x249a044c02312fa)) (q (w 0x2fea03cc08900f2 0x129c5c487e106b2 0x339443a81b70a8a 0x5dc1e888fd09b6) (w 0x1354493893f1132 0x3cac2a140cd940a 0x206c21d8455173e 0x4745118b251d3e)))))) (q (q (q (q (q (w 0xf4c5f240e9849e 0x166c6df89c10fae 0x281406680e90b06 0x25e44d98997127e) (w 0x25f402480791372 0x1b1a03cc0890046 0x4144a080e10b1a 0x24bc03c804914e2)) (q (w 0x22644180231266 0x16a420980710fc1 0x43409685831b66 0x2f045258b4f0762) (w 0x224538892f049e 0x302038c9330092 0x93c18a80899a06 0xb5c07e40cd925e))) (q (q (w 0x1f84209810b0152 0x1354066801f0656 0x24bc49980711276 0x1e40248935118e) (w 0x2f1470f8b2480e3 0x107c36785a90b06 0x132c16587910faa 0x1c3418a8a2f1396)) (q (w 0x384209810b0152 0x93c03c8023020a 0x104c0af40e98092 0x25cc6c78b5905de) (w 0x3a6038802301d2 0x121c3ea8d351789 0x2a40de88cf1396 0x1e40e284130216)))) (q (q (q (w 0x150c2218b4f02e2 0x12412780e9021a 0x125c31b8dd482b7 0x27743fe8d9303f2) (w 0x1d4c3fb8a3d0f3a 0x1e241668d1d10d2 0xe1c1c483830f0e 0x9bc0a283b71ab6)) (q (w 0x22245ac84130216 0x56c4b788d112e6 0x2d1c5a781c502e2 0x8c2e280e9021a) (w 0x93c329807100f2 0x80441d40e98092 0x51608e8a231d3e 0x4342a28dd90e19))) (q (q (w 0x16542cc8b53178e 0x4140a285831946 0x25ea0adc24f1782 0xec47698583088a) (w 0x104c085815b144e 0x1c403c802301d2 0x3a6024824f1782 0x42c720831d106d)) (q (w 0x57e44681770826 0x177408682150915 0x9bc2f7844f16a6 0x5140858ca31c82) (w 0x4144cc815f0826 0x2f04074899112da 0x1c40248023049e 0x12ea074c079028e))))) (q (q (q (q (w 0x3644122849d0b06 0x23944ce8009112a 0x5a6054831509aa 0x25d413782d71ab5) (w 0x5a44b98d8f16b2 0x7fc100802a8353 0x166c5118e9f036f 0x2f040d481c5849e)) (q (w 0x104c0858147049e 0xf4c4bd41cb8046 0x1d3c416870d1c0a 0x4b44ea87e10fae) (w 0x160c6518b53021a 0x93c5e081a9028a 0x104c08586b3003e 0x1e402480230396))) (q (q (w 0x2d3a0e5c0e900e2 0x29b408681d182e2 0x9bc16b83d91436 0x26444c980c11c82) (w 0x8c03880e90396 0x2c92038c13d0092 0x8c401640e993da 0xc2016c44f1686)) (q (w 0x1c409eca050d6a 0x2392038c0790092 0x221203cc1f30572 0x4140ad80e111d2) (w 0x24ac13789490092 0x11244a28023129e 0x25540a3807109b2 0x93c00f410580e2)))) (q (q (q (w 0x414521867b062a 0x11244a289490092 0x25540c2807109b2 0x2a64074404980e2) (w 0x3a620a82f51e2e 0x126038804914fd 0x1c620981830215 0x107a082c049174d)) (q (w 0x56e31380d581aa 0x27f20c2c0491c45 0x270444c859b0762 0x2aea0e5c17702e2) (w 0x1ac412789ad1da6 0x22320eac17113f6 0x7540e541d79da6 0x72e0828049030a))) (q (q (w 0x2d3c0eac13108d9 0x7866a6832a83b3 0x26e416b80a90329 0x26ac26a80c112f2) (w 0x1b320f6c9791372 0x3ae435882d7188e 0x2afc3c88f010182 0x3c02104c74b1396)) (q (w 0x3234301420b846e 0x132c20c420f8c72 0xaa107cc8d041e 0x83c2db8e9706ba) (w 0x2a40de8747148e 0x42c4fe8f01049e 0x7b44cb420f8826 0x82c10481bc83db)))))))) (q (q (q (q (q (w 0x7fa0f6c20f03da 0x27020ffc6871d3e 0x6140f689ad0d62 0x281c0e581050092) (w 0x121c46741cb8092 0x150c6518443178a 0x7640ea8b5516a6 0x265a0eac24f08da)) (q (w 0x2ae20f6c9b90a02 0x129c6df85450b06 0x272c3c880e68413 0x32e06587468417) (w 0x206c2ca84930025 0x76475440139132 0x1aa41d881310026 0x5c41278bbb169e))) (q (q (w 0x124373817713fa 0x4e0e58185020a 0xcbc121828f00c9 0x1e443ea83b5169a) (w 0xbbc3a389cb148e 0x26841e981bb00c6 0x4645e2406591da 0x150c5aa8ca30886)) (q (w 0x4345a78d6316a6 0x25e4127835300ca 0x8dc0ea4065932e 0x194358898f1e02) (w 0x1240c2801313fa 0x12450381cb020a 0x19625d81bc8027 0x29ac1228d4b09cd)))) (q (q (q (w 0x36127800d165e 0x4e02480131d6d 0x124009800513f9 0xaf456787228027) (w 0x2db4460863b17ba 0x1a743c640498282 0x41631c8a2919d6 0x18ec0fb8bdd001d)) (q (w 0x3e0a088c10a2a 0x4665ee803f0881 0x2db4391809f159d 0x17b428384271de6) (w 0x2acc1618304830b 0x38920e5c14116da 0x14540fb82f5181e 0x7562f6814116da))) (q (q (w 0x1e34283855d007d 0x2b6201fc5ed03aa 0x72c12b82c71462 0x2a440a08b6d1742) (w 0x14820e5c5ed162e 0x72c6de8ceb08f2 0x72e2f686911522 0x1b7a0e9c1d30e79)) (q (w 0x10520ecc341073e 0x1102107c67906e6 0x3e407e42118d3a 0x19d41da421794c2) (w 0x11bc0a68a928433 0x2a7c497422b82fe 0x9161ff8bd88477 0x92e6698a111191))))) (q (q (q (w 0x95e6698a1111e5 0x21f418b853706e5 0x2a8c65e88f30db6 0x1c11a825717ba) (w 0x132c5da84130b96 0x17e433640078136 0x8d633386690c76 0x6ca097c12f1011)) (q (w 0x1f5454587e10e9e 0x340c16b81948367 0x13da0cac93b125e 0x110c2c18cc902de) (w 0x3a6422985ab090e 0x132c07e87c30fc2 0x28a460782cb108a 0x231c49a8da3020a))) (q (w 0x5be209810b0bda 0x95e59485611231 0x2f2412cc48f17b9 0x96e12b857b0afa) (w 0x3842a28c3d1495 0x97e4a08ca90b52 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,297137347494770285183347638311),(2,1761313),(3,343046002966317392497309988206245564915793),(4,16107331696),(5,15705055338),(6,623994626251469100724702503026),(7,75264524660127114584522897),(8,1139547610426310770),(9,136352328269855),(11,1080982120619196528),(12,12214255649),(13,923347885311082635),(15,14362820694),(16,3407841001077535926276414782881841),(17,9150643533478849101855),(18,153825078034754829045910159355506726273055),(19,15200680102428179562528),(20,326705636228948679571119993354664251891852),(21,124259243802738),(22,5132046386646207308121320438808690),(24,118209714733110),(25,8671010163267883942002),(27,1058472920454586482),(28,76170259573439080132739186),(29,69521204589650608743833750),(30,9187577556224219463794),(31,9335174030110903517329),(32,626470506329994807135345901622),(34,76473708761182569862742131),(35,126456722931745),(36,41875732783974291113225287565585809523),(37,68312241727916948677771378),(38,8670960624772433813658),(39,105565598990369),(40,128656954450013),(43,14362787926),(44,9298239962826049708049),(45,119309226369078),(46,15436562487),(48,1414163272303001611),(49,19647258430245742634549270),(50,136129065523966911064279942117222217105422),(53,515043508537341656271311437958),(56,319902979369544386018304239853799278379039),(58,968390482211733654),(59,1121523314298642585),(60,11142914320168420458531),(61,9187564043224904753297),(62,117657945448526),(63,1058472920454979698),(64,53199119357152700186869899),(66,9298244509318241820877),(67,12214599767),(68,102266862780431),(70,76472122120488911333630093),(71,138551351017505),(72,116010691477590),(73,4219246335129771293613252360093832),(75,616566985867926131068355354738),(76,16173719607),(77,1121522765482598514),(78,450653699208444753613661921302),(79,9187564043225642967215),(87,1053968771071754354),(88,66498779098929819039178891),(90,58035302232911941988392974),(91,1139543212648169641),(92,819741454247182390),(93,76171514199764864320847987),(94,560805281397808215825753889620395223695392),(95,75264192533143952200892568),(96,1499182),(97,1878069771875614780),(98,71635385522569407101362208),(99,1022603762376443580140264611857),(100,1139543210299138205),(101,1292601820317581372),(102,4361178633792285844522160233906207),(106,37783211994006760236449824),(108,131954281152545),(109,72541305124040277894774806),(110,708186330525489717430808944659),(112,1135012671697158205),(113,13024225536897521778720),(114,139103052759068),(115,11806740428032691372064),(116,5132046387553491959630503834206353),(117,2676342614675819000975711635260710845877051417),(119,124259243548786),(121,41875550106090573251046207192765300750),(123,71032952232041246404968562),(124,166029410197518),(125,15052993577442018426905),(126,8782530966035846037480816169443342),(127,4868357717036552389269347855941664),(128,132503633846302),(129,560805281397808215825753889614347641307168),(130,9335174030111172001937),(131,1139547611097047154),(132,8892393620596902437009),(133,1425454),(138,86744006617557096286388238),(139,117659959230487),(140,76473745654668520876245192),(142,128657626144882),(145,9187564043225575850098),(146,29319661219454985995214862),(149,450653699208444753613661921303),(151,1035946124077326450),(154,9187455941986816770182),(155,560806112226162714636802317919660936527897),(157,12987503185538090393632),(158,136351656648818),(159,1121528263040491673),(160,1121528813870252205),(161,76473745587108477003858034),(162,623996741834714899431340163186),(163,14362820729),(164,9187564034427402395801),(165,616550059135217277874135760910),(166,15089589791725851959306),(167,19647258389713345988214801),(168,76473450484243144698560669),(169,76473745650166570382098632),(170,616559730283776518244101374091),(171,9187564045973415370897),(172,9150580471538992431218),(173,71633467020638500919115808),(174,16643940382),(175,453133207097582107518927372319),(176,111225787599529900205940815),(177,139103993348301),(178,71032915135853724371771415),(179,42041237167067492560370213497788956698),(180,326705968251904731857337089554605230260255),(181,124257096065138),(182,93545240256118402016631196309026825131542653748633614),(183,189339823400086502822174193637753993623205631699968014),(185,1058472916428152946),(186,36574175444396339576037408),(188,9335174030107010637969),(189,136354006147224),(192,1022662088029581465168818470943),(193,319902979369371069576436862315899346223135),(194,75264524642109967228731536),(195,12987070831176561827872),(198,71946777714161043026866710741162213408),(201,1121523864993980569),(202,72542411829587916882395183),(203,29319661219454987001913369),(204,1139531664017686696),(205,41875550031800872488483635652976656398),(206,534852967607865303783185719431),(208,864771402066083873),(209,8276094665860160089348510792810521),(210,5111783787106273615165125123555502),(211,11584848044704326213661),(212,2676407963015242347944876995884242234836779039),(213,3925101312742167678799194081404364583195639833),(214,990910128944554123),(215,32156604310669429878189600942421055399524454105113),(216,51427140144374571929407211120852258953422028979775863796980105226),(217,874050957662197947152369704974),(218,4594123668698086373045265703370791723213258777),(219,968354193495605362),(224,9335174025161289031864),(226,9335106461817874989170),(227,8276094665860160089352909041008672),(228,9335137985368885264541),(229,76473745654668519332249714),(230,8892371075658583056529),(231,2398324453952106733582),(232,118207567249435),(233,9187564043225643221106),(234,76473745654668521614475409),(235,1139526164781203484),(236,1121523862712033394),(237,129206643695786),(238,139104395567134),(239,1085497266796888209),(240,871582329921244422996807303200),(241,616565777089941708046163435584),(242,1139547611097399374),(244,118205151158347),(245,7160307139843803676287237167374396),(246,614090802782898480446601158670),(248,76171514199765411257778348),(251,9187564043223227007144),(252,194621209362531),(253,91819019944070),(254,1058472920454709362),(255,70730499366684499979059314),(256,124804368777350),(257,968391028141899890),(258,14905419600110310195234),(259,92918531571846),(260,871580819981423497174542049312),(261,10589255319167860965408),(262,8671010164367127076978),(263,4969752435707797175567501195657330),(264,1139547611365736648),(265,1062974317032202355),(267,1072086299564922611997035716622),(268,777481962011177096561924988954),(269,15435522103),(271,9335137998015349260457),(272,10847144912192706764806),(273,544754674348460531560388747278),(275,86446091993499562355712026),(276,1121523315238051975),(277,8296213653474466247241273599811609),(278,343044507442738779007729504566237886537760),(280,626470506182407361891413753970),(281,134155586953330),(282,616566986015689261232606806130),(283,100610615795727),(284,136904366006386),(285,1080966171660525626),(287,139104395829436),(288,1085496718316462194),(290,76473745420448901505458290),(291,1121511768487010418),(292,11806208973589243486237),(293,616566985314582368297614721082),(294,11806749441829015871520),(295,14430134386),(297,127001244287006),(298,8560329700476840362167),(299,76171514199764863985311859),(300,1121525514395902155),(301,623997044324491785663742689395),(302,34155733468823776454246414),(303,2157942313073733280201904463109964743487006265745896587296),(304,75264524660127114517135474),(305,75264303281175031574642838),(309,8560329705972183736494),(313,75264635322574959376261330),(314,1139547609486778482),(316,10994736881380184383498),(317,1139547609687883890),(319,9335151492319476555933),(322,129758144094347),(323,42041784819369028507202486142413168672),(324,747786512973204631348125614094),(325,19647110820264355939172366),(330,58033752436173981467541530),(331,616567892599378012461369319538),(333,6775072593529606585026371066912782),(334,9335174029561348718773),(337,5111746632280372434350116660756511),(338,1058470170803470504),(339,435611613147688501965275832565887179948046),(340,126459005321398),(341,8117535768617138929778),(342,111064097464459),(344,76171329727822726621274226),(345,71032915266496053562785927),(347,12987624804168170209310),(352,12322934001327489499150),(354,5111761502068322764302068058947616),(355,127008157278374),(364,240186967199498103152342990870),(365,75264155635162102235725938),(367,86441110935733452277014553),(370,990902981179441290),(372,15436767414),(374,1288112508703596558),(375,18136064199188913963876374),(377,1121514514984124530),(380,1044962121572868231),(383,7464553207068069997414784109912143),(390,128655411044499),(394,63472184558449734371762190),(397,34156139369243294849949728),(399,1121524415823773900),(400,9150666050926625734753),(401,1139547611097555058),(402,837769598330101906),(404,837768498751094899),(405,12987052816778589241376),(410,3166841946426044148029137236295895989476368410),(411,1139547609688113333),(412,8855405529915917942896),(413,63140865398124028221031242144504447048),(417,139102986346675),(418,9335169526511544508531),(421,1085494517279621265),(424,4868238865724435194929859432931359),(427,1069686582993754852333218693134),(431,13355924648407215857675),(432,2028456387322359838346022978994186),(433,3894502447669697258207946639400982),(440,75263602214811197378969750),(443,1445740694684819470),(444,136903627317395),(446,1040449724912812182),(455,29318849468124207614500886),(456,1017931725769457778),(457,76473745609606683595956338),(458,9187577553474769576146),(467,972895731106128019),(468,41875732783973988881666786822137716850),(471,9187577559522083528914),(472,120960708722802),(479,9335174026812368273522),(480,8377382952218088548518203918508046),(483,8633941019883402027051),(486,1139543212648005808),(490,11585073224685896048666),(492,14508844018487257410486286),(494,123617277192009961460531234),(495,279803768244540444497489870862),(497,264949393471234821048244518918),(498,11585037196439035723823),(504,1823976541990764550),(505,1841990940500246534),(507,1012721393541430119660534218762),(520,1787984033285242952),(529,9187577559523090161840),(532,139102785249468),(533,29319845686888028321480733),(536,1747451636638908488),(537,1769969634775760968),(538,5131994386817142767799981299720206),(539,53199119357155448965939336),(540,247603725516224686323537100806),(548,105557411618831),(550,12027736550504451858438),(553,12322785372643577421855),(558,36272091640008665385730100),(560,30226687684108831536250908),(561,1288114707726852110),(563,61146921975065661993044060364001869858),(564,17530678889124769464139782),(567,15089702383366206349318),(569,14942425704640249831496),(570,1139543211641249949),(573,7084342435913606955041),(574,435805674616520401644369838214),(576,12886147105),(578,15053106169082507141192),(581,14206428078128464511811598),(582,1486246156249423882),(588,9335174030110903435433),(590,10551803340134145040398),(591,1292566082363932698),(592,2535581007247792759326507889188896),(595,12987016787981637378080),(596,15052993577442286829597),(601,297135835857889432578000748568),(602,15052993577442018517068),(603,2292159902540046377447467346436130),(606,16617317561419300461217300369379508230),(608,2398346971400487747601),(609,1072086299564918101250582765585),(612,131950657454192),(621,2398346975798534291481),(624,75264524664630714949877934),(625,34155991687204313848209440),(631,1139547611097038878),(636,14295916658),(637,1121523315976626377),(638,134155586912370),(640,63472774930821286742712334),(641,14161174642),(642,63472774930821287749353503),(643,1044962122311319761),(646,76171514199764861501964403),(648,9187564043225575891120),(649,1134992873239355453),(650,1085494517749325969),(651,11327897825714555488300619905713611238129463975961),(653,212942008510136900825406062598),(655,1040455773166428295),(680,1531950),(682,72845344589573134576918664),(684,14362001441),(685,458071970269077539887304269856),(692,14508844018487257410486289),(693,119311374590104),(703,128657223237738),(718,139103993176251),(722,968374535333167168),(723,9187523502580646174871),(730,129208120270962),(731,15705358563),(732,15436898419),(733,15705333875),(741,1121528812594897041),(746,1121528814205984849),(754,1121528813870096557),(756,195614173281016867888986054670),(757,76473745564587181741637746),(772,9335169523209788039283),(776,9187523510829668024489),(779,1058472920589369458),(783,1139539913509404845),(785,72539091244504667975401504),(789,16107307089),(790,1121523314097250473),(793,9335174009766783688818),(798,1085496716369961130),(807,15827815375332908326944),(822,9187446934790850691186),(827,134705409843314),(828,134705409581170),(830,124808731189362),(831,134154512908402),(835,124258908258418),(838,279807093454649707523289243680),(839,4612122915974116933661),(840,139104933027954),(841,136905641074802),(842,842271545871089778),(843,139102516559986),(844,117660630016064),(845,52174511276858908223245567086349860904),(848,1139547608681250930),(852,118211057238130),(853,1135041810433212531),(867,37783396411922745173442592),(868,1058472919313989746),(869,792352958149339777467081490464),(872,100059182391311),(873,7564079388915934544008),(875,14765187219),(884,55315034689386229911437448),(889,9187537022728397291723),(891,1139545409993547963),(892,9187519001731743850610),(898,1116992773347090489),(902,10551893420373096783894),(903,14315123789751604543522),(906,15089887040847405711394),(909,3514655),(910,3547451),(911,1053963272775196819),(912,279805884528870633537433624608),(913,1121528813870317752),(918,12322780866295170981919),(923,3449113),(927,3416349),(935,3547423),(936,14499591230488700059682),(941,111225787599529898595065903),(942,3186983),(944,98967590625448),(945,3350823),(946,3186987),(947,616564265785070719723181228206),(948,76473745654662473360932978),(949,500937519657846361915921888264171255619631),(951,1085466478256726161),(952,3481903),(954,34155991687194967395319822),(960,9298280537014675341427),(961,3383611),(962,9335174026812502778061),(965,1418702609883955260),(966,132505379938449),(973,3547457),(975,111234162421339913628229664),(976,14462787848422581518390),(981,1121528814205984944),(983,23879015370789649801011222),(984,3187019),(985,23878683284360327426474001),(989,9335174030109561127026),(991,3481935),(994,9187564043223428407410),(997,75264524642103368145567896),(998,1139547061341495411),(999,1040455772226838663),(1000,114912522731674),(1004,111225344855148633803726895),(1007,3219811),(1009,80273610948638),(1010,1035908187906162790),(1013,139104932765884),(1014,138553901629564),(1015,9335174015815440072885),(1016,12987052816778924843040),(1017,3383659),(1018,139102651064474),(1023,9187446939189165613191),(1029,1080944184179867760),(1032,616564265785070719723181252782),(1033,10552447388416030793742),(1036,279807093454708262015361998880),(1042,11584821020907001929754),(1043,11806208973589243494429),(1046,3416445),(1047,34156139261156903793066016),(1051,94905289007684416478355482),(1061,126458267099283),(1065,1139547610090717298),(1070,1062978720179241074),(1071,819738705199775883),(1081,1121514514984001650),(1085,1139547610761887858),(1086,1121511768218574962),(1087,11142698173774585741350),(1093,121510062260368),(1104,129208119345182),(1110,1139535512979595432),(1116,9187564043225643262066),(1119,9335151504415446753448),(1120,1121528814205984976),(1122,819735405792378934),(1126,864771402066083904),(1127,23879015370781403396653070),(1129,80273610948686),(1133,80273610948704),(1136,9335151511563212128460),(1141,1058473471284658290),(1150,309519165923789306921090285597),(1152,15772074014),(1154,61057616682885269330567226),(1155,76473745650166570851860680),(1156,1139547610761756872),(1157,15436791838),(1158,119311173255368),(1170,75264155639667351533183090),(1176,118479157797546218477649944),(1187,75264524660127114651353202),(1193,15237492522483032907790),(1211,76473745587108476802629746),(1215,1059696320886729280101571313679),(1216,15436791923),(1220,136351656935452),(1221,138553901891708),(1226,594269252609198019654694723610),(1231,126456320933946),(1236,1139547609687761010),(1240,96718677547955176427749399),(1242,9298212957725321977899),(1243,475406757559489587491872391193),(1249,13429788191944845393964),(1250,131948911910927),(1251,12322934001327489499206),(1252,14832836817),(1253,3383583),(1255,118761685827698),(1262,119311441690777),(1263,3383599),(1264,12986944725439260139551),(1266,911200040096166663786538475568),(1267,9335174000970690699378),(1268,15771574302),(1270,16980353224),(1271,12886081569),(1272,309519165923712734181814820878),(1273,11806425149669892284448),(1275,1053960520640577650),(1276,1040450275608043655),(1282,16644751542),(1283,16644882614),(1285,11142315338119512449038),(1293,14508844018487257410519054),(1294,10551974489564368805902),(1299,86322065752142),(1300,1139543212648366288),(1301,1044962122311065775),(1303,19647258394216945615552526),(1304,1085495068377948360),(1306,12952387614),(1308,309519165923766780676683456544),(1310,3514721),(1313,1080969470195408960),(1314,1121530463808970968),(1315,3416379),(1316,2580767),(1317,86322065752122),(1322,19647258394225192422604814),(1323,9335174031760305217724),(1324,16644489294),(1326,117660630564928),(1327,14362787870),(1328,3547439),(1330,138552827887740),(1332,8006855301971831169081),(1333,1058464120469282930),(1337,16644751390),(1338,16643448862),(1339,16644489246),(1343,136352328237120),(1344,16644489312),(1345,1139547610090455154),(1346,136901546549337),(1347,8671014676764995158130),(1348,118761685311602),(1349,3383631),(1351,9298280537558256320614),(1352,1139547610493419634),(1354,9664061455),(1360,8486340029205837258813),(1362,9187564043226314375342),(1363,19647110820264355939139598),(1364,309519165813032273038830600224),(1365,1121514518809747640),(1367,1121525514999603314),(1370,123616354661143794283773986),(1372,1058466873208397938),(1373,1035930179346415643),(1374,1139547610761625714),(1375,3481969),(1377,9187537018878160076914),(1380,11806208971939372072977),(1384,37783211921949166198521888),(1385,118211661627592),(1392,11142315338119445266446),(1394,19647258394225192691040270),(1395,1139531664151781490),(1396,111064097464474),(1398,1116976274834137118),(1402,129207784136843),(1405,1139543212648317098),(1408,139104060407989),(1409,3416427),(1413,1080992561818869838),(1414,7969961829221534875678),(1415,15436791990),(1416,6862796847897752903769),(1417,1121530463137374361),(1418,14020088508102268911676),(1419,1139547610493157490),(1422,118211594215559),(1424,8338874179505261527154),(1426,128657626120396),(1427,7084401006900703273116),(1432,16644882462),(1433,1080962878159519856),(1434,819717260024864822),(1435,1139547610761724018),(1439,128107534303346),(1440,29319845722916825407553568),(1442,3023201),(1443,118761685434482),(1444,139103993176218),(1445,968386083359498375),(1446,11806479192865622065184),(1447,118207835979890),(1450,102265051635847),(1451,14094540954),(1452,864776895597092923),(1456,75264524664630713406521488),(1457,11806479192865420607517),(1458,9298244509318241820880),(1460,13356005721448725102666),(1461,1121520564311597170),(1462,1121528813870252208),(1464,12986944727638752886807),(1465,8892375597952793968813),(1467,29319698112917294823981070),(1471,120958829617266),(1472,1035946675981140168),(1473,129207784300683),(1476,29319698112917294823981078),(1478,819754099772031091),(1480,12987052816778052313120),(1481,123616834470152191827386402),(1483,9298280541962477576307),(1484,12886179873),(1485,10551929453568162258958),(1486,4612122915974116999197),(1487,118761685926023),(1488,9335174030110903369933),(1489,1121528813870227632),(1490,98967590600734),(1492,15906521293),(1494,124829707924541934716543018),(1496,15435980878),(1497,15772164126),(1499,98967926169768),(1500,1121523315976364201),(1502,1044962122311319752),(1504,1040449725516931207),(1505,16644489331),(1506,120960709116018),(1507,8523368657785053610098),(1508,76171514199764863649734771),(1513,129207381934285),(1516,9335173996571838972018),(1517,3579082724901046706193),(1518,136903762043084),(1519,1121530461929537689),(1520,115462278439051),(1521,9187514494833447813320),(1527,96718234826095207838384153),(1528,76171514199766513923891408),(1529,9298244509318241714379),(1532,102266796138554),(1535,9298240006267967611082),(1536,309519165923789313519502458912),(1537,118761684787223),(1541,13356005721448725102634),(1543,1139547610493149365),(1544,13577366650333239771216),(1547,14765604891),(1550,34155991763778153507848224),(1551,9187564043226314358984),(1552,136903694131257),(1553,11806479192865622130720),(1554,34156139369260888915304480),(1556,1139547610761617589),(1559,131947905556510),(1561,5050916748228279694518374927654944),(1564,15436529779),(1566,1040450275608289415),(1575,1085495067505336465),(1579,1044962120432017577),(1582,1139543212782485714),(1583,127558852821063),(1584,129207381500043),(1585,9298244509318174679241),(1587,132506923581645),(1591,896368328807712184896575864842),(1599,8892371093253520957623),(1600,127008761258150),(1604,1040450275608019079),(1607,29319845686869884500394006),(1610,13577366650333038387277),(1612,14765211723),(1615,1441253589946695712),(1617,14832697501),(1620,5050916748228279694518374927663136),(1622,1139544862318362829),(1625,1121523315238314134),(1627,9187523510829668040878),(1631,136903761952921),(1636,1139539913106604205),(1641,1121528812863414441),(1642,819754099772031030),(1643,1121523315305275561),(1644,9335174030111171870889),(1646,1121530463137489065),(1649,8855491099955487432747),(1650,138555109589116),(1658,9187582063123053093072),(1662,76473450479738993033724076),(1663,972895730300936330),(1665,102258474082319),(1666,128658296430698),(1671,136351925583930),(1675,11806479192865420779552),(1676,6862837367098044964922),(1678,117269494144196338226946082),(1679,37781330205425513064038426),(1687,9298023790046486437952),(1688,14765605011),(1691,9298240006262598221958),(1695,70427603630808318149271692),(1696,139102986313901),(1701,132506923409578),(1702,1080963972637270070),(1703,819740354534367366),(1706,139102315413658),(1707,114912589840528),(1709,19647258443765338347929626),(1710,98416425255046),(1713,1035946125889290374),(1724,136355549462640),(1725,1040449725651321031),(1726,19647258394225192691089440),(1728,127008760782983),(1729,126456052252696),(1731,1035927976296177703),(1732,1121528813870399654),(1733,1121528814205796553),(1735,102265051004955),(1736,1080966175620202523),(1737,12987070831177165439005),(1740,131956832125040),(1741,9298244509318241452204),(1745,1139543212648366256),(1750,1080992561818869790),(1757,124806650757288),(1759,12987016787981905813536),(1761,1085466478122246174),(1764,1139547609419407541),(1769,9298275991627162722397),(1770,13355929156955920621615),(1773,98967590600871),(1774,1121523315976298665),(1776,1134992874514653262),(1779,9298239962829606887517),(1783,120959836577949),(1787,129206710657163),(1794,114857251103395480815124540),(1796,968374535332282392),(1802,1121521114201645228),(1806,98967590600782),(1810,75264524642109965081100456),(1812,963870386016215063),(1813,12885540897),(1814,1035926881885814886),(1821,279803768724178316658479456278),(1824,6442835983),(1826,11806425149670160719904),(1830,23878056036510077672480790),(1832,2398328957001978265617),(1834,109412398870107956040917039),(1846,747804643539490373091471999016),(1847,131956831314032),(1857,1121530463808970936),(1859,127008760971369),(1862,18136064199188363872485390),(1865,14362239006),(1866,792729752825872427),(1870,1080992561818869856),(1871,128657626120331),(1878,11585118260681968443421),(1881,118761685704851),(1888,13614206068893428342816),(1891,120960037904523),(1896,128655746220065),(1901,76473450479738993235148974),(1902,11806713413031996907552),(1903,7084401006901038776476),(1905,13577312604388730609711),(1906,11585393033590585540658),(1907,8560329700476840386743),(1908,8892371093803612315831),(1909,120960373588107),(1911,74962256293718157952106630),(1913,9187564043226314383574),(1914,623997044324487282064853745838),(1917,1414215499172503602),(1918,41875550106098430973608688668591390752),(1921,126456723587136),(1923,15436529742),(1925,279803768724178321057532600345),(1931,1085494517279613073),(1934,15436529760),(1936,8855256894083166642233),(1937,8892168412026620747834),(1938,109417084915129649931599914),(1939,1040455773166362759),(1940,1135039063197065312),(1943,2973983),(1955,34155069282441135797829663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568089 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163444182f91495 0x6f44e587d504be 0x4c2f6825b02e2 0x1ae400f425f9282) (w 0x4c0b7825f04db 0x5bc03f826082df 0x24bc209810b1a06 0x14d4552416f8026)) (q (w 0x13ec22189ed086a 0x15dc2658bf284bf 0x2a9429a8261862a 0x1aac29f42778bda) (w 0x9f65d1842317ba 0x28ac12f825704ed 0x9de2f685bb0bae 0x9dc05d803f0309))) (q (q (w 0x16ec515810b1a06 0x5bc00985ed125e 0x3347918d188177 0x3363e2892f0246) (w 0x1a440838cdd03ed 0x19dc52241078f8a 0x141c4e48315030b 0xa0e2f68b650996)) (q (w 0x74c33b84cb0629 0x135c1ab428f948a 0x3c8c07e88450fc2 0xa4e46389350596) (w 0x366c2838b73051d 0xa0c08e829316da 0x340c066801f020e 0x2ec3e284130216)))) (q (q (q (w 0x24bc00985ed02de 0x196c70a8a848177 0x1f84407828d13c2 0xb5c43180fd0a2e) (w 0x42c09f8d030306 0x231c49a86e70826 0x181c11d893b125e 0x151461e8904819b)) (q (w 0x13144f085ab090e 0xb5c07e87c30fc2 0x231c49a84130216 0x3344a080891276) (w 0x2ec11d892f0026 0x15142f087668113 0x114c4f0865b0886 0x3f43e187e1101e))) (q (q (w 0x104c0858d0305ae 0x33649788c7126a 0xb5c3ad80fd101d 0x2242dd80cc82df) (w 0x2ec11d893b0026 0x16d4038408984da 0xb5c10b4071925e 0x129c08587e11a06)) (q (w 0x24d400885450826 0x340c0b740cd925e 0x3344a084130216 0x8ec04480711272) (w 0x24d446380bb1276 0x151412a40718026 0x1f8422989e10886 0x298415340898f86))))) (q (q (q (q (w 0xb2c26580890f36 0x2a431c8da31452 0x175a05dc4130216 0x2ec066c5bb04be) (w 0x17b4209810b0152 0x132c00780488177 0x2a40de874f0112 0x96c20981710216)) (q (w 0x2a413b40498bda 0x1242dd8a2b0216 0x4c13685ed0176 0x12ac60b81668093) (w 0x2f7408589ed1742 0x79420985450ac2 0x96c17c8a268177 0xdac13e41678bda))) (q (q (w 0x35f4165850d0a22 0x854085826f02df 0x16ec4b98d891456 0xf4c6198de102ce) (w 0x9b42f680bb12f6 0x12603880130092 0x332205dcd41060d 0x202c59981678926)) (q (w 0x60e0048c3d1b92 0x36ea0f2c78517b9 0x3acc6e4820102ce 0x17d44f681e5187a) (w 0xdf44f641678be6 0x1b940c1836706d2 0x23425f425599ae 0x2f744f6863f091e)))) (q (q (q (w 0x18ac26a82550ac2 0x110212acc0f0996 0x4340b88cb31692 0x13cc3a7870d037a) (w 0x2a412a83150112 0x22600984130216 0x58c0c18ad30a01 0x17d40f2816713da)) (q (w 0x42c05480890be6 0x34fa044c0130826 0x202c0d6808303de 0x27b4209851f0176) (w 0x132c31584d50012 0x241c2dd8bb9027e 0x20e00985f313da 0x1b4033847d1329))) (q (q (w 0x6b42be8d9103de 0x19e671880b0922 0x8541b885390bbd 0x138c3ba854506ea) (w 0x2ec03382d70e42 0x2ee4209810b0a3e 0x13fc00989ed120e 0x17842f98083062a)) (q (w 0x104c08580a9027e 0x4c02480890b76 0x20e032889480cf 0x160c2cd80bb9b22) (w 0xa20c1c99d11ca 0x192c380840103de 0x2042014c907011a 0xa459942558ac2)))))) (q (q (q (q (q (w 0xa6265862b09aa 0x9de2eb8535196d 0x9544f68029062a 0x16ec5dc8067181e) (w 0x42c09f80a90112 0xa602480130826 0x19e2c18ca301e5 0x2266c88de70335)) (q (w 0x1d1c52386db0431 0xce40b88c3d037a 0x2240d6804d0992 0xf4c2f9860700ce) (w 0x174411b85c5151e 0x2bd45ff857c80cf 0x19c28f8d370926 0x38407140678012))) (q (q (w 0x3862c18ca31b7e 0x196c4d18217101d 0x38e05482d71552 0x178403384d50182) (w 0x1a2409b40678026 0xdac38686e31396 0x113c65985dd021a 0x181c2c18ca30ac2)) (q (w 0x21c40448c6101e7 0x104c08581930152 0x244ce89bb1016 0xbe430384d509a2) (w 0xab422d80f2826f 0x2a4438808918c2 0x124c209810b0326 0x244ce89bb1016)))) (q (q (q (w 0x22600982f90c0e 0x123428487b10861 0x27842d5845f0936 0x1f8402a8453098a) (w 0x13fc10b8d370f86 0xb5c07185010b7e 0x224209810b0152 0x4c03382f9026e)) (q (w 0x181c014804900e2 0x14fc3a782ec80cf 0x97426385450f86 0x328c05d408989aa) (w 0x2ee4ce88e50b06 0x23946c88de70105 0x147c2644083933a 0x43e08781b081e7))) (q (q (w 0x2ec04181ad01e5 0x2a400985f30b76 0xa403384130216 0x38a09bc0710092) (w 0x104c085813709aa 0x4de01480710bc2 0xb3438689cb0369 0x154572810f05a2)) (q (w 0x26ec079887107a6 0xd4c472899d19c6 0x3ce05485bb0b8a 0x85c3e18c5f08a5) (w 0x135416b80e30b7e 0x42c0c980a901e6 0x19c09b85bb1456 0x12403880130052))))) (q (q (q (q (w 0x372470e402984da 0x59c0f289ed0c3e 0x315a033c5f30bea 0x387470a863f0382) (w 0x124c2be8cc90426 0x96469840f3981e 0x2ee4152410f9d66 0x43c469849301e6)) (q (w 0x3ce03382f9181e 0x3cc4f685611dcd 0x19c4772406780ce 0x160c65180f38dde) (w 0x5c40268d8e826f 0x121426f8720809b 0x146c25e86ef0216 0x19c4189841307e6))) (q (q (w 0x6ec1da805f003a 0x4dc02681bd076e 0xd4c2f085f3192a 0x272c29588d112de) (w 0x1e4c41687910f06 0xf4c0738797157e 0x1b8a00ec06712f6 0x32cc34485dd06d6)) (q (w 0x4dc3778561089e 0x136033897b0b06 0x34dc6308de101e5 0x7417c804d021e) (w 0x1e443c98783105a 0x19c4bd83d301ce 0x192c70e401d92ea 0xf92026c29d0e02)))) (q (q (q (w 0x1e443c18bad0ce6 0x241c02683cb01ce 0x16ec5dc897513da 0x952026c97304de) (w 0x104c085804d0be6 0x1a2c25b404d8b76 0x1bb460889e50b0a 0x20b455f85e11c0a)) (q (w 0x42c3c987971456 0xf4c250862901ce 0x16ec4b9804d12f6 0x23444ba896f003a) (w 0x4c024802904da 0x9d4008401d80e2 0x2ea42ea83148053 0x31fc085866d0152))) (q (q (w 0x302024c24f0826 0x1fc12786f90352 0x15845e3404d8026 0x140202fc43b087a) (w 0x13474f84c9046e 0x1fc1278bc10092 0x104c4a3404d8026 0x110427c892480cf)) (q (w 0x34dc11786c91902 0x124c30b801100ce 0x5ac5b582a5091e 0x3a0a033c5b51772) (w 0xa3c33b856b0732 0x98408e8bbd0882 0x104c08580a90506 0x1fe03385ed020e))))))) (q (q (q (q (q (q (w 0x1fc631828f1549 0x41c209810b0152 0x1b40aa407f80ce 0x15f4172835106e6) (w 0x12bc1cc8ae70726 0x15b45ec83070332 0x4744d48907050e 0x33740338b3713da)) (q (w 0x42c00885450d22 0x60a079c0130826 0x238458b85830ab6 0x2a4079843b0be6) (w 0x19c34884130216 0x38405d40f38026 0x6e0c4801a8177 0x35c06980430166))) (q (q (w 0x5b4075887103ce 0x1f841ab84cb09a2 0xb44166808b031a 0x1ecc57288510596) (w 0x26ec671808307a6 0x42c05488e5133a 0x1f841ab4083892e 0xb5c07185bf042e)) (q (w 0x110404180b389aa 0x42c05480bb023a 0x19c00f83530826 0x134009807f01e6) (w 0x16a2041c071003a 0x1f841ab818702da 0x2b9416882cd031a 0x26744dd8ce307a6)))) (q (q (q (w 0x38ea05dc0a911ca 0x2a405d84d5024a 0xfdc524869a8177 0x1fec3c8835f083e) (w 0xb340fc818d175a 0x11cc57287e705a2 0x26ec671848507a6 0x2a4472899d135e)) (q (w 0x2a405980bb0b06 0x20c22d84130216 0x4c033807f01e6 0x13400f85c506a6) (w 0x289a026c071003a 0x20e12783b11782 0x2e8c5d682cb004d 0xf4c60f84410b62))) (q (q (w 0x2c940c28aa4804f 0x20c013843b18c6 0x9bc2c18de1023a 0x104c4bd810b1866) (w 0x9e0338973020e 0x160c2cd8b591681 0x303c2f0831a8107 0x21ec70e83cb0c4e)) (q (w 0xb5c04189a904f6 0x337420985450216 0x31ba041c6910022 0x1ed419881f900c2) (w 0x11cc208845d0fce 0x1bb43cf85890b0a 0x20b455f8a3d1c0a 0x1e5c3cc87830fe6))))) (q (q (q (q (w 0x2c2c07387910f26 0x25d4041897b07a6 0x1344b9896f004e 0x1714038801d00ce) (w 0x24da00ec0130d8a 0xa7c1e640278d6e 0x13676d8afb19fa 0x237c4488abb00c9)) (q (w 0x166c35b80619336 0x1fac0e440658b06 0xdca038c3cb1542 0x1f941cb8131044a) (w 0x5e40d683291c5a 0x127c24e40838192 0x213c04188911576 0x1adc05480710f66))) (q (q (w 0x16e40268d0504de 0x213a038c4130216 0x11d40848aa10f66 0x334c6e48e2d0c8e) (w 0x9bc03885610bf2 0x13408586b71a0a 0x212c03284130b72 0x104c08580a9004e)) (q (w 0x2f8a032c9810026 0x1634448407189e6 0x15845cb408380c2 0x2ee24f81bc8167) (w 0x328c2be84af03bd 0xb2c05d81710882 0x20c3d98ae5109e 0x34144d6826f07a6)))) (q (q (q (w 0x1c42208c670d6e 0x42c05485b90166 0x19401380130826 0x71c4d64027803a) (w 0x9c4c040659336 0x6540604027803a 0x182038c9370476 0x1232030c5830b36)) (q (w 0x1ee46df817f0936 0x1f840de8a0b0582 0x272c4ef8a8b0302 0x2a416b80bd042e) (w 0x266c46f84130216 0x4c36286b71cde 0x2ec400e802700e2 0x4540df4027803a))) (q (q (w 0x1e2c1da4071824a 0x15ec185868902e2 0xb62059c68709fa 0x6e42378361096a) (w 0x2ee05180a702fa 0x2e4c523832f0769 0x6ec03184b50e8e 0x4d42d340c99712)) (q (w 0x2d3c59f8b570262 0x55c5c040d3849e 0x1bac2a286270496 0x12bc67a40d78b52) (w 0x2f140ff8b251512 0x20b43ea80d70b06 0x5c40de87471396 0x1a1c344894101a6)))))) (q (q (q (q (q (w 0x8d42db823310a6 0x132c26b88451e46 0x21f428083151276 0x7a06bc24f025e) (w 0x24dc06b80e18d7a 0x9d41d740d78152 0x273a075c24f0d22 0x4c409a87af0886)) (q (w 0x2d3c5ab8487021a 0x1a079c24f0b02 0x1e26582351dba 0xed41dc83d31369) (w 0x1c2db86870616 0x1cb2003c24f01d6 0x16642218bc5090e 0xce4084c7ff0a86))) (q (q (w 0x1c0b481890992 0x272c52387bf0f22 0x5c40de87470e96 0x26c280831501e6) (w 0x35c054824f025e 0x25dc1cb8b16800f 0x50c3b483ff0bf2 0x18437f85b7023a)) (q (w 0x38b2030c6910646 0x45633485cb0602 0x1af42ca8ca30bf2 0x2ad403241258996) (w 0x1f541338243076a 0x3a340318a2f148e 0x6f429887471396 0x15ec2438171119e)))) (q (q (q (w 0x266c43e81250aee 0x135c42784cd11be 0xf4c35e80a900e2 0x362c0628668824b) (w 0x3162c18ca30bf2 0x362c08a8615155d 0x15f424784410bf2 0x47c29940c5818a)) (q (w 0x1f84032846f0896 0xb340b6818d0f92 0x26941378ae505a2 0x237c4cd8171018a) (w 0x213c26884cd0996 0x1af4054807109ae 0xb4455a40c587a6 0x108420f806504ce))) (q (q (w 0x1e443ea83b5076e 0x6f43a389cb148e 0x49427884f9018a 0x1844c583d30106) (w 0x237c26a84cd1b32 0xd4c35e80711336 0x1c00f80d70152 0x7400984130216)) (q (w 0x342db4007804e 0x34c098802b11a6 0x186075812f169e 0x9bc165823512e5) (w 0x291c3c883b70842 0x19649787471396 0x344247876f015d 0xbc2cc808b178a))))) (q (q (q (q (w 0x358c2a1807516aa 0x6ec0de810d012a 0x53c424878d00ca 0x25ec1e9806102e2) (w 0x24bc20980eb0216 0xbe127887d0136 0x93c34882750729 0x29ac4168e0480c3)) (q (w 0x160c0df88d30e8e 0x2d3c1d8810d0262 0x6f2032c1711b1e 0xf4c4ba80650416) (w 0x25ca032c92f12f6 0x42c46984a114d6 0x363c5a784130262 0x4bc497896f02e2))) (q (q (w 0x83a041c06112f6 0xac33f8b1d0db2 0x4341858d630a7e 0x1c6c3c181bb076a) (w 0x42c722897f0f22 0xf4c03280830826 0xbc4ba806112f6 0x24bc009824f025e)) (q (w 0x9c003897101c2 0x31841034007803a 0x2d42cd8151021e 0x18e417c82cb109a) (w 0x17b40268da3020a 0x42c72080cd0826 0x4c2f6896d0826 0x197c70a81f0803b)))) (q (q (q (w 0x2bd4109800f0c7a 0x236c14a80730926 0x96c17c810f02e2 0x104c08582570bda) (w 0x1444086827c801f 0x2b9410a82cb0916 0x26442dd826f1b12 0x104c0858e41001e)) (q (w 0x4c00e899907a6 0x236a007c0071266 0x223407284ff18c2 0x760b8817703ae) (w 0x2f7440084971385 0xe14372871508ce 0xa2c13383750702 0x1b1417c801d1436))) (q (q (w 0x203c37385c511b2 0x42c4c682d7042e 0x242200ec6070826 0x59c32b81630c4e) (w 0x203c00e85e10be6 0x42c4c682d7042e 0x44421c401d8826 0xe141e7817f02fa)) (q (w 0x2b9450d83d90702 0x744c8826f0c46 0x4fc72082d710da 0x263446c84130216) (w 0x98c4c8401d9326 0x282c0868171111a 0xb5c38681bd093a 0x277c209810b1c82)))))))) (q (q (q (q (q (q (q (w 0xf4c07387911396 0x3c4c9801d1332 0x1c4b689330026 0x1adc4c7400f84da) (w 0x472007c007001e 0x2db41a5878d1946 0x2b943d982cb109a 0xf4c0af8e4104de)) (q (w 0x41c20989990216 0x76033899112da 0x7e45b481e91629 0x1e4c3ef87f3105a) (w 0xf4c07387a10f22 0x1b1429580291332 0x26442e2893306a6 0xf2c52b402780ce))) (q (q (w 0x9bc0a58ae5162e 0x104c0858e4105ae 0xbe03389910d22 0x117423083311d59) (w 0x13628784d3099e 0x134209875b0215 0x20b455f8b150dda 0x1e443c987970f06)) (q (w 0x266479483d301ce 0x264c013801f005e 0x1b140338991003a 0x764b6898d1266) (w 0x2642013c0eb01c1 0x2d3413782cb046a 0x1e345238791076e 0x6f414a87471396)))) (q (q (q (w 0x4bc04d80f302e2 0x26641e98e4112da 0x263c209810b004e 0x24cc009800f003a) (w 0x744c780e1000e 0x9e0038013001e 0x390407983771c89 0x26641e984130216)) (q (w 0x25b4499812f00c2 0x9c0708993003a 0x1c007801d131e 0x16ec01f40078026) (w 0x3352007c5ed020a 0x2fc1cf87ab0c8e 0x16c24c8723013e 0x105435d801d8bda))) (q (q (w 0x1a240ad87aa804f 0x291404f83d306ea 0xbe02d89290e46 0x4c01384150d76) (w 0x16e4154402797f2 0x9e0038027007f 0x2f2026c00717f1 0x3b7a032c2e3018e)) (q (w 0x14a432086e1033e 0x1a743f587f509e6 0x1ce4f684411212 0x332410082291719) (w 0x123c1428b011a62 0x16c4f680730c7e 0xa12041c5bb0d76 0x1a7c67f8ddb0c82))))) (q (q (q (q (w 0x113c36e85dd0c5a 0x16ec20a80830be6 0x1ca041c6bb00b6 0x271a039c16309f6) (w 0x2a2c30581bb1806 0x2f44178d5b1396 0x1d4407d8930813f 0x18c5c4830f1726)) (q (w 0x18e1708177071e 0x29c102831307e1 0x1e0c0de83d5034e 0xdd436587911396) (w 0x2ac16485d30dca 0x150427f88c500aa 0xb84031810d0a7e 0xa844408177013e))) (q (q (w 0x192c38083cb0802 0x2e34046828d05ce 0x27b44838497066e 0x24746ee8f2709f6) (w 0x230c49180651086 0x1cc49086c50b8a 0x1aec009805b0106 0x2a44a980bc811b)) (q (w 0x2484046810b05ae 0x248c6a6808300e6 0x1aec48b88c300b6 0x20e2e280130d8a) (w 0x1ce0b18bdd00e5 0x9c00380830099 0x136003803f04da 0x148c36b8eeb0401)))) (q (q (q (w 0x13cc139853f173e 0x20c18f87808107 0x2b474a82ee8107 0x6b4574820102e2) (w 0x3c403188811946 0x14ec16582dd021a 0x17442e78efd0a82 0x125c24787810bc2)) (q (w 0x1b14041843b087e 0x248c02d88c3123a 0x16ec488892907a6 0x248c6a680651086) (w 0x244448b88c300b6 0xa031c6c50b8a 0x18bc6df846b0b0a 0x1a340d9802514aa))) (q (q (w 0x14ac05480e305ae 0x13a4049408d87a6 0x15ec5ab80531946 0x14fc04a80ed024e) (w 0x2e0c69b84ff0a02 0x4cc058849480a7 0x13cc29f85790e3e 0x1bb2049cca30882)) (q (w 0x1e6c4168c231842 0x17840b0880f100e 0x10fc31483d30f02 0x248415180b90126) (w 0x13ec6ee8f2700a6 0x210c046810b00c6 0x24a44918d4d00ca 0x245c48888c300b6)))))) (q (q (q (q (q (w 0x171402680270d8a 0x9b435d8013000e 0x2d82013c007007e 0x10545d48bc500f6) (w 0x93c2f682db010a 0xe442da805f0052 0x323c2c182aa807f 0x2d5c0b88a4b01da)) (q (w 0x173c14b8693178e 0x2d1c54489cf021a 0x2e22029c391049e 0x18e5ab811302e2) (w 0x15142b28bdd10c6 0xc4127823b00a6 0x2b441aa80da80a7 0xa5c2c186f90d12))) (q (q (w 0x43410085cf1d3e 0x93c5a38a89139e 0x26ec1e980090b6a 0x5c426d40098052) (w 0x2f74438806596ae 0x26ec1e980090aca 0x802004c029049e 0x5c40768c8f00a2)) (q (w 0xa5c3498bc716ae 0x2d1c4e7810d0b9e 0x21da028c5b5049e 0x15142b28bdd00c6) (w 0xa4127803900a2 0x14654480508073 0x5c43cd89b11711 0x2f742538b570fc2)))) (q (q (q (w 0x42c01c80510a8a 0x93c00484d51e8e 0x2d5c38e8efa8013 0x3545e3883506aa) (w 0xa5c34486930dda 0x93c5a389cf0b9e 0x194434403987a6 0x2c2c01c856517ba)) (q (w 0x14c004897b07a6 0xe4401485b5007e 0x9c003824f0062 0x3c5c3dd40098026) (w 0x105419181cb01d2 0x18e095809c807f 0xbd478b8a870751 0x18c48b40658bda))) (q (q (w 0xfc03286c100c7 0x4c0138007082a 0x92201fc009003e 0x165c2f5888106ea) (w 0x327c17f407b8b36 0x1ec13d887b0796 0x1f843ed879b157e 0x1ee0088545094e)) (q (w 0x12ac064819d022d 0x15dc59281710172 0xb2c461891d0af6 0x1e6c12686e2810b) (w 0x129c61287e10bc2 0x19dc05d80c90a5e 0x16142c4808509e2 0x18a4600882f0b06))))) (q (q (q (q (w 0x24742da857f01fe 0x24a41e980631186 0x1c4488892300f6 0x18e48b8d4d003e) (w 0x36fc34480c30fad 0x15ea042c5830562 0x2b0a046cb2102e6 0x34dc3e78441091e)) (q (w 0xcc042808d0a06 0x24a41e989231706 0x2ef2019cddd1222 0x309424285e108b6) (w 0x32408d852f07e6 0x162405984f10176 0x300441785830b0a 0x2474019857f0c52))) (q (q (w 0x1ec49483d31186 0x28c05389111246 0x7c03886d10216 0x7aa019c9171a9a) (w 0x1f843cd8c2306ea 0x18c2bf8545094e 0x24a41e980330b6a 0x244448b892300f6)) (q (w 0x2400f803f0d82 0x260098027000e 0x210a019c031161d 0x353426b85ed189e) (w 0xfe20589170996 0x113c39689ed1931 0x13cc6bd40638886 0x277403dc53f0a82)))) (q (q (q (w 0x281412781ec810b 0x2a409e8d0f0132 0x1aec205840d0216 0x21c2046c40b14b2) (w 0x110c0d2886d0112 0x2d1c2a18ba90aca 0x93c014805f05b6 0x5940908113003e)) (q (w 0x42c054840b021a 0x22635d808d081a 0x24cc4cc8e9d1ba9 0x338c4128ae08127) (w 0x694049850100a6 0x2d5c5d4800b02e2 0x17c16d85b10b6a 0x1dc412783910052))) (q (q (w 0x1d2c00f8a471606 0x2240df86c10e8e 0x1034085840b0152 0x21a2029c6bb011a) (w 0x484089801f05e6 0x3cbc7924089821a 0x5c40d2826f0376 0x16d45ab8ba90016)) (q (w 0xa402f82db0b62 0x42c205824f0722 0x7a049c92f081a 0x14c04480930d82) (w 0x2f0a029c08d0d76 0x1d3c40940898816 0x114c0d987c30b56 0x1244206810b0da2))))))) (q (q (q (q (q (q (w 0x14fc22184ff118a 0x245c644807b0a82 0x9b4046c03f0816 0x246c044805b021a) (w 0x4ca049c0530816 0x1eb409c844d002a 0x14ec21984b309fe 0x1314221845f0936)) (q (w 0x16b43df850908a6 0x1c340d9874b0b56 0x234206810b0da2 0x247448b85c50a56) (w 0x22401f86c500b6 0x24c029840b1236 0xc4502401584da 0x102c02980150113))) (q (q (w 0x42c3688070811b 0x7c046803f081a 0x246c48b80150062 0x2f7a00ac40b00a6) (w 0x1b0400c403f8d26 0x5400285590816 0x143608558802b 0x30e2046c01900a7)) (q (w 0xc92049c0150816 0x27e4298a830a06 0xca051c01500b9 0x5420580a30126) (w 0x24e27f83a6802b 0x297a051c0151765 0x102c53a805d0052 0x193c3fc40a7802a)))) (q (q (q (w 0x2c3460585450157 0x1be41d881ad0b62 0x297c02f8391049e 0x23f443c805d14ea) (w 0x9bc20580a7117a 0x30bc00a88b7114a 0x5400588ab115e 0x2c00a81008017)) (q (w 0x5435d8a350146 0x2e00a840b1146 0x1052051c2011ddd 0xad44a340a7856a) (w 0x2be15a8aa4815b 0x3bd2058c2b51c49 0xad427040b3856a 0xee15a803a816b))) (q (q (w 0x42a05cc2b504d5 0xad414440bb841a 0x30e15a80f6817f 0x83a062c2b504a9) (w 0xad413b40c7856a 0x196032810a8193 0x42a066c2b504bd 0xbc085401d803a)) (q (w 0x3460028558805f 0x1b82005c0530015 0x228a06ac5f30422 0x2e00a840b0016) (w 0x2c452804d1265 0x24cc01388a4802b 0x29a026c00b1256 0x2c02740a78016))))) (q (q (q (q (w 0x1740118a7481af 0x35437240238016 0x17d430840d5997e 0x20e5ee808281b7) (w 0x38e005804f0099 0x24ca072c62708cd 0x39e005892b0012 0x2ec074c6c100ad)) (q (w 0x2ee1a9805d0d76 0x3b6005839114b9 0x3c64c98f4712d9 0x94c05d80ed0012) (w 0x16d41a986070016 0x2ee029805d0d76 0x185c220847103a5 0xf44758c670d26))) (q (q (w 0x1aec2da80bb0bda 0x8e1a9805d0046 0xa7201ec43d02a5 0xd4c541809f067e) (w 0x15a05dc6bb0046 0x39c4cf40ed8052 0x21ea073c8a506a6 0x1e643138a3d0276)) (q (w 0x206207bce450d1a 0x9ec55e85830c4e 0x39a07bc0f70796 0x4c53a40d781ae) (w 0x2c00440e78016 0xd4c36080ec81ff 0x8c05d85b70d76 0x3dc45540bb81ce)))) (q (q (q (w 0x3b645388af116e 0x5c443281131711 0x1441d885450aca 0x2c1a983910df2) (w 0x29744538a43058a 0x39c35d835300ba 0x2c4a480bb0046 0x1440028a5c80a3)) (q (w 0x22f2028c00b06a6 0x142080c00b0012 0x2da207fc05d01fe 0xe424385450156) (w 0x160c1c88bc50b62 0x94c6d688ab1802 0x8c08083d301fe 0x14407380bb0d76))) (q (q (w 0x1b0402b80d700ba 0x2445b40ab86a6 0x144005805d0156 0x2d5c0b889b68157) (w 0xe42b28bdd10da 0x86c4578391049e 0x3ca44cc808700ae 0x1aec1a9800b0156)) (q (w 0x39c01180bb01ae 0x229201cc05300a2 0x2c49580518012 0x5449540879266) (w 0x1fbc2f540158016 0xcf419f83430d42 0x16dc00a8a83013e 0x21c073802306a6)))))) (q (q (q (q (q (w 0x3545ee87ca802b 0x2e4322849904a2 0x17b42ec80b50162 0xe404c80148047) (w 0x28c4656401580a6 0x1944f740538876 0x2c04c892a80cb 0x14449940878072)) (q (w 0xe402e800b0132 0x140324051810e 0xd4c00586bb00a2 0x39c01c805d002a) (w 0x362200ac353014e 0xf201cc20103f6 0x2c1e3403d887e 0x1762a2868e80a3))) (q (q (w 0x236a032c33b0b51 0x9fc1224087845a 0x279c319807719ba 0x14fa04cc3990d22) (w 0x304451409f86e2 0x540058013014f 0x228c013891a8157 0x2c600a800b1226)) (q (w 0x2401940b58182 0x2c48988a31236 0x2d406080b9802a 0x2f7466b87608177) (w 0x84c3108b490502 0xbe460788cd0926 0x78c27f807302ce 0xc5435b894d0d32)))) (q (q (q (w 0x25240058013128a 0x1ac42340d78016 0x2ba43e8805903de 0x84c03780690876) (w 0x78c30e86210106 0x16669b8493027e 0x5c40bb82b31109 0x16461e854516ee)) (q (w 0x1adc34c894d09fe 0x112400980d7062a 0x229c4a289491486 0x2ec07180b10016) (w 0x1a663087e280b3 0x100a035c59b021e 0x1c043f18b270102 0x1a342c18627021e))) (q (q (w 0x21e40f783d10856 0xa6c04a8a9500d6 0x1cc0b382f9181e 0x135435b88b31d26) (w 0x38c16b88af1156 0x277c545800b000e 0x1adc74980bd027e 0x5d445d82d7113a)) (q (w 0x22dc45788ab09aa 0x2ec02c800701c6 0x21e2035c0b10016 0x160c2c6810f00d2) (w 0x178451e82f91b7e 0x2d3455488b30f32 0x1ac45e86b71d26 0x135416b81751176))))) (q (q (q (q (w 0x1c45588b7115e 0x2c07180b100b2 0x93c28040598176 0x290c2248071003e) (w 0x229c034c9451292 0x16405d800b12a2 0x178c5888c1c80d7 0x22ac26a88bb0642)) (q (w 0x822037c8b3116e 0x242c5a68799147a 0xb5c03780ed117a 0x22ac45b88af1142) (w 0x2e40358007114a 0x16600580bb00b2 0x82035c5f30189 0x15f450d899500da))) (q (q (w 0x6b424881ef182e 0x140427f8051119a 0x25144a4844912a2 0x16401e844113da) (w 0x147c00588a70026 0x2534035813f1772 0x2c406086990d6e 0x16ec00588a70026)) (q (w 0xf5c065402180b2 0x53438a81bf0d16 0x3ec0d98186807b 0x94612406d8a8a) (w 0x15401e806c804b 0x4fc61e808710ca 0xb3c01285451d66 0x255c31489f105a6)))) (q (q (q (w 0x1adc34c894d0042 0x4c060844900e2 0x25144a4894f1486 0x232c4a58951114e) (w 0x16402680b10016 0x138c1c28e6c8043 0x155c07d80030ec6 0xe16b80150aa6)) (q (w 0x125c0018e870e41 0x5d42dd89ed120e 0x216c43f821509aa 0x2f409f806b13be) (w 0x22f435b8e931166 0x5d416b84a11176 0x22d426a80b504de 0x22c445588b7115e))) (q (q (w 0x1340108007113a 0x16400585bb0162 0x1c03489508007 0x2ec00180b90016) (w 0x22f407688ba8043 0x22d426a84a102ea 0x229c45588b7115e 0x2ec01088a51162)) (q (w 0xe00580590006 0x8600580131661 0x9600a80c10031 0xc01ec00514e5) (w 0xa026c00b0026 0x1af40234025804a 0xc068800b008f 0x1a600589ee80b3))))))))) (q (q (q (q (q (q (q (q (w 0x1ae4068406d8006 0x62039c00300df 0x1daa033c01500ce 0x21fc10a85dd0bc2) (w 0x1fec3f98a61100a 0x3b44137808f1c56 0x2060058003009e 0x16c40b5801b0341)) (q (w 0x1422b80811caa 0x13c5cc80150032 0xc0058ed1011e 0x203c38e83b88037) (w 0xb2c3e8865702e2 0x178423d80cf0da6 0x140e18bbd1b02 0x10c5cc808b009e))) (q (q (w 0xe6409483730616 0x64117800b0902 0x173c0404005802a 0x16c40638dd50dbe) (w 0x642408399009e 0x3647688629002a 0x14001800b011e 0x18a400d822f0252)) (q (w 0x11040338ed104de 0x2640478077007e 0x13c1cc802500e6 0x5400c84811732) (w 0xc02680d900b2 0x572001c06d0016 0x512002c00b0026 0x29cc3638583049e)))) (q (q (q (w 0x229445d88bd07a6 0x2c00988af114e 0x6c0e28a728037 0x4c01080051142) (w 0x2d2c0a340058016 0x2e942aa8437006a 0x4a402186e91b86 0xc01081cd000a)) (q (w 0x4c00a88a31176 0xb1c486401b8016 0x30f45e0822f02f6 0x160108a73000a) (w 0x4c00a88a30036 0x54053401b8016 0x6c0f38004804b 0x2c00980151146))) (q (q (w 0x22f421d81c8800b 0x1ecc1e583d3010a 0x1abc129820304de 0xc359801f025a) (w 0x229400a88a31176 0x229c05588ab0042 0x2c0098005107a 0x1e444ef80be8037)) (q (w 0x6c5768ac913d2 0x1441e80ab152a 0x2c00988a71176 0x16a438a84a8800b) (w 0x2e4420f86cf0706 0xb341688a3d0f22 0xedc6ad87890f06 0x4b413788af03a2))))) (q (q (q (q (w 0x22ec3578a7304a6 0x22c444e80151146 0x229c43c83d11156 0x6e0058013114a) (w 0x5c41d88583056d 0x28f4129826f076e 0x1e643578a730f06 0x6c57688270f22)) (q (w 0x21e41e880ab0042 0x229c45288bb000a 0x4c01e800b0026 0x30448940058016) (w 0xca009c0150016 0x2c003891b004e 0x7e009801b802a 0x15940a4803b013d))) (q (q (w 0x169408440218732 0x9e1278189119a 0x64441b800d129d 0x291c3df8027110a) (w 0x5c40de87470e96 0x11244a2892b01e6 0x54489812f0136 0x253435b80eb12ae)) (q (w 0x7c00d800b0006 0x6c4a680e1000a 0x7e012801b8016 0x8642d8e090041) (w 0x2d3c5e9859916a9 0x343f181310ffe 0x1404d800301d6 0x93c00a88a3025e)))) (q (q (q (w 0xb3416881ae801b 0x1e0c68f8a3d0f22 0x34c1d981710f12 0x22d4015826f0616) (w 0x22c444e800d0b6e 0x4bc00f80211156 0x22f41e980151146 0x22cc45786b701d6)) (q (w 0x229c45280050006 0x6c485800b0036 0x540608910801b 0x2c060801c8037) (w 0xba00ec003002a 0x6c009801d0182 0x3ba2009c003002a 0x88c0ed401b8ac2))) (q (q (w 0x6c08c8d571116 0x17b45148da30596 0x3c00580151226 0x3342eb401b8006) (w 0x17b434c801b0b76 0x2c22489450006 0x6e002800d0026 0xc5401c82130191)) (q (w 0x2304265810f04b6 0x25142f681e305f2 0x1a6412b80151226 0x68a00ec0030016) (w 0x6f4115801f830e 0xafc3b9871b147a 0x16ec0288d89042a 0x1a640c98865003a)))))) (q (q (q (q (q (w 0x2524224801b12ae 0x232c4a589451226 0xc2f680150016 0x14006801301c6) (w 0x24003891a8037 0x6c003c0150016 0x12403f4009801a 0x1c4a289131292)) (q (w 0xc00a800b0012 0x13ba003c00d000a 0xe2004c00303ba 0x17b417c810f18c2) (w 0x362410a816e8037 0xf4c45a85bb04de 0x6c43c401d917a 0x22f44578c330b1a))) (q (q (w 0x24749801d04ae 0x1400680030026 0x229c45280151146 0x10a2004c0070016) (w 0x13bc54881410bca 0x147408e40138bda 0x370c5b6878d1172 0x22f41e987b3107a)) (q (w 0x1f14060826f0026 0x22ac00482531142 0x1c45188a5114e 0xc00a800b001a) (w 0x260378007800a 0x1f1404b81cd03ed 0x245cc8481008e 0x70c068801900d2)))) (q (q (q (w 0x540058005000e 0x161d680038006 0xa003c4090005 0xfb400140098aa2) (w 0x3634a80028017 0xa00ac18f0005 0xf2400140198316 0x7600282788037)) (q (w 0xa010c40f0005 0xf1400140258786 0xbe1dd8002804f 0xa019c3bd0005) (w 0x2f8400140358b3a 0xf630480028077 0xa01fcc290005 0x91c00140439bee))) (q (q (w 0x1265bf8002808f 0xa002c00508d1 0x37bc001404d9d8e 0x1461868002809f) (w 0xa02cc6f70005 0x22fc0014067915a 0xe00b800280d3 0x5e2438583009d)) (q (w 0x12628181590091 0x244a036c2650035 0x1e44654073800e 0x18c2a0407783ea) (w 0x8c5e140638012 0x1e600485bb1872 0x15cc462804d120d 0x322429f806301ea))))) (q (q (q (q (w 0x16ec035891700b6 0x246a031c7c30012 0xf644e582690206 0x3f4031810d037e) (w 0x247446185c505ae 0x1ae402b80090d5e 0x248449189171786 0x228c61c807900e6)) (q (w 0x2435d86d10d76 0x17844ef83c080c7 0xb5c4f984e30f22 0x1f341a2807a80d7) (w 0x1b943f5831e80e7 0x2a9c51783750796 0xd403d810d00f3 0x1c48982d700b6))) (q (q (w 0x2cd4035407f8012 0x1e471480d506ea 0x16c16b807f006a 0x2448b80071226) (w 0x160c2438bda80d7 0x210c48d87010c42 0x336401f8067176e 0x18e401187ab001e)) (q (w 0x245c368806b1246 0x228c02d80630012 0x72007cc390d76 0x1c3c051876500aa) (w 0xe0c14889f90126 0x28bc1ec823d0e0a 0x1ec0868e4d154e 0x2416b8607006a)))) (q (q (q (w 0x884000801c806b 0xa44387875d0eca 0x28bc1ec823d0706 0x246a000ce4d154e) (w 0x1f8401a805703c2 0x16c49182d701fa 0x1c489891d1186 0x760048917124e)) (q (w 0xb2c02280330799 0x630380090002 0x1714000810d00e5 0xf340058cd48003) (w 0x2dc0204033843e 0xcac3f884cb0b06 0x249c01e80571236 0xcc16580fd0fc2))) (q (q (w 0x1b4400e803d0002 0x230c4518009122e 0x18c0038913123a 0x1aec00789271872) (w 0x3e1f182be8003 0x121c2c1804f1101 0x1f0c1608dbf0b1a 0x24a448d801d8fc2)) (q (w 0x244c48e82d7042e 0x2448b8923000e 0x2f245e980828067 0x2f0c02b8257015e) (w 0xcc02d80090d72 0x16ac2c1804c8067 0x322403d81b3118a 0x43435c805709fe))))))) (q (q (q (q (q (q (w 0x140400e874f0e1a 0x2448b805b1a9a 0x76494891b1246 0x742dd80b31785) (w 0x30e400486d10066 0x600086bb1146 0xa7200ec2170fc1 0x84000400b8016)) (q (w 0x6ac1ee841e8003 0xce00f82cd05a2 0xafa01ac7910faa 0x1d8c0a6822104e2) (w 0x884007403d8222 0x3e1688d1d0eba 0x1e6c00783811a2d 0xb4401e801f0fc2))) (q (q (w 0x6f438680df0222 0x277c05480351396 0x3b8c4ce400f806a 0x201ec5bf0b82) (w 0x186c00d400180de 0x16341f08a388037 0x2401180b2807f 0xefc0308b0e8047)) (q (w 0x6a020c0210002 0x4cc6ae80ef0092 0x93c3548b4f0086 0x12c0fe401b8002) (w 0x10400d40458b6a 0x12601b8a068037 0x6e00080410036 0x1146a7824f1ac5)))) (q (q (q (w 0x4024801b0002 0x6e0208a050082 0x6a020c0370089 0x290c0cb401b8042) (w 0x1164a4894510ca 0x89c06e8b9d0009 0x2344434807d12f6 0x2a472089cb0e6e)) (q (w 0x1e443ca80a1014a 0x45c16b89f3154e 0x2a9c4e58034800b 0x23944dd89231736) (w 0x264c4ba8871133a 0x45c02b8005138a 0x2afc072885c800b 0x7cc13282910666))) (q (q (w 0x39341ec8a2f0e96 0x171400080a90e1a 0x245a024c00905ae 0x3c82025c86906f6) (w 0x114002804b0092 0x15c450801b0012 0x12040008041022e 0x1477980ac800b)) (q (w 0x1042da80090d8a 0x40208a050002 0x30c3798ac2800b 0x60400f404181b6) (w 0x3c1c3f68f1d1b06 0x1e6451e879105ae 0x824457401f93e6 0x1dc01e801f1156))))) (q (q (q (q (w 0x1e644ef8abf147a 0x3c0c4f987910f2e 0x120400480050036 0xec200fc0010006) (w 0x3c2c2c18d2f0032 0x2524489894510ca 0x40018009114e 0x361c3ea8208807b)) (q (w 0x243868e4d1396 0x140453440458002 0x114086824f168e 0x2405482d70002) (w 0x11602580010006 0x12642d837b1145 0x6c00f803d008a 0x24a200fc481000a))) (q (q (w 0x247448d88610066 0x360c4cd80348067 0xcc35f87ed1e3a 0x1dc43c887d501f2) (w 0x2a9c386874b1396 0x2e7442c40338152 0x2d1c5a785450032 0x4089886d10ee)) (q (w 0xcc0008031021a 0xf64808f070012 0x2aac1328d4b0881 0x21bc10e824f0916) (w 0xdd4000800906f6 0x2a438280010062 0x9c6a540458012 0x4341278b4f00ea)))) (q (q (q (w 0x26c0248001008a 0x7c01e87050096 0x1478184810002 0x840028b0f0036) (w 0x110c2a289ce800b 0x290c00dc4530b5a 0x1efc0008a7f01d6 0xb7c4e587d50e96)) (q (w 0x21944a28913114e 0x12044a48a5d0012 0x400d8008803f 0x2fc45f98bc48037) (w 0x6c2658a430bda 0x400f8a7f14ba 0x1d2c3df80051292 0x229c16f89cb0faa))) (q (q (w 0x2443289451226 0x246a00dcf030902 0xb5c07b886d039e 0x2a400080eb0006) (w 0x1a44bb401f8012 0x249c6a68174804f 0x2400f8f471502 0xa201ec0010006)) (q (w 0xa601e8a590002 0x21541a589ed18b9 0x132c26b82cb0cce 0x93c43a8315039e) (w 0x29640548031027a 0x2a04004800101d6 0xa6000802901d6 0x7542d4858300d1)))))) (q (q (q (q (q (w 0x132c6a687d50a2a 0x274038854d1396 0x245c430891b037e 0x281436086910da2) (w 0x40148057022e 0xa600d84810012 0x40018f470061 0x2a42f4403d8012)) (q (w 0x48c1658031008b 0x2872024c0090002 0x21d447680351396 0x2a435a80451342) (w 0x1245408ce50062 0xd60048001007a 0x2d3c4fb805110bd 0x272c0dd8171007b))) (q (q (w 0x240018bef0f22 0x1400d84810002 0x12648b88690226 0xbec6dd824f008d) (w 0x12409180b30602 0x12c0898e511092 0xd4434891714b2 0x6c24080050012)) (q (w 0x6aa01ac0290002 0xf643ea838504d2 0x6fc00789cb154e 0x1b4448b88611236) (w 0x15fc36088c3123a 0xd402b811714ca 0x2400285c50052 0x3c1a007c01b0902)))) (q (q (q (w 0x6c2408a07003e 0x44c019401f801e 0x246c1803106f6 0x120400f8f070002) (w 0x3c587800f0036 0x2407580ec801f 0x3b043ec401f8002 0x40048dad0006)) (q (w 0x2c3402e88788053 0x93c01e80150032 0x22f401481230596 0x29dc35f88b3003e) (w 0x22ac24080050002 0x6c451837b115e 0x3c52f800f10b6 0x2d144f040058042))) (q (q (w 0x1c002400f8eb6 0x93c5ab82da800b 0x2ffa00dc00100be 0x2ae41208bc7095a) (w 0x16d411c80050aca 0xefc11c80410002 0x42da80210012 0xdc021800c803f)) (q (w 0x42da824f0056 0x7e010801f140a 0xa64a28d2f1c75 0x93c1bc8043036d) (w 0x2c3c000800510e6 0x281a019c01f0042 0x7e0108033003e 0x32fc5898597004d))))) (q (q (q (q (w 0x400580110d22 0x24418a400b800a 0x290c22489450242 0x254400480010052) (w 0x32fa013c01f0016 0x4008869100a6 0xe2008c5ed000a 0x21cc1bc801b002a)) (q (w 0x297400ac001000a 0x1be41d8401b804e 0x2974013c0190002 0x15a00dc9490036) (w 0xa60868121169e 0x2200dc01b1e05 0x28e44bd40338a0a 0xcc4b985131bc2))) (q (q (w 0x24000824f0006 0x2407880e90016 0x29145ab8cbe8007 0x1433c867d004a) (w 0x5407440358002 0x5c1ef40038006 0x3a200ac0a91c76 0x214a001c003004e)) (q (w 0x5e2db800105d2 0x7fc01d84ad0b41 0x93c1bc802b001a 0x411c800510e6) (w 0xc00b85b7161e 0x121c3d78f06801b 0x15944e786a90886 0x2c3c0008009000a)))) (q (q (q (w 0x400680190052 0xe00f801b0006 0xfc4408015122d 0x3534007400d8012) (w 0x2c494800d0a5e 0x15c00489211246 0x32a2005c0010062 0x36ea006c58d07c2)) (q (w 0xea40f380970602 0x42f681d90046 0xf2c0364005800a 0x2416a84c10ad2) (w 0x132c5f9804e801f 0x14bc5b889e10b06 0x210c26187e1001e 0x344408019000a))) (q (q (w 0x17b401a80111252 0x2474461800b0046 0xc402b80091226 0x246c0188b0f0002) (w 0xe00f80010006 0xc00080ed0011 0x297c0138878800b 0x1445e803f0017)) (q (w 0x22bc4538009116e 0x1600f8003116a 0x4c45e800d0015 0x22bc4538001000a) (w 0x1afc45940058006 0xe00188a3000a 0x412780331289 0x4842a58362800b)))))))) (q (q (q (q (w 0x2554004800500ae 0x2962002c94912a2 0x240028d791e8e 0x740f040058006) (w 0x248c16b891d0da2 0x24000803100ae 0xc493891b1226 0xb46aa4005800a)) (q (w 0x93c012802f0fea 0x8fc5e3400b8002 0x1a5c33f80590462 0x2814000824f0016) (w 0xa2005c0050006 0x189c032400d88c6 0x2cfc1d8866b0b06 0x272c3ea8747105a))) (q (q (w 0x364c19a8b62801f 0x644c48dd307c2 0x1e443ea800f02e2 0x33943a389cb0e7e) (w 0xb2c09e88ed1342 0x34386400f8996 0xc5426684d1001e 0x2a0452c80450152)) (q (w 0x14005800914fe 0x2814000824f0006 0xc00080890006 0xc53b8003140e) (w 0x1c010808d0042 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h59 h79 h95 h97 h103 h109 h112 h114
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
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
  have good : Claims4 f s2568089 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 (R u65 Z866 65) 82),Z1546,(R Z2696 u114 114)⟩,⟨⟨Z276,Z3944,Z276,Z276⟩,Z1059,(R u98 Z1840 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z489,(R Z4025 u112 112),Z489,Z489⟩,Z1227,Z2106,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z643 u45 45),Z4118,(R Z643 u45 45),(R Z643 u45 45)⟩,Z1406,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3582⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3857,(R u1 Z101 1),(R u1 Z101 1)⟩,Z941,(R (R Z1630 u31 31) u64 64),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z314,(R Z3963 u79 79),Z314,Z314⟩,(R u82 Z1107 82),(R u34 Z1917 34),Z3007⟩,⟨⟨Z531,Z4045,Z531,Z531⟩,Z1277,(R u98 Z2158 98),Z3351⟩,⟨⟨Z705,Z4149,Z705,Z705⟩,Z1437,(R Z2381 u112 112),Z3633⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3900,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z974 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2788⟩,⟨⟨Z388,Z3982,Z388,Z388⟩,(R u95 Z1157 95),Z1962,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z586,Z4064,Z586,Z586⟩,(R u82 Z1322 82),(R (R Z2221 u111 111) u123 123),Z3456⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4167,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R u95 Z1484 95),(R u34 (R u18 Z2560 18) 34),Z3686⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3923,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1012 82),(R u34 Z1802 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4006,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1200,Z2031,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z610,Z4093,Z610,Z610⟩,(R Z1362 u31 31),Z2257,Z3505⟩,⟨Z795,Z1516,Z2647,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z902 82),(R u127 (R u95 Z1583 95) 127),Z2706⟩,⟨⟨Z287,(R Z3949 u103 103),Z287,Z287⟩,Z1070,Z1868,Z2965⟩,⟨⟨(R Z509 u66 66),Z4030,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1231,(R u34 Z2128 34),Z3318⟩,⟨⟨(R u109 Z653 109),Z4122,(R u109 Z653 109),(R u109 Z653 109)⟩,Z1413,Z2343,Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,Z953,(R u95 Z1637 95),Z2755⟩,⟨⟨Z320,(R Z3967 u79 79),Z320,Z320⟩,(R u82 Z1114 82),(R u34 Z1924 34),(R Z3015 u114 114)⟩,⟨⟨Z546,Z4049,Z546,Z546⟩,Z1286,Z2166,Z3373⟩,⟨⟨Z717,Z4155,Z717,Z717⟩,Z1441,(R (R Z2458 u47 47) u64 64),Z3641⟩⟩,⟨⟨⟨Z176,(R Z3906 u103 103),Z176,Z176⟩,(R u18 Z984 18),Z1763,Z2795⟩,⟨⟨Z398,Z3986,Z398,Z398⟩,(R Z1178 u119 119),(R (R Z1984 u47 47) u55 55),(R u59 Z3075 59)⟩,⟨⟨Z593,(R Z4070 u112 112),Z593,Z593⟩,(R u82 Z1329 82),Z2228,Z3463⟩,⟨Z780,(R Z1498 u125 125),(R u59 Z2603 59),Z3724⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3928 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1027,(R u34 Z1812 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4011,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1212,(R (R Z2058 u103 103) u112 112),Z3197⟩,⟨⟨Z614,Z4101,Z614,Z614⟩,(R u95 Z1373 95),Z2269,Z3525⟩,⟨Z815,Z1529,Z2670,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z910 82),(R u127 (R u95 Z1594 95) 127),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R Z296 u66 66),Z3955,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1081 18),(R u109 Z1887 109),Z2992⟩,⟨⟨Z517,Z4034,Z517,Z517⟩,Z1248,(R u34 Z2135 34),Z3325⟩,⟨⟨(R Z665 u79 79),(R Z4136 u112 112),(R Z665 u79 79),(R Z665 u79 79)⟩,Z1426,(R Z2354 u45 45),Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,(R u65 Z125 65),(R u65 Z125 65)⟩,Z964,(R u34 (R u1 Z1666 1) 34),Z2768⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z3973 u79 79),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R u82 Z1121 82),(R u98 Z1938 98),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z558,Z4054,Z558,Z558⟩,(R u18 Z1297 18),(R u59 Z2190 59),Z3422⟩,⟨⟨Z721,Z4159,Z721,Z721⟩,Z1455,Z2488,Z3661⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3914,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z998 82),Z1781,(R Z2805 u114 114)⟩,⟨⟨Z402,(R Z3993 u103 103),Z402,Z402⟩,Z1187,Z2016,Z3091⟩,⟨⟨Z598,Z4075,Z598,Z598⟩,Z1337,Z2235,Z3488⟩,⟨Z784,Z1503,Z2624,Z3745⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3936,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1039,(R u98 Z1826 98),(R u59 Z2916 59)⟩,⟨⟨(R u65 Z447 65),Z4015,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1216,Z2064,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z618,(R Z4108 u103 103),Z618,Z618⟩,(R u95 Z1384 95),(R u109 Z2307 109),Z3540⟩,⟨(R (R Z828 u79 79) u112 112),Z1535,Z2680,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3852,(R u1 Z91 1),(R u1 Z91 1)⟩,Z924,Z1617,Z2736⟩,⟨⟨Z305,Z3959,Z305,Z305⟩,(R u18 Z1089 18),(R u34 Z1906 34),Z2998⟩,⟨⟨Z524,Z4039,Z524,Z524⟩,Z1267,(R u98 Z2151 98),Z3335⟩,⟨⟨Z694,(R Z4140 u112 112),Z694,Z694⟩,Z1430,(R u109 Z2364 109),Z3618⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3895,(R u65 Z129 65),(R u65 Z129 65)⟩,Z969,(R u34 (R Z1729 u2 2) 34),Z2781⟩,⟨⟨Z377,(R Z3978 u79 79),Z377,Z377⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z1948 98),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,(R u18 Z1305 18),Z2211,Z3439⟩,⟨⟨Z735,Z4163,Z735,Z735⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2538 u97 97) u114 114),Z3670⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3918,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1008 82),(R (R Z1795 u97 97) u103 103),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z406,(R Z3999 u112 112),Z406,Z406⟩,Z1192,Z2021,Z3113⟩,⟨⟨Z603,(R Z4079 u103 103),Z603,Z603⟩,(R u59 Z1351 59),Z2242,Z3495⟩,⟨Z790,Z1509,(R (R Z2642 u119 119) u123 123),Z3760⟩⟩,⟨⟨⟨Z244,(R Z3940 u79 79),Z244,Z244⟩,Z1048,(R u98 Z1836 98),Z2947⟩,⟨⟨Z455,Z4019,Z455,Z455⟩,Z1223,(R u109 Z2096 109),Z3223⟩,⟨⟨Z624,(R Z4112 u103 103),Z624,Z624⟩,Z1399,(R (R u109 Z2324 109) u111 111),Z3560⟩,⟨(R u18 (R u1 Z840 1) 18),Z1540,Z2690,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z891 18),Z1547,(R Z2697 u114 114)⟩,⟨⟨Z277,Z3945,Z277,Z277⟩,Z1064,(R u98 Z1841 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z497,Z4026,Z497,Z497⟩,Z1228,(R u109 Z2109 109),(R Z3228 u125 125)⟩,⟨⟨Z650,Z4119,Z650,Z650⟩,Z1407,Z2329,Z3589⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3860,(R u1 Z102 1),(R u1 Z102 1)⟩,Z950,(R (R Z1631 u31 31) u64 64),(R Z2751 u125 125)⟩,⟨⟨Z315,(R Z3964 u79 79),Z315,Z315⟩,(R u82 Z1108 82),(R u34 Z1918 34),Z3010⟩,⟨⟨Z536,Z4046,Z536,Z536⟩,Z1280,(R u98 Z2160 98),Z3352⟩,⟨⟨Z714,Z4151,Z714,Z714⟩,Z1438,Z2446,Z3635⟩⟩,⟨⟨⟨Z172,Z3901,Z172,Z172⟩,(R u18 Z981 18),Z1746,Z2789⟩,⟨⟨Z389,Z3983,Z389,Z389⟩,(R u95 Z1160 95),(R (R Z1979 u47 47) u55 55),(R u59 Z3042 59)⟩,⟨⟨Z588,Z4065,Z588,Z588⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3458⟩,⟨Z777,(R u95 Z1485 95),(R u34 (R u18 Z2561 18) 34),Z3688⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3924,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1021,(R u34 Z1803 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4008,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1202,Z2034,(R Z3121 u123 123)⟩,⟨⟨Z611,Z4095,Z611,Z611⟩,(R u95 Z1368 95),Z2258,Z3506⟩,⟨Z796,Z1525,Z2652,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z903 82),(R u127 (R u95 Z1586 95) 127),Z2710⟩,⟨⟨Z288,Z3950,Z288,Z288⟩,Z1071,(R Z1874 u45 45),Z2972⟩,⟨⟨(R Z510 u66 66),Z4031,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1235,(R u34 Z2131 34),Z3319⟩,⟨⟨(R u109 Z654 109),Z4123,(R u109 Z654 109),(R u109 Z654 109)⟩,Z1418,Z2344,Z3596⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,Z961,(R u95 Z1640 95),Z2756⟩,⟨⟨Z329,(R (R Z3969 u79 79) u103 103),Z329,Z329⟩,(R u82 Z1115 82),(R u98 Z1932 98),(R Z3016 u114 114)⟩,⟨⟨Z547,Z4050,Z547,Z547⟩,Z1287,Z2170,Z3395⟩,⟨⟨Z718,Z4156,Z718,Z718⟩,Z1444,(R (R Z2459 u47 47) u64 64),Z3642⟩⟩,⟨⟨⟨Z184,Z3907,Z184,Z184⟩,(R u18 Z985 18),Z1764,Z2799⟩,⟨⟨Z399,Z3987,Z399,Z399⟩,Z1182,Z2011,(R u59 Z3079 59)⟩,⟨⟨Z594,Z4071,Z594,Z594⟩,(R u82 Z1331 82),Z2229,Z3464⟩,⟨Z781,Z1500,(R u59 Z2609 59),Z3725⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3929,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1032,(R u34 Z1813 34),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z441 65),Z4012,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1213,(R (R Z2059 u103 103) u112 112),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z615,(R Z4103 u103 103),Z615,Z615⟩,Z1375,(R Z2270 u112 112),Z3536⟩,⟨Z817,Z1532,Z2671,Z3793⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3847,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u127 (R u95 Z1597 95) 127),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R Z298 u66 66),Z3956,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1083 18),(R u109 Z1898 109),Z2994⟩,⟨⟨Z518,Z4035,Z518,Z518⟩,Z1254,(R u34 Z2137 34),Z3327⟩,⟨⟨Z671,(R Z4137 u112 112),Z671,Z671⟩,Z1427,(R u109 Z2361 109),Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,Z965,(R u34 (R u1 Z1669 1) 34),Z2776⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z3975 u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1126,(R u98 Z1942 98),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R Z559 u79 79),(R Z4056 u112 112),(R Z559 u79 79),(R Z559 u79 79)⟩,(R u18 Z1299 18),(R Z2192 u47 47),Z3424⟩,⟨⟨Z722,Z4160,Z722,Z722⟩,(R (R Z1469 u31 31) u61 61),Z2512,Z3663⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3915,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z999 82),Z1782,Z2859⟩,⟨⟨Z403,(R Z3994 u103 103),Z403,Z403⟩,Z1189,Z2017,(R Z3097 u64 64)⟩,⟨⟨Z599,Z4076,Z599,Z599⟩,Z1341,Z2236,Z3489⟩,⟨Z785,Z1504,Z2630,Z3756⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3937,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1043,(R u98 Z1827 98),(R u59 Z2927 59)⟩,⟨⟨(R u65 Z449 65),Z4016,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1217,(R u109 Z2091 109),Z3220⟩,⟨⟨Z619,(R Z4109 u103 103),Z619,Z619⟩,(R Z1391 u123 123),(R u109 Z2309 109),Z3542⟩,⟨(R u18 (R u1 Z833 1) 18),Z1536,Z2681,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,Z934,(R Z1627 u31 31),Z2745⟩,⟨⟨Z308,Z3960,Z308,Z308⟩,(R u18 Z1094 18),(R u34 Z1910 34),Z3001⟩,⟨⟨Z525,(R Z4041 u112 112),Z525,Z525⟩,Z1268,(R u98 Z2152 98),Z3337⟩,⟨⟨Z695,Z4141,Z695,Z695⟩,Z1432,(R u109 Z2365 109),Z3619⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3896,(R u65 Z130 65),(R u65 Z130 65)⟩,Z970,(R u98 Z1735 98),Z2782⟩,⟨⟨Z378,(R Z3979 u79 79),Z378,Z378⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z1949 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z568,Z4061,Z568,Z568⟩,(R u18 Z1306 18),(R (R Z2217 u111 111) u123 123),Z3445⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4164,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R u95 Z1474 95),(R (R Z2539 u97 97) u114 114),Z3680⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3919 u79 79),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1009 82),Z1799,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4000 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1196,Z2025,Z3117⟩,⟨⟨Z605,Z4081,Z605,Z605⟩,(R u59 Z1356 59),Z2247,Z3496⟩,⟨Z791,Z1510,(R Z2644 u123 123),Z3761⟩⟩,⟨⟨⟨Z247,Z3941,Z247,Z247⟩,Z1053,(R u98 Z1837 98),Z2948⟩,⟨⟨Z459,Z4020,Z459,Z459⟩,Z1224,(R u109 Z2097 109),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z626,(R Z4113 u103 103),Z626,Z626⟩,Z1400,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3572⟩,⟨(R u82 (R u65 Z859 65) 82),Z1541,Z2691,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3826,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R Z900 u2 2) 18),Z1548,(R Z2699 u114 114)⟩,⟨⟨Z281,Z3946,Z281,Z281⟩,Z1065,Z1850,(R Z2962 u123 123)⟩,⟨⟨Z498,Z4028,Z498,Z498⟩,Z1229,(R Z2114 u97 97),(R Z3229 u128 128)⟩,⟨⟨(R u109 Z651 109),Z4120,(R u109 Z651 109),(R u109 Z651 109)⟩,Z1411,Z2341,Z3591⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,(R u1 Z103 1),(R u1 Z103 1)⟩,Z951,(R u95 Z1633 95),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z317,(R Z3965 u79 79),Z317,Z317⟩,(R u82 Z1109 82),(R u34 Z1922 34),(R Z3012 u114 114)⟩,⟨⟨Z541,Z4047,Z541,Z541⟩,Z1282,(R u98 Z2161 98),Z3359⟩,⟨⟨Z715,Z4153,Z715,Z715⟩,Z1439,Z2450,Z3637⟩⟩,⟨⟨⟨Z173,Z3902,Z173,Z173⟩,(R u18 Z982 18),Z1751,Z2793⟩,⟨⟨Z391,Z3984,Z391,Z391⟩,Z1161,(R (R Z1982 u47 47) u55 55),Z3071⟩,⟨⟨Z590,(R Z4067 u103 103),Z590,Z590⟩,(R u82 Z1325 82),Z2223,Z3460⟩,⟨Z778,(R u95 Z1487 95),Z2594,Z3690⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3925,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1023,(R u34 Z1810 34),(R Z2908 u119 119)⟩,⟨⟨(R u65 Z434 65),Z4009,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1210,Z2053,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z612,Z4097,Z612,Z612⟩,Z1370,Z2259,Z3517⟩,⟨Z797,Z1526,Z2664,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z906 82),(R u127 (R u95 Z1588 95) 127),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z289,(R Z3952 u112 112),Z289,Z289⟩,Z1076,(R Z1877 u45 45),Z2978⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,Z1236,(R u34 Z2132 34),Z3321⟩,⟨⟨(R u109 Z663 109),(R Z4133 u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1423,Z2345,Z3602⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,Z962,(R Z1658 u128 128),Z2757⟩,⟨⟨Z332,(R Z3970 u79 79),Z332,Z332⟩,(R u82 Z1119 82),(R u98 Z1936 98),(R Z3017 u114 114)⟩,⟨⟨Z548,Z4051,Z548,Z548⟩,Z1288,(R u59 Z2178 59),Z3397⟩,⟨⟨Z719,Z4157,Z719,Z719⟩,Z1447,(R (R Z2460 u47 47) u64 64),Z3644⟩⟩,⟨⟨⟨Z185,(R Z3909 u112 112),Z185,Z185⟩,(R u18 Z986 18),Z1770,(R Z2802 u114 114)⟩,⟨⟨Z400,Z3988,Z400,Z400⟩,Z1184,Z2013,(R u59 Z3080 59)⟩,⟨⟨Z595,Z4073,Z595,Z595⟩,(R u82 Z1332 82),Z2230,Z3465⟩,⟨Z782,Z1501,(R u59 Z2614 59),Z3726⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3931 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1037,(R u34 Z1814 34),Z2912⟩,⟨⟨(R u65 Z443 65),Z4013,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1214,(R (R Z2061 u103 103) u112 112),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z616,(R (R Z4105 u103 103) u112 112),Z616,Z616⟩,(R u95 Z1379 95),(R Z2271 u112 112),Z3538⟩,⟨Z820,Z1533,Z2678,Z3794⟩⟩⟩,⟨⟨⟨⟨Z88,Z3848,Z88,Z88⟩,Z917,(R u95 (R Z1600 u79 79) 95),Z2732⟩,⟨⟨Z300,Z3957,Z300,Z300⟩,(R u18 Z1087 18),(R (R Z1901 u97 97) u103 103),Z2995⟩,⟨⟨Z519,Z4036,Z519,Z519⟩,Z1259,(R u98 Z2145 98),Z3328⟩,⟨⟨Z677,(R Z4138 u112 112),Z677,Z677⟩,Z1428,(R u109 Z2362 109),Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,Z966,(R u34 Z1719 34),Z2778⟩,⟨⟨Z353,(R Z3976 u79 79),Z353,Z353⟩,Z1129,(R u98 Z1943 98),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R Z560 u79 79),Z4057,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u18 Z1302 18),Z2198,Z3427⟩,⟨⟨Z723,Z4161,Z723,Z723⟩,(R (R Z1470 u31 31) u61 61),Z2525,Z3665⟩⟩,⟨⟨⟨Z194,Z3916,Z194,Z194⟩,(R u82 Z1000 82),Z1792,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z404,Z3995,Z404,Z404⟩,Z1190,Z2019,Z3111⟩,⟨⟨Z600,Z4077,Z600,Z600⟩,(R u59 Z1345 59),Z2240,Z3491⟩,⟨Z786,Z1506,Z2636,Z3758⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3938,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1044,(R u98 Z1828 98),(R Z2937 u61 61)⟩,⟨⟨(R u65 Z450 65),Z4017,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1218,Z2093,Z3221⟩,⟨⟨Z620,(R Z4110 u103 103),Z620,Z620⟩,Z1394,(R u109 Z2311 109),Z3543⟩,⟨(R u18 (R u1 Z836 1) 18),Z1538,Z2682,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3855,(R u1 Z99 1),(R u1 Z99 1)⟩,Z935,(R (R Z1628 u31 31) u64 64),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z309,(R Z3961 u79 79),Z309,Z309⟩,(R u18 Z1095 18),(R u34 Z1911 34),Z3003⟩,⟨⟨Z529,Z4042,Z529,Z529⟩,Z1271,(R u98 Z2154 98),Z3339⟩,⟨⟨Z702,Z4145,Z702,Z702⟩,Z1433,Z2374,Z3620⟩⟩,⟨⟨⟨Z139,(R Z3897 u79 79),Z139,Z139⟩,(R u18 Z972 18),(R u98 Z1736 98),Z2783⟩,⟨⟨Z382,(R Z3980 u79 79),Z382,Z382⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z1950 98),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z574,Z4062,Z574,Z574⟩,(R u82 Z1316 82),(R Z2218 u111 111),Z3446⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4165,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R u95 Z1476 95),(R u34 (R u18 Z2551 18) 34),Z3682⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3921,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1010 82),(R u34 Z1800 34),Z2898⟩,⟨⟨(R u1 Z411 1),Z4003,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1197,Z2026,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z606,(R Z4085 u112 112),Z606,Z606⟩,(R u59 Z1357 59),Z2252,Z3498⟩,⟨Z792,Z1513,(R (R Z2645 u119 119) u123 123),Z3762⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3942,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1057,(R u98 Z1838 98),Z2958⟩,⟨⟨Z462,(R Z4022 u103 103),Z462,Z462⟩,Z1225,(R u109 Z2102 109),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z630,(R Z4115 u112 112),Z630,Z630⟩,Z1401,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3575⟩,⟨(R u82 (R u65 Z862 65) 82),Z1542,Z2692,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z901 82),Z1551,Z2700⟩,⟨⟨Z282,Z3947,Z282,Z282⟩,Z1069,Z1852,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z504,Z4029,Z504,Z504⟩,Z1230,Z2117,Z3317⟩,⟨⟨Z652,Z4121,Z652,Z652⟩,Z1412,Z2342,Z3594⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,Z952,(R u95 Z1634 95),Z2753⟩,⟨⟨Z318,(R Z3966 u79 79),Z318,Z318⟩,(R u82 Z1113 82),(R u34 Z1923 34),(R Z3013 u114 114)⟩,⟨⟨Z542,Z4048,Z542,Z542⟩,Z1285,(R u98 Z2163 98),Z3372⟩,⟨⟨Z716,Z4154,Z716,Z716⟩,Z1440,(R (R Z2456 u47 47) u64 64),Z3639⟩⟩,⟨⟨⟨Z175,Z3903,Z175,Z175⟩,(R u18 Z983 18),Z1753,Z2794⟩,⟨⟨Z395,Z3985,Z395,Z395⟩,(R u95 Z1172 95),(R (R Z1983 u47 47) u55 55),(R u59 Z3074 59)⟩,⟨⟨Z591,Z4068,Z591,Z591⟩,(R u82 Z1328 82),Z2224,Z3462⟩,⟨Z779,Z1490,(R u59 Z2602 59),Z3716⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3926,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1025,(R u34 Z1811 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4010,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1211,Z2056,Z3177⟩,⟨⟨Z613,Z4099,Z613,Z613⟩,(R u95 Z1372 95),Z2265,Z3521⟩,⟨Z814,Z1528,Z2665,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3832,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z907 82),(R u127 (R u95 Z1592 95) 127),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z293,Z3953,Z293,Z293⟩,(R u18 Z1077 18),(R u109 Z1886 109),Z2989⟩,⟨⟨Z513,Z4033,Z513,Z513⟩,Z1242,(R u34 Z2134 34),Z3323⟩,⟨⟨(R u109 Z664 109),(R Z4135 u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1424,(R Z2351 u45 45),Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,Z963,(R u34 (R u1 Z1663 1) 34),Z2767⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z3972 u79 79) u112 112),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R u82 Z1120 82),(R u98 Z1937 98),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z554,(R Z4053 u103 103),Z554,Z554⟩,(R u18 Z1290 18),(R u59 Z2180 59),Z3399⟩,⟨⟨Z720,Z4158,Z720,Z720⟩,Z1453,(R Z2461 u64 64),Z3651⟩⟩,⟨⟨⟨Z187,Z3912,Z187,Z187⟩,(R u82 Z997 82),Z1780,(R Z2804 u114 114)⟩,⟨⟨Z401,Z3991,Z401,Z401⟩,Z1186,Z2014,(R u59 Z3081 59)⟩,⟨⟨Z597,Z4074,Z597,Z597⟩,(R u82 Z1334 82),Z2233,Z3467⟩,⟨Z783,Z1502,Z2623,Z3729⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3934,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1038,(R u34 Z1815 34),(R u59 Z2914 59)⟩,⟨⟨(R u65 Z446 65),Z4014,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1215,(R (R Z2062 u103 103) u112 112),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z617,(R Z4106 u103 103),Z617,Z617⟩,Z1381,(R Z2275 u112 112),Z3539⟩,⟨(R (R Z826 u79 79) u112 112),Z1534,Z2679,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3850,(R u1 Z89 1),(R u1 Z89 1)⟩,Z922,Z1606,Z2733⟩,⟨⟨Z302,Z3958,Z302,Z302⟩,(R u18 Z1088 18),Z1905,Z2997⟩,⟨⟨Z522,(R Z4038 u103 103),Z522,Z522⟩,Z1265,(R u98 Z2148 98),Z3333⟩,⟨⟨Z690,(R Z4139 u112 112),Z690,Z690⟩,Z1429,(R u109 Z2363 109),Z3617⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,Z967,(R u34 Z1720 34),Z2779⟩,⟨⟨Z362,(R Z3977 u79 79),Z362,Z362⟩,Z1132,(R u98 Z1944 98),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R Z564 u79 79),Z4059,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u18 Z1303 18),Z2200,Z3434⟩,⟨⟨Z726,Z4162,Z726,Z726⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2537 u97 97) u114 114),Z3668⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3917,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1007 82),(R (R Z1794 u97 97) u103 103),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z405,Z3996,Z405,Z405⟩,Z1191,Z2020,Z3112⟩,⟨⟨Z601,Z4078,Z601,Z601⟩,(R u59 Z1350 59),Z2241,Z3493⟩,⟨Z787,Z1507,(R (R Z2641 u119 119) u123 123),Z3759⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3939,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1046,(R u98 Z1829 98),Z2946⟩,⟨⟨(R u65 Z452 65),Z4018,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1222,Z2094,Z3222⟩,⟨⟨Z621,(R Z4111 u103 103),Z621,Z621⟩,Z1395,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3553⟩,⟨(R u18 (R u1 Z838 1) 18),Z1539,Z2683,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3856,(R u1 Z100 1),(R u1 Z100 1)⟩,Z936,(R (R Z1629 u31 31) u64 64),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z310,(R Z3962 u79 79),Z310,Z310⟩,(R u82 Z1103 82),(R u34 Z1916 34),Z3004⟩,⟨⟨Z530,Z4044,Z530,Z530⟩,Z1274,(R u98 Z2157 98),Z3341⟩,⟨⟨Z703,Z4147,Z703,Z703⟩,Z1436,Z2375,Z3632⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3899,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z973 18),(R u98 Z1739 98),Z2787⟩,⟨⟨Z383,Z3981,Z383,Z383⟩,(R (R Z1155 u31 31) u55 55),Z1955,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z575,Z4063,Z575,Z575⟩,(R u82 Z1319 82),(R (R Z2219 u111 111) u123 123),Z3452⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4166,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1478,(R u34 (R u18 Z2557 18) 34),Z3684⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3922,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1011 82),(R u34 Z1801 34),Z2901⟩,⟨⟨(R u1 Z417 1),Z4005,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1199,Z2028,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z607,Z4091,Z607,Z607⟩,(R u59 Z1361 59),Z2253,Z3500⟩,⟨Z793,Z1515,(R (R Z2646 u119 119) u123 123),Z3763⟩⟩,⟨⟨⟨Z275,Z3943,Z275,Z275⟩,Z1058,(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z486,Z4023,Z486,Z486⟩,Z1226,(R u109 Z2103 109),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z632,Z4116,Z632,Z632⟩,Z1404,(R (R u109 Z2327 109) u125 125),Z3579⟩,⟨(R u82 (R u65 Z864 65) 82),Z1545,Z2693,Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
