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
private def s2568486 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117660629778496) (lf 90119) (lf 90119)) (lf 15637881001) (lf 53331750412365) (lf 3293443)) (node (node (lf 95667109314694) (lf 16242221170) (lf 95667109314694) (lf 95667109314694)) (lf 12953460905) (lf 66526963769369) (lf 3211591)) (node (lf 84626873552489231146975240) (lf 33539064422427) (lf 7047274567) (lf 10939990040)) (node (lf 1318945) (lf 127008023060679) (lf 1085497268139327664) (lf 14362632278))) (node (node (node (lf 4764917767) (lf 16107044931) (lf 4764917767) (lf 4764917767)) (lf 129205167055019) (lf 133605361377491) (lf 3408159)) (node (node (lf 936845490254889096) (lf 136355683172466) (lf 936845490254889096) (lf 936845490254889096)) (lf 1482805) (lf 1558296054712582170) (lf 3359067)) (node (lf 7969822190145161576596) (lf 68723570860077) (lf 108807751456828358694338600) (lf 10201563160)) (node (lf 352291) (lf 14564270279) (lf 133605831098546) (lf 1335420))) (node (node (node (lf 110512261243017) (lf 14362083414) (lf 110512261243017) (lf 110512261243017)) (lf 12685025453) (lf 16443416787) (lf 3326251)) (node (lf 12013723795) (lf 16443187381) (lf 68725718605853) (lf 3211625)) (node (lf 102814874558603) (lf 12886425774) (lf 1630362445917470762) (lf 136349911810076)) (node (lf 1482925) (lf 99740291233316286277107722) (lf 942183) (lf 11677958190))) (node (node (node (lf 7453250302387237781643) (lf 136354072559706) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1450033) (lf 119311441748167) (lf 3522875)) (node (lf 17044108140551) (lf 66524816023607) (lf 12986944727638820388896) (lf 3539313)) (node (lf 103914386137229) (lf 811075) (lf 110016382146554406048989228) (lf 16107044894)) (node (lf 1384489) (lf 14832738507) (lf 136905641238713) (lf 105565599039546)))) (node (node (node (node (lf 1138823) (lf 126456722931776) (lf 1138823) (lf 1138823)) (lf 32438747504683) (lf 62128917192777) (lf 3482023)) (node (node (lf 11879440521) (lf 1876092) (lf 11879440521) (lf 11879440521)) (lf 8855301943827497320616) (lf 136903762043081) (lf 3342667)) (node (lf 101715094462613) (lf 1414162721943142426) (lf 128108608643239) (lf 105563317338136)) (node (lf 35736342749209) (lf 117661167575174) (lf 1990771) (lf 1335392))) (node (node (node (lf 11208302727) (lf 14362001486) (lf 11208302727) (lf 11208302727)) (lf 8633859947400709554314) (lf 981902380739747986) (lf 3522847)) (node (lf 1812111379) (lf 4094107701) (lf 121510733373595) (lf 3539291)) (node (lf 17044376608787) (lf 68723839311901) (lf 136904835915977) (lf 10469425180)) (node (lf 1400995) (lf 15638077641) (lf 112434528969722038816768052) (lf 11677491246))) (node (node (node (lf 1812062219) (lf 128657222615126) (lf 1812062219) (lf 1812062219)) (lf 15906349229) (lf 14564368533) (lf 3457327)) (node (lf 14161436819) (lf 9002857885867424759956) (lf 121510733455517) (lf 3391851)) (node (lf 120409073868939) (lf 1441187618913452080) (lf 130307900334251) (lf 442398)) (node (lf 1368103) (lf 129207314768011) (lf 843831) (lf 639030))) (node (node (node (lf 11611119757) (lf 15435874400) (lf 11611119757) (lf 11611119757)) (lf 62126769446957) (lf 118761685926038) (lf 3440961)) (node (lf 30238650327059) (lf 66524816023577) (lf 1053968771944571042) (lf 3449251)) (node (lf 6936696433977169445004) (lf 1745097) (lf 132507057627309) (lf 11677319203)) (node (lf 3825606697) (lf 15906513101) (lf 136905574121656) (lf 119859250413626)))) (node (node (node (node (lf 1335435) (lf 136352327729216) (lf 1335435) (lf 1335435)) (lf 58827026554891) (lf 1728595) (lf 3424519)) (node (node (lf 14026907785) (lf 136354877866086) (lf 14026907785) (lf 14026907785)) (lf 32439284424723) (lf 136903761928345) (lf 3490127)) (node (lf 119307280507017) (lf 12550824091) (lf 1044962122311188646) (lf 119856968712216)) (node (lf 53330676293661) (lf 5973286983) (lf 7718199347) (lf 15704342563))) (node (node (node (lf 13355835527) (lf 1876046) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 5973385299) (lf 3260709)) (node (lf 3422773267) (lf 7852236853) (lf 120960977551514) (lf 3473761)) (node (lf 50031738724379) (lf 103916399599773) (lf 132506789159081) (lf 117658213859356)) (node (lf 434221) (lf 15638012041) (lf 136905641074869) (lf 11677728814))) (node (node (node (lf 11476770955) (lf 14362312790) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417126) (lf 9003002018649834406036) (lf 3473717)) (node (lf 86321931657363) (lf 3691405351) (lf 121510666272924) (lf 3309933)) (node (lf 981886983751221386) (lf 12953559225) (lf 129758144315562) (lf 639006)) (node (lf 56628003266567) (lf 1679437) (lf 8121131097) (lf 827446))) (node (node (node (lf 1171471) (lf 16643981408) (lf 1171471) (lf 1171471)) (lf 11879702697) (lf 1777753) (lf 3547567)) (node (lf 47832447049751) (lf 136901614280857) (lf 860261) (lf 3391869)) (node (lf 8117414155484147122316) (lf 1876181) (lf 1080994217999302828) (lf 12482723875)) (node (lf 11879653543) (lf 15906480269) (lf 1711436585663037532) (lf 126456320278586)))) (node (node (node (node (lf 1006706695) (lf 14630469699) (lf 1006706695) (lf 1006706695)) (lf 102815948431499) (lf 120410953392339) (lf 3522841)) (node (node (lf 792721504878035080) (lf 15704490090) (lf 792721504878035080) (lf 792721504878035080)) (lf 133602810945683) (lf 1794139) (lf 3293523)) (node (lf 119309428007061) (lf 35738222026805) (lf 62129454243913) (lf 128653061865496)) (node (lf 12953329821) (lf 5436416009) (lf 134156727894226) (lf 16241279011))) (node (node (node (lf 1188989886728839174) (lf 16241279054) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 11879686315) (lf 5973385237) (lf 3211559)) (node (lf 10403094675) (lf 12148170901) (lf 53332555817045) (lf 3162467)) (node (lf 50029859659787) (lf 851282596235411612) (lf 9150634525732254580904) (lf 126454307012636)) (node (lf 1482915) (lf 58829979639883) (lf 991347) (lf 128654538260526))) (node (node (node (lf 13624270987) (lf 126458467762266) (lf 13624270987) (lf 13624270987)) (lf 11879702699) (lf 5973401623) (lf 3359035)) (node (lf 954862087250813074) (lf 1515577) (lf 1585320401323098192) (lf 3441009)) (node (lf 121506840682651) (lf 869298094524989600) (lf 68726792478797) (lf 827422)) (node (lf 127005338427527) (lf 7315529805) (lf 8120901689) (lf 16107044918))) (node (node (node (lf 43432789794823) (lf 15705350250) (lf 43432789794823) (lf 43432789794823)) (lf 16174686383) (lf 53332287348761) (lf 3260741)) (node (lf 83573018345606) (lf 136901614182553) (lf 1908965) (lf 3539325)) (node (lf 1288047087694594070) (lf 56630151028807) (lf 1657386792527724592) (lf 548899)) (node (lf 12416589993) (lf 1504246261309063182) (lf 3162371) (lf 136351925076026))))) (node (node (node (node (node (lf 155655) (lf 119859653066816) (lf 155655) (lf 155655)) (lf 15637749897) (lf 53331750412361) (lf 3326211)) (node (node (lf 9597722761) (lf 16643981413) (lf 9597722761) (lf 9597722761)) (lf 132504104607913) (lf 103972048106303450790821912) (lf 3342663)) (node (lf 84628054252200188107210772) (lf 1414163272303001642) (lf 7047274535) (lf 95667712540696)) (node (lf 18144022470681) (lf 118210990497927) (lf 132506990543024) (lf 14630469667))) (node (node (node (lf 79187223900077411688054791) (lf 16241279043) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 129204361715851) (lf 120410953375891) (lf 3440927)) (node (node (lf 936845490254872712) (lf 16241361010) (lf 936845490254872712) (lf 936845490254872712)) (lf 3825639475) (lf 1558295504352788506) (lf 3391835)) (node (lf 7969822190145161576584) (lf 68723570860061) (lf 136905372803303) (lf 10469228572)) (node (lf 417827) (lf 15638012103) (lf 2007157) (lf 11677384750))) (node (node (node (lf 900812294652502150) (lf 14362124374) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686285) (lf 14295916693) (lf 3359023)) (node (lf 14161207443) (lf 12685058197) (lf 68725987057749) (lf 3309929)) (node (lf 120407060603019) (lf 1581121) (lf 1630362445917274154) (lf 10469998620)) (node (lf 1876141) (lf 129207314784459) (lf 942167) (lf 12482723894))) (node (node (node (lf 10537246859) (lf 14630748250) (lf 10537246859) (lf 10537246859)) (lf 35737416622125) (lf 119311441649815) (lf 3350935)) (node (lf 30238650343447) (lf 66524279136281) (lf 1859683) (lf 3309941)) (node (lf 121506572181645) (lf 696393) (lf 132507057873101) (lf 16241279006)) (node (lf 3288670247) (lf 15906480331) (lf 136905641107641) (lf 12482797626)))) (node (node (node (node (lf 1204359) (lf 128655746220096) (lf 1204359) (lf 1204359)) (lf 58827026571307) (lf 16174948557) (lf 3514795)) (node (node (lf 14027071631) (lf 128658296356966) (lf 14027071631) (lf 14027071631)) (lf 1466419) (lf 119311441666201) (lf 3359055)) (node (lf 119307280507029) (lf 12685107379) (lf 128108608413863) (lf 10201096216)) (node (lf 53328528793625) (lf 126457260597382) (lf 7852679267) (lf 1876131))) (node (node (node (lf 13355786375) (lf 14630469710) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 1089988771796639890) (lf 3178789)) (node (lf 1812127763) (lf 3825639445) (lf 120960977617098) (lf 3318163)) (node (lf 17044376608779) (lf 106115557187757) (lf 136904835915945) (lf 102265050841116)) (node (lf 1466531) (lf 14027399305) (lf 136905641320661) (lf 11677581358))) (node (node (node (lf 2885902347) (lf 131955757547606) (lf 2885902347) (lf 2885902347)) (lf 15906218125) (lf 16443482325) (lf 3506479)) (node (lf 7748434236364146507923) (lf 3825655859) (lf 121510733389981) (lf 3457387)) (node (lf 837755303000948874) (lf 1441187618913452064) (lf 130307900137643) (lf 12482723870)) (node (lf 30239724216359) (lf 128657491853515) (lf 712759) (lf 14362001462))) (node (node (node (lf 13758603405) (lf 15704342624) (lf 13758603405) (lf 13758603405)) (lf 62126769446953) (lf 972895731106496662) (lf 3473729)) (node (lf 47830836371475) (lf 94300641405253634983526424) (lf 1089997568963535010) (lf 3187075)) (node (lf 8117288054694580748428) (lf 1876169) (lf 1080994218402152652) (lf 11678277678)) (node (lf 3288670217) (lf 14027432077) (lf 136905573990584) (lf 12483035194)))) (node (node (node (node (lf 1335443) (lf 12885917760) (lf 1335443) (lf 1335443)) (lf 90067113590792198824411146) (lf 63228026216531) (lf 3326217)) (node (node (lf 14027202701) (lf 15436054630) (lf 14027202701) (lf 14027202701)) (lf 63225878470707) (lf 1117012018962530504) (lf 3539279)) (node (lf 119309428007063) (lf 12550758555) (lf 127558852591782) (lf 10201333784)) (node (lf 53330676293657) (lf 7047028807) (lf 134706483716307) (lf 15704809578))) (node (node (node (lf 11208417415) (lf 15435874382) (lf 11208417415) (lf 11208417415)) (lf 3288702989) (lf 7852433491) (lf 3309861)) (node (lf 5570256915) (lf 93091568025198314593337364) (lf 990912328639266970) (lf 3490145)) (node (lf 32437673615379) (lf 106115557138589) (lf 136904835670185) (lf 119857237147676)) (node (lf 10773348927599370633250) (lf 8560262142083443769480) (lf 1117027414004498644) (lf 11677769774))) (node (node (node (lf 13624254603) (lf 14630518874) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417102) (lf 1761367) (lf 3359031)) (node (lf 99516339626131) (lf 3691405335) (lf 121510263619740) (lf 3285391)) (node (lf 51131384569877) (lf 12953559217) (lf 129207784521898) (lf 14362001438)) (node (lf 88859811120682653817520134) (lf 5436448843) (lf 8121131065) (lf 1876022))) (node (node (node (lf 25840603750411) (lf 1015904) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849705) (lf 53332287348821) (lf 3178821)) (node (lf 84023517546404981246148614) (lf 106115288604825) (lf 893029) (lf 3416479)) (node (lf 8117414157133615890572) (lf 125358554317000) (lf 1974385) (lf 12483584058)) (node (lf 12416524455) (lf 8707854109071898132620) (lf 1711436585663037500) (lf 128655343566906)))) (node (node (node (node (lf 1543626759) (lf 786499) (lf 1543626759) (lf 1543626759)) (lf 129205167038635) (lf 133605092925651) (lf 3391773)) (node (node (lf 936836692953890952) (lf 133057014022256) (lf 936836692953890952) (lf 936836692953890952)) (lf 133603213598867) (lf 51133398278171) (lf 3342675)) (node (lf 119309428007049) (lf 35738222026781) (lf 62129454243881) (lf 131951596797976)) (node (lf 12953329817) (lf 7047159881) (lf 134156727894194) (lf 16241680498))) (node (node (node (lf 10268778631) (lf 16643981390) (lf 10268778631) (lf 10268778631)) (lf 12684992683) (lf 7852433429) (lf 3326247)) (node (lf 12013707411) (lf 16443154611) (lf 53332555817037) (lf 3309923)) (node (lf 50031738740763) (lf 1581243) (lf 9150666052578913616040) (lf 128653330300956)) (node (lf 1417385) (lf 58829979607051) (lf 991335) (lf 131953073193006))) (node (node (node (lf 11476885643) (lf 128657491050586) (lf 11476885643) (lf 11476885643)) (lf 97318524477583) (lf 5839151127) (lf 3391803)) (node (lf 954862087519248530) (lf 35737953558581) (lf 1585320401323098144) (lf 3457393)) (node (lf 86322065875085) (lf 581699) (lf 68726792478765) (lf 1875998)) (node (lf 783718705347707014) (lf 5436448781) (lf 66528306077785) (lf 16241279030))) (node (node (node (lf 43433863667727) (lf 16107044965) (lf 43433863667727) (lf 43433863667727)) (lf 12953460909) (lf 53332287332377) (lf 3293509)) (node (lf 117657878806662) (lf 864792845361676440) (lf 1941733) (lf 3383707)) (node (lf 1288047087694594062) (lf 56630687948871) (lf 1657386792259289136) (lf 639011)) (node (lf 11879653513) (lf 1504246261309030414) (lf 3187075) (lf 12483264570))))) (node (node (node (node (node (lf 548871) (lf 12885688384) (lf 548871) (lf 548871)) (lf 8560118009301034123400) (lf 62128917192783) (lf 3350935)) (node (node (lf 11879440525) (lf 16644874360) (lf 11879440525) (lf 11879440525)) (lf 16174686377) (lf 136903762043093) (lf 3162443)) (node (lf 84628054252200188107210760) (lf 1414163272303001626) (lf 6912794663) (lf 10200989720)) (node (lf 35736342749213) (lf 127007083520135) (lf 132506722107568) (lf 14631067738))) (node (node (node (lf 9597689991) (lf 16643981379) (lf 9597689991) (lf 9597689991)) (lf 129205167022219) (lf 133605092909203) (lf 3473695)) (node (node (lf 1204243) (lf 16644014200) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 121510733439179) (lf 3473755)) (node (lf 7969822190145161560200) (lf 68723839311925) (lf 132506789404873) (lf 10940022812)) (node (lf 811043) (lf 13490512009) (lf 68727597867123) (lf 102266258800686))) (node (node (node (lf 1138699) (lf 15369683030) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 14832836821) (lf 3408175)) (node (lf 12013756563) (lf 16443220149) (lf 68725987057741) (lf 3342697)) (node (lf 120409073885339) (lf 35738222010417) (lf 1630361895557480490) (lf 1335326)) (node (lf 1876149) (lf 120410282221707) (lf 942135) (lf 12885426230))) (node (node (node (lf 95118293049483) (lf 827488) (lf 95118293049483) (lf 95118293049483)) (lf 35737416622121) (lf 118211661586583) (lf 3375425)) (node (lf 47830836387863) (lf 35737953542169) (lf 106994141352965631956762658) (lf 3342709)) (node (lf 121508719730837) (lf 11953940565911115726914) (lf 132507057873069) (lf 16643981342)) (node (lf 3825541159) (lf 13758980237) (lf 136904835801273) (lf 12482887738)))) (node (node (node (node (lf 1335431) (lf 131954281152576) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 16174948553) (lf 3547567)) (node (node (lf 14027202703) (lf 131956831289446) (lf 14027202703) (lf 14027202703)) (lf 32439284441139) (lf 136903762043033) (lf 3408207)) (node (lf 101715631349911) (lf 12685107371) (lf 127558852821190) (lf 10201186328)) (node (lf 53330676293663) (lf 1646665) (lf 7852679251) (lf 15435874339))) (node (node (node (lf 10134610055) (lf 786510) (lf 10134610055) (lf 10134610055)) (lf 3288703019) (lf 1089990970819895442) (lf 3195173)) (node (lf 3422740499) (lf 7852204085) (lf 990912328639266970) (lf 3375457)) (node (lf 32437673631771) (lf 106115557187741) (lf 136905372803273) (lf 105563585773596)) (node (lf 1859747) (lf 15638143177) (lf 136905641320629) (lf 117659421818926))) (node (node (node (lf 5033385995) (lf 133055269191766) (lf 5033385995) (lf 5033385995)) (lf 8707709976289488486540) (lf 14832803989) (lf 3522863)) (node (lf 1220629) (lf 3825655847) (lf 121510666338508) (lf 3506539)) (node (lf 981886983818403986) (lf 1441187618913386528) (lf 129758144512202) (lf 12885426206)) (node (lf 56628003282983) (lf 119860459298954) (lf 2039929) (lf 14630469686))) (node (node (node (lf 112711552966797) (lf 16107044960) (lf 112711552966797) (lf 112711552966797)) (lf 11879702701) (lf 118761685827734) (lf 3506497)) (node (lf 30238650327047) (lf 106115288703129) (lf 1089999767986790562) (lf 3219847)) (node (lf 8117414157133615939732) (lf 1745101) (lf 1080994218402152620) (lf 442403)) (node (lf 7046832169) (lf 15906611405) (lf 1121530463204868280) (lf 12483076154)))) (node (node (node (node (lf 89070240874630) (lf 639043) (lf 89070240874630) (lf 89070240874630)) (lf 90068884478223274941366282) (lf 63228026183699) (lf 3211543)) (node (node (lf 14027202697) (lf 131957099724906) (lf 14027202697) (lf 14027202697)) (lf 92487031301390908245950482) (lf 977398781112287384) (lf 3162451)) (node (lf 101715094446217) (lf 846779546229620890) (lf 127008761233574) (lf 15369175064)) (node (lf 10805813401) (lf 5973352521) (lf 134706483716275) (lf 16107044899))) (node (node (node (lf 13355901063) (lf 15704342606) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 6241853525) (lf 3326245)) (node (lf 5570453523) (lf 12416622771) (lf 120410617757850) (lf 3514795)) (node (lf 50029859659795) (lf 106115557073053) (lf 9150666052579048063176) (lf 10469769244)) (node (lf 1384611) (lf 1663051) (lf 1103514964915290292) (lf 15369355310))) (node (node (node (lf 10403045515) (lf 14630559834) (lf 10403045515) (lf 10403045515)) (lf 1360113478899384334) (lf 5973401683) (lf 3424567)) (node (lf 99516339658901) (lf 3691307031) (lf 53332555735073) (lf 3375473)) (node (lf 85837127663781805736280084) (lf 12953526449) (lf 1941613) (lf 14630469662)) (node (lf 127005338443943) (lf 6241755211) (lf 8121032793) (lf 15435874358))) (node (node (node (lf 43432789794827) (lf 15435874405) (lf 43432789794827) (lf 43432789794827)) (lf 12953460911) (lf 53332287348809) (lf 3195205)) (node (lf 118207768879251) (lf 136902151184553) (lf 958565) (lf 3473789)) (node (lf 18144022454287) (lf 1630279) (lf 1657386792527921232) (lf 12885426211)) (node (lf 11342766217) (lf 44535523139599) (lf 1711436585662906428) (lf 131953878499386)))) (node (node (node (node (lf 4764852231) (lf 15435874371) (lf 4764852231) (lf 4764852231)) (lf 129204227498123) (lf 118211795902611) (lf 3490077)) (node (node (lf 936845489046913160) (lf 136355548954736) (lf 936845489046913160) (lf 936845489046913160)) (lf 837768498751226002) (lf 1558296054712647754) (lf 3359063)) (node (lf 6789122479188201341064) (lf 68723839311931) (lf 66528037642313) (lf 133051108442136)) (node (lf 105563922071704) (lf 5973286921) (lf 134156727763122) (lf 16643981347))) (node (node (node (lf 11342651529) (lf 1015886) (lf 11342651529) (lf 11342651529)) (lf 11611234445) (lf 14564368595) (lf 3244331)) (node (lf 14161191059) (lf 12685090997) (lf 68725987057755) (lf 3342691)) (node (lf 102814874558611) (lf 1581231) (lf 1925227) (lf 131951865233436)) (node (lf 1482921) (lf 99739700883462732043010058) (lf 991319) (lf 133052584837166))) (node (node (node (lf 13624369291) (lf 131956025983066) (lf 13624369291) (lf 13624369291)) (lf 11745452199) (lf 5839052823) (lf 3473723)) (node (lf 1237015) (lf 35737953558569) (lf 1585320401323032608) (lf 3482023)) (node (lf 103914386186389) (lf 614467) (lf 68727060930637) (lf 15435874334)) (node (lf 1035920284480454790) (lf 7315628109) (lf 66527500640313) (lf 16643981366))) (node (node (node (lf 11745222795) (lf 16108003440) (lf 11745222795) (lf 11745222795)) (lf 132504104607917) (lf 66526963769417) (lf 3342661)) (node (lf 1253401) (lf 1531963) (lf 2007269) (lf 85772107743256)) (node (lf 1288047087694561294) (lf 47834057990151) (lf 132506990739664) (lf 1335374)) (node (lf 15637815465) (lf 1504245711217672206) (lf 3195139) (lf 12885450816))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12885729344) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 62128917192781) (lf 3449251)) (node (node (lf 14026924173) (lf 1015909) (lf 14026924173) (lf 14026924173)) (lf 16174817457) (lf 119311441764505) (lf 3244363)) (node (lf 84122774184073) (lf 1414163272302936090) (lf 128108608643271) (lf 102264782405656)) (node (lf 53328528793629) (lf 127008023044231) (lf 1085497268139327664) (lf 786467))) (node (node (node (lf 10134560903) (lf 1015875) (lf 10134560903) (lf 10134560903)) (lf 6862972516324592599178) (lf 133605361344659) (lf 3490079)) (node (lf 1543675923) (lf 7852171315) (lf 121510733439131) (lf 3490139)) (node (lf 1269787) (lf 68723839311917) (lf 132506789404841) (lf 95667980976156)) (node (lf 1368227) (lf 14564335817) (lf 68727597867061) (lf 105564793733166))) (node (node (node (lf 1006739467) (lf 126458199326806) (lf 1006739467) (lf 1006739467)) (lf 12684992653) (lf 16443449557) (lf 3440943)) (node (lf 14161240211) (lf 16443154581) (lf 68725987057693) (lf 3359083)) (node (lf 120409073868947) (lf 35738221944865) (lf 130307900334283) (lf 11677319198)) (node (lf 1026919682631073954) (lf 129206375243915) (lf 843863) (lf 548918))) (node (node (node (lf 112710479093899) (lf 1876064) (lf 112710479093899) (lf 112710479093899)) (lf 62126769446959) (lf 118761685926086) (lf 3408193)) (node (lf 47832447000599) (lf 35737953443865) (lf 133606435250403) (lf 3252619)) (node (lf 121508719730829) (lf 1679561) (lf 130307900154029) (lf 1015838)) (node (lf 7046766631) (lf 14832771277) (lf 136905574121688) (lf 117660227125306)))) (node (node (node (node (lf 1204363) (lf 133053792796736) (lf 1204363) (lf 1204363)) (lf 58827831894059) (lf 131955422757064) (lf 3383707)) (node (node (lf 11879424137) (lf 133056342933606) (lf 11879424137) (lf 11879424137)) (lf 63225878454323) (lf 136903762026649) (lf 3457359)) (node (lf 101715094462601) (lf 12550824107) (lf 127558852821158) (lf 117657945423896)) (node (lf 53328528777241) (lf 5436416071) (lf 7852679219) (lf 15436374118))) (node (node (node (lf 11208351879) (lf 827470) (lf 11208351879) (lf 11208351879)) (lf 4094009387) (lf 1744981) (lf 3227941)) (node (lf 5570224147) (lf 4094074901) (lf 120960977617050) (lf 3408225)) (node (lf 50029859676187) (lf 103916399665309) (lf 136905372803241) (lf 10469621788)) (node (lf 368681) (lf 14564270217) (lf 134706483601589) (lf 119858445107246))) (node (node (node (lf 10403029131) (lf 136353804124246) (lf 10403029131) (lf 10403029131)) (lf 1433647) (lf 16443416725) (lf 3162419)) (node (lf 29138736029715) (lf 3825655831) (lf 121510666338460) (lf 3539307)) (node (lf 981886983818403978) (lf 1441187618644951072) (lf 129758144512170) (lf 548894)) (node (lf 30239724199943) (lf 128656552321162) (lf 8121131113) (lf 786486))) (node (node (node (lf 918828892453707914) (lf 16241279072) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030849709) (lf 118211594469526) (lf 3522881)) (node (lf 47830836371463) (lf 136902151184565) (lf 827491) (lf 3375485)) (node (lf 8117414157133615939724) (lf 1876173) (lf 1067481769849749676) (lf 1335350)) (node (lf 7046897705) (lf 14832738445) (lf 136904768684216) (lf 15369453626)))) (node (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 102158438002440724053245970) (lf 3424537)) (node (node (lf 14027202721) (lf 136355146301546) (lf 14027202721) (lf 14027202721)) (lf 133603213615283) (lf 1117012018828214424) (lf 3277139)) (node (lf 119307280490633) (lf 1548349) (lf 1908841) (lf 126454038577176)) (node (lf 106113677893785) (lf 7047094345) (lf 133605898215603) (lf 16107462768))) (node (node (node (lf 13356032135) (lf 16107044942) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 7852466261) (lf 3162407)) (node (lf 10134659219) (lf 12685058227) (lf 1810525) (lf 3539297)) (node (lf 32437673615371) (lf 864795044787683500) (lf 8855486620552901755048) (lf 15369207836)) (node (lf 1417379) (lf 58829174317131) (lf 1117027413064843444) (lf 126455514972206))) (node (node (node (lf 11476787339) (lf 15369715802) (lf 11476787339) (lf 11476787339)) (lf 1360112928808026126) (lf 5973401671) (lf 3211577)) (node (lf 117108525703317) (lf 11437233557518980268054) (lf 53332287299617) (lf 3408241)) (node (lf 85837127663781805736280076) (lf 12953460897) (lf 68727060930667) (lf 786462)) (node (lf 127004935774343) (lf 7315497035) (lf 8121032761) (lf 15704342582))) (node (node (node (lf 25840603750407) (lf 15436914790) (lf 25840603750407) (lf 25840603750407)) (lf 132504104607919) (lf 66526963769431) (lf 3227973)) (node (lf 118207768879239) (lf 136902151184537) (lf 1876195) (lf 3506557)) (node (lf 17044242358287) (lf 47834058006599) (lf 1657386792527921200) (lf 12886237248)) (node (lf 15637749927) (lf 1504246261309063238) (lf 1711436585126035516) (lf 133053390143546)))) (node (node (node (node (lf 2617434119) (lf 15704342595) (lf 2617434119) (lf 2617434119)) (lf 102816082649227) (lf 133605361361107) (lf 3359007)) (node (node (lf 936845490254889100) (lf 16107143280) (lf 936845490254889100) (lf 936845490254889100)) (lf 1089973376418857106) (lf 1558296054712647706) (lf 3211609)) (node (lf 7969714099905612644488) (lf 68723570860085) (lf 66528037642281) (lf 136349643374616)) (node (lf 319523) (lf 14027399367) (lf 1099011914909499570) (lf 16644333688))) (node (node (node (lf 13490135177) (lf 119861129461846) (lf 13490135177) (lf 13490135177)) (lf 15906218155) (lf 14832804051) (lf 3309867)) (node (lf 10403111059) (lf 12416622741) (lf 53332555816989) (lf 3178857)) (node (lf 120407060603027) (lf 1532079) (lf 1630362445917470794) (lf 133051376877596)) (node (lf 1876137) (lf 99740291179273090748661770) (lf 991287) (lf 136351119769646))) (node (node (node (lf 13624500363) (lf 133055537627226) (lf 13624500363) (lf 13624500363)) (lf 792729753094504590) (lf 12617969311018801217558) (lf 3506491)) (node (lf 17044108140563) (lf 35737953558553) (lf 1585320401054597152) (lf 3506545)) (node (lf 121508719763613) (lf 680003) (lf 68727060930605) (lf 15704342558)) (node (lf 1035923583015338118) (lf 14027432139) (lf 136905641238745) (lf 1015862))) (node (node (node (lf 11745222791) (lf 16241279077) (lf 11745222791) (lf 11745222791)) (lf 16174686381) (lf 53332287234073) (lf 3162439)) (node (lf 48932092846103) (lf 33539064487963) (lf 1892455) (lf 10200793112)) (node (lf 1288046537603203086) (lf 98531217821732469624815622) (lf 132506990739632) (lf 14362001443)) (node (lf 12416524425) (lf 1712209) (lf 3260675) (lf 12885540928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdca453c40507ed 0x1bec30f48a9874e 0x5e4455c6650c3f 0x22be37d8664915b) (w 0x19ba458c13b02f1 0x182c336466f8c1a 0x1faa459c627069e 0x139c28648b58276)) (q (w 0x22e62458372916f 0x137a45dc6fb0c85 0x187c35648bd831a 0x1962460c17d117f) (w 0x22bc32146598df6 0x23160fb853a9187 0x1b52463c3df1151 0xfcc1b948c98df6))) (q (q (w 0x233630686289197 0x1b52467c5930a99 0x99c1a748d19176 0x192436e862491a7) (w 0x235e07b846c91ab 0x63446cc13b02f5 0x1efc2de87ac91b7 0x16f42e587dc91bb)) (q (w 0x213c2df87ca91bf 0x16fc3ea48e191be 0x172444848e38b76 0x94a448c8e30fba) (w 0x17742bd48e3841e 0x1ab436a834f09be 0xa6c00a45dd8cca 0x1bac32748e58356)))) (q (q (q (w 0xa560d982950c56 0x16da327c31d0691 0xa402148e78582 0xe7c1d3846c91d3) (w 0x62c071817c91d7 0x23be15a829c91db 0xc0c478c6590cc9 0x23ce0c6831d0696)) (q (w 0x5f247ac48d0bdd 0x1aba455c34d1156 0x137447bc6f10de6 0x23ee19e874691f3) (w 0x1bba47ec7810029 0x1ad435948ff8c1e 0x1374481c66d1203 0x1a3e36e868e920b))) (q (q (w 0x192c348c6b50d21 0x1952484c3fb120f 0x22fc26e46078c0e 0x1bc437986668cab) (w 0x4fc0a180149217 0x243e37d86a0921b 0x182c32f49118d5a 0x2456379865a9227)) (q (w 0x244c35349178c42 0x1dcc48687e89227 0x1e163c28014921b 0x24340a2813d0282) (w 0x246648786ee921b 0x5248dc7a10029 0x1e2400a47778eee 0x1dce3b980148f13))))) (q (q (q (q (w 0x18d41b286050cf9 0x22e624388b8923b 0x192248fc42108cd 0x19ac12a86498c12) (w 0x183c32182549243 0x53c007814c8c87 0xdcc3c58014829b 0x194e37d8652829f)) (q (w 0x1a723c5c28b0609 0x1834370469d8df6 0x16fc3e449238af6 0x2fc07d49259076) (w 0x24a62e587c4924f 0x172c3a9492b9002 0x1dbc00a492d8e92 0x24be306864c8edf))) (q (q (w 0x20043e582e1109d 0x24c62e587de909f 0x1bc234ec69d0d59 0x182c31349338de6) (w 0x24d624685ea8c4f 0x1f3c40282e110e1 0x21042de8870926f 0x21143c081c69273)) (q (w 0x24ee33983648f03 0x1e8644487a1038d 0x1d2449ec5bf0ec9 0x6cc3028634927f) (w 0xd94155867d0c0b 0x18d606184ae8557 0x250627b84fd0b35 0xd324a1c8bb0d59)))) (q (q (q (w 0x8842a849459206 0x20442dc880e8443 0x1f142df8810928f 0x1f3c2df88709293) (w 0x182c35984dd1297 0x23fe47f868a8c17 0xd324a6c4e70a9d 0x1bec34549219242)) (q (w 0xfec4a8c6ad129f 0x255637986a292a7 0xfec4abc68f0c49 0x212c291884692b3) (w 0x11340b280da92b7 0x25640be40db8586 0xc7418d874292b3 0x1cfc18d87f692bb))) (q (q (w 0x22ce459817c92bf 0x524b0c76b0029 0x13f42cc477d8efa 0x23540be496389ee) (w 0x1074234496584aa 0x4b439c441d890e 0x16124b3c7f10eba 0x1b6a4b4c3a7075a)) (q (w 0x11dc3df496b8c12 0x130442944778f5a 0x15c24b6c73510e6 0x1b1a4b7c4fb07d2) (w 0x83c18346fb8df6 0x15c04c49718646 0x2324363497380a2 0x25de2aa857e92eb)))))) (q (q (q (q (q (w 0xd2a363c8af0d8d 0x1bec37749799216 0x25f627d856e92f7 0x25fe1a588f10609) (w 0x18ac4c0c6eb0bf1 0x8444c1c1b3000e 0x83c12b49858416 0x94c461834c930f)) (q (w 0x17ec2fc80069187 0x17ee24084e08bf3 0x19124c4c9330dad 0x196e32d898b8de6) (w 0x263616f82e10e3d 0x263e3fc820f0f7d 0x13aa306c60d0cc1 0x1bba275c1ad09ee))) (q (q (w 0x1742a946618cb2 0x15542f9499180b6 0x15c02c85529327 0x1a2e464868a932b) (w 0x182636d86090cd5 0x197436dc6dd0d95 0xa4e14983049193 0xc1a4cbc20f0a85)) (q (w 0x1b22464c5431192 0x234412949998de6 0x1b264c586c891a3 0x1a5633986eb0d29) (w 0xef433986eb0d09 0x155c2fb468586ca 0xb8e17188109317 0x15e24cdc4210969)))) (q (q (q (w 0xc8c396499d8aae 0xcc01b846e933f 0x268e22283729343 0x26961f388eb08d2) (w 0x15f42c181fd0a71 0x269e21f83728a73 0x179c2f782c10b69 0x145c2d185e69353)) (q (w 0x17ac10085369357 0x248c32649ad8bce 0x1c0638080148c9b 0x183e30786ef0bed) (w 0xd9400389810ce5 0xa3414889829247 0x26be16285b69303 0x26c6032833502d1))) (q (q (w 0x26a20dac1b50029 0x6ca4d9c5e709fa 0x13dc274491d923a 0x26d61d0838889d3) (w 0x13424a2c94509b5 0x1b7a267c4cf06da 0x108423444d18d6a 0x235e45c88d6936f)) (q (w 0x12bc4dcc44b0b31 0x8042f549bb883e 0xe8423449bd8bce 0xfbc04e49bf88de) (w 0x22fc26d49c187ce 0x12d41f084ae9387 0x271e3798620938b 0xf3a4e4c917060d))))) (q (q (q (q (w 0x272e25784ab00ba 0x15ba4e6c3290695 0x183c350456f87da 0x118c228460f893a) (w 0xa0c2bf49cf88ca 0xfe44a884d893a3 0x155c29f49d3880a 0xac1d2804293ab)) (q (w 0x2766291858493af 0x1a8a4edc45909b5 0x128445886a3938e 0x4bc25049c78276) (w 0x9142b749dd8772 0x1a922b7c5850afa 0x1274365c6cb0dba 0xdca36ec3b90a8a))) (q (q (w 0x277e4b4857f0ad2 0x5ec4f0c8bf09bd 0x2796096817893c7 0x28c04f80250085) (w 0x279e25e84a0804b 0x127c4f4c91109b5 0x134626886b293d7 0x27b628f826b0aed)) (q (w 0x16642d082bb0b6d 0x27c64a883f693df 0x27840bc49f389be 0x27de202857493eb) (w 0x1e8a4fcc18b0e8d 0x18c03049fb8b92 0x27fe20184de93fb 0x1eb2500c4050f75)))) (q (q (q (w 0x1c0a501c7b70b8e 0x1abc26d4a058316 0x11ae1c5846a940f 0xd92504c5bf0f45) (w 0xec08e467d8cfa 0x283648585f69417 0x89a507c22511c9 0x119a508c29d001e)) (q (w 0x22fc0bc4a138716 0x1d1c09d89e6942b 0x1adc33789cc942f 0x119c01a84689433) (w 0x28764fd87b69437 0xc1250cca1909b5 0x134426c4a1f8646 0x1a2c2ba4a218aea))) (q (q (w 0x289620288a71447 0x16ac504ca090f7d 0x289e50e84e70b32 0x27a509ca1b1425) (w 0x28a6038818104c2 0x136a515c4050af1 0x283c5084a2d88e2 0x14ac286850f006e)) (q (w 0x154c15d81c70b6e 0x287427385990b42 0x289c1b983e30ace 0x1372508c7b50ed6) (w 0x63424f8a279222 0x1bac3394a2f8276 0x17b2339c3650d72 0x8942d1859b11de))))))) (q (q (q (q (q (q (w 0x118437b80150be2 0x1acc28686b5070e 0x101451084d90a2e 0x154c3e084bd0f56) (w 0x10841b987af07c6 0x1ed43b5841b084a 0x28742738a110aaa 0x28c62e587a28d73)) (q (w 0x1eec35c8a338f5a 0x143c0f985ee8d73 0xc3c4774a358a56 0x71c2d6859b0bd6) (w 0x154c3da876b146a 0x10941b983e30ace 0x28443da87ad0836 0x28c42388a1d09ce))) (q (q (w 0x89c2a946b98d72 0x1ae635c87b09463 0xd9251bc1810145 0x173c2f846778cee) (w 0x136435986b50dee 0x1efc3d584051442 0x4822e7c7c1097a 0x1abc23284dd0302)) (q (w 0x1bc429d86f30a1a 0x16dc16385f1037a 0x17c2359c5a311ce 0x76a378c5751312) (w 0x14ec286850f070e 0x1dac187829c9473 0x1acc2cd8a39037a 0x109438187ab080a)))) (q (q (q (w 0x173c23884770902 0xf8c2a987c1097a 0x15543da876b06e6 0x1eec50e84e71422) (w 0xe2223bc6b90f7e 0x14342e7c50f006e 0x1efe35684d88d67 0x284423b841b11b9)) (q (w 0x231428a44778d72 0x108446e48c58a1a 0x1ae450884770f5e 0x148c2f344778f62) (w 0x28c61e68a308d73 0x241c481db0a29 0x149c0e382971462 0x11042cd84e70d66))) (q (q (w 0x158c1b9841f0836 0x1ed43b584770aca 0x11de50e84e71422 0x3d4502ca050e8d) (w 0xc22508c76b002a 0x28e63d28a318276 0x128251dc1870e8d 0x19ec1b24a3d8276)) (q (w 0x28fe1e184aa8cf7 0x19c406e862902f9 0x1a5634a83648c53 0x12d24a9c95309bd) (w 0x22bc3504a418292 0xc3c51c46a18696 0x22be3a3828b040e 0xf32228c0d708a1))))) (q (q (q (q (w 0x28e62a7854d00be 0x11a450d80c10029 0x16ac02f876b11ba 0x1dae2d08599088e) (w 0x197c35a86a7142d 0x1a9e18788af0f4a 0x139c2a6876b1299 0x1f023b5ca1d08ee)) (q (w 0xf0c3d785a10d4e 0x1ed43d8876b06e6 0x2534273854d076a 0x15f2353c477143a) (w 0xdd41fd476b8a46 0x22be16f834e8f4b 0x13a246ec1f511d1 0x69c0ed44e9835a))) (q (q (w 0x77e0d381de83b7 0x16d22d9c4fd0b65 0x6b427645b589fa 0x89e0d4822689db) (w 0x772114c1a90451 0x6ac14f41dd834e 0xa760d5829c853f 0x16da473c4fd11cd)) (q (w 0x13e429a45b789fa 0x14de27c85368a6b 0x15c229dc4f90a75 0x13ec2b5457189f6) (w 0x15b627d856c8ad7 0x26ba474c1ab11dd 0x68410a48ef8896 0xdfe1ad837e842b)))) (q (q (q (w 0xefa1e0c35d0781 0xd741de43bf86ba 0x14862788520877b 0x15822d4c4f50b51) (w 0xd7c20b456189e6 0x84e0d08212882f 0x13920e9c19f03a5 0x3d420e44e5834a)) (q (w 0xa560d18294883b 0x1a4c2c1a11309 0x180c00346018c02 0x17f62fe80068c07) (w 0x8a003c5ff000d 0x18ac0d940238c22 0x184631681b28bff 0x6ca315c62f0365))) (q (q (w 0x18cc0d9462d8c62 0xace32882b28367 0xd92317c67506c9 0x1bcc30d43658cf2) (w 0x185e37486168c37 0x1872011c6e90045 0x19c430c461d8d6a 0x18c6375867e8c33)) (q (w 0x17f2319c6eb0c6d 0x1bb430845fd8dda 0x18be376862e8c23 0x19da315c6e70c55) (w 0x1b4c00346378dce 0x18b6369862c800f 0x1a621b2c6d306c9 0x1aac30046518d56)))))) (q (q (q (q (q (w 0x19c6355867a8c03 0x18ea309c6630c25 0x198c320463b8cc6 0x180e33186028c83) (w 0x520d3c1a70029 0x6b400a41b98372 0x6a60d48014835b 0x520d5c1ab0029)) (q (w 0x1d1400a41b7836e 0x19d63c780148cc7 0x5233bc79b0029 0x1c9400a46798f2e) (w 0x19fe3cf80148cf7 0x71a00ac7930029 0x440e3400d801a 0x4e00981c68023))) (q (q (w 0x71e277836109c9 0x23ba272c4f709d9 0x255434644ed89fa 0x1aae0988a1e8d33) (w 0x6aa35ac6610be5 0x160a369c011001a 0xc042a146e787da 0x1ba630485788603)) (q (w 0x26e2375c6a302f5 0x11042d046ed887e 0x255c0bd46f38b36 0x1614122897c8e4b) (w 0xc9c30247458afa 0x17dc48c84a08f1f 0x4c619184c10262 0x248a260c5ab0d71)))) (q (q (q (w 0xd321bbc37d06ee 0x15e21bec31d0c12 0x28341a6479392d6 0x1e6e06484288f2f) (w 0x2582374c6e90699 0x1e7e0088013001a 0x15ba477c4110b39 0x9843cb49af8a46)) (q (w 0x148c2be85850aaa 0x26e61c3846e8f2f 0xfda506c9330be9 0x19bc1a54a1786ea) (w 0x17c447f83f6943f 0x183a47fc5570772 0x127a307c5570772 0x1a3c1fe4a438d46))) (q (q (w 0x285e50b8466948b 0x154c523c23f0ae1 0x292e06e846c9493 0x15862b086710da1) (w 0x1744b046d1846e 0x286c25584af017e 0x157448e496188d2 0x24cc2f94a4d8abe)) (q (w 0x29462ab8574949f 0x12c2355c60d0d55 0x29561da8a53824e 0x1aca52bc3b50955) (w 0x168c2f54a598a46 0x1bc252ec2d914b7 0x18242bd4a5f8b46 0x2e406c4a61869e))))) (q (q (q (q (w 0x11ba531c17302de 0xc42374a6586ea 0x1e7e3da879e94cf 0xdfa34ac695082d) (w 0x240426c4a69803a 0x29b60ba874694d7 0x10442a683b50939 0xd2a537c6a709ce)) (q (w 0x24cc2f84a718326 0xdd4208846694e7 0x29de453849d14eb 0x11b423380c30859) (w 0xe04292850c94f3 0x29f6208849e94f7 0x29ea53fc3810a19 0x2cc20b4a8189ce))) (q (q (w 0x160c1d4857e9507 0x105c32886ba950b 0x127429f80b3038e 0x1bbc48786fb13ce) (w 0xd3c3d346518be2 0x1272543c261050e 0xfda541c9e71506 0x160a534c3f914d2)) (q (w 0x29a41ff84d7150e 0x1aa4352866f0d1e 0xd9434086971506 0x1ecc32885590c5e) (w 0x16121b2c3b90f52 0x139c4f744d7850e 0x105c1b18a688f67 0x1c2fe86970d02)))) (q (q (q (w 0x1274024801d0166 0x243c1fb83f90942 0x1e26c86ad129e 0x1a9a1b1c4e70a99) (w 0x2a0e3da8373083e 0x2a1e2b183c30a99 0x26a544c3330021 0x3dc5024a8b87ca)) (q (w 0x41bf4a059422 0x258621089608003 0x1b12508c28706b1 0x28ec3934a8d8c0a) (w 0x28ee1e18a828e4f 0x17d4541c8f709b5 0x2a4648184da951f 0xeb42334a938696))) (q (q (w 0x2a563538381116e 0x15c254bc1431335 0x154c23b823f06ce 0x166a54cc4e706c6) (w 0xe8c2874a9b8b46 0xb142db4a9d8a2a 0xd8c1f08a38953f 0xe1c2364aa189ce)) (q (w 0x2a9632a81789547 0x2a9e1e6800f0851 0x29e2554c55d0ae9 0x1d12555c3690702) (w 0x2a6a556c3670a4a 0x290c0bc4a9b89c6 0x1b9630286e49487 0x25da557c3691351)))))))) (q (q (q (q (q (q (q (w 0x13241b9497784c2 0xfb45234ab18996 0x17a2523c54d0aa6 0x17d416c8ab38b46) (w 0x1abc33789330696 0x1e5c1ff84dd0d6e 0x18ac31e82148f2f 0x18f629187968c57)) (q (w 0x13743cbc8f70bed 0x76a55ac4c70646 0x2ade287850d006e 0xffc20289af0f75) (w 0xb641a74ab98f6a 0x2af651a8ab69577 0xdca55fc52d06e5 0x1e8a560c489090a))) (q (q (w 0x29fa561c7bd0b8a 0xe843594a7f8a52 0x19bc55d4ac58a1a 0x124424783729577) (w 0x1ae422589a8958f 0xf9c4544ac98a46 0x14b44d448a9888a 0x29741a54acb86d2)) (q (w 0x285a566c31d0bea 0x17ba50bc3b5094a 0x148c55e4acf85ee 0x2b4e18e834a95a3) (w 0x12ba56ac6c30a41 0xc741a64ad7827e 0x118452b89f295b3 0x26a252bc47106ea)))) (q (q (q (w 0x143256dc3690752 0x26ac2ba4add8a2e 0x24cc358896b0be2 0xb142da49ab8d5e) (w 0xdf61be857a95bf 0x155c570c9ab09b9 0x2b9618e894495c7 0x1362573c9110941)) (q (w 0x1eec4aa84050d5e 0x287423b852314de 0x2ba61d68471097a 0x1eb42e383630f6d) (w 0x2ba43d784210786 0x1a9c23b843d06e6 0x1a9a574c7b5075a 0x139c1d08ac508c2))) (q (q (w 0x28245748a1d116e 0x28a426e4ae99586 0x25ac35783f90af6 0x25541f283df0d1e) (w 0x10141da8a390d4a 0x1eec54c847714de 0x126427385230a52 0x11de28b87c1097a)) (q (w 0x1a9e35383a308cd 0x282456184771439 0x25e64bc85f488ef 0x1edc514c4e71579) (w 0x11dc3d185c914df 0x1f045748ac31412 0x1a9e21086a688ef 0x148c2948a3b1531))))) (q (q (q (q (w 0x1a9c3d685c70f6e 0x108454a8a1c8d4f 0x2a5621385a09477 0x28ec3d685c714dd) (w 0x2ba423b87af0d4e 0x2b0c3d88a090f82 0x1c2918a0088ef 0x1a9e3b487a90f6e)) (q (w 0x280620285571441 0x162422989fb0d4d 0x11c425e83b91586 0x280a353ca090f72) (w 0x28043dd86a70a46 0x11c43dc8a090a2e 0x2aec2f446a7897a 0x1e7c26d85ad0d6e))) (q (q (w 0x98413f82850326 0x1eec26b85850f4e 0x1ea400383ff080a 0x282456185890ed2) (w 0x123438189fb1407 0x11c425e84531412 0xc743504a218772 0x15a413f85868d43)) (q (w 0x1a9c51087b89477 0x288618e863c8d4f 0x28ca537c3a71559 0x1ec423b87c10d4e) (w 0xfe453684a08d4f 0x137436a894f121e 0x10142ab89ab0aea 0x2872536c4bd0772)))) (q (q (q (w 0x282453687bb0a46 0x127254cc5170f72 0x19444878aad8862 0x17c428084d90dde) (w 0x155c53688ff1356 0x114c25e83b9080a 0xbe42b4879e91ff 0xffc38187450afa)) (q (w 0x1da43d480071406 0xee456185891412 0x1e3e084bd0f72 0x11ec328855506c9) (w 0xee4561858908fe 0x25dc29f4365897a 0x1ab433786fb069e 0x28ec3a246518d6e))) (q (q (w 0x63432884dd07fe 0x1e7c3d384e30e8e 0x1c0c17c82f7156e 0xee43db800706ca) (w 0xb642d68453097a 0x168c47f87bb0bde 0x1ee43e08a990bce 0x27ec5048ac30b12)) (q (w 0x253c4878a76800f 0x28ca328c6ad06cb 0xc5c50f4007800e 0x1ec435380068ed3) (w 0xc4414e400788ee 0x17a42ce82b5018a 0x1e9e07181788d4f 0x136c35b88cd0e8e)))))) (q (q (q (q (q (w 0x12aa3dbc9f90f46 0x1e7a47fc3ed07c6 0xffc2c382851476 0x1c0c23887b68f3f) (w 0x2b044e28127091a 0x2b0c21087b51412 0x1ec400387af1466 0x37420289f48f6f)) (q (w 0x141c291846f0f76 0x11c42ef859909d2 0x25de24687030316 0x27d44fcc0dd08dd) (w 0x12bc093847114ae 0x1a9c2d6879e93f7 0x25dc4fd84050f76 0x1c0c09387470316))) (q (q (w 0x2b0424684af11fe 0x71a353c7b50842 0x50c0b546738ce6 0x1e7e48086cc8e07) (w 0x282456186a71465 0x1c3d784770f62 0x297a353c7b7096e 0x141c3dd85990aae)) (q (w 0xe8c5098ab90a46 0x12dc3e087b90a2e 0x50c39347b788ce 0x1bbc4a78a171336) (w 0x168c26e85f1140a 0x258425b85e71356 0x155c202842108d2 0xf9c1b947278f82)))) (q (q (q (w 0x28741c089af12ef 0x1c9c3dd85e70b56 0x258421084670f6e 0x2b0c51987b90f6a) (w 0x1c3d786a71412 0x2942003c7b108ee 0xa5c2ce4477880a 0x1a404c46a78b5a)) (q (w 0x16643cd859a8e4f 0x1ec62738a7e8f37 0xdca3dac00901f1 0x8fc11347b78ac6) (w 0x1eee2d885ea8f73 0x5fa4b0cab10961 0x9ac30249fb8276 0x3c40be4a0384d2))) (q (q (w 0x28261518294940b 0x1b8e33886e30b51 0x16a250bc3e11345 0x10dc37145a98dca) (w 0x16ac2cc42b18562 0x17c250ec41b0dcb 0x15f2158c5f70562 0x270c46c4a1f87c6)) (q (w 0x28a62918a289467 0x124a51dc1f90b09 0xadc14e4a51875a 0x287e50f874494af) (w 0x4ec25086a302fd 0x29b61f089a694bf 0x15d453bc4d109bd 0x2ae62138ad69533))))) (q (q (q (q (w 0x17ba55dc43d0859 0x76a561c52b05f2 0x13442bd4ad783e2 0x244e489830695d3) (w 0x271a003c0070f55 0xfb42be4aeb81c6 0xbd42f74aed86e6 0x2bc622385b495df)) (q (w 0x139c4624af38bd2 0x16dc0e08570918b 0xcc06181a695eb 0x2be626387de95ef) (w 0x2b9257dc4bd0fbd 0x10e41554ae5897a 0x5540f4823307b6 0x6343a4423382ae))) (q (q (w 0x10e62638a188557 0x286619484c71289 0x11b257ec2e90fb9 0x2b623d2c94f0f4a) (w 0x154a57fc4bd120a 0xc8c2fb4b0189ce 0x147428f8a4c9607 0x147e03d87c88a3b)) (q (w 0x293609981370c05 0x17d2582c3250695 0x2c1e192834b055a 0x2c2613182650bfd) (w 0x2c2e09a81390c01 0x2c3618c82e50695 0x2c3e13182650365 0x1f4c00980110edd)))) (q (q (q (w 0xbc12d8ad69623 0x2b5e0068b1084b7 0x161256ec4e315b9 0x10f42cc4b1184f2) (w 0x2b9c26c4b13888e 0x139c5894ae78276 0x12c406384aa962b 0x136c488849c962f)) (q (w 0x2c6e4a883f89633 0x1f3a56bc7d315ad 0x5b258ec7490316 0x7ec4eb4b1f827a) (w 0x2b5a0fdc09b013e 0x2c7a4ebc3350666 0x2e40b940d381a6 0xec401240b982de))) (q (q (w 0x77258fc0a30406 0x10143e44b2183ee 0xd8c2738a489647 0x2c961d683729493) (w 0x2a563b788e51529 0x2c9e14b85ad0b35 0x136a2edc5db0be1 0xbcc56b4b298d5a)) (q (w 0x4bc0bd4b2b85da 0x24dc2468712965b 0x19844c5493785be 0x11b2330c32312e2) (w 0x9524b8c46715ee 0x83c468464d8c9a 0x111425748d1933a 0x3040d54af786e6))))))) (q (q (q (q (q (q (w 0x12c421f8976965f 0xaec14e4977896a 0x2cce2d085991663 0xe2a59ac55b0be5) (w 0x2cde23784690742 0x168259cc4210b41 0xaee21085990576 0x168259dc22f1305)) (q (w 0x2cf621082bb053a 0x12b257bc9c515ed 0x7dc0ed4b3f879e 0x1f3a5a0c50d0a2a) (w 0x196c1814937926e 0x154c3dc854c8cb7 0x1b2636485428f73 0x2bde23489bf15ed))) (q (q (w 0x260a5a1c38106e5 0x13820e6c1d1039a 0x179a0e8c99d09a2 0x22ba270c5a308e2) (w 0xe8c23648af84ce 0xc428a4b45875a 0xe042364b47805e 0x2d2e291850e9693)) (q (w 0x2d36146831f0605 0x15f23dbc9690f6d 0x2c942f44b4f8a5a 0x2c9614e88e9038a) (w 0x6ec0fc85850ae1 0x231c1d685e905f6 0x154c27d8ac706e6 0xc3c593833b0a9e)))) (q (q (q (w 0x166c2cc80c9164a 0xf8c2a94b259626 0x11841c44b518a9e 0x2d4e00482231682) (w 0x2d1c12c802b0139 0x89c0d481d90a2a 0x324187829d0382 0xfc42b1853716a6)) (q (w 0xa740de836707d2 0xfc60648b51061e 0x9742c185150a6d 0x1e6c113846104b2) (w 0x15341e183c707be 0x6f40e085e907e2 0x2d44187829d11d2 0x16640648b2506ce))) (q (q (w 0x223212ccb130b36 0x1f121f8c84b0b8e 0x2c96404879b8b92 0x2d4e3e485c91065) (w 0x2d563e785c910d1 0x22363ec85c91119 0x137a54cc4051531 0x1cd258dc4051636)) (q (w 0x1ac0514b578652 0x171c2e487ca96b3 0x211c2e587d496b7 0x62c3aa4b5b96b6) (w 0x25ac2bb4b5d8e22 0x2d8626384da96bf 0x153a5b1c0e31165 0x172c41f4b658aca))))) (q (q (q (q (w 0xe245a04b678f9a 0xcfc1e6c3cd0012 0x26b41b98a1d083e 0x86c2a98b5116ca) (w 0x17ac15a86d311d2 0x9642f384f9137a 0x2da62cd85990192 0x1d5c1bdc37b1449)) (q (w 0x1d4c3b0875d0ea2 0x1f64502884a944b 0x19ac30f896b0aee 0xfc25b5c34f0cca) (w 0x2740388b6b04ce 0xfc651b800705b2 0x1ffc400837b1009 0x28941f8880d1012))) (q (q (w 0x324474833f0676 0x15541da859b0b32 0xbec08680a286f7 0xea41d8833b168a) (w 0x14a41d883a906f6 0x153c125824516d2 0x86c5b285170aa6 0x17ac15a86d311d2)) (q (w 0x9642f384f9137a 0x9662cd85990192 0x1ffa1bdc40507f1 0x15dc20283f184ce) (w 0x1ec3a64a258aea 0x343b94a378ffe 0xfe23b9c7ef0022 0x1d6c0084b458d32)))) (q (q (q (w 0x2dae3ad800c96d3 0x2da65b58b690cc5 0x1dca3d2c7a50d59 0x10fc21647738026) (w 0x4c5b44b6b894e 0x1bcc4734b698eb6 0xfa44be48e78b36 0x2db62bf858512fb)) (q (w 0x143a5b7c4e70a29 0x10fc2144b7189ce 0x12f425f874296e7 0x181435e81c696eb) (w 0x2de61dc83f696ef 0x2cda5bdc3b907f1 0x27141e74b7d884a 0x29143524b7f896a))) (q (q (w 0x218a522c49d06ea 0x2dd65ba8733098e 0x25b2477c5a311dd 0x155c3af496d96ea) (w 0x11a450d80f896eb 0x2e0e25e87669703 0x12c25c2c23f16d1 0x2e261e48b878286)) (q (w 0x47a5c5c40509b9 0x2e3e0cd8b8d807e 0x15fa5c8c6f306e5 0x1740a54b938a46) (w 0x2e561dc87548297 0xdca5cbc3b90941 0x148c3ae4b99881a 0x2e760a284ae9737)))))) (q (q (q (q (q (w 0x179410083ad0a75 0x94c02483068403 0x179610788bb0cb2 0x1d525cfc20f0a81) (w 0xe8445b4ba1897a 0x3c3dc4ba3875a 0x283c5b481d5053a 0x139c2cc85a10b5a)) (q (w 0x2e96295850e8f73 0xe261c4800b0851 0x2e9e1c384250cc5 0xe261b983c30711) (w 0x2a9c21383c90cc5 0x944130809c954f 0x8fc51a8b689753 0xe1455383630aa6))) (q (q (w 0x16ac27383670742 0x2e121c2c93f0b5a 0x1acc5a883630a56 0x2e9c1c283730712) (w 0x16b42d584e70eb6 0xdc3dc4385927e 0x8fc5b4852b0a1e 0xe2649f84e706c6)) (q (w 0xdc0ea8a0f044d 0x139c5b4852b0a1e 0x1aac34947b9927e 0x1d5c0b888a70e46) (w 0xdd433180c50176 0xa72355c28b0ea2 0x86c3a586ab0016 0x1dac3b087b90476)))) (q (q (q (w 0xf841f183e50eaa 0xe241da83c307be 0x16ac3ad837316a2 0x139c2d0893f0b5a) (w 0xe241c0892c8713 0xa721c2c767070a 0xe1412c43898192 0x2af21c2c93f09ce)) (q (w 0xdcc1d08529067e 0x16b414e8a0f16a2 0x24273875b0b56 0x96449f8385001e) (w 0x272355c93f09ce 0x25bc0fac1f103ea 0x1ee611f805116d2 0x2d441b98381154d))) (q (q (w 0xe14004875b0aa6 0x139c35586f30b42 0xd8c4ca87b8941f 0x2da4295850f00be) (w 0x16b41c28a0f043a 0x139c49f86ab0b36 0xdcc4b48a348f73 0x143c0f887b90ac6)) (q (w 0x8741b18b690a56 0x1bcc2d68a0f00be 0x24fc1c286ab0b36 0xdca1c2c4e70eb6) (w 0x2922355c5630a4a 0x1ee6355853b06ce 0x139c00482231681 0x7643314a0f870a))))) (q (q (q (q (w 0x16642cd82270192 0x89a524c5ad164e 0x32414b866303b2 0x1ee2553c5990b36) (w 0x2da45248aa70b5e 0x7dc3ad823f0a96 0xe1445b84e70a2a 0x292449f454b941e)) (q (w 0xe1427385150382 0x2c5a047b9941e 0x85c22084291493 0x22dc0fb87b916d2) (w 0x2a9e27383850a2a 0x12745d4892f0d51 0x198c5c18b470052 0x1d5455384250eae))) (q (q (w 0x14a41b983df0786 0xe242cd86f30b6e 0x81c0e4875b0822 0x152c1b183b5141e) (w 0x86c10b8747047a 0x14540fb87b916d2 0x8f61c288b709ce 0x16822a5ca490539)) (q (w 0x85c10d854b047a 0x14540fb87b916d2 0x8f61c288b709ce 0x152e0e0833f0539) (w 0x152c5a08b470139 0xea41d885b70b36 0x14540fb853b06d2 0x9140e08385116e)))) (q (q (q (w 0x153c5a885710496 0x24b21d8c4e7047a 0x22dc2948373143a 0x139c11e8b51070a) (w 0x5c21d8c3b10eb6 0x764331805300ba 0x1d540988723079a 0x16643a5841b083e)) (q (w 0x16bc14b82b70572 0x1aac5b486ed0de6 0x1d9c1d8852516ca 0x22dc28a81f70eb6) (w 0x154c1da8b51070a 0x139c11e854f0aaa 0x2da414c86f28263 0x7dc3ad8b650d56))) (q (q (w 0x153c1c288b70a2a 0x7de09884e7047a 0xec61b485ab1189 0xec44f7852906e5) (w 0x22dc3ad80c90b32 0x139c11e8b51070a 0x2bd2064c1f70262 0x166c37983730a52)) (q (w 0x153c5a881f70192 0x139c1c288b7047a 0x1740a840c98eb6 0x7de1dc88988263) (w 0x8f623383a31425 0xe1619a833316d1 0x2da21d8c51d0af1 0x2e6a1e6c28304fa))))))))) (q (q (q (q (q (q (q (q (w 0x14763a4893f0b92 0x11a42cc80c11661 0x152e3798b130836 0x16be17a82ef16d1) (w 0x1d74355c0c90ec5 0x17a422387b68e8f 0x2db23dbc5ef16da 0x60c3d347b98a5e)) (q (w 0x119c1d185ee8f4f 0x18bc00281d2941f 0x148435f86c10c66 0x492002c4f103ce) (w 0x79e035808f1172 0x1afe3e58ac711bd 0x1f4c04781e7024a 0xb449341e780d6))) (q (q (w 0x124c1d7811d0136 0x1f5455087da8d83 0xee42e385c30fae 0xfb403d89d30f9a) (w 0x5cc3e484b71562 0x1ac3ec8ad701aa 0x1f4c143827b0502 0xcf43d1835306ae)) (q (w 0x2b1c24884710e92 0x1f3c24687cb0fa6 0x2a9e28f87a29493 0x1ab457acaf909b5) (w 0x4b4238817b0c3e 0x1ca428f8af9830e 0xcf43d187cf1492 0x292619d87c30e92)))) (q (q (q (w 0x2cc63a4833d154d 0x1f0c3a48af90f9d 0x1f3257ccb310676 0x1f4c25b8ab11466) (w 0x2d9659187d89467 0x2e0e1e185510ac6 0x136c5c184bd0f99 0x83c3eb87df09be)) (q (w 0x19243568253040e 0x2e0e23886250c3e 0x1f3425883e502dd 0x2e0c0bd88d9024e) (w 0x1ca43e7818b1466 0x9841b38b3115f2 0xcf43d1835306ae 0x11c419d87c30e92))) (q (q (w 0x1f6a519ca490e0a 0x170c2b88537129a 0x5cc0fe8243050e 0xdcc22384490bd2) (w 0x1f2c1a9835506ae 0x1f5c10387d31582 0x1f0c19e87a3041e 0x171c3ea4af98676)) (q (w 0xeb41d085130b8f 0x724324825315f2 0x9840be89650c4a 0x1f2c072833d0f46) (w 0x28cc3e7818b1582 0x1d2452487050fa6 0x1d2419e87a30a3e 0x2cc44e1817c95f3))))) (q (q (q (q (w 0x270e2388749096e 0x187c356847115e9 0x62c19d87c313ca 0x2b043e580e50f9e) (w 0x2be439487490fa6 0x1f3c072818b1386 0x1f4c5198ac10f96 0x28ce52487050e92)) (q (w 0x16c4524c27b15ad 0x2be6591857a95eb 0x2b5c2d685c10fb5 0xdcc294827b0faa) (w 0x7f42f587d315ea 0x2bd651983550bde 0x1f343948ab102d9 0x5ec46c8127025a))) (q (q (w 0xd9c1a98b310fa6 0x17ac1ab82c715ea 0xcec3e183551466 0x25ac57c4b238e92) (w 0x1ec0bf4af98c4a 0x5a406e87c9024e 0x1ca4382806b0242 0x2be459181870316)) (q (w 0x145c1a98261058e 0x1f3c14387d915ea 0x28cc2f585ef06ae 0xcf43d1874906aa) (w 0x28cc2f781fd1492 0xa0456b4a3386aa 0x2540924a4984f6 0x1f641d8857a95eb)))) (q (q (q (w 0x17ec358896b050e 0x1f443b687c70316 0x2bd438243b184c2 0x12dc217844d0762) (w 0xec63e988a907fe 0x1f2a217c0d50249 0x2bd606e80e511d6 0x233457a851f02f9)) (q (w 0x1c140c585fb0d6e 0xdcc26983ab085e 0x1e8c1aa87df0762 0x292415087dd067a) (w 0x1f3c25b83570e92 0x1f4c45483ff1466 0x147c0bd43ab87ce 0x1f621d8c6b7119a))) (q (q (w 0xec43e48b8b050e 0x12dc3a4833d0f46 0x168c16443b18f9e 0xc142fa80cd0516) (w 0x186c48a893302aa 0x37457b40cd8646 0xe0448f84211386 0x16e444888e10fb6)) (q (w 0x4b43e687291562 0x1f4c1d881270276 0x1d243ee833b0f86 0x1b021d8ca330f9e) (w 0xda401f842f0916 0xd8c3eb45fb81aa 0xee444887db07da 0x285c4e985b906e6)))))) (q (q (q (q (q (w 0x1f743e98471088a 0x139c44846c1896e 0x1f5c2dc85530fb6 0x5441dc805b1387) (w 0x37405f8a5f0262 0x2ac43e686c10242 0x1f240b4807b0bf6 0xa1c06a87d903ce)) (q (w 0x62c0c387050e52 0x12dc3e783ab0762 0x1e8c1a983550fa6 0x1f7419d87c3067a) (w 0xd5c3a48a491466 0x1884598817a8757 0xd543ef84c7019a 0x1f0c0968a4906a6))) (q (q (w 0x1f3c3a481870676 0x120409087048763 0x5e426d80dd08e2 0x131c06686210d5e) (w 0xd543ef8187025a 0x1f7419d87c306a6 0xd5c3e787491492 0x10144f140cd9466)) (q (w 0x12040c587c900f6 0xa1c0f387d90e0a 0x1ca40b68173024e 0x1e8c1a98355019a) (w 0x1f3c3a487dd067a 0x33651983570756 0x1f640f3c40509bd 0x187c14386ad06a7)))) (q (q (q (w 0x1e8c3e4807b02f6 0x28cc3ee8481067a 0x1ca406a87050316 0x1f3c0668a490762) (w 0x1ec58d43558e92 0xa1c3ec87c906af 0x4ec3e684b1076a 0x12040c58355024e)) (q (w 0xec439480d50e0a 0xcf43d187cf019a 0x28cc3ee833b0f86 0x3361d587491492) (w 0x34a1aac0c716d5 0x4c36940d3865e 0xec61b58aca8757 0x283a2fdc343126d))) (q (q (w 0x258c4f746c18912 0x1a561af86948da7 0x2862371c4f50dc5 0x6ec3dc49378322) (w 0x277e0e189de8f73 0x1d0a0e6c19f0399 0x1dca3a1c873030e 0x16dc2cd47738fde)) (q (w 0xb453349ef8de6 0x22dc27385ce941f 0xdc2858b208b9f 0x286648084da806f) (w 0x28ce27c84fb0afd 0x299e35789331315 0x14ea565c5570a81 0x89a57ac50f153a))))) (q (q (q (q (w 0x25341b1805f0472 0x2a36546852095f3 0x15c2590c2c50bd1 0x19fa591c54f16a2) (w 0x221400680110026 0x2dae1dc84a29663 0x15125c1c3b90a89 0x4c0d646cb8d96)) (q (w 0x2e1627b800d0022 0x16d25cdc013034d 0x8843eb45b58882 0x16625d3c5550aae) (w 0x108450d4ba98842 0x299e5338b8a9757 0x12c25d6c0e10c05 0xa045b44baf828a))) (q (q (w 0x2ece1e48a409763 0x2ed64c589891339 0x11a423783a11345 0xea41d385ee976f) (w 0x2c8c122854e9773 0x2ef605f86629777 0x2efe3ae85bb0ec9 0x23be24f88ef0be9)) (q (w 0x1d245e0c5c90eb9 0x1d8c064875e9787 0x17a457885ee8193 0x266a578c2f50a56) (w 0x1c025e2c05b00be 0x3438a80110026 0x11740be4bc78e2a 0x44006801488bb)))) (q (q (q (w 0x6a200ac8790026 0x1df243cc013001a 0x20c40098011001a 0x1cce09687329793) (w 0x238a5e5c17b11b2 0x2ada364c20f0d92 0x145c5594bcd8a46 0x232610788c89567)) (q (w 0x2f3e41683b910a5 0x271a399c13b0e65 0x269c50d4bd18772 0x223e2e4888e934f) (w 0x2f4e07880e30e1d 0x44009800d0f11 0x1c1407287ca97ab 0x235446c4bd397a6))) (q (q (w 0x219c5ea4bd784a6 0x250e4a1825290cf 0x44009800d0ce9 0x241c1fc4bd590ee) (w 0x108457b490784a6 0xe8c1d6891e95ef 0xe7c1d3891e8747 0x247c283823c97b3)) (q (w 0xe8c1b98a170dda 0x108425789c51336 0x2e2c03d88c097b7 0x2f7e03d83fc97bb) (w 0x20b25f0cb2f08d1 0xd325f1c75700f6 0x6241a54be584ce 0x14ac5774be785be))))))) (q (q (q (q (q (q (w 0x2417880f897d3 0x1ec4b24beb801e 0x27ee03d89fa92cb 0x13322d9c4470b65) (w 0x2fb60b6816900d6 0x21362e285cb1099 0x13f627e84f90bcd 0x2e7a144c1f90511)) (q (w 0x3c14e4bef8aae 0x2fce060846897e3 0x27a489c9130941 0x27a5fac24b048a) (w 0x1d4a5fbc18107fe 0x1e3a5fcc841031a 0x101c554478f864a 0x130c15686e29553))) (q (q (w 0x262c2f9834b098a 0x130c33e42ad8aae 0xf242a94bfb898a 0x27fe23e89fe97fb) (w 0x2dda32dc65b04a1 0x1af22d2c5a50b4e 0x102433945a79406 0x267426284c30b16)) (q (w 0x24cc4b5898b0be6 0x162e1a686670cd6 0x10242ba839b09bd 0x162e2ab858a8ce7) (w 0x1a122edc5db09b1 0x12f426284c3080a 0x24044c5899d0ce6 0x19ac336893312d6)))) (q (q (q (w 0x1a162ab834d0cce 0x20a25bbc5c9108d 0x1c45fb4bff80f6 0x3006031816897ef) (w 0x172442684e7108d 0x30160a081ac9807 0x301e301868306fd 0x2862604c1f1156d)) (q (w 0x17d44bc86f70bb2 0x174c2e88a929433 0x29542a245d39432 0x286632c86fb060e) (w 0x21243e58c030b35 0x4de09b85f894ab 0x20a2549c5230bd1 0x7545d24c0b9532))) (q (q (w 0x2ddc606c4e7174b 0x295447085ad0f02 0x213442482170f96 0x8fc5b642178f96) (w 0x13fc425895b1726 0x1254178878094ab 0x9cc1378a6f087a 0x212c52a8a930d72)) (q (w 0x1bbc33982ac892b 0x1bec33789010daa 0x155c2a086cf0d9a 0x81c40b818d092a) (w 0x23842df88410a7a 0x166c2ce84e309d2 0x1d4c400831d0f96 0x16243f382170a7a))))) (q (q (q (q (w 0x9cc1378780855b 0x29564258a55092b 0xb2c0e385a70c9d 0x1bec1818b4d0a82) (w 0x1be4377866f0c1a 0x211c52a85570be6 0x168c47085c90b5a 0x1f2c3bf8843055a)) (q (w 0x14f41038801063a 0x21342c487e7042e 0x2fdc1fe42178f96 0xdd416c834b07ee) (w 0x22dc2f7866f129e 0x1bbc12582451052 0x1e045d185290df2 0x15541da83730be6))) (q (q (w 0x1bcc60685a30b5a 0x9645a8854f0aa6 0x23842e48c03108e 0x200418e87cb108a) (w 0x21343e5424b9092 0x1e02125c24b055b 0x1f2a2a7c56904e6 0x148c58845a796ee)) (q (w 0x155424a8b9294ab 0x1ae42d185ad0be6 0x29541ff88bd08e2 0x145c27088bc892b) (w 0x155c23b84050be6 0x20a4270c4951096 0x19b4499896b1202 0xd2c47086670cd6)))) (q (q (q (w 0x1d4c18e8841031a 0x1dac2a7858494ab 0x49c259454f8a46 0x153c1ff88c713ea) (w 0x2b1c41f8ac50b26 0x12f42d585ad08e2 0x18f454985ef096e 0x12ce0c688450a46)) (q (w 0x17ac28b84711815 0x27522a7c18d0bd2 0x27dc55481c7077a 0x12454686bd0d12) (w 0x5e433982691406 0x24041a688b102fa 0x19bc46686fb12d6 0x1be437786f50dee))) (q (q (w 0x155c2a785a30be6 0x63416784b31096 0xc743bf88431082 0xb8416c84ff0b12) (w 0xb7c38782db05ba 0x1f2c2d38a55109e 0x213412587531002 0x85e3f387cb042e)) (q (w 0x10a2125c18d1081 0x1b8a1dec5a10de6 0xa341e98431072a 0x127c2fa84dd09b6) (w 0x24cc356830513ce 0x188430f891512aa 0x255447744b3897a 0x1ab45c5454f9266)))))) (q (q (q (q (q (w 0xe5421d86e28b4f 0x13740aa85f507b2 0x1a2626384db0bee 0x5fa10bc33d042d) (w 0x23be183884f922e 0x29562d682ef0bd5 0x484217802701f5 0xad614c82b9056a)) (q (w 0x12544248c031775 0x20a42e4884709c2 0x1f2c420849591c2 0x19ac4b586671266) (w 0x9841a6866d1202 0x196418182070302 0xa2c130834d0cca 0x1d4c400831d042e))) (q (q (w 0x17e2270c1810fce 0x81c12f4a6f81da 0xc0c03881c91553 0x194c32c817d05ae) (w 0xb7c5f386650c3e 0xc743e5870f17a6 0xb6c34488408ca7 0x1994377834b05c2)) (q (w 0x197c32c861d1202 0x654398812d060a 0x205c0c084e10ca6 0xc7410b828b0f96) (w 0x1f9c2c487531002 0x24cc24a87ca89c3 0x2404335896b0cce 0x196418182070cda)))) (q (q (q (w 0xc74130834d0cca 0x21043f382170516 0x2c4603c85f8892b 0x22c433282cf0695) (w 0x4ec18284b30cb2 0x2ac2259c5bf063a 0x2ec55c811f007e 0x211415a829d0182)) (q (w 0x5ac161829c8177 0x2ac40358ab902de 0x211405d8491158e 0x1624259883f11c2) (w 0x1f2c10b828b0ea6 0x26205dc8170fce 0x1fc01d8ac700d6 0x50c14e88fd056a))) (q (q (w 0x2ec10b8845018a 0x205c47084b3107e 0x162410b828b0f96 0x1d4c3f384e1092a) (w 0x2c1c34440bb9002 0x187448086650dde 0x131c182865f0cb2 0x2ec2df8731025a)) (q (w 0x85c14587cb102e 0x16243a98801063a 0x200412588410fce 0x125432940bb8ea6) (w 0x1f9c05d870f0312 0x1d4c40082170516 0x248a05dc7cb109a 0x10ec053801b072a))))) (q (q (q (q (w 0x13742fa83db008e 0x5540bd817909b6 0x189c48086ef02ae 0xc1432f86590c3a) (w 0x6e191812d098e 0x11e09d84bd1549 0x97a05dc33d0175 0x11240b9415583b2)) (q (w 0xd2c165830482af 0x600083c0842f 0x2fba05dc0bb10a1 0x92e133831d0b16) (w 0x414526839917f5 0x5e42388077117a 0x2f4c35c863d11da 0xb0417882890e1e))) (q (q (w 0x1dfc42188170382 0x19a430b86650c3e 0x98456c866d1202 0xb642e48847031a) (w 0x1f2c3d68801063a 0x94416888f2856b 0xab44a68849041e 0xad43c082450472)) (q (w 0xb640fc85c9108e 0x199445d87ad0f96 0x1d4c0c6826115b2 0xffc3b542b59002) (w 0x11c42f988bd0aaa 0x256c54985ef0b46 0xc0a161c8471096 0x81c1ccc25105a2)))) (q (q (q (w 0x92c4248c031776 0xad42e482c30ae6 0x196437d89331202 0x1994333866d1176) (w 0x210c40b826115b2 0x214418e87ad0f96 0xad64008753031a 0x22f42d184710d71)) (q (w 0x16142aa83ff0be6 0x211c425895b1726 0x178c2f08abc8587 0x92c4248c0304b2) (w 0x1bec49989010586 0x1994333866d108e 0xb641a585c9055a 0x1eb43e58843102e))) (q (q (w 0x20043a9818d063a 0x17bc22389de855b 0x256c5c98a930f6e 0xb0e42388451096) (w 0x20a41e0c07b1185 0x17cc2aa894d040e 0x212460182590b46 0x213437d89330496)) (q (w 0x99c56c86650cce 0xab42e488470586 0x21040c688e1056a 0x1eb43e58843102e) (w 0x1d4c4288801063a 0x1daa125c0bb0fce 0xe62156c5630816 0x196a15ac8bb0cb2)))))))) (q (q (q (q (q (q (q (w 0x199432782cb059a 0xdca15ac31d056a 0xe662c1896907da 0x13541da83f91051) (w 0xb4c2aa817d06c6 0x1a4418185f30bea 0x192c48a89330c4e 0xf6e2e488470c8a)) (q (w 0x1a4558819902dd 0x1e0441f8731066a 0x14ac093813b025a 0xb5454e850f11de) (w 0x21141ed82570392 0x2ffc2e488471806 0x300c12c85a30b5a 0x214405d87ad0fce))) (q (q (w 0x17ca1edc7cb0496 0xb0a21dcb9f1536 0x10ec2ab884b050e 0x23b4145870f05ee) (w 0x266449986270606 0x2144322864b122a 0xbdc161443b8b92 0x71c4768bef0e1e)) (q (w 0x197c35e86db0c4e 0x23bc1818a4d0cba 0x9840e782d505a2 0x205c21d825304ae) (w 0x17242c488510efe 0xa842048a8c8587 0x1e042ab899d0aee 0xa1c140827b1096)))) (q (q (q (w 0xb0a21dc77f1086 0x1eb41ed884917fe 0x1f2c12587e70176 0xf6e0cc83588587) (w 0x9840e4850f0bc2 0x1246423825304ae 0x1e040fe8ac517d1 0x65c1ac8af9048a)) (q (w 0x189c476870f05ee 0x1eb43e584910c96 0x16b4423824b0176 0x1eb46018bff04b2) (w 0x12463e585c90176 0xc2209bc133026d 0x72c2ff8137109e 0x12560e782d505a2))) (q (q (w 0xbfe17f82d302fd 0x2a4c5e685930969 0x2fbc2a2884b076a 0x1af42ff81c703c2) (w 0x210c40b8a4d026e 0x211c2c487ad0efe 0x12ce09d883f024e 0x212c0f785570aed)) (q (w 0x3b416b82870876 0x98417f83090966 0x1c3c17b819706b2 0x181c31386d511da) (w 0x192c45d89151332 0x125412b86450c8e 0x1eb43bf8843102e 0xc5c3e585c90b9a))))) (q (q (q (q (w 0xc8c398831f0642 0x1cc4248884917fe 0x1eb416183170646 0x92c3f388510176) (w 0x14a45d18abc8497 0x9642d58b5106e6 0x21242e48c03108e 0x21141258207041e)) (q (w 0x2ec3d687cb0fce 0x4dc2ff40bb9082 0x238405d884c8497 0x29ba05dc7530f96) (w 0x12f42fa42c381d2 0x1dc039860085af 0x15dc1cb852080e7 0x8de11882370af2))) (q (q (w 0xe6217fcbd30ea5 0x23541294399888a 0x12f409d854e8877 0x28f2248c13b0f16) (w 0x1a7c24144958772 0x2acc2f944838c5e 0x8e412285508967 0x1794342854289ab)) (q (w 0x199437d820f0aae 0x138618e8267069a 0x160c2c28569157d 0x162e2058b988ad3) (w 0x27240bd45e38ad2 0x181e10783028bcb 0x1b8c0d882a70ac2 0x17dc2fa83d9086e)))) (q (q (q (w 0x199c1ca86591266 0xd3457f8ae50cca 0x28220d8c4bd063a 0x2c618383030162) (w 0xa9e292840d0b09 0x2362206c19502dd 0xee44cb452580f6 0x18763db857e8ac3)) (q (w 0x191645284bd10c1 0x17da323c8c109bd 0xb6c587867107b2 0x5f446a82568ca7) (w 0x2b5c29787d88cb7 0x136c22d8a148cbb 0x1164521468593d6 0xfea342c68508aa))) (q (q (w 0x1ab4466894f08ba 0x115c4ac445d8d6e 0x115e22e84df08b2 0x1cba22ec5670aa1) (w 0x9045c945678652 0x86c22e46898492 0x1a7e2e587ce88bb 0x1cc63ea85230fb1)) (q (w 0x171a3bfc0771615 0x147c3a445c78b96 0x263457e87048a3f 0x263417187088f03) (w 0x2f4c07386fe85c7 0x1ec0be40e788a6 0x21e2072c0e50f5b 0xa141d547b78022)))))) (q (q (q (q (q (w 0x258c44047e784fe 0x210e1338a2a907f 0x211e42184d11715 0x213e5c584d113ed) (w 0x21e62028ae91715 0x21e2460c3b913cd 0x2e843b348c384ce 0x1cf4097885c91ab)) (q (w 0x23f64668b2c91df 0x18f2342c13b0d09 0x195c17549238652 0x1ca42df874085d7) (w 0x256629185ee8caf 0x17c42fa83d90da1 0x1b46034816e87b3 0x1cfa4adc78f17f5))) (q (q (w 0x4ec3e14963898e 0x265e035816a92d3 0x4c61f980b90261 0x277e26480d702d5) (w 0x1a12504c0d50239 0x263c44b4a2b897a 0xefe02683be94df 0x2a6e16682cf12c9)) (q (w 0x22cc33282d50c85 0x2a6c559c34f0c87 0x2be625e883c957f 0x136a57ec5bf0f99) (w 0x18540794aff95f6 0x185625e85d281e7 0x187c48a8665042d 0x4f43c442178c42)))) (q (q (q (w 0x18c04d4b2d8282 0x4c6098816e96ef 0x1d825cccbcf10d5 0x2e8628b851d08ee) (w 0x1d1e2e485c50e8d 0xbc45fbc5ad0bd5 0xcc41978b6897ff 0x20d42ab88369807)) (q (w 0x240e4818b8a9817 0x30363e482e11075 0x19ea428c93110a1 0x19ee008800d0026) (w 0x4400680130cf1 0x1e0c40c891c9263 0x9245b6491d90aa 0x12f442d4c0f8afe))) (q (q (w 0x91c0b54c119132 0x17244044247866e 0x30562d685e89827 0x28c260bc1870e59) (w 0x12fc4ee4a31841e 0x83c3658a3c93bb 0x306648c85f08d97 0x1eda60dc1410eed)) (q (w 0x307e0fe8c1d8472 0x4400985c50ced 0x1d22610cad7001a 0x1f52611c7630b8a) (w 0x1f6a612c5c50b82 0x1caa447cc25111e 0x23f43544c27830e 0x1ec47ec9dd030e))))) (q (q (q (q (w 0x30a613e8b8493bb 0xbcc59585bf1661 0x2bf44304b3185da 0x2bd60ed8af495fb) (w 0x1d9a1dec3ab0779 0x83c44a47438e86 0x16fc4524c2b8fea 0x2e843b34c2d8fbe)) (q (w 0x1ec3a54c2f8ebe 0x61c4f24c318fca 0x1d1e3a387489867 0x30d63e185bf0ff1) (w 0x2032598c2f71661 0x1c2261bc71b0326 0x1f0a61cc18d0316 0x30ee3e487cd0a4a))) (q (q (w 0x30f60c681930dfd 0x30fe3ec85bf1139 0x310638285c90e2d 0xef60098b850779) (w 0x4c008800d0f09 0x62c0c386fc9887 0x1bfc0c787228dfb 0x21f449846fd8dfa)) (q (w 0x218409d87f890fb 0x310e42b8c429263 0x311638384810ff1 0x20f2623c4c70e81) (w 0x1cf2624c72f098e 0x21f2625c89f098e 0x2292626c27b050e 0x302c41e4c47988e)))) (q (q (q (w 0x20f460585f6989f 0x5ec3518b9698a3 0x5bc22680d898a7 0x148c26b4c5582d2) (w 0x66413d835898af 0xcd41998c4298b3 0x3176244853698b7 0x316262fc4bd17b9)) (q (w 0x11fc34a4c59866a 0x127c26d80b508f6 0x24544aa86ad1462 0x11c310861f07a6) (w 0x12f40c588b1138e 0x4ec4314c618276 0xf9c2664c638ff6 0x1fc42dd87f898cb))) (q (q (w 0x31a61b6849698cf 0x27d2635c0550131 0xcd45444c6d824e 0x1ec202864698df) (w 0x31c646687ac8c8f 0x154a1edc32d07b5 0x345cd4c73844a 0x4ec4154b9b8022)) (q (w 0x5f40bc807b1862 0xa0c2938b6c98eb 0x118c4da4c778376 0x10143864463806a) (w 0x65c6378358936b 0x1cac09787e898f3 0x31ee040809e825f 0x19ea63ec26106b1))))))) (q (q (q (q (q (q (w 0x65c1ac467b8e6e 0x11e44254737865a 0x262c42e4c7f8e36 0x15ac1f48bf49903) (w 0x13e45ed456b8ada 0x2fd61408c4c97b7 0x2b6a578c1bd15e1 0x13c45464adb86d6)) (q (w 0x16960d285a4951b 0x8da00dc1870035 0x68c4c041af835e 0x15a60e18568846f) (w 0x18722f1c1c30bc5 0xe9c56d461d9466 0x169627a85a4874f 0x178a1ccca330731))) (q (q (w 0x64421c45e384fe 0x8fe11f87b68873 0x219a4c0c55710d5 0x12f426d4adb8666) (w 0x60e0c18734989b 0x12ba525c3751495 0x16ec4344c838842 0x321e21084aa990b)) (q (w 0xc8c644c12d0609 0x323637686d29917 0xa5431c800303a5 0x2e7a001c1a30c22) (w 0x78c00184ef09e6 0xc1c12b8231054a 0xe10788e31462 0x189448a89990c92)))) (q (q (q (w 0x28c20d1c13b0c42 0x279439c41e38516 0x68c29242a58eba 0x6a459141a380f6) (w 0x30e461e874c8c73 0x1f840c9870691c7 0x323e48081e69647 0x1032648c44b0b39)) (q (w 0x2a0c16b440d80c6 0x12f44c54a83897a 0x1cb409e8c1a9927 0x234a60dc74d030e) (w 0x29dc2bd4c958cde 0x1adc2eb8c9494ef 0x175e13384df14ee 0x15ec64ac60911a5))) (q (q (w 0x325e13385d50bb2 0x326606881950239 0x2ff260bcc170e99 0x6540b44bfd8446) (w 0x6440c687229937 0x6343a84191982e 0x6343ae4c178ffe 0x6343314c9d9012)) (q (w 0x198a64fc7770cc7 0x198e0c88c1b027a 0x2cda0b8c2b902e1 0x1ab406e890f14fa) (w 0x2cde2028b8b154a 0x1d9234cc69916f1 0x65404f4c1b831a 0x328e2dd88589943))))) (q (q (q (q (w 0x12f4652c31d0ba5 0x6e40d589ee994f 0x32944494ca9835a 0x319e63385bb1012) (w 0x329640984c70e59 0x32ae06280c70b41 0x1d42656c4451425 0x198a657c75f172e)) (q (w 0x3272331c1910282 0x1bb42664cb18b76 0x32d606e87ac9967 0x32de48a831d0921) (w 0x15f265cc3c50955 0x12c265dc4f909f6 0x272a65ec3c50292 0x99c2bb4cb99972))) (q (q (w 0x272c1e484aa997f 0x3c05f8b3e9983 0x26e606e89b8967f 0xbfa2a2c20f0a89) (w 0x155c53940e781ce 0xdb420f89ca85ff 0x6b40db863894e7 0x284121806e8c73)) (q (w 0x2d0c48f406f8136 0x2d0e2918ac48487 0x148c28781f10f71 0xbec2f741f1979a) (w 0x1ae451a85230b62 0x33161cf84669987 0xc121a4c6090691 0x2f406c4cc7824e)))) (q (q (q (w 0x1f641be87c281b3 0x1a645cb4cc98fbe 0xb8e17187c48d33 0x226441e8b9710c5) (w 0x33361f083ca9997 0x127c640cc8110b5 0x333e49989551996 0x13d434b81e90c59)) (q (w 0x105c56c8b07045a 0x18b61a585f50866 0x1a5e018802d08d9 0x127a668c0b50c59) (w 0x16ec4194cd38276 0x2bac3ab4cd59076 0x1f3c4358713179e 0x1f5c2e4888a95d7))) (q (q (w 0x1f342e488589117 0x1f5c2df889699af 0x2f44023886a99b3 0x305e60b882c99b7) (w 0x3376435818d1015 0x1a6266fc18d1005 0x2b414a46998276 0x7a413482a3059e)) (q (w 0x2b641a588b1060a 0x1be433788cd0c1a 0x1ffc09d831d18a2 0x1d4441788371056) (w 0x28f448c898a852b 0x21ac5e78757063a 0x3386402886d10a6 0x1e5e2ab831d0f2d)))))) (q (q (q (q (q (w 0x1d7a66fccdf0ea9 0x26bc3fc4ce399ba 0x1fbc2e485bf0fe2 0x339e4878b9699cb) (w 0x243c377898b187d 0x31040c98b2499d3 0x202c0c9871899d7 0x203420281d099db)) (q (w 0x156c2d441d195ca 0x7a43ca887b0866 0x2b4c4c582d70bee 0xc02219c31d160e) (w 0x10cc406898b0aae 0x2e5c1dc849d03a2 0x1bec48786b70cde 0x136c35789330d5a))) (q (q (w 0x200c18e8c8083a3 0x29ae53586f68867 0x320642e8433080a 0x20ac3ff8c1715c9) (w 0x12543a64cef907a 0x243c56c88031016 0x136c35b86ad0cde 0x20f460b829499e3)) (q (w 0x28f4653874c852b 0x1ab448783b903a2 0x2bc3164ca789b6 0x22c4669831d060e) (w 0x1d7c3c8880b0276 0x18344878933194e 0x1ab4357866f119a 0x262a316c4db0d6e)))) (q (q (q (w 0x6343b0840514d6 0x10145734a6b863a 0xee4535880d0e9a 0x18b6640862d19c6) (w 0x29ae42e84950ec1 0x243c1dc8301172d 0x254426d43018df6 0x2f9c07188ac95cf)) (q (w 0x329e3c5854e9903 0x33ce1b383690999 0x28f267ac5ad0d71 0x14744878cb71732) (w 0x2e6656c86650cce 0x303465b866715a5 0x339c44b4c0d905a 0x17dc4a585d30dde))) (q (q (w 0x9842c1813b0aaa 0x26bc5cc893f181a 0xc7425b8cbb0ade 0xc14305865e981b) (w 0x167449f828b0276 0x133421f844b0982 0x12dc60683ff07ce 0x9845cc460b863a)) (q (w 0xf9c1f6856f0b06 0x13a437684cd06de 0xf02305c4b70c16 0x98413c8007041e) (w 0x13341f383ed0b06 0x218451084e90dda 0x1d5442d882b0ba6 0x12dc18e860b10a6))))) (q (q (q (q (w 0x17c42e882b08783 0x100c13c85830aaa 0x136c00383ff0802 0x1ab4377852509ba) (w 0x2e5c354890f119a 0x20143a6880b0276 0x201c40187ff0ffa 0xf062c484b70782)) (q (w 0x182e3ad851d0add 0xf9c26684c1127d 0x10fc266460b8c16 0x15542c1859d07ce) (w 0x17dc13c828b0b46 0x1bbc00383050bea 0x1aa4487820f0c1a 0x4ec1dc8b971226))) (q (q (w 0xd0232fc4b719ba 0xfb42c1880784f2 0x13a437684cd07ce 0x305c17e865f0c16) (w 0x2db2305c31d0782 0x252429184c10bc6 0xb4c001465f84f2 0x1c51b8a3114be)) (q (w 0x202c2c484ff0cbe 0xee4592874d0276 0x1b6c354860d125e 0x1d3409d8b970d4a) (w 0x182c25b880b182e 0x337c429460b8782 0xf061e0860b0cbf 0x2a8427383ed1965)))) (q (q (w 0x18343c5859c8c17 0x133437c843f0896 0x12dc2aa83ed0bee 0x199c32c8ca68f17) (w 0xb6456946598cca 0x199430f85249443 0x98413c8ad9000e 0x133421f8a129543)) (w 0x2a842c183e71733 0x606ccf319aa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,54837267154132689459542323985201561671),(1,33069976172687890742095584226902422332824149508110),(2,297137347494770285183347638311),(3,1425454),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1053941280395296874),(13,2535548817783202240660741470543901),(17,127242025229758921382625287),(18,62871522110316105037971596),(27,15637995687),(35,309514329630138465305336471574),(55,62871669612204502398615688),(57,122406174417886809864421391),(88,52174511276858908223245567086349860904),(92,8117414157133615882380),(93,14362820694),(100,127001244287006),(102,12953460790),(105,8117409665079062012051),(108,954879131560116373),(109,121508719665298),(114,86441406191725022686732313),(115,117657945169943),(121,118477903405421912725274630),(151,8043618171433854951451),(152,39216688545572550453213186462837874828),(155,117570471193471488694116358),(165,914332989407846546),(166,119859250954395),(167,7822338331537795268742),(170,8523188491806907154567),(171,66498926925102680015872140),(184,66497856869826268782346380),(193,702614320642777113),(200,105563586043937),(209,18943669410329915909079727572120764447),(211,91819019944070),(212,94018043199622),(213,98416089710726),(214,124804368777350),(215,111234457600773039487164461),(216,11419319741546961422224856298497859665496098856992),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(227,194621209362531),(230,2089335797133173826439968242941962),(232,21924665601663726905742508694022516508416880893984),(233,10847144912192706764806),(237,95668787273862),(238,126455112851590),(239,126455515504774),(241,94907281256061970101428255),(243,12987016787981637378080),(248,9187564044875917443246),(250,936841642433953932),(251,1053910488633172043),(253,7674741838960152133772),(256,131957033476281),(265,10994520702001000833034),(266,10994736874783114616842),(267,86742825904327642453377050),(272,1062978718233223343),(275,837765199746654346),(276,1053937981860438154),(281,212523165492200682788326650029407069528578917757329434),(283,2028404386284037923462673126735878),(286,1049465171511795922),(287,1067478468093370536),(289,601708682971479263127449272524),(291,4462605538907061055616509398958228),(293,16616688732437931716369072554770653190),(300,1121530463943221474),(301,11879637135),(324,8855301948225745174700),(329,11585073225236054728730),(330,594281949061075157702457016379),(334,102266662445202),(335,133053390676114),(338,86446682307337513307734038),(339,132506654941360),(341,53330676465697),(342,1121528814138876109),(344,517249969341432039186687935647780430217282),(345,128150416794022560659816468),(346,37781330205429361757511722),(349,1094498968963571893),(353,117570471175457090184601610),(363,14020088509750865256508),(369,1116998270905221177),(373,118479157797546218477649944),(383,15385147571206445949020),(384,1022571117394871315027036971067),(420,1661864000654606384),(425,106394327000140295627522080),(426,133055739748507),(427,279803768576604378913216659487),(433,1094504467595583690),(434,8377170021389043374715695199281226),(443,16617114724944771795730637837180223498),(445,12322934001327489499150),(446,309519165813032273038830600224),(447,12027736550504451858438),(450,869298643206905886),(452,116010960453811),(460,1085489020795486384),(465,1094502817254269129),(467,136905439715529),(469,1026919683100868776),(472,1121529364297220297),(478,73450656238788712510881960),(479,12175328513094859710491),(480,4929222291516606356551548690997307),(486,1085473625149415454),(492,517249969260297448407461202620828797698114),(493,869297544769175709),(504,864753256096997423),(518,8117414155484147163275),(523,12470512451469814947858),(526,118211795427475),(535,65288783476248604570755208),(537,7707909931336695836263705259753531),(540,4612122915974116999197),(541,1292559484488859662),(552,73752592536779443454320793),(555,29319661219454985995280398),(558,1058458625931436205),(561,14564253847),(565,69521204589670402100478086),(571,111225787599529900205940815),(577,2434136767347830231678982132613144),(584,8458542304514273450104985848602655),(586,104576031414278396255363103),(601,114857140170669537115316284),(608,9187573055923462799573),(615,14832844956),(616,3023201),(618,129206173704365),(619,132506722107585),(624,20771479611373918284407259527203119136),(626,16242262243),(628,15705358563),(629,16242229475),(630,136355885326525),(638,16711983320),(654,16175144990),(655,3624263695),(656,13282196222757367775272),(658,86441553765684210439553055),(666,1117024664621465800),(667,1080992019110232232),(668,74962293209726508034818248),(669,1117024664621220008),(674,13355924648406880313391),(677,1094498968695120058),(679,1032515441575152628765896966170),(688,109411771653779054783848495),(691,702630266581557309),(692,9187564032779745624237),(693,1080994218401595534),(694,131957302050988),(695,8892384613399460028624),(696,131957301805228),(709,132506453704913),(722,37783396502000237560561704),(723,15200626076827052007456),(724,2434178864865468816020628893401122),(727,1121502422503882782),(729,136355885498585),(730,134706416476340),(731,136355885252788),(739,1884247),(743,8966176093294126874824),(745,37783396411922745173442592),(747,299615645240530850851462701088),(749,7708187196958688130282974519984208),(750,1020099166546597742856454406176),(753,136905372631213),(754,18136064199188913963876366),(764,14351864145614343323654),(765,977399323082367033),(766,14499438098204019736582),(767,14315123789751604543522),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,11585037196439035723823),(772,3023169),(773,1094503917571252442),(774,3547451),(775,309519165923766794971811274812),(776,14499591230488700059682),(777,3350793),(778,37783396411922195417628704),(779,3449113),(780,3547417),(781,3416349),(782,9187564043773251289260),(783,3383583),(787,3514655),(788,1950141653927059470),(789,2150183021712667094620374800023562),(790,2676407964344470192688414354987315286564790331),(791,14499591248083033849922),(792,3187015),(793,3186983),(794,990912324880752787),(795,14647165200672710262850),(796,1080993112984207494),(797,3350823),(798,5050916748228279694518374927663136),(800,3350827),(801,6510814431904284138174343830298638),(802,1117012562409168989),(803,279803768576604364068803043350),(804,3481903),(806,34155991687194967395319822),(807,11806479192865622130736),(808,7160225445169943149278860122120266),(809,2329486767356351424437063343924869841002446768916767563810),(810,1292586425543950368),(811,16644276252),(812,794830952076856124832513220634),(813,14206428078128464511811598),(814,9187527986388124172342),(815,119859653066785),(816,309519165923766777377276010522),(817,7084391982655930638369),(823,3547457),(824,14942313105852063088706),(825,111234162421339913628229664),(826,1035908187906162790),(827,1089951383434608754),(828,1080944184179867760),(829,810742502202245148),(830,15052993570294320398402),(831,1116972981198831736),(834,29319845736439718850330655),(836,1121528813870096557),(837,3023183),(839,3481935),(840,3514703),(842,282280555275775397087943393298),(843,118761685377159),(844,264946977058590268120166260767),(846,2892119),(847,786519),(848,12802603372845937917984),(849,2842911),(851,1121529911972421813),(853,129208119345182),(857,1044962122311319752),(858,1418702609883955260),(860,1121530463808970968),(863,8412692696392130568246),(864,1121514518809747640),(867,2974017),(868,32644945066125572801159182),(869,264948790484262715057731133471),(872,8117414164280642871450),(873,1117026313418997970),(877,3481963),(878,32342381650910976496230442),(881,297140974714950986839901093940),(882,1121529913046376658),(883,1085489020191482032),(884,34156139261156903793066016),(885,1562766664964194318),(886,133605831188693),(888,37783212016548400826384464),(889,133605831123122),(893,3383659),(894,85772108308513),(896,684627416971264024),(897,66499000473371151367766155),(914,1508723469435748366),(915,6494033124652764741768),(920,1121524407836917814),(921,981870484633411611),(923,7121285486749087408281),(929,10469998625),(930,1085496168627699916),(931,1925150),(948,1950162546862784544),(949,1121528814205984976),(951,80273610948662),(953,837768498281513018),(955,864771402066083904),(958,80273610948686),(959,1002758937318736161087940681743),(960,136349642924089),(962,981864992377716826),(964,80273610948704),(965,601710496101949714401468047386),(967,123617277192009961460531234),(969,1914091971287842864),(971,106692315775975039995224123),(973,12885745728),(975,2974049),(976,98967590600828),(978,106695673542787255820214286),(979,10551785325185745502233),(982,10551893420373096783894),(984,9187573052624927908041),(985,74962366992199753001500882),(986,83573018345611),(987,1026919682631098536),(988,1121528814071316649),(989,1121515068766748853),(991,1855536378965327952),(1011,1085492866602918065),(1027,132504037572785),(1055,15369650290),(1057,111225344855148633803726895),(1059,279807093454708262015361998880),(1062,16242098231),(1063,34156139369260889183739936),(1064,1753212),(1075,98967590600800),(1084,34155991763780352463994912),(1086,1080962878159519856),(1093,15705358442),(1094,16108011632),(1095,1982694),(1096,2031846),(1107,12322934001327489499206),(1108,125359158403281),(1109,19647258394216945615552526),(1110,1445673074652561430),(1111,96718234826095207838384153),(1112,10551947470165694996502),(1113,19647110820264355939139598),(1114,837722313356206107),(1115,1094503917638443206),(1116,1026940026482163865),(1117,3383599),(1118,12986944725439260139551),(1119,2892063),(1120,104576695564622343550132250),(1121,279805884528888647386187292704),(1122,614091710584585833374241325254),(1123,1026940026280878283),(1124,32644945066126123295170586),(1125,584376615431939793531317059724),(1126,3547423),(1127,9039999100585275711690),(1128,309519165923712734181814820878),(1129,11806425149669892284448),(1130,119853277749278),(1131,8412683683694915035271),(1132,10551947470165694996494),(1133,86441775180659589822799886),(1134,109962371203209),(1135,2031703),(1136,2031830),(1137,105563317608481),(1138,1094477525801844870),(1139,1117026313418776754),(1140,102266997989522),(1141,118211527385238),(1142,10551974489564368805902),(1143,8855419025868774957083),(1144,2629947),(1145,309514328670813196232205615135),(1146,1121523864993988761),(1147,3121505),(1148,1715924790516776992),(1149,12952387614),(1150,32342344752912628957028366),(1151,130306826453197),(1152,3514721),(1153,11843318655411913613344),(1154,1445708812874547232),(1155,24181431311148993462222862),(1156,1364634672860545038),(1157,3121473),(1158,707150362641645626),(1159,3383643),(1160,2892123),(1161,27808651491857247890653210),(1162,3416379),(1163,2580767),(1164,3121499),(1165,80273610948732),(1166,539769061058762446553242501160),(1167,1094495120471548102),(1168,19647258394225192422604814),(1169,5050916748228279694518374927433757),(1170,2031694),(1171,117658147283078),(1172,12885614656),(1173,14362869824),(1174,1753118),(1175,3547439),(1176,9150566947541339070491),(1177,3416445),(1178,1121530462063755417),(1179,4612122915974116933661),(1180,16644751456),(1181,14315123807345938333762),(1182,16643448862),(1183,2031646),(1184,16309330098),(1185,1589797059895312398),(1186,29319845722916825407553568),(1187,136355683762240),(1188,16644571200),(1189,2031712),(1190,1094504467595583658),(1191,3383631),(1192,2892111),(1193,29319698112943135964528654),(1194,3416411),(1195,2744607),(1196,1121528813870317752),(1197,20771215915288153484462613428554760226),(1198,85766269542459),(1199,8929061886975671803965),(1200,8412701696994047139994),(1201,8928926761944420720733),(1202,23878056036510077672480790),(1203,1035930179346415643),(1204,837719562094108699),(1205,3481969),(1206,14631010397),(1207,131957301846188),(1208,972895730300936330),(1209,792727553399939208),(1210,3023211),(1211,8412701700842472407194),(1212,37783211921949166198521888),(1213,3121515),(1214,130307833077932),(1215,19647258443769736931311642),(1216,1053911039865626720),(1217,2028404384168011861222355525255174),(1218,2170465435547780508135207559380998),(1219,11142315338119445266446),(1220,3121521),(1221,14020088508102268911676),(1222,1116976274834137143),(1223,9150422825756194070571),(1224,129207784136843),(1225,1711498158918238268),(1226,129207784038539),(1227,8117490718327281238164),(1228,3416427),(1229,1094495120404332698),(1230,13577366650333239574576),(1231,7084252354570109820987),(1232,118211594215559),(1233,1026942225639637192),(1234,8412710711340798976150),(1235,68916926151810173283926151),(1236,9187568547375831777492),(1237,874060931337305936670510252112),(1238,75264635363109006095352008),(1239,75264524655623515829674192),(1240,58337054090517623562469515),(1241,1121529363693240532),(1242,684609272277508120),(1243,1094495120471548054),(1244,1040449725516537879),(1245,1094498968963555482),(1246,136905573990569),(1247,118211594494102),(1248,995408229403050120),(1249,9150494881151275843638),(1250,120410617782426),(1251,27808651491856696322809878),(1252,1292566082363932698),(1253,1053963273782313164),(1254,11806479192865420607517),(1255,73752592532275843088703636),(1256,1085497268139204777),(1257,34155733486843123370377230),(1258,13356005721448725102666),(1259,869298643206905910),(1260,1121528813870252208),(1261,12986944727638752886807),(1262,32342344752912630030786589),(1263,66196547657538609962229900),(1264,1292586425275514912),(1265,29319698112917294823981070),(1266,10551803340134145040406),(1267,12765709902292852490266),(1268,1562802403186245664),(1269,29319845736440270149648410),(1270,13577348635934797078569),(1271,1117026313418735794),(1272,1589814654229102662),(1273,29319698112943136233275424),(1274,29319698112917294823981078),(1275,13577312604388730871887),(1276,118211594469399),(1277,86441553765684210439544854),(1278,7453250304037310546059),(1279,12987052816778052313120),(1280,309519165923820841466545766479),(1281,123616834470152191827386402),(1282,10551929453568162258958),(1283,1873550777474809888),(1284,55617266144289887205113992),(1285,6789122479188201341063),(1286,1878069771875614780),(1287,118211594018951),(1288,1085473625686343840),(1289,1035946675981140168),(1290,1589788262728417302),(1291,1026942225639629000),(1292,1022604971449958754996294475818),(1293,118761685926023),(1294,1121529913046393045),(1295,1085496168627699915),(1296,11806749441829015871520),(1297,1508768004824694864),(1298,111228259463236327041671215),(1299,1562802403186180128),(1300,75264598474127207284015278),(1301,37782510941182860168790047),(1302,1585386372356341792),(1303,240188176272891670370858786847),(1304,94904624852840169098043423),(1305,16175112368),(1306,1121523315976634537),(1307,105557411618831),(1308,1062978719844090060),(1309,1085495067505270953),(1310,12765561280205473407007),(1311,1058466873409683661),(1312,986403780672577675),(1313,27808651527870649867649046),(1314,60147454136610015368790030),(1315,1080993118353596618),(1316,106114953125942),(1317,118761684787223),(1318,123615100291544634567647238),(1319,1878069771875745852),(1320,1117020815256895700),(1321,120960977551387),(1322,1121529912375124149),(1323,103916332540050),(1324,9187564043226314358984),(1325,136903694680181),(1326,136903694131257),(1327,27808651491856696255627278),(1328,34155991687204313848217632),(1329,544757697290793403921059741836),(1330,118211594076231),(1331,309519165923789313519502458912),(1332,827042477460455760500823244872),(1333,856727050777944906106353082427),(1334,1026942225236975816),(1335,9150639005139001606187),(1336,11806353092076122865689),(1337,1094503367077224661),(1338,118761684885575),(1339,34155991763778153507848224),(1340,8929206035155875692742),(1341,1085494518957662409),(1342,1558361475721682970),(1343,1121523315976626377),(1344,8966203116541158547657),(1345,37783211944481459865616416),(1346,132506990485680),(1347,1085496717980950733),(1348,68915893012521213693763723),(1349,7674768884197953224840),(1350,297137347494716228791800496162),(1351,37783211944482009621430304),(1352,1445708812874612768),(1353,1121530463808970936),(1354,73450582456301171074187318),(1355,8966104026352293486731),(1356,34156139369260888915304480),(1357,23878388113937700028153887),(1358,127008761258150),(1359,136355885252797),(1360,4888498983036249122987287347724319),(1361,1040450275608019079),(1362,29319845686869884500394006),(1363,95661135749135),(1364,792729752825872427),(1365,8929264583050610270409),(1366,12765561280206480253002),(1367,9187568547375831777481),(1368,1026942225773822109),(1369,160949132097932087276167487502),(1370,37782916796570231252451357),(1371,1044962122310992040),(1372,1094495670428213395),(1373,1089990971155439762),(1374,9187523510829668040878),(1375,195614173281016867888986054670),(1376,1121521666105204940),(1377,1121523315305160857),(1378,1044962122311344342),(1379,1121521666105114777),(1380,75264561580636860640370904),(1381,13356005721448725102634),(1382,7708108006276379231926934898696224),(1383,1121523865061171353),(1384,9187564043226314375342),(1385,11806479192865622130720),(1386,14905509701243808317480),(1387,98967590600758),(1388,11806479192865622065184),(1389,7121294487350735511648),(1390,127006881423459),(1391,134706416484541),(1392,5050854819189338533401534304747552),(1393,5050854819189338528897934677377056),(1394,309514329630174497402702397472),(1395,1508759207657799712),(1396,1589832797848731696),(1397,579421830450969560498385149984),(1398,72846340947973834312122568),(1399,1121523865061171369),(1400,1121529363625943209),(1401,9187568547375093317812),(1402,74962256293718159831400582),(1403,8966144560948835467414),(1404,53332555817038),(1405,53332555817014),(1406,16644784218),(1407,12986944727089064362016),(1408,1094503917571096746),(1409,14020088505352482938909),(1410,11806479192865420779552),(1411,114859759342597481028821024),(1412,117269494144196338226946082),(1413,122407096840658888262115334),(1414,11806208973589042167833),(1415,122105197422654854925770786),(1416,963141229284086599958348816394),(1417,133605831155925),(1418,1094503917571219669),(1419,120960977551507),(1420,29319845736440270149992480),(1421,34155733468823776722681870),(1422,3624149017),(1423,8597119583838906024076),(1424,1121523863249158325),(1425,7084387477404552478753),(1426,15436611648),(1427,1121529913046163637),(1428,1855536378965327904),(1429,869296444452053046),(1430,842259452384034912),(1431,98416425255046),(1432,106115288629401),(1433,1094498968359354514),(1434,14020088509751536091181),(1435,313095503287772796658436997838349655072794),(1436,1094498968963571890),(1437,16616688737389691836617105506075492358),(1438,8966135553749580988562),(1439,70730278001252019729522835),(1440,1040455772025503878),(1441,9187564043226314383574),(1442,1562793056464879630),(1443,127008760782983),(1444,1040450275608436886),(1445,1121528813870399654),(1446,11585118260682304167978),(1447,1121528814205796553),(1448,129207784546474),(1449,1884238),(1450,1884256),(1451,702630267789516861),(1452,7674768869354546372744),(1453,1884374),(1454,981868288160776225),(1455,1914091971288039472),(1456,12987070831177165439005),(1457,160949132097932079029763121166),(1458,131947905556534),(1459,14631485530),(1460,98967590600734),(1461,12765628834200420999194),(1462,1085496168627437740),(1463,1094503917571063974),(1464,1094503917638443174),(1465,995415378779332754),(1466,1053911039865626654),(1467,7674566196924746129544),(1468,12322906976431257542726),(1469,12322906976431257542670),(1470,8966153565944704819334),(1471,1053962723422060682),(1472,972895731106119826),(1473,13355924648408021327914),(1474,124806650757288),(1475,990912328102027403),(1476,1058466873409249419),(1477,12987016787981905813536),(1478,7969898751338826875028),(1479,7969898769480768733332),(1480,8966144564796388343986),(1481,1121528814205984944),(1482,981843547941068830),(1483,12765628834750780792858),(1484,69521389070625237620064456),(1485,1026919682631073959),(1486,990912328639144093),(1487,13355929156955920621615),(1488,111229772150293016527626270),(1489,1094503917571219657),(1490,1121523315976298665),(1491,61057653761021002545733686),(1492,1099011914909573335),(1493,1094495120471548039),(1494,1012654900665982928595003260938),(1495,990912328102273181),(1496,869293696008683550),(1497,1058466323049701515),(1498,37783101309053563100954672),(1499,8412710711340798935190),(1500,136903225057464),(1501,1080993118353236138),(1502,698140964632444958),(1503,16644882462),(1504,15435489310),(1505,1884190),(1506,1094495120404078731),(1507,810742502202212376),(1508,98967590600782),(1509,86446239585456102966550542),(1510,9187564043226314031272),(1511,119853948862539),(1512,264946977058585753522872246294),(1513,117657944973335),(1514,1035926881885814886),(1515,225322920576877649162462814222),(1516,1094495120404390089),(1517,1094502817254269082),(1518,279803768724178316658479456278),(1519,12322780866295170981919),(1520,7969961829223145488518),(1521,6442835983),(1522,11806425149670160719904),(1523,11806208974138932191257),(1524,1121523315305357481),(1525,1121498024188764299),(1526,65894279435249244284600468),(1527,109412398870107956040917039),(1528,102266662445195),(1529,972895731106341011),(1530,106114953126000),(1531,1121529912375050421),(1532,117653516066849),(1533,123315045737123898500644930),(1534,1058470171944280203),(1535,1121529912375025817),(1536,6936696433977169445003),(1537,851283145185796126),(1538,8375664068916520566918),(1539,2069018727022511956627962493747206),(1540,8560329705971848167591),(1541,1080992561818869838),(1542,185597648401942055595562806116355001832696489674276895),(1543,1085496168627544240),(1544,1053962166686457949),(1545,126456722620471),(1546,1121529913448792245),(1547,12885540897),(1548,1562817797959811164),(1549,1116958684795641889),(1550,1026919682966642856),(1551,1049464069583937707),(1552,1089996466230231208),(1553,1982494),(1554,1884275),(1555,6862891410292029530143),(1556,8892353066758370107560),(1557,8855491099955487432747),(1558,2031740),(1559,13577857608662649528350),(1560,102258474082319),(1561,10551974491763392094230),(1562,16644522042),(1563,8855301930079440609313),(1564,864774697848676383),(1565,86446239720561344015237151),(1566,83569393803297),(1567,16644964464),(1568,15436283928),(1569,981883686357368922),(1570,9150422813660022513722),(1571,1116978477548707933),(1572,85768417288270),(1573,1080949679992873053),(1574,12987070831177367224352),(1575,131957099700302),(1576,14020606488578863251516),(1577,264946977058585738679398121486),(1578,465519862336850895076083253388),(1579,1121528813870252225),(1580,106115221528733),(1581,8043649714780571410522),(1582,75264487757631218289139880),(1583,2535581004225146087821917471105046),(1584,1393951761447932819056810514858050677622644758),(1585,981886981669904411),(1586,121510666338513),(1587,614087779804563917889633746976),(1588,1117012018358452376),(1589,6493974575107688980616),(1590,46849454574777929994330134),(1591,8412584596254762442891),(1592,15975236178043704958998),(1593,1058470170803527819),(1594,86446239720557494717898774),(1595,1085496168560468137),(1596,564558995374124356240726499467),(1597,62870636657588968335949958),(1598,869298094524858417),(1599,8855401009271242760281),(1600,19647258425742143007178777),(1601,1094495670428688538),(1602,15436030048),(1603,1094495670428688586),(1604,11584825526706189361181),(1605,11585118260681968443421),(1606,1117026313419071698),(1607,15827815375332908326944),(1608,1094496219781808306),(1609,114852565058373787260248124),(1610,13614206068893428342816),(1611,36574175408367542557073440),(1612,6789108968389319221384),(1613,6936682921528952782988),(1614,1035933474257379361),(1615,7084207325725359611937),(1616,7674638254519522279564),(1617,126458467917914),(1618,864776896872423488),(1620,1117026308049682566),(1621,133605830647955),(1622,8486497687635838517448),(1623,12766200791903456444442),(1624,1035933475532447777),(1625,1094498969097814220),(1626,10552217697139460145183),(1627,1032515439619671655611617468447),(1628,1053963273782313099),(1630,990912328303599755),(1631,13577312604388730609711),(1632,990912328639283339),(1633,616566985868164852638690050200),(1634,972895731106586825),(1635,1414215499172503602),(1636,594267437744877703247732015136),(1637,12766200861174904094746),(1638,128657693294795),(1639,1032514536947242088814227193882),(1640,284378989985798848779419333305396402693296112412147744),(1641,12765561280206010277919),(1643,15436824666),(1644,16644915306),(1645,38882454405717718983980421916605538326),(1646,1053947873034772511),(1647,981890278393331745),(1648,594281949061075163750039519291),(1649,128655746220065),(1650,72846414703417783187095607),(1651,15237492540627860709402),(1652,104883465517562278070419516),(1653,1035933477612822561),(1654,8633941001194523336737),(1655,65893541155619142090842160),(1656,318540520795415698990043050689646635122720),(1657,14832845001),(1658,9187573055923462799541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568486,get4 s2568486 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568486 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b441788150361 0x98413c8aa1000e 0x23c456941b18ae6 0xa2c16c88f1860a) (w 0x10fc225859d0bd6 0x6c42c183e7099a 0x4ec3c58c0d0b9a 0xf0430585890e8e)) (q (w 0x1d1c1e041b1863a 0x1e2c0c68b548f17 0x6c61e0860b0362 0x1884208895519a5) (w 0x1e2e00385251426 0x6c41e0860b1649 0x1b9e1f386e68363 0x6c466b4aa19732))) (q (q (w 0x1a0d8c3c10c16 0x138c64643c180f6 0x26bc2608c649733 0xf342d78bf6981b) (w 0x133437383cd84fa 0x24fc60684e90dda 0x1a3adc1b10eb6 0x72c3024bf7867a)) (q (w 0xc8435e82570006 0x24bc30686db063e 0x244c0d284ef038e 0x83c36586a90d4a) (w 0x1c1dc8b9700f6 0x249409d833d19b2 0xe2c484b709fe 0xf9c0d2c3ed0a71)))) (q (q (q (w 0x13a437684cd06de 0x1b9a001ccf30006 0x14e626684ef850e 0x2f52489c4e90dda) (w 0x30344894c658b92 0x1d6c00184fd191b 0x182c5df475b8362 0xf345504bbf8eb6)) (q (w 0x182c0d88cf3177e 0x182c44843cd8eb6 0x2d525dfc75b1543 0x32ee3ad8ca78c16) (w 0x1e2e25b833d0f15 0x13342f583ed119d 0x310421f8a6d05ee 0x2d4c3c5818b1426))) (q (q (w 0xf345df84fd1976 0x1d6c30581b119e6 0x2c060846a879b 0x215c6468afc88d7) (w 0x1d6c3058cd68eb7 0x32ca0d8c1b1079a 0x30b460686e709d2 0x2334292800704f2)) (q (w 0x6344448ccb0d52 0x1d9c431813b1026 0xf3625b8873107a 0x1d6e44985c90fbd) (w 0x6c41e6878b8c16 0x11ae23588e8879b 0x3232467c1b11859 0x11ac2f54bbf9112))))) (q (q (q (q (w 0x11ae21f844b0b3a 0x233c5df860b0a72 0xbf467981b1079a 0xf362c482948363) (w 0x119c4a7837516f1 0x183c4c584110dde 0x30fc66c8539880a 0x33a424a48cf9296)) (q (w 0x2a3224ac93f19b2 0xe6c0f685db0f3a 0x1bbc26c8575133a 0x155c18086ad0daa) (w 0xc7c190840509fe 0x252c4488c3f19b2 0x6c425b8925119e 0x1abc5c548cf95fa))) (q (q (w 0x233e55088ce977f 0xc12646c39b1519 0x1834667830719a2 0x23dc5c586b70d5e) (w 0x100c34a4cb39716 0x240424e84dd1977 0x332e332866d121e 0x2b6458381e90b51)) (q (w 0x74421b8ccb15a6 0x17d42ac855b0772 0x100465d45598bee 0x127426e85a98862) (w 0x1bbc37b890f1202 0x7461dc81d10ab2 0x136423b81ed1919 0x101435686d5133a)))) (q (q (q (w 0x202c40285570602 0xc843ba87ff101a 0xc120f6c31d063e 0x22c40e8860d015a) (w 0x32dc0c686a90c42 0x21ec3b08a6b0276 0x14e440685890f2a 0x196465941d188a6)) (q (w 0x202c3af813b031a 0x14e62c48791112a 0x14fc23b837515b9 0x253c37d896b16f2) (w 0x155c20286ef0dea 0x14e22acc3b91316 0x338414a81d183a2 0x114c27f860b03da))) (q (q (w 0x17340d88589096e 0x30447441ed919e 0x155c60c8b96852b 0x4840b1809e8a73) (w 0x3fc1ff870d032a 0xb64130807101ba 0x236c45884db09ba 0x18843578ad315b2)) (q (w 0xc7409d8cb70cb2 0x20b43ff8751182e 0x7446704163896e 0x291a0e8c5cd08a6) (w 0x13341f08a130b26 0x74432cccf30896 0x233c0f684cf02c6 0x26b20e8c4b70362)))))) (q (q (q (q (q (w 0x233c0e886f589fa 0x7460d88cf303da 0x1e464c58919172d 0x1b8a48cc2070aa1) (w 0x10dc266837907a2 0x18b437686990a72 0x162425b84e91016 0x203420288090ffa)) (q (w 0xde63a6813b100a 0xde437a81b10cb1 0x58c0e8831d063e 0x114c0f684cf19e6) (w 0x58e46785cd0362 0x16620e8c9150921 0x31820f6c5e70a0e 0x1c343e4837981c6))) (q (q (w 0x20b44178751106a 0x15844ba8ba0886f 0x1d843ab875f0aae 0x18340f1859a8923) (w 0x2e5c36586a909c6 0x336a0f1c13b0772 0x1f5c202818b01c6 0x78c44a886b0e32)) (q (w 0x179c17b84370922 0x31620f1c5890bd6 0x2f2421b865985ee 0x9ec5678024886f) (w 0x28c2248cb690922 0x1f64354860d05a6 0xee429c8b9714be 0x2f72365c07b0276)))) (q (q (q (w 0x1c624bac18b01c6 0x543eb89750cb2 0x1244365889510d6 0x13341f383ef086e) (w 0x78c2d1844b0b5a 0x114c19e80070332 0x133c5f48589096e 0x2dd43b0401599e6)) (q (w 0x6c4305801483c7 0x334a00ac8cf02c6 0x58e3a88c0b1832 0x4ec44585391119) (w 0x164c2a681631786 0x1bd42d18a130822 0x11ac1b983ed07c2 0xbf425b801519e6))) (q (q (w 0x5646784fd0362 0x2e2a0b1c1ed08cd 0x10cc37b890119be 0x20ac25b88530c16) (w 0x10de00a81b110ba 0x9ac13489190161 0x24cc56c8ad30866 0x1abc2e4866f0c1a)) (q (w 0x217442a84dd0d6e 0xfb466f8803063a 0x284c21f8a6d099a 0x216442b8589096e) (w 0x214c2028cf3086e 0x6c400a885d1056 0x234417b8c7c886f 0x1d540c5807b0e22))))) (q (q (q (q (w 0x316c202833d000e 0x26ac5c5818117d2 0x12dc305885b0aae 0x101426788cf086e) (w 0x5442e882b10a6 0x5466b44378362 0x289c51e4015886e 0xee43b38437831a)) (q (w 0x21cc30584051132 0x204c431883d096e 0x11ae0d88015113e 0x10142088a2f0ecd) (w 0x12dc67988731426 0x227c409883d10c6 0x11ae23581b1002a 0xdec248c07b17ed))) (q (q (w 0x1d9c51e86a50d1e 0x21cc30588990772 0x6c444f8863096e 0x1d6c2358015107a) (w 0x9846774015802a 0x20b41e684710732 0x111426683e7096e 0x201a0d8c60b002a)) (q (w 0x13341f3839905fa 0x33821e6c015088a 0x6c41e6846b8c5a 0x11c42c484b708a6) (w 0x281a0d8c0150c16 0x21c43b28cb7031a 0x260443643cd9022 0x18b665188608a73)))) (q (q (q (w 0x1d4460b8cb7140d 0xbf463346598ffe 0x12dc1e68c851962 0x6c400a862d08e2) (w 0x20b432c882a879b 0x1c4c0c48aea8c5b 0xe6232cc8050eae 0x19644718cf104c2)) (q (w 0x335c25b84710c5a 0x12dc229862d08d6 0x13341f384710b12 0xf3424681b1088a) (w 0xb2c058446b802a 0x7a411a89190606 0x18344998ad30bee 0x1adc35784f50cde))) (q (q (w 0xc7426d8945151e 0x62464087ce8163 0x1d5c389831d0276 0x13d62468853100a) (w 0x11c41f083ed0161 0x13d44718b25096e 0x6c41e6848d08d6 0x5422284cd0b12)) (q (w 0x1c29c85608163 0x2d54435833d135e 0x28f435286db1296 0x21ac1dc84b70eae) (w 0xf9c1b78853105a 0x24fa0d8c445099a 0x1efa001c0b10006 0x12542ab84050602))))))) (q (q (q (q (q (q (w 0x24940018c3f19b2 0x5423880b10362 0x1582001cafd096e 0x38c3e443018aae) (w 0x136c35b88cd02f2 0x1c343a8818b0276 0x1f621e6c471096e 0x22543b0887b06f2)) (q (w 0x25d43af43798e36 0x1bec18087190fae 0xde420284d90d5a 0x13bc2c4833d000e) (w 0x11c425b8453079a 0x12340d88445099a 0x1c2e48c3a86f3 0xf364d7833d10b2))) (q (q (w 0x1f34235c97517ed 0x1adc46683cd10ba 0x1c443aa818b09b6 0xc24683791056) (w 0x11c417e84b70362 0x111426683e706de 0x2172001c0b1002a 0xa0d8c82b080a)) (q (w 0x62c3b04379994e 0x7ec23743cd8e36 0x104450780dd092b 0x62c4f58b37008e) (w 0x310409d8199080a 0xf9c2778747111a 0x11c42468b5307de 0x22441bc8cd7096e)))) (q (q (q (w 0x111426784cd0c16 0xe0588003002a 0x1d5a058c3b913a9 0x28f21bcc8530a4a) (w 0x30b2277c18d13d2 0x62c4f444f58006 0xee425b8767147a 0x11c441e88631132)) (q (w 0x13d43c5848d0e42 0xe00a800310e6 0x2ada00ac38311ad 0x13d627b81bf09f2) (w 0x2e2a292cced10d5 0x33644a583b90ca2 0x6143ab4561987e 0x6160c888050e6a))) (q (q (w 0x11a459980c10b41 0x18b613c82a68323 0x194606880f5023d 0x19663a884050ec1) (w 0x1b2e46986091449 0x1b722d3c90f0b4d 0x145c4fb478b841e 0x21663c0834e8f7f)) (q (w 0x1f622b3c5671079 0x2f92467c71b05be 0x302c2f848d79216 0x13341b789ae9233) (w 0x25166798445092e 0x30d24c0cbf31701 0x30324d5c003067e 0x26ae4d584fd89fa))))) (q (q (q (q (w 0x2c2a4d6c0f71545 0x31d40bd8b0f01c2 0x1adc33788cd069e 0x3114174832509b6) (w 0x1fac38387f90ba6 0x1f8c3f0874b1862 0x1472174c7710fda 0x22ec129892500f6)) (q (w 0x25c42c856f0cca 0x324228ec18104c2 0x14743738373087e 0x260228ec315040e) (w 0x1f9c3738373087e 0x13d44a4851d052e 0x654003815902be 0xc25b819505d2))) (q (q (w 0x133c27e8cf30302 0x2c2214bc9ab000e 0xa5c57e42e9960e 0x136c4a5429789fa) (w 0x251228ec64b1202 0x111426683e7032a 0x303214bc4cf052e 0x187c61686ad145a)) (q (w 0x1ec0ca872111da 0x21cc3ef833f0f82 0x222441e87fb0ece 0xc25b8181052e) (w 0x1b9c5604297899e 0x1f0c2df87f9181a 0x1d2a2b7c7ef04f2 0xc2b747c1831a)))) (q (q (q (w 0xc61a456f867e 0x26bc45484fc8fdf 0x100c318837e9113 0xfe41fe8b0901c2) (w 0x23344a788590f5a 0x136c35b86ad0cde 0x1db403d87050902 0x10fc5f646318fa2)) (q (w 0x2b5c06e80d508d2 0x98413f82851166 0x5a403181ac90b3 0x269c22686ed083a) (w 0x176442c86e706e6 0x21662df8cf308e2 0x1eb41fe80dd14c9 0x1ab420888cd129e))) (q (q (w 0x216426d8b190d6e 0x16fc18b83250c62 0x49c1dc84530ba6 0x1c03d8cd918a6) (w 0x16a426d4631896e 0x1a3c356849d07f2 0x1884312861f12aa 0x11b42088a448b53)) (q (w 0x24cc174485988d2 0x1adc35782550cde 0x216423884db0a3a 0x1eb406e82d50586) (w 0x209444187dd0b52 0x4e409a86310f3a 0x1ec66c83b918a6 0x16242298925127e)))))) (q (q (q (q (q (w 0x1c4a584f509fe 0x12dc267856f052e 0x251214bcc2d1292 0x111424684cd07ce) (w 0xa5e14b82e989fa 0xa5c42b888915f9 0x1f843e087ea852f 0x13f60c6893e89eb)) (q (w 0xa5c28ec94b1292 0x33cc0d2429785d2 0x1bb4266836f07ce 0x1b9a0d2c29709d2) (w 0x13a437684cd04f2 0x104458c456f852e 0xf9c67287c28b53 0x13a43768003099a))) (q (q (w 0x233465a4631852e 0x1ec354847110b2 0x1f065e1849d1632 0x16642ef87e70b0d) (w 0x1f042088a130b42 0x2d54274888b0772 0x2c9c25b800716a6 0xfb41f3836f19e6)) (q (w 0x1bb40d28631099a 0x6962b7829709d2 0x32745e1818d0f35 0xa5c0d2856f96aa) (w 0x1fba0d2c29719ae 0x18c60d282978676 0x69431882e91225 0x17c44f685a4834b)))) (q (q (q (w 0x25ac36d86ef0162 0x127419386a5121e 0xba62ab83b90c1e 0x1b5437785db08ed) (w 0x155c36686fb1202 0x2e6405845a5880a 0xba420887eb0b4a 0x1fec3f087f50ff2)) (q (w 0x13fc25b87e50fe6 0x169609e81ac85d3 0x2cb2174c33f05d1 0x13f42b045db8cc6) (w 0x12dc492894b1292 0xee458d4561834a 0x24fc03d8cd9187e 0x24944a5894909fa))) (q (q (w 0xba4003856108e2 0x2252174c003034a 0xd1c4ce44fd880a 0x1bec48086d51716) (w 0x1b521a3c4050d9a 0x84c4ce804b19ce 0x71c35e86411406 0xc941a389d50a86)) (q (w 0x15642ab8405064e 0x1f843fa87eb0772 0x1f943f987ed0ff6 0x150e12784ff0ee2) (w 0x21b4058897b1315 0x4922b0c87310d6 0x302c2a04631807a 0x2392331c83d106a))))) (q (q (q (q (w 0x145235ec5a11436 0x150a3cdc38703b2 0xc2c484b7067e 0xd1c5da4543834a) (w 0x1c0588267080a 0x1fec3f087f50fd6 0xc521a3c7e50fe6 0x2e04007813d0452)) (q (w 0x5a23e0cb851586 0x43408480f5180a 0xfbc3e081bb05f6 0x17bc2258595099a) (w 0x286c233850702c6 0x138c1a386a708d2 0xc0d284cf0a86 0x22ba086c2e9096e))) (q (q (w 0x1f2438681931522 0x58e41687ff106e 0x17ec05886c711a5 0x21cc435880510da) (w 0x16560a085a48327 0xff41fd83b909f9 0x1d840f1884689fb 0x13f403d8a370ece)) (q (w 0x64c26d86ad129e 0x3154237818106ea 0x1696238816301f2 0x8e40dd80431381) (w 0xa6c04083150452 0x1c2ca85a5001e 0x123435384e3096e 0x20627b8ac107de)))) (q (q (q (w 0x1d820acc1590135 0x1eb43b3875f0162 0x1adc35688cd0df6 0x31540c0819309b6) (w 0x9c003816302b2 0xe1c507846f01ba 0x22a41f780810016 0x434238848d1582)) (q (w 0xd1c27b8cf30d4e 0x133c174854309c6 0x20625b8003034a 0x141c5c28beb08d9) (w 0x2c62f389bd0bd6 0x1f5c44a89750e31 0x1b74435875f021b 0x11c424681630327))) (q (q (w 0x1c10382190162 0x138c2ca81ad062a 0x17ac0e082fa8163 0x56418a8229137a) (w 0x2a8c34b80f7004e 0x149426d41598012 0x14e4439423990d6 0x149447184da8a4b)) (q (w 0x1ab411c83b90a7e 0x127c352890f0db6 0x81c0c94239824e 0x12340b18239062a) (w 0x2c4003815908e2 0x164c26683e707de 0x1044212843f0b2e 0x150c27183470102)))))))) (q (q (q (q (q (q (q (w 0xc0d284cf05d2 0x4346574081896e 0x305c5f240b1972e 0x1eac62886f90cde) (w 0x28a086c7ff106e 0xa240ff84cd07ce 0x14ac4de85ef0896 0x204c5f2889e82b3)) (q (w 0x11840f985128327 0x2a3c2d1859d0bd2 0x136c35b866f0326 0x14ac18b830b11c6) (w 0x58c2b0848d08e2 0xc5c0ac8471091a 0x2e14003815f02ce 0xd1c0408331065e))) (q (q (w 0xc0d284cf09c6 0x2062a182e9096e 0x1b54591848d06c9 0x10142ab899d108e) (w 0x1fac00383b904ce 0x1fcc3fd87e10fea 0x4f43be41598fca 0x168c48c41f38282)) (q (w 0xb6436b85eb1266 0x2af428b86cb144a 0x1eac41b8c0b0ffe 0x8e646b898a83ff) (w 0x20f44168c1703fd 0x1a2c1fe41ff896e 0x2d0428b83750aee 0xee4133807b157a)))) (q (q (q (w 0x201443687570a4a 0x1dda1a3c00710d6 0x4f42ed86791186 0x6a418a43658282) (w 0x158635e88e5084a 0x20343ec82cd069d 0x11dc406459790f2 0x30bc0c68cdd1026)) (q (w 0x24bc36a82550b2e 0x13f4349894f0cde 0x934030826100e2 0xd942b080110432) (w 0x2d0451a851706ea 0xfbc1f68347157a 0x12dc0ac81ff164e 0x14521a3c00706de))) (q (q (w 0xd1c004838712e2 0x4844ba8700868f 0x21f40098ad70bc2 0x11944338c030022) (w 0x2d0451a85a10b36 0x2c9c0038abd0616 0x14ac28843658662 0x241c3800d12e2)) (q (w 0x594198815f06ca 0x2c9c1b781ff068e 0x2d8a0afc4b702b2 0x1d5c389826700f6) (w 0x20143e7886d0bf6 0xd1e07187ac83ff 0xd963ec87610e36 0x1c40ff8ae709f9))))) (q (q (q (q (w 0x239462a80610302 0x168414d8311061e 0x58c5a0837508c2 0x12342388b27000e) (w 0x1c4c0c481fe861f 0x2c20ffc8050eae 0x7fc47184db1222 0x2c62388163024e)) (q (w 0xa453b82611381 0x143428a8b470a2e 0x1adc4668365080a 0x31540c081ff09b6) (w 0xe1c00381630162 0xfbc25b830f0016 0x2c62468471164e 0xd945f2898b1015))) (q (q (w 0x19bc46689330326 0x238c26d86b70d5e 0x1234238800703fe 0x57c0588317021a) (w 0x20437684cd02b2 0xc25b82e90a86 0x2060d28ccd099e 0x211a058c9011715)) (q (w 0x214c19f87af19be 0x200c42d885d0aae 0x20441588630fd2 0x2060d28003096e) (w 0x3dc24b410d852e 0x2b3c36a87be82b3 0x274c383894f08e2 0x1d2c618897506f6)))) (q (q (q (w 0xcf400387c30fca 0x1fd43f583b90aae 0xcec3f287f30ff6 0xcec3f4415f896e) (w 0xc040810d02be 0xbcc39b4081834a 0x1fc42e487c2821b 0x13742808c9c82bf)) (q (w 0x1a3c3568b790aea 0x243c2ab840512d6 0xee424e888d0d4a 0x223417f86ae82c7) (w 0x284c2d1847109b6 0x222c0b184110b32 0x13a45aa856f0eb6 0x20467984b716a6))) (q (q (w 0xc0af833b034a 0x2060408cd70102 0x58e1f683e10441 0x2020c9c43f1959) (w 0xdc426641a59542 0xc0af429786de 0x1d1a001c0810c16 0x199445d825300f6)) (q (w 0x2d4c5f68181069e 0xba659282d9057e 0x1d1c497807b04a5 0x2d5461e84db0d6e) (w 0x17ac238848d16a6 0x1edc2d68b2505d2 0x14bc103830d0626 0x15f422e855104c2)))))) (q (q (q (q (q (w 0xf9c14b84b70dce 0x58c00383e107da 0x164c37a4297899a 0x1ec4a142e99426) (w 0x22343a384db04ce 0x11c424681ff11c6 0x81c5928b5305d2 0x1c25b854d0aa2)) (q (w 0xfb40d284cf052e 0x1334001816307c2 0x204679860b0326 0x20419d80028103) (w 0x2e2c06e87a48007 0x21c2040c40517ba 0xaac3e741639836 0x69646686ce8327))) (q (q (w 0x5a20ffcb950ebd 0x2d1424e42978282 0x171445042ab8772 0x16e43ee42e98b7e) (w 0xc3617487db05ff 0x1eea187c52f15dd 0x2bcc187431185de 0xc3e0de852f05ea)) (q (w 0x39e5e980e70e91 0x15a2189c3b90d91 0x13542c1436f84fa 0xc8c3f843718aca) (w 0x11ac41c445d8e72 0x66c4378c230e3a 0x133645f88ec88d7 0x133e133864311a5)))) (q (q (q (w 0x133a26ac18d10dd 0x133e03d82671536 0x15ec16a8c710dc1 0x101443745118c9a) (w 0x144603d85108a2b 0x1cfc45184c70101 0xb146108c5910de 0x1454288826106b2)) (q (w 0x20e4440807b0336 0x2b3c28b85eb17d2 0x123417b89591136 0x206174888f109a) (w 0x94c0bf82090495 0x1b84150892f119a 0x308416a81cb039e 0x98413d864d0af6))) (q (q (w 0x1e64411887f1102 0x1cfa104c83900f6 0x308462c886f030e 0x1fdc1048359058a) (w 0x145c2f588810676 0x2040c08515159e 0x256444d8be91846 0xba4246888f05ee)) (q (w 0x2065fb884d1072 0x17fc09581291621 0xb3c16d817902fa 0xb4c167897e8253) (w 0x257c096821713ca 0xcfc095c7f70e7e 0x1d8c125c081101e 0x2aca2a1c181032a))))) (q (q (q (q (w 0x30842b28b9304c2 0x2f3416082d909ca 0x133c44d86b912b2 0x150c3de8c2300f6) (w 0x20e444788811586 0x203c174884d091a 0xfea2a1c1810102 0x195409445619496)) (q (w 0x16d2094c2dd098e 0x15a635c89590582 0x8ec33b805504bd 0x15d60b58173018e) (w 0x45433b807d0131 0x1da435b4597817a 0x12dc1aa84dd02d2 0x98403485970aea))) (q (q (w 0x179c28b803714c2 0x150c426848d0496 0x203c2678007080a 0x308416c88390102) (w 0x226c44082e905f2 0x223c426848d0ad2 0x17ac2da8c2305d2 0x11a42368aa30b6a)) (q (w 0xba4447884d091a 0x48416385ea806f 0x2134246803705e2 0x226a01bc54305d2) (w 0xba431e834b1206 0x1c0a125c839111e 0x12f439f885f00ca 0xa5a1aac4b7098e)))) (q (q (q (w 0xc7439f87f700ca 0xd5412583170652 0xbc417c81091842 0x203c174888105b2) (w 0x3d433b85430102 0xa5e426803701ee 0xd5618e833f0fed 0x3d433b85431801)) (q (w 0x15d6426803701ee 0x2ac42cbc06302d5 0x15d416285ed0a52 0xcfc3fb804710be) (w 0x3d433b80dd1102 0x1c202803701ee 0x223c4ac889b099e 0x20e46118081101e))) (q (q (w 0x123414b854301aa 0x217a2bac2e9109a 0x49c0a18aa5097a 0x19dc06e8c230aea) (w 0x101401b80f701ea 0x123414b89591136 0x20e4174888f109a 0x157c13487928aeb)) (q (w 0x92c5c581290d62 0x1e64411887f098e 0x17d2094c839080a 0x2e2c357893314b6) (w 0x226c267800706aa 0x20e4611888f12b2 0x1234040880f052e 0x3082125c2e9109a))))))) (q (q (q (q (q (q (w 0x41c04c826d04e2 0x50c031807d02d6 0x92c25b84bd10be 0xd54094873f0aea) (w 0x256444d84cf000e 0x3d407b8677052e 0x20e44478881006e 0x203c174884d091a)) (q (w 0x21bc61185430102 0x135461140379146 0xde040880f006e 0x22f423f895b1145) (w 0x16145f383ff09ba 0x98413286650d5a 0x226c459861f0a46 0x21fc267807b0f5a))) (q (q (w 0x223c17487991046 0x62416f80e31072 0x20643780370e3a 0x22c04380b91701) (w 0xcfc12f812b066e 0xbec2b2854903aa 0x330c2d8844109ca 0xdcc35c89590896)) (q (w 0x2e4c2c283e91582 0x2204291862d04f2 0x6241a1884d05d2 0x20400380370e3a) (w 0x402040c88f1846 0x280c3018039019e 0x11ec23f867d0c26 0x23b445e807500f2)))) (q (q (q (w 0x19b430f86171202 0xb7c07186650cd2 0x21e13584050312 0x22e23d847f0cf9) (w 0x1e415780a91305 0x1864476810300ea 0x27d426f86b7119a 0x1e3c45140cf81c6)) (q (w 0x2f9c067808b0253 0x21fc134826b010e 0x62416f87991046 0x21bc20280370e3a) (w 0x26a2095c3d11072 0x145c48088bd08e2 0x4ac1a78a610cda 0xb7c174888106da))) (q (q (w 0x101401b871d0312 0x2b52095c83910de 0x11fc17d867103c2 0x22f416083dd08f6) (w 0x17bc2f385791716 0x19b428b896b1202 0xd0c1a78a610cd6 0x2f9a0eac4050312)) (q (w 0x1e64043808b0252 0x4ac56081d504d6 0xb7c437884d1102 0x16fc41c80370e3a) (w 0x21fc41185c905d2 0x2fec2ae8ae0810f 0xf5c4fb41298f1e 0x1ac44a7896b14d2))))) (q (q (q (q (w 0x29a20f0c4050d5a 0x2e2c1ea83dd1446 0x1a0c362852103c2 0x4a445141e1880a) (w 0x624135840517ce 0x220456081d50f32 0xb7c437889b109a 0x16fc41c80370e3a)) (q (w 0x21fc41185c905d2 0xe405481008253 0x5e403a80790c06 0x19a430f861711da) (w 0x78430981290cca 0x172c3cc847f010e 0x754135818901c6 0x2134440812b1582))) (q (q (w 0xdc38e82df10de 0x172417485bf1072 0xe644d887f1046 0x33c35b866f17cd) (w 0x9a4135803909be 0x10140958ac103aa 0x21fc44080811136 0xba42e487991046)) (q (w 0xb7c41c85bf109a 0x21bc01b871d0312 0xb0417d40399846 0x139419e8bcc8103) (w 0x2b041888c210aca 0xa9c5c9840b06e6 0x148c187828709ae 0x223c42682e91102)))) (q (q (q (w 0x26a41b6840e810f 0x21c20740cf874e 0x203a080c039101e 0x1a0400041298922) (w 0x11fc31b862f0d0e 0x2e2c26f84c3097a 0x1ab423b83fb07f2 0x189430f896b0d1e)) (q (w 0x11aa000c18b02fa 0x2095c19912c6 0x4041e8886f0252 0xffc1d380cf0a2e) (w 0x1724411887f1102 0x1c7407188390b96 0x308c043889b006e 0x228c01c880f05d2))) (q (q (w 0x9458f8aae8003 0x33e19e880e804b 0x1cfc43784c712e9 0x2b7c1ac410180d2) (w 0x308417783110bd6 0x20e444080250202 0x21c44d80370e3a 0x228c44782e917d2)) (q (w 0xcec0c587ea804b 0x17bc28b85110412 0x98413d8c2105de 0xdc38e8881004a) (w 0x145444782e917d2 0x9641c80871136 0x203c01280cf000d 0x94095886e804b)))))) (q (q (q (q (q (w 0x21c44d88a30002 0x66118039101e 0x1adc46687ad17ed 0x21bc0c5840509be) (w 0x38c41c800108e2 0x21c44d80370e3a 0x66118039101e 0x1a52012c56102f9)) (q (w 0x15e201bc43108aa 0x1ab436a84dd07ba 0x1ec1fd4039880e 0x100425d84dc810f) (w 0x40600087da819f 0xdea094c3df081d 0x10ec0be412b92ae 0x7c0f28b3a83ab))) (q (q (w 0x95412980ab0096 0x2334497817d02f6 0x12c30141e18552 0x95412980ab003e) (w 0x187c45d87ad02f6 0x254426e401f80f6 0x1dac12289d883cb 0x9fc2b28b928413)) (q (w 0xa5e64b85d68497 0xd320f7c1ef1519 0x786337834f03c2 0x37c08180a902f1) (w 0x5ac45481248153 0x47c45480a285d3 0xc460498172861f 0x28a1aac3e90aa1)))) (q (q (q (w 0x1ac1d3c16b022e 0xf760de853a87af 0x2f9221dc40512a5 0x129452344418652) (w 0x135625e849c88d7 0x14460a380c316fd 0x128a28ac68b07f1 0x1e0417145218d46)) (q (w 0x1ae411e85e685c7 0x150e39283f88a77 0x28e22a4c12702f5 0x13722afc54d07be) (w 0x6246404561896e 0x200419d80ba8aeb 0xb408f45a597f2 0xec05180a102b6))) (q (q (w 0x16c656388e082b7 0x28a2ebc5270b09 0x5aa205c06b0816 0x172c3eb45db81a2) (w 0x2e8c2e745e19092 0x182e15e8b208bf7 0x942309c5070bcd 0x19bc497834f059a)) (q (w 0x1c3c26684de8c87 0x2104260848f08e2 0x9844ec83ff0b16 0x212c55f88450b4a) (w 0x1c414807b099e 0xcec19f87531002 0x23845ad85a50176 0x2afa266c7cb109a))))) (q (q (q (q (w 0xbbc60a464d80f6 0x19de5628a348cd3 0x2062f380810bdd 0x10a2341c4bd1715) (w 0x10a621f84a7018e 0x22dc273839f1721 0x11cc23a867c894f 0x8c4157898288eb)) (q (w 0x2a408181eb0032 0x660be8105069e 0x12ba054c0e71165 0xff2082c4ab0296) (w 0x50433c414b9496 0x641a541eb827a 0xabe456834a8033 0x20121fec18d10d9))) (q (q (w 0x99c128468b9872 0x1a8e48b8c8a84a3 0xd741b0853f103d 0x1af618c8a028a7f) (w 0x15e2304c6091085 0xf7c54545158a2a 0x18d605f86348d8b 0x2e32304c60917c9)) (q (w 0xb7c5b146c7832a 0x4841d789a28d93 0x25c18843af823a 0xc460cd80a2812f) (w 0x1b2e439837b1079 0x1c5a1ccc8a90731 0x1b9e3ae88690316 0x1c4c3ab81890d15)))) (q (q (q (w 0x99c4ce46f591c6 0x1c3e2e181008e07 0x8e21aac3df06a9 0x196437847178652) (w 0xfc61f888368de3 0x2f7a38ec8d50ead 0x165a392c7ad12ae 0x1cde0c081850282)) (q (w 0x4a239fcb571009 0x123c17d41298752 0x178c2d584c11526 0xefa17dc1bb0382) (w 0x127424f85570d0e 0x11cc22a82b10c6e 0x136c5c584070812 0x1aa435b86f909ba))) (q (q (w 0x1f443e385bd0b86 0x1f221dfc4bd0b96 0x1f6419f800717ba 0x1f743a4870f05f6) (w 0x12f42298b5b0b7a 0x78222ac5cb0f9e 0x2c1c2ff800704ca 0x19bc49985f9067e)) (q (w 0x1adc357804d02ee 0x116c4ed8b1913d6 0x1154075845901de 0x8ac49487cf097a) (w 0x1f443b687c70e92 0xe5c0f740ef8b96 0xbc405441ef8aee 0x2a62d68a9305b2))))))))) (q (q (q (q (q (q (q (q (w 0x25642388c4d0f9d 0x1adc05483bd03f2 0x148c5b6826103c2 0x16f43ee87490932) (w 0x1f443e9876d0f8e 0x114c5ad870f09ce 0xefc3e740a98b96 0x1f64115c26703c2)) (q (w 0x1db43e387490152 0x1d22054c5cb0fa2 0x1f443b687c70456 0x17ec51a422b8b96) (w 0x14ac11587d903e2 0x1c0548b27077a 0x1f743878499067e 0x1f4c2298b5b0b7a))) (q (q (w 0xcfc55340a98b96 0x3bc2e587490152 0x2a62e587c31252 0x2792077c0c50351) (w 0x14bc30e422b8d46 0x7660ec8a9c872f 0xd6211fc4fb047d 0x21dec28105e6)) (q (w 0x66c1de40018b8a 0x561b38014877b 0x1b221dfc00f0a21 0x28cc1cc41898312) (w 0x11560618b3e8733 0x56a22dc1a10c55 0x6541eb415b832a 0xd161a2865287af)))) (q (q (q (w 0x156200ac36b0029 0x12345d5436b897a 0xbcc176800c88e7 0x276417d897c891f) (w 0x4ac0be42fb9726 0x13ee2c984668257 0x2ad2288c3211669 0x17ee20285598aae)) (q (w 0x16721e5c3df0795 0x16ac0f64295852a 0x1bf40c1871283db 0x1876375849e8307) (w 0x15f22b8c5711471 0x158c2af8583183e 0x38c3e6455f96a2 0x12f4616462b8e22))) (q (q (w 0x53402781728c6f 0x91c0b6404f82a2 0x66e0cd8120829b 0x2daa123c5a7093d) (w 0x27245e545a78276 0x2fc411346538e66 0x109414d85a0844f 0xece1d988ca8d0f)) (q (w 0x218a351c05502a1 0x227c36581f783ee 0x5bc0c246c9907a 0x58c40846cb8302) (w 0x2034170889c82c7 0x1e7c5c542e18fb2 0x1c3e22385b68dd7 0x1d4e09381950da1))))) (q (q (q (q (w 0x15d23b1c2cf15a5 0x38c0234769863a 0x1e4e5378b828eef 0x32623ccc5bf0e3d) (w 0x22e4328479f81ea 0x1d8403d88368f4b 0x19bc1a789488f57 0x1da440247af8d6e)) (q (w 0x1eee17885e88ed3 0x1fea065c0f50195 0x1cae4ae872b0652 0x20aa027c04f02d9) (w 0x101462747bd95f2 0x154a3dfc57b0aee 0x2b3a11fc54d047e 0x22a45764553958e))) (q (q (w 0x11ac2cc47c1888a 0x203420287fe88d7 0x1f6e1e48a968f97 0x9623f7c4050fe9) (w 0x6b42d047f18b5a 0x11a42578b2f017e 0x321c2108a1b0792 0x8fe3f8823e8fef)) (q (w 0x136c26f840317f5 0x2c1c11a85fe9003 0xd341a581e90bee 0xf0c560889083d3) (w 0x2ce427487f7046b 0x12bc09383050516 0x203e2108877190e 0x6ac4488ac11755)))) (q (q (q (w 0x2bdc4e283c90182 0xa2c18281271336 0x168c2cc859d09d2 0x108440784b70bea) (w 0x203e499891510ee 0xc0c025822d08b5 0xe54119404b860a 0x286c5de8468845b)) (q (w 0xc0e37e87568467 0x2b221cac03b0e4d 0x47a22dc5230f82 0x4a15fc123057e) (w 0x1ccc09747c183f2 0x1cce02c83f2825f 0x15e2411c9690f99 0x11c462643498692))) (q (q (w 0x20e64cd80029053 0xec2420c00b16f9 0xfa44ec43b18b12 0x139c65548459726) (w 0x106c24384689093 0x2e8c4b88a9c909b 0x2f8242bc4e70702 0x1bce20d86f31626)) (q (w 0x30a22afca870abd 0x83c15a485f98ee 0x21e62108a0e90df 0x301a43ec1f917a9) (w 0x740248413082a 0x2dec1fb8b97093a 0x761dc894f121e 0x104e58a8ba306e5)))))) (q (q (q (q (q (w 0x128a155c4bd0555 0xff43b044158276 0x17ac227837287fb 0xfb40b7444f9772) (w 0x29da036c06d049a 0x13b42ce424d84ce 0x119459944ed94ae 0x13ec53d487f9682)) (q (w 0x1ec43a28373073e 0x2b0426086b906e6 0x13ee2918a33108a 0x1d165cd8b851695) (w 0x217a440c2fd0681 0x148c27388810cd2 0x13342e2810109f6 0x302428748818b96))) (q (q (w 0x13ec29188810a1f 0x172c26685c50202 0x172c26684fb04f2 0x2522440c5c50202) (w 0x30b44378889850e 0x2204003889704c2 0x16fc2e2810109ce 0x152c1b9486f84f2)) (q (w 0x22141038a6f16a2 0xad4444488f94f6 0x172c2668c2d111e 0x220417e85c50202) (w 0x1c43782610b7e 0xc7410b42b584f2 0xb4c16788f0842f 0x21be18e82171162)))) (q (q (q (w 0x2bf409d833d1022 0x220461685bf0eca 0x16fc19e81629113 0x220444dc889111f) (w 0x2a7c52b859a9143 0x22b6322894a9147 0x2bf42df81810c3a 0xd6447488e6917f)) (q (w 0x104421288a3117e 0x172c266854b0da6 0xad417e85c50202 0x1c03d8afd0276) (w 0x22042df883b0eca 0x58c10b88da9147 0x20443b2813b1296 0x1ec61688a30b7e))) (q (q (w 0x2bf441d88a1000e 0x22862df88810eca 0x108459e8cab095d 0x4042e584cd1142) (w 0x1602450c2fd0b8a 0x272c28388c711fe 0x2fc4db846f14e6 0x108425584af09ce)) (q (w 0x3dc53984968b03 0x2684289846f0746 0x160433f83871756 0x172c26684211972) (w 0x40427385bf110a 0x38c4fa43a38b8a 0x121c38f818b092f 0x172c26685bf08e2))))) (q (q (q (q (w 0xdd432286988b03 0x162c4a5858108ce 0x22142e584cd07fe 0x225c41d87650276) (w 0x16fc2e2810109ce 0xad445083a315fa 0xad42c245819102 0x5fc44783c09147)) (q (w 0xe8c57e813b1162 0x22043b282b51142 0x226c4c743c18b7e 0xf0431089991706) (w 0x228c283846f01ba 0x172c266883b0b02 0x139c44b84e305fa 0x2bf42df85c50202))) (q (q (w 0x220415a88a10746 0xbf444487928783 0x404273889709c6 0xe8c57e85bf0b8a) (w 0x160644082b51142 0x20ec45284bd0f15 0x138c44780071296 0x2bf42df84e7112e)) (q (w 0x104444082b50746 0x22842e281010782 0x1a9436d85808f17 0x139c44b87650b4e) (w 0x22841d18afd0b7e 0xf042088881056a 0x20ec3c585c50202 0xe621d1c5bf1102)))) (q (q (q (w 0x16121ccc3a3056a 0xe6448f81910a0e 0xc21082b505fa 0x4042e584cd0746) (w 0x4b455243998b8a 0x2ac44a580dd0cae 0xe641ff8bd9134a 0xc21084b70eca)) (q (w 0x16fc44088850746 0x171408085cb099a 0x1d041538ab08733 0xc1cc894b030e) (w 0x1d9444282b50746 0x172c26685bf1102 0x1d72153c5c50202 0x1f0215ac5c9030e))) (q (q (w 0x2d3c2c28675048a 0x2eac0c884e90fb6 0x1b0424485e70582 0x108443b8ab10a5a) (w 0x172415a88688733 0xd9c1b484d28747 0xf061cc84211426 0x160622e880f0d5d)) (q (w 0x11c4434889309b6 0xe6439c83a30782 0xa9c44885c905fa 0x4042e584cd096e) (w 0x2f6450943998b8a 0x133421083991152 0x21dc2e281010b96 0x17aa1ccc2a70b92))))))) (q (q (q (q (q (q (w 0xe6400143a3852a 0x171408085cb099a 0x16ac1d184688733 0x16b443e43a38836) (w 0x8f429d85ef0b0a 0x14bc51d85ee8783 0x11ec23f86e28a77 0x25e4336890109b6)) (q (w 0x31046758a7107a2 0xb64178831d06e6 0x179c2f588090a5a 0x2f5415085ad14aa) (w 0x106c66b84bd0a76 0x21dc2df83c10842 0x172c2668869103a 0x22442e281011126))) (q (q (w 0x2102150c2a70b92 0xf0659985a10182 0x2022360c5c90dcd 0x11c44348ae5050e) (w 0x98415385c91126 0x1b6c51f8cd68db7 0xf0427485630b06 0xbf42e281010d82)) (q (w 0x133443b8ac1091a 0xa9c44883990b96 0x4ec3ae46db8b92 0x12f4208847113d6) (w 0x224c36d842119ae 0x21a415085c50202 0x172415385cb099a 0x1334150848d0dce)))) (q (q (q (w 0x172415388910b96 0xbdc62c87388543 0x1d743738c9d030e 0x1724153889110d2) (w 0x106c1b746e38542 0x17140808acf047a 0x172c2668891091a 0x85c16982a486df)) (q (w 0xbf439c89670036 0x1d743c68875103a 0x1a465042a58b92 0x85c0bd807104fe) (w 0xdbc40482a50eba 0x21a415088930dc6 0x335a152c2a70b92 0xa94093813b1906))) (q (q (w 0x172c26685c90eba 0xe6415385c50202 0xf043fb84e8854b 0x172c26684210db6) (w 0xa9c17e85c50202 0xed41b8436f8732 0x38c5e889c71116 0xdbc66b84bd0eba)) (q (w 0x224c37182a51882 0xa9c41988690542 0x106c50942a18b92 0x284a152c369090a) (w 0xa942c5436f998a 0xa9c44888770542 0x4042e584cd0b92 0x160426c42a18b8a))))) (q (q (q (q (w 0x224c64384b70996 0x21dc2388ac10786 0x22342e48833080a 0x10841e084e90542) (w 0x171408082fd1122 0x27c2153c5cb099a 0x1b9c41c8b8b076a 0x1f6c33a80f5027e)) (q (w 0xdd425b836709a6 0x247c5d587f71426 0x101427482a7136e 0x223417e88330782) (w 0x172c26684210542 0x172443485c50202 0x172c2668891054a 0x2f52153c5c50202))) (q (q (w 0xc5c17b83bd18b2 0x2e2c16b86e7193a 0x334c48786ad0dde 0x223443484bd0eba) (w 0x224c4198cd70542 0x16b42d185c9054e 0xdc644885c50202 0x11c37385531939)) (q (w 0x8f406e83670eba 0xdc420884691426 0xa9c4498cd710ee 0x101444885cb099a) (w 0x20cc150888d10d2 0xad405843718b92 0x1ce422e85f50dee 0x223417e85a306e2)))) (q (q (q (w 0x21a425e88330542 0x1724153889319ae 0x17ac17b86e68163 0x224443480b1193a) (w 0x334c3ae42b58b92 0x243c2f3823d0822 0x2c415a8b8b0d5a 0x22344498869097a)) (q (w 0x17244198cd70542 0x172c2668891054e 0x31043bb875c8163 0x10141538cd7091a) (w 0x21a441982a1111a 0x172c26688910162 0x1234360423d8b92 0xa9e2e584cd1122))) (q (q (w 0x2c4153823d0eb5 0xa7452b81708163 0x8f6309846682e3 0x41214ac2950bd9) (w 0xcd400941058842 0x7b423342a78666 0x6420f6cac106e6 0x11ba15ac4670a0e)) (q (w 0x16642ce85070182 0xad4283868686e3 0xad61b885df08ce 0xe9a1b8cae909b9) (w 0x7941fc4399832a 0x12d425783b5096e 0x1ab42b084aa83cb 0x5ec2a1861f076a)))))) (q (q (q (q (q (w 0x4020f2c1e5024e 0x12ec49d43a796de 0xe8c1b943c18972 0x2bdc000445d9582) (w 0x24007814301f2 0x90a2a9c7050e2a 0x132626584c91582 0x2b0423780270d89)) (q (w 0x1c045c08879070e 0x1c5426484ab1572 0x16fc38f80010842 0x402000cc410e0a) (w 0x154c00040279672 0x154e20987f68003 0x60437f80010305 0x7460e881008003))) (q (q (w 0x148c0f8866909c9 0x16062d081008ac3 0x1d122d0c1811421 0x1a2a309c20919ea) (w 0x293c3464675867a 0xc12345cb7b0aae 0x27f2360c13b063a 0x61c2ac46db80fa)) (q (w 0x1b9e16883088dc7 0x167237bc94d0201 0x1ac19981730572 0x1cbc25b84210332) (w 0x31345b084db1056 0x1c340c587508573 0x1c5627387f08e03 0x20f436f89010571)))) (q (q (q (w 0x20b438087150f7e 0x145c2388ac1106e 0x19a452a89351526 0xa045e482ef0b5a) (w 0x2d4c49285cb099a 0x9ec13088310f92 0x30c45f7875e8573 0x108415d86a709c6)) (q (w 0x24b43b387150e3a 0x1b7c37d890109b2 0x1ec20287bf0daa 0x14dc38a84710a2e) (w 0x19a452a83ad037a 0xae403d82610ec2 0xae403d893f050e 0x2ec415c807b0eae))) (q (q (w 0xae613d82b900f6 0x17143e4807b1845 0x40215cc2b90202 0xa6408043ad8842) (w 0x10862d681008533 0x4022cdc59b0201 0x167408045998b32 0x167e2cf81008b3b)) (q (w 0x402273c4e70201 0x162427245ad91ca 0x164e2c9810089cb 0x402216c5890859) (w 0x107c080441b8836 0x10ae2c4842a883f 0x402213c4270201 0x162414f4425884a))))) (q (q (q (q (w 0x16ae2d58100853f 0x251a14dc29b0201 0x266c08047778b12 0x13ae2c484ea8f17) (w 0x4023c6c5891365 0x1b4c08047939376 0x1ece3d981008da7 0x4023e0c58914f1)) (q (w 0x2a0408044c18982 0x202645b81008fe3 0x402376c6ed0201 0x1624564480f943a) (w 0x1ec63d881009063 0x402419ca290201 0x1624555436386c6 0x21de48f81009083))) (q (q (w 0x40243ec8c50201 0x2ae408048819626 0x222659e8100910b 0x40215dc2bb0201) (w 0x2c9c080425984b2 0x224e54a8100911f 0x40244dc9ef0201 0x2eac08045cf8b9e)) (q (w 0x228e5d481009143 0x2bc22a5c54b0201 0x1a9c08048b78b12 0x22fe59981008d4f) (w 0x402461cbc50201 0x2f6408048c597b6 0x235e57b81009197 0x4022a7c54f0201)))) (q (q (q (w 0x32a408048e39602 0x239e655810091cb 0x402186c5890619 0x64408040038006) (w 0x23c653981008323 0x402481cc870201 0x16242b442438486 0x244e52a81008ad3)) (q (w 0x4022dac5890b69 0x2dc408044a7894e 0x19a633481009233 0x16ca17dc2fb0201) (w 0x162455d45b38b12 0x11ce2398100923f 0x402494c9410201 0x1fdc08046e58dca))) (q (q (w 0x20e641c81008fef 0x4023edc7db0201 0x11ac08046878d0e 0x8fe11f810088d7) (w 0x402082c1050201 0x162422d485790ae 0x1626424810088b7 0x402209c4130201)) (q (w 0x7b408044ed89da 0x212643f810083db 0x40214ac2950201 0x1bcc08043a38746) (w 0x21fe4db81008de7 0x402426c84d0201 0xa9408044fb89f6 0xad615a8100854b)))))))) (q (q (q (q (q (q (w 0x40243cc8790201 0x1324080445d88ba 0x154e2a981008993 0x402309c6130201) (w 0x1c54080493b97fe 0x149418e83488203 0x2de238ac86d10e6 0x213c4a7801d0726)) (q (w 0x1f7c26e85570d5a 0x1f243e687d90fae 0x17143e3876d0f9e 0xeb45bf401d8b82) (w 0x9c413680108b83 0x9c60f8830c84db 0x5ba427c4110b4d 0x15e20a8c0b902a2))) (q (q (w 0x10144f941ef83de 0x1cec0c3875e8af3 0x250603c817e8e77 0xca4263863d1849) (w 0x110419d87c49287 0x3343e24441800e 0x2b043ec8943108a 0x63c3ef8c250fa6)) (q (w 0x1ca424687050f9e 0x2d8435b866f0882 0x1c143e7818f0fbe 0xcfc3948471091a) (w 0x61c3a44441861a 0x25161b38c689287 0x18342c78c8b0e91 0x2d8426386b7151e)))) (q (q (q (w 0x11c40c787df0646 0x1f3c22087c30e52 0x1c1424682fe831f 0x170c266418f831e) (w 0xd620c7c18f0883 0x2b0417f4947819a 0x5b41f280bd0856 0x63c0a287d302de)) (q (w 0xf9456040bd887a 0xcbc06c816b05fe 0x2ebc5ce843d017a 0x2f60c781450fa6) (w 0x2f455884890619 0x2f60c787d30882 0x2f406cc48d0619 0x45c04d40bd8882))) (q (q (w 0x36606c844085ff 0x5040bc89b90edd 0x247c035816f024e 0x2334612818f01a6) (w 0xc345608c4d0d6e 0x11c405e87cd0fbe 0x298a069c7d30f9e 0x2b040c780d300d6)) (q (w 0x62c18684850fa6 0x1f3c38285c3099a 0x2f945d3800681a7 0x18f458c87d9076a) (w 0x2a0c2fb87c50b1a 0x309425e8317065a 0x24cc35b866f061a 0x144a215cc4d0d5e))))) (q (q (q (q (w 0xdd413081c9163e 0x1ec043825304ae 0x8842a88007040e 0x1f643e48405003a) (w 0xfb41f083ef08b6 0x122421580d31152 0xc34497894f1582 0x313435b86ad184a)) (q (w 0x170c26687df097a 0x1f3406c87050316 0x63c23887d3017a 0x125200ec7490f9e) (w 0x334c03880dd0822 0xfbc3e688d91162 0x243c2468ac10996 0x1adc35680bb119a))) (q (q (w 0x63c23884db0b86 0x743e187490f9e 0x763e988a9096e 0x1c143e282f7128d) (w 0xc4205ec18b031a 0xccc4eb8a49007a 0x2f438287c502ce 0x63c00e818b031a)) (q (w 0x1f4c45487490f9e 0x12ac3e6401d861a 0x17a4562836b0b26 0x171c1b1852b0fae) (w 0xfa41ef87c90882 0x133418887d91152 0x2b1c246806b0816 0xf43ef83170fa6)))) (q (q (q (w 0x34e17b835913ae 0x25cc34585511115 0x1f244b0876f0f9a 0xfa41ef8aa7005a) (w 0xc4404c837307fe 0x2dc0ae816101ae 0x2fa4299865d0b46 0x17bc4de8123024a)) (q (w 0x275c3ef803d01a6 0x61c3948c590666 0xd6418b833d0e92 0x2de0c087d305ee) (w 0x34e072847913c1 0x36639489430f9d 0x3961b6844d075d 0x1f4c09288b90b61))) (q (q (w 0x64c3e241678302 0x3541f6ca490443 0x28403581670857 0x59e06c81810136) (w 0x6040b083590441 0x22e435f443d81b2 0x6043e9843d024a 0x2922049c09307d6)) (q (w 0x25c110844d8666 0x6043e981251152 0x24c04c842b01b2 0x59e06c818102ce) (w 0x1f3420882ab0fad 0x14d4481846f10fa 0xea40948a51061a 0xc401682050246)))))) (q (q (q (q (w 0x1c43ef87d3005e 0x275c3e487cf07fe 0x64c3e2835901b2 0x1e444e1402f8302) (w 0x12c43e684bd0276 0xbc3b7805700b2 0x5940ae87c30fba 0xd641ed80b7062e)) (q (w 0x1f643a481930f8a 0x35c068858b0f92 0x1f3c0b3808d0fbe 0xbe3e9818101b2) (w 0x15405f802d0edd 0xbc174811d0063 0x3640c087d30126 0x113464d402f82ce))) (q (q (w 0x23606c81810146 0x23404280b711c1 0x2fc3e781930f8a 0xbc06c876f0f3e) (w 0x59c0c0811d005a 0x5ac00e8838810b 0x18c02c805501f6 0x4740168085001e)) (q (w 0x59c06c8181024a 0x60421e80a2803b 0x3541f6801d005e 0x5ca00ec0d9003a) (w 0xbcc52489d7061e 0x3640c087d305da 0xa22016c1190226 0xbe04c809b0b16)))) (q (q (w 0x88459580690059 0x882016c01d01b2 0x7406c80691656 0x2361208336810b) (w 0x275c04c803102d1 0x60417682f31492 0x214110810901b2 0x1a5c4704031803a)) (w 0x292404c801d05ee 0x21415f81930f8a 0x24e01681810062 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,986406526094942232),(1,121510666362994),(2,297137347494770285183347638311),(3,1425454),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,118210990121095),(12,239478555724302879372056982676053456799775627191435274),(13,2535548817783202240660741470543901),(14,828746453202944033),(15,8377647825138995449960361045000223),(17,127242025229758921382625287),(18,6775032974612055878588697816588302),(19,1017933926738837618),(22,977365240906170401),(23,37887298226130970856873224953148833928),(24,689133765242830881),(27,34458075608697675058839570),(28,15200626076826045120544),(35,309514329630138465305336471574),(37,52174349017582079009859655311515041832),(39,544759510679549847462585991314),(54,507612242114560930430376452250),(55,62871669612204502398615688),(57,122406174417886809864421391),(64,9187523502581048737944),(66,689128267684692001),(67,12322785372643577421855),(69,123314123386405014953541657),(70,864795044787683505),(73,689125518838513697),(75,8117508748120295710868),(84,7084112724291507142688),(88,15435522103),(91,75262753506940771579117601),(92,8117414157133615882380),(93,14362820694),(94,75262568967411651234242591),(100,127001244287006),(101,64987511238522682488291475),(102,12953460790),(103,12986944727088460570656),(105,240186664709775253519741476889),(108,10469425185),(109,121508719665298),(114,68916926138282329018409110),(115,14362542103),(119,806238351946498182),(121,118477903405421912725274630),(128,1121525515335147634),(130,66499000721085074328666226),(134,7121285482350571135129),(149,279803768244540444497489870862),(151,981886983817388059),(152,39216688545572550453213186462837874828),(155,117570471193471488694116358),(165,100953275899578734174461966),(166,544751652587908354480348020884),(167,7822338331537795268742),(168,544759510679549847462585925770),(170,8523188491806907154567),(171,66498926925102680015872140),(172,74961407671425480317395079),(173,65289668897444495090720903),(175,15436562490),(177,136352327729185),(184,66497783073830679860101260),(193,85772107784223),(194,12886179873),(196,2398324453952106733582),(199,119307481538614),(200,8338901217047823728754),(201,4362518561),(205,7969862735735947444372),(209,18943669410329915909079727572120764447),(210,2973983),(211,91819019944070),(212,94018043199622),(213,98416089710726),(214,124804368777350),(215,111234457600773039487164461),(216,1080983763846643793),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(227,194621209362531),(230,2089335797133173826439968242941962),(232,1032479775902164654429017956383),(233,10847144912192706764806),(234,14508844018487257410486286),(236,1040455772226838663),(237,95668787273862),(238,126455112851590),(239,126455515504774),(240,71946493676246668789299004826024402958),(241,1080992561818869790),(242,542281209391555010140188172302),(243,12987016787981637378080),(244,64475265903537215234865257122017591328),(245,8855279414832968810608),(246,616563963442885808728456102002),(247,61146921975065661993044060364001869858),(248,9187564044875917443246),(249,842259452384034894),(250,936841642433953932),(251,1053962167894270027),(253,7674741838960152133772),(255,1053962164874338334),(256,131957033476281),(260,1121528813870252205),(265,10994520702001000833034),(266,10994736874783114616842),(267,86745039536134485736423450),(272,12885344289),(275,6862999541770848927915),(276,1053937981860438154),(277,37781108803955435071840278),(278,25942769225122153660669548427196984680334556897306),(281,7969961829221534875678),(282,71032878431574496535830731),(283,2028404386284037923462673126735878),(284,309519165923766780676683456544),(286,75264635322574959376261330),(287,9187537018878160076914),(289,571997215002210520882378014834),(291,279803768724232379098615513114),(293,1121528814138876077),(294,279805884528870633537433624608),(296,11142342363015744405542),(300,1121530463406276722),(301,11879637135),(310,1026919682966675595),(312,8892384612849569611891),(329,11585073225236054728730),(330,616567892599378012461369319538),(331,36574175444396339576037408),(332,99517816004722),(333,102816350888050),(334,102266662445202),(335,102266595065971),(336,16173719607),(338,1121522765482598514),(339,8412584596254762442899),(342,1121528814138876109),(343,19647258430245742634549270),(344,517249969341432039186687935647780430217282),(345,128150416794022560659816468),(346,75264229494198740293148786),(348,106114750734351),(349,1017933926738862194),(351,7969808679346279465096),(353,117570471175457090184601610),(363,14020088509750865256508),(368,1117024661869035577),(369,136352327991353),(372,37887237359087562859652910133361606792),(373,118479157797546218477649944),(381,75264524655623513413386354),(383,65591900280288358920470668),(384,896306371543924372040243961903),(385,85772107784222),(390,2031731),(391,4624936612328584705021965742735496),(392,7674714826158548025480),(393,267427390608980068933149515790),(418,284361177655804617240852458975203837999482091549876258),(419,86441110935733452277014553),(420,34156139261156903793131568),(425,106394327000140295627522080),(426,129206643695786),(427,279803768576604378913216659487),(433,1062978720179503218),(434,86447051224210087889723424),(437,571966081251154743316013768764),(439,1035946675981140177),(440,34155991763780352531103776),(443,16617114724944771795730637837180223498),(444,86446239315251122252668960),(445,12322934001327489499150),(446,309519165813032273038830600224),(447,12027736550504451858438),(450,869298643206905886),(452,116010960453811),(458,53199119357155449502810247),(459,9187564017384435318953),(460,544759209185919669107931947148),(465,9187451444438664429682),(467,1058472919313989746),(469,1026919683100868776),(470,120410953375858),(471,564567458592767445992035500180),(472,1121528812863561843),(473,321265106610177820609422879338280969666696),(478,106115489931417),(479,1053962721878532243),(480,117269494288334069109948482),(485,128657491894475),(486,1080947480969617441),(491,544759209186050283942687490201),(492,517249969260297448407461202620828797698114),(493,869297544769175709),(494,1117024664621220021),(504,1080969468920078383),(510,131948912058401),(517,8892253978219376779400),(518,8117414155484147163275),(521,8671010171516301705330),(522,12765556771658043711519),(523,12470512451469814947858),(525,118211795902578),(526,118211795427475),(527,120410819158130),(528,136905640812658),(530,118211661160562),(531,120410684416114),(532,121510397894811),(534,981901281160478835),(535,65288783476248604570755208),(537,7707909931336695836263705259753531),(539,240188176272882659873069162527),(540,4612122915974116999197),(541,34155733468823776454246414),(544,1753203),(551,75264044959200709849841813),(552,73752592536779443454320793),(554,8634067138824306352275),(555,29319661219454985995280398),(557,75264524642111067210186867),(558,75264044954694361174982770),(561,14564253847),(565,73753330492117932320710770),(569,9187464955233519591538),(570,123314123386405015691821122),(571,111225787599529900205940815),(577,2434136767347830231678982132613144),(583,8412584594056007590023),(584,106108173934607),(587,240186966941122062539573903385),(595,581901944685089075376231432306),(601,114857140170669537115316284),(608,9187564043225643262066),(612,616563963442912835274760495218),(614,1753174),(615,34155069282441135797829663),(616,3023201),(618,12765709902292852555850),(619,132506722107585),(624,20771479611373918284407259527203119136),(626,15705333875),(627,129208120270962),(628,15705358563),(629,15436898419),(630,74961555222847426533671026),(631,240188176272918688670088126495),(634,105565598990369),(637,9187564043225575850098),(638,827016490425324027076103684110),(647,1044962122311016622),(648,14020088509751536082989),(650,34156139261164601313984526),(654,16644571169),(655,3624263695),(656,1292583126337929242),(658,131957099700320),(667,1080992019110232232),(668,1080992561818869856),(669,1121528812863619241),(671,199027308986435),(673,24181431311140196295327758),(674,13355924648406880313391),(676,1288114707726852110),(677,1017931727581429874),(679,1032495794575179479632694444058),(681,581901642342917683977958031474),(684,309519165923789306921090285597),(687,8892389114799929794740),(688,75264524655623513480536238),(691,85767141990461),(692,9187564043225643245683),(693,1080994218401595534),(694,131957302050988),(695,15436611617),(696,8855495625552462184620),(698,2398346975798534291481),(700,34155733468823776722993184),(704,124258908258418),(708,1058472916428152946),(709,132506453704913),(713,134705409843314),(714,1022419930287661190),(715,8117288054694580748427),(716,134155586912370),(717,134155586650226),(718,134154512908402),(719,1099002567986659442),(720,1085473625686343713),(722,14362001441),(723,104576031409769848825667615),(724,63774416067403188022100000),(725,136905641074802),(726,842271545871089778),(727,1121502422503882782),(729,136355885293683),(730,134704335847539),(731,136355885252788),(736,8634062633022300176498),(743,8671014676764995158130),(745,37783396411922745173442592),(747,1085494517749383337),(749,66496823744058005826723980),(750,1020099166546597742856454406176),(752,15705227370),(753,136905372631213),(754,18136064199188913963876366),(764,14351864145614343323654),(765,309519165923789306371334471709),(766,14499438098204019736582),(767,14315123789751604543522),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,11585037196439035723823),(772,279807093454649707523289243680),(773,136904768463029),(774,3547451),(775,309519165923766794971811274812),(776,14499591230488700059682),(777,616566985868173859837609050226),(778,37783396411922195417628704),(779,3449113),(780,3547417),(781,3416349),(782,27808651527870649867649038),(783,3383583),(787,3514655),(788,1950141653927059470),(789,981868287690530839),(790,132506654941359),(791,14499591248083033849922),(792,7969822195093433688212),(793,3186983),(794,120960977133715),(795,136345952165979),(796,1080993112984207494),(797,3350823),(800,3350827),(801,130868618297737561342558240),(802,1117012562409168989),(803,279803768576604364068803043350),(804,3481903),(806,23878683261842879380979743),(807,11806479192865622130736),(808,65289927079803932852248712),(809,539789007449265794708884676622),(810,1292586425543950368),(811,16644276252),(812,131947905556510),(813,14206428078128464511811598),(815,119859653066785),(816,309519165923766777377276010522),(817,13356523701925722046506),(820,1121523863517569138),(823,3547457),(824,14942313105852063088706),(825,111234162421339913628229664),(826,788213501968785439),(827,9187523510829668024489),(828,1080944184179867760),(829,810742502202245148),(830,15052993570294320398402),(831,1116972981198831736),(833,106390084321065885076414496),(834,29319845736439718850330655),(835,1017931725836279922),(836,1121528813870096557),(839,3481935),(840,3514703),(842,282280555275775397087943393298),(843,118761685377159),(844,264946977058590268120166260767),(846,2892119),(847,786519),(848,12802603372845937917984),(849,981886983751221391),(851,1121511768487010418),(853,129208119345182),(857,1044962122311319752),(858,1418702609883955260),(860,1121530463808970968),(862,1012669107979486760398422941730),(864,94905288935630121780789279),(866,923349534779752584),(867,7969898749689559433364),(868,12323506033806040596494),(869,8117432186925086769185),(872,8117414164280642871450),(873,1117016966630621298),(877,7453272829182474403979),(878,32342381650910976496230442),(881,309519165923789306921090277405),(882,1121520566325100658),(883,11584821020907001929754),(884,34156139261156903793066016),(885,13392845157603515949088),(886,124259646742642),(888,4868087824949240466246910385815582),(889,8338896712343852466290),(890,12886147105),(891,1062978720179241074),(893,3383659),(894,85772108308513),(896,83569393909793),(897,111225787599529898595065903),(903,136355885293748),(906,594281944559565173618811273264),(907,309519165923766780675810918429),(910,14630494238),(914,23879015370789649801011222),(915,6494033124652764741768),(917,102265050898493),(920,1121524407836917814),(921,71334740861516985543000203),(923,8117432186374928293921),(925,1053928081825996833),(927,864776898751496253),(929,10469998625),(930,75264524642111064458494120),(931,1925150),(937,8117414164280441511963),(941,1884284),(945,96718677547955176427749399),(948,475406757559489587491872391193),(949,1121528814205984976),(951,80273610948662),(953,837768498281513018),(955,136352327688256),(958,80273610948686),(959,1002758937318736161087940681743),(960,136349642924089),(962,981864992377716826),(964,80273610948704),(965,986406529451376754),(966,1121523865061326963),(967,123617277192009961460531234),(968,309519165923766794971609792538),(969,1017933926604423282),(971,106692315775975039995224123),(972,136349642842136),(973,1040455773166362759),(975,7932928700348475007112),(976,98967590600828),(978,564565645203929936007949082760),(979,10551785325185745502233),(981,131948911910927),(982,10551893420373096783894),(983,13024518314303406080032),(984,9187537021627811831922),(985,74962071826278524797993074),(986,83573018345611),(987,1026919682631098536),(988,1121528814071316649),(989,1121530463204581529),(990,119853277749326),(991,111230030895605706849525808),(992,8043753311868605218931),(997,1080969470195408960),(1005,8670956121169920614514),(1011,1085492866602918065),(1015,8855274878243026100282),(1016,8892389116448459006066),(1019,8670960626972531286130),(1024,8276094665860160089353458796740640),(1027,132504037572785),(1028,1058473471284658290),(1031,1121520566459342962),(1041,981886976972283931),(1044,12987485177736650776608),(1048,75264524642111067210317939),(1049,75264524660127114651353202),(1052,995413728706117746),(1055,15369650290),(1056,8523377665534265466995),(1057,111225344855148633803726895),(1058,1121528813870227632),(1059,279807093454708262015361998880),(1060,4685796232327918636607165634232434),(1062,968391028141899890),(1063,104579868404599722252656671),(1064,1753212),(1067,8671010164368401842290),(1068,534855082268526168386226962446),(1071,72846414748464225292026033),(1075,98967590600800),(1079,309512515282083773737479692314),(1083,986407080079966322),(1084,986406525491798130),(1086,614090803705735665615608791154),(1087,986407080079573106),(1088,124259378307186),(1090,990912325082046578),(1092,8338914727845094899826),(1093,15705358442),(1094,16108011632),(1095,1121520564580032626),(1096,2031846),(1097,68312389324379838768627766),(1101,1117016964482875506),(1104,986407080079450226),(1105,1099002568590942322),(1107,12322934001327489499206),(1108,125359158403281),(1109,19647258394216945615552526),(1110,136354072559709),(1111,96718234826095207838384153),(1112,10551947470165694996502),(1113,19647110820264355939139598),(1114,837722313356206107),(1115,1121523313761656947),(1116,1026940026482163865),(1117,3383599),(1118,12986944725439260139551),(1119,1017928976990093426),(1120,104576695564622343550132250),(1121,986406527370879090),(1122,1049459124130234482),(1123,1026940026280878283),(1124,32644945066126123295170586),(1125,986406529921523826),(1126,3547423),(1127,1080947480969355321),(1128,309519165923712734181814820878),(1129,11806425149669892284448),(1130,119853277749278),(1131,8412701704137785655410),(1132,10551947470165694996494),(1133,86441775180659589822799886),(1134,109962371203209),(1135,2031703),(1136,2031830),(1137,1058472919582457970),(1138,1116972981198831730),(1139,124255217016946),(1140,102266997989522),(1141,118211527385238),(1142,10551974489564368805902),(1143,8855419025868774957083),(1144,1053963273782337650),(1145,309514328670813196232205615135),(1146,1121523864993988761),(1147,3121505),(1148,1715924790516776992),(1149,12952387614),(1150,32342344752912628957028366),(1151,130306826453197),(1152,3514721),(1153,990912328974811250),(1154,1445708812874547232),(1155,24181431311148993462222862),(1156,1364634672860545038),(1157,3121473),(1158,707150362641645626),(1159,3383643),(1160,2892123),(1161,1121515067424546930),(1162,3416379),(1163,2580767),(1164,1058473471284396146),(1165,80273610948732),(1166,539769061058762446553242501160),(1168,19647258394225192422604814),(1169,5050916748228279694518374927433757),(1170,2031694),(1171,117658147283078),(1172,15369388146),(1173,14362869824),(1174,1753118),(1175,3547439),(1176,9150566947541339070491),(1177,3416445),(1178,1121530462063755417),(1179,4612122915974116933661),(1180,16644751456),(1181,1121515066619011186),(1182,16643448862),(1183,2031646),(1184,10551893411576601034759),(1186,136354006147224),(1187,869298094524858422),(1188,16644571200),(1189,2031712),(1191,3383631),(1194,3416411),(1196,1121528813870317752),(1200,8412701696994047139994),(1202,23878056036510077672480790),(1205,3481969),(1206,14631010397),(1207,131957301846188),(1209,792727553399939208),(1210,279803768724178321057532600345),(1211,8412701700842472407194),(1212,37783211921949166198521888),(1216,972895731106341016),(1218,2170465435547780508135207559380998),(1219,11142315338119445266446),(1220,3121521),(1221,14020088508102268911676),(1222,1116976274834137143),(1224,129207784136843),(1225,1711498158918238268),(1226,129207784038539),(1227,8117490718327281238164),(1228,3416427),(1230,13577366650333239574576),(1231,7084252354570109820987),(1232,118211594215559),(1238,1040450275608043655),(1239,75264524655623515829674192),(1240,58337054090517623562469515),(1242,684609272277508120),(1247,118211594494102),(1250,120410617782426),(1251,27808651491856696322809878),(1252,1292566082363932698),(1253,1053963273782313164),(1254,11806479192865420607517),(1255,73752592532275843088703636),(1256,1085497268139204777),(1258,13356005721448725102666),(1259,869298643206905910),(1260,1121528813870252208),(1262,32342344752912630030786589),(1263,66196547657538609962229900),(1265,29319698112917294823981070),(1266,10551803340134145040406),(1267,12765709902292852490266),(1272,1589814654229102662),(1273,29319698112943136233275424),(1274,29319698112917294823981078),(1275,13577312604388730871887),(1276,118211594469399),(1277,86441553765684210439544854),(1279,12987052816778052313120),(1280,309519165923820841466545766479),(1281,123616834470152191827386402),(1282,10551929453568162258958),(1284,55617266144289887205113992),(1285,6789122479188201341063),(1286,1878069771875614780),(1287,118211594018951),(1289,1035946675981140168),(1290,1589788262728417302),(1291,1026942225639629000),(1292,1022604971449958754996294475818),(1293,118761685926023),(1295,1085496168627699915),(1296,11806749441829015871520),(1299,1562802403186180128),(1301,37782510941182860168790047),(1304,94904624852840169098043423),(1306,1121523315976634537),(1307,105557411618831),(1308,1062978719844090060),(1311,1058466873409683661),(1312,986403780672577675),(1313,27808651527870649867649046),(1315,1080993118353596618),(1316,106114953125942),(1318,123615100291544634567647238),(1319,1878069771875745852),(1321,120960977551387),(1323,103916332540050),(1324,9187564043226314358984),(1326,136903694131257),(1328,34155991687204313848217632),(1329,544757697290793403921059741836),(1331,309519165923789313519502458912),(1336,11806353092076122865689),(1338,118761684885575),(1342,1558361475721682970),(1343,1121523315976626377),(1346,132506990485680),(1347,1085496717980950733),(1348,68915893012521213693763723),(1351,37783211944482009621430304),(1356,34156139369260888915304480),(1357,23878388113937700028153887),(1359,136355885252797),(1361,1040450275608019079),(1362,29319845686869884500394006),(1364,792729752825872427),(1366,12765561280206480253002),(1368,1026942225773822109),(1369,160949132097932087276167487502),(1371,1044962122310992040),(1376,1121521666105204940),(1377,1121523315305160857),(1379,1121521666105114777),(1381,13356005721448725102634),(1382,7708108006276379231926934898696224),(1383,1121523865061171353),(1384,9187564043226314375342),(1385,11806479192865622130720),(1387,98967590600758),(1388,11806479192865622065184),(1389,7121294487350735511648),(1393,5050854819189338528897934677377056),(1402,74962256293718159831400582),(1405,53332555817014),(1406,16644784218),(1407,12986944727089064362016),(1409,14020088505352482938909),(1410,11806479192865420779552),(1411,114859759342597481028821024),(1412,117269494144196338226946082),(1413,122407096840658888262115334),(1414,11806208973589042167833),(1419,120960977551507),(1420,29319845736440270149992480),(1422,3624149017),(1426,15436611648),(1428,1855536378965327904),(1429,869296444452053046),(1431,98416425255046),(1432,106115288629401),(1440,1040455772025503878),(1441,9187564043226314383574),(1443,127008760782983),(1444,1040450275608436886),(1445,1121528813870399654),(1446,11585118260682304167978),(1447,1121528814205796553),(1448,129207784546474),(1449,1884238),(1450,1884256),(1452,7674768869354546372744),(1453,1884374),(1454,981868288160776225),(1455,1914091971288039472),(1456,12987070831177165439005),(1458,131947905556534),(1459,14631485530),(1460,98967590600734),(1465,995415378779332754),(1467,7674566196924746129544),(1468,12322906976431257542726),(1469,12322906976431257542670),(1471,1053962723422060682),(1472,972895731106119826),(1474,124806650757288),(1475,990912328102027403),(1476,1058466873409249419),(1477,12987016787981905813536),(1479,7969898769480768733332),(1481,1121528814205984944),(1483,12765628834750780792858),(1485,1026919682631073959),(1486,990912328639144093),(1487,13355929156955920621615),(1490,1121523315976298665),(1494,1012654900665982928595003260938),(1495,990912328102273181),(1497,1058466323049701515),(1498,37783101309053563100954672),(1499,8412710711340798935190),(1501,1080993118353236138),(1503,15348200029416728420384),(1504,15435489310),(1505,1884190),(1507,810742502202212376),(1508,98967590600782),(1511,119853948862539),(1512,264946977058585753522872246294),(1514,1035926881885814886),(1515,225322920576877649162462814222),(1518,279803768724178316658479456278),(1519,12322780866295170981919),(1521,6442835983),(1522,11806425149670160719904),(1523,11806208974138932191257),(1524,1121523315305357481),(1525,1121498024188764299),(1530,106114953126000),(1531,1581102),(1533,123315045737123898500644930),(1534,1058470171944280203),(1536,6936696433977169445003),(1539,2069018727022511956627962493747206),(1541,1080992561818869838),(1543,1085496168627544240),(1544,1053962166686457949),(1545,126456722620471),(1547,12885540897),(1550,1026919682966642856),(1554,1884275),(1555,6862891410292029530143),(1557,8855491099955487432747),(1558,2031740),(1561,10551974491763392094230),(1562,16644522042),(1563,8855301930079440609313),(1567,16644964464),(1568,15436283928),(1569,981883686357368922),(1571,1116978477548707933),(1572,85768417288270),(1573,1080949679992873053),(1574,12987070831177367224352),(1575,131957099700302),(1576,14020606488578863251516),(1577,264946977058585738679398121486),(1579,1121528813870252225),(1580,106115221528733),(1581,8043649714780571410522),(1582,75264487757631218289139880),(1583,2535581004225146087821917471105046),(1585,981886981669904411),(1586,1035926881885814839),(1589,6493974575107688980616),(1590,46849454574777929994330134),(1591,8412584596254762442891),(1593,1058470170803527819),(1594,86446239720557494717898774),(1596,564558995374124356240726499467),(1597,62870636657588968335949958),(1599,8855401009271242760281),(1604,11584825526706189361181),(1607,15827815375332908326944),(1609,114852565058373787260248124),(1610,13614206068893428342816),(1613,6936682921528952782988),(1614,1035933474257379361),(1615,7084207325725359611937),(1618,864776896872423488),(1623,12766200791903456444442),(1628,1053963273782313099),(1630,990912328303599755),(1631,13577312604388730609711),(1632,990912328639283339),(1635,1414215499172503602),(1636,594267437744877703247732015136),(1641,12765561280206010277919),(1643,15436824666),(1644,16644915306),(1649,128655746220065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568486 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdcc47585bd0999 0x1dbc02b805500da 0x275c05180990126 0xbcc5958a490fba) (w 0x3440c987c505ee 0xc408f82bf01ae 0x1f4c00e802d010a 0x1b200ec0d90302)) (q (w 0x3441b9876f00ae 0x6043e9816901ae 0x275c110402d81b2 0xb606c802d0063) (w 0x35464d83330441 0xb606c802d15ae 0xd6408d846911c1 0x1f1405f80c713ae))) (q (q (w 0xb402a81930ede 0xec01f80d90302 0x740418089007a 0xb405b8220805b) (w 0xb600e80890f9e 0x7401e803101b1 0x1b62dc80028063 0xd640478169124e)) (q (w 0x1f1401d810f020e 0x1d2405e87dd0326 0x2ac401881810f9e 0x7401f87d301b2) (w 0x1d2405e830c8107 0x2160c080310f9e 0x16742ca80c511d1 0xf9c1b9844b0dda)))) (q (q (q (w 0x1f4c595827b013e 0x124a044c0d90302 0x10a4044819b01ca 0x60406c81690fa6) (w 0xb401d80850006 0x6043e78749017a 0x2ac40c987c50062 0x7401f87d301b2)) (q (w 0x2cac1d7402d8106 0x1f4c016806b00d2 0x64c3e280d90302 0x29241ac402d8106) (w 0x3640c080d5022a 0x23c59583588107 0x20c016817300d2 0x7401881930f8a))) (q (q (w 0x145200ec0d90302 0x1672016c5570772 0x2c7438240318516 0xb8c00c401d803a) (w 0xb8c56940838f8a 0xa042c01d0f8a 0x199a044c8e1061a 0xa8461a4093949e)) (q (w 0xbb41798010816f 0x99c5af866a817b 0x30446b40d997ca 0x306444802711ce) (w 0x1e4c3e98ac10da5 0x3961d689c509d2 0x10143ec87e70139 0x27c426e411f8fa6))))) (q (q (q (q (w 0x14c3e7801d023e 0xdd41d287c900b2 0x39445088770ede 0xdcc25b83b51196) (w 0x1e4c257878b138a 0x9c14d82bb075a 0x3963e984e90182 0x1d243ef8a1516c1)) (q (w 0x2e742578729024e 0xeb423780dd003a 0x30443b87cf08e2 0x2ecc07241298fa6) (w 0x2b0445082430ede 0x9c14d83ad138a 0x672072c7d30182 0xac04d809d1492))) (q (q (w 0x5ec06e807108de 0x187c3a4801d02f2 0x11cc23884db0d5a 0x224c1f383ef1142) (w 0x49c0a2814909a6 0xeb400e86d301ca 0x12dc3e980c10576 0x27ca04ec7cf0dda)) (q (w 0x1f243e783e5023e 0x11c444088c706e6 0x21e445083830056 0xed40a483751126) (w 0x27448184af0252 0x7401382bb0182 0x272a015c3ad0fa6 0x8d4274409d89ce)))) (q (q (q (w 0xeb43e9846f070e 0x39645089030056 0x240c3e983a70469 0x39401a88a11342) (w 0x1dac1a9411f875a 0x27447f89450f92 0x27d41ff811f09d2 0x5e430f87cf0d5a)) (q (w 0x39406e80f70e92 0xac00e88a108e2 0x2761d684af024e 0x15f43ec85790f9d) (w 0x23fc3e4838b0a0e 0x11c422388c706e6 0x21fc2ce83750742 0x1dbc05f80c508de))) (q (q (w 0x12bc1da805d013a 0xeb43e9801d1206 0x168c018409d8056 0x1f0c1918a8f060a) (w 0x1e8a018c7df003a 0x47e28f80e5867e 0x1f2400e83750876 0xc43a48aa513f2)) (q (w 0x285c3948839024e 0x101425b83ad1562 0x1f3c0f386b70c1a 0x11c43e487d3013a) (w 0x139c3eb4129803a 0x138c3ef89d51122 0x1ab437d802b0fb2 0x11c43e487cf03ce)))))) (q (q (q (q (q (w 0x1f640948489003a 0x49c552874882cf 0x3740b383b51072 0x10140948367176e) (w 0x12dc1d6801d0fb2 0x1f243e9809d0f9e 0x132c01887288253 0x1d240bc80dd176e)) (q (w 0x183446683ad024e 0x1f4c3e784db0d6e 0x27425b8471003a 0x135c04287de8063) (w 0x23144e28ac11172 0x22a41d687c30062 0x1f3c26d86b70cde 0x12dc238801d0fa6))) (q (q (w 0x20a018c129013a 0x5e40be804909ae 0x2b0445c80dd0e0a 0x12a41f088c511ae) (w 0x22a43e3876d0fa2 0x1adc30c88cd0cde 0x743e987cf09b6 0x1d2404e84b708e2)) (q (w 0x47c0bd40838252 0x1d240418839024e 0x136c35b88cd0062 0x12dc238801d0f9e) (w 0x2c0c3ef4031813a 0x27942aa86211266 0x1f0c3a487290aa2 0x1dbc5d987db1186)))) (q (q (q (w 0x12dc00e84a9017e 0x21fc06e88a1013a 0xf62041c3ad0062 0x137426d8b8b08f6) (w 0x1f62042c6ad0dde 0x253c4538891169e 0x1f1c3e887df010a 0xdd404e84b7003a)) (q (w 0xe343e4836f0a7a 0xed443b84e70716 0x6b407a87050a8e 0x2cbc2ce85a30056) (w 0x21fc041878b0792 0x1f3c1d680311142 0x23344f287488107 0x12dc00e85f50df2))) (q (q (w 0x1ca4191887f01ba 0x13a41c087df1562 0x1f4c01888770056 0x6c3a44085813a) (w 0x2142d1859d0516 0x1f1c3b687d10f86 0x1f3c5588729075a 0xac27483810fbe)) (q (w 0x2743e9803110ee 0x1c94072402b8106 0x1d243b78a41076a 0x74041802b077e) (w 0x21dc1ba88a1075a 0x1f24018887f01ba 0x139413887d88057 0xc3456084cc8063))))) (q (q (q (q (w 0xc2041c7d30b86 0xc3404187d9055a 0x6644a34031984a 0x14ac12687c513ae) (w 0x7423885170402 0x81c1aa40858ae6 0x147c28981c904ae 0x79c35b892f0f46)) (q (w 0x147c1fd409d803a 0x63c042809d06ea 0xc3461287a30106 0x79c356894f080a) (w 0x11c400e80310f9e 0x26c46e8512813b 0x237405140e583f6 0x10ec1ba851304b6))) (q (q (w 0x782072c0e500e2 0x1f143a4851f04ce 0x1ac04280e50332 0xd9c3e3876d0fa2) (w 0x740f386b7080a 0x1f3c0c7809d08e2 0x133424687a30106 0x3094018830d0b86)) (q (w 0x1f1445b8ab6810b 0x25ac23b87030a2e 0x21435887d709ca 0xc43e4840503ce) (w 0x1f3c00e8471184a 0xc618687df0f46 0xc2042c2791089 0x2143ec409d867e)))) (q (q (q (w 0x1dba072c7c9080a 0x85208fc13f0286 0x16441828309045e 0x18fc57d8cd3172e) (w 0x37c306890f0c02 0x79c4fa86b70d5a 0x1d404287d9080a 0x1f1c3b687c900f2)) (q (w 0x1c14612813b003a 0x2743e18441091a 0x1f3c041824f0e92 0x2bfa094c03108e2) (w 0x4a446c861f0d5a 0x1d243e7801d08e2 0x1f12094c09d0f86 0x1f7c130827715b2))) (q (q (w 0xc4041801d108a 0x2b6419e87c482cf 0xcf40184193803a 0x11dc2ab84b28333) (w 0x1abc49986b112d6 0x163c4c983f28337 0x1f443eb804b0786 0x9ac16c806b0336)) (q (w 0x1f14586831d15a6 0x93c3ef81930332 0x63c265848d0e0a 0x1f2435789330c1a) (w 0x1adc33781670fb2 0xc422080e509be 0x1f3c238801d0106 0x1f0c09487cd184a))))))) (q (q (q (q (q (q (w 0x81c0aa404b813a 0xc1c3b7826100e2 0x50c56c831d13c6 0x25dc58b87c5024e) (w 0x183433787d3067a 0x1f7c00e84df0d6e 0x3094072804b07be 0xc41b387cf08e2)) (q (w 0x132c04e87c30e92 0x4a43e68083031e 0xb043a24031861a 0x9cc13789590d72) (w 0x29645a183b08097 0x1cac4cf88128107 0x19bc3778acc813b 0x4a62e287d281cb))) (q (q (w 0x13dc19f8ab718c9 0x70c0e281bf09f2 0xe2441f41558fa6 0x55409481c51252) (w 0x55664f87888253 0x59e458813b0a41 0x14e029805d02d5 0x1f8202ec1950b2d)) (q (w 0x5aa04ec09d0e56 0x62c383418f832e 0x59c3fd41938e96 0x14c0c2416790c6) (w 0x2c40af41998302 0x1f842ac8812837f 0x1cb4402880b101a 0x137c34e845e8387)))) (q (q (q (w 0x63c2768168838b 0xccc2db80d7032e 0x1f7a0e4ca570b3a 0x1f3c3e687c3008e) (w 0x13a0fdc749003a 0x2641f382811512 0x1540338c590136 0x65c09481410286)) (q (w 0xc42100c1291172 0xccc19a80110502 0x19c100816905d2 0x42c08981111172) (w 0x2407c819701f6 0xf407c40678252 0x4a4637410b8012 0x80621680028227))) (q (q (w 0x65c08581131801 0x2f2085c00901f2 0x65c08581251362 0x4a4033800901f2) (w 0x31641de80108217 0x3e408580d50212 0x183a10ac1290012 0x2bf461f8c2d0c8a)) (q (w 0x16fc66c894b124a 0x7ec18b81c90822 0x7261ff830d065a 0x15440e48ac3037d) (w 0xffc4b784b103f6 0x25cc04c831100b2 0x44c0b281610502 0x41c10a832d066a))))) (q (q (q (q (w 0x3e40cb80dd0216 0x18c2085c0670012 0xcd4089815d017a 0x420e4c129032e) (w 0xc02780d518b2 0x4a40cb89470b8a 0xbdc044804e842b 0x5040a181970212)) (q (w 0x3e4033810b0392 0x7241de82150012 0x19c08581430282 0x19e00480f901f6) (w 0xdca044c52f11e9 0xdbc102841b0082 0x4a445c84a703be 0xdcc5c488408083))) (q (q (w 0x81406b816503be 0x22e4020803d024a 0x274460785850ac6 0xa0c1ac833d0012) (w 0x106094819705e6 0xdcc50984430249 0x80c20581291172 0xa7402085270a62)) (q (w 0x6f417982830676 0xa1c63c4041832e 0x31ac0b4410b8252 0x43c05e827d00ca) (w 0x104089810b0212 0x3ec07c819700ce 0x19fa020c1290012 0x3dc3b782f70b7e)))) (q (q (q (w 0x2b045c040658082 0x4a42af40678252 0x42e094837281f7 0x1eca087c1291171) (w 0x4a44d741258252 0x4e094801282cb 0x32008c1290021 0x4a4418400d8252)) (q (w 0x7260948ac0832f 0x2ac20efc1291151 0x4a456342038252 0x856094887c840b) (w 0xeaa110c12912ed 0x4a45db42358252 0x96e09488d6849b 0x2582137c1290f6d))) (q (q (w 0x4a412142718252 0x9ce094858a8487 0x307213bc129061d 0x4a45cd427d8252) (w 0xa26094848e8507 0x116a14dc1290765 0x4a420942ab8252 0x7b609481ec855b)) (q (w 0xa9a15dc1290e89 0x4a422742a78252 0xba60948552857f 0x1322187c12908b9) (w 0x4a430943118252 0x9b6094826c866f 0x1e92017c129005d 0x4a405e43538252)))))) (q (q (q (q (q (w 0x30609480c0817b 0x1332025c1290095 0xeb426641298b96 0xdbe3c7834a86ab) (w 0x1bbc33283450cfa 0x2f7c40a434584ca 0xd6c1ae86cd0d22 0xe0e2ab882686e7)) (q (w 0x12344ac82d91565 0x16fc0c488250e16 0x172440e85cb102e 0x2e4c2b0885e8313) (w 0x16fc412438983e2 0x20740c487fd0712 0x20842aa824f0b92 0x14f41b9853f0706))) (q (q (w 0xdce2e588168313 0xcec1c1c2a10fc5 0xe0e19f83828743 0x6241d2c18d1035) (w 0x13ec3a7826100f6 0x16fc2e58825102e 0xe0c00387fd0b8a 0x5b20c4c3a1102a)) (q (w 0x10521d0c203027e 0xba21d4c35f06ba 0x2a1c451810b0896 0x13ea174c4e70fe2) (w 0x209440b85230a1e 0x17142df85cb09ce 0x6261c18189103e 0xd7e1af835d09a9)))) (q (q (q (w 0x6241c1c5c91039 0x1ff41d2874e8313 0x82c19281ee874b 0x190c36a834d069e) (w 0x155c36786fb0cde 0x1de41b0835d13aa 0x17240c4882104ce 0x1ff41d288270b7e)) (q (w 0xe1c0eb83a6869b 0x89410d81a904de 0x203c343810b16a2 0x209440b888f0f62) (w 0x207c27385bf0b96 0x1ea41a685c50706 0x151440f41d78676 0xea440c80c109ce))) (q (q (w 0x2f7c34689551332 0x1f8c1b0835d06b6 0x75c0df85c50e9e 0x75e40a83730f52) (w 0x1a3c1a6c8a71029 0xd6c413835f0d4a 0xd7e0c4882106ba 0xdce273833f0181)) (q (w 0x275436686910699 0x20644138373103e 0xd841ae835b06be 0x205c2e281891042) (w 0x75c2e4881d0b96 0x107c37241899036 0x6260c487c683af 0x2ada18dc31b1911))))) (q (q (q (q (w 0xd3614e84e7037a 0x4e603a813902f5 0x37e0c480df1759 0x301a1adc2730b05) (w 0x2ac0108393009a 0xd5c323843b13c6 0x860c4840500f6 0x42a026c18b10e5)) (q (w 0x52c3d643578786 0x52e03d861f129e 0x1ba1aec4190215 0x27240bc406f833a) (w 0xd7e2958918833b 0x1d9a1b0c4e71135 0xab45a4404d809a 0x22b426d43838216))) (q (q (w 0x2bf431b8b188727 0x60436243a59296 0x158c1b183b5074a 0x177c12c4215842a) (w 0x10441d68215074b 0x20241d3846f0052 0x2d1c42b8471055a 0x139c0048aa3070e)) (q (w 0x109437981248053 0xd32092c4e7001e 0x2bd210ac29d07ba 0x88c10a889b037a) (w 0x106c1c1836716a2 0x49431c84e7117e 0x106c23442158052 0x8521a6c2ad0706)))) (q (q (q (w 0x158c31c83e318e6 0xa4092834d09ce 0x4940d4805f06c6 0x139c1a68b510052) (w 0x440fa835e80bf 0x1fa20fac4e7132a 0x1eaa10ac6530c3a 0x4bc10a8a3701b2)) (q (w 0x1aac4b68185013a 0x2adc2cd851702e2 0x7d40de89130842 0x2d0445f84610822) (w 0x1c2aa856307d2 0x87411288390a9a 0x264402883c70446 0x2d441038029001e))) (q (q (w 0x14602f84e7069a 0x9740ed81bb044d 0xad42c089190532 0x1440d484250d0e) (w 0xd345a8802900be 0x3bc013405189ce 0x2d4402888c304b6 0x1462738029069a)) (q (w 0x6240be877f02f1 0x276246871a80bf 0x160206cc18906ed 0x144273880908ca) (w 0xcc1c383a681df 0x1bd41b240298052 0x20dc19f80070676 0x18bc5568c4c8067)))))))) (q (q (q (q (q (q (q (w 0x1a040c580cf097a 0x2dec1c7837f10da 0xcfc00387ab17be 0x187c4aa868f0d5a) (w 0x227c01986210c4a 0x1c6c3b088370772 0x2174229887b01ee 0xa444a801709fe)) (q (w 0x12341e640338312 0x11c425e8c3f1632 0x11bc2088aa3113e 0x21741dc83870066) (w 0x20dc4368029112a 0x1ab4626889e8067 0x6341b2812f8c3e 0x123461f41718ec2))) (q (q (w 0x2174406847102e2 0x20320b8c00710da 0x52433c41a987fa 0x312c26d4147828e) (w 0x1f620edc61f0d5a 0x5e20fac76101c6 0x11a423881f503b6 0x61c06380bf024e)) (q (w 0x21b43b0813f0e7a 0x1d840c3886c83b7 0x27443f41f58e7a 0x172c61f884b03b6) (w 0x1f642e287d9017e 0x76e246887e813b 0x1e2c4e284e7079d 0x171442584270182)))) (q (q (q (w 0x27400787d90b96 0x8762e287d8842b 0x212a10ac2151119 0x139c3ec85cb0b82) (w 0x8742d684270b02 0x223404e800f0016 0x7d4115400b842a 0x93204ec7610e7a)) (q (w 0x245c18d41f581ea 0x241456942159866 0x172c425421d897a 0x3d423442278fb2) (w 0x25541e984a08457 0x290c55286210d2a 0x11ec23f84bd02f2 0x3d438d889f0316))) (q (q (w 0x294238846901ba 0x21b43b0885d10f6 0x2c113842508a6 0x38c0978178814b) (w 0x1234115412f8316 0x30fc052812f0e36 0x21743ec8227084a 0x29643687610016)) (q (w 0x2612097c4250195 0x624301424d8312 0xa660c4867084bb 0x18ba15ac1890cf9) (w 0x6242fc431b8312 0xd7e0c485fc869b 0x2c2a158c1890561 0x62452643658312))))) (q (q (q (q (w 0x7360c481cc86ef 0x13821c1c18917f5 0x62400d438f8312 0x1ce0c480728037) (w 0x8da161c1890585 0x62409b42378312 0x7860c481e0826f 0x7a045c1890115)) (q (w 0x62400c401f8312 0xe9e0c484828033 0x8b21d4c18908e9 0x624400422d8312) (w 0xebe0c483c08757 0x1d820c4c1890689 0x12640b883b90296 0x225419d8837000e))) (q (q (w 0x22521a2c88d09ce 0xec61da83b906c6 0xcec0b8814b03c5 0x89437b414b800e) (w 0x12642aa83b10296 0xee463988948297 0x52c2f843b3876a 0x2c6420885990b46)) (q (w 0xcc33c88370766 0x12641a28687111a 0x1abc49986ad097a 0xcfc113889f189a) (w 0x20428384e88297 0x22320ddc1bb0436 0xc540dd822909ce 0x12f44bc8317067e)))) (q (q (q (w 0x1674007889f0b46 0x26045c082df0b02 0xcec61b880d0fb2 0x286c0f584670e36) (w 0x8bc0c482128377 0x1b74538834f16f2 0x243c0e3866f0d1e 0x190435d86a90d4a)) (q (w 0xee40458299093a 0x144085889507a2 0x21ec23683750702 0x11fc23d84710f2a) (w 0x3e427f84bd05be 0x10942088679008a 0x227c44687d90836 0x203461b871b18fe))) (q (q (w 0x223401982fd0676 0x62641b849918fe 0x5e20e3c14704b5 0x186400c88ed0092) (w 0x263435b866f119a 0x19c3ec871b09b6 0x271406e80f7096e 0x1e5443d825b095e)) (q (w 0x2284238800b075a 0x54c26d4019831a 0x187c30b86ad0206 0x38c2ba87a70c46) (w 0x227a024c18d05be 0x1c6c23982e10872 0x49c0a2873d0092 0x21b419d880d0032)))))) (q (q (q (q (q (w 0x1d843ec88a108e2 0x12619f80068033 0x43c23383750e4a 0x20dc3b083fd01f2) (w 0x12d44e280dd076a 0x203400c8147038e 0x6600583ad0676 0x12f442c87ab0091)) (q (w 0x22541dc886d113e 0x11b441b838b00a2 0x2232033c01910ba 0x19e23680670702) (w 0x6403380331119 0x19c238814a80cf 0x6a4436801910ba 0xcec0b840678676))) (q (q (w 0x40e19f88370032 0x10c42aa83b10939 0x137420183a70562 0x255449986ad019e) (w 0x1d843d686210c3e 0x374229887b01fa 0x23bc05240cf897a 0x6243b080f90376)) (q (w 0x20dc2e6889f019e 0xcc43681a90296 0x1c0818c3f111a 0x217419d8067067e) (w 0x3c02040198032 0x1060c183028067 0x34a033c20116e5 0x17143e240a58316)))) (q (q (q (w 0x1f7c37187ce819f 0x34e3eb87c30e52 0x40e61280c116b5 0x1d0a0a3c3ad095d) (w 0x154507891b027e 0x1b120a5c3ad04b6 0x4fc481891b0076 0x26fc08787430406)) (q (w 0xeb40a5825b10fe 0x52e02687210302 0x9ec3d082891411 0xec03580990502) (w 0x21cc3a1818d1026 0x5408587670302 0x134390884d1236 0x2a7c062859c82a7))) (q (q (w 0xc0688173031e 0x1d0c0c6881300d6 0x11a4085848d10e6 0x54c0b8c425137e) (w 0x1c8442687670302 0x5c20a9c14b009a 0x1c8442687670302 0x12346164171809a)) (q (w 0x54c0b8891b0d2e 0x52e02687210296 0x54e0a585b91149 0x17ac09082c70b69) (w 0x54c24682f708d2 0x6340c588130e42 0x52c3b3818110e6 0x104407181668297))))) (q (q (q (q (w 0x11bc39087670296 0x30b45518387091a 0x7dc00487df0eb6 0x1d6c1c3846f075a) (w 0x7dc0b34153907a 0x318a0b8c411075a 0x10144fa812716fe 0x5c4233847110e6)) (q (w 0x134150889f107a 0xd43b387210fbe 0x240a980dd01ee 0xa43ad40098ff6) (w 0x14141fd40098012 0x1b54497894f04aa 0x242412a40358dc2 0xd42bd85030a02))) (q (q (w 0x13627388be806b 0x54e3b3818d1025 0x23620b8c40503c9 0x17c20c1c4bd0caa) (w 0x9e4003418991f2 0x6ee14285d6831f 0x1f7c2aa84bd0311 0x7e429d8b9307fe)) (q (w 0x1ae44ac80810b46 0xfea0c4c7d90e62 0x1f820e3c4fd0362 0x3ca0f5c8030276) (w 0x2364458807906be 0x158c08540f38272 0x84e2e287ce8403 0x54a113c5c50039)))) (q (q (q (w 0x309c3a54229897a 0xb1e2df81628533 0xb8600e818b1279 0x42a181c4850745) (w 0x17bc5b485ab0a66 0xc560e489130bd6 0x14dc06482b911a1 0xc5433483670ece)) (q (w 0x1d841308b690b5e 0xd642d086590b8a 0xcec0c9801d070a 0x16bc0c086fd11f6) (w 0x1bba15cc2e10316 0xc442f984e31432 0x17a45ae85a30182 0x14ac3b0836b041e))) (q (q (w 0x6fc150875f03c6 0xc5c3b382270e8e 0x16bc15c828106b2 0xcec0c98751003a) (w 0x60417086fd11f6 0x228463d418b8316 0x13a40e488cb0fb6 0x30418884cb0406)) (q (w 0x64e1818a630006 0xcd4034827b0b8a 0xcec19e818b0382 0x740c082e10dfa) (w 0xa0417a83588317 0x1c6450087008573 0x1c6c29b84bd0202 0x145c23884890e42))))))) (q (q (q (q (q (q (w 0xccc33489130b42 0x89c38881bd05de 0xb860c580010dfa 0x2fa423889b509b1) (w 0x1c6a18ac6af037e 0x12f40e88315072e 0xcec18b87070e42 0x2f1c14082f50572)) (q (w 0x1c4400e818105c2 0x62c00082270dfe 0x1a413d81928003 0x70433a833b066a) (w 0xd0c0c082270002 0x1e640c586ff0dfa 0x64a000c18b003a 0xd442e2886700d2))) (q (q (w 0x62e4a5833b05de 0x64e1ac8c5915b5 0x419e81810316 0xbd44a5418b803a) (w 0xb440ba82568383 0x24bc3068607060e 0x17a42d185f30df2 0x1ee42928b550a56)) (q (w 0xd6418b8757003a 0x21cc435820f0302 0x7041ed87eb1296 0x62c19e80070002) (w 0x3be29580ee82eb 0x1440778033165d 0x252c5aa88b70052 0x3be0ba818b0002)))) (q (q (q (w 0x244c334810118b9 0x24bc5f1825282eb 0x14942bb820f0dc2 0x19a40ba851710d6) (w 0x252c3f5800710da 0x9ec433833b0b8a 0x3bc13082870502 0x619e8001003a)) (q (w 0x102077c4e7156d 0xcc0da40018002 0x744357404181ee 0x229443087f909b2) (w 0x16fc43887650c8a 0xffc1ef82210b8a 0x11c4246848b021e 0x48c06d81610732))) (q (q (w 0x1e7c020811d02ba 0xf4179810d062e 0x740008281077a 0x23ac0a740418302) (w 0x28405e828900d6 0x45408487270132 0x2861ac804f01ae 0x5bc17680690f41)) (q (w 0xcd43d040bd86b2 0x3d40a540db8666 0x282084c6a300aa 0x1e8408480690172) (w 0x36c1ac80bd05da 0x2f60c080010082 0x54405c80550141 0x310c02ac06902de))))) (q (q (q (q (w 0x42662d835905da 0xbb4433833500a9 0x2f408484bd0326 0x12dc02081810002) (w 0x5cc08c869680ab 0x2cc405ec069036e 0x4260a1813f06b2 0x4365c285c50181)) (q (w 0x4176811d803a 0x52c1ca81b68297 0x10409f81430212 0x6041ac8055096e) (w 0x17140a341098002 0x15425b801d0212 0xccc19a810c8213 0x7402a8109021b))) (q (q (w 0x43400e40558082 0x2cc41ac41098082 0x43600081810212 0x5439382030179) (w 0x28a00ac1b70076 0x5a4101811511d6 0x54019814302de 0xd64000810d00d2)) (q (w 0x2e3a00ac1810212 0x3d406883a10916 0x6040008109002a 0x31c08d8468802b) (w 0x1a40a88c9b04ee 0x3c07a80d10026 0x11a421f8066801f 0x77c5ac4013809e)))) (q (q (q (w 0x13c009810f0236 0x1a8c3688b848027 0x10b403380a11136 0x4c06b811908d2) (w 0xbb400788e905ee 0xbb4007806506b2 0x1040c0800106b2 0x1ec3be400f802a)) (q (w 0xcf4310800702fe 0x3406e85c50a9e 0x166a006c7730276 0x1bbc14982d70b46) (w 0x334c354890f0c1a 0x4e3b9813b170a 0x123438782270b3d 0x34009841108d2))) (q (q (w 0x295c06d8b8510ce 0xe1408982a718b6 0x3c18b8333066a 0x400e8055002a) (w 0x282a006c33b0082 0x16cc001400f81ee 0x2e40b480c50592 0xfc047848d0742)) (q (w 0x35407a879f0242 0xa7c2d982c8802b 0x5cc24681430006 0xcc031812102d2) (w 0x35400780150372 0x25ac3df400f85da 0x145c66986a51776 0x16042468acf0822)))))) (q (q (q (q (q (w 0x1e8425e82611136 0x89c11a8b8504fa 0x2da4433811d1886 0xcec007877317ea) (w 0xa1c02081810002 0x1602007c00d04f6 0x12f411380130822 0x2e14433811d1886)) (q (w 0xe141538a5701b6 0x3c18b832d0666 0x74020800d04f6 0x2da40c38866801b) (w 0x61c4a5400f8cf6 0x3c13d835905ee 0x40c0800d077a 0xd6417b86568027))) (q (q (w 0xef4007818104f6 0x24f4009800d0002 0x3c13d835905ee 0x400e8181077a) (w 0xbdc49e400f801a 0x1bc2009c001003a 0x78c2f585170b46 0xa842468acf0ec2)) (q (w 0xa64263893d0e8e 0x400e832b0e86 0x343918757001e 0xcec19c40138026) (w 0x4e007800d0026 0xce200ac73b10d5 0x240a019c00f001a 0x232425b896d076a)))) (q (q (q (w 0x1cd400a85250cc2 0x2d5201dc74310da 0x8ec124803b0dee 0x4b419e80070066) (w 0xc5c00687350fd6 0xce1138013001e 0x10600e86f7037d 0x145c2f9898913ed)) (q (w 0x24d456785a30e5e 0x155c32b848d05ee 0x9243a18041002a 0x1cf418b80010476) (w 0x340198339030e 0xcec1138013001e 0x119c2838a128027 0x9cc243841b0a96))) (q (q (w 0x9242bf8a850b06 0xcec1438227001e 0xcec19c80010026 0x2da007c00d001e) (w 0xa1c1ac82c5126a 0x3c176801d0302 0x61c32b40138002 0x7449e894b002b)) (q (w 0x6041ac82c5126a 0x400782ed001a 0x61c49a86568067 0x34000800f05da) (w 0x542e284208083 0x3c006801d0082 0xec0ba894a802b 0x4b43a183230b8a))))) (q (q (q (q (w 0x7400a87350fd6 0x34009800f037a 0x360198275000e 0x24f424685c51275) (w 0x3c0068001003a 0xe0408540018676 0x3e1e28270801b 0x15ba009cc9d10d1)) (q (w 0x437a80f71546 0xce2dd8012802b 0x147201dc5bf0039 0x1bd400a8041891a) (w 0x4fc25640158002 0x2e1c0aa40558846 0x40c2801500aa 0x50c113883880ab))) (q (q (w 0x40c2801502aa 0x43c363406580aa 0x19407a80d10406 0x61437a80550996) (w 0x54c43940558002 0x5bc06a808c80cb 0x119a047c06300ba 0x2641cf808f094a)) (q (w 0x43c085803f0136 0x18c02c83c513be 0x40c286f50302 0x80c01f83528143) (w 0xadc0a640b98996 0x108c06580b902da 0x604050815501a2 0x40c286f5002a)))) (q (q (q (w 0x50c09f81548143 0x40c280550142 0x1c7424e4055802a 0xee434689550b4e) (w 0x176c21640a196f2 0x2e61b683e707d6 0x437a848d058d 0x31606b805c817b)) (q (w 0x3d423285c50099 0xe7c00a838b003a 0x10b2065c0010dea 0x103c1b680b9018e) (w 0x32c23480510ad2 0x1bd40c0803b02c6 0xe7c00a838b030a 0x402a801d017a))) (q (q (w 0xd2413582368173 0x21b4165820d1282 0xc1c43287570a4a 0xee418e89e7060a) (w 0x262c3b040cb8542 0x114065813b0936 0x11a406e80f502aa 0x233430689551266)) (q (w 0x1a4c34682a10822 0x2e46718b790142 0xffc032831d017a 0x15432f84f50dea) (w 0x541ba8001182e 0x2f400e40b9803a 0x32e20d8466817b 0xa8400e40db8b8a))))))))) (q (q (q (q (q (q (q (q (w 0x2545f5842e81ef 0x1bdc671409584da 0x128c12f83b903ba 0x5ac1f4812700b6) (w 0xf401f8107081e 0x60403e80950132 0x6140318c170dea 0x1c7430780c88213)) (q (w 0xb2c360410d8ec2 0x99c48a86650c9e 0x44e4fd86210c3e 0xd34106826b0bfd) (w 0xa341488ce30e2a 0xc1c02d88e30596 0x5ac02989410d82 0x1aa408388cd0c1a))) (q (q (w 0x1f404a81090132 0x21944368113000e 0x4340c6813b0f0e 0x6fc0b18065063a) (w 0x6043e080670b7e 0x305c02a865f07fe 0x18c02286f5003a 0x540aa80f7030a)) (q (w 0x104423680dd09ea 0x2e400080bd08ce 0x2e405e801d01b6 0x11407a846c808b) (w 0x437a80b9017a 0x5ac0638468808b 0x1b1c048810b07ce 0x34407a81810ca2)))) (q (q (q (w 0x338c114869880cf 0xe2c3bb85890123 0x13d41ff801506ea 0x1544028c170cbe) (w 0x123424580450e9a 0x43c1f581df02d6 0x61437a80d10302 0x5ac063846f0002)) (q (w 0x19c08781df07d6 0x1bd40c080f501a2 0x2522033c001030a 0x437a848d008a) (w 0x2f600080ce8173 0xfa405e83630121 0xe7c1c5810b07be 0x197c27a83ff06ea))) (q (q (w 0x1d3402a8805182e 0x2460008015008a 0xc5c1b1860f19c5 0x42c029804f07d2) (w 0x25404c803f020e 0x27ec0bf800700e2 0x12f466986a9119a 0x13d40c0894900ca)) (q (w 0x7ac4028c170cbe 0x114139880d0e9a 0x54033815500c6 0xc00086f5030a) (w 0x104423680dd00aa 0x2c404880b908ce 0x1f04000801d09ea 0x14e02a80b90122))))) (q (q (q (q (w 0x106c22885ab1291 0x14c24382270006 0x437a8185008a 0x1a8c047404580aa) (w 0xa029c0a30136 0x31c4cb4067844e 0x34420e84690216 0x42b7408f81ea)) (q (w 0x14e03180528123 0x1b1a033c05500cd 0x10404740958916 0x40c0809500ce) (w 0x40c280d101ea 0x14e08380528083 0x63a047c9cf0195 0x15542b580959192))) (q (q (w 0x484047810b07e6 0x441dc82c5057a 0xf401f824119c6 0xc5c04d809f11c6) (w 0x13c09386a300b6 0x1140c0816b0332 0x305c02a865f09ea 0x1040aa80630122)) (q (w 0x19c0008185002a 0x604029404f844e 0x1040aa8055008a 0x6140278067002a) (w 0x7e409140538002 0x27a02dc03d0146 0x4404682490e66 0x11b41c0810b00b6)))) (q (q (q (w 0x244022818100a6 0x54020815500c6 0x13c06b80d500ce 0x4c2029c001030a) (w 0xfc008810b048a 0x1a8c04d809f007a 0x35406b80530d96 0x5540318067009e)) (q (w 0x540008181030a 0x13e020804500aa 0x1b2c0b986a305fd 0x11403681850302) (w 0x18c246816300aa 0x61400a804102aa 0xc4a029c001009e 0xf5c671855504c2))) (q (q (w 0x16e400188e307e6 0x1f43518c17000e 0x114038805900ae 0x15432f84f50122) (w 0x58c243848b0216 0x1040aa8063091a 0x40278185002a 0x155404a856c80b7)) (q (w 0x338c09383f30772 0xc028805d0332 0x305c0c280630cbe 0x45c12085b90002) (w 0x16c04d809f0222 0x58c0318053062e 0x61427a81550216 0x13c243848b091a)))))) (q (q (q (q (q (w 0x5400081810082 0x1bd4048804500aa 0x1645bb40418002 0x80c0aa803f1196) (w 0x51c3c589c503ea 0x540c08145075a 0x10400081850dea 0x116001816e807f)) (q (w 0x1040c0814100c6 0x4f4068812e809f 0x10400a81550b5a 0x5600081850dea) (w 0xafc0b183610065 0xbe0c0809b005e 0xce47185c90025 0x18c087802f00b2))) (q (q (w 0xf40018737003a 0x13c198832f0022 0x61419f86f5007e 0x10400a82250002) (w 0xbc1e38032805f 0x10400a801d044a 0xfc027830b0002 0x1040008185002a)) (q (w 0x35c0018736805f 0x10401f86f5005e 0xbe0008185002a 0x172414d83810025) (w 0xfcc0fe810f0216 0x35c00e81810146 0xcbc008803d0e6e 0xfc00186cb0662)))) (q (q (q (w 0x61400a80630282 0x4e00086f50082 0x99c4998c931009 0xffc5bd802d0d1a) (w 0x197c0d4856d0026 0x1b6c003802f19c6 0xcc418b8c1700e2 0x18400186cb00ca)) (q (w 0x540318141007e 0x4e00081850082 0x4c13982850145 0xcbc06b8011007a) (w 0xc36587370662 0x50401f86f50302 0x61400a80630082 0xcbc0b440138002))) (q (q (w 0x2ed4032403381aa 0x1b2c03d83170e3a 0x305c00183b9120e 0x98414283ff0352) (w 0x4401e89730136 0x86410f8057000e 0x338c01f865f040e 0x5040318033005e)) (q (w 0x437a8185002a 0x26a027c1810082 0x11201ec03d0796 0x16401e80110662) (w 0xbc019804f0026 0xfc00a814100c6 0x61437a80410302 0x1784000c2270002))))) (q (q (q (q (w 0x216c1d681e48023 0xcf4003807b0306 0x101419d87f30022 0x256444c8835112a) (w 0x178466c848d05ee 0x1d7c3eb85c51116 0x5603d81e48027 0x1d7a017c4b71971)) (q (w 0xeb444a8405002a 0xcec3f985c50542 0x20d43eb80110bc2 0x25d2008c33d000e) (w 0x20d419e80071822 0x4c38c87d70022 0xa8419d87f28023 0x443af40138fae))) (q (q (w 0x1ae2008c013112a 0x55a009c9590582 0x178c34484c1088a 0x44435401580d2) (w 0xf645a88528067 0xfe0d0819f04ad 0x1f0c39484bf0d09 0x2ec2e58b670f9e)) (q (w 0x1f5c2fd87d88083 0x1163e487c30e52 0x252a027c5cb0039 0x1f74616831d0c2a) (w 0x14e05b8c351292 0x1563f588c10fe5 0x14e57e851d00a5 0x37407880510175)))) (q (q (q (w 0x14e0298c3e80af 0x252c02cc8ad1549 0x79a02dcc350276 0x1a3c3568b790722) (w 0x105c2d386a5121e 0xb0c12e83af0d36 0x10dc2a184b900ea 0x3b407488970772)) (q (w 0x1e743ee805b00ae 0x252c20288df1106 0x16e61a813b124a 0x177415786bd0569) (w 0x12e425d85d908fa 0x22c455289f50c3e 0x2bc01b405d8276 0x1ab42d381e713fe))) (q (q (w 0x186310861f12aa 0x229c18c868f0565 0xdd405680a71406 0x11b453080f3056a) (w 0x17442ec848108fa 0x3742df84710baa 0x10dc25d84b900ba 0x213c2374065880a)) (q (w 0x15e43568375121e 0x12ec030806503ce 0x1443eb83b9086e 0x1f443b6805d01ba) (w 0x30d4202805b0b7e 0x252c49288e111be 0x2524029830d15fa 0x634000893880a7))))))) (q (q (q (q (q (q (w 0xec408405b80a6 0x137201dc05300b6 0xeaa029c401098a 0xb94302805b8116) (w 0x304470405d80a6 0x18618684e70076 0x1e4c20f85890099 0x3c1ae404d89ce)) (q (w 0x1f72007c143095e 0x15646164065816e 0x19e20287f90e82 0xe1c50d815908dd) (w 0x272c65c867f06ce 0x1a61d688f1110a 0x12dc5c587971149 0x1fe4470806700d2))) (q (q (w 0x227441d889710e2 0x58c186803b00ca 0x85c0bc406580c2 0x6ac0d6802680cf) (w 0x1b62df802a80d3 0x2382046c0ed02f9 0xc3401d806d80da 0x138c2cd403b80ca)) (q (w 0x14442ad85a30a82 0x9443ca4065841a 0xec4a4408f833e 0x4dc42a85fe8077) (w 0x24c1a540918276 0x6aa04ac5550127 0x21c204cc5811972 0x224204dc89d02e2)))) (q (q (q (w 0x724009403b8076 0x1dac0dd85630576 0x3740fd40138412 0x121404fc56908d2) (w 0x2ec00983ff04e6 0x4e01d85c50b86 0x13944ec827903e1 0x27a051c03b0026)) (q (w 0xffc13984850b8a 0x4c27280830146 0x159414140138076 0x3ec1568a39146a) (w 0x148c08084e71232 0x27e29d83368107 0x2762051c4210f75 0x25a053c03b100e))) (q (q (w 0xa1415d80410c16 0x112417d852304fe 0x9cc2608485088a 0xec0098083014e) (w 0x24bc01f81e08027 0x25e135834e8083 0x2d92053c5c30175 0x17143e140ad8b8a)) (q (w 0x2f62e287de8173 0x1ab4234890f14f9 0x2ec26e80dd0062 0x28ac25e80470b8a) (w 0xb6c04840c78276 0x31c2e287cc8197 0x84c05680b9017a 0x1fbc3f240ad8026))))) (q (q (q (q (w 0xb3c35089e6817b 0x85c46d88b107ea 0x31e09d8405113e 0xb3c628890b15a5) (w 0x4ec10b88b100ae 0x31c3de883d063a 0x31e5b281b1017a 0x7a204bc2dd012d)) (q (w 0xd3436181b3035e 0x33e09a8b0706ca 0x2a92046c0790119 0x234067805500ae) (w 0x25ac4998139012e 0x1abc33788cd121e 0x137435b86ad0d62 0x1f943fa87c3097a))) (q (q (w 0x13fc3f687710ff6 0x2ec02887d680ab 0xc7451584bd0f22 0x1f7c3e487d901ba) (w 0x11a04bc13b03f6 0x246a067c21d059e 0x42c2128b510446 0x139c3d8880f0322)) (q (w 0x59c53a83f681ab 0x1c00480d503ee 0x189423884cf0d1e 0x33c09d88b113ea) (w 0x10441ba80a081ab 0x1c84246846908da 0x37402b80e31132 0x33c42880cf01aa)))) (q (q (q (w 0x25c067889f107a 0x15606385cd00aa 0x1e1459784250b01 0x203c0858b510446) (w 0x139c3d880510052 0x137447b8432812f 0x1e401186d88143 0x2441c8839d0ce6)) (q (w 0x2f9c16d82cd074e 0xad2011c31d15a6 0x25ac046867306ee 0x8c332866b0c3e) (w 0x2340654023917a 0x1adc33788cd15a6 0x131426180670046 0x1ba413582690142))) (q (q (w 0x1c04b885b0aae 0x1e0c01d85cd099e 0x1fa418e885d10aa 0x142c2f3402388a6) (w 0x168c103807d04be 0x98404988f30f0a 0x1c16782d3084a 0x2a8c234846d0dd2)) (q (w 0x216c2468557071e 0x8c06e80570c56 0x21743e688550076 0x218c5b387e9063a) (w 0x2b406380551056 0x1f3a009c03b0026 0x214c01e887310de 0xc3a009c0130fd6)))))) (q (q (q (q (q (w 0x160c2c285630a5a 0x2334012402384e6 0x96356894f0d6e 0x309202ac2670069) (w 0x9e401140678026 0x28ac3ef407d854a 0xd0403e8b5a811b 0x1f6033803b0026)) (q (w 0xc7425e81d1177d 0x57c5a9888d0eb6 0x4c033807d19ae 0x243c23880e480cf) (w 0x12f44f384ef0d52 0x222c5a9875b0772 0x19c66b815f0276 0x4c5aa80130076))) (q (q (w 0xaac244819680cf 0x221c02086e080fb 0x1ec133837d0af6 0x1a4c3148468812f) (w 0x101421d83fb08e2 0xda424482428143 0x1ad418240ad86ce 0x12bc14585a3024e)) (q (w 0x712063c5810b32 0x5dc1bb80d90752 0x32e03a80790266 0x280c48a82a30609) (w 0x5e415783a90c42 0x2545c940cf93ea 0x12c18e82d90b46 0xc43ef89590d72)))) (q (q (q (w 0x2e401d83410b8a 0x25627581028097 0xbaa025c0670096 0xa3c50186110116) (w 0x4b410a82af13ea 0x33040d6408b84d6 0x11a450d844b0c6a 0x42a05cc419047a)) (q (w 0x2e43c680d58a52 0x1fc554819c8173 0x3c13881ad024e 0x30c04587290406) (w 0x119c130826901ba 0x14242838cc908da 0xf441e1878d0a2e 0x173405c836706da))) (q (q (w 0x1f64018876d0fa2 0x13943e187df063a 0x130c002407f96ca 0x24842ae8b8b0736) (w 0x99c30480250042 0xc74229807b012e 0x80c207806e800b 0x3d425789c50086)) (q (w 0x5c42348071017e 0x865fe86390846 0x115407c80c5079d 0x42c20c8469095a) (w 0x29742f940438406 0x1b5c337893315a6 0x1e3428b84770dc2 0x10c1b68557063a))))) (q (q (q (q (w 0x843eb80d3023e 0x1fc53f8ba50f36 0x1f645b28005000e 0x1f0c3b680310fbe) (w 0x12c03385cd0f92 0x29c2e2803b09fe 0xd02002c067012a 0x2b41d681ed010a)) (q (w 0x2a9425b81048043 0x2714093890d017e 0x141c14a85ab0486 0x21fc450887701ba) (w 0x10e06083ad0932 0x12e4e280e318d9 0x11c424681c90e0e 0xac1d680bd0086))) (q (q (w 0x25e4165809c8087 0xa5425b83110b46 0x3740d685071972 0xeb443f88a110ee) (w 0x227c18e800b09ce 0x271409385748017 0x12340e4871b00df 0xeb444f831d0016)) (q (w 0x2a9401781ac8017 0x90c4e28127017e 0x37428382950b56 0x139c1d6887f10ee) (w 0x7240258720805f 0x240178471091a 0x22840174009875a 0x19bc3b189f4805f)))) (q (q (q (w 0x79c4e286b7024e 0x2401784710392 0x261d6800b080a 0xb2c4e2860d198d) (w 0x17cc04982430df2 0x141c14a85a30b56 0xc741d6887f10ee 0x724037870c8017)) (q (w 0xc74605800b091a 0x840218009107a 0xeb401580c109ce 0x2601d800500ce) (w 0x9e431685cf05f5 0xec00283410a46 0x56c07340218012 0x49c08f83df019e))) (q (q (w 0x1f4425784ab1396 0x17b2025c2610eda 0x1adc28b866f1442 0x33c22c81e71532) (w 0x12c20885930196 0x1ba425b84c3098a 0x1784022855714ce 0xc743b687d109ce)) (q (w 0x115c3e187d90fbe 0x1163e48b650176 0x2e2c2d18a0d0d5d 0x12ba025c4b708d6) (w 0x8fa037c8bf0b12 0x18e40ec810b0786 0x134025806f084e 0x1f7c18e87d917fa)))))))) (q (q (q (q (w 0x1aca025cba50f86 0x2a641c18517071a 0x33c075845904ba 0x131406384110196) (w 0x299c37484b70986 0x1f4402585e10aae 0x1f643ef831d0eda 0x1c03a80790f86)) (q (w 0x2d9405d84570a3e 0xb640cd404b8f92 0x79c35b866f15a6 0x139c02285e108e2) (w 0x1f643ef831d0096 0x842e587c30f92 0x1403380090176 0xac5ad40098076))) (q (q (w 0x10d41c8891c8043 0xedc03284df09ba 0x109414e8bcf16f6 0xfec1fc837508ce) (w 0x28c40d8803c808b 0xb440e580450612 0xcc1078987169a 0x192434786ad0d92)) (q (w 0x187c48a89991266 0x1eb403d86210c4a 0x244c150833d000e 0xcf42328b40807b) (w 0x14401484e70322 0xc84048403d807a 0x1b241848607169a 0x67c16881cf0396)))) (q (q (q (w 0x189432d89150d1e 0x1eb403d820f0c42 0x31340d840458542 0x1145fb404b89be) (w 0x118c28640458066 0x11402884e7074a 0xd8c605403d807a 0x1ab426d82b10aaa)) (q (w 0x188430f83b51266 0x12f44e384070812 0x20f441b88b1008e 0xf4415882f105a) (w 0xde201ec2a10b9a 0x192c3138691038e 0xdd45fb807b130e 0x11601980dd08da))) (q (q (w 0x12f45cb891103cd 0x1c4c390871b0276 0x114238848d0c56 0x31645e440458066) (w 0x24ec56182f70e5e 0x20f4386801b091a 0x114417882d0ef6 0x15c07182d505a6)) (q (w 0x1fd200dc2a1007a 0x9ec27d80bd15c6 0xf64898be90ee6 0x1adc4668c7517ed) (w 0xcc01e8471189a 0x1fac3fd87e9097a 0x8b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761313),(1,121510666362994),(2,58035302048264908162990111),(3,1425454),(4,69822550470192000674299935),(5,186345023701363819426998471120395200960123084848160800),(6,1040449725651321031),(7,8117553798961519894667),(8,128655813328993),(9,69823509727954359602642975),(10,75264524642080826546430066),(12,1080982120619196528),(13,338959623333730665205841571013688574607391),(14,442401),(15,1022662088029581465168818470943),(16,126458534969398),(17,616566986015689263431630061682),(18,874050957662197947152369704974),(19,1017933926738837618),(20,1058472920454586482),(21,120410952581174),(22,309519165923762285324668370958),(23,2776757235845384291216708289341181928526839839),(24,14563565622),(25,15705055338),(26,34155954793723862473629710),(27,34458075608697675058839570),(28,15200626076826045120544),(29,136352328269855),(30,22747195261072298888560849613572351843484236726304),(31,166029410197518),(32,1072086299564922611997035716622),(33,338961118978907158253076594251496232845343),(34,2776761319898381055478594964039288238677155862),(35,309514329630138465305336471574),(36,1531950),(37,106394327545096192712704032),(39,712737),(40,1058472920454709362),(41,12987070831176561827872),(42,34155954793723863614480398),(43,71032915135853724371771415),(44,5030577359834096308033513687564310),(45,8276094665860160089348510792810521),(46,3925101312742167678799194081404364583195639833),(47,1002817873374779577945752330262),(48,9150643533478849101855),(51,8043645209524763361311),(52,8080642258478279213170),(54,136354139676786),(57,14942074387581001416719),(62,9187564043225978822771),(64,9187523502581048737944),(65,9187564045425673191538),(67,12322785372643577421855),(68,9187564034427402395801),(70,29319808824921779423412255),(71,11142914320168420458531),(76,579424250811919991410277793906),(77,5030631859120908044558163366895630),(79,9187564043225643221106),(80,4361238033757342429150546114109454),(81,1121523862712033394),(82,29319661219454987001913369),(83,14362820723),(84,7084112724291507142688),(86,9187519000632232583282),(88,15435522103),(91,136355616604215),(92,616563963406010338278819594355),(93,14362820694),(96,1017933926738903154),(100,127001244287006),(102,12953460790),(106,1121524415823773900),(111,15089589791725851959306),(115,14362542103),(119,8671014676762310541426),(125,1085496717980836020),(128,1121525515335147634),(129,126459005591738),(133,14228750536),(135,119311441690777),(146,74962071826271373609713778),(148,1753143),(149,279803768244540444497489870862),(163,990912328974418034),(175,15436562490),(178,9187564044875917402320),(184,542281209981927381692559122446),(193,309514329630138465305336471566),(196,338959623293108888362511279477988266524704),(209,18943669410329915909079727572120764447),(210,2973983),(211,91819019944070),(214,124804368777350),(217,14905419600110310195234),(223,15436562487),(225,594281948101817467360734871584),(228,136903762043084),(230,255045873156951779398740230154),(233,10847144912192706764806),(234,14508844018487257410486286),(235,1121520566727778418),(237,9187464955233519714418),(241,1080992561818869790),(242,542281209391555010140188172302),(245,8043645209524696244251),(246,75264155635162102235725938),(247,61146921975065661993044060364001869858),(248,9187564044875917443246),(249,842259452384034894),(253,981886978717302806),(255,1053962164874338334),(256,1085497818096500936),(258,136903761952921),(275,942113),(277,972895731106128019),(278,3166841946426044148029137236295895989476368410),(281,7969961829221534875678),(284,309519165923766780676683456544),(287,9187537018878160076914),(289,69823546729544850863652978),(291,279803768724232379098615513114),(293,1121528814138876077),(294,264949393471234821048244518918),(300,1121530463406276722),(301,986406526230118514),(311,98967590625448),(313,16174973137),(331,36574175444396339576037408),(336,16173719607),(338,1121522765482598514),(342,1058472920589369458),(344,63140865398124028221031242144504447048),(349,9187564043223227007144),(369,136352327991353),(372,8892389116448727556210),(381,75264524655623513413386354),(384,896306371543924372040243961903),(385,1121514519010951282),(390,2031731),(392,75264155662188648540119154),(397,1769969634775760968),(419,86441110935733452277014553),(426,120410684145750),(427,1058466323184050376),(429,132506990575792),(434,14942272545964605792262),(439,8296297847301297351307029624668192),(440,34155991763780352531103776),(441,8671010166568364925042),(445,12322934001327489499150),(447,12027736550504451858438),(452,75264524664632364552954030),(457,106394622692998623286460448),(467,297135835857889432578000748568),(470,120410953375858),(479,1053962721878532243),(491,544759209186050283942687490201),(504,1080969468920078383),(518,8117414155484147163275),(530,118211661160562),(555,29319661219454985995280398),(569,9187464955233519591538),(584,106108173934607),(587,240186966941122062539573903385),(608,9187564043225643262066),(614,1753174),(615,34155069282441135797829663),(616,3023201),(626,15705333875),(627,129208120270962),(628,15705358563),(634,105565598990369),(637,9187564043225575850098),(655,3624263695),(658,131957099700320),(668,1080992561818869856),(669,1121528812863619241),(673,24181431311140196295327758),(676,1288114707726852110),(684,309519165923789306921090285597),(691,85767141990461),(692,9187564043225643245683),(696,8855495625552462184620),(722,14362001441),(724,63774416067403188022100000),(725,136905641074802),(726,842271545871089778),(736,8634062633022300176498),(743,8671014676764995158130),(745,37783396411922745173442592),(752,15705227370),(753,136905372631213),(754,18136064199188913963876366),(781,3416349),(782,27808651527870649867649038),(783,3383583),(793,3186983),(795,136345952165979),(796,1080993112984207494),(797,3350823),(804,3481903),(806,23878683261842879380979743),(811,16644276252),(812,131947905556510),(817,13356523701925722046506),(823,3547457),(825,111234162421339913628229664),(827,9187523510829668024489),(833,106390084321065885076414496),(835,1017931725836279922),(839,3481935),(847,786519),(851,1121511768487010418),(853,129208119345182),(883,11584821020907001929754),(885,13392845157603515949088),(890,12886147105),(891,1062978720179241074),(897,111225787599529898595065903),(907,309519165923766780675810918429),(910,14630494238),(914,23879015370789649801011222),(927,864776898751496253),(931,1925150),(937,8117414164280441511963),(941,1884284),(948,475406757559489587491872391193),(951,80273610948662),(958,80273610948686),(960,136349642924089),(965,986406529451376754),(966,1121523865061326963),(967,123617277192009961460531234),(981,131948911910927),(982,10551893420373096783894),(983,13024518314303406080032),(984,9187537021627811831922),(986,83573018345611),(990,119853277749326),(997,1080969470195408960),(1019,8670960626972531286130),(1028,1058473471284658290),(1041,981886976972283931),(1044,12987485177736650776608),(1049,75264524660127114651353202),(1057,111225344855148633803726895),(1059,279807093454708262015361998880),(1060,4685796232327918636607165634232434),(1062,968391028141899890),(1064,1753212),(1068,534855082268526168386226962446),(1083,986407080079966322),(1087,986407080079573106),(1093,15705358442),(1095,1121520564580032626),(1096,2031846),(1109,19647258394216945615552526),(1111,96718234826095207838384153),(1112,10551947470165694996502),(1113,19647110820264355939139598),(1117,3383599),(1118,12986944725439260139551),(1122,1049459124130234482),(1126,3547423),(1127,1080947480969355321),(1129,11806425149669892284448),(1130,119853277749278),(1132,10551947470165694996494),(1136,2031830),(1138,1116972981198831730),(1142,10551974489564368805902),(1149,12952387614),(1150,32342344752912628957028366),(1151,130306826453197),(1152,3514721),(1153,990912328974811250),(1159,3383643),(1162,3416379),(1169,5050916748228279694518374927433757),(1170,2031694),(1173,14362869824),(1174,1753118),(1176,9150566947541339070491),(1177,3416445),(1179,4612122915974116933661),(1181,1121515066619011186),(1182,16643448862),(1183,2031646),(1188,16644571200),(1189,2031712),(1191,3383631),(1194,3416411),(1196,1121528813870317752),(1202,23878056036510077672480790),(1205,3481969),(1206,14631010397),(1219,11142315338119445266446),(1228,3416427),(1230,13577366650333239574576),(1238,1040450275608043655),(1250,120410617782426),(1254,11806479192865420607517),(1258,13356005721448725102666),(1262,32342344752912630030786589),(1267,12765709902292852490266),(1282,10551929453568162258958),(1295,1085496168627699915),(1299,1562802403186180128),(1307,105557411618831),(1311,1058466873409683661),(1312,986403780672577675),(1315,1080993118353596618),(1321,120960977551387),(1331,309519165923789313519502458912),(1357,23878388113937700028153887),(1361,1040450275608019079),(1377,1121523315305160857),(1381,13356005721448725102634),(1384,9187564043226314375342),(1387,98967590600758),(1406,16644784218),(1410,11806479192865420779552),(1412,117269494144196338226946082),(1426,15436611648),(1428,1855536378965327904),(1440,1040455772025503878),(1441,9187564043226314383574),(1445,1121528813870399654),(1448,129207784546474),(1449,1884238),(1450,1884256),(1453,1884374),(1456,12987070831177165439005),(1458,131947905556534),(1459,14631485530),(1469,12322906976431257542670),(1474,124806650757288),(1477,12987016787981905813536),(1483,12765628834750780792858),(1487,13355929156955920621615),(1495,990912328102273181),(1497,1058466323049701515),(1504,15435489310),(1505,1884190),(1512,264946977058585753522872246294),(1514,1035926881885814886),(1515,225322920576877649162462814222),(1518,279803768724178316658479456278),(1519,12322780866295170981919),(1531,1581102),(1545,126456722620471),(1554,1884275),(1557,8855491099955487432747),(1558,2031740),(1562,16644522042),(1567,16644964464),(1568,15436283928),(1571,1116978477548707933),(1572,85768417288270),(1574,12987070831177367224352),(1575,131957099700302),(1577,264946977058585738679398121486),(1579,1121528813870252225),(1583,2535581004225146087821917471105046),(1593,1058470170803527819),(1607,15827815375332908326944),(1610,13614206068893428342816),(1618,864776896872423488),(1623,12766200791903456444442),(1630,990912328303599755),(1631,13577312604388730609711),(1643,15436824666),(1644,16644915306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568486 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1fd419e8bdd000d 0x12f43f280450106 0x1163f587fb0fd2 0xcc383848d0079) (w 0x12f4022805701c6 0x6c3f587e90ff6 0xf62e580ba8037 0x101402c401b8036)) (q (w 0x12442a140459296 0x11402b88970772 0x2bf461f8931080a 0x252c05b85bf124a) (w 0x11c404f401b8036 0x7ec62683ff16ca 0x1ab43e687cf0fbe 0x1f0c3e688b10c3e))) (q (q (w 0x13631b8bd0808b 0x144092833d1091 0x13400884e70052 0x1f343e7804511c2) (w 0x2fda008c7c30f92 0x13fc02887d70346 0x1163e187c90f9a 0x1f3c022808d0175)) (q (w 0x4406e87c30f9a 0x6e2e280118036 0x15a425e82470fb1 0x11a420880310fbe) (w 0x11601887c90f9a 0x1361ff8c5716c9 0x2ec02280dd03f6 0x1f3c411830d0b86)))) (q (q (q (w 0x32008c0110036 0x36234846d0832 0xa8447083ad0135 0x1c03d806d186a) (w 0x249400885c5067a 0x1c4c050871a8037 0x23fc24683750712 0x2b40f6887f08de)) (q (w 0x3c407180bb075a 0x1c03d80dd00ae 0x171400d8011067a 0x21cc29c8b9e808b) (w 0x1b9c4c340598fd6 0x1640b880431856 0x23fc01981270712 0x7b427184e7138a))) (q (q (w 0x19241d680c1015a 0x189405d89151332 0x1140be85cb0c42 0x4419e800700f6) (w 0x1c32021c5c50036 0x3c407180bb03b6 0x694331404581ba 0x49c1c4820f02f2)) (q (w 0x139c4e288ff0066 0x30405681ed09c6 0x1f9419e8007075a 0x17140218045007a) (w 0x5ea00dc0110036 0x137446684b714a6 0x147c04380250d26 0x1dbc1e2833d000e))))) (q (q (q (q (w 0x11b423483750846 0x1343e48aa3001a 0x4406e80a7007b 0x6c3e7830d0062) (w 0xdfc00b80f88087 0xe9c211868101fa 0xe441ea84670636 0x10d404383f906ea)) (q (w 0x189426e84df0d1e 0x1c28f87ad004a 0x13fc229803d067a 0xc43e887c90022) (w 0x1f3c186804d0b9a 0x5e05380430036 0x5c01ec02b11c1 0x115a021c0110036))) (q (q (w 0x13419e80070a3e 0x5c01580bb0086 0x4400d87cf0f92 0x402785a48023) (w 0x1692008c011002f 0x309200dc0010b96 0x440df40438022 0x147c0c1875a808b)) (q (w 0x2d6c01587cd16ca 0x1c02287cf0086 0x2d6a021c011067a 0x10c026c0010022) (w 0x13a408188228087 0x732027c0450022 0x279c4c380b50776 0x24544aa86490612)))) (q (q (q (w 0x18843128231063e 0x23645eb861d0bca 0x1f343ef84bd0a3e 0x1f543e8804f0206) (w 0xcf4003820f008a 0x13e00884e90066 0x224406683030045 0x440218045184a)) (q (w 0x2d540088b5b009e 0x802011c04d0022 0x440af40438a5a 0x108c11540118046) (w 0x11600887468047 0x11c4026cc8f0d99 0x3c27182331596 0x3041d68311028e))) (q (q (w 0x6fc49e892d015a 0x83c3b385590e46 0x3e00887610e96 0x1d9c46a86eb0601) (w 0x1d8432c800f0eaa 0x1d2c01987510eae 0x1d2c02282a10022 0x3e00885c511f6)) (q (w 0x1d22019c50304a9 0x20ca007c011001e 0x93c5684045849e 0x1661278b40809f) (w 0x1a032c24f03e1 0x93c077400786e6 0x3e00d800e80df 0x1d22038ca27172d)))))) (q (q (q (q (q (w 0x13d4007c011001e 0xd6c02185848023 0x18449e404384e6 0x19da030c00f037e) (w 0x72405c40758a56 0x2b0c17882ba80f3 0x1e3203fc20512b2 0x148c03f848d06da)) (q (w 0x2162aa81ee80ff 0x3c3f080090fd5 0x200c003892a8117 0x201440987cb008e) (w 0x17140038128811b 0x3c0468013037e 0x14f4064808b00ae 0x200a003c1bf0b8a))) (q (q (w 0x1f2c023892b0182 0x4e00788051026 0x11e43684cf1059 0x22c00380130012) (w 0x14f400780c900ae 0x6c0df85c509ce 0x42c1cf809e800f 0x202407d85ab055a)) (q (w 0x1c291810104b2 0x6fc03085c509ce 0x4e2468022800f 0x443a5808b02bd) (w 0x8e00780088023 0xee007803b1279 0x123409384970e11 0xc44017814708e2)))) (q (q (q (w 0x1c2017c00f0182 0xbc40181eb097a 0x1d343ff87cb0386 0xec2e281bf1256) (w 0x201440980071016 0x4495402f801e 0x1d9a000c00f005e 0x2017c00f0012)) (q (w 0x2752011c1bf0046 0x2c1da8471009a 0x1c74060890309c6 0x78c3a88a67096e) (w 0xbc18e80230192 0x401d85c5000e 0x172c2668011037e 0x8c00487608047))) (q (q (w 0x8e000800f037e 0x1c4c4e281270ed1 0xeb4005848d0392 0x2c43ab80670182) (w 0x1494439869f099a 0x442e2800f0046 0x6c000803b000e 0x3c15087e08003)) (q (w 0x243a540078002 0x6fc00782a10fd6 0x600d80070002 0x1e0d681a71695) (w 0x136a005c471126d 0x240449980118562 0x1b7c36b8409080e 0x127a00dc57706e2))))) (q (q (q (q (w 0x187c487805f015e 0x8e03b836500e6 0x1ab437780390021 0x1d2400287ce805f) (w 0x16000800f0f8a 0x1f3c03380090041 0x400787c50e92 0x400e4005800a)) (q (w 0x14c02d4001800a 0x2617e8000800b 0x2007c0490001 0x16b4000401d8436) (w 0xe60a480008043 0x201dc1450001 0xcc400040498676 0x15e5208000809b))) (q (q (w 0x202dc88f0001 0x1a9c000405f9766 0x19e65e800080c3 0x2038c1f30001) (w 0x31cc0004073975e 0x22e1df800080ef 0x2004c0090151 0x64000408d8d0e)) (q (w 0xed425b80728003 0x24625e8b288033 0x1334428800916cd 0x22617c80888013) (w 0x23e0d0808f0ee9 0x1ca2049c24d04ad 0x131c1da84b700e6 0x1adc349837b1716)))) (q (q (q (w 0x1043ef87cf00e7 0x2563e287d104ce 0x2543e686830f9d 0x1f1413380410d6e) (w 0x1f6402487df0fa2 0x1e204ac00f0f92 0x1f40278569147e 0x3c2e1830d099a)) (q (w 0x92c03f404f8062 0xc3402484cd0312 0xc427f87cf0b86 0x25402787cd0ae6) (w 0x137425b8066809f 0x2a8c00680250ede 0x3742e184cd0846 0x5c403988cd0f5a))) (q (q (w 0x3c3e4803116ca 0x1a0a006c7cf0fb2 0x13343e78b65004a 0x1f6400687cd0b86) (w 0x363e487df0062 0x3427280650619 0x3094007851f009e 0xdba006c5c50e92)) (q (w 0x14131826500ba 0x13e33286ad0063 0x37c0e9821104ad 0x24a033c0e10c76) (w 0x994584863303a6 0x1cc1728b0480e7 0x19c00286b70cde 0x1eb405580e104ca))))))) (q (q (q (q (q (q (w 0x1ec027861f02f6 0xe9a033c04f1176 0x11c404840738806 0xee45ef8859129e) (w 0x32fc43d407980f6 0x21c203ec4f109e6 0x89c006407f8726 0x2462638716801b)) (q (w 0x3e2049c065001d 0xa42738051011a 0x1c243e580a4812b 0x147a04bc8050ffe) (w 0x133413388b30b96 0x187c027409b81ce 0x227c3ec8a051166 0x20dc38d887b0f2a))) (q (q (w 0x133404d87ab10da 0x21437b409b81ce 0x81c11782a912d6 0x7544558625033e) (w 0x3403d87ad12ca 0x216007826709fe 0x27638682df0f91 0x26c04e8085119d)) (q (w 0x1334355800f012e 0x1bd4006809501ce 0x2145a18044810b 0x254273800f0b9a) (w 0x3404a88e1001a 0x8fc2948356808b 0x12042c07500de 0x2d54620801f803e)))) (q (q (q (w 0x19941338b530eb6 0x2f0c469866d1202 0x22ec4b5808f00fa 0x2c9446986650cd6) (w 0x437a800f008a 0x2d9401a407d801a 0x1ec54d8b550faa 0x3c006800104ce)) (q (w 0xb7c3a44035813a 0x2c9401a808f8dfe 0xd637a804500fa 0x1f3c38280310fbd) (w 0x21d402740318fa2 0x17243ad8b551882 0x1994356803f0062 0x1eb4312861f0c92))) (q (q (w 0x10a018c07b1166 0x1adc00f403f84c2 0xfc1a780410cca 0xa94071876d0fa2) (w 0x22443ad8b551882 0x3c006807b0062 0x22aa00fc74716a6 0x136c00280ff0f1e)) (q (w 0x335c02084bd0d6e 0x1db43e8802b007e 0x2d5462082df05ce 0x34007807b0eb6) (w 0x274152808f0f02 0x3401a801f0f02 0x2d6c0228b250dea 0x21dc4014005808a))))) (q (q (q (q (w 0x137c5bd837508e2 0x7e006800f010e 0x287c62689031005 0x27c291816508e2) (w 0x24ac00f83ff0f96 0x201400688131292 0x1a3c51b80051016 0xd1c30f86ad0c4a)) (q (w 0x1c243ff87c50e9a 0x7e59286f5001e 0xac5b2802d0f99 0x133c3eb87df0f9e) (w 0x1ec006800104ce 0x20a40c4402d801e 0xac02087cd0d6e 0x19343e887df0f9e))) (q (q (w 0x3427f84fb04c2 0xd62b9800f00f6 0x1e74027861f11d9 0x16fc32688830e3e) (w 0x1ebc626403f80f6 0x1f7403387cd0902 0x1db43e887050056 0x252c66c8c2d007e)) (q (w 0x34016803505c6 0x1ed2016c4ff001e 0xd612d85c10116 0xd43de82b10095) (w 0x26743398127080e 0x24cc4b5890102f2 0x199c335866d0c3e 0xfc462788af0cca)))) (q (q (q (w 0x1bd4006800f0002 0x20f4416882f003e 0x1c340718005106a 0x136a01fc7c90b7e) (w 0x11c448083ad0f7a 0x2e14040866d00c2 0x984142827f069e 0xfc27d80650a46)) (q (w 0xb44168925013a 0x7c37a8005001e 0x82c02e402d801a 0x22cc0ea86ad05ce) (w 0x1f3c0be80670c3e 0x1f4428f87c90e0a 0x21442f085cb0eda 0x13fc01684cd01ce))) (q (q (w 0x7c37a800f000a 0xb7c0718030805b 0x141402789648063 0xfe3d687250c3e) (w 0xdd423885a908dd 0xfc06e807910b2 0x1f5466b84bd0772 0xc43b687d10056)) (q (w 0x222c3ad8b551882 0x2d4c006800f00f6 0xb400f86f5000a 0x210a016c02d16b6) (w 0x3c0f18001192a 0x2c3914031801a 0xd401c803b0466 0x2cc01b400b875a)))))) (q (q (q (q (q (w 0x3134657849d08fe 0x2c3aa871d03fe 0x19b4487890100a6 0x13ec130834f0cca) (w 0x17243ae87670062 0x1bd4002800d127e 0xb7c3ab87510eb2 0xb437f801f0e92)) (q (w 0x173a002c02d125a 0x15c413783670a56 0x2e273805b003a 0x7638184d11179) (w 0x5c200fc5e317a9 0x124002402d80f6 0xeb44e281ec800b 0x291a018c00d015a))) (q (q (w 0x1fdc174824307c2 0x139c0eb8005091a 0x3c0eb8085001a 0x8201ac00d09ce) (w 0xeb4013802900be 0xd4470800d09ce 0x1ffc6528bdc806b 0x4c02f8068806f)) (q (w 0x340028473075a 0x9cc29d8ad6807f 0xfc5ad40418bc6 0xd4448403f806a) (w 0xf1c11f4035807e 0x234561810b0c72 0x1424687b10052 0x1ba01fc00d09ce)))) (q (q (q (w 0x2c03a8b5101aa 0x9642d5803f001e 0x2e01a800d09ce 0x3c60984cf16a5) (w 0x15201fc00d0002 0x1f2428f87d516ca 0x45aa803f0f8a 0x245e1800f001a)) (q (w 0x1c92005c00b006a 0x317c6164043876a 0x2bf402880dd124a 0x1aac470894b187e) (w 0x2c01a800d001e 0x20a005c00b1122 0x172400f4045801a 0x2d6c246893b0112))) (q (q (w 0x24ec020800d000a 0x345ad848d054a 0xd40058045000a 0xdd402180768017) (w 0x23406e805911ca 0x238449280510052 0x34273800b001e 0x2e3a3800b1122)) (q (w 0x3400284250455 0x2e00b800a803f 0x1ffc078835503c9 0x3401b87cb146e) (w 0x1a014c80d001e 0x11cc00980310072 0x24ac003c00d000a 0xc440a340298052))))) (q (q (q (q (w 0x24ac018c03b001a 0x1332014c8050052 0xd606e80f104b6 0x3a014c0291649) (w 0x8e441e402d805a 0xb441a85671892 0x3c00683ad0002 0xb600780470252)) (q (w 0x1e01680070251 0x1ec5ee80190255 0x1c01881288033 0x15c1f084d2800f) (w 0x4c01380210132 0x75c0028473075a 0x1c2748b5b001a 0xed43928b528027))) (q (q (w 0x123443b878b06ea 0x2d6c006800f000a 0x34009803b006a 0x1e0058029000e) (w 0x24439480190f91 0x2d9400e4013801e 0x1f643ef801308b2 0xac266800f0fae)) (q (w 0x131c4914013801a 0x541428b848033 0x28c04982fb032a 0x56002800d0a46) (w 0x763ef80190e52 0xac5ad87c50026 0x2c00680070f9e 0x1ffc01284dc800f)))) (q (q (q (w 0x1424687cb146e 0x204c25e8009001e 0x4e00388051006 0x86133864d1079) (w 0x193439780911069 0x3400082670042 0x960058009001e 0x1cfc435823910d9)) (q (w 0x3c4b6802510e6 0x9600580070026 0x1df411c83170819 0x19343de8071106a) (w 0x26b400182670042 0x14246801f0002 0x2c004800f001a 0x3c0098025008e))) (q (q (w 0x9cc04f4001800e 0x34002848d0982 0x600380010012 0x1c000803f0011) (w 0x1ce44ee8b528027 0x1d4c629401f801e 0x3c0018b5300f6 0x335c25e8005001a)) (q (w 0x2f5400f8021809a 0x2d5466b875b0b92 0x16c00280891116 0x42748013001a) (w 0x1c00480070016 0x155c42387c88003 0x1f143ec87df097a 0x3c00587d70f9a)))))))) (q (q (q (q (q (w 0x2600587c5003a 0x6cc45d80230065 0xc9c28c851b005e 0x155c11c801b064a) (w 0x1f6413387df097a 0x1f443b685cd001a 0x4e3ea800f0f9a 0x1f2401088fd0e51)) (q (w 0x2d6c3e6800f0a3e 0x1f7c5ad808915ae 0x24274805b0026 0x43e287cf0fae) (w 0x340058005000e 0x1d4446a88468003 0x24449687230062 0x3c3b0876703c6))) (q (q (w 0x43af87570e9a 0x5439140078016 0x1d3400387670032 0x2f0400580010eae) (w 0x2492000c0010e92 0x3c4a48c3f099e 0x1f645b28296800f 0x1c3e287cf0fba)) (q (w 0xd2003c001001e 0x155400840098a92 0x23140a38587096e 0x187c35686211266) (w 0x2d8411689cc8023 0xec32b8c470652 0x19943568011024e 0x30b4310861f0c36)))) (q (q (q (w 0x984036879d1106 0x243d6401187fe 0x79420084030022 0x252c492864d00f6) (w 0x4003800f1292 0x4470800d075a 0x26000800d007a 0x1fc029843100e5)) (q (w 0x1a3c356849d07f2 0x1884312861f12aa 0x43a008c883097a 0x213442c827307ae) (w 0x49c00887ad01ba 0x23f462982610e82 0x3c03d864d0772 0x114c00280fd001a))) (q (q (w 0x30b449284bd0b7e 0x25244a58cd915fa 0x1c00680010006 0x4470800b0012) (w 0x1dbc08789ac800f 0x5b4031806b01a2 0x314c093819502de 0x14007851f0f92)) (q (w 0x1f340068003097a 0xc5c194872911c2 0x1f7c3e684bd0ba6 0x1f143e787d70fba) (w 0x40058009000e 0x449f80011122 0x49002e 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2568486 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4068,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1011 82),Z2013,Z3325⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4148,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u72 Z1225 72),Z2242,Z3644⟩,⟨Z586,Z1455,(R u59 Z2602 59),Z3921⟩,⟨Z777,Z1780,(R Z2908 u119 119),Z3996⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4095,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1064,Z2102,Z3462⟩,⟨⟨(R u72 Z404 72),Z4165,(R u72 Z404 72),(R u72 Z404 72)⟩,Z1288,(R (R Z2300 u47 47) u61 61),Z3733⟩,⟨Z614,Z1509,Z2671,(R Z3939 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),(R Z4016 u126 126)⟩⟩,⟨⟨⟨Z187,(R Z4115 u112 112),Z187,Z187⟩,(R u82 Z1113 82),(R u98 Z2151 98),Z3525⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),Z2339,Z3794⟩,⟨Z652,(R u95 (R (R Z1600 u79 79) u91 91) 95),(R (R Z2722 u55 55) u61 61),Z3959⟩,⟨(R u82 Z910 82),Z1877,(R u63 (R u59 Z3029 59) 63),(R Z4033 u126 126)⟩⟩,⟨⟨⟨Z244,Z4131,Z244,Z244⟩,Z1182,Z2198,Z3596⟩,⟨Z517,Z1401,(R Z2461 u64 64),Z3832⟩,⟨Z714,(R u34 (R u1 Z1669 1) 34),Z2776,(R Z3977 u79 79)⟩,⟨Z970,(R u98 Z1936 98),Z3112,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4073,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1025,Z2028,Z3335⟩,⟨⟨(R u72 Z385 72),(R Z4152 u126 126),(R u72 Z385 72),(R u72 Z385 72)⟩,Z1230,Z2257,Z3670⟩,⟨Z594,(R (R Z1473 u31 31) u61 61),Z2624,Z3925⟩,⟨Z783,(R (R Z1794 u97 97) u103 103),Z2912,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4103 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1072,(R Z2112 u97 97),Z3467⟩,⟨(R u1 Z411 1),(R u18 Z1299 18),Z2311,Z3741⟩,⟨Z619,Z1516,Z2681,(R Z3944 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),Z2989,Z4020⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4119,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1120 82),(R u98 Z2158 98),Z3540⟩,⟨(R u65 Z452 65),Z1337,Z2362,Z3803⟩,⟨Z664,(R (R Z1628 u31 31) u64 64),Z2733,(R (R Z3964 u79 79) u91 91)⟩,⟨Z917,Z1898,(R u63 (R u59 Z3036 59) 63),(R (R Z4038 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4135 u112 112),(R u72 Z287 72),(R u72 Z287 72)⟩,Z1197,(R (R Z2219 u111 111) u123 123),Z3616⟩,⟨Z524,Z1413,(R Z2537 u97 97),Z3861⟩,⟨Z718,(R u98 Z1736 98),Z2795,Z3981⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4077,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1039,Z2064,Z3343⟩,⟨⟨(R u72 Z392 72),Z4156,(R u72 Z392 72),(R u72 Z392 72)⟩,Z1247,Z2269,Z3686⟩,⟨Z600,(R u95 Z1485 95),(R Z2644 u123 123),Z3930⟩,⟨Z793,(R u34 Z1801 34),(R u59 Z2928 59),Z4007⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4107 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1087 18),(R u34 Z2119 34),Z3493⟩,⟨(R u1 Z423 1),(R u18 Z1306 18),(R (R Z2326 u111 111) u125 125),Z3761⟩,⟨Z628,Z1534,Z2692,Z3950⟩,⟨(R u18 Z894 18),(R u98 Z1841 98),Z3007,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4123 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1151 u31 31) u55 55),Z2166,Z3568⟩,⟨Z486,(R u59 Z1356 59),(R (R Z2379 u112 112) u126 126),Z3816⟩,⟨(R Z670 u79 79),(R u95 Z1633 95),(R (R Z2750 u119 119) u125 125),(R (R Z3969 u79 79) u103 103)⟩,⟨Z936,Z1905,(R u59 Z3074 59),(R Z4042 u91 91)⟩⟩,⟨⟨⟨Z300,(R Z4139 u112 112),Z300,Z300⟩,(R u72 Z1214 72),Z2223,Z3620⟩,⟨Z531,Z1436,(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨Z722,(R u98 Z1742 98),(R Z2805 u126 126),Z3985⟩,⟨(R u82 Z997 82),(R u98 Z1950 98),(R (R Z3198 u61 61) u64 64),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4083,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1057,Z2091,Z3439⟩,⟨⟨(R u72 Z400 72),(R Z4161 u126 126),(R u72 Z400 72),(R u72 Z400 72)⟩,Z1271,Z2276,Z3704⟩,⟨Z607,Z1501,Z2653,Z3935⟩,⟨(R u72 Z817 72),(R u34 Z1812 34),(R (R Z2959 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R Z4111 u103 103),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,(R u82 Z1103 82),(R u34 Z2132 34),Z3500⟩,⟨(R u65 Z437 65),(R u82 Z1322 82),Z2330,Z3765⟩,⟨Z633,(R Z1551 u126 126),Z2697,Z3955⟩,⟨(R u82 Z903 82),Z1866,(R u63 (R u59 Z3019 59) 63),Z4029⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4127,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u95 Z1157 95),(R u59 Z2180 59),Z3589⟩,⟨(R Z509 u66 66),Z1394,(R (R Z2456 u47 47) u64 64),Z3828⟩,⟨Z701,(R Z1658 u128 128),Z2761,(R Z3973 u79 79)⟩,⟨Z962,(R u34 Z1917 34),(R u59 Z3081 59),(R Z4046 u91 91)⟩⟩,⟨⟨⟨Z318,Z4144,Z318,Z318⟩,(R u72 Z1218 72),Z2230,Z3637⟩,⟨(R (R Z559 u79 79) u91 91),Z1440,(R u98 (R u82 Z2583 82) 98),Z3879⟩,⟨(R (R Z747 u31 31) u47 47),Z1752,(R (R Z2883 u55 55) u64 64),Z3989⟩,⟨(R u82 Z1007 82),(R (R Z1982 u47 47) u55 55),Z3317,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4069,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1012 82),Z2016,Z3327⟩,⟨⟨(R u72 Z380 72),Z4149,(R u72 Z380 72),(R u72 Z380 72)⟩,Z1226,Z2247,Z3651⟩,⟨Z588,(R (R Z1469 u31 31) u61 61),(R u59 Z2603 59),Z3922⟩,⟨Z778,Z1781,(R (R Z2909 u119 119) u128 128),Z3997⟩⟩,⟨⟨⟨Z113,Z4097,Z113,Z113⟩,Z1065,Z2103,Z3463⟩,⟨⟨(R u72 Z405 72),(R Z4166 u126 126),(R u72 Z405 72),(R u72 Z405 72)⟩,(R u18 Z1290 18),(R (R Z2302 u47 47) u61 61),Z3735⟩,⟨Z616,Z1510,Z2678,(R Z3940 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z2965,(R Z4017 u91 91)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4116,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1114 82),(R u98 Z2152 98),Z3536⟩,⟨(R u65 Z447 65),(R u82 Z1331 82),Z2341,Z3799⟩,⟨Z653,Z1606,(R (R Z2724 u55 55) u61 61),(R Z3960 u126 126)⟩,⟨(R u82 Z912 82),Z1886,(R u63 (R u59 Z3030 59) 63),(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4132 u126 126),(R u72 Z275 72),(R u72 Z275 72)⟩,Z1184,Z2205,Z3613⟩,⟨Z518,Z1404,Z2488,Z3848⟩,⟨Z715,(R u34 Z1720 34),Z2782,(R Z3978 u79 79)⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),Z3113,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,(R u72 Z2053 72),Z3337⟩,⟨⟨(R u72 Z388 72),Z4153,(R u72 Z388 72),(R u72 Z388 72)⟩,Z1235,Z2258,Z3680⟩,⟨Z595,(R u95 Z1474 95),Z2630,Z3926⟩,⟨Z784,(R (R Z1795 u97 97) u103 103),(R u59 Z2914 59),Z4004⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4104 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R Z2114 u97 97),Z3488⟩,⟨(R u1 Z417 1),(R u18 Z1302 18),(R (R Z2323 u111 111) u125 125),Z3756⟩,⟨Z620,Z1528,Z2682,Z3945⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1838 98),Z2994,(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4120,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1121 82),(R u98 Z2160 98),Z3542⟩,⟨Z455,(R u59 Z1345 59),Z2364,Z3806⟩,⟨(R Z665 u79 79),(R (R Z1629 u31 31) u64 64),Z2736,(R Z3965 u79 79)⟩,⟨Z922,(R (R Z1899 u97 97) u103 103),(R u63 (R u59 Z3037 59) 63),(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z4136 u112 112),(R u72 Z288 72),(R u72 Z288 72)⟩,Z1200,(R Z2220 u123 123),Z3617⟩,⟨Z525,Z1418,(R Z2538 u97 97),Z3866⟩,⟨Z719,(R u98 Z1737 98),(R Z2800 u126 126),Z3982⟩,⟨(R u18 Z982 18),(R u98 Z1944 98),(R (R Z3120 u123 123) u128 128),(R Z4056 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4078 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1044,Z2076,Z3359⟩,⟨⟨(R u72 Z395 72),(R Z4157 u126 126),(R u72 Z395 72),(R u72 Z395 72)⟩,Z1248,(R Z2270 u112 112),Z3688⟩,⟨Z601,(R u95 Z1487 95),(R (R Z2645 u119 119) u123 123),(R Z3931 u112 112)⟩,⟨Z796,(R u34 Z1802 34),Z2946,Z4008⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4108 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1088 18),(R u34 Z2125 34),Z3495⟩,⟨(R u1 Z424 1),Z1311,(R Z2327 u125 125),Z3762⟩,⟨Z630,Z1538,Z2693,Z3951⟩,⟨(R u18 (R Z900 u2 2) 18),Z1850,(R Z3012 u126 126),Z4026⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4124 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1153 u31 31) u55 55),Z2170,Z3572⟩,⟨Z491,(R u59 Z1357 59),(R (R Z2381 u112 112) u126 126),Z3823⟩,⟨Z690,(R u95 Z1634 95),(R (R Z2752 u119 119) u125 125),(R Z3970 u79 79)⟩,⟨Z941,(R u34 Z1906 34),(R u59 Z3075 59),(R Z4043 u91 91)⟩⟩,⟨⟨⟨Z314,(R (R Z4140 u112 112) u126 126),Z314,Z314⟩,Z1215,Z2224,Z3632⟩,⟨Z536,Z1437,(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨Z723,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2859,Z3986⟩,⟨(R u82 Z998 82),Z1955,(R (R Z3199 u61 61) u64 64),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4085 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1058,Z2093,Z3452⟩,⟨⟨(R u72 Z401 72),Z4162,(R u72 Z401 72),(R u72 Z401 72)⟩,Z1280,Z2283,Z3706⟩,⟨Z611,Z1503,Z2654,Z3936⟩,⟨(R u72 Z820 72),(R u34 Z1813 34),(R (R Z2960 u123 123) u125 125),Z4012⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4112 u103 103),(R u72 Z172 72),(R u72 Z172 72)⟩,(R u82 Z1107 82),(R u34 Z2137 34),Z3506⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),Z2331,Z3773⟩,⟨Z634,(R u127 (R u95 Z1583 95) 127),Z2699,Z3956⟩,⟨(R u82 Z906 82),Z1872,(R u63 (R u59 Z3023 59) 63),Z4030⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4128,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1161,(R u59 Z2186 59),Z3591⟩,⟨(R Z510 u66 66),Z1395,(R (R Z2458 u47 47) u64 64),Z3829⟩,⟨Z702,(R u34 (R u1 Z1663 1) 34),Z2762,(R Z3974 u79 79)⟩,⟨(R Z964 u91 91),(R u34 Z1918 34),Z3085,(R Z4047 u91 91)⟩⟩,⟨⟨⟨Z320,Z4145,Z320,Z320⟩,(R u72 Z1222 72),Z2236,Z3639⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1441 u91 91),(R u98 (R u82 Z2586 82) 98),Z3881⟩,⟨(R (R Z748 u31 31) u47 47),Z1763,(R (R Z2884 u55 55) u64 64),(R Z3993 u103 103)⟩,⟨(R u82 Z1008 82),(R (R Z1983 u47 47) u55 55),Z3318,(R Z4064 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4070 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1021,Z2019,Z3328⟩,⟨⟨(R u72 Z382 72),Z4150,(R u72 Z382 72),(R u72 Z382 72)⟩,(R u72 Z1227 72),Z2252,Z3661⟩,⟨Z590,(R (R Z1470 u31 31) u61 61),(R u59 Z2614 59),(R Z3923 u91 91)⟩,⟨Z780,Z1782,(R (R Z2910 u119 119) u128 128),Z3998⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4099,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1069,Z2106,Z3464⟩,⟨⟨Z406,(R Z4167 u126 126),Z406,Z406⟩,(R u18 Z1293 18),Z2307,Z3738⟩,⟨Z617,Z1513,Z2679,Z3942⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),Z2966,Z4018⟩⟩,⟨⟨⟨Z194,Z4117,Z194,Z194⟩,(R u82 Z1115 82),(R u98 Z2154 98),Z3538⟩,⟨(R u65 Z449 65),(R u82 Z1332 82),Z2343,Z3800⟩,⟨Z654,Z1617,(R (R Z2726 u55 55) u61 61),(R Z3962 u79 79)⟩,⟨(R u82 Z914 82),Z1887,(R u63 (R u59 Z3031 59) 63),(R Z4035 u91 91)⟩⟩,⟨⟨⟨Z281,(R Z4133 u112 112),Z281,Z281⟩,Z1187,Z2211,Z3614⟩,⟨Z519,Z1406,Z2512,Z3849⟩,⟨Z716,(R u34 (R Z1729 u2 2) 34),Z2783,(R Z3979 u79 79)⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),Z3117,(R Z4053 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4075,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R u72 Z2056 72),Z3339⟩,⟨⟨(R u72 Z389 72),Z4154,(R u72 Z389 72),(R u72 Z389 72)⟩,Z1236,Z2259,Z3682⟩,⟨Z597,(R u95 Z1475 95),(R (R Z2641 u119 119) u123 123),(R Z3928 u103 103)⟩,⟨Z787,Z1799,(R u59 Z2915 59),Z4005⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4105 u103 103) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1077 18),(R Z2115 u97 97),Z3489⟩,⟨(R u1 Z420 1),(R u18 Z1303 18),(R Z2324 u111 111),Z3758⟩,⟨Z621,Z1529,Z2690,Z3946⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),Z2995,Z4023⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4121,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1126,(R u98 Z2161 98),Z3543⟩,⟨Z459,(R u59 Z1350 59),(R (R Z2376 u112 112) u126 126),Z3808⟩,⟨(R Z667 u79 79),(R (R Z1630 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),(R Z3966 u79 79)⟩,⟨Z924,(R (R Z1900 u97 97) u103 103),Z3071,(R Z4040 u91 91)⟩⟩,⟨⟨⟨Z293,(R Z4137 u112 112),Z293,Z293⟩,(R u72 Z1211 72),(R (R Z2221 u111 111) u123 123),Z3618⟩,⟨Z529,Z1432,(R Z2539 u97 97),Z3868⟩,⟨Z720,(R u98 Z1739 98),(R Z2801 u126 126),(R Z3983 u91 91)⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),(R Z3121 u123 123),Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4079 u103 103),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1046,Z2083,Z3424⟩,⟨⟨(R u72 Z398 72),Z4158,(R u72 Z398 72),(R u72 Z398 72)⟩,Z1259,(R Z2271 u112 112),Z3697⟩,⟨Z605,(R Z1498 u125 125),(R (R Z2646 u119 119) u123 123),Z3933⟩,⟨(R u72 Z814 72),(R u34 Z1810 34),Z2947,Z4009⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4109 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1089 18),(R u34 Z2128 34),Z3496⟩,⟨(R u1 Z426 1),(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3763⟩,⟨Z631,Z1540,Z2694,(R Z3952 u112 112)⟩,⟨(R u82 Z901 82),Z1852,(R Z3016 u126 126),Z4027⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4125,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1154 u31 31) u55 55),(R u59 Z2173 59),Z3575⟩,⟨Z497,(R u59 Z1361 59),Z2450,Z3826⟩,⟨Z694,(R u95 Z1637 95),Z2753,(R Z3971 u79 79)⟩,⟨Z950,(R u34 Z1910 34),(R u59 Z3079 59),(R Z4044 u91 91)⟩⟩,⟨⟨⟨Z315,Z4141,Z315,Z315⟩,(R u72 Z1216 72),Z2228,Z3633⟩,⟨Z542,Z1438,(R u34 (R u18 Z2561 18) 34),Z3877⟩,⟨Z726,Z1746,(R (R Z2880 u55 55) u64 64),Z3987⟩,⟨(R u82 Z999 82),Z1962,(R (R Z3200 u61 61) u64 64),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4091,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1059,Z2094,Z3456⟩,⟨⟨(R u72 Z402 72),Z4163,(R u72 Z402 72),(R u72 Z402 72)⟩,(R Z1282 u91 91),(R (R Z2297 u47 47) u61 61),Z3716⟩,⟨Z612,Z1504,Z2664,Z3937⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1814 34),(R (R Z2961 u123 123) u125 125),Z4013⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z4113 u103 103) u126 126),(R u72 Z184 72),(R u72 Z184 72)⟩,(R u82 Z1108 82),(R u98 Z2145 98),Z3521⟩,⟨(R u65 Z441 65),(R u82 Z1325 82),Z2332,Z3774⟩,⟨Z650,(R u127 (R u95 Z1588 95) 127),Z2700,Z3957⟩,⟨(R u82 Z907 82),Z1874,(R u63 (R u59 Z3024 59) 63),Z4031⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4129,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u95 Z1166 95),(R u59 Z2190 59),Z3594⟩,⟨Z512,Z1399,(R (R Z2459 u47 47) u64 64),Z3830⟩,⟨Z703,(R u34 (R u1 Z1666 1) 34),Z2767,(R Z3975 u79 79)⟩,⟨(R Z967 u91 91),(R u34 Z1922 34),Z3091,(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R u72 Z329 72),Z4146,(R u72 Z329 72),(R u72 Z329 72)⟩,Z1223,Z2240,Z3641⟩,⟨Z565,Z1447,(R u98 (R u82 Z2587 82) 98),Z3918⟩,⟨(R (R Z749 u31 31) u47 47),Z1764,(R (R Z2906 u119 119) u128 128),(R Z3994 u103 103)⟩,⟨(R u82 Z1009 82),(R (R Z1984 u47 47) u55 55),Z3319,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4071,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,Z2025,Z3333⟩,⟨⟨(R u72 Z383 72),(R Z4151 u126 126),(R u72 Z383 72),(R u72 Z383 72)⟩,(R u72 Z1228 72),Z2253,Z3665⟩,⟨Z593,(R (R Z1471 u31 31) u61 61),Z2623,Z3924⟩,⟨Z781,Z1792,(R Z2911 u128 128),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4101 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1070,Z2109,Z3465⟩,⟨(R u1 Z408 1),(R u18 Z1297 18),Z2309,Z3739⟩,⟨Z618,Z1515,Z2680,Z3943⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),Z2978,Z4019⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4118,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1119 82),(R u98 Z2157 98),Z3539⟩,⟨(R u65 Z450 65),(R u82 Z1334 82),Z2345,Z3801⟩,⟨Z663,Z1620,Z2732,(R Z3963 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1888,(R u63 (R u59 Z3035 59) 63),(R Z4036 u91 91)⟩⟩,⟨⟨⟨Z282,(R Z4134 u112 112),Z282,Z282⟩,Z1191,(R (R Z2217 u111 111) u123 123),Z3615⟩,⟨Z522,Z1411,Z2525,Z3854⟩,⟨Z717,(R u98 Z1735 98),Z2789,(R (R Z3980 u79 79) u126 126)⟩,⟨(R u18 Z974 18),(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4076,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1038,(R (R Z2058 u103 103) u112 112),Z3341⟩,⟨⟨(R u72 Z391 72),Z4155,(R u72 Z391 72),(R u72 Z391 72)⟩,Z1242,Z2265,Z3684⟩,⟨Z599,(R u95 Z1484 95),(R (R Z2642 u119 119) u123 123),Z3929⟩,⟨Z790,(R u34 Z1800 34),(R u59 Z2916 59),Z4006⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4106 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1081 18),Z2117,Z3491⟩,⟨(R u1 Z421 1),(R u18 Z1305 18),(R (R Z2325 u111 111) u125 125),Z3759⟩,⟨Z622,Z1532,Z2691,(R Z3949 u103 103)⟩,⟨(R u18 Z890 18),(R u98 Z1840 98),Z3001,Z4024⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4122,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1129,(R u98 Z2163 98),Z3553⟩,⟨Z462,(R u59 Z1351 59),(R (R Z2378 u112 112) u126 126),Z3809⟩,⟨(R Z668 u79 79),(R (R Z1631 u31 31) u64 64),(R (R Z2748 u119 119) u125 125),(R Z3967 u79 79)⟩,⟨Z934,(R (R Z1901 u97 97) u103 103),(R u59 Z3073 59),(R (R Z4041 u91 91) u112 112)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4138 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1212,(R (R Z2222 u111 111) u123 123),Z3619⟩,⟨Z530,Z1433,(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨Z721,(R u98 Z1740 98),(R Z2804 u126 126),(R Z3984 u91 91)⟩,⟨(R u18 Z985 18),(R u98 Z1949 98),(R (R Z3122 u123 123) u128 128),Z4058⟩⟩⟩,⟨⟨⟨⟨Z88,Z4081,Z88,Z88⟩,Z1053,Z2088,Z3434⟩,⟨⟨(R u72 Z399 72),Z4160,(R u72 Z399 72),(R u72 Z399 72)⟩,Z1268,(R Z2275 u112 112),Z3703⟩,⟨Z606,Z1500,Z2647,Z3934⟩,⟨Z815,(R u34 Z1811 34),Z2958,Z4010⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4110 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1094 18),(R u34 Z2131 34),Z3498⟩,⟨(R u65 Z434 65),(R u82 Z1319 82),Z2329,Z3764⟩,⟨Z632,(R Z1548 u126 126),Z2696,Z3954⟩,⟨(R u82 Z902 82),Z1855,(R Z3017 u126 126),Z4028⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4126,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1155 u31 31) u55 55),(R u59 Z2178 59),Z3582⟩,⟨Z498,(R Z1362 u31 31),Z2453,Z3827⟩,⟨Z695,(R u95 Z1640 95),Z2755,(R (R Z3972 u79 79) u112 112)⟩,⟨Z953,(R u34 Z1911 34),(R u59 Z3080 59),(R Z4045 u91 91)⟩⟩,⟨⟨⟨Z317,Z4142,Z317,Z317⟩,Z1217,Z2229,Z3635⟩,⟨Z547,Z1439,(R u98 (R u82 Z2577 82) 98),Z3878⟩,⟨Z735,Z1751,(R (R Z2881 u55 55) u64 64),Z3988⟩,⟨(R u82 Z1000 82),(R (R Z1979 u47 47) u55 55),(R (R Z3201 u61 61) u64 64),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1063,Z2096,Z3460⟩,⟨⟨(R u72 Z403 72),(R Z4164 u126 126),(R u72 Z403 72),(R u72 Z403 72)⟩,(R Z1287 u91 91),(R (R Z2299 u47 47) u61 61),Z3726⟩,⟨Z613,Z1507,Z2665,Z3938⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),(R Z2962 u123 123),Z4014⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4114,(R u72 Z185 72),(R u72 Z185 72)⟩,(R u82 Z1109 82),(R u98 Z2148 98),Z3524⟩,⟨(R u65 Z443 65),(R u82 Z1328 82),Z2333,Z3793⟩,⟨Z651,(R u127 (R u95 Z1594 95) 127),(R (R Z2721 u55 55) u61 61),Z3958⟩,⟨(R u82 Z909 82),Z1875,(R u63 (R u59 Z3025 59) 63),Z4032⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4130,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1178 u119 119),(R Z2192 u47 47),Z3595⟩,⟨Z513,Z1400,(R (R Z2460 u47 47) u64 64),Z3831⟩,⟨Z713,(R u34 (R u1 Z1668 1) 34),Z2768,(R Z3976 u79 79)⟩,⟨(R Z969 u91 91),(R u98 Z1932 98),Z3111,(R (R Z4049 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4147,(R u72 Z332 72),(R u72 Z332 72)⟩,(R u72 Z1224 72),Z2241,Z3642⟩,⟨Z575,Z1453,Z2594,(R Z3919 u79 79)⟩,⟨(R (R Z750 u31 31) u47 47),Z1770,(R (R Z2907 u119 119) u128 128),Z3995⟩,⟨(R u82 Z1010 82),Z2011,Z3323,(R Z4067 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
