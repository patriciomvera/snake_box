import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2577041 : Store4 := (node (node (node (node (node (lf 155655) (lf 68723570860077) (lf 139104933028021) (lf 138551351017536)) (node (lf 50029859659787) (lf 7315529805) (lf 3440927) (lf 50029859659787)) (node (lf 10847144912192706764806) (lf 51133398278171) (lf 3539291) (lf 10847144912192706764806)) (node (lf 132504104607889) (lf 66528037642343) (lf 138548129792016) (lf 132504104607889))) (node (node (lf 95118293082253) (lf 139101174472877) (lf 136904768684216) (lf 136354072559706)) (node (lf 17044242358287) (lf 62128917192777) (lf 3408175) (lf 17044242358287)) (node (lf 8560118009301034123400) (lf 53332555816989) (lf 3309929) (lf 8560118009301034123400)) (node (lf 7852204085) (lf 199018181902378) (lf 102265050841116) (lf 7852204085))) (node (node (lf 5570224147) (lf 35738221944865) (lf 25636634718) (lf 5570224147)) (node (lf 53328528793617) (lf 6241853525) (lf 3473723) (lf 53328528793617)) (node (lf 15906250925) (lf 6510338139) (lf 3178869) (lf 15906250925)) (node (lf 35737953558569) (lf 13577380161132188991568) (lf 131951999451166) (lf 35737953558569))) (node (node (lf 84023517438318590189256710) (lf 56630687883271) (lf 3285391) (lf 84023517438318590189256710)) (node (lf 123705863938193) (lf 1761430) (lf 3342661) (lf 123705863938193)) (node (lf 62125695688745) (lf 123709823844560) (lf 3441023) (lf 62125695688745)) (node (lf 33539064487979) (lf 1666395641519816754) (lf 1523770) (lf 33539064487979)))) (node (node (node (lf 4764852231) (lf 68723839311917) (lf 66528305946681) (lf 1884262)) (node (lf 85232590831888008332066826) (lf 5033746447) (lf 3178789) (lf 85232590831888008332066826)) (node (lf 3288670247) (lf 12765570287955624935450) (lf 3408225) (lf 3288670247)) (node (lf 63225475784723) (lf 13282160193960348811304) (lf 102264782405656) (lf 63225475784723))) (node (node (lf 25840603766799) (lf 1581239) (lf 14020102025498824900668) (lf 133055940280416)) (node (lf 10551960965571011592206) (lf 63227757764691) (lf 3522863) (lf 10551960965571011592206)) (node (lf 32438747488267) (lf 68725987057749) (lf 3457387) (lf 32438747488267)) (node (lf 16443220149) (lf 7584194605) (lf 123155772080156) (lf 16443220149))) (node (node (lf 99516339658901) (lf 11806492703664571285536) (lf 8658067521) (lf 99516339658901)) (node (lf 35736342732817) (lf 48934106587207) (lf 3277117) (lf 35736342732817)) (node (lf 26941189349415) (lf 778331) (lf 3252619) (lf 26941189349415)) (node (lf 66524816023605) (lf 132507057856721) (lf 136351119769646) (lf 66524816023605))) (node (node (lf 117659959279767) (lf 5973352521) (lf 3449251) (lf 117659959279767)) (node (lf 123708011454617) (lf 66526963769431) (lf 3490127) (lf 123708011454617)) (node (lf 62126769446957) (lf 7718363235) (lf 83572547584016) (lf 62126769446957)) (node (lf 1414163272303001626) (lf 16376553650) (lf 126456320278586) (lf 1414163272303001626)))) (node (node (node (lf 1812062219) (lf 106115557187741) (lf 13872528070709319761976) (lf 2064508)) (node (lf 102265185861787) (lf 1504253957554880526) (lf 3326245) (lf 102265185861787)) (node (lf 7046832169) (lf 14765744282) (lf 3539297) (lf 7046832169)) (node (lf 11289920813158069854226) (lf 136904835915945) (lf 119856968712216) (lf 11289920813158069854226))) (node (node (lf 2080497675) (lf 1532079) (lf 139104664527037) (lf 136354877866086)) (node (lf 18144022470681) (lf 50033618214931) (lf 3408183) (lf 18144022470681)) (node (lf 10994520702001000833034) (lf 68725987057693) (lf 3244397) (lf 10994520702001000833034)) (node (lf 31339772796951) (lf 16108069036) (lf 100066161770526) (lf 31339772796951))) (node (node (lf 47832447000599) (lf 869298094524989600) (lf 8657969249) (lf 47832447000599)) (node (lf 53330676293657) (lf 12617996333166656897094) (lf 3440961) (lf 53330676293657)) (node (lf 1360113478899384334) (lf 778271) (lf 3187075) (lf 1360113478899384334)) (node (lf 136901614297257) (lf 132506990739632) (lf 117659958689846) (lf 136901614297257))) (node (node (lf 7969822190145161576584) (lf 630859) (lf 3383707) (lf 7969822190145161576584)) (node (lf 1482925) (lf 66526963769369) (lf 3473751) (lf 1482925)) (node (lf 132503030849709) (lf 1612345848116297766) (lf 102264245534736) (lf 132503030849709)) (node (lf 1548349) (lf 68727597867123) (lf 1572928) (lf 1548349)))) (node (node (node (lf 5033385995) (lf 139100906021021) (lf 136905574121688) (lf 138552827412566)) (node (lf 1302559) (lf 6510223433) (lf 3162411) (lf 1302559)) (node (lf 15637749927) (lf 1810525) (lf 3424615) (lf 15637749927)) (node (lf 133053390700723) (lf 6644391979) (lf 136349643374616) (lf 133053390700723))) (node (node (lf 1187857) (lf 1433759) (lf 139104597409980) (lf 138554572243056)) (node (lf 18144022437905) (lf 12470512451469814947858) (lf 3522871) (lf 18144022437905)) (node (lf 4094042157) (lf 123709890977949) (lf 3457393) (lf 4094042157)) (node (lf 1396146674501730326) (lf 62129722695729) (lf 117658348077086) (lf 1396146674501730326))) (node (node (lf 30238650327047) (lf 56630687899719) (lf 3187075) (lf 30238650327047)) (node (lf 123708011454623) (lf 1769687) (lf 3195205) (lf 123708011454623)) (node (lf 26941189365777) (lf 106390194929471084095471648) (lf 3416479) (lf 26941189365777)) (node (lf 106115288604825) (lf 1990771) (lf 131953610063926) (lf 106115288604825))) (node (node (lf 50031738724379) (lf 5436448843) (lf 3277083) (lf 50031738724379)) (node (lf 30239724199943) (lf 136903762043033) (lf 3391835) (lf 30239724199943)) (node (lf 132504104607917) (lf 15571148966) (lf 123154966773776) (lf 132504104607917)) (node (lf 68723839311931) (lf 13724918087124272185396) (lf 126456722931776) (lf 68723839311931))))) (node (node (node (node (lf 141838208024582) (lf 68723570860061) (lf 136355885498548) (lf 1753174)) (node (lf 50031738740763) (lf 7315628109) (lf 3473695) (lf 50031738740763)) (node (lf 127005875364007) (lf 51133398212635) (lf 3342685) (lf 127005875364007)) (node (lf 1466419) (lf 62129454243913) (lf 85772107743256) (lf 1466419))) (node (node (lf 10470162573) (lf 139101174472861) (lf 1121530463204868280) (lf 138553095848026)) (node (lf 10551960966121102983190) (lf 132506252353681) (lf 3440943) (lf 10551960966121102983190)) (node (lf 32438747504683) (lf 68725718605909) (lf 3342697) (lf 32438747504683)) (node (lf 7852236853) (lf 1941613) (lf 105563585773596) (lf 7852236853))) (node (node (lf 3422773267) (lf 35737953509409) (lf 8658067577) (lf 3422773267)) (node (lf 53330676293663) (lf 7852466261) (lf 3506491) (lf 53330676293663)) (node (lf 15906349229) (lf 794719) (lf 3277173) (lf 15906349229)) (node (lf 35737953558553) (lf 13577380161132188991536) (lf 136350046027806) (lf 35737953558553))) (node (node (lf 118208171548823) (lf 5436416071) (lf 3293443) (lf 118208171548823)) (node (lf 123708011454621) (lf 1777753) (lf 3408207) (lf 123708011454621)) (node (lf 62126769446959) (lf 123709823844512) (lf 3473791) (lf 62126769446959)) (node (lf 33539064487963) (lf 1666395641519685682) (lf 117660227125306) (lf 33539064487963)))) (node (node (node (lf 2617434119) (lf 68723839311901) (lf 66527500640313) (lf 1966192)) (node (lf 85232590957988797898440714) (lf 1504253957957566534) (lf 3195173) (lf 85232590957988797898440714)) (node (lf 3825541159) (lf 12765570287405265141786) (lf 3473761) (lf 3825541159)) (node (lf 32439284424723) (lf 13282196222757367775272) (lf 105563317338136) (lf 32439284424723))) (node (node (lf 2080514063) (lf 1581231) (lf 14020102025498824769596) (lf 136354475212896)) (node (lf 88521357615255) (lf 63228026200147) (lf 3211569) (lf 88521357615255)) (node (lf 3959808043) (lf 53332555767837) (lf 3506539) (lf 3959808043)) (node (lf 9002857885867424759956) (lf 8389500973) (lf 126454307012636) (lf 9002857885867424759956))) (node (node (lf 1237015) (lf 11806492703664302850080) (lf 8658034801) (lf 1237015)) (node (lf 53330676293661) (lf 48934106587159) (lf 3350935) (lf 53330676293661)) (node (lf 25841409253391) (lf 6376087583) (lf 3375481) (lf 25841409253391)) (node (lf 66524816023593) (lf 132507057856689) (lf 102266795671606) (lf 66524816023593))) (node (node (lf 1253401) (lf 7047094345) (lf 3482023) (lf 1253401)) (node (lf 123708011454609) (lf 66526426882121) (lf 3277139) (lf 123708011454609)) (node (lf 35737416572945) (lf 194621209362531) (lf 85771570872336) (lf 35737416572945)) (node (lf 1414163272302936090) (lf 16376553650) (lf 131953878499386) (lf 1414163272302936090)))) (node (node (node (lf 2885804043) (lf 139101174472891) (lf 136905641238745) (lf 119861129461846)) (node (lf 1286173) (lf 1712209) (lf 3162407) (lf 1286173)) (node (lf 7046897705) (lf 14765744282) (lf 3162467) (lf 7046897705)) (node (lf 11289920815357093109778) (lf 136905372803241) (lf 123155503644696) (lf 11289920815357093109778))) (node (node (lf 25840603750407) (lf 1532063) (lf 139104664395965) (lf 138553901154406)) (node (lf 18144022470673) (lf 63227757748243) (lf 3424567) (lf 18144022470673)) (node (lf 3288703019) (lf 105180088500219139439820828) (lf 3342701) (lf 3288703019)) (node (lf 30239992635415) (lf 16913375404) (lf 102265185058846) (lf 30239992635415))) (node (node (lf 30238650327059) (lf 630857) (lf 8657969217) (lf 30238650327059)) (node (lf 53330676293649) (lf 12617996333166656897046) (lf 3522881) (lf 53330676293649)) (node (lf 1360112928808026126) (lf 53332555800657) (lf 3219847) (lf 1360112928808026126)) (node (lf 136901614297241) (lf 132506990543024) (lf 119858981978166) (lf 136901614297241))) (node (node (lf 1269787) (lf 745547) (lf 3391755) (lf 1269787)) (node (lf 12081004712) (lf 103972048106303450790821912) (lf 3490135) (lf 12081004712)) (node (lf 132503030849705) (lf 1612345298024710182) (lf 105562780467216) (lf 132503030849705)) (node (lf 35738222026805) (lf 66528306159701) (lf 117660629778496) (lf 35738222026805)))) (node (node (node (lf 5033517067) (lf 106115557138589) (lf 136905574121656) (lf 123159932829786)) (node (lf 18144022454295) (lf 7583965257) (lf 3244331) (lf 18144022454295)) (node (lf 12416589993) (lf 53332555817045) (lf 3457383) (lf 12416589993)) (node (lf 4094074931) (lf 199018853187658) (lf 138548666662936) (lf 4094074931))) (node (node (lf 114909770817677) (lf 1581121) (lf 139104597278908) (lf 138555109113976)) (node (lf 35736342749209) (lf 5973385299) (lf 3211577) (lf 35736342749209)) (node (lf 7315267629) (lf 139103053766813) (lf 3482023) (lf 7315267629)) (node (lf 1396146124410372118) (lf 62129722499121) (lf 119857371365406) (lf 1396146124410372118))) (node (node (lf 47830836371463) (lf 6912925767) (lf 3195139) (lf 47830836371463)) (node (lf 106113677893785) (lf 14497276054) (lf 3227973) (lf 106113677893785)) (node (lf 62125695688749) (lf 106390194929471083827036192) (lf 3359103) (lf 62125695688749)) (node (lf 136902151184553) (lf 64329148555315) (lf 136351656640566) (lf 136902151184553))) (node (node (lf 32437673615379) (lf 6241755211) (lf 3293467) (lf 32437673615379)) (node (lf 56628540203047) (lf 136904298930329) (lf 3440987) (lf 56628540203047)) (node (lf 132503030833297) (lf 15571148966) (lf 126453501706256) (lf 132503030833297)) (node (lf 33539064504349) (lf 13724936103172250435636) (lf 131954281152576) (lf 33539064504349))))) (node (node (node (node (lf 1543626759) (lf 35738221977629) (lf 138555110105268) (lf 1785946)) (node (lf 50031738707987) (lf 5436432399) (lf 3490079) (lf 50031738707987)) (node (lf 100067236446375) (lf 12765570287955625001034) (lf 3318163) (lf 100067236446375)) (node (lf 32439284441139) (lf 62129454243881) (lf 86871619387416) (lf 32439284441139))) (node (node (lf 1171471) (lf 139100905906333) (lf 2072701) (lf 126458870415456)) (node (lf 10551960966121102983182) (lf 16107839632) (lf 3457327) (lf 10551960966121102983182)) (node (lf 3154485291) (lf 51133398229021) (lf 3391851) (lf 3154485291)) (node (lf 16443154611) (lf 8389533805) (lf 1277980) (lf 16443154611))) (node (node (lf 5570256915) (lf 11806492703664571351088) (lf 8658067569) (lf 5570256915)) (node (lf 35736342732825) (lf 7852499029) (lf 3522875) (lf 35736342732825)) (node (lf 1062952877965025420) (lf 6510338079) (lf 3309941) (lf 1062952877965025420)) (node (lf 66524816023607) (lf 13577380161132188794928) (lf 138549069316126) (lf 66524816023607))) (node (node (lf 118209782210711) (lf 5973286983) (lf 3326211) (lf 118209782210711)) (node (lf 106113677861009) (lf 53332287348821) (lf 3440975) (lf 106113677861009)) (node (lf 62125695688721) (lf 123709823778976) (lf 3506559) (lf 62125695688721)) (node (lf 33539064422427) (lf 1666395090623021106) (lf 119859250413626) (lf 33539064422427)))) (node (node (node (lf 92919001391241) (lf 95509714816837451367415836) (lf 13872528070710125199416) (lf 1982578)) (node (lf 120407194837147) (lf 1504253957957566478) (lf 3260709) (lf 120407194837147)) (node (lf 7046766631) (lf 1802459) (lf 3490145) (lf 7046766631)) (node (lf 63225878470707) (lf 13282196226605859799080) (lf 1245208) (lf 63225878470707))) (node (node (lf 3154255887) (lf 1581215) (lf 14020102025498287898684) (lf 138553498501216)) (node (lf 720663361889681550) (lf 63227623530515) (lf 3162419) (lf 720663361889681550)) (node (lf 3154468875) (lf 68725987057741) (lf 3539307) (lf 3154468875)) (node (lf 1499191) (lf 13429788193594314162220) (lf 136349911810076) (lf 1499191))) (node (node (lf 30238650343447) (lf 12953559217) (lf 8658034785) (lf 30238650343447)) (node (lf 35736342700049) (lf 48934106488855) (lf 3375425) (lf 35736342700049)) (node (lf 1360113478899417126) (lf 778327) (lf 3424633) (lf 1360113478899417126)) (node (lf 66524816023577) (lf 132507057660081) (lf 105565330604086) (lf 66524816023577))) (node (node (lf 119309428007063) (lf 7047159881) (lf 3514795) (lf 119309428007063)) (node (lf 368681) (lf 66526963769429) (lf 3342675) (lf 368681)) (node (lf 62126769446953) (lf 1892455) (lf 86871082516496) (lf 62126769446953)) (node (lf 1414162721943142426) (lf 1990834) (lf 136351925076026) (lf 1414162721943142426)))) (node (node (node (lf 5033287691) (lf 139100906021045) (lf 136905641238713) (lf 123159664394326)) (node (lf 121508719730843) (lf 6510223437) (lf 3211559) (lf 121508719730843)) (node (lf 11879653543) (lf 14765744282) (lf 3309923) (lf 11879653543)) (node (lf 133603213631667) (lf 131957033582760) (lf 126454038577176) (lf 133603213631667))) (node (node (lf 2080497671) (lf 1499311) (lf 139104127525053) (lf 133057014022256)) (node (lf 35736342749213) (lf 63228026183699) (lf 3473719) (lf 35736342749213)) (node (lf 4094009387) (lf 105181121517887267174711324) (lf 3285391) (lf 4094009387)) (node (lf 1396146674501828646) (lf 1974385) (lf 105563719991326) (lf 1396146674501828646))) (node (node (lf 47830836371475) (lf 178126521466952) (lf 8657838145) (lf 47830836371475)) (node (lf 123705863954589) (lf 12617996333166656798742) (lf 3547567) (lf 123705863954589)) (node (lf 1450033) (lf 106390194929471084095537232) (lf 3375485) (lf 1450033)) (node (lf 106115288703129) (lf 132506722107568) (lf 123157516910646) (lf 106115288703129))) (node (node (lf 32437673631771) (lf 6107521035) (lf 3162391) (lf 32437673631771)) (node (lf 1368103) (lf 136904298930391) (lf 3211609) (lf 1368103)) (node (lf 106114751783057) (lf 1900775) (lf 1179664) (lf 106114751783057)) (node (lf 35738222026797) (lf 66528306159669) (lf 119859653066816) (lf 35738222026797)))) (node (node (node (lf 80396297311661228071944203) (lf 139101174472885) (lf 136905573990584) (lf 126458467762266)) (node (lf 18144022454287) (lf 7584096337) (lf 3309867) (lf 18144022454287)) (node (lf 15637815465) (lf 53332555817037) (lf 3539303) (lf 15637815465)) (node (lf 7852171315) (lf 199018853187626) (lf 86871887822876) (lf 7852171315))) (node (node (lf 114909770817673) (lf 35738222010417) (lf 139104060407996) (lf 114909770817673)) (node (lf 53328528793625) (lf 6241820755) (lf 3359035) (lf 53328528793625)) (node (lf 7315365933) (lf 139103322218653) (lf 3391859) (lf 7315365933)) (node (lf 1515577) (lf 70926084153393) (lf 123155906297886) (lf 1515577))) (node (node (lf 47832447049751) (lf 5839052807) (lf 3227907) (lf 47832447049751)) (node (lf 123705863938201) (lf 14497276054) (lf 3260741) (lf 123705863938201)) (node (lf 35737416622121) (lf 123709890961617) (lf 3383707) (lf 35737416622121)) (node (lf 136902151184537) (lf 64329148424243) (lf 138550679928886) (lf 136902151184537))) (node (node (lf 50029859659795) (lf 7315497035) (lf 3359007) (lf 50029859659795)) (node (lf 56628540137479) (lf 1794139) (lf 3473755) (lf 56628540137479)) (node (lf 106114751733905) (lf 1892518) (lf 131951059927056) (lf 106114751733905)) (node (lf 68723570860085) (lf 139104933028083) (lf 133053792796736) (lf 68723570860085))))) (node (node (node (node (lf 2617368583) (lf 68723839311925) (lf 2039929) (lf 1835104)) (node (lf 50031738707979) (lf 5436399631) (lf 3522847) (lf 50031738707979)) (node (lf 126456052433063) (lf 12765570287955625000986) (lf 3375457) (lf 126456052433063)) (node (lf 63225610018867) (lf 66528037642281) (lf 100065759117336) (lf 63225610018867))) (node (node (lf 17043571204103) (lf 1581243) (lf 14020102025498824900700) (lf 131956428636256)) (node (lf 10551960966121102950414) (lf 50033618231379) (lf 3506479) (lf 10551960966121102950414)) (node (lf 3959791659) (lf 68725718605853) (lf 3441003) (lf 3959791659)) (node (lf 16443187381) (lf 7584194637) (lf 119857237147676) (lf 16443187381))) (node (node (lf 5570453523) (lf 11806492703664571351072) (lf 8658067553) (lf 5570453523)) (node (lf 53328528777241) (lf 1761367) (lf 3178813) (lf 53328528777241)) (node (lf 1433647) (lf 6376087639) (lf 3342709) (lf 1433647)) (node (lf 66524279136281) (lf 13577380161131920359472) (lf 1425454) (lf 66524279136281))) (node (node (lf 100066162573463) (lf 7047028807) (lf 3350935) (lf 100066162573463)) (node (lf 123705863905425) (lf 53332287348809) (lf 3457359) (lf 123705863905425)) (node (lf 35737416605713) (lf 123709555343520) (lf 3539327) (lf 35737416605713)) (node (lf 1414163272303001642) (lf 1999091) (lf 123157785346106) (lf 1414163272303001642)))) (node (node (node (lf 10201727113) (lf 95509714830349899516968988) (lf 13872528070710125068344) (lf 2031736)) (node (lf 120409073885339) (lf 1504253957957533710) (lf 3309861) (lf 120409073885339)) (node (lf 3825606697) (lf 14765744282) (lf 3514795) (lf 3825606697)) (node (lf 63225610002451) (lf 136905372803303) (lf 117657945423896) (lf 63225610002451))) (node (node (lf 25840603750411) (lf 1532087) (lf 139104664527069) (lf 131956831289446)) (node (lf 1318945) (lf 63228026216531) (lf 3277107) (lf 1318945)) (node (lf 3959775243) (lf 53332555702301) (lf 3178861) (lf 3959775243)) (node (lf 31339772796967) (lf 139104396091565) (lf 138548935098396) (lf 31339772796967))) (node (node (lf 47830836387863) (lf 12953526449) (lf 8658034753) (lf 47830836387863)) (node (lf 53328528744465) (lf 47834326425623) (lf 3408193) (lf 53328528744465)) (node (lf 1360113478899417102) (lf 6376054815) (lf 3449251) (lf 1360113478899417102)) (node (lf 94300641436780481642561560) (lf 132506990739664) (lf 1490998) (lf 94300641436780481642561560))) (node (node (lf 119307817394313) (lf 6107537483) (lf 3547567) (lf 119307817394313)) (node (lf 160532187676712) (lf 66526963769417) (lf 3424599) (lf 160532187676712)) (node (lf 91882494582086001678942224) (lf 1612345848116297798) (lf 100065222246416) (lf 91882494582086001678942224)) (node (lf 12550824091) (lf 2007157) (lf 138550948364346) (lf 12550824091)))) (node (node (node (lf 2885902347) (lf 139100906021037) (lf 136904835801273) (lf 131955757547606)) (node (lf 121506840682637) (lf 7583965261) (lf 3309863) (lf 121506840682637)) (node (lf 12416524455) (lf 1794202) (lf 3408231) (lf 12416524455)) (node (lf 102266796671155) (lf 136355549880488) (lf 131951596797976) (lf 102266796671155))) (node (node (lf 3154370575) (lf 1499295) (lf 139104597410012) (lf 136355548954736)) (node (lf 53328528793629) (lf 12470404365078758055954) (lf 3506487) (lf 53328528793629)) (node (lf 7315234859) (lf 139103322218715) (lf 3375473) (lf 7315234859)) (node (lf 1396146674501828630) (lf 70926084186217) (lf 1294366) (lf 1396146674501828630))) (node (node (lf 47832446984211) (lf 5839069255) (lf 3162371) (lf 47832446984211)) (node (lf 123705863954585) (lf 12617996332616565440534) (lf 3178821) (lf 123705863954585)) (node (lf 35737416622125) (lf 106390194929471084095537184) (lf 3391869) (lf 35737416622125)) (node (lf 136902151184565) (lf 1085497268139327664) (lf 126456051843126) (lf 136902151184565))) (node (node (lf 50029859676187) (lf 614411) (lf 3244315) (lf 50029859676187)) (node (lf 30239724216359) (lf 123709622509721) (lf 3359067) (lf 30239724216359)) (node (lf 106114751766673) (lf 15571148966) (lf 119856431841296) (lf 106114751766673)) (node (lf 35738222026781) (lf 68727329415221) (lf 123158187999296) (lf 35738222026781)))) (node (node (node (lf 15944059559947) (lf 106115557073053) (lf 1121530463204868280) (lf 131956025983066)) (node (lf 18144022421519) (lf 6510223377) (lf 3359023) (lf 18144022421519)) (node (lf 15637881001) (lf 68725987057755) (lf 3211625) (lf 15637881001)) (node (lf 4094107701) (lf 199018852991018) (lf 100066027552796) (lf 4094107701))) (node (node (lf 1812127763) (lf 35738222010401) (lf 1139544861982818492) (lf 1812127763)) (node (lf 35736342749201) (lf 7852433491) (lf 3391803) (lf 35736342749201)) (node (lf 12685025453) (lf 123160135155868) (lf 3424627) (lf 12685025453)) (node (lf 35737953558581) (lf 62129454063665) (lf 126454441230366) (lf 35737953558581))) (node (node (lf 47832446984199) (lf 6912794631) (lf 3260675) (lf 47832446984199)) (node (lf 106113677893777) (lf 14497276054) (lf 3293509) (lf 106113677893777)) (node (lf 26941189333009) (lf 123709890961569) (lf 3408255) (lf 26941189333009)) (node (lf 136901614182553) (lf 1666395641519816786) (lf 105565599039546) (lf 136901614182553))) (node (node (lf 32437673615371) (lf 6241787981) (lf 3408159) (lf 32437673615371)) (node (lf 10847144907794660253702) (lf 51133398278219) (lf 3490139) (lf 10847144907794660253702)) (node (lf 132504104607913) (lf 1908841) (lf 136349106503696) (lf 132504104607913)) (node (lf 33539064438813) (lf 136905641320629) (lf 136352327729216) (lf 33539064438813))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18f614e83430515 0x128a23ec55d08f9 0x133231fc5190a9e 0x11bc26946418aba) (w 0x15362a7854c89a7 0x20c2f344d189a2 0x127e2ae849e8c87 0x1916061834506b5)) (q (w 0x1102323c47d0a0d 0x141a238c4710ab6 0x15742ad46498aba 0x193622085070c97) (w 0x157425e464f86b6 0x146e235851a897b 0x192c2a5465186e6 0x194e08c83968c97))) (q (q (w 0x19562ad855d0a6d 0x532243c46f090d 0x58c125465781f6 0x196e2b284408cb3) (w 0x120a32ec48508da 0x29232fc4a50a76 0x198e06186618106 0x15e2332c12b029d)) (q (w 0xf1a333c0c3017e 0x1544256440b8816 0x64607781910912 0x912256c1c50369) (w 0x197c052466983f2 0x19b617c84208cd7 0x3ca337c3fd07d5 0x143c28641d583aa)))) (q (q (q (w 0x139e29d84e68ce3 0x16d2211c2fb0845 0x164a339c5bd08aa 0x13a233ac58b08aa) (w 0x11a425944e98a1e 0x12ce323835888d3 0x133e2ab8559099d 0x181227bc55d09ed)) (q (w 0x11b4261455d811e 0x12fe2ac84be8cef 0x19dc27f467988fe 0x186c22a85f48cef) (w 0x15762ae85e08cf7 0x138227bc4f70aa9 0x19f6248825508ce 0x12922b0c5610881))) (q (q (w 0xd34301467f88d6 0x1a0e268840e8d03 0x12da342c18303d1 0x12de24281b908da) (w 0x1202277c54f09dd 0x14ec2b1468788d2 0x544252c441094a 0x12a623784a88d13)) (q (w 0x176a345c4ef09c9 0x1a362ea85d105d2 0x1212347c5590aad 0x714315448588da) (w 0x122a348c5d50bee 0x12ee07784bb0aa6 0x11b6236850d06b1 0x12340c98461095d))))) (q (q (q (q (w 0x118626b82548327 0x119e07784670921 0x1712248c55909f1 0x139c24144af8886) (w 0x111c221862a8a1b 0x1a56157861c8d27 0x1a5e0fc81f70b5d 0x110412486410ab5)) (q (w 0x17a40fb85aa8c83 0x54432f80a68d33 0x159628785648d37 0x14e232ec65d014d) (w 0x4ac0f5446b88d6 0x153c29f45398406 0x1a7e1d983d08d3b 0x1872350c3a307a1))) (q (q (w 0x1042351c5d301f6 0xd0c30346a58a96 0x1aa62a884568d4f 0x1aae07780030912) (w 0x170a096c125025a 0x156429e46ad87e2 0x1ac609581528d5f 0x1ace29e85590a2d)) (q (w 0xa356c6ad0b89 0x145a22bc45908ae 0xfc41f14459897e 0x1ade2ac84a08d6b) (w 0x1ae60e181c50b31 0x17262f6812b0b91 0xdca237c46f0989 0x12f42aa44c581f6)))) (q (q (q (w 0xfbc0f8843a897b 0x1af60e285b48d77 0x17c435fc1c50c1d 0x14f635b853c8d83) (w 0x1304294c53b0a51 0x10dc0d484028983 0x6340f4453b887a 0x1b16095839e8d87)) (q (w 0xe7e1cf84c103d5 0x12c4260c5590a49 0xf361e683b08d8f 0x14fe29f854f0a4d) (w 0x79a364c3df0736 0x1adc29246cb88de 0x1ade1d2842c8a4b 0xf12366c1c70bfd))) (q (q (w 0x153c28c46cf874a 0x153e10185a28a33 0x17e2368c0d506c9 0x47c1ca46d386d2) (w 0x18121cac419083a 0x1aa426b46d58692 0x1aaa26bc2550006 0x1012354c1850316)) (q (w 0xb62219c4330352 0xdfc20d46d785ea 0x19f633e80ee8db3 0x107236dc3370619) (w 0x3ba36ec419023e 0x13c05141938326 0x6541f646df869e 0x1b862ac847e832b)))))) (q (q (q (q (q (w 0x103a081c10306f9 0xfc4325c4410c96 0x193632683568dc7 0xc14372c4910abd) (w 0x9d426b46e78882 0x1a1c053426f84de 0x1a0c1234275836e 0xe941cd4683889e)) (q (w 0x1ba604180a28d0f 0x135a27cc6e109f1 0xc22370c2b1054e 0xd6a375c27300ee) (w 0xa7c05286478c8e 0xc7c18446ed8056 0xe0c15083c08ddf 0x191e32380a28de3))) (q (q (w 0x13ca379c29906b5 0xb542b2c4410aca 0x1bde2af84408deb 0x193237cc3310c99) (w 0x15642af46fb863e 0x9522abc4410aae 0x155421444e189c2 0x156c32483548abf)) (q (w 0x13ce28784f28ab7 0x159a324c05d0de9 0x11040f686f588de 0x12e626a84b88dfb) (w 0x135622081b70ace 0xb6237fc4b90375 0xbd41b0470185c6 0x1c1602e80a28e07)))) (q (q (q (w 0x108232ac6550881 0xe461c88377022e 0xdf226dc4db04a9 0x7b2329c3750ca6) (w 0xfbc21547078106 0x1c2e04183088e13 0x101226fc4df04a9 0x1c361f383ed034a)) (q (w 0xdbc1b9810d0719 0x156e2ad8440821b 0x110227fc50f09fd 0x1740db450f8dea) (w 0x143e28781e88deb 0x1b9622086e5060d 0x18f2387c25b0515 0xac052463d84b6))) (q (q (w 0x1c4e0e1824a8e23 0x1ba2322c4550c89 0xd0437746e98696 0x198e1a286628ddf) (w 0x1bea376c3510dd9 0xd1432346fb8682 0x118e23180028c8f 0xa232c4650005)) (q (w 0x1174001445b88b6 0xe22f800288bb 0x3ba00ec4730039 0x122c077445f8912) (w 0x122624680ee88e7 0x952077c48f01dd 0x137412a448b89b2 0x12362b3844084ab))))) (q (q (q (q (w 0x72220c5630881 0x1544289401d8ab2 0x11d62a88474891f 0x1262249c5510925) (w 0x154c22d44998aa2 0x11ce2a9847288b7 0x1172245c5530915 0x152426d445d8a92)) (q (w 0xe29a800289b3 0x952244c5350911 0x141423d42558a6a 0x118e282846288f7) (w 0x119226dc50509bd 0x112433444658996 0x13761a787048997 0x1bea26fc0c10dd9))) (q (q (w 0xd3c3244505888e 0xb5c05082908a27 0x124427784e70616 0x14d637b85610882) (w 0x91a2a4c2730e1d 0x11c4266455183ee 0x156632a83c48aa7 0x1436148850d0149)) (q (w 0xec621d81430761 0x135a2b1c20908cd 0xfaa2b3c25d04ae 0x154c12543eb880a) (w 0x1926093867c880b 0x1562334c0770dbd 0x1cc1884559874a 0x196c24280a28cfb)))) (q (q (q (w 0xf7c34e84e48ddb 0x1c1615a826e8df7 0x10aa387c4d3048d 0x154c12347158aaa) (w 0x1c5e1ee842a8aa7 0x9ba38cc04b05bd 0x148238dc25d04ae 0x147c1c4471d89b6)) (q (w 0x14a4278471f88e6 0x96c1b482d10736 0xf02390c2af04e6 0xe941e047238caa) (w 0xec61d884368783 0x1c9603b8327060d 0xeb2393c37f079d 0x1b9a394c39b026e))) (q (q (w 0xa742ad46e784e6 0x1cae23385328ab7 0x1cb613f827b0515 0xf841ef8047056d) (w 0xa0c13d839a808f 0x1cbe23385228507 0xfa2398c49701fd 0x118c398473387de)) (q (w 0x1c9e393836e8e63 0x92a259c4b30145 0x7e43204735899a 0x1ce612d82d08e6f) (w 0xdaa39dc4090855 0x1aec123473d891e 0x11b432d46bb8c96 0x1cfe171841c88db))))))) (q (q (q (q (q (q (w 0x1d06159805505ad 0x3fa3a1c1f9048d 0x12640984745892a 0x1a741ef474788be) (w 0xaac38247498ac2 0x1d2e14983d48e0b 0x159439cc2af0e71 0xf0614e83c08acb)) (q (w 0x12aa3a6c3af0871 0xfea0b7c16f08e6 0x12ae1ef83e5033a 0x107e1f781bd083d) (w 0x119a3a7c3f10855 0x29a3a8c16902da 0x15141fc475380ba 0xb0e161854589b6))) (q (q (w 0x1d123aac05d0dd1 0xe3c1ba47458212 0x1d66135836e8eaf 0x92a3adc12f0741) (w 0x13341ad8411077e 0x158423886710a9a 0xabc169475d8cb6 0x1d8615782d08ebf)) (q (w 0x9d233bc67703d5 0x11bc0f54275809a 0x47608e83968ec7 0xd621cbc079060d) (w 0x7342ed4765853a 0x1ec03f84648ecf 0x72410382468ed3 0x91c0d0842a8ed7)))) (q (q (q (w 0x57422f476d840e 0x204231476f82ae 0x115432d477180fa 0x1dd609f83d28ee7) (w 0x2923bbc2730611 0x1c9a3bcc0770696 0x1acc1ef47278a36 0x1ace343862c87bf)) (q (w 0xfb41f381a5032d 0x6961d58428832f 0x4123bdc1350d55 0x4661ba837d0232) (w 0xf8a3bec0fb0c11 0x1abc1f1477f831a 0x1e06254814c87c7 0x1c4a3c1c18d0369))) (q (q (w 0x130428b471382c6 0x1e1619d83128a2f 0x3ec3124787811a 0x6140fe81e68f13) (w 0x116c24a810083fb 0x1e361b483e08f17 0x15b21fec3fd07cd 0x19723c7c02d006e)) (q (w 0x1e242ea4791806e 0x1e4e02e82d28f13 0x17dc2da80c10ae5 0x1e5e14e828c8f2b) (w 0x7e4365c6cb0919 0x4c4231849c8f33 0x1e6e03282e0893b 0x9423cec2730515))))) (q (q (q (q (w 0xf4208ac117022a 0x85421c4117871e 0xb2408642158802 0x7460e88420821b) (w 0xc42164c401086d 0xf7c1b74311811e 0x11141d2872287bf 0x1e7e095839c8e47)) (q (w 0x18ea3d0c31f0b75 0x1a4e349862d089a 0x19461b486510881 0x1e3a3d1c2e10c05) (w 0x34c2de47a58546 0x1762333c6670ada 0x5041e647a7853a 0xf3633387948283))) (q (q (w 0x1b3a333c34b0e15 0x110c3a746cf888a 0x1ade22286b68e17 0x1d7a3a7c34f0f25) (w 0xd24375475f868e 0x15261a485488dd7 0x1c42392c34b0e49 0xd2c330471186a2)) (q (w 0x19861a487388697 0x19a239cc34f0e81 0x110c3b546698162 0xd3e1a787528e83) (w 0x1d923a9c3450ee5 0x11441e0476588a2 0x15961a485648783 0x156a371c4430dc5)))) (q (q (q (w 0x11243b6455b88a2 0x14d61a885348ed7 0x1d82378c4510de1 0xd0c3cb4761868e) (w 0x1d961a187648edb 0x156a389c4530e25 0xd24373455b8686 0x1cde22487368dcf)) (q (w 0x1c823b9c4490f31 0xda41b84721869a 0x1e5612d86328f27 0x5123cbc22101e5) (w 0xa7430540218042 0x1cbe397838a8f33 0x1cf622f873d0739 0x18a430d875f0c29))) (q (q (w 0x18a613983a08c2b 0x1d1a3d4c4030e99 0x122426447ab826a 0x11e600184788993) (w 0x10723d6c04b05c1 0x100c21c47098e12 0x110c2ab870a8f5f 0x1cce399842a8aaf)) (q (w 0x6da38ac4710e29 0x10c41e847b1831a 0xf400747b38836 0x464083812100de) (w 0x944114842107aa 0x3e115817f0726 0x100401ec3af01e5 0x8a037c41b07a2)))))) (q (q (q (q (q (w 0x10f40a280970076 0x100407983af07a6 0xdc428b879e8047 0x173c306836901f6) (w 0x171c30483e70bc2 0xe3c01184390746 0x89c114806f06fe 0x8e007822b04a2)) (q (w 0xee21c83cb0835 0xd2c037c0750b4d 0xec0114097814a 0x1e7c29f83e08077) (w 0x532083c18d06d2 0x3ca090c3e10a7a 0x5e4007803b0802 0x8743cb400f8046))) (q (q (w 0xe7a01dc00f0047 0x9cc30d41458256 0x1be041806e843b 0xec0bf83930f65) (w 0x75c3cb400f801e 0x10e201dc00f03b6 0x93c1e8439f882a 0xf4007803b073e)) (q (w 0x3e00781db03ae 0x3ec3cf86c70369 0x1c7201dc18d06d2 0x4441c6827d057e) (w 0xe841f283e104ce 0xec0a6837106e6 0x146c33f83690256 0x12c435784b50a52)))) (q (q (q (w 0xee07d818d036a 0x76e02e804d0b1d 0x193a127c44d08d9 0x20c2ce439f889a) (w 0x1dc2d043e780f2 0x161c02785d08803 0x2f42bc404f83b6 0x1e0424641db8172)) (q (w 0x106e1a8850c882b 0x6e2258c4450881 0x58c12444b580ba 0x42c0d080ee8a1b) (w 0x145e27986148343 0x1cfa29ec2af0efd 0xe943cf453f87de 0x10160e284048b1f))) (q (q (w 0xc222d3c25b051d 0x81c2b145d18cee 0x6a60d483ea8ac7 0xca6196832909c1) (w 0xdaa1f5c2ef0de5 0x44c39745158a2a 0x3fa150c2a10227 0x14a41ce46158016)) (q (w 0x1b1e03f84568cef 0xdda379c2fb0839 0xa8c1e9437786fe 0x1cfe3b1848c8e3b) (w 0x154e1a280c30aa5 0xc5a350c37f0d41 0x1a3c399476380e6 0x7ac33c80a88e67))))) (q (q (q (q (w 0x1e0602c84568eff 0x1baa3cbc07b0d55 0x1ece38886eb89f2 0xfea3dac321072d) (w 0x124c22f43fb857e 0xdcc133838c8f6f 0x2840dd437186e2 0x3dc355437382a6)) (q (w 0x1b1a3dcc0f9071b 0x1eee22f86c780f6 0xdcc10080f901ee 0x12a437e81e703fa) (w 0x1ef6246846f0972 0x10aa3c0c0530f01 0x4ac36547bf863e 0xf841fd83e48d97))) (q (q (w 0xcc017846287f7 0xf0c135838a8f83 0xe2e09c813d078a 0x53a2dcc04f0b71) (w 0xc7c39947c38cbe 0xbca342c0830d0a 0x79a179c48b09ea 0xda41f244f58256)) (q (w 0x1cae39583ac8e67 0xdc23e2c27d0759 0x1cda3e3c4670a46 0xdc1a547c982c6) (w 0x1b1613986c48f97 0x22e22e84770115 0x1176053865f02a5 0x83223bc16b0495)))) (q (q (q (w 0x96c262420d8992 0x197e0df845e8993 0x22a3e6c0370b8d 0x45a045c031006a) (w 0x1c5208bc143027e 0x1d9c2c34715863e 0x1b342c545878d72 0x1442c246b98d72)) (q (w 0x29a028c2c7009e 0x58c32046cd806e 0x13fc16583068ecf 0x195632a83c68f9f) (w 0x1bb2344c0fb0d11 0x1f3e326865b0f9e 0x1f4630384550be1 0x17123a5c37f0e95))) (q (q (w 0x1bac3bc47a18f42 0xcbc19584e08dd7 0xcbe17684608657 0x1bb23e7c0830f9d) (w 0x1742e947d38106 0x9e418446138c26 0xc7437b846d0922 0x158e2b183288fab)) (q (w 0x172a3ebc05d0b9d 0x9ac2a247d98106 0x113c0b184048a8b 0x1d9e22987668fb7) (w 0xc1a3eec18d0a1d 0x1042382c3090e0a 0x1f7e22a81c505d2 0xf923f0c33b0879)))))))) (q (q (q (q (q (q (q (w 0x18423f1c18d055e 0x50c34f47e583f2 0x21c231469f87a2 0x12ec0e74085810a) (w 0x73e15484d6810f 0x1c1a154c0b70b45 0x26c18344bb8256 0x109a383c2af0ebe)) (q (w 0x3ec3c9442789ee 0x1f9e02e860289ef 0x16da3f4c2210f51 0x113430747eb806e) (w 0x170c03a85388fdb 0x14e62f6863b0b5a 0x16ca2d6c12b0bd5 0x2f42c547ef806e))) (q (q (w 0x3442c2458b8186 0x2dc2c147f18186 0x31c2ce4583817a 0x1782063c5830b0a) (w 0x33c2c245838f96 0x2f42b440cf8182 0x942067c0cf0ada 0x16da06fc0df02ee)) (q (w 0x3c43f44177817a 0x1fa614e864e8ad3 0x188a06fc21f01bd 0x1a9210fc5ef0106) (w 0x1fce1c086a588e2 0x1792060c0c10ae9 0x2dc2d247f580ee 0x19561c08654816f)))) (q (q (q (w 0x942335c66b029d 0x163206dc21101b6 0x6b4028421180c6 0xd361a685a680a3) (w 0x1ed22d3c3490f39 0x3c2b4479d8682 0x196622986588ad3 0x1ea21a1c34307d5)) (q (w 0xd1425943eb81e2 0x12ce22a8552868b 0x1c52076c0ed0715 0xd443c8438b888e) (w 0xd1e1a387068aa7 0x1efa1a1c44d0685 0xd243bb4707888e 0x101622784048e2b))) (q (q (w 0xe2a2acc4450ab1 0xd2438243418682 0xe2e22386848693 0x1de2342c25b0b7d) (w 0xce418847058166 0x1dde19e85a48623 0x178e2f182e90bcd 0x18623bcc1030b8d)) (q (w 0x16a230cc62d05d2 0x12a433247918162 0x125400081008f53 0x66c08484730322) (w 0x12ec0f581530272 0x12fc33f812b0cca 0x6041847f0906 0x189a0c8c2e90c0d))))) (q (q (q (q (w 0x1ed631b861705d2 0x1f2a2f1c5e30bd9 0xd32000c0370002 0x7342c647bf853a) (w 0x1fc42da41cd8be2 0x3442c647f18b16 0x17c406185b681a3 0x1fe611b85b68fef)) (q (w 0x180a154c2a90b69 0x30c2ce42db85b6 0x16fa154c2a90196 0x9ba3fdc5f90186) (w 0xabc39947fd806a 0x11de0e584768e67 0x1aee23884cd0d75 0x13d20e7c2b3039d))) (q (q (w 0xd442db44f58d2e 0xd443cd868086a3 0x14602885b88fff 0xc3a2dcc2f50c1d) (w 0xd941a882e10156 0x173a055c6d50d4e 0x31434147ff8ffe 0x18442d283f10416)) (q (w 0xce419b82e30c1a 0xcdc38646838d4e 0x1a0c11685f09003 0x16340e383511002) (w 0x1b5435385b905ee 0x12b2055c0ab0ffe 0x2ac16c4351830e 0xd7c16c40ab8d02)))) (q (q (q (w 0x1c0c340435f8d4e 0x1a0c1af86808d07 0x1a021afc6a70156 0x2ac1af836705ea) (w 0x3d43c140ab8d4e 0x35e06b836286bf 0x1a9c16c835d0619 0x2ae34086d50156)) (q (w 0x188a340c6b90b99 0x111431b46838e2a 0x2d42b546a78886 0x20c183456b817e) (w 0x76c2de43078156 0x17d2067c0cf0b26 0x1c520edc5bb0186 0x1a3c39d44f989f2))) (q (q (w 0x2ac37b864d0966 0x3ec25281528d73 0x76c30d44a58156 0x1b560de870883b7) (w 0x1c520e8c39303a1 0xe2a213c3a5084e 0x189a1c5c47f097e 0xa7430f4703874a)) (q (w 0x1cee13986868e13 0x17dc2d480b50b79 0xa742e042a98552 0x7260e4845e8fff) (w 0x15d23f6c7ed0c0d 0x1dc3d948018166 0x15c62d085b30ae2 0x1ece2d280c50b19)))))) (q (q (q (q (q (w 0x292267c4cf0a19 0x18b227cc0ab09f2 0x133c35b47038e06 0x36e0ec80da899f) (w 0x1b32401c0bf0e21 0x119225bc0ab096e 0x3242b6480580a6 0x30c2e1456d8b3a)) (q (w 0x2ac37248078c56 0xa8c2b5856c8dcb 0x1c2a2b5c0af06ce 0x28a25ec1e9097a) (w 0x2ac05340a38156 0xb4605582d0814f 0xd5a1adc0ab06b5 0x2ac05243578156))) (q (q (w 0x2a605580a8814b 0xc12184c0ab0611 0x2ac1ac43058156 0xd56055835486b3) (w 0xb5a16ac0ab05a9 0x2ac16942d78156 0xc2e055830a85a7 0xa3a146c0ab0519)) (q (w 0x2ac145428f8156 0xa4605582908517 0x1a6a2b6c0ab0cb9 0x2ac326465d8156) (w 0x1a6e05586e28c9b 0x11c226ac0ab09a9 0x2ac32544718156 0x1236055848c8c97)))) (q (q (q (w 0x1bda2b0c0ab0ac1 0x2ac32d46e38156 0x110605584408cb7 0x1bb237bc0ab0df9) (w 0x2ac39646ed8156 0x1c2e05587368dfb 0x1dca327c0ab0c9d 0x2ac1cb472d8156)) (q (w 0x1c8e0558722872f 0x1d22328c0ab0ca1 0x2ac23647378156 0x25e055809688db) (w 0x143a2abc0ab0aad 0x2ac2e8450f8156 0x101605584048ba3 0x93a1cfc0ab073d))) (q (q (w 0x2ac258424f8156 0x1b2e05586ca8963 0x1f222acc0ab0ab1 0x2ac32047498156) (w 0x1dce05587bc8c83 0x10523bfc0ab0efd 0x2ac3e744158156 0x1a2605586888f7b)) (q (w 0x1cfa3e4c0ab0fa9 0x2ac3ed473f8156 0x9d605582748f9f 0x1f723b3c0ab0ecd) (w 0x2ac33547d58156 0x1f6e05587f28cd7 0x1a9222ec0ab08b9 0x2ac37c46a58156))))) (q (q (q (q (w 0x1f7605587e88df3 0x19523aec0ab0eb9 0x2ac3e946558156 0x1b3605586cc8fa7) (w 0x196a055c0ab0d75 0x13cc16a46bb89fe 0x13c02885b08fd3 0x184422485f0809f)) (q (w 0x1fce114819680a3 0x18341fe8051044e 0x202e04883169013 0x89c406c30d0672) (w 0x8a42d8480f845a 0xe5c280846f0d86 0xabc1f383270406 0x16ec2ce85c50b66))) (q (q (w 0x203c3024327801e 0x28c3748400872f 0x96c39285aa87cf 0x13bc16b82af0f2a) (w 0xf9c23f84810922 0xc9c00782af0eae 0x3640718809101e 0x8a40274327815e)) (q (w 0x3641638397064e 0xb64301432781d2 0x180a1f3c327072f 0x89c19383e705ea) (w 0xf9e01580a6864f 0xa3a200c4450c15 0xc741ac4481806e 0x1f0c05345ab852a)))) (q (q (q (w 0x11426b46e98052 0x42c3bd4725857a 0x53c01f80170016 0x12a405380a502a2) (w 0x1dd23bdc19f090e 0x1dec1244775875e 0xb7a3bdc4d30496 0x7cc12242df85f2)) (q (w 0x4a423180ef037e 0x53c07b80f90246 0x48e26984a902a2 0xba432d867106a9) (w 0x121c2464129889a 0x1b8a3cac0a906ab 0x140c19947c38d1e 0x204609586f68667))) (q (q (w 0x1982409c4910615 0x1b92345c34d0d16 0x13cc3b04815855e 0x2066157830a902f) (w 0x206e2f884530c15 0x173240ec44f0c1d 0x17aa40fc5d508aa 0x113c2f84821831a)) (q (w 0x1c9c27848238c1e 0x96c39086610746 0xb1436444f186d2 0x149c34e83010956) (w 0x63409043018736 0x104c40e412181f6 0xd7402884370be2 0x3ca1e8c3d10fa2))))))) (q (q (q (q (q (q (w 0x5c40b988230592 0x1f441ae805107a2 0x5ce1ba860882e3 0x180c18686050e42) (w 0xd74171880905ea 0x1f440b883c90746 0xc3430241719046 0xb43ab86090d16)) (q (w 0xa4c17186030aea 0x16e40b885c70546 0xd742f8844f1046 0x208a016c60d0fa2) (w 0xb261ec81719012 0x161c340402d805a 0x181427886088793 0xb417186030eae))) (q (q (w 0x1f4441182f50c1a 0xb243e880510db6 0xda437d402d9036 0xd8a164c2af0a92) (w 0xe5a06ac33d01aa 0x5c415783d1805a 0x14436d860482e3 0xda4090417182e2)) (q (w 0x5c60b887d08957 0xa3412f801108ad 0x15041b082930b4e 0xc1402183010632) (w 0x13a427f83e50616 0xe6c293852b0d3a 0xc06139840706d2 0x1822278c2390b8d)))) (q (q (q (w 0x1d5c1d184250602 0xc060b887d11012 0x1814028802d1036 0x149e3e880510db6) (w 0xe5c36d82c90c09 0xa4c20c83ef0c12 0xe5a295c80906c2 0xa4c30486050592)) (q (w 0xfbc19b8809079e 0x206c3e885270a56 0xb420c8051005a 0xda41ef437586ea) (w 0xfbc304839704b6 0x17821e7c38f06fe 0x171c2e782330076 0x101c1da8239046e))) (q (q (w 0xe3c20e81bd0c12 0x5c44048375079e 0x5c6411802d1036 0x169407386690b19) (w 0xc1428084870aea 0x208c40482af04e6 0x1814028833d0632 0xc160b885b70056)) (q (w 0x13bc18580a105ad 0x152427184e50922 0x15ea1bac27304b6 0x15dc15783750eae) (w 0xa4c15185b70056 0x5c4016830506c2 0xc1640d88231012 0xa8c2db802b0ae9))))) (q (q (q (q (w 0x206c016830506ce 0xb41cb87d102e2 0xdd636d87d0860b 0x10f2182c051060a) (w 0x17da1c7c3af044a 0x19cc33a87f10176 0x19b40348070879f 0xe4c0e881df001a)) (q (w 0x1a61ba8050801b 0x1dc1b180dd0b3d 0x294309804f103e 0x1a418280a7069e) (w 0x5c42db802d03a2 0x19ea038c8231036 0xa44149836104e6 0x1c424184e7069a))) (q (q (w 0x1a4182802d04b6 0x208c1c883d10c12 0x1c601682d9005a 0x139c14682730c09) (w 0x13c14980a70906 0x10bc08d81df07ae 0xe4c18286dd0842 0xb640b885b703a2)) (q (w 0x206c411806900e2 0x15aa027c051005a 0x1442f887d1067a 0x1c60b8881b005a) (w 0xb41e6800d079d 0x2bc41181711036 0x1c41b1400d809e 0x13c057800d00e3)))) (q (q (q (w 0x1c43e8400d805a 0x1692027c0af005a 0x1c619e85b70dd6 0x85c27c80830ae1) (w 0x10f41c782a30b6e 0x5c4016807106c2 0xebc3e8804f060a 0x1822038c81b00a2)) (q (w 0x45c1f783970592 0xd8421e84370526 0x202401680710632 0x1441d788230fa2) (w 0xc0441140719036 0x45e028802d1036 0x106c08dc0830bc1 0x1824079825b042a))) (q (q (w 0x9cc08b8757072e 0xb402880710b6e 0x13c006830502e2 0x1a4302881b1046) (w 0xb62388734801b 0x19942f486890b95 0x14633c81ea809f 0x16a2034c2af05ad)) (q (w 0x342fb85e70aa2 0x45e18c835880e3 0x1104016846b0815 0x74605d86de82e3) (w 0xa420efc4f305ad 0x7ae27480a9059e 0x2a210ac3e30dc5 0xa2416b42c9806e)))))) (q (q (q (q (q (w 0x123216bc30b0152 0x14a422043018e1e 0x1114238855e860b 0x66c0c94375874a) (w 0xe3e14e835a8327 0x1c7a1c8c3ef0f19 0x6bc1b843938222 0xdc6274865a835f)) (q (w 0xc2a1e6c4af0b85 0x174c15783cf84e6 0x1ec4204853c87a3 0x140425c805d0e9e) (w 0xabc27d869d09de 0xf7e3e1842c87af 0xf8e17282e709c1 0xa6e14d829709c1))) (q (q (w 0x11b2205c1390725 0x196a20cc4470662 0x107612d841b8fd2 0x7221efc1f907bd) (w 0x924123816702d6 0x5ae19b831282cf 0x1caa210c0b50aa1 0x3437144af84fa)) (q (w 0xc1618283a089c7 0xe862f681c50bbd 0x139630f80830bd5 0xeca27dc58b0bed) (w 0x12320a1c143086a 0x63437b43b38dfe 0x14060b1814c886b 0xf7c21482c507f1)))) (q (q (q (w 0xfe6238855503f2 0x7040fa87bb0149 0x19042438059037e 0x34246856d005a) (w 0x7cc22f44298476 0x149e050878103d2 0x1354295c6c70cbd 0x11bc35485270dda)) (q (w 0x149e11d800d091a 0x70429ec031006a 0x924125842903ea 0x8ec0068471099a) (w 0x6d40f082468853 0x8ec0068109021e 0x157e014866a8a93 0x13ea2b5c0370521))) (q (q (w 0x1fc42c985bd0176 0x15c61b4862489f7 0xf062e083c10b89 0x1a22bbc1630d9d) (w 0x3432d406984b6 0x18e40b186008af7 0x162e3d085bc8b0f 0xd2a32fc70d0c19)) (q (w 0x111c2e2466186aa 0x19b618f87bc8cd3 0x182a339c26b0225 0x112c30746758eae) (w 0x3c3f646798c16 0x157e03a855e8cf7 0x7a418383dd0e0d 0x11fc25f84910d1e))))) (q (q (q (q (w 0xf7618f834b0106 0x17cc2fe87330be9 0x58c2d645f38bf2 0x5f40ec82508bfb) (w 0xc9e193800c8d03 0x1d0a072c0e50d01 0x114c28646818892 0x143619e86d088a7)) (q (w 0xe3a344c80f0019 0x113c23b438f88a2 0x133e22284ce88ef 0x1952345c4470df1) (w 0x11543ae46558896 0x115622a86b88d93 0x922055c44f0155 0x1f6a227c23b001a))) (q (q (w 0x11241ef444b8896 0x112622887dc87bf 0x16c2213c445084d 0x8040d246b98d7a) (w 0x183c2218610834b 0x51603c81448403 0x1af62c084430afd 0x1b3e2f684430bdd)) (q (w 0x181a368c06f0fe9 0x1b2c2f046dd88a2 0xc5c04a80908dbf 0x1e442c94091861a) (w 0xe2c3314095818e 0x71426a40c783f2 0x171410f86828717 0xf3e04183ce8cc7)))) (q (q (q (w 0x1460378051012d 0x292037c04d08b9 0x19a42de409786aa 0x19a640385fe86ab) (w 0x172a341c6b90b85 0x71431b43a18742 0x1d42375c5d90bf6 0x71434046f7837e)) (q (w 0x12de02684b68df3 0x17ba37dc0370b79 0x1a5e34b85a10416 0xb4222ac1f908a9) (w 0x1742df42d184b6 0xa742f546ff8bae 0x1dac09d845e8e1b 0x924123810f085a))) (q (q (w 0x74e0e986f28493 0x10b62db88010b49 0xa3235dc6bb0e29 0x2d42d246f384e6) (w 0x12140f5470f8be2 0x1c7e095873e83d7 0x173a390c0830c09 0x70c2fa47278452)) (q (w 0x1f642e945918b22 0x60c02e838a8e6b 0x183c0ca83ed0b9e 0x3430185f10b6e) (w 0x65638785b68307 0x138c2bd81eb1025 0x18ba0f5c03704e6 0x185c31a861f0e66))))))))) (q (q (q (q (q (q (q (q (w 0x185e0b183c48717 0xd6432282e70655 0x18ac069857e8c6b 0x9e4140839a81a7) (w 0x1cfe1b485e88503 0x195a3a1c2e90c9d 0x13a4148475d8256 0x17c405f85748523)) (q (w 0xabc1eb8306817f 0x4a618f812887af 0x1e3615780830615 0x1ace31385710d65) (w 0x16ee2df87330b75 0x145e32d864f0a2d 0x179c31387490c59 0x11b41dd83de8f23))) (q (q (w 0x58c01647a18e16 0x58c0b8839e8f77 0x1934204834082e3 0x1f0428a43418602) (w 0x102609586650cae 0x123c3e084a506d5 0x56c0b0845f01de 0x56e095858f0812)) (q (w 0xf6c0b0c54707f1 0x7f41ce872d0ea2 0x11bc2588529074a 0xdae0fc8375091a) (w 0x6da0b0c75102c1 0x614340850f0136 0x123425c84d3037e 0x15141e143f983f2)))) (q (q (q (w 0xe74396836b07b6 0x12c4294846b03fa 0xdd4162848d08de 0xe941ef827f03f2) (w 0xf6c135864887b7 0x15641e181c104fe 0x134c258846b0996 0x7e41ba82c5091a)) (q (w 0xa2a1edc3a507be 0xb521ccc4e90732 0xadc231828f000a 0xf9434382ff008a) (w 0x1384133826d0732 0x14a432d84f309d2 0x1a9c37186af0962 0x7e41ba82c5076a))) (q (q (w 0x17b409783a507be 0xda4397428f89da 0xefc14782530506 0x1d441ef84b10a52) (w 0xed435383a502c2 0x5b40b480ef0bda 0x94c14d872284a7 0x1d440b0818d0d86)) (q (w 0x123423783db06d6 0xdd416283b50d4e 0x17b41d283df03f2 0x172411c85c282c3) (w 0x11bc0b081fd07f2 0x17b41da86a7091a 0x28c01386c682c3 0x71c25b4027814e))))) (q (q (q (q (w 0xc8c15386e68147 0x54c07b872a83fb 0xc940fd81ff0d8a 0x13e402884c10cfe) (w 0x1f2c01b847f0906 0x1b32028c0790256 0xebc21e40f7809a 0x10418541fb842e)) (q (w 0x196c27f807d0dda 0x141c08b830c83ff 0xc5c03980a508fa 0x94e14e8418822f) (w 0xa3e158805505ad 0x1bb418081e309a9 0xd8a11dc23b001a 0x8a42f842a78672))) (q (q (w 0x62415683e48563 0x14bc298845709b2 0x4441dc83ad0e56 0x99c00a80090276) (w 0x12a43c98153082a 0x1abc220851b091a 0xda4182827d0dc6 0x6261b885a68277)) (q (w 0x1a02133c33d06c5 0x1cea13ec1f90daa 0x1c641f342ad86d2 0x10e41d186c4858b) (w 0x174427e81f10a52 0xb5609582730e2a 0xb5e18d831d08c1 0x79a17fc3fd0c19)))) (q (q (q (w 0xc760c687830292 0x56a191c12b0ee5 0x14a40c681850316 0x123422083230952) (w 0x6161f6860c82b7 0x11442cc800f0b2d 0x19f421a418b889a 0x111c0c5859a864b)) (q (w 0xdae015856e8317 0x164a015c02b0afd 0x75c0d5418b8316 0x75e226835a8357) (w 0xd6e00682270bc1 0x100430843718256 0x1604222857c8733 0x177422285d8875b))) (q (q (w 0xe5a1dfc00d0452 0x11142e043e785ea 0x1342c643ed8b8a 0xff6113800c87f3) (w 0x100631284470c65 0x3a42cd84430b31 0x15e2204c00d0d26 0x3220cc581088e)) (q (w 0xb7c2cd44458e4e 0x62e0c5800c85bf 0x113632b863f09ed 0x8a42ea84470bb9) (w 0x1b642264451801a 0xdf61be860888c3 0x662241c0f501f6 0x341148227032e)))))) (q (q (q (q (q (w 0x177422185da8333 0x1af4374804d091f 0x3641938409079a 0x12960068229015e) (w 0x128c23483f9036d 0x157a258c029029e 0x9d42cb40b38166 0x596258802902ca)) (q (w 0x1c442e9807302d5 0x3ac2b780af0e0a 0x3642d880e30b3e 0x123a0b5c00d0452) (w 0x1af4204802904ea 0x3640578229079a 0xeb213ac00d01d6 0xc9c1df83ed02ca))) (q (q (w 0x3a406c80eb04ea 0xd9a0b2c0af001a 0x341938251082e 0x9d401b83cc84eb) (w 0xfb213ac7a507aa 0x123a13ac275006e 0xd521d6c00d0452 0x111c2f743bf806e)) (q (w 0x8b400643ed8bce 0x11bc1b981ec882f 0xe720f6c4a90972 0x147429687930d42) (w 0x89c1f6818d03da 0xdc4006860d06d2 0x114407d841706aa 0x123e3f9800c83db)))) (q (q (q (w 0x7b6006822703da 0x111e2d784470b51 0x62c067804d0cb9 0xffc255860c819f) (w 0x33c02481ab07de 0xff41f680b3088e 0x5e420c80f30052 0x7b40aa817f0302)) (q (w 0x6641b8800d01f6 0x105c1aa84510d26 0x2ce05e86068093 0x1e4a067c24d0019) (w 0x123c34f860d06fe 0x1464067800d044e 0x1241df81530946 0x105c3ab840101f6))) (q (q (w 0x1261b884510d26 0xf3407d802900dd 0x102406c83ad0d7a 0x1be00680af064e) (w 0x63430681a907d1 0x54c25084bf03ce 0x1b3c1e680fb0052 0x6641b883ad0d7a)) (q (w 0x14643c940cf83e2 0xdc407d81530946 0x33c40485cf0f1e 0x8a4116869f06fe) (w 0x33e0068227001a 0x33c0bcc7570c11 0x1343bf40cf8402 0x16bc1e6802900ea))))) (q (q (q (q (w 0x34071840901b2 0x50c38e4029875a 0xa8c00680eb06ca 0x1cf2067c049019e) (w 0xeb41b886cf031a 0x50c257801c8287 0x1aa40f1819b003e 0x71c01485af02ca)) (q (w 0x12fc26085390886 0x117405380f908fe 0xf340ac815f009a 0x1af403783ad0d9e) (w 0x3ac1938409094a 0xed41b880af01c6 0x33c0248275044e 0x162200ec00d045a))) (q (q (w 0x1e0c0dc85b3009a 0x54c25184690b9e 0x20241b8800d0452 0x7c3be8444803f) (w 0x6f410081dd0eae 0x8b413a801d04a2 0x12400680cf044e 0x5e407d85ce803b)) (q (w 0x181200fc00d0452 0x20241b486890c52 0x18240a684a10982 0x1240aa8757003e) (w 0x761008371003a 0x6343c9845903cd 0xabc27f8306803f 0xe72014c4bb0986)))) (q (q (q (w 0x3ec1b481530a4a 0x3433d801c8093 0x33e11685b680df 0x50e0068227091d) (w 0x16da01ec03d0039 0x178430285a500a2 0x2bc07185cf061a 0x69c1138251045a)) (q (w 0xed400682290876 0x38e00e806f084a 0x89c2f0807905a9 0x7400686050b4a) (w 0xcf40acc42f029b 0x740718319066e 0x182201ec03d00de 0x173c08283790092))) (q (q (w 0xdc40a3800d0452 0x1261d1878f0c1a 0x14341b2831902b1 0x5040a1804901b2) (w 0x1bc01e81810796 0x7436d800d003a 0x60438e403d80de 0x10b40284049801a)) (q (w 0x173c3bb85b70c0a 0x8b421e8337067a 0x10941da800d0452 0x1bc01e8049003a) (w 0x3400e802306b6 0xcdc219814c8047 0x88c037800f0632 0x51201ec00d003a))))))) (q (q (q (q (q (q (w 0x18142f085a504e6 0x84c0f884370746 0xf4006801d0446 0x8a40cb853a8093) (w 0x124218800d001e 0xf4006801d0426 0x163407b816a8093 0x2bc0a984a7090a)) (q (w 0x122028c00d01d2 0x28a01ec03d061a 0x16341be80b901f6 0xf54151860f0aea) (w 0x45412881d9023e 0x126006817f001e 0xf4024848300a1 0x7403780370046))) (q (q (w 0x105c2db844506e2 0x8e337860c803b 0xf600e86dd0c15 0x4840de83ef08c1) (w 0x13041ce83b70076 0x195c1b4844d0942 0xf9c301403b880e 0x16dc0c686050052)) (q (w 0x89c18c83370bc2 0x5ca014c00d045a 0xfbc21e83a3020e 0x1834014843b0826) (w 0xf400682270fe6 0x12600682270bc2 0xd8c1b080eb0549 0x18340148049001a)))) (q (q (q (w 0x34113803d0fe6 0x3411485cf003a 0xec1de801e8053 0x182c2f0860901f6) (w 0x84c0f8801d06e2 0x464222800d0052 0x8c0a3800d0452 0xe6400e86790332)) (q (w 0x8ac2e3401d803a 0x36006801d003f 0x97c26c87590311 0xc14098849d0936) (w 0x342b0851904e6 0x1b942aa8716803b 0x8e00684710a1e 0xa616382f7072d))) (q (q (w 0x25a01dc2c7072d 0x196a01ec00d006e 0x1f41474049801a 0x120438d828c80a3) (w 0x65c306406f806e 0x6340a583b2812f 0x100a051c00d086a 0x3412540b987b2)) (q (w 0x38e006824481b3 0x103a074c00d06ad 0x3420840eb801a 0x41e006840c81ef) (w 0xf0a08ac00d0789 0x341ac411f801a 0x506006842a8243 0xf1a0a1c00d048d))))) (q (q (q (q (w 0x342b64145801a 0x566006864c829b 0x13520afc00d09bd 0x343234165801a) (w 0x5ce006851282d7 0x14d20bcc3d90a75 0x34238417f801a 0x65e006864a8317)) (q (w 0x15820ccc00d0919 0x34371419b801a 0x6a60068440834f 0x1bb20d5c00d0dcd) (w 0x342b241c7801a 0x776006864e83b3 0x1cda0f1c00d0ca1 0x3423641ed801a))) (q (q (w 0x84e00683448403 0x1eba122c3d907d5 0x34287424787b2 0x93600686ca8497) (w 0x3b213ac00d0c81 0x3420a40ed801a 0xa9600687bc851f 0x1f2216ac00d0aa5)) (q (w 0x343ea4307801a 0xd161ec8568864f 0x1f4a1aac00d0d49 0x342d54357801a) (w 0xd6e006877a86b3 0xb21b0c00d1029 0x34091402d801a 0x13e006804e8247)))) (q (q (q (w 0x10d21b8c00d0841 0x342a84379801a 0x59e00681668733 0xc121d6c00d0839) (w 0x343ca4305801a 0xede006841a8767 0x17ca1dec00d0cd9 0x3436f43bf87b2)) (q (w 0x85600682148787 0xe2a0d2c00d0349 0x34180438b87b2 0xf1600688108603) (w 0x18321e3c00d0cc1 0x3431a41838306 0x92600682488797 0x1c7a063c0c70c19))) (q (q (w 0x3435d43cd801a 0xf9e00687ba87ab 0xf6a1f4c00d0f41 0x340b843db801a) (w 0xd06006834082e3 0x7f21f5c00d0c2d 0xf6428b41fd801a 0x3408b43d9801a)) (q (w 0x7fe00681fe822f 0x4ea1f6c00d0e85 0x340c4413b801a 0x9f6006827c8313) (w 0x56a191c00d0645 0x34192415b801a 0xc963c885f6801b 0x17d42da84bb0bbd)))))) (q (q (q (q (q (w 0xffe1b4862887fb 0xc02200c31f0401 0xda433b44038386 0xba431044098352) (w 0x78c2f4440d8c36 0x454339811e881f 0x17a427b85ca8823 0x10563d683568827)) (q (w 0x181a059c0b30b19 0x173220bc5f101a2 0x150c1fd441989ee 0x106620c85f88837) (w 0x10762f584490bcd 0xf12210c18d02c9 0xd4054442b831a 0x10b6277819a8153))) (q (q (w 0x5440c442f8ebe 0xb5c22b8081014a 0x16c1cf815904c6 0x13fc242842f00aa) (w 0x7bc18b44318092 0x6160d68185012e 0x85c2f08763064d 0x7be0c2874d03e2)) (q (w 0x13ac28f810d008d 0xa0415d82550916 0x146434e852903da 0x6a41b4815904d2) (w 0x182406582010336 0x19d42d285f10c0e 0x7bc1f78407076a 0xbf418c833b066e)))) (q (q (q (w 0xc9a023c185068a 0x7c42f0831500e6 0xebc023843d03f6 0x8e42db4047830a) (w 0x50c3d8809b021b 0x11bc361860f038a 0x9140f884d30972 0x48204dc185008e)) (q (w 0xcdc2d286070196 0x26c28881790632 0x1dd414983af044a 0x26e0c28047048a) (w 0x7c404d83c30b8d 0x6340238245042e 0x6141a285f1030a 0x11c12282170bc2))) (q (q (w 0x85c1234047830a 0x4342e3409b81e2 0x894126870f0197 0xc640d5410d83e2) (w 0x634086843f02f3 0x18142f080b9055e 0xd14301804701e2 0x17fa04dc3af0136)) (q (w 0x64407540b981a6 0xfbc301819b0a9a 0x2e605c83af0872 0x2e4069c227012d) (w 0x8205cc1ad0136 0x10f419f817b075e 0x8605c83af008e 0x2e62f880c30c0d))))) (q (q (q (q (w 0x3242ba40f18b6e 0x4362f887770193 0x5ec08641858546 0x34c010818507a6) (w 0x26c1d781ad087a 0x8410b80968043 0xf32010c1ad0136 0x18142d285e100f2)) (q (w 0x7c415482390b8e 0x1e61108225042e 0x17c42d282a30191 0x88409f807907a6) (w 0x11e02383af044a 0x3141f78777087d 0x19c11685f1032e 0xb8417182f70b1a))) (q (q (w 0xebc0d6860f05b2 0x25a023c021008e 0xb8203cc227068a 0x326068809b80c6) (w 0x1e430385f10fee 0x860d68021008e 0x840d680790d81 0x11e3d985f08043)) (q (w 0x1e625a87830b65 0x150c29181af07f5 0x6fc0e0848908ce 0x34e0ae87c681a3) (w 0x71408384d10285 0x4fe2838120821b 0x5ee0db86150369 0x16dc05bc0b70c0d)))) (q (q (q (w 0x3940ea8250830b 0x30430341918302 0x88c05781910183 0x173c0078021030a) (w 0x16dc07880b30452 0x8605183b2801f 0x179c041822b0b8e 0xcf419d84fb0c36)) (q (w 0x2c42c640a38132 0x25604c80950eee 0x13405e82270145 0xcf427d82290b9e) (w 0x2562c68099012a 0x90418e40a3819e 0xcf405184168163 0x2542db822d008e))) (q (q (w 0x25617b82dc808f 0xd841cb406380c6 0x181403b831906ba 0x1782051c777066e) (w 0x183c301822707ae 0x28c1b382fb05ee 0x17c411485cf0c0a 0xcdc3bb85b7016a)) (q (w 0x6140238319015e 0x28e0e28142808f 0x2ce0cc84d301c5 0x2f634b854f0c01) (w 0xa9a071c3a50811 0xf9c2ef40e181c2 0x77c02441918bd6 0x6be30c863a8357)))))))) (q (q (q (q (q (q (q (w 0x6d62fb83ed0bfd 0x2f605e86970bbd 0x177a060c0c10b6d 0x1a0c1f341b78602) (w 0x6ba0eac5c10b6a 0x6be08380f707e2 0x2920efc2e304f9 0x71a0f7c0310102)) (q (w 0x7ee2c985bd009a 0x3dc07583f50725 0x3de14a812081d7 0x16da10bc72505a5) (w 0x8862c685f10176 0x17aa112c34f0b9d 0x17ec2ec86370df2 0x1bac180422b8c72))) (q (q (w 0x9160c584cd08a6 0xb5a123c2e903ad 0xa6412ac1ef0f02 0x1240ee8159090a) (w 0xb5c132818884d3 0xb94137427d86a6 0xa1c0ee426f85ce 0x3f42314281876e)) (q (w 0x17437a81bb0342 0x96c37e8200850f 0x125c1f180ff052a 0xd4140846308ca) (w 0xb540e3814d00fe 0x79a153c04909d2 0x90c05842bb83e2 0x8e401285c70246)))) (q (q (q (w 0x18a2012c0af015a 0x1b42056c2730e52 0x7940a740b18126 0x29411cc44f03cb) (w 0x66424284d30952 0x11f409f42d38af6 0xa640d1840a827f 0x65c1aa84b3005a)) (q (w 0x6a218ac0c307da 0x22a18ec7930a36 0xcfe034825b0e72 0x7a21a2c2770eb5) (w 0x71a0f4c1e7002e 0x3420d8c24b0362 0xda40fa851b0d3a 0x9d40d4819b005a))) (q (q (w 0x149a1a9c4050e16 0x133425c812f0a92 0x62c0cc8379078e 0x16ca1a9c62f06a6) (w 0x18021aec5df0186 0x79a1b0c5c50186 0x11a423787b1047e 0xebe0c6819b0332)) (q (w 0x45a1bec36d06f9 0xbdc0334117853a 0x102217bc2e105b2 0x4fc1a543c38276) (w 0x9bc0bf413f863e 0x96c0ec82af00a2 0x12427f84f3090a 0xc3419d880a82ff))))) (q (q (q (q (w 0x96c148804884df 0xd2e41085d88523 0xe3c0cf826d0225 0x1334283844f01b2) (w 0xaac17784d68227 0x3a40908279002a 0x19c405286670f3a 0x3a6190848509fe)) (q (w 0x2aa083c393020d 0x9ec100419f8632 0x1242748295051a 0x29401a834884db) (w 0x45409e811284f3 0x20c2ef4115828a 0x95413c413d8bea 0x115c16b4255838e))) (q (q (w 0xa34004826504f3 0x7bc03e83030516 0xa2e1e385e084cb 0x7bc3c0832f04d1) (w 0x952155c049090a 0x12427f84850532 0x7d4084816e84ab 0x28c20284ad03e6)) (q (w 0x1634116817685af 0x8b411482f70c0e 0xeca181c02902ef 0x25a010c0210fde) (w 0x3ec1148227063a 0x4141bd86090702 0x5d408e860b0b8e 0x3cc10d82510302)))) (q (q (q (w 0x37c17c860f0452 0xb84163839700da 0xc7c04184bc80db 0x25c308818d0c0a) (w 0x7c411185e10122 0x1b40be80e501b6 0x181c1cb82f90c1e 0xc0c11482c70b6e)) (q (w 0x2bc11485cf02ee 0x662036c303030a 0x302048c5e70f52 0x5dc04d830300da) (w 0x26e3fd862480db 0x3c2060c35d0bcd 0xd8431640db80da 0x39619c830e81bf))) (q (q (w 0x1b430380c90be1 0x2f605e83268193 0x3342c682110129 0x32403685f10aea) (w 0x3ce0fc8556819b 0x25a082c0af06cd 0x169428686110d36 0x17c430783c9018a)) (q (w 0xb8c2c6806d00ca 0x18c08282e105ea 0x112c329860880cb 0xbd42dc860b039a) (w 0x19415182d905c6 0x334064806d00c6 0x1960b0863a80c7 0x18c03680290441)))))) (q (q (q (q (q (w 0x32605f85b6818b 0x336193823f0841 0x1b403180c501e1 0x88401480da80c7) (w 0x8cc031402980da 0x108404b40298052 0xb8402582110386 0x178411685f10b9e)) (q (w 0xb0a031c2330f36 0x8c1a0876b0532 0xc7c20085050e0e 0x69c347830703f2) (w 0x662036c18b099a 0x71a062c16306b6 0x1da206dc2e30e32 0x1d2c1aa4105806a))) (q (q (w 0x240f1411d83ba 0x641824161800e 0x6340dd4017802e 0x1ec08582a682eb) (w 0x5de26e87b10376 0x5320bec19f02b1 0x7d422741818502 0x67e19d85a8830b)) (q (w 0x7363a98431102d 0x24008827f042d 0x5340ac84f304c6 0x186c02483b7038e) (w 0x100a004c42f07b2 0x6414842118ac6 0xb440e78031014a 0x13bc27386fd0532)))) (q (q (q (w 0x5640ee805b090e 0xeb40cc819b0352 0x118c24b421784b6 0x88e321861a8437) (w 0x115c07781f502cd 0x11dc053805b08c6 0x1fc28884d3090e 0xa7c0af81d700f6)) (q (w 0x5d20afc36b0ade 0x1b242e0416780ba 0x5d62da85c30d06 0x135a0ebc4490c5d) (w 0x9dc1a6822d806a 0x18f414e86fd0e72 0xe2a13bc76504b6 0x9fe0d386af0696))) (q (q (w 0x188c2ee87550bdd 0xa6626e83d08503 0x172c346815f0bb5 0x6020afc6030b9a) (w 0x1741a7802b05d2 0x180c024848502be 0x176c015834e82bf 0x124242815f0e82)) (q (w 0x16dc301819909a6 0x15cc14f81b48057 0x5ea015c6030056 0x17f40a8415f8f6e) (w 0xa14184415182a6 0x8d404b41538402 0xa9e01e85c6836b 0x4740a682ed0459))))) (q (q (q (q (w 0xb41a181550556 0x1cd41ac83a10bda 0x88c09e808300fa 0x12424281ef0ce2) (w 0x9a43c0827c845b 0x12140f785db04d3 0xaac2e742c38092 0xd640a982c30686)) (q (w 0x12424280a50ce2 0x63416b42ab838e 0x179c31585d50587 0x8b438882ab0bee) (w 0x12142718491076a 0x66425c84d30092 0x41a116c103028e 0x1be431641078412))) (q (q (w 0xb8c16242ab8baa 0xb5c0758613058b 0x63405181390842 0x174c21481c50686) (w 0x186c2f285f50c42 0xed41b68103045a 0x134c0248671090a 0x62c2a581990972)) (q (w 0xabc1e74139828e 0x180c0ed822d8182 0x138c24881390052 0xdc14541398132) (w 0x180a145c1390b8e 0x12441458029045a 0x402116c09909c6 0xe241f981f3021a)))) (q (q (q (w 0x148c270876f092a 0x2c232845708b6 0x436358810182ba 0x1b3411c807f00f6) (w 0x18841a1826d007a 0x186c0ed85e50bea 0x4e42e38037045a 0x121433884d30952)) (q (w 0xdb404c80490332 0x171a09cc1b5076a 0x12424281390b06 0x3e04c800e8273) (w 0x4a637782850251 0x7e405987450371 0x4a42fb869108b6 0x1741d980a90062))) (q (q (w 0x66425c80830b9e 0x1214271849100a2 0x264334804909e6 0x51c11a80290c06) (w 0x7ac2e340a986da 0x3c06f80a90167 0xa430180c10106 0x3e30280990272)) (q (w 0x8d404182990f45 0x124424285c70096 0xd5c2718049007a 0xd1a054c5e10106) (w 0x1244279831905c6 0x138c024836506ce 0xa430180bf0546 0x2a600780a9015e))))))) (q (q (q (q (q (q (w 0xc27587d70571 0xf3c38a81ff057a 0x171c11a812984e6 0xd5c1e387cb006a) (w 0x12140f785e10106 0x2a427180490922 0x178404183d48153 0x2fc15183650632)) (q (w 0x181400780a9015e 0x2a6084815e801f 0x2fe025805d0f45 0x17b41d0869b0bdd) (w 0x6d611a85c68273 0x1f7c123826b01d5 0x18840e2861b081a 0x6e611a82a681d7))) (q (q (w 0x3c30541eb8106 0x8b602582da801f 0xdf211cc1eb0bc1 0x12e42e786c106be) (w 0x181411c85e10332 0x66424382c8848f 0xa1404f8664850b 0x12a411a85c702c6)) (q (w 0x3c2f080830332 0x332142c605048e 0x180c02e85e10106 0x714210428b8052) (w 0x17414585e50c42 0xa430182850b9e 0x512123c5f1048e 0x5aa089c29d0226)))) (q (q (q (w 0x8e430241458e02 0x5ec02c821a82d7 0x5b40ff819302ca 0x28c3e7827302d2) (w 0x17b42e583a1080a 0x121c0f784b909a6 0xd409441938332 0x64c04183c706ae)) (q (w 0x13fc0cc848703de 0x3c0b586050092 0xd5a007c24706da 0xac42e68129817e) (w 0x3e00785df0bea 0x178404181030165 0x181400780290c06 0x3c1238096801f))) (q (q (w 0xa541968120801f 0x1c2c20285dc8167 0x9e3c0802682d7 0x6640ee84870589) (w 0xa7c04c802b0327 0xbbc10381068057 0x62c09c83010a96 0x17b42f783f10742)) (q (w 0x86e29b8112820f 0x7d40f9816d02bd 0xc5436381c882bf 0xb4c02d815d02ae) (w 0xba401b8181007a 0x1da405983e28393 0x62c0e380350a0e 0x72211cc14d0302))))) (q (q (q (q (w 0x14f20e4c2e90892 0x10a40a6816902da 0x13340c2821a848f 0x17ac14e824e830b) (w 0x202a10dc5ed0bce 0x1842127c00f0132 0x1784307860708aa 0x4e62f18138850b)) (q (w 0x3c127833b0509 0x3cc316424f8632 0x19a415480c30676 0x26418c824f0182) (w 0x26413740f3801e 0x424005878a849f 0x1ac403f807b0cca 0xdb40dc803705aa))) (q (q (w 0x171c0cc84a9035a 0xaa142c5e10206 0x6fc093816f0072 0x1a04126872d021e) (w 0x18ec0c6842903f2 0xed42f685db0c56 0xae142818b099a 0x179c2e581070809)) (q (w 0x41e14f81928073 0x5ba087c2c30bb9 0x1a043a081a50396 0x402087c10f07e2) (w 0xf4136807f00f6 0x43c01b82d50d62 0x141c2668343020e 0x66c234818b0aaa)))) (q (q (q (w 0xaac0b581990952 0x264137802b0072 0x13341da800f06da 0x43a01cc2850316) (w 0x13340e483ed053e 0x66c234818b0aaa 0xac09c82ab02d6 0x133401c860304de)) (q (w 0x2641da82850316 0x53a015c00f06da 0xdc0b18185093e 0x17b431586370b92) (w 0xa740b840398b8e 0x432080c5e70bd6 0x9b403f807b02c6 0x6e416a834305a6))) (q (q (w 0x664254836d006e 0x312083c18b0a0e 0x41c313810d8df6 0x8d42e380390202) (w 0xe6015836d0132 0x40619582050ea1 0x4042d0855d0625 0x86c1a184050146)) (q (w 0xbf42f385eb0b96 0x4060c58507099a 0x124c363803d02f5 0x7cc02c810908be) (w 0x28c11d878303ea 0x1764375834b080a 0x66c234818b099a 0x180c3808448820f)))))) (q (q (q (q (q (w 0xdb4083844905d2 0x4e60af80a2821f 0x1a443e78405031a 0x404083810f0baa) (w 0x66c26684690c1e 0xdb401580390316 0x6ba015c0f3001e 0x1ac412180f506ee)) (q (w 0x9bc2e380370122 0x152c06180990206 0xa40cc84a90316 0x1a4402e84208073) (w 0x26406086030b9e 0x19a406180390052 0x3c04c802b0182 0x49c0f3402b8be2))) (q (q (w 0x7dc0d883708073 0x2460c584cd00ea 0x171c01b816306b5 0x3ce1c983548187) (w 0x197a053c059014d 0x264007802b04de 0x53408281c68057 0x3d402c880481eb)) (q (w 0x40601b80c481eb 0x2642f587ef0189 0x41e04c880c820b 0x192007c02b001e) (w 0x2062015c6eb038a 0x9e2032c61b043a 0xf1c3b0802f04c6 0x7740ac804909e6)))) (q (q (q (w 0x1961118064805f 0x119c26d832b01ed 0x29207bc20501de 0x264086410f8062) (w 0x7143e78138821b 0x18bc2eb818d080a 0x66c234818b099a 0x49c1d5839c8273)) (q (w 0x53e3788328824f 0x7841ce87c50609 0x119c299854707f6 0x66c34e81f303ea) (w 0x444084831c82b3 0xda4180802d02b2 0x1d43c285a28213 0x4462ef8073027a))) (q (q (w 0x57e14e82650ec9 0x67a0b5c7210bc1 0xc5c0b54171866e 0x5a4293416b80e6) (w 0x5ee214803102da 0x173a0c9c7ad038d 0x12140c9860309ba 0x2aa0c9c1b90092)) (q (w 0x5ac0c940ab85c6 0x36e06d850482d7 0x5940a680430115 0x12427f81528087) (w 0x3c304408b878e 0x64e1398290829b 0xc41d682eb0dc1 0xc2c148809f006a))))) (q (q (q (q (w 0x9cc37e80290c06 0xa4301825b0e2a 0x2e605c816a813f 0x12427f84e9013d) (w 0x5ac0a6860f0236 0x41c05c409f8c0a 0x2e63ab809f813e 0x774083c22303f5)) (q (w 0x139412a411b8b9e 0x140bd414d8e12 0x1754123816b878e 0x12143e58104833f) (w 0xa740a641a58092 0x40c0d7c7a7029b 0x19438481a50b8e 0xb64301804909fe))) (q (q (w 0x4ac33540658172 0x179c111862702c6 0x8d42e387990df6 0x41a0d2c0b90132) (w 0xbe40d285cf029a 0x19405c809f0132 0xbe0178708820f 0xbc086c10d0c4d)) (q (w 0x173c11a85c7020a 0x2402e805b00aa 0x19417181070c06 0x67c31340098172) (w 0x1b32017c5e70c36 0x191428884870f5a 0x8d42e3860705c6 0xb34240406585b2)))) (q (q (q (w 0x121436684e903ba 0x1de408686030092 0x9b419a406580ca 0xb0405081078a06) (w 0x774100824701ea 0x2c439a807f0106 0xb8c17c811a8143 0x24032809905b2)) (q (w 0x1372058c09f0172 0x17942f585cb02be 0x1e343fe83c6821b 0x13cc24285d300a2) (w 0x1392028c04909fe 0x43402884dd0142 0x13a4242818b0a0e 0x77417382e50092))) (q (q (w 0x1940588603005e 0x2605c84250012 0x7e411a87cd07b9 0x1c2414e86390bd6) (w 0x1960b680d880a3 0x48428881030185 0x17942f785eb063e 0x4fc11a87cc8143)) (q (w 0x612058c61f0c72 0x171c0b187cb08fa 0x18141b68407046a 0x181c02880a10162) (w 0x17640fc832680a3 0x28627286390bd6 0x1794058c4010bdd 0x87c0b581c68187)))))))))) (q (q (q (q (q (w 0x173a06cc6230bba 0x14aa081c083064e 0xc040b6816900b2 0x174c1938429048e) (w 0x30c06c81f90206 0x14401781af0142 0x2605c809f0012 0xdb411a80010b8d)) (q (w 0x2430285e1035a 0xa7403686388003 0xbe384870d0106 0x922028c1c100c9) (w 0x115c29080ef01da 0x19603e876b0ee2 0x84a01ac035014d 0x14401a8065017e))) (q (q (w 0x121c235868f03de 0x1444285850909a6 0x17ac2e5831f0242 0x512032c36d0bde) (w 0x13416f406d8106 0x136200806d0096 0x180c036c05d048d 0x173c2008639009a)) (q (w 0xbfc017840700ca 0x27c05c80090c0a 0x4a42ea40098002 0x400485e70c36) (w 0x4c412f856a8003 0x4dc297849908ae 0xd640f7839b015a 0x121427483050982)))) (q (q (q (w 0x9cc27181ff0a0e 0x17a439f818b0092 0xed421281eb0013 0x13cc0348396805f) (w 0x13628282e30092 0xec301805b02fd 0x17bc28282e3009a 0xc7c011404d8bd2)) (q (w 0x134041861103f2 0xbfc3084023805e 0x171c01b80c6805f 0x8c2f0802f046a) (w 0x8e302809f0002 0x97c0ff81ef08ad 0x804139848504fa 0x1c3402481dd0312))) (q (q (w 0x420a802f8bd2 0x9643b040378046 0x119427083e303ae 0xc6c00a800500aa) (w 0x1e341ab83c7060e 0x13fc0178083054a 0xdc301804909e6 0x107a00ac0230002)) (q (w 0x1c8c1ba868106fe 0xb9c13b402f83f2 0x13a4279803b0c06 0x12428382e30582) (w 0x187c0c581dd0402 0x400a861d0e12 0xbfc05840158046 0x8c04f81eb0e1a))))) (q (w 0x563038605002a 0x71a011c04d0bc9 0x57c26e82e3045a 0x17942f585cb083a) (w 0x13a4242818b0a0e 0x378092 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,571996006039389315761942298655),(1,220453289410566),(4,313091682811997454536957624861332443758623),(6,8117553743976475320362),(7,1117019714067316767),(10,554663031141406854889664151583),(11,6576889867),(14,17115798347202427123655513250004615178),(15,1581102),(16,460561451427035100888181194774),(17,5111736738431612097521158250037279),(18,4828538781645542729975934756331812396978151442),(19,963203790937091816129009164298),(20,1761313),(21,5111781310922340059822702851465271),(22,35737886392352),(23,6490987632594705109199165717962784),(26,1288059732145463303),(27,4868332967907320929611667478937631),(28,1414163272303001645),(29,1769687),(30,25840670990362),(33,1825560482300198202852289796071446),(35,9335047883686570516513),(36,428),(39,91282385720947998554710030),(40,11806425149669825126432),(49,1761439),(52,12618090917005437362198),(54,34155364430348514710781983),(55,826971452515142071624120131602),(56,792349332072929274772731658272),(60,767579045237236939775961128998),(66,1824007880823758854),(67,36270136028414079079350296),(69,29319845736424323875594266),(72,2398342472198974070813),(74,123709487784086),(75,12483739762),(77,8486511185786645037089),(79,136352328269855),(81,11806461178467179749408),(82,1288047087694594062),(84,51509653781110971594074648733632790567),(85,76472675635365371458289696),(89,1585335794821341216),(91,123155771564063),(92,1085494516675723295),(94,623979815102064580937245974554),(95,3691241495),(96,8265006138415519318049),(98,4169256920474808737806),(100,105563720646689),(101,376862),(102,34759015656392787813941270),(103,1581086),(104,4126125166683064173642484422395012804478689324),(105,487304290122605574295806762269036482232358),(106,1139534415279677597),(107,1013430876934234265),(109,64984374927203939310100506),(111,9298167925029865488417),(112,1013430327178403985),(113,563013182924054570),(114,123709756252314),(116,4783674560860028456538367714326193956242735110),(117,2305136713789156526455048811058514265880364059068893331488),(119,222104838832168),(120,123158188507169),(121,2454448891441507397899174631841836),(122,15089702394911145582602),(123,58487999416263542282847056395359223837),(128,508942495175147551),(130,72542411658439035206238239),(131,8275530156739506932701269070151694),(132,60150082125198666234369604512054181920),(135,1288047087694594059),(136,9334917294684364857371),(137,68462706006797076615730131380839219232),(138,560846487607681651636061303835176284323872),(139,8080182864371138158606),(140,15503638702),(142,72844274430684240670031904),(143,1657386792527921200),(145,1072075721242671580855396352014),(147,1630371791162007597),(150,1918673076490464280582),(156,4868347812305061599175295669592096),(157,307043890381942346629874270246),(158,8043645209524696244251),(160,1711436585662906428),(161,1441187618913452064),(167,1010270297844469834767580012637),(168,91282754655765151248334862),(169,104575662479396918909943823),(172,60150082125198666234347086514051571752),(173,4612194957624565162015),(176,63228830932999),(178,30790016974870),(179,93695994163116321102151711),(183,33851841631294956146851856),(184,1139532216457232412),(185,396364600662482975),(186,5030631850959625915637973905571870),(187,421997657215530296520917826989413653274646),(188,14831804498),(189,279794096100028196122790060038),(190,76469022639588679740751904),(192,3579064714897765163030),(193,9150548936445861806194),(194,8356649896469834682721456196288544),(197,413),(200,72542633564303475236790304),(201,56630956449806),(202,105563720744993),(203,66528238829624),(204,432),(205,420),(208,1819518574713471015),(211,416),(212,424),(213,47834259308566),(218,1499182),(219,7084387426824400338976),(227,17594266632214),(230,2454456317570696588201617155948575),(231,34759827421229969580310534),(232,10551929459065653248025),(233,1121530462734835865),(234,614090802119094960401670209566),(236,517970588104065111),(237,8265123235304366096417),(238,53332220182560),(239,7708108006273021775885082789634080),(241,63228831383590),(242,91276150149420264703877134),(244,1414163272303001611),(246,63779392733266),(247,1288079523354763275),(254,68725584355413),(256,53332488618016),(262,37478951172067865624117276),(264,2535541388934262096717694361665561),(266,63779392602162),(267,34760417780097321145729055),(272,105563720712225),(274,10552357313124948500494),(277,6490995069910590485377454237941792),(284,37782510923153066684571670),(290,614090802119094909275252056096),(291,34154552746585473159520278),(293,32989308665882),(294,32989308665903),(295,139102919278623),(297,563012082338103325),(307,1139534415279685789),(308,240188478504224950447652397066),(314,35738154827808),(319,594280740135354661853543161968),(320,5801393134317497750423480742182943),(321,199018182058061),(323,51509958133631061579194132508788801546),(326,183623811153934),(327,26391433527334),(328,56630687907854),(333,224307956056145),(336,2434168958625145284384547842457644),(340,1008911880251736097),(342,13356005722548639424603),(344,1499200),(349,1414234190802993194),(362,25840670990358),(377,36271058496239748084465688),(379,123709488021662),(383,16980582514),(384,35738154893344),(389,1558295504352788506),(392,123709756498077),(401,4611951761045328355359),(402,623994323614014674710999457824),(403,517946946456313882),(409,123313975794438577060413468),(415,56826829551951517878063400108383453199),(418,199018181779467),(423,10551929453568162258958),(424,93696215650149293718151206),(425,21925089302209874616149455084812859928672479690758),(426,66527433523256),(427,409860003831472150),(441,6288294709540321106910483858055195),(444,517946396431958042),(454,136189122091238943172161781766),(456,1666466560019849266),(458,1121530463741853912),(460,11806208973589243494429),(463,544988887132012576),(471,34759015656392788417978390),(472,139104597442780),(473,17044175241230),(478,37782510941182860168790047),(479,916145150349553536621353631794),(480,111230473644509812654612510),(481,37480943623100255049170982),(482,32438948847642),(483,409860003831472142),(485,8276094657397199660131296922034205),(493,309521281765190434673444421680),(495,563009333223759931),(497,1837521980254511180),(499,508942495779250208),(500,37783101264017565820608544),(501,13577312604387119996975),(502,544988887064903712),(508,83566574952471),(509,921139219441970303187357696050),(510,777492238212775290627544203311),(511,1630366293939675178),(514,544971292731113504),(519,8486340006663701348390),(520,7464223873909382567510261274902572),(521,886434588225968631786351575087),(524,886434588447329560670866243631),(525,990463861641951598581708652594),(526,8855446063957603205152),(529,9187577554574884929689),(531,4612208498112744611866),(532,2398342472200047820831),(533,517946396431999002),(534,343),(548,62128917250080),(553,11806425149670160719904),(555,213856219643910),(557,216055242899462),(559,213308745809960),(562,224851335921670),(563,224853617901608),(564,3449143),(565,3481969),(567,3547451),(569,216057524879400),(570,3186967),(572,155582103371782),(573,3318043),(578,3514655),(579,3547423),(580,220455571390504),(596,3547439),(598,11437526296992653131814),(604,3547447),(607,3416379),(608,3416427),(610,13208332681418425950255),(612,13208332681419566800943),(615,37783101241484723941138464),(622,10551929453568162258970),(625,3408064),(628,3514703),(632,1302574),(633,3514711),(634,94909974701358819785981999),(637,1008911880251703329),(639,3514715),(640,11142342363015744405542),(642,563003285842886688),(646,1139534414742806685),(652,3449191),(659,10801174264105760897189694540706037766),(671,136901546647641),(685,62128917282904),(691,3210111812980367835146),(693,1504242962169978911),(696,1035951067315855456),(699,13577366650331427512367),(701,3506368),(707,9298239982621621100591),(709,9298167939323516395550),(712,8043645190834743615543),(726,1080966172666880043),(733,916145150349301292709144051742),(753,9150593984536695742522),(777,8043744286519219970071),(810,544997684231667760),(811,11142297321521979711530),(812,11806425149669892284448),(817,104581381537565557178466396),(818,1360119526280519694),(824,3514721),(826,16711999600),(832,11806479192865622130720),(833,9150449851754554531870),(834,1035914781552861214),(835,1630371792168960074),(837,563003285641101341),(840,9150593972441799458873),(842,8486484121853924925523),(844,8486340029205837258813),(846,3449203),(849,8486484158686758821927),(853,1918659564040838266886),(854,9298275992726473170974),(855,3416435),(857,896344759624724147112873033802),(858,13651153631026661179442),(859,1711436585461579836),(860,7084369466306188484638),(863,136343804387383),(865,11585073225236054728730),(870,1288055334098952214),(873,1035933475129811008),(875,16711950551),(877,16980386011),(889,183624549400590),(890,11437373169657520209951),(891,15089945594790259646513),(895,8486322015906839584791),(896,1761369),(897,1135039062525976672),(900,1080983763846643793),(901,562985691509030944),(902,1080966171660525626),(903,105563585519647),(905,96718234826095207838384153),(906,190221686366234),(908,14497275927),(914,28110587807869520008265734),(915,1581110),(918,562985691509047338),(920,30829305680793252013359110),(921,13651108585133172252722),(924,12618090908207934595091),(927,1035930176594927674),(931,17531343052985563827470346),(932,4612194960923368480800),(935,12617969311018801094687),(939,16712081639),(942,11142297323721472737327),(945,1794075),(946,1585329197751697440),(947,508942496047685664),(948,1842004685268148230),(950,1504264404458881038),(955,139103322218524),(956,15503646766),(958,126447528566823),(960,1751930493697449994),(961,11437499272096421175334),(962,139102919041178),(963,139102919057565),(964,8486511180284925698087),(971,146092642294823502133145452550),(973,14429905055),(975,1630362445313171503),(981,18438258805648117498970122),(982,1761303),(984,11437499272096421175318),(986,9150666047630171045977),(988,16624648692778191305195530),(991,12322934004627232448526),(995,7261399777570449922909246547361830),(999,4464621008333423632416),(1008,1139540462795194525),(1009,111829881506892948957519927),(1010,138542827675707),(1011,117651435413527),(1013,10603585551),(1020,1499166),(1023,1080950778497736734),(1025,1288065229636452369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577041,get4 s2577041 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577041 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x179400484250045 0x9a40a94009876a 0xd5c1e385cf03de 0x12427f84850106) (w 0xd4a004c6050012 0x173c36181f502f6 0x14041819908de 0x184a002c3c706ae)) (q (w 0x91c171804b05ba 0x1c242e9861f03ba 0x40048037000a 0x7bc1344001802a) (w 0x121427f85dd0cc6 0xbfc024835701b6 0x162f080830132 0x12424282ff0501))) (q (q (w 0x17840028603077a 0x5404f80010c0a 0x1612780018c0e 0x8d42e387630079) (w 0x10c0e340098002 0x73c14a83ca802b 0x6ac018833f08ca 0x137401a82e70e72)) (q (w 0x85c12d805d069e 0x62c28385e90b96 0x8e02484f3090a 0x12140c6805d02ed) (w 0xde0cd84690092 0xb8416c82f900cd 0x13639686328087 0x119202ac0990085)))) (q (q (q (w 0x1ce402d8769021e 0x96c059823907c6 0xdc2eb85dd042e 0x13cc242818b0a0e) (w 0x8e30180230092 0x27c05c800500aa 0x45413a40558012 0x29202dc18b0a6e)) (q (w 0x121401a817b0ed2 0x7d429340658092 0x3143b3807f0066 0x62c26680510856) (w 0x18bc1c883948067 0x194160810680cf 0x141c224876502f6 0x121401a80910316))) (q (q (w 0xfbc1d840a18092 0x2402140a787c2 0x1e5a056c099013e 0x7a40e081bf0266) (w 0x7e4340872d064e 0x62c26686390852 0x121401a819908de 0x1bdc1f140358092)) (q (w 0x94c059805b002a 0x141c2f785eb0e1a 0x60401b805d0316 0x2b430185cf00ba) (w 0xbf404f840706da 0x1402a80090002 0xb0410882f2802b 0x16e380841c806f))))) (q (q (q (q (w 0xba01ac18d0069 0x284017c18b099a 0xd414e844905c6 0xd62e782fd00b6) (w 0x15400280150046 0x560048001013e 0x12424286cd003d 0x15608587308047)) (q (w 0x6ea011c0bf0045 0x6343d8807b00aa 0x16e114809680ab 0x11a011c0230e4d) (w 0xaec12840478676 0x59c33281550292 0x11a4254846f037a 0x66c0cc8165013a))) (q (q (w 0x2bc04c818d0042 0x180c11485cf00ba 0x1c92010c0230052 0x95c12e874f04f6) (w 0x12427981730ab6 0xfbc10a40238032 0x7c01085e08133 0x8604e81e4803f)) (q (w 0x8a00fc01f00b5 0x1f43b6806f05ca 0x17402483b309d2 0xf8415f82b68047) (w 0xfec10780e907ca 0x68c263854109d6 0x4bc1f087810006 0x6341bc8369026a)))) (q (q (q (w 0x13740cd869d064e 0x1640298049090a 0x38c1e14003838e 0x14c130812c80a7) (w 0x103c1c2818f030e 0x17a407d84130376 0x66c28c84690b96 0x29400c876c80a7)) (q (w 0x25430140198062 0x1a42f2403187f2 0x169202cc42d0bd2 0x20c03a860501ca) (w 0x12c018405b80e6 0x12424281c709ba 0x1312018c5e100b6 0x162c10040698276))) (q (q (w 0x5840e7406f8ffe 0xb6430187bf05ce 0xb8c1a2828307ca 0x634224876506d2) (w 0x13a42d985bf0b82 0x66c34e80490ce2 0x1e7a041c1a70982 0x7c067406980d2)) (q (w 0x1a2c29f8140803f 0x62c2aa83310406 0x12e438c87b0812b 0x8c42e3409d8332) (w 0x2960a381188143 0x16da056c0290c05 0x17c2058c01f013e 0x7c413a40b9803e)))))) (q (q (q (q (q (w 0x30e03185e2817f 0x31605782670329 0x2ae06a833d0155 0x314063c2fb0441) (w 0x17043a485c4819f 0x12c02b802481b3 0x36e23784b9015a 0x7e4193805b0b6d)) (q (w 0x403785bc81cb 0xc7c0ef850480df 0x3a60c58555099a 0x4f4300831f0115) (w 0x7c2fb85b50bea 0x17c23c80888117 0x59412581e900ae 0x17a2076c19908de))) (q (q (w 0xba40ba41038992 0x16f2083c5c30b7a 0x7cc054410d82ea 0xc04016878303ea) (w 0x2a60c681990972 0x116c23981f503d1 0xfd403c80ff092a 0x12e402f8057070e)) (q (w 0x5941aa8197097e 0x63400f84e30332 0x1ad406285c480f3 0x1e435782e30596) (w 0x1ae405684e302ca 0x63400f85b5035a 0x52c09140798b66 0x1cc12583790482)))) (q (q (q (w 0x12c02b8783004a 0x6640b284b908de 0x6ea012c18d015a 0x3ca062c05f01f2) (w 0xc043da815703e6 0x3ce0e283e7080a 0x1ed41f6826b06a9 0x180c1f380f30c4e)) (q (w 0x58c08f40f3838a 0x179c00a85b281ff 0x7c060801f0bbe 0x121c00c80f48183) (w 0x6602484e90332 0x43430182e30139 0x27c2d98683020e 0x16f204ec1ad003e))) (q (q (w 0x44400140838106 0x109400f85f90bee 0x5c42b880a68007 0x20c00180150122) (w 0x6340cd869d003e 0x53c3b240f58182 0x17ec2da83a50032 0x141c2fc85f70c02)) (q (w 0xcca00cc18b0a6e 0x1941f28271057a 0x189c2b886b307be 0xd404887030c5a) (w 0xbf40d384c1035a 0xd60cd869d031a 0x1440598383006d 0x17141e083e90892))))) (q (q (q (q (w 0xd42df85bd0b82 0x14dc28384cd058e 0x6404e84070316 0xd600f80c101ea) (w 0x5402e82470c4d 0xb8c0174037803e 0x17043ff85c50892 0xd430180370b7a)) (q (w 0x7c06080f50032 0x40014019813a 0x6060801f0106 0x304000806f0115) (w 0x332000c01f0032 0x42c143808700fe 0x12e402e81670dea 0xe0c680ad0332))) (q (q (w 0x7e41ed824301d9 0xfdc00185b50b82 0x69c26083f1024e 0xf9415983e10fc6) (w 0x6340cd869d06d2 0x11c0534019815a 0x1f8c0ed801901be 0xda40c6809300d6)) (q (w 0x26c2f082a909f6 0x1a7400f8001015a 0x4e431840018336 0x5a40f986aa805f) (w 0xb418080fd0082 0x66425c87830f62 0xd60c584cd00a2 0x23405e4037868a)))) (q (q (q (w 0x2020c01f00e6 0x11e36d800189e2 0x1d1a032c2070f55 0x6dc13a81bf02d2) (w 0x38c343801b00ca 0x17ac02880470bde 0x7c2f4873f0bbe 0x69c260818b099a)) (q (w 0x1961b4862e8037 0x1ab2018c0310b6d 0x1f9a037c01f013e 0x16fc01782470dae) (w 0x1960d6806506d2 0xc5a041c0310001 0x6c02380830082 0xeec05f843e8037))) (q (q (w 0x4c38a828d0632 0xad41f7801d002e 0x13a41f283e1057e 0x66c34e804909fe) (w 0xe9c1d483a307fe 0x69c26082730736 0xa3415e829a803b 0x5c00987150616)) (q (w 0x740c3874708ce 0xffc139839b0752 0x130402484ff09d2 0x179439f85e9034e) (w 0x13342f580510036 0x4e00f85df0316 0x179400982ad0bdd 0x69c26085e90bd6))))))) (q (q (q (q (q (q (w 0x1b42dd40138036 0x66c34e818d0c06 0xfec0e28036802f 0x69c26084890a86) (w 0xf940c584cd00a2 0x6340cd869d06d2 0x183a00ec1f503e6 0xde0c584cd0146)) (q (w 0x760d6802f003a 0x6f42c8837f0845 0xd1412d803506de 0xfbc36b86030e66) (w 0x14641b483e507c2 0x69c260819b0d3a 0x1a540bc402f831a 0x165430182fb01ae))) (q (q (w 0x2a430e81c30dae 0x17c4212801d005e 0x7c000801b0026 0x17d200ec60b0106) (w 0x17e430085fb055a 0xf8436b806e805f 0x66c34e8065002e 0x6c017818d0002)) (q (w 0x7400f81a70982 0x19a00bc4f10026 0x5c13f822b05ea 0x6c009818d003a) (w 0x62c26681ad003e 0x4e000819b0d3a 0x7c2ef818d077d 0x1ccc0d9840e802f)))) (q (q (q (w 0x17a42f2805904b6 0x27c27885ba8037 0x66c34e80ad003e 0x13c4067401d831a) (w 0x1b6c00d801d005f 0x40cd869d003e 0x1842000c013015a 0x6605a80bb0032)) (q (w 0x9c407e83830e49 0x78c1b783270d6e 0x1a141a281f90d0e 0xda41f280190b8a) (w 0x130428c818b0aaa 0x1a740c680ad034e 0x17c4304860b0336 0x4c00085e109e2))) (q (q (w 0x63c20d4001803e 0x4d40b0812d0912 0x114c0df81510a02 0x64407d8381070a) (w 0x1cfc20985df0bd6 0x13340d6801f0bd2 0x14640cc84a90316 0x4e000819b0d3a)) (q (w 0x10643ae83b90f3d 0x6b42fc85fb0da6 0x1d7411e87828033 0x6e0c6824d01f6) (w 0xe8c04287e10d45 0x140420880ef01f2 0x1a640b183e700a2 0x7d400d862f0272))))) (q (q (q (q (w 0x10ac12681f103e6 0x4c0c680190256 0x14dc26681ad003e 0x66425c84a90316) (w 0x69c260819b0a32 0x177a009c4250002 0x664254801f0032 0x69c260819b0a32)) (q (w 0x6740f640198002 0x1404167812d07ca 0x13141c2805f00ae 0x104c2f5805301f6) (w 0x12a40d685e90e7e 0x66c34e85190332 0x1bfa00ec0190002 0x6c1d7807301b6))) (q (q (w 0x2b400e812b0856 0x12e425481ad0026 0x4e00c80010332 0x1314343828902a1) (w 0x1cfc2f585ef01f6 0x14640cc84a90bd2 0x40d384c10336 0x13200ec0130032)) (q (w 0xd60c6812b0036 0x400c8013003a 0x60cc84a90972 0x137403f800700a9) (w 0x4e0b3805d069e 0x661b686bf0151 0x178400c81ad0085 0x16da00cc0010172)))) (q (q (q (w 0x121c00c86030026 0x17841b681990972 0x170a009c4f10002 0x66305800f00f2) (w 0x76009801f01e1 0x7c00e80cf0031 0x13c4009800106da 0xdb400f80188083)) (q (w 0x6600e80130002 0x1adc18c80c706c5 0x64305861103f2 0x7c2f0801d0172) (w 0x155400980af0082 0x32009c4f10316 0xff430085a30676 0x56c095842b00ea))) (q (q (w 0x177c2fd85b5031a 0x4c0cc846f003e 0x7c00781d4801b 0x6600f8004801f) (w 0x58c00c81850b79 0x101c006818b06da 0x6b40008013001e 0x142e0401d8182)) (q (w 0x16006801f003a 0x3fc0df82090541 0xe9432c87670aee 0x13341b685eb0bde) (w 0x101c006818b0a6e 0xc940d68001001e 0x7600f8013000a 0x36401983230c71)))))) (q (q (q (q (q (w 0x1400e8041831a 0x99a002c00d0026 0x16142ce82fb01ba 0x1d9c38981f70066) (w 0x1ee200ec18b099a 0x1fc03d81f303ea 0x1704215824d06e6 0x17840c6801d0b5a)) (q (w 0x6b4000800f0972 0x664254800d000a 0x4142d940058026 0x14020800d0026) (w 0x1a42002c013001a 0x58c32c87cf0226 0x62c29b84cd06da 0x360d6824503ea))) (q (q (w 0x3431b806301e5 0x26421c400d86da 0x441d18457008a 0x199422f841101f2) (w 0x58c02886590a02 0x12a40c58537099a 0x7c4215812b0332 0x63412681f503e6)) (q (w 0xdb405c860b0f9e 0x3e2f080130002 0xc9400684070225 0x1429b800106da) (w 0x9340fa818b0c72 0x634095872d0b0e 0x178400780b9003e 0xbec06b40018026)))) (q (q (q (w 0x4015859b0672 0x3bc07c80850c46 0x14432c87130a02 0x1cb40f981f50c72) (w 0x4ac215824d09ea 0x17840c6800f0172 0x13340d6801f000a 0x66423784a90316)) (q (w 0x15c1c640018026 0xebc28081f303ea 0x4ac215824d0022 0x63406284a90cca) (w 0x58c05681990972 0x8406d85c0800b 0x9341d780730482 0x63400285ad0856))) (q (q (w 0x66425480b90bc2 0xd9a000c0010026 0x6b404b400585f6 0x32a000c001001b) (w 0x182007c01f013e 0x117c08e847505d2 0xdc20281f502aa 0x12b4005801f013e)) (q (w 0x6340b281990972 0xe642d2400b8002 0x3ec1a840118156 0x5f2009c5e9041a) (w 0x1e24031860305d2 0x10940d680130f06 0x12e40e283010162 0x10140ae81570332))))) (q (q (q (q (w 0x4e04980b9001e 0x762f380c30239 0xb84301878701d5 0x5240778379010a) (w 0x1ec43c1804b01f2 0x4c1b6801d03e6 0x15ec33880b1076a 0x12e40c5854b003e)) (q (w 0x5740ab81550332 0x4180800f080a 0x1682009c0b9038a 0xfc005401d81ee) (w 0x740f987b10856 0x47417882ed05de 0x714180801300e2 0x133400f857b0ce2))) (q (q (w 0x40cc84b90316 0x10140ae815702aa 0x183c00680b9001e 0x9439f81028017) (w 0x9404b4013815a 0x6b40e285e1003b 0x3c00580b10172 0x442f0400b8c1e)) (q (w 0x62c26681c50162 0x2e30780b90016 0x17840d6801d001d 0x2e40e280b10016) (w 0x55c32b400b8c1e 0x1140444011824a 0x130408480a8803b 0x642db4021834e)))) (q (q (q (w 0x9601c80d08033 0x9200cc0190171 0x664237836902b2 0x6340d384c10a32) (w 0x960e0819b0d3a 0x1a200cc4f10031 0x17e4369812b01f6 0x66c0d384c10a32)) (q (w 0x12e43be87828057 0xce2f080190332 0x66425c84a90035 0x2143c2861c8037) (w 0x3bc332828f000e 0x1cc0fa823d0d32 0x6c09583c5049a 0xac01981bf0382))) (q (q (w 0x12a4212801f031a 0xbfc00c85e10332 0x41da86750016 0x13c401840078016) (w 0x6c3044007800e 0x7c2f085f1000e 0xed433a800b05fe 0x13c2003c00b0002)) (q (w 0x1bd42db80b90026 0x66c28c81990972 0x17840c68007015a 0x13c4012809a8027) (w 0x4c2f8823f049a 0xed400f85e1031a 0x2c20384250002 0x7c0174019800e)))))))) (q (q (q (q (q (q (w 0x6e00580070032 0x6ec00d814b009d 0xc9c0f3807301b6 0x6340098243047e) (w 0x11bc34e80170bc2 0x6640cd84a90972 0x7c0678029035a 0x1c00c86db0016)) (q (w 0x2c33a800b05fe 0xda003c001076a 0x7c2f085f10fca 0xd42f8400b800e) (w 0x133434080208027 0x9431940178316 0x25400e83e48033 0x16f42df836901d2))) (q (q (w 0x117c0b7847b004e 0xc9c0f4813301de 0x640fc870b0e5a 0x5c0de81bf0382) (w 0x11bc24383b50be2 0x1a740c684070332 0x7c2f084f10336 0x5e00580070002)) (q (w 0x50c016820701a5 0x66c28c818b099a 0x6fc0e087c68033 0x17bc07d80110032) (w 0x7c2ef873f0bd2 0x6642548001076a 0x4c003819b0a32 0x12e40058407002e)))) (q (q (q (w 0x1c00f81990952 0x68423d80888017 0xc07681e3064e 0xacc1a2825b03f2) (w 0xf942f883f107ee 0x24c035812707c2 0xaa427d83690e66 0x7c27880df0136)) (q (w 0x66c34e800b015a 0x63400381a70982 0x12e42f080130bc2 0x1c00f81990952) (w 0xc07286108007 0x13c42f080b9000e 0x7c00985e08007 0x1c0cc84b90952))) (q (q (w 0x292001c00d0006 0x19d4001800f035a 0x60008003076a 0x17342d880150ba9) (w 0xac4001c001003e 0x2e00485b6800f 0xe0038003003e 0x25c00f80090be1)) (q (w 0x173a001c5b70006 0xc11b80078002 0x260da80068007 0x182c006c1010b6d) (w 0x3e004801f0be2 0x76432a82ff0c1d 0x35428682e30526 0x18143b381f70b4a))))) (q (q (q (q (w 0x1d2430186110db6 0x182c304879b02c6 0x1c00785f10bc2 0xe001801f0012) (w 0x182c3bc82370019 0x7c00185cf0be2 0xa4c1f540038002 0xc6421340078746)) (q (w 0xd8c1f786110c0a 0xbec0e980cf01c2 0x884064809f00b6 0x7c07885b7032a) (w 0x400185cf015e 0x173c11b860b0bc2 0x3c400540038002 0x7c2f880010b9e))) (q (q (w 0x2600085cf046e 0x163415180e70009 0x121c40181d10aea 0x16c36b81990c06) (w 0x178400f85f1013e 0x173c3fc80090006 0xe04780018002 0x2002c2190001)) (q (w 0x2840004009845e 0x3611980008017 0x2007c2270001 0xc4400040118306) (w 0x4e17481cc8003 0x12424282250c05 0x5e14b8566802b 0x45a00cc20b099d)))) (q (q (q (w 0xc5c0018607016e 0x16dc056803c8037 0xeca00ec31700e6 0x1cc2db801d00ba) (w 0x1c3c00c401d862e 0x742e782290be2 0x1fac00d86db0c22 0xc3418c85b70c16)) (q (w 0x2c18b80030b4a 0x183c171839e8033 0x2b430180430076 0xa742db81ad0046) (w 0x7e00485ce8037 0x181430586070036 0x10f200dc7eb0032 0x142f88365000e))) (q (q (w 0x162d2800f0eee 0x1bcc0fe80170ad5 0x2bc002861104e6 0x11ac03b807d0102) (w 0x6a41d9801509d2 0xbdc301805d0092 0x18142db860b035a 0x643f5801b003e)) (q (w 0xb52002c00d0016 0x2b430180078f5a 0xc05b803c802b 0x42001c31700e6) (w 0x3c2f880f10026 0x181c00287570c1e 0xc3028015058e 0x64c30440058b6e)))))) (q (q (w 0x5400180050c0a 0xe00585b70fd6 0x180c05680070b6d 0xf4114870e800b) (w 0x7400080730b9e 0x1fac00185b7062e 0x182400480a48003 0x430282730522)) (w 0x3400587eb000a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h61 h67 h85 h95 h97 h101 h103 h105
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u39 := (R (R u97 Z4080 97) u103 103)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u117 := (R (R (R (R (R Z2752 u85 85) u101 101) u113 113) u119 119) u125 125)
  have u53 := (R (R u97 Z4094 97) u117 117)
  have u55 := (R u63 (R u53 (R u39 Z2820 39) 53) 63)
  have good : Claims4 f s2577041 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1509,Z3004,Z4078⟩,⟨Z633,(R u34 Z1917 34),Z3463,Z633⟩,⟨(R Z941 u17 17),Z2283,Z3741,(R Z941 u17 17)⟩,⟨Z1228,Z2652,Z3917,Z1228⟩⟩,⟨⟨Z287,Z1541,(R (R Z3122 u123 123) u128 128),Z4131⟩,⟨Z735,Z2028,Z3538,Z735⟩,⟨Z1021,Z2333,Z3799,Z1021⟩,⟨(R u18 Z1303 18),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3945,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z421 1),Z1620,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u1 Z421 1)⟩,⟨Z786,(R u34 Z2128 34),Z3594,Z786⟩,⟨(R u82 Z1115 82),(R u63 Z2385 63),Z3842,(R u82 Z1115 82)⟩,⟨Z1399,(R Z2880 u55 55),Z3977,Z1399⟩⟩,⟨⟨Z534,Z1766,Z3324,Z534⟩,⟨Z818,(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),Z3641,Z818⟩,⟨Z1189,(R (R Z2482 u111 111) u128 128),Z3883,Z1189⟩,⟨Z1452,(R (R Z2934 u59 59) u61 61),(R u97 Z4052 97),Z1452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1515,Z3087,(R u97 Z4092 97)⟩,⟨Z640,(R u39 Z1971 39),Z3488,Z640⟩,⟨(R u18 Z971 18),(R Z2300 u61 61),Z3759,(R u18 Z971 18)⟩,⟨Z1245,(R Z2670 u50 50),Z3924,Z1245⟩⟩,⟨⟨Z308,(R u127 (R u95 Z1586 95) 127),(R Z3199 u61 61),Z4138⟩,⟨(R Z750 u31 31),Z2067,Z3543,(R Z750 u31 31)⟩,⟨Z1037,Z2341,Z3806,Z1037⟩,⟨(R u82 Z1332 82),(R u53 Z2757 53),Z3952,(R u82 Z1332 82)⟩⟩,⟨⟨Z497,(R Z1630 u31 31),(R u63 Z3268 63),Z497⟩,⟨Z791,Z2172,Z3602,Z791⟩,⟨Z1130,(R u63 (R u39 Z2396 39) 63),Z3854,Z1130⟩,⟨Z1407,Z2897,Z4032,Z1407⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u34 Z1810 34),Z3333,(R (R Z564 u67 67) u73 73)⟩,⟨Z822,Z2229,Z3686,Z822⟩,⟨Z1197,(R u53 Z2499 53),Z3895,Z1197⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R (R Z2960 u113 113) u123 123) u125 125),Z4059,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1529,(R Z3096 u59 59),(R u97 Z4102 97)⟩,⟨(R (R Z665 u69 69) u73 73),(R (R u39 Z1984 39) u55 55),Z3496,(R (R Z665 u69 69) u73 73)⟩,⟨(R u18 Z983 18),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3764,(R u18 Z983 18)⟩,⟨(R Z1259 u17 17),Z2682,Z3930,(R Z1259 u17 17)⟩⟩,⟨⟨(R u39 Z315 39),(R u127 (R u95 Z1594 95) 127),Z3221,Z4156⟩,⟨Z778,Z2077,Z3574,Z778⟩,⟨(R Z1044 u17 17),Z2345,Z3813,(R Z1044 u17 17)⟩,⟨Z1344,(R (R (R Z2802 u102 102) u114 114) u117 117),Z3964,Z1344⟩⟩,⟨⟨Z522,(R Z1658 u128 128),(R u63 Z3272 63),Z522⟩,⟨Z796,(R Z2191 u59 59),Z3616,Z796⟩,⟨(R (R Z1154 u31 31) u55 55),(R u63 (R u39 Z2402 39) 63),Z3866,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1429,(R (R Z2907 u119 119) u128 128),Z4039,Z1429⟩⟩,⟨⟨Z616,(R u53 (R u39 Z1855 39) 53),Z3341,Z616⟩,⟨(R u82 Z910 82),Z2242,Z3721,(R u82 Z910 82)⟩,⟨Z1212,(R (R Z2616 u55 55) u59 59),Z3902,Z1212⟩,⟨Z1500,Z2966,(R u97 Z4066 97),Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1536,(R (R Z3118 u123 123) u128 128),Z4123⟩,⟨Z724,(R u39 Z2016 39),Z3517,Z724⟩,⟨(R u82 Z1000 82),Z2329,Z3787,(R u82 Z1000 82)⟩,⟨(R (R Z1287 u73 73) u81 81),(R u53 Z2719 53),Z3938,(R (R Z1287 u73 73) u81 81)⟩⟩,⟨⟨Z353,(R u127 (R u95 Z1599 95) 127),(R (R Z3225 u125 125) u128 128),Z4164⟩,⟨Z782,(R Z2088 u33 33),Z3579,Z782⟩,⟨(R u18 Z1087 18),Z2359,Z3829,(R u18 Z1087 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2872,Z3970,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z529,Z1754,Z3318,Z529⟩,⟨Z813,(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z3633,Z813⟩,⟨Z1185,Z2459,Z3875,Z1185⟩,⟨Z1437,Z2912,Z4046,Z1437⟩⟩,⟨⟨Z628,(R u34 Z1906 34),Z3446,Z628⟩,⟨Z934,Z2259,Z3735,Z934⟩,⟨Z1223,(R (R (R Z2643 u99 99) u113 113) u119 119),Z3909,Z1223⟩,⟨Z1504,(R Z2989 u50 50),Z4073,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1510,(R (R Z3015 u106 106) u114 114),(R u97 Z4082 97)⟩,⟨Z634,(R u34 Z1922 34),Z3464,Z634⟩,⟨Z961,Z2285,Z3749,Z961⟩,⟨Z1235,Z2653,Z3918,Z1235⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z1542,(R Z3123 u128 128),Z4132⟩,⟨(R Z747 u31 31),Z2057,Z3539,(R Z747 u31 31)⟩,⟨Z1025,Z2335,Z3800,Z1025⟩,⟨(R u18 Z1306 18),Z2753,Z3946,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z423 1),Z1623,(R u63 Z3265 63),(R u1 Z423 1)⟩,⟨Z787,(R u34 Z2131 34),Z3595,Z787⟩,⟨(R u82 Z1120 82),(R u63 (R u39 Z2390 39) 63),Z3847,(R u82 Z1120 82)⟩,⟨Z1400,(R Z2881 u55 55),Z3979,Z1400⟩⟩,⟨⟨Z545,(R u34 Z1800 34),Z3325,Z545⟩,⟨Z819,Z2223,Z3682,Z819⟩,⟨Z1191,(R (R Z2484 u111 111) u128 128),Z3884,Z1191⟩,⟨Z1453,(R (R Z2935 u59 59) u61 61),Z4054,Z1453⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1516,Z3091,(R u97 Z4096 97)⟩,⟨Z643,(R (R u39 Z1979 39) u55 55),Z3489,Z643⟩,⟨(R u18 Z972 18),(R Z2302 u61 61),Z3761,(R u18 Z972 18)⟩,⟨Z1247,(R Z2671 u50 50),Z3925,Z1247⟩⟩,⟨⟨(R u39 Z309 39),(R u127 (R u95 Z1588 95) 127),(R Z3200 u61 61),Z4139⟩,⟨Z751,Z2070,Z3546,Z751⟩,⟨(R u53 Z1038 53),Z2342,Z3808,(R u53 Z1038 53)⟩,⟨Z1337,(R u53 Z2762 53),Z3955,Z1337⟩⟩,⟨⟨Z512,(R Z1631 u31 31),(R u63 Z3269 63),Z512⟩,⟨Z793,Z2174,Z3613,Z793⟩,⟨Z1141,(R u63 Z2398 63),Z3858,Z1141⟩,⟨Z1412,Z2898,Z4034,Z1412⟩⟩,⟨⟨Z565,(R u34 Z1811 34),Z3335,Z565⟩,⟨Z823,Z2231,Z3703,Z823⟩,⟨Z1199,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3896,Z1199⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R (R Z2961 u105 105) u123 123) u125 125),Z4061,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1530,Z3111,Z4114⟩,⟨Z671,Z2011,Z3498,Z671⟩,⟨(R u18 Z985 18),(R (R (R Z2326 u101 101) u111 111) u125 125),Z3765,(R u18 Z985 18)⟩,⟨(R Z1260 u17 17),Z2691,Z3931,(R Z1260 u17 17)⟩⟩,⟨⟨Z317,(R u127 (R u95 Z1595 95) 127),Z3222,Z4157⟩,⟨Z779,Z2080,Z3575,Z779⟩,⟨(R u18 Z1077 18),Z2351,Z3817,(R u18 Z1077 18)⟩,⟨Z1355,(R (R (R Z2804 u102 102) u114 114) u117 117),Z3965,Z1355⟩⟩,⟨⟨Z524,(R u34 Z1719 34),(R u63 Z3273 63),Z524⟩,⟨Z797,(R Z2193 u59 59),Z3619,Z797⟩,⟨(R (R Z1155 u31 31) u55 55),Z2446,Z3868,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1430,(R (R Z2909 u119 119) u128 128),Z4040,Z1430⟩⟩,⟨⟨Z618,(R u53 (R u39 Z1866 39) 53),Z3363,Z618⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2247,Z3722,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1215,(R (R Z2620 u55 55) u59 59),Z3903,Z1215⟩,⟨Z1501,Z2968,Z4068,Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1538,(R (R Z3119 u123 123) u128 128),Z4124⟩,⟨Z725,(R u39 Z2017 39),Z3521,Z725⟩,⟨(R u82 Z1007 82),Z2330,Z3789,(R u82 Z1007 82)⟩,⟨(R u18 Z1293 18),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3939,(R u18 Z1293 18)⟩⟩,⟨⟨Z394,Z1606,(R (R Z3226 u125 125) u128 128),Z4167⟩,⟨Z783,(R u34 Z2119 34),Z3582,Z783⟩,⟨(R u18 Z1089 18),Z2365,Z3830,(R u18 Z1089 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2875,Z3971,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z530,(R u39 Z1763 39),Z3319,Z530⟩,⟨Z815,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3635,Z815⟩,⟨Z1186,Z2460,Z3880,Z1186⟩,⟨Z1438,Z2921,Z4048,Z1438⟩⟩,⟨⟨Z630,(R u34 Z1910 34),Z3447,Z630⟩,⟨Z935,Z2268,Z3737,Z935⟩,⟨Z1224,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3912,Z1224⟩,⟨Z1506,(R Z2991 u50 50),Z4075,Z1506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1512,(R (R Z3017 u106 106) u114 114),(R u97 Z4084 97)⟩,⟨Z637,(R u39 Z1962 39),Z3465,Z637⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2297 u61 61),Z3756,(R (R Z964 u67 67) u81 81)⟩,⟨Z1236,Z2654,Z3919,Z1236⟩⟩,⟨⟨Z300,Z1546,Z3177,Z4135⟩,⟨(R Z748 u31 31),(R (R (R Z2060 u100 100) u102 102) u103 103),Z3540,(R Z748 u31 31)⟩,⟨(R u53 Z1027 53),Z2338,Z3803,(R u53 Z1027 53)⟩,⟨(R u82 Z1323 82),(R u53 Z2755 53),(R u97 Z3948 97),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1628 u31 31),(R u63 Z3266 63),(R u1 Z424 1)⟩,⟨Z789,(R u34 Z2134 34),Z3596,Z789⟩,⟨(R Z1126 u85 85),(R u63 Z2392 63),Z3848,(R Z1126 u85 85)⟩,⟨Z1401,(R Z2883 u55 55),Z3980,Z1401⟩⟩,⟨⟨Z557,(R u34 Z1801 34),Z3327,Z557⟩,⟨Z820,Z2224,Z3683,Z820⟩,⟨Z1192,(R (R Z2485 u111 111) u128 128),Z3885,Z1192⟩,⟨Z1455,(R (R Z2938 u59 59) u61 61),Z4055,Z1455⟩⟩⟩,⟨⟨⟨Z184,Z1525,(R Z3093 u59 59),(R u97 Z4098 97)⟩,⟨Z648,(R (R u39 Z1982 39) u55 55),Z3493,Z648⟩,⟨(R u18 Z974 18),(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z3762,(R u18 Z974 18)⟩,⟨Z1248,(R Z2673 u50 50),(R u97 Z3927 97),Z1248⟩⟩,⟨⟨(R u39 Z310 39),(R u127 (R u95 Z1589 95) 127),(R Z3201 u61 61),Z4140⟩,⟨(R Z772 u111 111),Z2074,Z3553,(R Z772 u111 111)⟩,⟨(R u53 Z1039 53),Z2343,Z3809,(R u53 Z1039 53)⟩,⟨Z1341,(R Z2779 u50 50),Z3959,Z1341⟩⟩,⟨⟨Z518,(R u95 Z1634 95),(R u63 Z3270 63),Z518⟩,⟨Z794,Z2179,Z3614,Z794⟩,⟨(R (R Z1151 u31 31) u55 55),(R u63 (R u39 Z2399 39) 63),Z3860,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1413,Z2901,Z4035,Z1413⟩⟩,⟨⟨Z601,(R u34 Z1813 34),Z3337,Z601⟩,⟨(R u18 Z890 18),Z2235,Z3706,(R u18 Z890 18)⟩,⟨Z1200,Z2594,Z3897,Z1200⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),Z4063,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1533,Z3112,Z4115⟩,⟨Z707,(R u39 Z2013 39),Z3500,Z707⟩,⟨(R u82 Z997 82),(R (R (R Z2327 u101 101) u105 105) u125 125),Z3773,(R u82 Z997 82)⟩,⟨Z1274,(R (R Z2696 u100 100) u114 114),Z3934,Z1274⟩⟩,⟨⟨(R u39 Z318 39),(R u127 (R u95 Z1597 95) 127),Z3223,Z4162⟩,⟨Z780,Z2083,Z3577,Z780⟩,⟨(R u18 Z1081 18),Z2354,Z3823,(R u18 Z1081 18)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2859,Z3966,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z525,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3274 63),Z525⟩,⟨Z807,(R Z2195 u59 59),Z3620,Z807⟩,⟨Z1182,Z2456,Z3873,Z1182⟩,⟨Z1432,(R (R Z2910 u119 119) u128 128),Z4041,Z1432⟩⟩,⟨⟨Z621,(R u39 Z1867 39),Z3422,Z621⟩,⟨Z917,Z2255,Z3726,Z917⟩,⟨Z1216,(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),(R u97 Z3905 97),Z1216⟩,⟨Z1502,Z2969,Z4069,Z1502⟩⟩⟩,⟨⟨⟨Z218,Z1539,(R (R Z3120 u123 123) u128 128),Z4127⟩,⟨Z726,(R u39 Z2019 39),Z3524,Z726⟩,⟨(R u82 Z1009 82),Z2331,Z3792,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3940,(R u18 Z1297 18)⟩⟩,⟨⟨Z397,Z1617,(R (R Z3227 u125 125) u128 128),Z397⟩,⟨Z784,(R u34 Z2122 34),Z3589,Z784⟩,⟨(R u18 Z1094 18),Z2371,Z3835,(R u18 Z1094 18)⟩,⟨Z1394,Z2877,Z3972,Z1394⟩⟩,⟨⟨Z531,(R u39 Z1764 39),Z3321,Z531⟩,⟨Z816,(R (R (R Z2220 u99 99) u105 105) u123 123),Z3637,Z816⟩,⟨Z1187,Z2472,Z3881,Z1187⟩,⟨Z1439,Z2922,Z4049,Z1439⟩⟩,⟨⟨Z631,(R u34 Z1911 34),Z3460,Z631⟩,⟨Z937,Z2276,Z3738,Z937⟩,⟨Z1225,(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),Z3914,Z1225⟩,⟨Z1507,Z2992,Z4076,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1513,Z3071,(R u97 Z4086 97)⟩,⟨Z638,(R u39 Z1965 39),Z3467,Z638⟩,⟨(R (R Z969 u67 67) u81 81),(R Z2299 u61 61),Z3758,(R (R Z969 u67 67) u81 81)⟩,⟨Z1239,Z2665,Z3923,Z1239⟩⟩,⟨⟨Z305,(R u127 (R u95 Z1583 95) 127),(R Z3198 u61 61),Z4137⟩,⟨(R Z749 u31 31),Z2065,Z3542,(R Z749 u31 31)⟩,⟨(R u53 Z1032 53),Z2339,Z3805,(R u53 Z1032 53)⟩,⟨(R u82 Z1329 82),(R u53 Z2756 53),Z3951,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1629 u31 31),(R u63 Z3267 63),(R u1 Z426 1)⟩,⟨Z790,Z2170,Z3598,Z790⟩,⟨Z1129,(R u63 Z2394 63),Z3849,Z1129⟩,⟨Z1404,(R Z2884 u55 55),(R u97 Z4021 97),Z1404⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u34 Z1802 34),Z3328,(R (R Z559 u67 67) u73 73)⟩,⟨Z821,Z2228,Z3684,Z821⟩,⟨Z1196,(R (R Z2486 u111 111) u128 128),Z3886,Z1196⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),Z4056,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1526,(R Z3094 u59 59),(R u97 Z4100 97)⟩,⟨Z654,(R (R u39 Z1983 39) u55 55),Z3495,Z654⟩,⟨(R u18 Z981 18),(R (R (R Z2324 u101 101) u105 105) u111 111),Z3763,(R u18 Z981 18)⟩,⟨Z1251,Z2678,Z3929,Z1251⟩⟩,⟨⟨Z314,(R u127 (R u95 Z1592 95) 127),Z3220,Z4154⟩,⟨Z777,Z2076,Z3559,Z777⟩,⟨(R u53 Z1043 53),Z2344,Z3810,(R u53 Z1043 53)⟩,⟨Z1343,Z2794,Z3960,Z1343⟩⟩,⟨⟨Z519,(R u95 Z1637 95),(R u63 Z3271 63),Z519⟩,⟨Z795,Z2185,Z3615,Z795⟩,⟨(R (R Z1153 u31 31) u55 55),(R u63 Z2401 63),Z3861,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1420,(R (R Z2906 u119 119) u128 128),(R u97 Z4037 97),Z1420⟩⟩,⟨⟨Z609,(R u39 Z1854 39),Z3339,Z609⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2240,Z3719,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1205,(R (R Z2615 u55 55) u59 59),Z3901,Z1205⟩,⟨(R u95 Z1485 95),Z2965,Z4064,(R u95 Z1485 95)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1535,Z3117,Z4120⟩,⟨Z712,(R u39 Z2014 39),Z3505,Z712⟩,⟨(R u82 Z998 82),(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z3786,(R u82 Z998 82)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2699 u100 100) u114 114),Z3936,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u39 Z320 39),(R u127 (R u95 Z1598 95) 127),(R (R Z3224 u125 125) u128 128),Z4163⟩,⟨Z781,(R Z2086 u33 33),Z3578,Z781⟩,⟨(R u18 Z1083 18),Z2358,Z3826,(R u18 Z1083 18)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2870,(R u97 Z3968 97),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z528,(R u39 Z1751 39),Z3317,Z528⟩,⟨Z810,(R Z2196 u59 59),Z3632,Z810⟩,⟨Z1184,Z2458,Z3874,Z1184⟩,⟨Z1433,(R Z2911 u128 128),Z4044,Z1433⟩⟩,⟨⟨Z622,(R u53 (R u39 Z1868 39) 53),Z3445,Z622⟩,⟨Z922,Z2256,Z3733,Z922⟩,⟨Z1222,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3908,Z1222⟩,⟨Z1503,Z2972,Z4070,Z1503⟩⟩⟩,⟨⟨⟨Z249,Z1540,(R Z3121 u123 123),Z4129⟩,⟨Z729,(R u39 Z2020 39),Z3536,Z729⟩,⟨(R u82 Z1011 82),Z2332,Z3794,(R u82 Z1011 82)⟩,⟨(R u18 Z1299 18),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3944,(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z417 1),Z1618,(R Z3229 u128 128),(R u1 Z417 1)⟩,⟨Z785,(R u34 Z2125 34),Z3591,Z785⟩,⟨(R u82 Z1113 82),(R (R Z2377 u102 102) u106 106),Z3837,(R u82 Z1113 82)⟩,⟨Z1395,Z2878,Z3975,Z1395⟩⟩,⟨⟨Z532,(R u39 Z1765 39),Z3323,Z532⟩,⟨Z817,(R (R (R Z2221 u99 99) u111 111) u123 123),Z3639,Z817⟩,⟨Z1188,Z2474,Z3882,Z1188⟩,⟨Z1440,(R (R Z2933 u59 59) u61 61),Z4050,Z1440⟩⟩,⟨⟨Z632,(R u34 Z1916 34),Z3462,Z632⟩,⟨(R Z940 u17 17),Z2281,Z3739,(R Z940 u17 17)⟩,⟨Z1226,Z2647,Z3916,Z1226⟩,⟨Z1508,Z2995,Z4077,Z1508⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
