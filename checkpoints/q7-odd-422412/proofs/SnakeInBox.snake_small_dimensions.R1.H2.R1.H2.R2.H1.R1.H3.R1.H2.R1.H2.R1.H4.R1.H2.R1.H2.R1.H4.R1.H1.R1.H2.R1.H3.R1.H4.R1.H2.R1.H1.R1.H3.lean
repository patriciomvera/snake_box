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
private def s2576210 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138554572243056) (lf 141838208024582) (lf 141838208024582)) (lf 1450033) (lf 66526963769369) (lf 3375385)) (node (lf 47830433718291) (lf 7010591510958326464662) (lf 63229100089443) (lf 3293523)) (node (lf 121508719730843) (lf 139101174472891) (lf 132507192107185) (lf 126453501706256)) (node (lf 160532187676712) (lf 6241755149) (lf 942187) (lf 136351656640566))) (node (node (lf 5033287691) (lf 132503030849681) (lf 6107586587) (lf 3260709)) (node (lf 118209782210711) (lf 66524279021593) (lf 66528037642343) (lf 3490145)) (node (lf 88521357615255) (lf 12953575607) (lf 16510779635) (lf 128653061865496)) (node (lf 126455515512999) (lf 53331750395921) (lf 139104664395965) (lf 123158187999296))) (node (node (lf 3154239499) (lf 102266796671155) (lf 68725987057741) (lf 3309875)) (node (lf 7969822186296669536392) (lf 136902151184537) (lf 7181262891) (lf 3285391)) (node (lf 53328528793625) (lf 106115557105825) (lf 138554908754100) (lf 133051376877596)) (node (lf 11879653513) (lf 7852433491) (lf 17249050873) (lf 119861129461846))) (node (node (lf 1812111379) (lf 16443154611) (lf 14967038111) (lf 3547567)) (node (lf 120407194837147) (lf 104466222637210) (lf 131957302050988) (lf 3187075)) (node (lf 88521357598865) (lf 7047028807) (lf 1693419988130267192) (lf 138549069316126)) (node (lf 11879686285) (lf 135254830153943) (lf 3449251) (lf 128657893703776)))) (node (node (node (lf 1543626759) (lf 35737416622097) (lf 136903762043033) (lf 3244315)) (node (lf 47832447000599) (lf 9076653868811560468630) (lf 1612345848116297798) (lf 3424599)) (node (lf 121508719730837) (lf 139100906021037) (lf 9445818464107210014928) (lf 136349106503696)) (node (lf 12081004712) (lf 183623811153934) (lf 876603) (lf 117660227125306))) (node (node (lf 80396297311661228071944203) (lf 106114751733905) (lf 14899970267) (lf 3211559)) (node (lf 1253401) (lf 136901614297269) (lf 13282196226605859799080) (lf 3309923)) (node (lf 87421577519247) (lf 12819325103) (lf 16510771378) (lf 138548666662936)) (node (lf 3288670247) (lf 62128917192721) (lf 1153060608667254972) (lf 133053792796736))) (node (node (lf 3154370575) (lf 4094074931) (lf 139103322218715) (lf 3473719)) (node (lf 17044376608787) (lf 4094124083) (lf 1933547) (lf 3482023)) (node (lf 18143888220177) (lf 9445602264933595545760) (lf 16712130775) (lf 100066161770526)) (node (lf 8560118009301034123400) (lf 7852499029) (lf 17249018097) (lf 131955757547606))) (node (node (lf 5570224147) (lf 16443220149) (lf 1585320401323098192) (lf 3260741)) (node (lf 119857371906203) (lf 35738222026797) (lf 16175194287) (lf 3383707)) (node (lf 88521223381137) (lf 6107537483) (lf 136905775456441) (lf 123156980039726)) (node (lf 1433647) (lf 1108007568621101206) (lf 3383707) (lf 138553498501216)))) (node (node (node (lf 4765048839) (lf 35737416572945) (lf 136354006220952) (lf 3359007)) (node (lf 30238650327047) (lf 35737953558569) (lf 131407277777063) (lf 3211609)) (node (lf 18144022454295) (lf 106115557073053) (lf 9445818463007429755056) (lf 100065759117336)) (node (lf 56628003266567) (lf 6510223437) (lf 8389566525) (lf 128655343566906))) (node (node (lf 9887797121271134789642) (lf 8855234388183685070992) (lf 14899962010) (lf 3326251)) (node (lf 84628054252200188107210760) (lf 101717107875993) (lf 136905372803241) (lf 3457383)) (node (lf 8191210140627843072142) (lf 1581121) (lf 68727597867061) (lf 105563585773596)) (node (lf 7046832169) (lf 63227757764691) (lf 2105535) (lf 1785946))) (node (node (lf 11678236815) (lf 3825639445) (lf 138553499295962) (lf 3391803)) (node (lf 50031738724379) (lf 3959840811) (lf 68727060930637) (lf 3309941)) (node (lf 53328528777233) (lf 696397) (lf 16577880247) (lf 117658348077086)) (node (lf 58827831894059) (lf 1761367) (lf 3162371) (lf 123159932829786))) (node (node (lf 15944596496403) (lf 1396146674501828630) (lf 123710025212113) (lf 3162443)) (node (lf 51129237069845) (lf 68723839311925) (lf 1080995317913796782) (lf 95667175669776)) (node (lf 123705863938193) (lf 12175328519691929477130) (lf 9445854497302812360920) (lf 1490998)) (node (lf 1360113478899384334) (lf 66526426882133) (lf 3244301) (lf 136354877866086)))) (node (node (node (lf 10201727113) (lf 132503030849709) (lf 6241869899) (lf 3490079)) (node (lf 84023517546404981246148614) (lf 66524279136281) (lf 135255501365414) (lf 3318163)) (node (lf 1288047087694594070) (lf 139100905906333) (lf 64329148424243) (lf 117657945423896)) (node (lf 100617059377319) (lf 7584096337) (lf 14020088509751603462204) (lf 138550948364346))) (node (node (lf 25840603766799) (lf 102816619602099) (lf 51133398229021) (lf 3506479)) (node (lf 119307817394313) (lf 136902151184565) (lf 1925227) (lf 3309929)) (node (lf 35736342749213) (lf 1441187618913386528) (lf 136905641320629) (lf 123155772080156)) (node (lf 12416524455) (lf 63227757748243) (lf 1958111) (lf 1966192))) (node (node (lf 97316511015049) (lf 7852171285) (lf 15101321431) (lf 3440961)) (node (lf 50029859659787) (lf 103916399648923) (lf 139104396091627) (lf 3424633)) (node (lf 53330676293657) (lf 5839052807) (lf 9150697582724241866934) (lf 128653464518686)) (node (lf 4094042157) (lf 1540279456911474710) (lf 3285391) (lf 133055537627226))) (node (node (lf 99516339658901) (lf 101717107957911) (lf 9445746397716005191888) (lf 3440975)) (node (lf 88521223397525) (lf 95509714816837451367415836) (lf 1657386792527921232) (lf 1179664)) (node (lf 123708011454609) (lf 6241787981) (lf 1024115) (lf 126456051843126)) (node (lf 1071961176731410598) (lf 66526426882121) (lf 3522833) (lf 136355146301546))))) (node (node (node (node (node (lf 1006706695) (lf 136355683172466) (lf 1006706695) (lf 1006706695)) (lf 35737416622125) (lf 103972048106303450790821912) (lf 3424537)) (node (lf 17044108140551) (lf 9076653869361651925158) (lf 194621209395299) (lf 3342675)) (node (lf 103914654638229) (lf 103916399665309) (lf 132507191877809) (lf 128652524994576)) (node (lf 1417385) (lf 5436432455) (lf 942171) (lf 138550679928886))) (node (node (lf 2885902347) (lf 106114751766673) (lf 6107521051) (lf 3309861)) (node (lf 100066162573463) (lf 94300641405253634983526424) (lf 66528037642313) (lf 3514795)) (node (lf 88521357615247) (lf 12953575599) (lf 135256306770098) (lf 131951596797976)) (node (lf 126456052383911) (lf 62127843418129) (lf 1153060609204256988) (lf 126456722931776))) (node (node (lf 25840603750407) (lf 133053122248883) (lf 53332555702301) (lf 3326259)) (node (lf 7969822190145161576584) (lf 136901614182553) (lf 15973843179) (lf 3375473)) (node (lf 35736342749201) (lf 106115288670369) (lf 138555110105268) (lf 136349911810076)) (node (lf 15637815465) (lf 5704933397) (lf 17249050865) (lf 123159664394326))) (node (node (lf 3422724115) (lf 12685090997) (lf 1008928926708973726) (lf 3178821)) (node (lf 120409073885339) (lf 104466155454618) (lf 138554573168812) (lf 3219847)) (node (lf 106113677910169) (lf 7047159881) (lf 1693419988130136120) (lf 100067235512366)) (node (lf 15906250925) (lf 122060287959190) (lf 3482023) (lf 131956428636256)))) (node (node (node (lf 2617368583) (lf 62126769446959) (lf 136904298930329) (lf 3326235)) (node (lf 30238650327059) (lf 1515577) (lf 1612345848116297766) (lf 3473751)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 9445818464107210014896) (lf 138548129792016)) (node (lf 1368103) (lf 183623811121166) (lf 745531) (lf 119859250413626))) (node (node (lf 15944059559947) (lf 132504104607913) (lf 122060556427418) (lf 3309863)) (node (lf 31337759301641) (lf 106115288719529) (lf 136905372803303) (lf 3342691)) (node (lf 122606218043535) (lf 12819325087) (lf 2007157) (lf 86871887822876)) (node (lf 3825541159) (lf 15034097808) (lf 2105591) (lf 136352327729216))) (node (node (lf 96217938927759) (lf 3557187605) (lf 123709890977949) (lf 3506487)) (node (lf 17044376608779) (lf 33539064422427) (lf 1949931) (lf 3506545)) (node (lf 35736342732825) (lf 9445602264933595480224) (lf 16712130743) (lf 102265185058846)) (node (lf 32438747504683) (lf 6241820693) (lf 17249018049) (lf 133055269191766))) (node (node (lf 3422773267) (lf 1499191) (lf 1585320401323098144) (lf 3293509)) (node (lf 119859250954395) (lf 35738222026781) (lf 16040943847) (lf 83572547584016)) (node (lf 106113677893785) (lf 7181393995) (lf 136905641238745) (lf 131953073193006)) (node (lf 26941189316623) (lf 135254830145686) (lf 3227913) (lf 128658296356966)))) (node (node (node (lf 22541666230281) (lf 62126769446929) (lf 136354476007576) (lf 3408159)) (node (lf 47830836371463) (lf 35737953558553) (lf 135255904026855) (lf 3277145)) (node (lf 18144022454287) (lf 139101174472877) (lf 1990771) (lf 102264782405656)) (node (lf 56628540137479) (lf 7583965261) (lf 8389501021) (lf 131953878499386))) (node (node (lf 10470162573) (lf 1466419) (lf 1810525) (lf 3359023)) (node (lf 101715631349911) (lf 136901614297257) (lf 131957033582760) (lf 3506535)) (node (lf 1318945) (lf 35738222010417) (lf 13724918087124272185396) (lf 1277980)) (node (lf 3825541129) (lf 47834460741651) (lf 2023663) (lf 1835104))) (node (node (lf 1187857) (lf 7852204085) (lf 123160135155868) (lf 3277117)) (node (lf 32437673615379) (lf 3959840795) (lf 68727060930605) (lf 3342709)) (node (lf 53330676293661) (lf 178126521466952) (lf 16577781975) (lf 119857371365406)) (node (lf 10994736881380184383498) (lf 48934106488855) (lf 3187075) (lf 126458467762266))) (node (node (lf 29139004497941) (lf 1396146674501730326) (lf 123710025212065) (lf 3195211)) (node (lf 51131384569883) (lf 35738221912093) (lf 1974385) (lf 100065222246416)) (node (lf 123708011454621) (lf 5436448843) (lf 9445854497302812360888) (lf 117659958689846)) (node (lf 1360112928808026126) (lf 53332287348809) (lf 3293453) (lf 138553901154406)))) (node (node (node (lf 11275468937) (lf 106114751783081) (lf 51133398212635) (lf 3522847)) (node (lf 100615985504407) (lf 66524816023605) (lf 1108016365787996326) (lf 3375457)) (node (lf 1288047087694594062) (lf 9298010295745849426076) (lf 7718330451) (lf 119856968712216)) (node (lf 127005875314855) (lf 6510223377) (lf 141304224719069) (lf 1572928))) (node (node (lf 2080514063) (lf 133602945179827) (lf 68725718605853) (lf 3522863)) (node (lf 119309428072601) (lf 136901614280857) (lf 7315742795) (lf 3342697)) (node (lf 53328528793629) (lf 1441187618644951072) (lf 139104664576181) (lf 126454307012636)) (node (lf 11342766217) (lf 12470512453668838203410) (lf 1958079) (lf 1982578))) (node (node (lf 114908697043081) (lf 12416622771) (lf 15101321375) (lf 3473729)) (node (lf 50031738740763) (lf 105015911276699) (lf 132507057873069) (lf 3449251)) (node (lf 53330676293649) (lf 6912794631) (lf 2039929) (lf 131951999451166)) (node (lf 7315267629) (lf 1540279456911376406) (lf 3293443) (lf 136354072559706))) (node (node (lf 12080873621) (lf 135802102669491) (lf 9445746397716005191840) (lf 3457359)) (node (lf 103914654638235) (lf 106115557187765) (lf 1657386792527921200) (lf 117657408552976)) (node (lf 8264866511433774596240) (lf 7315529805) (lf 1024107) (lf 128655075131446)) (node (lf 1071961176731410574) (lf 66526426882073) (lf 3178773) (lf 138554169589866))))) (node (node (node (node (node (lf 2617319431) (lf 138554706460786) (lf 2617319431) (lf 2617319431)) (lf 26941189365777) (lf 136904298930391) (lf 3490073)) (node (lf 30238650343447) (lf 9076653869361651925142) (lf 1892455) (lf 3424597)) (node (lf 121506840682637) (lf 139100906021045) (lf 132507057856689) (lf 131951059927056)) (node (lf 1482921) (lf 5436399631) (lf 942139) (lf 105565599039546))) (node (node (lf 5033385995) (lf 132504104607917) (lf 12765561280206010400794) (lf 3326245)) (node (lf 117658348617879) (lf 106115288719541) (lf 66528037642281) (lf 3539297)) (node (lf 122606352326811) (lf 12953575583) (lf 135256306770098) (lf 133051108442136)) (node (lf 126456052433063) (lf 62128917192777) (lf 1153060609204256956) (lf 128655746220096))) (node (node (lf 2080497671) (lf 133053390684339) (lf 68725987057693) (lf 3359031)) (node (lf 7969822190145161560200) (lf 9150418326558640242840) (lf 15973843179) (lf 3441009)) (node (lf 53328528793617) (lf 7121298999747529801888) (lf 16712130803) (lf 138548935098396)) (node (lf 15637881001) (lf 6241853525) (lf 17249050849) (lf 126458199326806))) (node (node (lf 5570207763) (lf 16443187381) (lf 1843297) (lf 3195205)) (node (lf 120409073901723) (lf 1548349) (lf 16175194347) (lf 3391869)) (node (lf 106113677910161) (lf 5973286921) (lf 1693419987324829752) (lf 105564793733166)) (node (lf 15906349229) (lf 1108007568621101206) (lf 3514795) (lf 133055940280416)))) (node (node (node (lf 4764852231) (lf 62125695688721) (lf 136354476007638) (lf 3391773)) (node (lf 47830836371475) (lf 35737953558581) (lf 1612345848116068390) (lf 3490135)) (node (lf 8117414157133615939724) (lf 106115557138589) (lf 9445818464107209818288) (lf 85772107743256)) (node (lf 30239724216359) (lf 183623408467982) (lf 2072701) (lf 123157785346106))) (node (node (lf 24740957921293) (lf 132503030800529) (lf 122060556427418) (lf 3326247)) (node (lf 48929945346057) (lf 106115288719513) (lf 132506789404841) (lf 3359079)) (node (lf 8191210140627843104918) (lf 12819292335) (lf 66528306159701) (lf 100066027552796)) (node (lf 2751782921) (lf 16107839632) (lf 2105583) (lf 138551351017536))) (node (node (lf 10604380303) (lf 7852171315) (lf 139103053766813) (lf 3522871)) (node (lf 32437673631771) (lf 4094124075) (lf 1941613) (lf 3539313)) (node (lf 53328528777241) (lf 9445602264933327044768) (lf 16577880295) (lf 105563719991326)) (node (lf 25841543503883) (lf 7852433429) (lf 17248952513) (lf 136353804124246))) (node (node (lf 5570256915) (lf 31339772698647) (lf 1585320401323032608) (lf 3342661)) (node (lf 1286173) (lf 68723839311931) (lf 16040943791) (lf 85771570872336)) (node (lf 123705863938201) (lf 6107521035) (lf 136905641238713) (lf 102266795671606)) (node (lf 1360113478899417126) (lf 1777753) (lf 3260681) (lf 131956831289446)))) (node (node (node (lf 9740205152083657170950) (lf 91882494582086001678942224) (lf 1794139) (lf 3440927)) (node (lf 47832447049751) (lf 66524816023607) (lf 1108016365787996326) (lf 3539291)) (node (lf 17044242358287) (lf 139101174472861) (lf 7852679251) (lf 105563317338136)) (node (lf 10847144907794660253702) (lf 5436448785) (lf 8389500989) (lf 133053390143546))) (node (node (lf 1171471) (lf 32439284424723) (lf 68725987057755) (lf 3440943)) (node (lf 119307817394327) (lf 136901614297241) (lf 136355080093864) (lf 3539303)) (node (lf 18144022470681) (lf 1441187618913452080) (lf 13724936101522781667380) (lf 117658213859356)) (node (lf 7046897705) (lf 63228026216531) (lf 2023647) (lf 1884262))) (node (node (lf 82209907429036952849072140) (lf 4094074901) (lf 138553499295900) (lf 3350935)) (node (lf 50029859659795) (lf 3959775259) (lf 13429734148749316948012) (lf 3252619)) (node (lf 35736342700049) (lf 5839069255) (lf 16577781943) (lf 123155906297886)) (node (lf 1417261) (lf 47834326425623) (lf 3195139) (lf 128657491050586))) (node (node (lf 46731190542357) (lf 1396146124410372118) (lf 123709890961569) (lf 3342667)) (node (lf 85837127663781805736280084) (lf 68723839311917) (lf 62129722499121) (lf 102264245534736)) (node (lf 106113677861009) (lf 6241755211) (lf 9445854497302812229816) (lf 119858981978166)) (node (lf 131403519221927) (lf 66526963769431) (lf 3457297) (lf 131957099724906)))) (node (node (node (lf 1812062219) (lf 106114751783057) (lf 6241869851) (lf 3178789)) (node (lf 118208171548823) (lf 66524816023593) (lf 135255904018598) (lf 3440993)) (node (lf 1288047087694561294) (lf 9298023808193998979228) (lf 7718199347) (lf 123155503644696)) (node (lf 127005875364007) (lf 7583965201) (lf 139104664527069) (lf 117660629778496))) (node (node (lf 3154255887) (lf 133603213615283) (lf 68725987057749) (lf 3211569)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 7315742763) (lf 3244397)) (node (lf 18144022437905) (lf 106115691389105) (lf 139104933028021) (lf 128653330300956)) (node (lf 15637749927) (lf 5973385299) (lf 1827007) (lf 2031736))) (node (node (lf 114909770817677) (lf 12685058227) (lf 14967070935) (lf 3506497)) (node (lf 85232590957988797898440714) (lf 104466222637234) (lf 139104127639725) (lf 3506553)) (node (lf 88521357631641) (lf 12027736550504451858438) (lf 66527500640313) (lf 133051511095326)) (node (lf 4094009357) (lf 1540278906820018198) (lf 3326211) (lf 138553095848026))) (node (node (lf 1237015) (lf 105015642841239) (lf 9445746397716005126304) (lf 3490127)) (node (lf 121506840682651) (lf 106115557187757) (lf 1657386792527724592) (lf 119856431841296)) (node (lf 8265006124671624773776) (lf 5436448781) (lf 1024091) (lf 131953610063926)) (node (lf 8781505959783715618958) (lf 66526963769429) (lf 3277077) (lf 133057014022256))))) (node (node (node (node (node (lf 4764803079) (lf 138555109113976) (lf 4764803079) (lf 4764803079)) (lf 35737416622121) (lf 123709622509721) (lf 3522841)) (node (lf 47830836387863) (lf 9076653869361651826838) (lf 57731273252903) (lf 3359063)) (node (lf 121508719763613) (lf 103916399599773) (lf 132507057660081) (lf 133050571571216)) (node (lf 1482925) (lf 183623811153990) (lf 876635) (lf 1523770))) (node (node (lf 5033517067) (lf 132503030833297) (lf 122610379350171) (lf 3162407)) (node (lf 117659959279767) (lf 101717107974297) (lf 13282160193960348811304) (lf 3162467)) (node (lf 122606352326807) (lf 12819325111) (lf 16376553650) (lf 136349643374616)) (node (lf 1384489) (lf 62127843385361) (lf 1153060609204125884) (lf 131954281152576))) (node (node (lf 3154239495) (lf 1482805) (lf 105181121517887267174711324) (lf 3424567)) (node (lf 1269787) (lf 1531963) (lf 15973843179) (lf 3457393)) (node (lf 53330676293663) (lf 9445602264933595545776) (lf 16712130791) (lf 95668115193886)) (node (lf 15637749897) (lf 5973385237) (lf 17249050817) (lf 128657222615126))) (node (node (lf 1812127763) (lf 12685058197) (lf 53332555800657) (lf 3227973)) (node (lf 102265185861787) (lf 35738222026805) (lf 16175194343) (lf 3416479)) (node (lf 123708011454623) (lf 7047028745) (lf 136905775554745) (lf 1425454)) (node (lf 1062952877965025420) (lf 135254427492502) (lf 3547567) (lf 136354475212896)))) (node (node (node (lf 2617434119) (lf 35737416605713) (lf 123159866687640) (lf 3522845)) (node (lf 47832446984211) (lf 66524279136309) (lf 1612345298024710182) (lf 3539287)) (node (lf 1302559) (lf 139101174472885) (lf 9445818464106941382832) (lf 86871619387416)) (node (lf 56628540203047) (lf 1712209) (lf 8389566557) (lf 126456320278586))) (node (node (lf 9887797121270329483274) (lf 132504104607889) (lf 14765744282) (lf 3309867)) (node (lf 84628054252200188107210772) (lf 136902151184567) (lf 136904835915945) (lf 3424615)) (node (lf 8191210140627843104910) (lf 12819292319) (lf 68727597867093) (lf 102265050841116)) (node (lf 3288670217) (lf 50033618231379) (lf 2105567) (lf 1753174))) (node (node (lf 11678122127) (lf 4094107701) (lf 139103322218653) (lf 3211577)) (node (lf 50029859676187) (lf 4094124059) (lf 68727060930667) (lf 3277173)) (node (lf 35736342732817) (lf 9445602263833815416992) (lf 16577880279) (lf 1294366)) (node (lf 32438747488267) (lf 102762974726248130400632852) (lf 17248821441) (lf 138552827412566))) (node (node (lf 5570453523) (lf 1396146674501828646) (lf 1585320401054597152) (lf 3342663)) (node (lf 33537051025429) (lf 35738221977629) (lf 16040911023) (lf 86871082516496)) (node (lf 106113677893777) (lf 7181262859) (lf 136905641107641) (lf 105565330604086)) (node (lf 1360113478899417102) (lf 53332287348821) (lf 3391755) (lf 133056342933606)))) (node (node (node (lf 92919001391241) (lf 106114751783085) (lf 6241869907) (lf 3473695)) (node (lf 47832446984199) (lf 66524279136297) (lf 130857454854310) (lf 3244381)) (node (lf 10551681742394114621454) (lf 139100905971869) (lf 7852679219) (lf 1245208)) (node (lf 10847144912192706764806) (lf 6510223433) (lf 8389369917) (lf 136351925076026))) (node (node (lf 1140973575) (lf 11289920815357093109778) (lf 53332555816989) (lf 3457327)) (node (lf 119309428007063) (lf 106115288703129) (lf 136355549880488) (lf 3211625)) (node (lf 18144022470673) (lf 1441187618913452064) (lf 139104933028083) (lf 119857237147676)) (node (lf 11879653543) (lf 50033618214931) (lf 2023615) (lf 1917034))) (node (node (lf 82209907429036952849072136) (lf 7852236853) (lf 15101321435) (lf 3375425)) (node (lf 32437673615371) (lf 11584825526706189451290) (lf 13429788191944845393964) (lf 3375481)) (node (lf 53328528744465) (lf 6912925767) (lf 16577650871) (lf 126454441230366)) (node (lf 4094009387) (lf 1540279456911474758) (lf 3227907) (lf 131956025983066))) (node (node (lf 10182981059645553156114) (lf 101717107957927) (lf 123709890896033) (lf 3359055)) (node (lf 85837127663781805736280076) (lf 68723839311901) (lf 62129454063665) (lf 105562780467216)) (node (lf 123708011454617) (lf 7315497035) (lf 9445854497302006923448) (lf 123157516910646)) (node (lf 855780697969049742) (lf 53332287348761) (lf 3490065) (lf 133056611369066)))) (node (node (node (lf 2885804043) (lf 132504104607919) (lf 6107586635) (lf 3195173)) (node (lf 118209782161559) (lf 66524816023577) (lf 1908841) (lf 3473761)) (node (lf 1288046537603203086) (lf 12953575611) (lf 135806129692851) (lf 126454038577176)) (node (lf 100067236446375) (lf 62128917192781) (lf 139104664527037) (lf 119859653066816))) (node (node (lf 25840603750411) (lf 133603213631667) (lf 53332555767837) (lf 3277107)) (node (lf 7969822190145161576596) (lf 136902151184553) (lf 59930564976683) (lf 3309933)) (node (lf 35736342749209) (lf 106115557171377) (lf 136355885498548) (lf 131951865233436)) (node (lf 12416589993) (lf 6241820755) (lf 1153056760510791870) (lf 2064508))) (node (node (lf 114909770817673) (lf 12148170901) (lf 14967070879) (lf 3522881)) (node (lf 102815008792731) (lf 855787295844221082) (lf 139104396091565) (lf 3539321)) (node (lf 106113677910173) (lf 5973286983) (lf 1693419988130267224) (lf 136350046027806)) (node (lf 12685025453) (lf 122610110881943) (lf 3350935) (lf 126458870415456))) (node (node (lf 17044108140563) (lf 100617327796375) (lf 9445746397715736690848) (lf 3539279)) (node (lf 103914386186389) (lf 106115557187741) (lf 1657386792259289136) (lf 123154966773776)) (node (lf 434217) (lf 7315628109) (lf 1024059) (lf 133053121708086)) (node (lf 1071961176664227982) (lf 66526963769417) (lf 3211543) (lf 136355548954736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da637f820d0ed1 0x84e10682130ec9 0x84c378820b0ded 0x1bc61cc83868427) (w 0x1ab23b2c03903dd 0x1ba430846ad8dd2 0x18d2405c6571013 0x203635786358db6)) (q (w 0x203e3ef84a10fcd 0x1c8a408c6e90cad 0x204e3ff87e30802 0x197232fc5e70cbd) (w 0x205630c833b0bca 0x1b6240bc0c705bd 0x206e32c88198db6 0x18ca40ec0db0f19))) (q (q (w 0x1b6c34e481f8dd2 0x208623786d98db2 0x51c23748238ac6 0x209e250855e904b) (w 0x474414c8090d35 0x20b637486d69057 0x1b5a417c6e90d35 0xea437748318d5a)) (q (w 0x178c35848338eb6 0x18ce4088632906b 0x12da408c82d0c89 0x1ba4361482d837a) (w 0x20e636c8562906f 0x1af241dc5e70c35 0xd4c26b86670daa 0x17de35185f689af)))) (q (q (q (w 0xb8235ec18f03d9 0x20fe08d883d818e 0xcea308c5e90c22 0x10dc39f48418416) (w 0x1b2430b48438fae 0x55c23748458c6e 0x16243c548478752 0x36c08d48498b0e)) (q (w 0x1fb40cd877c9097 0x1d2c0e881ee909b 0x57439a484f8e8e 0x10043e08719086e) (w 0x4cc237846d07ea 0x11bc2ae84fe90a3 0x195c34d86c30676 0x214e14a826e8abb))) (q (q (w 0x205a42ac2650a85 0x96c120481785ca 0x5ac0b687a090af 0x216626c850882db) (w 0x149242dc4090aed 0x1364261485d8a6e 0xce4405811c90bf 0x1eb417f879890c3)) (q (w 0x219615b818890c7 0x218c18a830b0f09 0x219e2a985be90c7 0x1a82434c09d0261) (w 0x21b632e886b8d46 0x1b2433d486f88da 0x21c6115834c8cf7 0x18e433ec6a30cf9))))) (q (q (q (q (w 0x21d62f0864690e7 0x45c43bc82908d9 0x21ee2be879890f3 0x38c3d8487d8f16) (w 0x1efc3c3857d10ff 0x194637386509103 0x220e3c6830b0fd1 0xce243fc87f0f0d)) (q (w 0x77c18d488590de 0x22261a4834d110f 0x18941a985df0cd9 0x16a40f1834a9117) (w 0xaf4432488d8626 0x22462a783e0911f 0x7c431bc5e30c6d 0x1ba432248938cb6))) (q (q (w 0x225e40d8562912b 0xa1244cc8950cad 0x1794325489b8aae 0x227e30c8273113b) (w 0x1854344c6db0d11 0x1a1a451c3db1143 0x229636b86878dd2 0x9d2453c8750c29)) (q (w 0x2f244ec619113a 0x18ea454c2ad0136 0x1a2433c45e78bce 0x22ae1c5863b87b6) (w 0x22b618982170695 0x1e743b982950f99 0x1dcc1fa8780915f 0x1a1c34d48b18eee)))) (q (q (q (w 0x1b9637386e49167 0x6222f2c5e50c31 0xa543f34619837a 0x187a45ac7770f42) (w 0x193e0c0864f0dc6 0x45a45bc2170311 0x176431f41179146 0xd4a2ecc621046e)) (q (w 0xc4c1a548b98cc6 0x6042ef86249177 0x18962a885be8bbf 0x22da45ec5370ae9) (w 0xbf416e48b78436 0x23060b188a8917f 0x230e0f8881f0d35 0x1ec2462c86d0671))) (q (q (w 0x87c1a348c781ca 0x232e27f87229193 0x1a6c374c6e90ced 0x2002467c38b119b) (w 0x1232468c7f30956 0x19ec30b48d38d5e 0x234a46bc38b11ab 0x22dc45d45e18bc2)) (q (w 0x18d432348bb8312 0x9a40e181888c6b 0x191e0ef85750aee 0x234e18982250695) (w 0xd34205854b0c8d 0x173c19081770692 0x42403d4647855a 0x235c08e410984ce)))))) (q (q (q (q (q (w 0x236e12e828291b3 0x1f5246ec8a30239 0x212642487910b16 0x1d4246fc6db0cf1) (w 0x236c45b48ab9156 0x1ea45bc321033a 0x22a4096826701fe 0x5dc1a4845b0136)) (q (w 0x3fe15685cf0642 0x15fc3ae823f0e95 0x1d1222dc7610af2 0x1e52454c2ed05d6) (w 0x123246dc74105d6 0x205408e48e18942 0x22ae46c88aa902b 0xfaa151c64f0545))) (q (q (w 0x97c03d464f8aae 0x1ce406787d091b3 0x7c4422811c91c7 0x12d625a850a91cb) (w 0xc8417d823905b9 0x1b1e2f186c691cf 0x1ce43f4843b0fa1 0x23a60f284c68877)) (q (w 0x23ae0c181870589 0xf8a476c2090675 0x38c17048ef8b6a 0x23ce19f82dc91e3) (w 0x27447ac15d0259 0x1dd40c787d291ef 0x23ee11982dc91f3 0xcda47ec2630635)))) (q (q (q (w 0x18d40f948ff8cae 0x240637085d08c6b 0x240e0c080010c3a 0x158a482c49f0ac1) (w 0x15443e549078802 0x153c3bf49098ee6 0xce2484c9090aae 0x2319c1ef0c66)) (q (w 0x9c22e8c5d30ba2 0x15922e9c5e90c8a 0xcda2f4c2731022 0x242e16f865705ca) (w 0x243614982950e4d 0x158a487c2e505c1 0xa6448349118532 0x178e2f18648920f))) (q (q (w 0x1432489c4cd0989 0xa5419d49158756 0x19de41b8676922f 0x20de29582e50b4d) (w 0x1ef248cc4d90b45 0x9c248dc79b052a 0x90a44cc3371132 0x7ea48ec2e1060a)) (q (w 0x178c358491f83be 0x1ac615583468bc7 0x16a2283c50709c1 0x248e1728921899a) (w 0x1c72338c6e10ce1 0xc042d349258112 0x1dac1048704924f 0x24a60f4820b0ed7))))) (q (q (q (q (w 0x1eaa3b5c2130ed5 0x133c27e492b8532 0x24be36d86ae925b 0x1502498c4cb0f49) (w 0x24ce2b8857704ca 0xb8a49ac3fb0ac5 0x225436149378466 0x12342f182729273)) (q (w 0x15d40e284b28bc7 0x70c2bb45718ae2 0x24f631b81ee9277 0x24fe14281b90341) (w 0xd2a4a0c87504e1 0x198a4a1c34d04c6 0x198e1a980011202 0x215c120825d0691))) (q (q (w 0xd240df82c490af 0x10141f049018696 0x251e11f8288928b 0xa0a4a4c23f05c5) (w 0x614152894b8342 0xb824a6c5bb0b66 0x222c0c0494f85fa 0xd340ef83489117)) (q (w 0x10a24a8c5bb0b5a 0x63c3e249538892 0x1f04068873492ab 0x2316462846a92af) (w 0x1b2a4acc3a908dd 0x151445e495b8d46 0x25761fb846a917b 0x1bca4afc4490b4d)))) (q (q (q (w 0x6024b0c7630072 0x176612685170bb2 0xf624b1c4eb0989 0x4624b2c1191142) (w 0x8fc2944967810e 0x25ae0ce849c92d3 0x4e00982a10161 0x25b61b4836d0cc5)) (q (w 0x4724b7c1e50b45 0xcda4b8c271114e 0x225c19b497385ee 0x16bc255850e912f) (w 0x22cc23749758b72 0x5ac1a4497787b6 0xedc1d7866292f3 0x25ee2a38572875f))) (q (q (w 0x1594100849f0a1d 0xb724bec29f0676 0x11ba4bfc26104d2 0x260e08d89819052) (w 0x15924c2c03b0736 0x208625084011042 0x259c04383f71145 0x262619385be930f)) (q (w 0x262e37581370e19 0x1492350c95b0d41 0x229c138495b8466 0xf64450811c931b) (w 0x263e4c081189143 0x4624c8c39909f1 0x11ba451c0951146 0x8a41a64993872e))))))) (q (q (q (q (q (q (w 0x265e0db81a0932b 0x25e24ccc3150691 0x19b41a9499b85fe 0x19124cec3910cdb) (w 0xc7c2df4645905e 0x267e18f82e0905f 0x25ca346c6a30d19 0x19324d0c6a50cbe)) (q (w 0x268e13a864d8cc2 0x13f2414c8290235 0xfb423549a58732 0xa0c0c281a0934f) (w 0x26ae04a81189353 0x14d433586990da1 0x8ec29149ad86a6 0x199c1a949af8a72))) (q (q (w 0x124c416849c8ccf 0x170429b85a2905b 0x251e19389468b47 0x11a24d8c1bd0965) (w 0x104a4d9c3db1166 0x26d61f083eb013e 0x150a335c66b06a5 0x26de290852904c2)) (q (w 0x157a26bc1db09ad 0x186c08e49b98db2 0xe2230dc66100fa 0x25413849bb8832) (w 0x26864d0846a937b 0xb7a357c8df0d5d 0xd5c37848df85fe 0x27062e285a8937f)))) (q (q (q (w 0x225a4e1c5c30b51 0xec08d49c5853e 0xec46b811a938f 0x2726157857491af) (w 0x1daa4e5c45d0861 0x15444b4476b8662 0x251e2a88946939b 0x22324e7c5511311)) (q (w 0xc7c45f488d8b8e 0x22de19f88b6917f 0x22edc5db0001 0x175400045dd8bba) (w 0x62eb80008bab 0x602014c5ef0051 0x187c0c045d78c3a 0x187631081808bdf))) (q (q (w 0xd4a0c0c6230301 0x19a41a9461f8cca 0xf3e34283ce86a7 0xa2306c6e70c19) (w 0x1b6c30140298dce 0xf3e36d83ce8c07 0x18122fac6c90be9 0x19842fc46058d46)) (q (w 0x181e33086068bf3 0x1a9a307c6610c1d 0x1b8431346218dc2 0x189e37186728c47) (w 0x17ba2eac6e30ba9 0x1b8c30f45ef8dc6 0x17ae36a85ea8c3f 0x199a000c6d50001))))) (q (q (q (q (w 0x1b042f646618daa 0x1876360861c8bdb 0x17ca1a9c6c106a5 0x1a6434045f38d32) (w 0x176e34c85da8ccb 0x182a333c6990cd5 0x1954316460b8caa 0x18c632a86308c5b)) (q (w 0x1772321c6550c85 0x17144af45dd8caa 0x19a62aa88b68cab 0x261a335c1451309) (w 0xfc433346738282 0x3a416f468187f2 0x1a662ed86408d0b 0x1a8e2b188a507b1))) (q (q (w 0x1a9e30a88190ac9 0x46a360c0cf1355 0x139c2df46c991aa 0x1b6e06f82de8dab) (w 0x474049808d0bb9 0x1b8e17a85de8dc3 0x13f2373c3110695 0x150c29248b78d8e)) (q (w 0x23562ee86aa8a87 0x206e19d881b0ac9 0xec1ce86c90711 0x257e18085a88d93) (w 0xa0a4c2c09f07c9 0x21c4b24987836e 0xdc1ad838a93a3 0xd6e32f8336806f)))) (q (q (q (w 0x1432351c0890d45 0xa2c1a349d389b6 0x1f41f449d58402 0x276604483d893af) (w 0x2282351c2990d45 0x22861fd8087027a 0x1b5c19b88370ac5 0x1a3c343865f13b7)) (q (w 0x139c2aa85be93bb 0x135433386be93bf 0x17bc35b84a689ab 0xd5c01d81168d7f) (w 0x278619089de822f 0x202440c865712f9 0x1344445497d8c2a 0x77c11849e389a6))) (q (q (w 0xd2a4f2c34d0692 0x25ca4f3c22505fa 0xab44bc49e98516 0x77c0e0823093d7) (w 0x3fc1568349069a 0x27b60a988c481ff 0xb7a0dac1b5094d 0x13ac24949ef84c2)) (q (w 0x1734117850e93e3 0x1594129853493e7 0x14ec29142538abe 0x27de0cd828693eb) (w 0xe1c01080090bb9 0xeec34189f98716 0x1a61eb83db00d2 0x6d62af81b50ac5)))))) (q (q (q (q (q (w 0x111e3308697088d 0xe2c1c3802106e1 0x170c27288588cc3 0x13fc1bf84d68d2f) (w 0x11aa26bc4a109f2 0x27ee19b885990da 0x20ba1adc35b0d49 0x1454413482f8b8e)) (q (w 0x27fe28a83d893fb 0xb82500c4eb0995 0x16fa501c31f0602 0x38c16f4a058b86) (w 0x27b617589ec940f 0xb8c170825d0485 0x282e43b81189413 0x1934506c23304e1))) (q (q (w 0x1b562a686d4941f 0x27c2508c35707b5 0x42406249f18a9a 0xc7c4a741098692) (w 0x20de41b8336929f 0x22e2509c22f0699 0x172c1a346718ce2 0x96c1224a15855e)) (q (w 0x16fa144c289050e 0x28662a38a1789d6 0x286e2dd85b70925 0x287621e83ef08d1) (w 0x172450fc4e50b7d 0x288e160834c9443 0x2b602b80ad0239 0x170429e82a90ae5)))) (q (q (q (w 0x137418485a8944b 0x14f418285a6944f 0x90c16e4a298b82 0x28b62ee86749457) (w 0x15d24bac38f12e9 0x8e416f4a2f8552 0xc642d44a318606 0x127c34b4a3389ba)) (q (w 0x12cc0c28540946b 0x28e61c7850e946f 0x28be2a28539145d 0x46251dc86d08dd) (w 0x21ac2374a3d810a 0x29065168370947f 0x8400483510766 0x1bc41c5806907ae))) (q (q (w 0x26cc34d86e90d0e 0x1692004c39908d2 0xbf41a346f189be 0x8fc4a54a43863e) (w 0x286c50c4a45864e 0x286e0e184b29433 0x291e25884ab0341 0x1432524c4dd0b49)) (q (w 0x2762525c4db044e 0x32c37049d987ee 0x9a416f46e18236 0x1a8427e4a4d84c2) (w 0x294636c846a949f 0x9c2529c0c70235 0x25408e45198a32 0x295e0b7834894ab))))) (q (q (q (q (w 0xd2252cc23f05bd 0x1b442994a5b855e 0x108408c45338cce 0x127c24d442187b2) (w 0xd2c111888e94bb 0x286252fc3010692 0x90250cc5c90956 0x12ac2494a6184ba)) (q (w 0x29962dc85b514c7 0x11ba533c6670da1 0x29ae27c8a698d42 0x11ba536c3f508dd) (w 0xb0c2bb49b99372 0x67a537c547095e 0x1a8427f4a71836e 0x29d61d4895914e7))) (q (q (w 0x15d21dac3b507b1 0x151c2df4a778a7a 0x29e604289708a8f 0x15ca53dc2bf0aed) (w 0x29fe2a58a7d8a82 0x293e1d48a4f12b1 0xa0a540c5b30995 0x26c0984a83848a)) (q (w 0x2a1e36389a4950b 0x2a2612e82690a45 0x13ac545c54d0b7d 0x70402c89e4951b) (w 0x11b202cc0c30262 0x152c2bb4a8f8732 0x2a4e2c3877a9523 0x268254ac1e9009d)))) (q (q (q (w 0x111446249a1888a 0xa7c3c04a9785ee 0x2a6e352846c9533 0x27ea54ec57f0ed9) (w 0x222a4fdc401053e 0x35c2ee4a9f87fa 0x81c2eb4aa181a6 0x3642ed4aa38406)) (q (w 0x170c2864aa581aa 0x27b621b89ec954f 0x2aa610182070301 0xb8a555c0e50861) (w 0x1bca556c2e104ba 0xa742ef4aaf8736 0x2ace12e85a69563 0x246246ec08711b9))) (q (q (w 0x8f416e49198b86 0x2ade4668388956b 0xd32129ca6704a5 0x16dc2d58229057a) (w 0x2ae615b834894cf 0x2aee2db85ab061a 0xd22373c2230dcd 0x16dc2d58abd861a)) (q (w 0x82c250881a957f 0x1594418848c9037 0x2b0640c88269063 0x11aa561c1650699) (w 0x33c08d4ac58d36 0x8dc2bf8534958f 0x190612686410da2 0xe4c1c3837709f1)))))))) (q (q (q (q (q (q (q (w 0x1ab436186b30cfa 0x1e3411f87e4870f 0x16fa1c9c57f0af2 0x54439544f98652) (w 0x2b260c581f08da3 0x15c64998a370ae1 0x17a2499c4cd09f9 0x124c24e849f0316)) (q (w 0x60c10c84b4946f 0x12d61d5850e8433 0x14a429082610481 0x2b360eb89029597) (w 0x124c24e81bd033d 0x2b462e6850e959f 0xce2569c4a10fb5 0x7c256ac2eb029e))) (q (q (w 0x11340864ad7831e 0x6e41228284821b 0xa2614481a1030a 0x1bd256cc4530b4d) (w 0x24dc13a4adb841a 0x2b761128a42926f 0x2b7e32b889504dd 0x10b2570c4e50995)) (q (w 0x78c2704ae3889a 0x63c3ef4ae58b4a 0x2ba626387d495cf 0xb6015802d1205) (w 0x1514575c5370a41 0x2bbe1ce88d695db 0x2bc601e80490ddd 0x29aa579c39d09fd)))) (q (q (q (w 0x2b9c3bb4a6b8732 0xe6455b846e95cf 0x2bd604a83d8956f 0x1e4c3ad80cd0e7d) (w 0x2be6222846a95ef 0xe2257dc09512e1 0x178433c4afd8732 0x26fe1ab89bf0bc3)) (q (w 0x122257fc0490e99 0x1a1c35683d70a36 0x171c4af448986ae 0x257e26684330a37) (w 0x7ec0fb84ef0345 0x2c0e29f85a49603 0x158a291c8550a45 0xd5c3ce485594a2))) (q (q (w 0x98c16e4a518f46 0x6fc0dc81f8960b 0xc2426e8b02960f 0x2336466846e9613) (w 0x862585c3091455 0x8662e184df09d2 0x2c12586c91f05c1 0x6e40fb4b0584b6)) (q (w 0x10dc3a24b0f837e 0x13b42654b11886a 0x2c561cc846e9627 0x2c5e3a184010e19) (w 0x2c663ed84010e35 0x2c6e0ab839d1041 0x118458ec0a10c9d 0x1e3421b872e963f))))) (q (q (q (q (w 0x2c8e26c850a9643 0x16fa592c36b0711 0x2c3c5804b278a9e 0x2c3e02586f89603) (w 0x622594c39b08dd 0x3941704b2b85fa 0x2cbe275849a965b 0x1f72598c4611555)) (q (w 0x2cce5888737088a 0xd2259ac5370b49 0xda41d74b3785f6 0x1ec05e436d86da) (w 0xebe17d818880f7 0x10ea59cc4ed03fd 0xafc1a6443b9666 0x13842d24b338b96))) (q (q (w 0x10040ab8a4e9677 0xc7618e82e0967b 0x15ca59fc4c70eb1 0x2d0e2a08b419362) (w 0x161b280050029 0x16f42dc81e303f1 0x82c25084fa968b 0x2d2618588f0968f)) (q (w 0x2d2e18f8301068d 0x1b1c19c892309f9 0x11bc352869f0cbe 0xd9400380149247) (w 0xe6c02b846f0716 0x12ac273850a802b 0x14f418285a4969b 0x2d461598a90969f)))) (q (q (q (w 0x1d4a5a9c0e30855 0x21cc0f84b55886a 0x1a8e1fd86a296af 0x1d825acc4330b51) (w 0x2d763a58b5b8afe 0x1c4a5afc2af1485 0x1ef25b0c79707f6 0x1c425b1c71707f6)) (q (w 0x2a425b2c78107f6 0x77c0c44b67855e 0xfd41fd871c96d3 0x1c9c1fb87e696d7) (w 0x100438c4b6d96d6 0xaac1a64b6f8f86 0x2bca5b9c21b16e3 0x2dbc3e64b758d8e))) (q (q (w 0x193c3d74b7796da 0x2dee1ab848c96f3 0x122a5bec0a5050d 0x2841f54835906a) (w 0x85c189834696ff 0x2e0e27685be9703 0x1d1c578884f167d 0x213e2a285288e8f)) (q (w 0x28f259fc54f0a51 0x15dc5bb4a3d826a 0x8e40c44b8587da 0x11a42c984fc970f) (w 0x2e26374869b0d86 0x19d22c9c59308d1 0x9c1b881d30c62 0x179c0f7857d0afe)))))) (q (q (q (q (q (w 0x134426985930d4a 0x19c41b844d189fa 0x287423480270882 0x179c43581ef0afa) (w 0xd5426886cd0d96 0xe645c483890716 0x134e49084fc89a3 0xd161a285b1069d)) (q (w 0x3121a7c3990ef9 0xe644c140c580f2 0x432318c0490b27 0x54c442410d81c2) (w 0x78c283467185d6 0x224622e88908a0f 0x131a490c54b1449 0x5ac55d4a1d89da))) (q (q (w 0x299e0ba8a66944b 0x2d9a55dc32b1659 0x2dac5b74b2d8b96 0x2d2e2e38b4a96cf) (w 0x1242ec54510b9 0xca459c4005835a 0x2ce62e08b4e835b 0x26ba59ac5c11669)) (q (w 0x17344f349af8a96 0x2d3e2e689e093cf 0x2812511c5cb1445 0x145c3204b6b89ca) (w 0x27262a589c88c83 0x2e02464c5cd1191 0x13945914b6f8b8e 0x29162a88a449647)))) (q (q (q (w 0x2c225c0c54f1595 0xca45864b09830e 0x28665328a18961b 0x26d2532c153152d) (w 0xc7c4f349b58aae 0x27262e589c893cf 0x2dba464c3231191 0x170c5914a978646)) (q (w 0x27ee0ac89fa9647 0xd5c1cd803d0715 0x2e2626c877c96df 0x1bb25c5c39b0e15) (w 0xa941a34b8d8736 0x6225c8c189171f 0xd5c3f94b938332 0x152c0ce8b40972b))) (q (q (w 0x2e661898188972f 0xa1a5cdc4550851 0x1cc25cec54b172e 0x12dc24a4b9f829a) (w 0x2e8e277849c9743 0xe743aa81790ddd 0x12844034ba58732 0xc440c44ba78fe6)) (q (w 0xeb4208847e9753 0x2eae1ce86fe875b 0x4b25d6c4370df9 0x57c4cc4baf8136) (w 0xcfc2d249998b8e 0x2ec60af8abc867f 0x152c2b982610509 0x2ed6277896a9767))))) (q (q (q (q (w 0x12cc5964bb78aaa 0x2eee27184c49773 0x2ef63f784a11005 0x28425dfc2af0f79) (w 0x115c2164bc18d0e 0x2f0e17e83ae885b 0x2f162e6822516bd 0x146a5e3c3df081d)) (q (w 0x8ac3584bc98892 0x2f2e2a885428d63 0xa0a44dc09f1135 0x130a5e6c23f0aa2) (w 0x8fc2914bcf89ca 0x14962a885248a47 0x137c2d44bd1847e 0x2f5622b842897a7))) (q (q (w 0x150a5ebc53f0de1 0x2f3453e4bd991ce 0x2f6e0c281b70386 0x2f321d3c3a713c5) (w 0x148a4f1ca45036e 0x9dc16e45238aa2 0x85c52141f783ee 0x194e30e865297bb)) (q (w 0xb825efc21b068d 0x1cc0164be181d2 0xb607b80f500e2 0x1772038c4ef10cd) (w 0xb725f1c0cb0192 0x8840fd4be585ca 0xc1c5c3422189d2 0x2e1a5f3c2e305c2)))) (q (q (q (w 0xb725f4c2230452 0x152c5d14beb847e 0x113c0744bed833a 0x171c5844bef8892) (w 0x2fce17e8beb17e3 0x9945fac4e11605 0x2fe65898b3a97ef 0x2925fdc4cb09c1)) (q (w 0x1502205c4050816 0x2c0a5fec23f0472 0x13125ffcbf503c6 0x2eee5dd8c0183c6) (w 0x2e1a601c20d0ddd 0x155414282870336 0x301e0cd849c980b 0x29f2604c38f0715))) (q (q (w 0x11742df4c0b8962 0x1a2607c54f181b 0x269c2bb406986ae 0x11ec0e081089823) (w 0x4262e78177069a 0xa641fd80890bd1 0xcd644983348bd3 0x25bc449c5c10b4d)) (q (w 0x6cc445496f8b82 0xcec236838103ba 0x1a6c02a80570672 0xfcc1f785f50cae) (w 0x271c33586171012 0x222a609c03b0736 0x7740d9836507de 0xcec412846d0702))))))) (q (q (q (q (q (q (w 0x1a6c02a80570672 0x185c40485f50cae 0x77615785428367 0x621b2c5c30969) (w 0x6940e480b900be 0xc842bb850f159e 0xd1c1a285b70b76 0x23242e1822b0962)) (q (w 0x2e626f81888033 0x79c082805d0065 0x62426f850d0b52 0x1e1a019c53d0b86) (w 0x6963db81058b12 0x16ec01985a509b2 0x170c1a383451696 0x20340f844b58032))) (q (q (w 0xd5c01e848f1117 0x1eec3d7818f0902 0x1dc42a285490f6a 0x1edc490857312f6) (w 0x8042e184d90a0a 0x62437c85a50ece 0x203424544818b86 0x3056066873692f7)) (q (w 0x120260bc11b1096 0x89411780191192 0xc7c16e4481896a 0x120429e81889833) (w 0x6625a82250032 0x2e62240c3210505 0x306e00c84b5861e 0x30762a285370ae5)))) (q (q (q (w 0x1e1a60ac0db1829 0x30863dd8c1f8b0a 0x12c460e80190602 0x2e200cc5c31836) (w 0x306e00c82bf0572 0x159c60d833f0a15 0x642e185b30ad2 0xafc15c8b98867f)) (q (w 0x15b42d245678032 0x170c2d245698b86 0xcf423885be9847 0x11fa19ec50b0a12) (w 0x11c62dc83430a06 0x11c41a584770a21 0x15bc4e0833d0b76 0x170c2b385691846))) (q (q (w 0xae405c833f0032 0x124a19ec019057e 0xc0460c433f89ce 0x11de272885e88e3) (w 0x6415c82bf0311 0x142618085a48a07 0x1e4202ec05d03cd 0x1c620f3c5850b02)) (q (w 0xeaa2b3c095010a 0x14442dd834b00ba 0x170c2d2856d0a16 0xc4c112833d0032) (w 0x178a02ecc1b0a06 0x10dc3d8433d831e 0x1baa1d5c7330f66 0x1caa0a8c151029a))))) (q (q (q (q (w 0x1e22068c0d101b6 0x140e389874b010e 0x159c38880870ee5 0x1446592877a8a17) (w 0x159e09e81410dfd 0x15a60f788451095 0xe222b6c30f0691 0x15a22b7c1ef10e6)) (q (w 0x124c4a545e38072 0x1e040c787f090e7 0x306e22e83ea964b 0x308e54780491055) (w 0x2b32612c09504e5 0x7e0f881ed003e 0x2e3a566c3211429 0x5941a54b8f8642))) (q (q (w 0x14ac4ad4c27864a 0x206443a856110a6 0x30a611e89f492b7 0x9d2615c20b0671) (w 0xabc2404c2d846a 0x17262e48b4c8903 0x29ee2e584af14f5 0x46a5a6c04911c9)) (q (w 0xe440a4c2f8092 0x190c3694c318412 0x24a410987a68c87 0x1b4e10e834a8427) (w 0x24a616e827703f1 0xd2a284c5c70a11 0x16ac3734c338446 0xd5c1c54c358b6e)))) (q (q (q (w 0x13641178aa6986f 0x6745a24c3989ca 0x30ee01c811a968b 0x150a2f1c1d10bc5) (w 0x16b426549a99352 0x30fe21e8666987b 0x1f02371c2f10dc5 0x10f43364c418b06)) (q (w 0xffc4c94c438882 0x30fe2208c3e9327 0x7b40f7800b032d 0x1b1c1cc892c988b) (w 0xa3c2ef492d8cb6 0x24b419c428f852e 0x175c3118c44852f 0x11b406388288baf))) (q (q (w 0x24b622287349053 0x1cd2622c0d70ba1 0x31c2184c47819a 0x312e01a81fc9893) (w 0x313618682b712f1 0x313e404869b151d 0x174247ec91f11f9 0x96c0c4491f8122)) (q (w 0x97412d88c898a3 0xc6618c818898a7 0x13f423684cd16b1 0x196c32e86c710d6) (w 0x2416295890496b3 0x2f262ac3fd0cd9 0x2f613182670036 0x462133c8090235)))))) (q (q (q (q (q (w 0x250262bc80905a6 0xb3c08c86150592 0x316626c85c89283 0x1f1a338c4370ce1) (w 0x14dc2d34c5b8b12 0x317e161818898bb 0x1f2a630c3991041 0x20ec4e34c638b0a)) (q (w 0x22f2632c46d0d4a 0xd842544c67881e 0x472247c48b091e 0x34c62244a984da) (w 0x138e27184c8988b 0x122a48fc08b123d 0x24e44294c698906 0x7c249cc18f168e))) (q (q (w 0xc944cc4b478402 0x13642728aa698d7 0x31be285875098db 0x1a4630f86910805) (w 0xa5e176820b052d 0x207c564cac9050d 0xce4430865700fa 0x31ce11d894a98e3)) (q (w 0x8b611682270311 0x31d65a082611685 0x30724fac23b13e9 0x12cc4904a1b9436) (w 0x31de21989189243 0x22f263cc07d0181 0x98c1414c7b87da 0x1244254c7d84ba)))) (q (q (q (w 0x31fe0cc8a829097 0x32060c5807d050d 0xa9c0624c83823a 0x2f60c280bc990b) (w 0xc84255821f1295 0x7ba643c54b055e 0x32263d68209007a 0xcda645c5bd05c1)) (q (w 0x1eb43c18c8d852a 0x324614a877c991f 0x324e2bd857d0fa9 0x1eb464ac57d0f3d) (w 0x15f42bc87d88f5b 0x1f742c18804992f 0x326611f8c97992e 0x242a34cc699046d))) (q (q (w 0x295457d88090466 0x326e1e884629217 0x1a9a64ec90f066d 0x83c0c046a7893e) (w 0xcdc19c828d0522 0x177c10881b2841f 0x30fc10782f505e2 0x1a6c32b846d1886)) (q (w 0x245a107ca551012 0x243c19c42118412 0x11ba178c6a50cbe 0xb9441e42f59056) (w 0x197c41d83390236 0x7ec3b349178b7a 0x328611f87ba993f 0x11b2651c3f50f79))))) (q (q (q (q (w 0xa543b84ca58736 0x32a62de82e2994f 0x24c04680cb0bb5 0x372046c11d0236) (w 0x2952000c0010c12 0x21140f946098092 0x7960f282e0908b 0xd544c98397119d)) (q (w 0x202e405811a919f 0xeec06e860b0d05 0x7f43b340dd80da 0x80401a818b03d6) (w 0x1ae035869883fb 0x76c27a837b09a9 0x143a1bdc59908da 0xc1c17044d58962))) (q (q (w 0x166618182e089eb 0x2024305c3ed1589 0x220616388808d33 0x1d3a562c5bd05b9) (w 0x26344d54cab82ba 0x194c17c4cad812a 0x194e20b896485f3 0x1eda657c03910c1)) (q (w 0x32ce2658cb18af6 0x1fda65ac5790f75 0x15da65bc57b0af2 0x11ac54783ed11a2) (w 0x1efa65cc5b50b5e 0x15f43ba4cbb9966 0x195c4b98732997b 0x31c3b889ab1012)))) (q (q (q (w 0x195c5f28336997f 0x268a5f2c8090466 0x11ac46286a503fa 0x8cc130857507da) (w 0x7f62de85b50b5e 0x1d9a487c5bd121d 0x268e01a8049161a 0x24f630b83331279)) (q (w 0xfbc299c53306f5 0x11b423583970722 0x1b9432b869b0672 0xdea660c6131012) (w 0xfcc1f785750a56 0x1a6c19c846b07da 0x184c40486e50cae 0x32721bdc5b50b5e))) (q (q (w 0x25413888950cae 0x1cda64ec2330b7a 0x1d3a661c72b08be 0x11146614cc582c2) (w 0x24f452a4cc79622 0x24f604a804912e2 0x32e4547818f0429 0x202443a869b04ea)) (q (w 0x2954430863d0c2a 0x2540ea89a30bde 0x2264148828d063a 0x16f46548233121e) (w 0x295210ac053012a 0x9840fe85750d32 0xb8c04a85b50b5e 0x7f62de8215121e))))))))) (q (q (q (q (q (q (q (q (w 0xd541f9839712ed 0x7f4217843a842b 0xfce11f8ca8863b 0x1fea31ecbfd0ae9) (w 0x82465746998996 0x11ac1fa87089347 0x2e345364ca5994a 0x2e2c5364caf8e86)) (q (w 0x32946578445100e 0xe6c1cc87049973 0x332e25881889993 0x6221e9c3d30715) (w 0x32d43df4ccd91ce 0x66410d81f8996b 0xea41fa87fe999f 0x198a668c46d08d6))) (q (q (w 0x191413843a18742 0x1dc464e879a8c8b 0x334e5b787d2993b 0xa4e14980891131) (w 0x214244cc40f0ae9 0x2a643884cd590da 0x24ac38a4a99921a 0x224387490d921a)) (q (w 0x2495c3d10a16 0xf6c036801d001a 0x1a1c4b3811d07b2 0x21c352869b1076) (w 0x3366024811c99af 0x31741214cdb810e 0x337618580fd1452 0x16bc29e82bb0ae9)))) (q (q (q (w 0x22f41214cdf8b6a 0x62466f85af0586 0x114c62e4ce199be 0x160c2c387f699c7) (w 0x339e2c187ba99cb 0x602674c91f1171 0xce414e829b05e6 0x23b2675c20b1082)) (q (w 0x13643fc4ced8516 0x13643814cef8ffe 0xfd45274cf18e0a 0x13343ed86fd0fae) (w 0xac4153818899e7 0x16f418482dc99eb 0x16d467a828499ef 0x161c3f04cf58b7a))) (q (q (w 0x33ee2c187e499f3 0x16f444182dd047e 0xe82441c58d058e 0x11b406c83fd07fe) (w 0x2024435811b08d6 0x195c32e80910116 0xe8601c82111862 0x33f62de8b4902f9)) (q (w 0xc244b7842705c1 0x12c42704cff8b7a 0x33840c480bb0ae6 0x16bc29b823d19fe) (w 0x61c1214d018b6a 0x341629e82429a07 0x1edc683c5810f75 0x16e465d8d011a13))))) (q (q (q (q (w 0x2541ab88aa9a03 0x1ee402483990f6a 0x33841f68acf0ee2 0x16d468084dd09b2) (w 0x1d9c1e884630266 0x2baa455c5b91976 0x2ce41218d018b6a 0x22ae2dc8cbb1156)) (q (w 0x82c19c8a870cb5 0x1fd42c087fc950f 0x16bc66585729673 0x132c6844d0b8b6a) (w 0x32ec687c85d1a1b 0x1312455c8ab0b72 0xc241704d118b72 0x22ac3d94d138b7a))) (q (q (w 0x16f448e48ab8e9e 0x16043ea491d9a02 0x18ca68bc7d91a2b 0xb8a68cc209007a) (w 0x16e465d85bd123a 0x2f4a455c8ab024a 0x32ba48ec5af0612 0x8425e9cca5086e)) (q (w 0x28ee1fa839b1476 0x32963ed87750dfa 0x33bc67882110ef5 0x2f4c352865f0b0e) (w 0x32be27984d9194a 0x161c27e8c9119dd 0x1a7c32f86c70676 0x84c6798bd30d4a)))) (q (q (q (w 0x1d9c2668caf1992 0x1c2414a86f28427 0x243e48783389923 0x16bc657c4530b51) (w 0xcdc1048c9099e7 0x197c67982e50672 0x84c6528bd30d4a 0x161c49842138ece)) (q (w 0x84e2dc82130f3e 0x1f442c384cb0fc1 0x118c0ae81610426 0x16e465d83d10266) (w 0x16f45a442139156 0x2d2645b86169263 0x248e10583991245 0x82c1cc8b591081))) (q (q (w 0x18243ad4c918b5e 0xcdc32b88091246 0x1d3a679c3f5052a 0x117c0638d1b995a) (w 0x16f414a82e10466 0x127c51c4d1d958a 0x347668e87709473 0x195c40486090e9d)) (q (w 0x1482304c295066e 0x18243b84d1f8b6a 0x1d9c3de8d1d05ca 0x10cc42c460988be) (w 0xfd414a8cf3066e 0x33ce099860890b3 0x14d4129817f094d 0x1b3c35b81b50a2a)))))) (q (q (q (q (q (w 0xe641c883530c3e 0x11bc23583bf06ae 0x1a2434d8af507b6 0xfd430a88091032) (w 0x1dbc04a8a55119e 0x33cc3a68aff0f56 0x117c3b3858d0266 0x25c45f28a5482ff)) (q (w 0x1ddc45a8049012a 0x117c0bf87550f42 0x4cc2de88ab0426 0x5fe3b385b91976) (w 0x1b320dac20b1349 0x12410581b5122e 0x187e67d87d08427 0x622367cce51a2d))) (q (q (w 0x8e429f48ab9a26 0x2f962c087b6934b 0x33962dc89cd1a19 0x33ce401858119dd) (w 0xf641ab85150fdd 0x33ee1fa855f07b6 0x6220bfcce502fd 0x6c0604d0d8612)) (q (w 0x345e23184090306 0x1be421a839b10f1 0x1efc43f87b30e9e 0x38c07c8d1700fa) (w 0xb1c099817d15e2 0x3a207cc125018e 0x2a3a68bc169024a 0x2a3a350c1b50d42)))) (q (q (q (w 0x132a539c39914e6 0x345c07c4d1d8b72 0xe5c2994d178ece 0x11ac1e3825106fa) (w 0x3dc19c833708da 0x1a6c2bc857b01ea 0x202430686e50cae 0x1114024811b0c26)) (q (w 0x1f3c3a8873505ee 0x345c22e87c30f3a 0x31c09280f902d2 0x156c3b3817f0266) (w 0x1c2c21a86fc81eb 0x9462de84f481f3 0x824442437d81ea 0x1cd421d82f70736))) (q (q (w 0x1f0c3ce87cf0df6 0xf1e0be846108be 0x1d9c0bf813306fa 0x13d61058a7286fb) (w 0x14ce3eb857d1001 0x186c35246e589ea 0x17c23680c10c37 0x79202fc133071e)) (q (w 0x313c56341e58b7a 0x1e7c57f87310f4e 0x17a372c6e50e9a 0x89c286874f0092) (w 0x1d9c09985b90dca 0x236442d849f02c2 0x5a42da85af0812 0x89e2be87d080bf))))) (q (q (q (q (w 0x10ec02f88858fd2 0x17e0b0816908c6 0x1eba116c22d0a19 0x79402f8a7388ba) (w 0x5fc07a837d1952 0x195c47686f880bf 0xe6c43788ec81eb 0x202408d86ef06fb)) (q (w 0xe6c43b40f581ea 0x3d43a686f70236 0xb843b38af1018e 0x1d8207ac3070b7a) (w 0xdd41a94b5596aa 0x19ec20183890d26 0x19ac30b835f078a 0x20f41cd811b11ae))) (q (q (w 0x16f407a80f916aa 0x1d9c57883070ab6 0x3d618385bd11e2 0x1f0c3f4845d044d) (w 0x2a40ae80f5044f 0x17c145817f0266 0xc1e1cd886e81eb 0x1e7437d843b06f9)) (q (w 0x5f4230845f0f86 0x1d9c0bf813301ea 0x8b207ac05f0516 0x31c1c787c903ca) (w 0x21ac08d846d151e 0x25cc32b865d1012 0x1d4439a84450092 0x16e42d7879d0f9e)))) (q (q (q (w 0x33c3eb422d830e 0x16d41f343538e7e 0x8b60998767045a 0x238c024880b12e5) (w 0x1d543d0873908ba 0x58411687c30fd2 0x2ec05980f502d2 0x5fc099805f0516)) (q (w 0x15f437e405f8ece 0x2e2c05dc39b0167 0x3d6404869b08da 0x8b62de830313dd) (w 0x127c27a8ccb0a65 0x46c063822d0ece 0x15f43a940f581ea 0x2bc407a822d8ec2))) (q (q (w 0x17b434940f58ece 0x1a6c20181a7002a 0xd7c0c485f50cf6 0x235c30b8809078a) (w 0x4cc063811b0cd6 0x31e44d140158736 0x6241728103038e 0x16f44bf801505c2)) (q (w 0x2d5410481330152 0x2bc42ad80f501f2 0x16d442d84090aea 0x1d9c099815d0b5e) (w 0xaec62f40158f36 0x5fc231801501eb 0x7c200ac15d00be 0x179c41d88ed0952))))))) (q (q (q (q (q (q (w 0x1a42081c2090cbe 0xdd421e82bb86be 0xe241c5846d08de 0xe6c081867f0d4a) (w 0x1dcc3e787510df6 0x2a400a845d0f3a 0x2bc42ad817f0266 0xf1c3d9876702ba)) (q (w 0x563b3817f0266 0x12c40748a4d0311 0x216c2ba849f0dca 0x10242de85b50b5e) (w 0x29cc231843b01ea 0x540b481610f66 0x1d9c0bf813300be 0x1f3c2be87c0802b))) (q (q (w 0x3d614a83a080bf 0x1a94170883b14a5 0xdf62de8cc908da 0x2ca1d0c6671551) (w 0x2ec23686a50206 0x3d438540b3997a 0x2cc40387dd0f06 0x2059caf1045a)) (q (w 0xe2468c811b004e 0x165c04580911012 0x40c61886570cfe 0x1f6c3ba82950422) (w 0x26ea05dc39b086a 0xf1e08180f58cfe 0xe6c05d87dd0f06 0x1eb405980f916aa)))) (q (q (q (w 0x3b4442846115e2 0x4cc02f846102fa 0x346401385dc80bf 0x264c23685971886) (w 0x1a9404580910712 0x40c1cd8c310cfe 0x1bec3e688af15e2 0x1e743b987cf0ea2)) (q (w 0x17c22e845f0f86 0xe4433140278266 0x11b406480cb0122 0x2024435811b023a) (w 0x195c32e83fd07fe 0x25cc22289a100bf 0x1f3445787350092 0x1e743b987cf0ea2))) (q (q (w 0x268402f89728167 0x15f43ed8737052a 0x2a7a02fccbd0092 0x81c05dc2ef0722) (w 0x264c236846b0406 0x195c34d833b191e 0x1d1414a8ac71012 0x17c40387dd0f06)) (q (w 0x10ec3d6822d0092 0x58411380b308ba 0x4cc00a802702d2 0x563b3817f058e) (w 0x11b2013ccfd08c5 0x1cd43e0843705e2 0x9c0ae845f024a 0x1e7437d839b0412))))) (q (q (q (q (w 0x1d9c0bf81330b7a 0x40c54d4027802a 0x6ac17c405f8736 0x7bc0f8824f03ae) (w 0x197c2f388ed0672 0xe6c104846d0d4a 0x75c17c40b38de6 0xdd41e282ba8193)) (q (w 0x1a941c4838b08de 0x89e1cd81030cfe 0xb72178c30b1915 0x5f418582f119ba) (w 0x16f42d7802708c2 0x24142d24027802a 0xe3c3818cf10d2e 0x1a9436f846d0b0e))) (q (q (w 0x127438042f189e6 0x924429818b031e 0xcdc101820705f2 0xbc432f864d0676) (w 0x17c38486fd052a 0xb1c2dc85b50166 0x16bc18580ed0b1a 0x46c21183888167)) (q (w 0x1a9434d883b0dd2 0x1e7c37b839b08da 0x24c4185837d0166 0xc1c10840b38ece) (w 0x1d343a4875f0dde 0x2ce3b38af10166 0xf141af8419088d 0xe241c5846f06ea)))) (q (q (q (w 0xe6c081867f0d4a 0x161c67842f18b1a 0x1c2437e82951922 0x16bc21985a905e2) (w 0x14440da8b8885e3 0xc1e266867f0d9a 0x7bc14e829b0191 0x197c2f388ed0672)) (q (w 0xe6c10483070193 0xbc437987750f02 0x16bc21985a90b1a 0x20ec20e811a85e3) (w 0x1bdc1cd83c581ea 0x3d2178c2f10f3e 0x1bbc108839b0cbe 0x1d343a4875f0ea6))) (q (q (w 0xc2c49880b305e2 0x4cc0be8af101da 0x842059c767058e 0x1bec3e6839b19aa) (w 0x118422f879d0ee6 0x5fc09980270166 0x9e3d980150ece 0x7a059c6110cad)) (q (w 0x22c048826d0bce 0xe642368c230d4a 0x46c2668b48803f 0x7c21980f30b52) (w 0x2d6414682910672 0xe6402485af1922 0x340c67b401f8416 0x16f467082dc8117)))))) (q (q (q (q (q (w 0x22f404542f18812 0x10242d78c910516 0x1f5c2c387f48117 0x12a6229891c8807) (w 0x14ce3cf85870f49 0x347425484030116 0xb8a045c45d05e2 0xc2467085bd01d2)) (q (w 0x1ebc22e84090116 0x1ecc0b081690266 0x16f4059833a8117 0xbc61c88c548167) (w 0x264c236846b17c6 0x1974404886b0236 0x10fc33645ed8cae 0xbc423546118886))) (q (q (w 0x2ec23542f188da 0x81c19b899308da 0x2cc32b869b0406 0x46c21b82951012) (w 0x1df41a987d70ffe 0xf9a05dc0490e7e 0x1364657469187da 0x16f45f046938b5e)) (q (w 0x12fc57446e588ba 0x6d4547841b099a 0x1b1c435811b15fa 0x196c32e88090dd2) (w 0x82c19c86330cae 0x22e20dac0490b72 0x11b4235839107fa 0x1cdc06c841d123e)))) (q (q (q (w 0x18442f6441b9326 0x24420d80cb0bba 0x46c08e899300ce 0x195c32e880910d6) (w 0x1dc420dc295066e 0x1e6c3a780490f7a 0x1d9c22e86e505ca 0x1f8c34987e0897f)) (q (w 0xcdc420858705ca 0x12408d88090cae 0x1d5445a87d1019e 0x117425f87a10e72) (w 0x5a40b0808b0f5e 0x4cc3b38015004e 0x10cc236401582fe 0x22e04f83e6804f))) (q (q (w 0x5fc3d7465b8812 0x542da865b02ff 0x1a944c982f08cb7 0x2cc14e89170bbe) (w 0x12417282ef05e6 0x207c00781f085e3 0xce443086570bda 0x199a178c04905e2)) (q (w 0x1a6c4c945ed8722 0x2aa408d86671012 0x110c02482ef01e6 0x326444d46e5887e) (w 0x1e7622e85bd0516 0xcd40c58947192d 0x11743ce80b305ca 0xcd62308af1013e))))) (q (q (q (q (w 0x1c2a3cec5bd17d5 0xcd410486fd0afa 0x11843a7876708ba 0x1eb62c386fc866b) (w 0x11b4581839b19e2 0x226c352823f0472 0x16bc059828b122e 0x1c1a405c45d0b7a)) (q (w 0x21be37e883d8b06 0xdf4279880b0412 0x1184578879d08ba 0x269444d437d8ece) (w 0x137c3b544f38b7a 0xac415380b30312 0x16a42d384f30516 0x2bc43ce837d0866))) (q (q (w 0x1d9c18585af08c2 0x32610480c886fb 0xdf6230837d0e9d 0xcd41be88830fa1) (w 0x117432d80150266 0xcd60bf846102fa 0x29621bec45d1929 0x160c08d87a9018e)) (q (w 0x13ce2de86a51076 0x218c279869108dd 0x1d343cf839b06fa 0x2bc419a87a10dee) (w 0xb1c09985b502fa 0x27c22e84610ece 0x99a19ac01502fe 0xcdc6548657018e)))) (q (q (q (w 0x1e7444d82e50516 0x1fa21bec5bd047e 0x325a279c7e50af2 0x8b422e804906fa) (w 0x33d21bec45d08c2 0x27c11f879d0612 0x1f643498d148def 0x6f45918d149017)) (q (w 0x33d45c382b1050e 0x82c3eb880b0612 0x1cdc3ec82f10402 0x1d02178c5bd0b6a) (w 0x1a4c3fb480b8b06 0x160c2c38a8f0ffa 0x202c56388090d36 0x2c8c3fb46938092))) (q (q (w 0x6dc2c185870ffa 0x2e1c1588287037a 0xb9418481b519ea 0x16f42da82f10d26) (w 0x117404f86f70756 0x1ef437b861f05e3 0x33d230fc76708ba 0x160c3ae4693970e)) (q (w 0xdf430f87530dee 0x118432d87670266 0x5a400a817f08ba 0x8044e9461f866a) (w 0x7c43d2838f0f4e 0x62c2c3846d151e 0x251c31b869b19ea 0x1ea430b8809047e)))))))) (q (q (q (q (q (q (q (w 0x1e7c2c18ac7086e 0x1e84398874d15fe 0x27c19a81690c3e 0x1d9c0bf846108ba) (w 0x4cc2dc85af002a 0xbb404a89a2802b 0x1fa43bb86ff0f1a 0xcd614681b282ff)) (q (w 0x2541cd8215041d 0x1db437a8799041f 0x322416689a28c3f 0x185c2bf86370e16) (w 0x43c578809514aa 0x196c2bf87828cb7 0x43c0bf8af10c3e 0x15f43c5417f8f5e))) (q (q (w 0x187e3a5879908be 0x162c32dc57f0fb9 0x1bdc22f8b5a8def 0x1ea62bf87e88f3f) (w 0x4cc0bf879f0c3d 0x82419a8c3082ff 0x1bd404a8a550736 0x43c578876d0f1a)) (q (w 0x187e16681ee866b 0x1c1a405c2091346 0x161431b880b15da 0x2bc404a8a550c2e) (w 0x2a1c3be4863821e 0x168c48c82e5099a 0x1dec3bf853718ba 0x16bc43185890b0a)))) (q (q (q (w 0x218c3bb4883889a 0x118c0be83351106 0x5fc3d78133021e 0x160c576879490c7) (w 0x220e3a5845f0f16 0x162c2c28aed0fb1 0x22be2c586fc910b 0x220c442845f0e9d)) (q (w 0x543b3817f10c6 0x218e2c587d082ff 0x1232441c75508be 0x2d5c61b48859116) (w 0x195c4f448b9831e 0x4742bd880906f6 0x254024844505ee 0x1db43a587990e5e))) (q (q (w 0x23444f887f291c7 0x15fc2c4869891e3 0x238e47186998b72 0x1e3c30884ab1821) (w 0x6340c7828b0bbe 0x16d42d788e5102a 0x11b44ba878e8957 0x177c6128611031e)) (q (w 0x12ac10082070666 0xbbc179801f0f26 0x21d404a821505ca 0x2954404869b0c2a) (w 0xfbc4ce401f8092 0x177c308846b08da 0xcdc1018207051a 0x195c34d801f10c2))))) (q (q (q (q (w 0x25452a82151012 0x1db43a5872f0092 0xb34164893c803f 0xfbe57687408593) (w 0x132c4518c7b0fed 0x228e2dc85af06ae 0x1ff2482caed0fdd 0x24164828aed18b2)) (q (w 0xfbc06688a30f6e 0xcdc100820b0516 0x202432b82c910c2 0x12452a85890b0a) (w 0x30da1f7c74f012a 0x1dec4828c6d071e 0x82c3be85890b0a 0x19ec32b83390402))) (q (q (w 0x33408d86171012 0x1d24396804905d6 0x4cc471801f07de 0x7e0b081690ece) (w 0x1ddc3c683ef0d31 0x5a43b38133003e 0x543d7817f02c2 0x1c241648c8c803f)) (q (w 0x202431b86571016 0x2bc404a8a550c2e 0xb3c68c417f821e 0x1bcc458866b05aa) (w 0x4cc19a817f0eee 0x28ec3aa417f8f5e 0x1bd219ac75f0dde 0x197c2c587970422)))) (q (q (q (w 0x8466528bd30d4a 0x8441f7c8630f19 0x4cc19a815d08be 0x1cb44f687748423) (w 0x22c40ae845f0412 0x1ddc3b687490de6 0x1ebc3b3817f0422 0x17620bfc01f002a)) (q (w 0x158c57a821180de 0x80c10388190d12 0x295440a8afb0c2a 0x1e5c02483f5052a) (w 0x246c19b4335812a 0x295416488090cae 0x23fa164c3350092 0x12457d894118ae))) (q (q (w 0x25416488b50f1a 0xcd62ef86108593 0x11ac14e829b0406 0x195c34d83370672) (w 0x334467811b1012 0x22c4396804905d6 0xb243bb876d0f02 0x31dc3ac42c98f5e)) (q (w 0x2164435858908d6 0x225c3b0865d0a56 0xfd414a89a1066e 0x1d543a4874b05d6) (w 0x584164872b0ebe 0x16bc00f817f02d2 0x543d787670266 0x5fe3748b6e803f)))))) (q (q (q (q (q (w 0x1e1a00fc01f0f35 0x230c23642c9802a 0x1e2c14384370316 0x57422f81270e5e) (w 0x1a6609985bd0b6a 0x209423583970c21 0x1b862f2886b0dc2 0xbbc17981ab0545)) (q (w 0x197419c833b03e2 0xc64019480b8c72 0x15dc2ba8cdf0962 0x16d42d782b50b72) (w 0xc661678c128067 0x31c417682e70e16 0xad409985bd0b6a 0x1c2a176c10f15e2))) (q (q (w 0xbb410488598afe 0x16d40248c7085db 0x622431c8a90b7a 0x143c26d84b118e6) (w 0x121461b838f0a1a 0x16f42dc85b50b5e 0x46c30b867b11e2 0x200440287fb019a)) (q (w 0x15fc2c285890e8a 0x218c100820b0092 0xad409982ed02d2 0xc6438342ed8ece) (w 0x161417282e718ba 0x16f42da85af18e2 0x622173c10f15e2 0x15ac449896f062e)))) (q (q (q (w 0x1dac01983650962 0x5f422682e70402 0x118c15a81330b72 0xb241768767021e) (w 0x236a019c7af003e 0x124638858515d6 0xb9e2da82b50b7a 0x8ec219896f0311)) (q (w 0xa1c142846b037a 0x20241f680b50d36 0x46c45e8537183a 0x4cc2de8af70ffa) (w 0x43c2da85af056a 0x8ec4b78d0a862f 0x2d423582850866 0x16f445e853707da))) (q (q (w 0x16d42d782b50266 0xe3c61b87ee8633 0x1fdc26c8c6d0b92 0x202433d869b0632) (w 0x291c60e43198c2e 0x33403e8741050e 0xc5c18c811b023a 0x82c02485850b12)) (q (w 0xcc0b482e70402 0x1d9c09985bd05da 0x7c15a80150f5e 0xce16485b50b5e) (w 0x22f440583ed147d 0x1f64104839b007a 0x57422f8cc30dfa 0x16bc2c585850e9e))))) (q (q (q (q (w 0x156c13581330152 0xb2401982b50f3e 0xcc6628767003e 0x66c54140338f66) (w 0xb261fa89ec856b 0x18cc32b82d504cd 0xa2c64042678672 0x20ec47681f1023a)) (q (w 0x2094352865f0bce 0x1cbc0b486f50736 0x4cc2de85b514ca 0x20ec04642e78092) (w 0xa6c3528aa9011b 0x1cbc22289a108d6 0xb9c10486f502d2 0xb9e02483f50266))) (q (q (w 0x3b441280c90d49 0x4cc37a817d0736 0x11aa064c049021e 0xa1c308807d1056) (w 0xa2c14e818b0bbe 0xcec0f882ef05e6 0xa762de85b50672 0x143c1ab86e91811)) (q (w 0x1adc24f84a70d36 0x1b942f7856508d6 0x16e42d782ef0666 0x12437086dd119e) (w 0x80c105820107ea 0x23435242ed840e 0x2aa42ef861108d6 0x1e4c17683370536)))) (q (q (q (w 0xa741058203040e 0x1cbc370865d0c72 0x233c17380c902d2 0x4cc3cb83f50092) (w 0x18dc30f408d8f5e 0xb3c08d429d8c2e 0x43c578829d853a 0x43c578813304ce)) (q (w 0x127c1c789b885cf 0x24645918c6d0a56 0x1c2c22685890e06 0x1dac38483f50afe) (w 0x5f417382010412 0x43c23187af0266 0x1d9c00f8033011a 0x12414e42e7802a))) (q (q (w 0xa740248266853b 0x46c3538b2284cf 0x1242c482cf0e7a 0xccc3a1873f07ea) (w 0x82c10088a905d6 0xa6c19a846a853b 0x197440483370d36 0x233c06686e10236)) (q (w 0x1cf2176c3f50e8a 0xe8218bc73f18da 0xde44678317087e 0x11ac412829b071e) (w 0x202432b869b066e 0xc661fa820b0402 0x2a8c412829b06b5 0x33418b8c45071e))))))) (q (q (q (q (q (q (w 0xc6408e811b0126 0xfd42bf858905da 0x81c14e80490f7a 0x99c100820b0406) (w 0x4cc04682e702d2 0x7c00a87af0ece 0x33b2046c7b30066 0xf435286990cbe)) (q (w 0x1bd45e982090736 0x57422f81610f16 0x1bf2049c1330e96 0x57638486ed0592) (w 0x99e3ed86710e85 0x162c32f8ad51985 0xe6c13388510d4a 0x32ac0be845f02ba))) (q (q (w 0x7c019808d0126 0x57600a87670f5e 0x1d6c129838f1469 0x21ac491899308de) (w 0x10cc221843f1032 0x1d842c286590cba 0x15fc19c88c50eb2 0x1d7c175858907ea)) (q (w 0x5740b481610e56 0x23404981330b5e 0x1d9c3d7801f0066 0x117c457415d802a) (w 0x5741048cc50dde 0x543d787670126 0x7e0468033003e 0x23400f88830f19)))) (q (q (q (w 0x217a00fc79b002a 0x89c02f40338b72 0x24e2ad80a9011b 0x1024049808b0ed9) (w 0x17a049c3d10b6a 0x3220aec39b078e 0x1db404f857d0d22 0x1bd4049879702ba)) (q (w 0x117409985b50f16 0x232049c46115e2 0xc1c263408d8ab6 0x212c2f1883b0ef6) (w 0xe6c37b808d0eea 0x22bc05485b90412 0x1184578845d07a2 0x1d9c2da84090116))) (q (q (w 0x3261fe8446811b 0xe244c9882506ea 0x17c081867f0d4a 0x5761cd87db0eea) (w 0xc400285eb0be1 0x1540f8846d0702 0x17d431b869b00ae 0x185c40481cf0396)) (q (w 0x36c42585690cd6 0xe6c37b858d02ba 0x2bc422e88af0412 0xa2c143400588c2) (w 0x7c447680318316 0x185c40486370cae 0x20941c080c882bb 0x15602a899308da))))) (q (q (q (q (w 0x185c40485f50d36 0x21ac02a40c98736 0x7ba02ac39b0bee 0x197431c83390596) (w 0x1634064811b00aa 0x15610487db0cb6 0x82402a815d1095 0xcea02ac5bd0b6a)) (q (w 0x22ba018c1f10062 0x234002809f00aa 0x117409980a90126 0x3b400a876715e2) (w 0xfbc00f846102fa 0x1600f845d002a 0x75c127826d0955 0x7bc0f8833b0672))) (q (q (w 0x804636887a80ab 0x185c31b8055011b 0x1a6c236838f0cae 0x202a02acac71012) (w 0x2a42ad8055011a 0x1a6c236838f0bca 0x2ac202acac71012 0xcec19c81d7049e)) (q (w 0x1e64636820103de 0x1e5c1fe857d0cda 0xe441cb879300aa 0x11ac5478791071e) (w 0x195c34d858708da 0x2b1c30b88090c6e 0x1e2c39780491642 0x1f6445e87dc80ab)))) (q (q (q (w 0xcdc14585850afe 0x195c2d7873705d6 0x12460b88090812 0x2363b3858b08ba) (w 0x3dc0e78391005d 0x17cc30882d708da 0x226c55485df0466 0x80c103828b0536)) (q (w 0x106c19c83370eea 0x1cdc4c982eb019a 0x194430685bd0fb6 0x202434d86570c26) (w 0x162c22e8049182e 0x1d9c0998055011a 0x14c00f845d002a 0x1d3c3d9800502d2))) (q (q (w 0x163cd801f08c2 0x1dd200ac5b512d1 0x16a200fc7c1012a 0x340c0c4402f89b2) (w 0x2365768055958a 0x119c2bb849f09fd 0x24e2da85af07da 0x24a064cc5d00a9)) (q (w 0x337c04640f78d9a 0x194a046c5af14de 0x8f4562415d883a 0x165c2c7889682d3) (w 0x20ec343842082fb 0x11aa0e5c6a50d36 0x252a0aec1cb02ba 0x16f451841cb970e)))))) (q (q (q (q (q (w 0x1ebc10787be844f 0x83e0a386f90ee2 0x94e1c582bb1049 0x24c43b38049041d) (w 0x622107c10f08c6 0x1662128c0e304a2 0x12c43f642678b7a 0x62c0c781c9095e)) (q (w 0x243c100820b126e 0x185440488750cae 0x51c2de809514aa 0x9440e4c0170ee2) (w 0x1ebc071804904ce 0x242c3b842518ece 0x1ebc02481470b7a 0x38c3b382510516))) (q (q (w 0x15ec61f8cc084a3 0xa344038aa90af2 0x202432b8337052a 0x25452a821510c2) (w 0x2bea133c049028e 0xb7c48782330666 0x99c40482e50cae 0x1240a385bd14aa)) (q (w 0x15e44db877e84cf 0x1d9c2da82670f06 0x118c128893101c6 0x83e10787af021e) (w 0x89e07182270311 0x32d2128c2090df1 0x24c40718ca9047e 0x83e0878463041e)))) (q (q (q (w 0x6ac151805f0dd9 0x93c0eb82f70b2e 0x2cc0f7833903e2 0xdea0ebc049028e) (w 0x51c376844505ee 0xce417281d684cf 0x51c2bd82670412 0x195c30b86370ab6)) (q (w 0x93c19c41d79012 0x2e2c10488ed0366 0x195c02481470e16 0x16bc06441b39012) (w 0x94419c40c99452 0x75c0d980c905ca 0x109c08d88090cae 0x99e0a38049018e))) (q (q (w 0x824236886b1015 0x1cb43798aaf088a 0x1240a381d714aa 0x2543b841d78ab6) (w 0xb940a3886104db 0x99c64582510537 0x28aa128c7670092 0x99e2de85af18ba)) (q (w 0x12c40198c1d1a11 0x99c17283390ed6 0x46c40481b30cae 0x51c2d780c7084e) (w 0x99e0c287670092 0x1dac38584b106c9 0xa762dc82010412 0x1cb455783d30dc1))))) (q (q (q (q (w 0x195c32e80950dd2 0x322c172833910c2 0x75c1288267053a 0x51c3b380490152) (w 0x32417b81b283af 0xcdc47682e50dda 0x109c08d88090cae 0x6ce0248147018e)) (q (w 0x8cc1048afb0de5 0x51c2de82df0166 0x1bcc4048a5484a3 0xa6c19b82090cae) (w 0xb0c0d9825105ca 0x1240a381d70516 0x10fc12941b38ece 0x17c33f86a50886))) (q (q (w 0x1dcc39a839b0206 0x51c05481b30df6 0x43c23187670092 0x32ca02fc55b041e) (w 0x3243df41038b72 0x16e468741b3884e 0x6ce0d982d90f7e 0x1ea0ebc2431589)) (q (w 0x6cc00b8185014e 0x43c23180050206 0xe8200bc05f041e 0xcdc220843d051a) (w 0x20242bd865706f6 0x25452a821510c2 0xb943b88049028e 0x10cc0fe407b9916)))) (q (q (w 0xc1468640a7863a 0x16e405387828207 0x72408140a7828e 0x5c03d8c8b014e) (w 0x17c10787670092 0x1e0c47d8afa802f 0xcdc17280c9197e 0x109c08d88090cae)) (q (w 0x17e0a385bd018e 0x17c0a38c9d1951 0x12400b828b0586 0x83c08784630ece) (w 0x178f5e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27202970889757340920266758),(2,8265145753303577272473),(4,2312474501305282226790736279035974),(9,693282995252667918627511648273),(10,133605629583543),(11,2776747707274395035569670606308889148671926303),(12,1139547611097211064),(15,8043744286519219970071),(19,1585388571379499040),(20,126033247002113479417102347),(22,47189459980612944594928172468646584326),(23,9445872508951938695356),(24,435611613005585348834451548376439198056462),(25,139104396075231),(27,1504258905759424519),(42,73148240181321486027882664),(44,23386702588924905262691016230517770023536526827670),(46,139104932995265),(52,6937411062853300212682059015684176),(53,34456525915544701768908806),(56,9445773419313433657519),(69,1108004270018846873),(70,5132066193687131040118149794414745),(73,7464543295687782189684280290648112),(86,47525417885100442990887960881211252750),(89,4523442863588774203465064826265614),(92,1139543212782157992),(93,185597556913118539586374841411578561966791405112393759),(94,6973684499365963677840),(98,65288783476248604570755208),(104,711654509138894875),(110,282277532887434866873424109578),(122,1945606172422307854),(123,8762617510321489096816904372953136),(124,9298140877039728304144),(127,348489025130934597170201438136351918858384),(129,139100906021032),(130,1523819),(132,557140121031272474660364951705),(134,76472638611294281631244428),(139,255042247670697459528776204305),(168,684626314707345437),(174,29319808829440770737168406),(180,1094497317615526069),(182,725165861937872960),(190,37783396393906147640672288),(191,15237474528977861599249),(192,222104838832168),(210,1917114),(214,1058448728514674830),(218,4523517117627184295570631175700511),(229,4990042272347258541958879012815016),(235,8929228537758970462388),(238,623996137703724874511435595954),(242,1067475719784079514),(243,15704998003),(251,470474041341881942148440776846),(264,4316911943906366947368),(265,4523440365345154574481145895059487),(266,436896997509955606),(268,9335169526511208620205),(272,1085471975546167438),(275,67405694959693608449802397),(278,138553096126494),(310,100061396852759),(324,609139647826851840417896710294),(327,1842038771873669164),(329,26296534923593984359268377),(331,309519165923789298674753200160),(346,4990071995299801731607617504444585),(376,189337539603044236599420326151620473761038143867584543),(378,29319698112917294823948302),(380,37478951172067865624117276),(414,31435871654542306642878486),(415,135256105353447),(418,869298094524989600),(423,1080963972637270070),(425,8855419025868774957083),(438,3357699280217485934598),(446,5111719406364404937250046657028128),(451,1616854395612930118),(457,1008906933858443360),(467,309519165997517736970058792977),(469,123159933321309),(470,5192910949338164388774541834518672),(471,869298644482097320),(474,12618090910408166268950),(482,3431504269258680164366),(487,127243722573444371188432916),(505,1094497317548384410),(513,131957100593264),(517,1121520016837296279),(534,123709823869082),(541,1135030266030686301),(557,1135007723425087518),(568,139101174456498),(571,16980517099),(576,9187586540330844307622),(580,15237528576022754820183),(583,891425031574052344718489354278),(596,626470505924179968104833851548),(602,139101174472872),(607,337597164577146950569816996908290915704864),(616,2535581006945450583438105581576206),(617,911201249501538615169668218928),(618,77380440019383340577980585),(619,61147003124512628533347499552801423432),(625,138554573152428),(633,138554707279968),(634,34155991763780351524462624),(636,9445840982104406974639),(641,7896044219949998620695),(643,130307833077937),(644,1139544861982597307),(645,963870386016215063),(648,100953939833753197487767566),(652,93696068076206599713513494),(653,1139540462862344379),(657,9298276039460415545527),(658,134156727541938),(665,128657491755072),(673,9298276041113441042610),(675,9445854492903893352638),(686,1020099166546597742856454406176),(691,1008885483583037465),(694,77380587377136758250971296),(695,2951812344557387202574),(696,633901471628336989659062911192),(713,34155733468797935313698830),(721,1139547611231781084),(744,213856219643910),(745,1860017436120989718),(746,216055242899462),(747,6125540256393235927987932551790632),(748,4316799350066922192914),(749,222652312666118),(750,224851335921670),(752,1508763056686546982),(754,3514655),(755,3547439),(756,4464580488031405129753),(758,1824011181036806216),(764,3547409),(769,3449113),(770,3514649),(771,3547417),(772,5030589769158724070676833547853856),(773,1855602349998571552),(775,3547421),(776,1837521980522823709),(780,128105185640615),(781,1589853683737419790),(782,220455571390504),(784,3187043),(785,3186983),(786,9445827471305524887735),(787,3219787),(790,3350823),(792,34155733468806181718056986),(794,1400645325454360590),(795,3481903),(797,1508754259519782934),(798,5192920855579336502164312911438003),(800,1819518576525467666),(801,3055923),(802,1589801458478759958),(803,1121520015226888345),(806,3547447),(807,122060220588182),(810,1139544861244612796),(815,3547457),(816,100957481266341228285886534),(817,3099395317538511470598),(818,3318099),(819,222656742391880),(820,8523265060698026549423),(821,436897544447148049),(822,224306009833544),(825,3579060201952221806617),(827,3023183),(829,3481935),(830,3514703),(832,1824024375511933004),(834,65893467778524845880623260),(835,3383639),(836,3449175),(838,3514711),(841,67404514350052444946505878),(843,1139543212648366288),(848,34156139337732941200875552),(849,4464634531228745654297),(854,3383655),(855,2941263),(856,77380144655278989490184361),(862,11142297321521979711530),(863,33853797224871843798024232),(864,86441553801710807428620317),(867,3481969),(868,4169297444625050714129),(871,16242262234),(872,5829873742162616893457),(873,77378373754336014106886289),(874,9445827472955396571326),(876,3088737),(877,7010609527555859144861),(881,1842040971433844776),(883,77378373754327766763020433),(884,3383631),(888,9445872510601608528045),(891,16913219643),(931,6125877031094990638814669377503262),(946,11142049619144025038865),(948,8264925050529462878257),(974,1094497317615526071),(980,138553498271803),(982,119856431980560),(1028,3383583),(1030,2941231),(1031,9150621011627119288416),(1032,3088695),(1033,9150666047626010296409),(1034,19647110820264355939139598),(1035,855786745483468827),(1036,3449209),(1037,299615645461891771489036132384),(1038,8264979067335235330075),(1039,3383599),(1040,299615645461932312132019552281),(1041,36574286124865180886564896),(1043,13872496542763753201752),(1044,46849454592792328503812110),(1046,1117027963626176743),(1047,9335160517662149714107),(1048,36573843430029008950460454),(1049,8855148803293056737310),(1050,1914087023150120998),(1051,792359005730142069743468085280),(1052,1589837196700614712),(1053,3547423),(1054,133050571382800),(1055,86445206711973532051693582),(1056,11806425149669892284448),(1057,8855419025868775497821),(1058,1292558934397468686),(1059,12987016787981636935697),(1060,15705260218),(1061,10551947470166701637663),(1062,8855198355534348337206),(1063,16712097970),(1065,11437526296992653131814),(1066,36574286124867380446691360),(1067,77378373754334915065176224),(1068,138548129259536),(1069,77380440041898040649777305),(1070,139104933011634),(1071,139104396099819),(1072,19647258394216945615552526),(1074,869296444452176025),(1075,9445804949459097542846),(1076,67103315944335515105566862),(1077,3514721),(1078,2892097),(1079,133055537872912),(1080,77380144655278989221634208),(1081,4990062092081718894461326258978984),(1082,3449143),(1083,1292586425543950368),(1084,240188175866838093827227697166),(1086,138553096355898),(1087,86322065391674),(1088,138551015743643),(1090,31435871654537908059422734),(1091,9298010295745849467036),(1092,5192920838652308857113610638590108),(1093,1616818657659502606),(1094,9335043399330678808736),(1095,106115288629401),(1096,133605361385687),(1098,3383607),(1099,36574286084320138514333728),(1100,633900564823282797148319973528),(1102,1292563332980850710),(1103,1292563883072208918),(1104,36573216146123571549315086),(1106,3088727),(1107,2547999),(1109,9335056906830354907290),(1110,77380587377136757646925984),(1111,119856431587344),(1112,9150593984536427307062),(1113,2892119),(1115,1914091971287842864),(1116,31133049948863736691679246),(1117,633901771793504321392531013792),(1118,9445872513350522044600),(1119,106115422896301),(1120,7121267458605139001480),(1122,29319845722916825407553568),(1123,102815008776282),(1124,1085473625686343855),(1125,111230030526305587991805976),(1126,1508759207389298720),(1128,9298280537558256320614),(1129,77380587593311190034784416),(1130,195164521971718),(1131,2951794321361710825489),(1132,12013764757),(1134,26599578080260235488075790),(1135,7121298999197371179162),(1136,13208413754460270542886),(1138,14508844000472858901004302),(1139,106115422937269),(1140,130857655836845),(1141,1116994424628682904),(1143,135804183306390),(1145,7121298999197841113265),(1146,67102393467518591576514710),(1147,67103315944334965215543449),(1148,8486484158686758821927),(1149,104466222637107),(1150,5111756537009870926571554578071694),(1152,5192910935131994583077511188709528),(1153,1918659564040838266886),(1155,13872496542762679066649),(1156,135797337145398),(1158,1116998270905163831),(1160,13872496542762075086873),(1161,15973834861),(1162,77380144857966263905157264),(1164,1139544862318485724),(1165,136352327213111),(1166,9335137991417541386413),(1168,76473745650164369345388712),(1170,8264825944947636494359),(1171,9445872510600199282875),(1172,589316889613090752299999297711),(1173,6715326495140123959319),(1174,7895909093815544946774),(1175,3449191),(1176,1139533315969605789),(1177,1657454962584191024),(1178,13872496542762007986201),(1180,299615645646426766220475121711),(1181,77380440041889242476322985),(1183,609136019573621941037566320790),(1185,9445602264933125718176),(1186,1121531562246783191),(1187,1094477526070509718),(1188,1094479175606526106),(1189,609136019573626447386241253544),(1190,72241804093543345127047342),(1191,106115422855322),(1192,1076466426163077280),(1193,139103322226907),(1194,8486466091509342396455),(1195,8043744272225300602907),(1196,12987016787981636993041),(1197,8539503583083389777641702368403494),(1198,12986944727638752886809),(1199,1139516821147066461),(1200,6715398548333900587023),(1201,15839617255),(1202,26599578134303431016529942),(1203,10551929440923711389721),(1205,1108016365720494255),(1206,3357685765020355543046),(1208,16926990841650492131688462),(1211,29319698144468883111936022),(1212,77378373754336014710841497),(1213,1364647868610920486),(1214,47691247242401429464263490322118737945),(1215,134702926618805),(1216,1292586425275514912),(1217,29319698112917294823981070),(1218,9076798002144061350041),(1219,74355948497810652570984617),(1220,9445840982104406974647),(1221,5756068777307792465944),(1222,1292563883072307222),(1223,29319698112917294823981078),(1224,1657386792527921249),(1225,1585333595798052896),(1226,77378373754333814680977553),(1227,126455716888743),(1228,9334921800491069595805),(1229,77378373754335464955027609),(1231,106115490078874),(1235,1585386372356341792),(1236,41875712513946505669041804292828577966),(1237,10551929453568162258970),(1238,37481017459623294560436276),(1239,136905506611381),(1240,131957033582759),(1241,29319845722928921377816598),(1242,1117015867790123191),(1243,138555110113523),(1246,11437373169657520209951),(1247,34155991790804699544371238),(1248,1139540463198109884),(1249,1139543212715376828),(1250,36574286084320138514137113),(1251,1288047087694594065),(1252,1121530462130938039),(1253,14698602650),(1254,16308986039),(1255,9445827471305524863159),(1256,26599578134303431016529945),(1258,9445602264933594505265),(1259,1108007568621101079),(1260,12618009843415447429145),(1261,68461732787898108778399429138489737248),(1262,6957500395825312273116320831569952),(1263,9445818460257979449527),(1264,9445818460257979474103),(1265,601708379337927677085820002478),(1266,5192891128091365998974315441422480),(1267,1085473625619144864),(1269,77378373754336014643732633),(1272,133606435258599),(1273,8892402627796627103889),(1274,1139545961963905205),(1275,74357461157846844609732758),(1276,15090940898555117887506),(1277,4464548965583463874585),(1278,113643491673817066601381971),(1279,12618099930801560543254),(1280,1925351),(1281,139101174456474),(1282,9335160519312491135166),(1283,8080529691580627828893),(1284,1089975575979147418),(1285,29319845686869884500394006),(1286,1396214294534086678),(1287,1950157048700657686),(1288,1540287703315832854),(1289,77380144655278989221560465),(1290,9187347847901661814960),(1291,9445840980455743799486),(1292,136905372819687),(1293,633901773859778381417291382961),(1294,15839617199),(1295,9445840983754547118270),(1296,9187586566722613395646),(1297,9187347847900856320153),(1298,1112495222980583577),(1299,9445872505652396908717),(1301,8929079918971267236020),(1302,181970382438406),(1303,9445854495651665469621),(1305,9445872505652396794013),(1307,609138438937614911677258981398),(1308,9445818464103182442577),(1310,10551785325185745502233),(1312,32039854976035745423245318),(1313,9445602263284059603117),(1314,73450729886136926427529384),(1315,1121528814004191399),(1316,9445872510601205874861),(1317,77380144857965713075576977),(1319,34156139337730741036646417),(1320,1035945574924869696),(1322,10551929453568162258958),(1323,77378373754336014710841489),(1325,77380439803184168843010208),(1326,1108016365720354921),(1327,633901771793504325239814955153),(1328,103916332564659),(1329,1121531563320656103),(1331,1112495222175244433),(1332,1661881594719895584),(1333,4169450606599229603872),(1334,12987052816778589241376),(1336,100067437822119),(1338,34155991763778151360233489),(1339,77380587629369125856805045),(1340,16926990841650492131713038),(1341,9187586561223779950761),(1342,633901471628336989658525663412),(1343,633901471628318969759236808884),(1344,2023659),(1345,609139646351094299023111520422),(1346,67102393575606632236392590),(1347,34156139337718097458356256),(1348,135256239218869),(1349,9445827471306129129662),(1350,9445827469656861687998),(1351,1585329197751697440),(1352,9445854489604351525047),(1353,128655075008566),(1354,9664847919),(1355,1139516820946280621),(1356,1116992773347090489),(1358,102266796220470),(1360,1842004685268148230),(1361,1747432393037717551),(1362,1824007878944710662),(1363,9335137999664952508592),(1365,122060489056415),(1366,104466155479194),(1369,9445872510600199184563),(1370,1094479175673667765),(1371,4169401058205691543566),(1372,77378373754336014509539481),(1373,120409141239967),(1374,77378373754333815486283933),(1375,9113560868307818774685),(1376,15532703509397612847192),(1377,77378373754333815150731409),(1378,122608164495538),(1379,10551947455322220896270),(1380,6125896824232898532882529573527566),(1381,135256239194294),(1382,1121502422705299632),(1383,1108016365720486062),(1384,8892402627796627103920),(1385,9150566907408158613594),(1387,11142297321521979711502),(1388,77380587606839033226297500),(1389,6862837375892594237487),(1390,9445818439364909662381),(1391,1445686270402904102),(1392,1974507),(1393,1139532766213546138),(1394,77380587606847830393061553),(1395,8486511180284925698087),(1397,139104933036275),(1398,16980582643),(1399,4169279430226541232145),(1400,86871082655759),(1401,1657386792259026961),(1402,12617969311018801094687),(1403,8855274911783164182555),(1404,12987070831177165439005),(1405,26296202859679909463449614),(1406,1504264404458881038),(1408,7010596014008063877262),(1409,77380587624863328548389044),(1410,104466155511989),(1411,1071961177335390377),(1412,77380587624863328481271981),(1413,76473487170543716476027053),(1414,8781492448434943377550),(1415,96217938911248),(1416,1134992874514653275),(1417,1925295),(1418,1585329197751664672),(1419,9150287705671201398812),(1420,9150566928848098377817),(1421,36574175471427282584936465),(1422,122060220588191),(1423,14429905055),(1426,9150620988537844391975),(1427,9445827471305525092542),(1428,1585320401054203921),(1429,869298644482162856),(1430,1121523865061171383),(1431,1108014716520554662),(1432,120410953179295),(1433,9187347847900856393888),(1434,1139547611231781052),(1435,77378373754335464955224224),(1436,133057015005296),(1437,77380587606847830393061548),(1438,36574175493945280184918033),(1439,16309215410),(1440,633900564823282805945486737575),(1441,42540407648905925585199459272481996967),(1442,8744797145060078903469),(1443,1360184397399375886),(1445,1139516821147680944),(1446,1771099121151472033814),(1447,1085494518689046711),(1448,9445854489604351516841),(1449,999920078253678749),(1450,9298140884736309698590),(1454,138550948642846),(1455,77380439803182519239966893),(1456,9150422813659485626426),(1457,136349643120727),(1458,9150404799260976144438),(1459,1008923974476701785),(1460,103915929870504),(1461,9335160519312289808574),(1462,1117015863091470423),(1463,12322888965331752443921),(1464,77378373754333265394999456),(1465,77378373754333265327890592),(1466,1914091971019145233),(1467,1117015867252736089),(1468,122058072834134),(1469,1612345848116207654),(1470,609131183870347988868736991384),(1471,1108007568553730207),(1472,133605092704438),(1473,9445840980455139557551),(1474,633899657612319174620452421721),(1475,842273747646120104),(1477,1134986279256858705),(1478,702640713217220636),(1479,9445602263833748349104),(1480,633883637795520631962732953768),(1481,824257699600760999),(1482,1135033558256771143),(1483,633900564749477784462659281063),(1484,1139516821281865896),(1485,1135030266299637916),(1486,5192913426427722037340252887441558),(1487,7084252339176946802713),(1488,74962477695186041887326374),(1489,135255433797798),(1490,7121168378860896133150),(1491,9298276032309361516649),(1492,869298644012302493),(1493,1008885488952279121),(1494,8043428987816261165072),(1495,67102393575606632236400793),(1496,77378373754333815486275741),(1497,633900564306530746712261566614),(1498,135255433863343),(1499,15503646895),(1500,75264487744112721214759080),(1501,1135039063466533041),(1502,9150675058121249792105),(1503,106115288719480),(1504,1860043276859138070),(1505,106115557187752),(1506,9187564022332975931565),(1507,1008928926641356951),(1508,9335115474518849102011),(1509,9298276039460147069106),(1510,8965973406568729206950),(1511,16175169771),(1512,134156727574711),(1514,15101296859),(1515,633901773822880390217182118061),(1516,623996742277540330647963754674),(1517,42540407648905923666499359537603420329),(1518,9445602263284059594925),(1519,77378373754336014710988969),(1521,1841989291971141638),(1522,1917043),(1523,7010605021756537413786),(1524,7121285486199533084817),(1525,1094479175673667767),(1526,136904701305007),(1527,1139534415615213723),(1528,76473708765686170631233709),(1529,626472621950057539945515901101),(1530,5192923331157036152180845588152492),(1531,42540427928839346926844221211933089964),(1532,77380587606847827305947308),(1533,131957369184428),(1534,1135041808822624435),(1535,5192923331157036152180845588152497),(1536,130857655738541),(1537,5829819707764255350814),(1538,69822476687767142139265174),(1539,1108016365720494249),(1541,5192920855579336619287590036996265),(1542,9445840982104205877438),(1543,9445827471305323765950),(1546,981870484633411611),(1547,86446239585456102966550542),(1548,106115490078898),(1549,135254628819094),(1550,9445872513350522175672),(1551,1523827),(1552,1982650),(1553,34155733486820580227538966),(1554,11437373169657520111647),(1555,9445602263833278406801),(1556,1139545961963937973),(1557,11806425149670160719904),(1558,11437247068317056942099),(1559,1288055334098952218),(1561,77378373754336013972668561),(1562,9113560862259095511185),(1563,1504258906229702670),(1564,9335137998013805895825),(1565,10551749296938616569873),(1566,2105579),(1568,119861129666646),(1571,7895909072372517560347),(1572,14899961883),(1573,8781505959783715618831),(1574,9445602264933125562521),(1576,101716839465128),(1577,1085473625216540847),(1579,15237276345301798739990),(1581,128657222451259),(1582,9445872513350522077372),(1584,36574175471427282584993817),(1585,133055268962363),(1586,29319845686869884500394001),(1587,633901773859778372620124618904),(1588,108211921663782136115421222),(1589,1139516820946149533),(1590,1139543212648169648),(1591,7896026205551489368087),(1594,42540407648905925585199459272481988775),(1598,9076653872110431019174),(1599,4990071982908164497597329575370921),(1601,5801378270574471806038349583736846),(1602,65288746582760457151651976),(1603,616566985941803192001534238888),(1605,122608164495514),(1609,15705260157),(1611,16913416410),(1613,1008928926708514903),(1615,1071961176731140142),(1616,102816619585650),(1617,136345952133207),(1619,100063678832697),(1620,122608097312922),(1622,26296202859679909463449626),(1623,77380587570810236207333532),(1624,1917053),(1626,2064626),(1627,16242262141),(1628,871585959133831136440144814112),(1629,2064622),(1633,1004388484850630684),(1635,76170554586208780323364894),(1636,131951059804241),(1638,869297544702034088),(1639,8781519478279716069545),(1640,871584749912597875665628561425),(1641,827013467520479179595242135569),(1643,7159913445895689054319901505978393),(1644,1288055334098952214),(1645,10551929449170115747865),(1647,9335174020214291865753),(1649,633901773859778372620393087132),(1650,14966808759),(1651,1982555),(1652,25390246441295828341678090),(1653,1000352270272777440785355505693),(1655,9335169524304802873450),(1657,9335169527061433745520),(1658,8228072113474347671702),(1659,1139533313822048429),(1660,128657893621851),(1661,7627032835108397413463904974725142),(1663,76473745668174921980141741),(1664,139104933011679),(1666,9335174032310664609971),(1667,1982571),(1668,1982698),(1672,15839617247),(1673,1139533313822007450),(1677,47755779860478496921092122),(1678,1925343),(1679,16376553695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576210,get4 s2576210 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576210 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182202fc2610311 0x5c0878463028e 0x115421740178f5e 0x5e672801680f7) (w 0x29e38585790e0d 0x2004064c57f0f25 0x16d453187b48367 0x36c3b641c98b72)) (q (w 0x132c5658d0883fb 0x2a0a104c5b90b6a 0x16bc54888bd037a 0x1efa107c5bd0b6a) (w 0x94e3c382518afe 0x1eda0ddc1bb050d 0x132c0d242678b12 0x5e00b829b8b72))) (q (q (w 0x123a14ec05f0b4d 0x1f4c241818f1116 0x1b8c50c86ab0d76 0x2cc35082910fae) (w 0x51c17285950b2e 0x1f542bc87670092 0x1f4a151c57d0af6 0x195c50c881f15ae)) (q (w 0xa8c0da83390fae 0x15f42bd87750faa 0xa8e3b38049028e 0x1f406181c700a9) (w 0x2343e9818f169a 0x2cc145885b117a 0x1dd402485b50b5e 0x2362048cdf08ba)))) (q (q (q (w 0x1f5c16184b110b5 0xb9418481b50312 0x16bc3ee8cdf011a 0x102422e81470b6a) (w 0xe641e284f4811b 0xbe20e3c049028e 0x18e40ea85e5158e 0x12c429c81f10312)) (q (w 0x23444008c97031e 0x1ff401986ce83ab 0xaee2c185af117a 0xaec3c1829103a9) (w 0x216c2ba849f038e 0xb94059828b049e 0x11740a385b50b5e 0x7560248409058e))) (q (q (w 0x17fc1ae818f0131 0xd7c2ee85d50cde 0x108c00788c5071a 0x7c406c80d5083a) (w 0x202440f86e90236 0x75419c88610cae 0x51c05482a3011a 0x1d9c024845d07a2)) (q (w 0x2360638c8a801f 0x2a8c24f862118d1 0xcdc145828d10b6 0x1854404892f0cae) (w 0x2660c785b50b5e 0x75600b845d0f61 0xa364008aed0ff9 0x185443a88fb04dd))))) (q (q (q (q (w 0x63c0e4426f8b7a 0x1dc441f876704de 0x51c2de82e50666 0x7ca0e4c7670092) (w 0x120c0e9848f101a 0x2a94354862f0d72 0x47408d809101b2 0x28643f9818f0132)) (q (w 0x80c10587830ff6 0x161c2be8767040e 0x117415d40998b06 0x40c04641d38812) (w 0xcdc32b88090236 0x2640e9828b0586 0x15f42c1828d0392 0x14007820b03aa))) (q (q (w 0x12400b82c7028e 0x16d4204808b0ece 0x2e1a002c7bd002e 0x11b2007c50d03ca) (w 0x2ca045c6a501ea 0x1d9c0248147194e 0x29743f6408d85ca 0x20640c5818f0ac2)) (q (w 0x16e42da861504de 0x3b417c8257107e 0x11740a385bd0176 0xb94024855b058e) (w 0x22c51c85608133 0x16bc30a883b1032 0x3b425f40b38b72 0x2ee163825705f2)))) (q (q (q (w 0x16bc36784d91605 0x2ec059883e81eb 0x156c0a3810f0b7a 0x15f404c82e50092) (w 0x82c10182070666 0x5c0ea808d0402 0x1dea04cc0050ece 0x15f42c3878310be)) (q (w 0x82c04c80b38efa 0x1d9c00285b9011a 0x33a408e408d83aa 0x51c19b86571012) (w 0x36420e846b07fa 0x22c08d89930722 0x197432f880910d6 0x51c14a83370cae))) (q (q (w 0x2340da80b30092 0x11740a385b903aa 0x2363b38017000a 0x2c0c3eb84cd0425) (w 0x2c2467a823901ea 0x51c2d78c970d9e 0x71a04cc2e50ab6 0x3d460287fd177a)) (q (w 0x33d434982390562 0x160c64b86cf1612 0x16bc172879d0132 0x1d9c2ad845d0b7a) (w 0xc2c1784099813e 0x61434940b386fa 0x1b3c3fe8b0901ea 0x11742d7879d192e)))))) (q (q (q (q (q (w 0x7542c180b3013e 0x156c0468099036a 0x11740a38767000a 0x162c3c34005802e) (w 0x2662c587b0811b 0x117400280b38f0e 0x16bc5254005802e 0x18d413a40178b72)) (q (w 0x16e42da8c068177 0x7140dc849481b3 0x1eca07ac5b90b6a 0x15f43df4005800a) (w 0x1d2422f87748207 0x71e2608388836b 0x1f120e4cb6f0fe1 0x1a1c03441d387ea))) (q (q (w 0x163c2b140698dd2 0x16002874e83ab 0x1fea103c18f16f5 0x84e64987dd0b0e) (w 0x1ec412bc5870f6d 0xa4654981b4851b 0x3474002845f0519 0x2bc41cd88b8800b)) (q (w 0xd5c3c742a38dde 0xaee22685a88563 0x1a1c03483bf07ad 0x128400484ff0d86) (w 0x261ab83f50732 0x9d20ddc1bb0185 0x14e42b942c38466 0xb0e16182dc8593)))) (q (q (q (w 0x198a002c0050f35 0x4ec39842cb8762 0xb9e2c2878485af 0x1d5a175c4cd0991) (w 0x16243fb42ed986e 0x2b120f3c1e70f2a 0xbc62d78b3b1a0a 0xc04178818703ad)) (q (w 0x75e002805d03ce 0xa443a882a30ead 0xbc62138a028547 0xc045fa822b0311) (w 0x1f2c2c087c685ef 0x2b1413082f6860f 0xbc428d85a703c6 0x1b3c0f383011696))) (q (q (w 0x75e00285af03ae 0xc5e3f085810fc9 0x2f5a02ac30100a9 0x1540f343198626) (w 0x140eb82bd056e 0x15e42c087fa80ab 0x1fdc2bd880483af 0x75a18ec1d7056f)) (q (w 0x15602a82b700aa 0x1d3a0ebc53f0b4d 0x33408d42b78092 0x127219ac13b0667) (w 0x33c3644339836e 0xd76112818886b7 0xd7e02a85b51595 0x1d6439e80490669))))) (q (q (q (q (w 0x4ec60b43358f22 0x1e2c3a987370092 0x1e3c5b786f486cb 0xdee26f8cae86eb) (w 0x2e821bec4b70925 0x16e42da8381833e 0x10dc43b8ac68723 0x1e5c2c487f8872f)) (q (w 0x1d642c4874a8743 0x4ec0a286ec878b 0x1fe42c387da878f 0xfbe01e88b887a7) (w 0x106e3f587030f8e 0x1f4c37e83ef0f81 0x1184148841b0b0e 0x9bc4e34291821e))) (q (q (w 0x1c0c1f7c18f028a 0x10763bd87eb0eb2 0x1f4c3ba83ef0df9 0xa4420e85870ea6) (w 0x31c213837d1992 0x279c4468223129e 0xb0415e888f0402 0x16bc1a4834b0516)) (q (w 0x1d9c2de85b90b6a 0x8ac1ae42918602 0x137c48a416982d2 0x16e40b48b4b111e) (w 0x1f520b4c5af0602 0x2bf454784c10832 0x179c374886b03de 0xdf636686c30d96)))) (q (q (q (w 0x12843f585870fa5 0x100c1e9837d09fe 0xfbe20d877a86fb 0x179c37481c703dd) (w 0x74a0e3c6a50d36 0x1f45a68b25031e 0x11bc1f688b10182 0xfbc57882a3038e)) (q (w 0x23640e0837d08ba 0x4cc1808ac50462 0x1d9c0b18af102d6 0x2d2c50d82011992) (w 0xd7c148817502d2 0x3062d7800500aa 0x78c28d842706f9 0x16bc50d80c1129e))) (q (q (w 0x1d9c0b18af10266 0xa440ba81691992 0x145a5820100aa 0x33fc59d40c186be) (w 0x7062d7853719c6 0x16e42da83390461 0x74c0c1838083a7 0x16d45a580c10382)) (q (w 0x5a40b583010b72 0x1541af829102ea 0x1eb438140c1800a 0x2bc41be8403041a) (w 0xbb43a841c19992 0x1a6c41d86e90236 0x300c3ad41d38d4a 0x2bec4aa826e85db))))))) (q (q (q (q (q (q (w 0xbb4151426f8236 0x74c23788b104de 0xbc428d81e5018e 0x70422e8ac50466) (w 0xe446648af10602 0xa2c16082bd111e 0x5d40b181690182 0x1543b382910266)) (q (w 0x2a22002c00506be 0x15fc3c840558b6a 0x5a622e88488183 0x1e620e0cac706c9) (w 0x1dea0f2c5890af6 0x1d82137c76d0b12 0x84a148c7590af6 0x1465d42a388ba))) (q (q (w 0xc3c55c40058b72 0x1600287b285e3 0x19aa19cc09b050d 0x1f1c39e83f5019a) (w 0x1e443fc87590e06 0x6140c3823086bf 0xe0601385a886fb 0x1fea1c8c1751425)) (q (w 0xfbe0f287910afe 0xf1e1e386d10ddd 0xa1a20cc0490e95 0x2b6c3c9441b836e) (w 0x1edc4e68d06883b 0x160d280050843 0x12211c1b70311 0x16143ae40059a3a)))) (q (q (q (w 0x10fe37b887c887b 0x2bca220c399072d 0x7043974443841a 0x162c3a941c1982e) (w 0x134c42144478e96 0x1b1c34d846d0866 0x119e2d786171012 0x123e2c2857f1009)) (q (w 0x1e64249c5790f29 0x111454744a7891e 0x12fe0638a028957 0x1d3a260c1370e71) (w 0x33437644c7969a 0x2bdc10684d38dea 0x136e623878889b3 0x1f40c584c70ecd))) (q (q (w 0x16f42da82850506 0x13d617e8c32898f 0x27d2286c22b1695 0x8941a345398b6a) (w 0x15ae29e88988ad3 0x15de2c1858b0f29 0x16560a381410e29 0x15dc3c585850fb1)) (q (w 0x16bc48e829c8aef 0x51c0ac870e853b 0x1c6c2c587128b2f 0x16bc29b88988b33) (w 0x160c39245c98b6a 0x162c3b645d58e36 0xfdc0ae45dd8eea 0x50438b415d810e))))) (q (q (q (q (w 0x12bc60e8a828bbf 0x16f42da85af0336 0xc3c207820e8bc7 0xabc23284b50602) (w 0x88c2b581888bd7 0x28541a4817b0452 0x16bc23282af0bd6 0x12d22b5c5bd0b6a)) (q (w 0x17ae2de85b513ee 0xd240bd8be90d09 0x17be2de85af068e 0x17c60a0813b0e19) (w 0x17c4387814d0e55 0xd1c117817a8be3 0xe644c045f38692 0x1c4a2fbccdb0beb))) (q (q (w 0x12743f645ff8b12 0x2bdc3398357109a 0x18262dc85b50bee 0x1241cc80cd1305) (w 0x183638687230e26 0x2ddc306826b0c11 0x182623281e9000a 0x18243e484db0c61)) (q (w 0x11940f4800516ee 0x1e3c2568ad08c13 0xf6c2378357071e 0x20242c486890d36) (w 0x17fc0438cdb0c2a 0x7a40028b770b72 0x2a0a30fc22b08ca 0x2b442cf81bd1a3e)))) (q (q (q (w 0x16f42dc85b5154e 0x1886115830f0602 0x187c317c4db185d 0x1a9441d8ae1066a) (w 0x1824310838f08de 0x11940f4800516ee 0x1ff2304c4b50602 0x18342fb87930b0a)) (q (w 0x8045f484c68c3f 0x131e2d785bd068e 0x187c310cc630f11 0x8a40c48539098e) (w 0xd241a3817b0446 0x16bc5bb86090be6 0x11940f480050b7a 0x187e1ab87ec8c13))) (q (q (w 0x18c602485f711ba 0x1241cc81d308dd 0x142b586088c67 0x6922b5c46503d2) (w 0x14ac29040338066 0x20642c289350ffa 0x336c3ff87930c2a 0x142da860d0bee)) (q (w 0xce019846503d2 0x29ac39384a10e3d 0x133459c8ba10bee 0x8fc2d4829d144e) (w 0x2b142138277170e 0x16d42d780331156 0x2ddc14584630b72 0x12d423281e9000a)))))) (q (q (q (q (q (w 0x15ac15282af0556 0x2fcc11f83068067 0x18260c485bd158a 0xe642d484df0f91) (w 0x1a6c235846f0866 0x182426d811b1012 0x12d401981890092 0xa9415782ab16ee)) (q (w 0x7a400285af0ad6 0x164c201403388ca 0x2c622b5c45d0092 0x204c0248399072e) (w 0x12a42b58593962e 0x22ac0c48bf3018e 0x11740f480050b7a 0xaac15284650066))) (q (q (w 0xd941b583348953 0x2adc23786a51076 0x210a2b5c4030732 0xeac23546098732) (w 0x1240e088090d36 0x1baa31ac46508ba 0x1ef420087211872 0x2a3c1c7839b1026)) (q (w 0x2c6421b8587072e 0x1240e088090d36 0x142548635162e 0xcc22e846503d2) (w 0xe64421846a8953 0x70440484670d36 0x1102233c45d0092 0x164c23344418092)))) (q (q (q (w 0x17cc1a385ef0402 0x7a400285bd0b5e 0x12a4232803308ba 0x6f42908a8288cf) (w 0x8ac5538ad10b3e 0x11bc1c783991086 0x704404869b08d6 0x16f42dc85b50092)) (q (w 0x119c25a830f0602 0x706019845d0952 0x31b467784010e41 0xe64409822b154e) (w 0x1242c38397071e 0x12d40e08b171632 0x7a400285b908ce 0x706232803308ba))) (q (q (w 0x8a40c4853d15b1 0xd241a3817b0446 0xabc22e85bd0b5e 0x3444024856a872f) (w 0xf7c1438b410b3e 0x12d410785e307da 0x641cb8301061e 0xcc22e81c1055e)) (q (w 0x142de85b50b5e 0x1232019c46503d2 0xcc3a741c183d6 0x11940f480050be2) (w 0x1c5c2fb87b88067 0x7a40028b770f5e 0x11342d480b908ca 0xc542d7846508c6))))) (q (q (q (q (w 0x22340b78cc88173 0x10cc5628b87053a 0x202434d846b08de 0x31c2de80490236) (w 0xf9a0f5c3151156 0xfb42da8ac504f2 0xaac152831503d6 0x16bc0b78c3283d7)) (q (w 0x212c3d8429d8b7a 0xe6423786a51076 0x2e422e87870f72 0x137c1128914872f) (w 0xc542dc85af053a 0x11941cb818908cf 0x12362008796872f 0x12a638b84010f79))) (q (q (w 0xaac05c81eb072e 0x7a400282a5055e 0x7c205cc03308ca 0x16d42f3883b1906) (w 0x33241c041eb8b7a 0x1194233838183c6 0x21ca1cbc3150b5e 0x16a42d3850504c2)) (q (w 0x16f42dc85b50b5e 0x1c2420086ea88cf 0x15ae235846d0736 0x6242b5843308cd) (w 0x7a4002823100ba 0x5bc352839708ca 0x16f418a83470692 0x24cc40944678b5e)))) (q (q (q (w 0xfb42198a910b52 0x70c664846f08da 0x1a9436684670456 0x5bc1008af103d6) (w 0x16bc05c8349068e 0x11940f480050b7a 0x142ef8033062a 0xce3a7846503d2)) (q (w 0x100405cc4a114e9 0x2a4424d875f0eae 0xa1c2dc85af07be 0x2b2233c5b50b7a) (w 0x1e6a056c83b0bf2 0xaa453b40338066 0x2fac60088488553 0x16bc0f185a50a7e))) (q (q (w 0x62418a85bd0b72 0x57c4cc834b055e 0x117c2de85af062a 0x545ff834a8b27) (w 0x2344558bf3024a 0x23618985bd0b5e 0xdee18985af06f5 0x9dc26e8cf71091)) (q (w 0x127c295849b0b4a 0x30dc3e985650ac6 0x16bc04687c10fb6 0x1ba423085b90b6a) (w 0xc4c34e88190d36 0x164c157837b0516 0x309a046c46508be 0xdec66442778446)))))))) (q (q (q (q (q (q (q (w 0x164c22f8465011a 0x2362d7831304ee 0xd1c09382011591 0x16f42da85af0692) (w 0xabc5bb808c8b27 0x7a400283130b26 0x1a942f3846108ca 0x1bd45f98702811b)) (q (w 0x1bf42de858b0b0e 0xabc2e4883c8b27 0x9dc01e86fd0b26 0x16bc0c48313011a) (w 0x117c23281e9000a 0xe5c1a5408d88c2 0xc4c13b85bd02be 0x332423743978b5e))) (q (q (w 0x11945bb837b0b27 0x641c08a1486f7 0x9dc1cb837b055e 0x117c2de85af0626) (w 0x14046818908c2 0x15da046c46503d2 0xd2409382850472 0x234152830f0a72)) (q (w 0x117c2de85b50b5e 0xdee0f18cae811b 0x106a1c0cb8708e1 0x16bc1a48347024e) (w 0xe5e15585bd0b6a 0x106e3c4858b0f81 0x162c29cccd30df9 0xc042f5841b06ea)))) (q (q (q (w 0x3641ba45c98dd2 0x212459787d281b3 0x3642c586fd16de 0xd340db81c30836) (w 0x16d42d785c9024e 0xc042de82ab08be 0x1ba4230808d072e 0x5944ca40d98d36)) (q (w 0x364093c5bd0b5e 0x2e3206cc08d0556 0x15ac237839b175a 0x16f44cc845f01b2) (w 0x1404682ab024e 0xb206cc46503d2 0x1bec3e28437006e 0x1c6439a878912ae))) (q (q (w 0xb42c58374805b 0x1ba423281e9000a 0xb429c87c0805b 0x1a9434d860f0dd2) (w 0x642f18cc908de 0x69c0c2845f01b2 0xc0417285bd1332 0x2341558127072e)) (q (w 0x83c5bb401988c2 0xe5c180801907da 0x118404681850556 0x6623281e9000a) (w 0x22aa016c45f0165 0xb6152802d01be 0x54438681570dd9 0x2360a68732806f))))) (q (q (q (q (w 0xc4c13b40d98e2e 0x1401680d882a3 0xb600c846503d2 0x16bc01684b50691) (w 0xb600c81330b7a 0xaac4cc8127006d 0x1400c802d0b7a 0xcc3cd846503d2)) (q (w 0x3e414e81888033 0x1054237846b0736 0x1ca42008806805b 0x3e620087168067) (w 0x1c4a093c2af0951 0x105421f420f891a 0x62414e86fa8837 0x1e22246c7b108ba))) (q (q (w 0x1174254c7cf0afe 0x336c3b04539887e 0x335c38945c98e52 0x20ec2e4857f0e96) (w 0x2e2a2f1c0ed0d4a 0x62440c829d03aa 0x1ef438b8cdb0c2a 0x11ac237828b0e9e)) (q (w 0xabc20d85390bc6 0x11940f48005054a 0x2ddc22e8b1883ab 0x18bc3a8429d88ca) (w 0x1f3a1b2c36508ba 0x119421d845d125a 0x1a9441d83648a73 0x1c4a1b2c53908d6)))) (q (q (q (w 0x17242bf874b19b6 0xd942f1c6a51076 0x11940f48005053a 0x331c66d870c8bd7) (w 0x7a400285c9088a 0x11143a1460f88ca 0x1fec00b88008c5f 0x18d62bf872e802f)) (q (w 0x7940c48017088a 0x32e400bc38f0732 0xd942f5846f08d6 0x106c14e81d50ca3) (w 0xa9423281e9000a 0x177c3a741d5855e 0x7a400281d50bbf 0x7ac3a741d588ca))) (q (q (w 0x196e352865395e2 0x11bc23584351715 0x15aa337c65b0cd7 0x19bc019865b086a) (w 0x196e23281e9000a 0x19be35282010ca5 0x2cb4112805f190d 0x7ac07b405f9392)) (q (w 0x11b421a8b551002 0x19ac1f6805f1992 0x3de20a820115e2 0x19be100865b0cde) (w 0x7ac3a8845d0ea5 0x1a9457885e30ce3 0x80423281e9000a 0x1bf422e86fa8bc7)))))) (q (q (q (q (q (w 0x15fc37a46858736 0x5bc349c39b0d23 0x2e2c2d785bd0692 0x7a4002829d08de) (w 0xd240b7813308ca 0x1f5a34cc5af0b7a 0xfb402f87c908ba 0x1b34237846d0126)) (q (w 0x2bc410086710d0a 0x11bc3498b8a8127 0x127c66488ca8ce3 0xfb41fb8b8500be) (w 0x16bc0f586cd0ce2 0x11940f480050b6a 0x2ca2338c3d10402 0x19c438786ef07ee))) (q (q (w 0x1457886990126 0x19bc2f1846503d2 0xd1c1a4813302de 0x178e0ea85af0b7a) (w 0x19be40084450e7d 0x1836235860d0bee 0x1d843ad8cc7151d 0x18341fb87168ce3)) (q (w 0x183623281e9000a 0x183429c8a8f0f71 0x1240f5460d8ce2 0x1834352820116ba) (w 0xd1c09985e30be6 0x16f42d781d50692 0x75623281e9000a 0xfb4596865b0539)))) (q (q (q (w 0x178e23281e9000a 0x1d6c3a384cd149d 0x7a457881eb0dde 0x164c35285e70b72) (w 0x8a411581c30bc6 0xd241a381330402 0x16f42d781d50556 0xf44113846283ab)) (q (w 0xa72113c4650d0a 0x89c23783ed00be 0x326c049405f844a 0x164c4a7829d01c6) (w 0x140bd805f0462 0x7a4263846503d2 0x16f41a3834903aa 0x10d4019405f8b5e))) (q (q (w 0x19ac07b80938ad6 0x3de23281e9000a 0x105407b816f0bdd 0x11940f4800500be) (w 0x16f41a3834903aa 0xfdc3e7405f8b5e 0x16bc00740f78e52 0x38c16f835d0b72)) (q (w 0x1a141e88cb908c6 0xa942de84650b26 0x3e237838f055e 0x17dc113c22f0f71) (w 0x1c5c3a7848d0696 0x142de85af02de 0x14e029846503d2 0x20021aec62f100d))))) (q (q (q (q (w 0x158c24f858f13e6 0x185440c835d0aca 0x14c29c83990c1e 0x11bc235838f001e) (w 0x7a400285b9053a 0xa9414581d508ca 0x19aa007c05f055e 0xb458840538126)) (q (w 0x14007812708d6 0x17c152846503d2 0x194c0f484c6801f 0x16bc2de83470402) (w 0x1bec61d8750805b 0x38c08d875280bf 0x2fac3ae4093818e 0x31c61787610af2))) (q (q (w 0x20ec2de8189129e 0x3c352802d054a 0x24c170400f83aa 0xa7423786a51076) (w 0x11940f480050b7a 0x1bbc233875a805b 0x118c35281eb0e1e 0x3324016841500a6)) (q (w 0x11940f4800515e2 0x70c0bd8bcd14fa 0x804114822b036e 0x6141558349068e) (w 0x16f42da85af001e 0x75423281e9000a 0x11940f480050bbe 0xa145e389c8801f)))) (q (q (q (w 0x16f42da825d04d2 0x1c342558722805b 0x1f2429c8a8e80a7 0x14e07b805307ee) (w 0x10fc23280e700f5 0xb40c4800f0622 0x3c23281e9000a 0xd941e880a4805b)) (q (w 0x11940f48005053a 0xc3412e82850836 0x24e00785bd0b6a 0xa74237801708d5) (w 0x11940f480050bd6 0x77c1a6817b0836 0xb404981890622 0x7a400285bd0b5e))) (q (q (w 0x3c5e1800f08ca 0x1414e8650802f 0x2ea420d846503d2 0x5c15282af1656) (w 0x7a400285df001e 0x8ac26a401788ca 0x24e2dc85af005b 0x49e114816f1665)) (q (w 0x11bc2c9838f0059 0x1ec2016c5b90b5e 0x6dc5998107085e 0x474063807d050e) (w 0x2bc415585b5185e 0x20ec3a785bd024e 0x49c007802d0d4a 0x1f5a016c5bd002e))))))) (q (q (q (q (q (q (w 0x1b1c21786fd0886 0xfdc22e875083ab 0x185c08e870f0ea6 0x41c07d807d03aa) (w 0x6f42588b33050e 0xfb4596849f0386 0x7a400285b5005a 0x2bc400782ab08ca)) (q (w 0x106c2de8017024e 0x10ba016c00f05fe 0x16bc115834d01f6 0x3c00b82ab0b7a) (w 0xb414e846b0866 0x3ee23281e9000a 0x16bc114816f0699 0x3ec2c941078b7a))) (q (q (w 0xa7400b82ab020e 0x11940f48005005a 0x3ee16a81f2805b 0x1f428182870316) (w 0x179c41d811d0236 0x16f42da802d0d4a 0xbfc23281e9000a 0xaac0838af1001e)) (q (w 0xbfc5ae845d002e 0x3c17f843f001e 0xb600782ff0836 0x19ba0eac2ab17b5) (w 0x11bc1cc838f0126 0x183c29c409388d6 0xc362e487ce83d7 0x1ea1b2cc75050d)))) (q (q (q (w 0x1a9441d8c2f018e 0x5c016874f0126 0x186c143407b88ca 0x6f425880530092) (w 0x16bc22e807b170a 0x7a400285bd0b6a 0x5c016874f0556 0x325a029c7b108ca)) (q (w 0xfb459681bd179a 0xc6c15585bd08d6 0x2c440078183030a 0x5c0298415005a) (w 0x1d140248ac680f7 0x1a9441d80938afa 0xb43a7805300f6 0x2f3403e8cfa80a7))) (q (q (w 0x127c0de84ad050e 0x16f42dc85b513e6 0x2064344866f0556 0x7ac1c78cb90c2a) (w 0x11bc1cc853906ba 0x614016831b08d6 0xa7400780170306 0x7a40028053082a)) (q (w 0x336c392407b88ca 0x15e4654823f0f96 0x30bc063845d061a 0x1d3c03d86a51076) (w 0x60c0c2802d0636 0x7a4002800f002e 0x15f4019407b88ca 0x202434d846b053a))))) (q (q (q (q (w 0x31c1f987d883d7 0x24c3ee8c2f0af2 0x60c0c2831b0e9e 0x1ec21d801703d6) (w 0x140078053005a 0x1c3a007c46503d2 0x1baa016c14502ae 0xb601686ef0282)) (q (w 0xaac00785f1020e 0x11940f48005002e 0x5e1558870801f 0x14e007845f087d) (w 0x14a03dc23b0311 0x3c22f8c97002a 0x5601e86fc801f 0x1f32029cbb10311))) (q (q (w 0x1e6a049c7090392 0x65a007c019001e 0x29414240198352 0x88c1128cc8820f) (w 0x3242e68a128393 0xe64348863502de 0x11bc22283210736 0x5bc2e6834a83d7)) (q (w 0x1a4406481c90622 0xe6c1cc86350312 0xc8423781eb054a 0x336c3a740c9888a) (w 0x3240f5c6a51076 0x5bc11183448193 0x3060f280c0853b 0x1d3a186c48f0925)))) (q (q (q (w 0x32606483f38282 0x32606481eb08d5 0x7ae19085cb14b5 0x2e52064c3f30191) (w 0x17dc46e8801169e 0x1efa20dc1410092 0x332417a40c98192 0xc5452b442f95e2)) (q (w 0x17dc3fe443b8b8e 0x41a231c3f70282 0xabc1908107847e 0x3261fb80c888cf) (w 0x1e4a246c5cb18cd 0x16243c9448f8bee 0x2d3c2fb84938fea 0xc841fb8141151a))) (q (q (w 0x12ae2e38331001e 0x2372263cb6b0349 0x131c31844d586ae 0x15441fb81410956) (w 0xcc400784ab8642 0x50431845398192 0xaec0bd456b87ee 0xd241a3822303c6)) (q (w 0x61c18c42bb8b8e 0x307c23143198b8e 0x14e42c9c1e708ee 0x14e64e680c98192) (w 0x118a2e4c5cd143d 0x12426a45df8af2 0x2d3c2bc87ef0bc7 0xcc4007841b0bbe)))))) (q (q (q (q (q (w 0x14e42efc3f70282 0xc041908bea8a73 0xc645c38c188bd7 0x17ce180805d0bdf) (w 0x18362aa84eb1311 0x15aa307cbe91295 0xcc400785c70c1a 0x15ac2fb87f48ad7)) (q (w 0xfdc0a084630b02 0x32429c85eb0be6 0xc842e480c08193 0xcc400783f70836) (w 0x3042bf848e8183 0x504198800f0836 0x106a060c55107ee 0xfdc198800f061a))) (q (q (w 0x154429440c18182 0x1e3c2c487ea861b 0x3c25580c08837 0x30606085930662) (w 0x2a41908551020d 0x30406482ab07a2 0x11345a944638bbe 0x8a4115842e891f)) (q (w 0xaac06084631696 0x5041fb80870192 0x3260f184c88183 0x26da231c5cb136d) (w 0x11b2255c551055e 0x10a4063843303a6 0x3043d745398862 0x202430588908ad7)))) (q (q (q (w 0x10a406384330232 0x15441f5807d1396 0x5042b58331001e 0xc4414e456b887e) (w 0xc462a889b6853b 0x2f2a2c9c16f0dcd 0xa940ee45df830a 0x8fc42741dd8aa2)) (q (w 0x8fc47385510a86 0x164c0c445438ad6 0xc845d98a7c8ad7 0x15e43fe4593855e) (w 0x1240f845f79002 0x186e0248ab68c17 0x18be3cb857f100d 0xad60c285550569))) (q (q (w 0x18c62ab854b0f99 0xc841578bc50395 0x201c2bc88028397 0x19462e68adc8c6b) (w 0xbd2329c5c90639 0x1f2417ac0490732 0x2e1c5f48b5e8cb7 0x2fa4521466b8b96)) (q (w 0x22fc0c4466f970e 0xd1a337c66f0ce3 0x1a9417f85e7168e 0x33244f2846f02f6) (w 0x1a1623281e915e2 0xc72335c66b0901 0x1a4e2d686918996 0xc8415783651295))))) (q (q (q (q (w 0x8e42598a7c86cb 0x1a6619082af1296 0x173415581851815 0x1aa619086528d4f) (w 0x17da355c331001e 0x1f45bc46b785ea 0x304198800f0d6e 0x1aae2a181410d56)) (q (w 0x1ade48485790f9d 0x30413586ab0aae 0x100431886528d57 0x3c2a180c10d56) (w 0x150235cc3210662 0x172c157857511ce 0x21fc215454187da 0x10cc21a835d1632))) (q (q (w 0x275c01982c71846 0x11942a08b770ffe 0x5040548331001e 0x18c41f682530a86) (w 0x1ae406086ab0802 0xd762e586988067 0x10d62e383130ad1 0x1e222a0c2790a51)) (q (w 0xc84263454398b6 0x2734263c331001e 0x131e26380328ad3 0x14362f982ab0a19) (w 0x131e0198569098e 0x14342b4c47703cd 0x131e01984c70aa2 0x18222f9c55115d5)))) (q (q (q (w 0x11ac23784330852 0x10ec66c88090d36 0x3c190807d085e 0xaec0c446098662) (w 0x66c142823b096a 0x1aae2a88321050e 0x1f1c3e0836b0c35 0x1aac1f586b98f92)) (q (w 0x2a342a884650c12 0xc84198800f0b8e 0x1aac2a885408d57 0x7cc00c81ee8d57) (w 0x1a942ed85e70c56 0xe6430d846f06de 0x1fc04181d10092 0x1f2432d87890f8e))) (q (q (w 0x2a3435583eb0282 0x504054826b090a 0xc842a884c70182 0xcc2e38331001e) (w 0x20e18982ba8033 0x131c0a085410c11 0x136a15dc0330aa2 0x11bc1a381d3062a)) (q (w 0x6240248399036e 0x20c1f585c70f92 0xa1c198800f08ca 0xc842a882850476) (w 0x1f0406d863286df 0x292206dc7c90f12 0x1d0a2a0c5c70626 0x11063ff87db0882))))))))) (q (q (q (q (q (q (q (q (w 0x2a41b783eb01b5 0x3c26380c10282 0x154400c80330662 0x14dc5a040db8576) (w 0x1f2463087cc86df 0x3040a083eb0f8a 0xcc40078551098e 0xabc14582bb0032)) (q (w 0x22c58c401981b6 0x474219883b0852 0x204c02483991846 0xcc40078465117a) (w 0x2efc03e83ed0b8e 0x252c0db83468117 0xfac5bb40db8506 0xfb42a88465117a))) (q (q (w 0xabc1f48b768577 0x171c2a884650576 0x64200808b07da 0x5040548331001e) (w 0xfaa00cc4c70066 0x155c198800f0c12 0xaee29f85408117 0x14f454181bd0341)) (q (w 0x171c1908b2d0aea 0xfa62c288028343 0x17ac00cc0191841 0x20c60245758066) (w 0x119432d86b900fa 0x3c2e3860d0642 0x8a433740838662 0xfac473807d085e)))) (q (q (q (w 0xc841578a150106 0x3c2aa85c70602 0xfac18340838662 0x2ffc5a58c1904f2) (w 0x239c2aa83010106 0xcc400785c70c1a 0x2f9c07e851a8107 0x19ac5c3817b03c6)) (q (w 0x29ec59684910902 0xc041908a1503d6 0x9e41f245db8aaa 0x2ffc5bb8b4b1832) (w 0x239c04183ed0bb6 0x11942aa860d105e 0xc042e38331001e 0x62c0db86848107))) (q (q (w 0xc84142828717d2 0x2fa44a6866e87cb 0xf9403e842f0452 0x152c1578a15105e) (w 0xcc4007832103d2 0x183a2edc5c70602 0x1f421786098452 0xc840f48b4b07ca)) (q (w 0xaac1c043e58b8e 0x13c45f883e50c1f 0xcc400781e9105e 0x18ae4898a6a8c37) (w 0x1f143e483070942 0x186c2d985570c62 0x253a183c0830bb6 0x2e1c0bd8a2701fa))))) (q (q (q (q (w 0x2cb40e1894b17d2 0xc841578a1503d6 0x2e1a2edc5c70602 0x2d2c1428287036e) (w 0x176c3de461b8642 0x1004318882f09e2 0x7a4041830707da 0x2a4198800f08ca)) (q (w 0x6426380c10282 0x72a00cc5750066 0x122434d40338d4e 0x1d3a041c39908de) (w 0x2a638b80198032 0x172c1908c4d1751 0x66c25784988183 0x2a341f741cb8aaa))) (q (q (w 0xc1e1908331001e 0x1226389857f0e51 0x8c2263c1450df1 0x136c02f457583c6) (w 0xc84060897880bf 0x18c604f83ea8bb7 0x1cca32dc5cb0f79 0x118c546466b8276)) (q (w 0x176a337c5550642 0x3c33746858b96 0x9a450a466f8662 0x129a353c32106fa) (w 0x622337c3ef0cde 0x15544db46ab8452 0x1aee00c84888d73 0x1b262a583210b91)))) (q (q (q (w 0x1c1438584d10df5 0x216c03e842f028a 0x6dc10081c3050e 0xc840b585db1446) (w 0x134657885cb0a96 0x46c0c584d90c15 0x1f42f3883b050e 0xf1c237842f0d4a)) (q (w 0x2bc42a5832109a2 0x70c51144d19992 0x172c190816b0bb6 0x13441f68bb882d7) (w 0x12e4198800f0d92 0x28522edc66f0d76 0x176c0c181c30636 0xfb45968a2f02d6))) (q (q (w 0x172c25c832109a2 0xcc400786bb0d92 0x31340b58a7c89a3 0x5ae2e5854b0642) (w 0x176e2a58b431505 0xd944f280b51391 0x13442ed81850d4e 0xc840f486bb0d92)) (q (w 0x152c3378331001e 0x9744a543658b96 0x8a411180c10636 0x1c5c0ba8a2303d6) (w 0xc840f4854b06ca 0x13fa060c66f0032 0xd9625083a9041a 0x30625380c1136d)))))) (q (q (q (q (q (w 0x3060608551094d 0x622268c2451295 0x3041f745db94ce 0xab438b40c18e9e) (w 0x30600c80c10c17 0x10ec10087650dd5 0x19be18a85c7068e 0xc5438b832113d5)) (q (w 0x1aee00c80c10b8e 0xe82364c44d0851 0x2242365c05d0b92 0x30dc23787cd07da) (w 0x185c404867b0d36 0x110402483990236 0x4ec3ff8a170fe2 0x1d0c06683a10e86))) (q (q (w 0x1aec36585f30f2e 0xcc400783210aa2 0xd7a220c0c10b8e 0x156c2a885890c62) (w 0xe442a885c90f0e 0xcc400786bb0882 0x171c19080a9055a 0xfd4466435f8182)) (q (w 0x1b2e2a886308723 0x1fd419a83f50be9 0x1bd219ac5890a86 0x804106834d02ea) (w 0xe641fa846f038e 0x1e4c3c884190f12 0x1aec50b86cb066a 0xc842a880a9055a)))) (q (q (q (w 0x3042e38331001e 0x89a0e3c35f0882 0x1a6c1a6846f0732 0x3364217880902ea) (w 0x179c07d42278b8e 0x3ee23786a503a6 0x5d41a689510d55 0x8ec0c580fb1992)) (q (w 0x89c03e8285050e 0x154405482ad0092 0xcc400783210c4a 0x71c1af80c10b8e) (w 0x185c36384d681f7 0x1240e9811b151e 0x136c3e487c50732 0x3ec1fe83ff07ea))) (q (q (w 0xd7c22086bb0b1a 0x3ee06084b9038e 0x1e241cc8391186d 0x3ec3c984190f1e) (w 0x2a4198800f0d96 0x3ee0e3835f0882 0x29d20e9c1750691 0x3ec2784227841a)) (q (w 0xc8431281e9038e 0x3042e38331001e 0x3ee35d866b06be 0xc842aa8a1703cd) (w 0x3ec2e38331001e 0xc3c21141c78182 0x171c1a4834d12a2 0xd7e1cc8c36866b))))) (q (q (q (q (w 0xe463fe87ef0092 0x1e4c3c7841906bd 0x7c21afc3910b0a 0x5d4578811b09b2) (w 0x1f4143818b066a 0xc842f3883b19b2 0xd7c3104335855a 0x15a40e383350cfe)) (q (w 0x30435d80a901f6 0x26141f6808a866b 0xc842df83350117 0xab42e38331001e) (w 0x30405480fb0ad2 0x152c1f48796866b 0x22a19ac0fb066a 0x30423b80a9055a))) (q (q (w 0x18ca045c331001e 0x1d043e580cd07ea 0xd7a1c8c5850ffa 0x1e241cc83f5119a) (w 0x22c1afc3910f26 0x30423b81c70d76 0xd7a045c0fb066a 0x30423b808b0aae)) (q (w 0x3ec0e383350d76 0x1aec33580fb03ce 0x183418e408b8e9e 0x3c04589cd0183) (w 0x71e32d80fb8662 0xd3405a8b2d0bbd 0x29144f18285037a 0x7a42a8823f179a)))) (q (q (q (w 0x22c05482ad038e 0x2d431e43358642 0x2d0c1a68481050e 0xcc1ae818503aa) (w 0x22c15681e90a96 0x2a419a86350642 0x29120e3c65b038e 0x2f6219ac23f0bbe)) (q (w 0xd7e2aa835d847e 0x1ae418e8c3d01f5 0xcd207dc1c70ab6 0x3ec0e3855b03d2) (w 0xcd604580a9055a 0x8e40c480c91485 0xab407d81e91296 0xc74190808b0152))) (q (q (w 0xcd43294391866a 0xfa61908331001e 0xfa41c8818309c5 0x16fc07d81e909e2) (w 0xfa41908331001e 0xfa60ba89948723 0xab404586511999 0xbec1a343fd8152)) (q (w 0x290a1ffc2310312 0xbec0e944199776 0xc7420c818907fe 0x22c19081e907fa) (w 0x16cc19a80a9055a 0x5fc34d41d38722 0x1c1c222846b02ff 0xff62bc87410fde))))))) (q (q (q (q (q (q (w 0x1fcc385817f1971 0x1adc2ad83f507fa 0xab44cd81c704d6 0x3ec19a83210116) (w 0xe440e98a670aae 0x156c4db40fb8152 0x3ec2d686910b56 0x1a4c4cd40fb838e)) (q (w 0x4ec3998321055a 0x3ec0e3855b0622 0x1cca054c08b0152 0x3f450140fb9336) (w 0x14342ba851b038f 0xd240bd8b4b0bd6 0x74e18083210b8e 0x155450b85810e41))) (q (q (w 0xc842e38331001e 0xcd600c87250152 0x152c59683ed07c9 0xc842e383490266) (w 0xe4604580a90602 0x64401180670001 0x19bc08d811d0b06 0x1b342f3883b03e2)) (q (w 0x1c7c1c8872706ca 0x2f343918725066a 0x74c0db81c30456 0x5ec37580ed0072) (w 0xb1c00c846503d2 0xd240998b4b0402 0x2a418083210b8e 0x10cc41440238116)))) (q (q (q (w 0x3324578851b1406 0x3c0f48b4f0aea 0xd240998b4b0662 0x2a418083210b8e) (w 0x19441c040678116 0x20bc26484f08323 0xdf42ba8b030a96 0x7a42f580670322)) (q (w 0xc045a58331001e 0x19e04580a90b8e 0x30145ff80b514f5 0x171c1a48555142e) (w 0x8ac0c181850602 0xc845a581b7179a 0x185c45b884283a7 0x31c505811b0a72))) (q (q (w 0x13345018cc915e2 0x27c05a8b2d1606 0x4cc100861b00fa 0x171c4cd83010692) (w 0x2f340e18183030a 0x8c0e98321036e 0x19c1158331001e 0x8e054808b1696)) (q (w 0x16cc2a584cb17fd 0x6dc1158bcd0046 0x171c5a58067030a 0x22c05483010642) (w 0x8c0ba87168047 0xc0400c83210692 0x182c05485c70116 0x64200cc74f0032))))) (q (q (q (q (w 0x2dfa011cb4b0456 0x17241f740678aa2 0x15441908331001e 0x2a61ba87888117) (w 0x2cb2045c08b094d 0xc8414380a1081e 0x11940db89b70aa2 0x57c4f2834d0386)) (q (w 0xc840f4808b0032 0x2dbc3f940a18aa2 0x2a42bf870b0f9e 0x11bc34d86e9060e) (w 0x28401b808b1992 0x1c4c1fb87888117 0x22c07b857f0143 0xcc4007801900ce))) (q (q (w 0x29f4353857280cf 0x19e03384a68117 0x172c054c5ab136d 0x14a033c4a700ce) (w 0xa7419085cb024e 0x1492029c551136e 0x88c18d82690476 0x5941908349069a)) (q (w 0x118c00c806700a6 0x1efa033c4a70aa2 0x6dc51140f78af2 0x6a093c3210d0a) (w 0x221a061c0c30376 0x10340f58a23024e 0xa1c11d864f0186 0x58c04d8551050a)))) (q (q (q (w 0x103405f40c38642 0xa145bf824504be 0x265c14040bf8136 0x1554512834d048a) (w 0x26c0b580bf0b56 0x230205fc32102c6 0x91412f82b50036 0xc8404d82850512)) (q (w 0xd3405e88868037 0x2fc00d85ab0692 0x26c0b183210186 0x14c5cd80ea8037) (w 0x26c096801b094e 0x11940f4806702c6 0x64198800f0642 0x262200dc4a70956))) (q (q (w 0xc9c5f5405389ca 0x2f62a5848080cf 0x30d205fc5c11839 0x26c38b40c382de) (w 0x5ae2e08c5c824f 0x2d7a0c8c26b1255 0x170c37841bb8b96 0x9161928bb083a7)) (q (w 0xaea12fc05d0631 0xc7c4cd4281830e 0xaee19389e2853b 0x3012183c31f17e5) (w 0xaf40844319864e 0xc6e2a78c1a8213 0x321a19ac5c11435 0xcb45ce43758962)))))) (q (q (q (q (q (w 0xf962e285a68723 0x29f21b7c54506dd 0x172c0ea43fd855e 0x2b609e80ac83ab) (w 0x21a21ffc54d0a41 0x17041b7440d88c2 0x3ee18f80fa86df 0x7521fec5cb07f9)) (q (w 0xe6c1c441d58a96 0xcc40078aaa881f 0x106664b801b0032 0x14e029827b05b9) (w 0x62213dc2ff133d 0x10620eac2fb03aa 0x1ee200dc01b139a 0x1c5c37c87bd167a))) (q (q (w 0x2c0c0f182f68833 0xbde18085c711ce 0x10be37e84370dd9 0xdf458184cd0831) (w 0x7a417b84770402 0x58c0b285c70602 0x110600d8b4b0032 0x484072837b0c35)) (q (w 0x2d2c220854b1406 0x6c18085c708ca 0x1b3a090c01902be 0xb7455d8b871612) (w 0xc8409082ab055e 0x6c2e383010032 0xa9418381888243 0xd2c0f582f70556)))) (q (q (q (w 0xc8418081210692 0x1bd2090c01b0b8e 0x2e217bc793149e 0x1e5c37a8307841a) (w 0x285a1bdc7930f1e 0x48461044418aaa 0x2ddc04d80588243 0x166190834d07da)) (q (w 0x234a0a8c5c702a1 0xdf45c744458b8e 0x2a0a231c5c7061e 0x1faa211c3130846) (w 0xe8438187f5060e 0xf420743078b12 0x17ac0d244818dea 0xbda255c01b0242))) (q (q (w 0xbde37a8793041a 0x30dc1ab81c10011 0x1bec38287010942 0x2dbc3f640099992) (w 0x1f241b287c48383 0x8341758a4e89af 0x24c00484d70382 0x162c37486ad0d8e)) (q (w 0x3324237869b0d3e 0x12e45468b6b06f6 0x144c2328b770956 0x58c0b281330aa2) (w 0x3c2e383210bd6 0x6400d81210662 0xbac157848c85d7 0x48400c846502c6))))) (q (q (q (q (w 0xc1c1bd42eb8036 0xc1e00d81210bd6 0x1e4417b84bb0901 0xdc4313862885ef) (w 0xddc1ac8197039e 0xe241c581f103de 0x73e2528a4f007a 0x1c0c3fa8227041a)) (q (w 0x150c20a82f70b12 0x179c37488490742 0x332423786a50d36 0x17ac1358307090a) (w 0x16217bc01b0242 0x2dc202ccb77055a 0x15b2183c3210452 0xdc62e38321054a))) (q (q (w 0x279401b81b70671 0x171c1908c6b069a 0x78408688488673 0xdc18a834b0462) (w 0xbdc19c82ab055a 0xc842a8846500b2 0x48417585eb0b8e 0xcc400780190036)) (q (w 0xc8400b410d83d2 0x7862228189002f 0xdc42e38321021a 0x622086c01b05d6) (w 0x43417bc151060e 0xbac1b885c70032 0x73c113410d8036 0x135c0e0820d06ca)))) (q (q (q (w 0x1b1c2c580930012 0x1a7c2f386e90d5a 0xdec23786a50d36 0x158c04940099992) (w 0x1a6c34e86e91032 0x1504219852b08d2 0xc541a582311466 0xa2c15582ad006e)) (q (w 0x9ac66480090672 0x2a342f584b90a26 0xc840868b6b00b2 0x171c17581210aa2) (w 0xcc400780190036 0x6417b81e908ca 0x6c17583710b8e 0x2c7c00d81210be6))) (q (q (w 0x3e3d980098032 0xa841d3405982ce 0x13ec27f85310a5e 0x30da049c55f0aca) (w 0x2bc446e410d8cee 0x4863b08729172a 0xc7425385790c1a 0x18345de80928383)) (q (w 0x32dc25388190d8e 0x21c08e86150c2e 0x1c943fe8039041a 0x7043ae88050e0e) (w 0x1f3c2bc87ca8127 0x24e31a80930383 0xfec39285790e51 0x18d404981c1039f)))))))) (q (q (q (q (q (q (w 0x15e44ef81208127 0x48619085cf0126 0x23744ef83570fdd 0x1d7438387250072) (w 0xc842e780930242 0x5dc31a81c1039e 0x164099800f02f2 0x41e0ee81068127)) (q (w 0xc842bf83930f1a 0x24c02c87e90aa2 0x1da447241218012 0x172403e818b0fc6) (w 0xe4c3f082850506 0x5d437f80390af6 0x1d543f48121055a 0x4cc004832103d2))) (q (q (w 0x486049855100b2 0x7062a8835d07dd 0x1544190823f020d 0x2e542bf82b1020f) (w 0x47430a868907b6 0x16fc0e084eb15e2 0x7062a885cf0642 0x1ca42bf81070a05)) (q (w 0xfec39441cf810e 0x41c5b0857f100e 0x5dc3a781cf0382 0x164049812102f2) (w 0x41c3c441c18266 0x1640e087cf0afe 0x24e09081770126 0x171c19080530045)))) (q (q (q (w 0x1643a740238602 0x41e0868af280a7 0x48600789530d9d 0x27f438241c18126) (w 0x77638387090e02 0x1ffc3fe85150abd 0xe8c336422789f6 0x65c1d884fd0c5a)) (q (w 0xd8424387ef0fda 0xf640ee8011044e 0x185c363881911ba 0x21c08e86150d12) (w 0xe3c22484788023 0x33cc2c184fd0fb6 0x441f683fb1006 0xaac5a5820103e2))) (q (q (w 0x18dc2388b87034e 0x21c08e86170d8e 0x118c58184cd04d6 0x462e3830103d2) (w 0x21ba0cbc53f0ca9 0x462ea80110072 0x440d3cc410f95 0x18340118463032e)) (q (w 0x171c09981e90602 0x24c0e0828100a6 0x46007817702f2 0x8e38385850de9) (w 0x1e4c3c789fd07b1 0x7762c28b610f2e 0x7743fe8bbd0885 0x185c40c86890d8e))))) (q (q (q (q (w 0x776043811d0c2a 0x1c94113c5850e25 0xa8401c81dc8543 0x11dc22086210046) (w 0x3c0bc81770022 0x171c09983210382 0x1f7a008c0530126 0x1e32011c7e10882)) (q (w 0x443f085eb0b12 0x1c720e0c0090126 0x7763e18b7711ba 0x2eac39c80cd11ad) (w 0x7740ba816d0dfe 0x17ac02483570f1a 0x12e42e480230fc6 0x2419887c30382))) (q (q (w 0x442a880530266 0x5b604985c70642 0x70645084d313a1 0x134a0eec5ff0e41) (w 0xfec4e881c10072 0x17ac4a988488383 0xbae45786f48543 0x1e2c3c9841f06b5)) (q (w 0x2b4c57942f78e5e 0x162c3eb87d3041a 0xbde4a982eb05ee 0x7041ee83570fe1) (w 0x185c34486c705ee 0x7060438cd90c2a 0x1c8c066835715dd 0x1c34375871f0e26)))) (q (q (q (w 0x8345ba41c18382 0x1f243e286170942 0x7043e686fb00be 0xa842e48a8d0bd6) (w 0x5b40b9817902ee 0xc8402980110aa2 0x24c2e380590266 0x1a640de8b7c8023)) (q (w 0xc840f480330116 0x5e42e582af0a96 0x3c0b380110c8e 0x172c0604033894e) (w 0xce25380330022 0x160c3a984cd1791 0x30dc37486c309fa 0x1d6c3ae8af1174a))) (q (q (w 0x14e0b3817905da 0x14c02cc5850e95 0x59c3a8875d0eae 0x23940c58b7c80a7) (w 0xc842ea808700bf 0xabc5a582010a96 0x4cc5788953034e 0x14c0b3864702f2)) (q (w 0x44007803300ba 0x11d4214857680a7 0xabc2a580530342 0x7a4019800f0022) (w 0x14c220812080a7 0xc8401980110b96 0x14e2a584668067 0x191c0e782af00bd)))))) (q (q (q (w 0x152c1908af10266 0x3c0b381790022 0x1c2c106880080bf 0x12a2045c41d0afe) (w 0x17245ae808b00be 0x5e42a5832107de 0x191c0b3803300a6 0xcc5758011001e)) (q (w 0x2cda008c0110a96 0xc8407f4033854a 0xbf413b40538b9e 0x22e111818880bf) (w 0x1c3a049c13d0dd9 0x173c00740ff9316 0x3fc09a80928243 0x77c19081d48127))) (q (q (w 0x6140e183fc82db 0xdd42b941a18a96 0xabc2a5825d04d2 0xc043c341a78b96) (w 0xc842e381c18692 0x1eec0088cb50b0a 0x2ffc26e8380839f 0xf920eac5c71606)) (q (w 0x11242bb42778a7e 0x75400487b304ee 0xaac2e383210696 0x32d40088371039e) (w 0x32d40e782ab096a 0xdc42e3832103c2 0xe7c011196a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,27202970889757340920266758),(2,123160269013145),(4,106115153797167),(7,123158255820847),(8,8191318245162452525103),(9,693282995252667918627511648273),(10,981863889644150799),(11,9445818439364641104032),(12,869295344000442415),(13,1135013221251162159),(15,8043744286519219970071),(17,633893008151223273250804777056),(19,1585388571379499040),(20,126033247002113479417102347),(22,711652313672720417),(23,9445872508951938695356),(24,435611613005585348834451548376439198056462),(25,77378373754335464888115360),(27,702645114417979425),(41,4868335436231502411322187054260368),(42,133605629599925),(44,102265185525790),(46,139104932995265),(47,9445602263283321266321),(51,133603280773303),(52,1022572930636017775533137494096),(53,34456525915544701768908806),(56,9445773419313433657519),(61,1094475326778867880),(65,284760365027428267926410158112),(69,869293696008650897),(70,85768416796697),(73,5829873772406635765791),(76,1785915),(80,7896044216647773003834),(83,138554706624528),(84,141304157634803),(86,1072082975572320985181528924174),(89,1786042),(92,299615645461932316529529192465),(93,16624574905800796888285198),(94,1121502422369714342),(95,1139547611231748280),(96,77380550704347535111577783),(97,1112495222443712657),(98,65288783476248604570755208),(100,15772033197),(104,711654509138894875),(108,85772108308513),(109,42540285907390561996526975170991505582),(110,282277532887434866873424109578),(122,127008559800489),(123,2064499),(124,83571004678233),(125,9445602263284059414556),(127,5829873772406635765784),(129,2064475),(130,1523819),(131,279805884750227058821179777038),(132,68010268680575253254316185),(134,1661884893187670030),(139,255042247670697459528776204305),(144,141300197679151),(147,100615985487896),(168,1139516820207952017),(174,3579078225696647274521),(180,128657827487930),(181,1139547611231649980),(182,76171513983568989845381297),(190,37783396393906147640672288),(191,13023865240132715405329),(192,222104838832168),(200,711652309847171095),(203,76473708765680674817933492),(208,76171514204247570341306537),(210,1917114),(211,75264524470952838343073969),(214,1058448728514674830),(217,138554572750960),(218,1004402778501988382),(221,9187347846252058771629),(224,77380587377136758250799162),(227,9335047902930104754333),(228,869292046472192081),(229,136904701305001),(231,74962330040155462228697135),(233,1139544862318100653),(234,344406966300796451057163960318324695769256),(235,77380587624863327474647220),(238,128655343943704),(240,633901773564405268765625188512),(242,16912957547),(243,16242262202),(245,1121502422705299616),(251,470474041341881942148440776846),(254,6863008500583537827867),(259,13208337187767973240879),(260,14966800566),(263,9150422813660022513722),(264,4316911943906366947368),(265,16913350874),(266,436896997509955606),(268,9335169526511208620205),(272,1085471975546167438),(275,102264782872600),(278,138553096126494),(290,9445602261634590695581),(296,2064443),(297,2064570),(299,1917019),(303,1139543762806513837),(307,1916987),(310,100061396852759),(311,128655344189494),(317,106115422724250),(320,9335169527061300125869),(324,609139647826851840417896710294),(326,1917146),(327,1842038771873669164),(328,138554169868318),(329,26296534923593984359268377),(331,309519165923789298674753200160),(333,1827002),(334,9445602263284059447449),(337,138554170400983),(340,77380587629369125856796853),(344,1035930174715650106),(346,73148535338233315013877929),(347,10603585551),(349,73450729886136926427553966),(353,93698761629661308643491862),(356,77380440041904089104580789),(357,284752506234715910802440798214),(363,7084252339176946802719),(371,105565599457344),(373,119859250855952),(374,8855148803289835233310),(376,77380587377136758049472665),(378,34155733468806181718056982),(380,37478951172067865624117276),(387,9445602261084029583505),(390,16308953266),(392,138555110088887),(395,133056612270176),(396,8523238036351483216022),(397,133605361377430),(398,16913416426),(409,10551803340134145040398),(410,76473745663680668939780273),(414,31435871654542306642878486),(415,135256105353447),(418,869298094524989600),(423,1080963972637270070),(425,8855419025868774957083),(430,76171477328801309893550263),(431,76171477315283913941672119),(438,3357699280217485934598),(439,76473745663680668939780263),(440,1139516820879220896),(442,75264524651099022461124785),(446,1080963428250927248),(451,1616854395612930118),(456,633900564749477784462659281046),(457,1008906933858443360),(459,8228117154968917844127),(464,136355146842232),(469,123159933321309),(470,5192910949338164388774541834518672),(471,869298644482097320),(474,12618090910408166268950),(482,128655343992862),(483,711654512695975969),(487,127243722573444371188432916),(489,136355147104376),(500,77378373754333814680920209),(503,16913350842),(505,86867928424473),(511,16376553703),(513,131957100593264),(517,1121520016837296279),(518,7932955723595909374094),(519,1504255606821888014),(524,74962255937888704862625840),(525,128658297012326),(526,8855274904080005603375),(528,15705006263),(529,344406633993681137557845432894844975874225),(534,123709823869082),(535,8043483056850581823504),(538,9335137974922853679277),(541,9334921800491069579409),(542,133051510644766),(543,16913219770),(546,9335137974922853589152),(547,119859250970654),(557,1135007723425087518),(561,76473413397076021429518480),(568,139101174456498),(571,16980517099),(580,138550948593688),(583,1139532766213791901),(585,131957100331120),(595,16913416378),(607,139101174456347),(608,8264843959342521901073),(611,79171347030047),(616,40878669783020095706758842046611833000),(618,31133086873864435977625614),(633,138554707279968),(634,77378373754335464216854673),(636,9445840982104406974639),(641,7896044219949998620695),(643,130307833077937),(644,1139544861982597307),(645,963870386016215063),(648,100953939833753197487767566),(652,93696068076206599713513494),(653,1139540462862344379),(657,9298276039460415545527),(665,128657491755072),(672,1139544861915488429),(675,9445854492903893352638),(686,1020099166546597742856454406176),(691,1008885483583037465),(693,77378373754331615590588561),(695,2951812344557387202574),(696,633901471628336989659062911192),(698,8855504605810728960144),(699,16242131130),(713,5192920855579336619282642838675606),(714,864774697848676383),(715,711652310518341665),(716,119859250921496),(721,1139547611231781084),(740,9076883580982811697342),(744,213856219643910),(745,1860017436120989718),(747,6125540256393235927987932551790632),(748,4316799350066922192914),(749,9113560866108191482001),(750,119859251167286),(752,1508763056686546982),(753,31133086873872682381991961),(754,3514655),(755,3547439),(756,4464580488031405129753),(757,1139544309341053111),(758,1824011181036806216),(759,5132063721132262452501692340953256),(760,711654513232846881),(763,138554707411056),(764,3547409),(769,3449113),(770,3514649),(771,3547417),(772,40878426302497289016489102484278984849),(775,9334921798841869459628),(776,1837521980522823709),(780,128105185640615),(781,626472015937594205542758580374),(782,220455571390504),(783,1080990361923018823),(785,3186983),(786,9445827471305524887735),(789,71939756745749018392068128),(791,138555109621880),(792,1108007568553730201),(794,138555110080632),(795,3481903),(797,1508754259519782934),(800,1819518576525467666),(801,3055923),(802,1589801458478759958),(803,1121520015226888345),(806,3547447),(808,1085473625619234989),(815,3547457),(816,100957481266341228285886534),(817,3099395317538511470598),(818,3318099),(819,222656742391880),(820,8523265060698026549423),(821,85768416796703),(824,869297544500756648),(825,3579060201952221806617),(829,3481935),(830,3514703),(832,1824024375511933004),(835,3383639),(836,3449175),(838,3514711),(843,1139543212648366288),(848,34156139337732941200875552),(849,4464634531228745654297),(851,616568195125877223662843969680),(852,76171403523809518980440247),(855,2941263),(856,77380144655278989490184361),(862,11142297321521979711530),(863,33853797224871843798024232),(864,86441553801710807428620317),(867,3481969),(868,139103120875677),(873,77378373754336014106886289),(874,9445827472955396571326),(876,3088737),(877,7010609527555859144861),(884,3383631),(946,11142049619144025038865),(980,138553498271803),(1028,3383583),(1031,9150621011627119288416),(1032,3088695),(1034,19647110820264355939139598),(1035,855786745483468827),(1036,3449209),(1037,299615645461891771489036132384),(1038,8264979067335235330075),(1039,3383599),(1040,299615645461932312132019552281),(1041,36574286124865180886564896),(1043,13872496542763753201752),(1046,1117027963626176743),(1047,9335160517662149714107),(1048,36573843430029008950460454),(1049,8855148803293056737310),(1050,1914087023150120998),(1051,792359005730142069743468085280),(1052,1589837196700614712),(1053,3547423),(1056,11806425149669892284448),(1058,1292558934397468686),(1059,12987016787981636935697),(1060,15705260218),(1065,11437526296992653131814),(1066,36574286124867380446691360),(1067,77378373754334915065176224),(1068,138548129259536),(1070,139104933011634),(1074,869296444452176025),(1075,9445804949459097542846),(1077,3514721),(1078,2892097),(1082,3449143),(1084,240188175866838093827227697166),(1088,138551015743643),(1090,31435871654537908059422734),(1092,5192920838652308857113610638590108),(1094,9335043399330678808736),(1095,106115288629401),(1096,133605361385687),(1098,3383607),(1099,36574286084320138514333728),(1100,633900564823282797148319973528),(1102,1292563332980850710),(1103,1292563883072208918),(1104,36573216146123571549315086),(1106,3088727),(1107,2547999),(1110,77380587377136757646925984),(1112,9150593984536427307062),(1113,2892119),(1116,31133049948863736691679246),(1117,633901771793504321392531013792),(1119,106115422896301),(1122,29319845722916825407553568),(1123,102815008776282),(1124,1085473625686343855),(1130,195164521971718),(1134,26599578080260235488075790),(1135,7121298999197371179162),(1136,13208413754460270542886),(1138,14508844000472858901004302),(1139,106115422937269),(1140,130857655836845),(1141,1116994424628682904),(1143,135804183306390),(1145,7121298999197841113265),(1146,67102393467518591576514710),(1147,67103315944334965215543449),(1148,8486484158686758821927),(1149,104466222637107),(1150,5111756537009870926571554578071694),(1152,5192910935131994583077511188709528),(1153,1918659564040838266886),(1155,13872496542762679066649),(1158,1116998270905163831),(1160,13872496542762075086873),(1164,1139544862318485724),(1165,136352327213111),(1168,76473745650164369345388712),(1170,8264825944947636494359),(1171,9445872510600199282875),(1172,589316889613090752299999297711),(1175,3449191),(1176,1139533315969605789),(1178,13872496542762007986201),(1180,299615645646426766220475121711),(1181,77380440041889242476322985),(1183,609136019573621941037566320790),(1185,9445602264933125718176),(1186,1121531562246783191),(1187,1094477526070509718),(1188,1094479175606526106),(1189,609136019573626447386241253544),(1191,106115422855322),(1192,1076466426163077280),(1193,139103322226907),(1196,12987016787981636993041),(1197,8539503583083389777641702368403494),(1198,12986944727638752886809),(1199,1139516821147066461),(1200,6715398548333900587023),(1201,15839617255),(1202,26599578134303431016529942),(1203,10551929440923711389721),(1205,1108016365720494255),(1206,3357685765020355543046),(1208,16926990841650492131688462),(1211,29319698144468883111936022),(1212,77378373754336014710841497),(1213,1364647868610920486),(1214,47691247242401429464263490322118737945),(1215,134702926618805),(1216,1292586425275514912),(1219,74355948497810652570984617),(1220,9445840982104406974647),(1222,1292563883072307222),(1223,29319698112917294823981078),(1224,1657386792527921249),(1227,126455716888743),(1231,106115490078874),(1235,1585386372356341792),(1236,41875712513946505669041804292828577966),(1237,10551929453568162258970),(1238,37481017459623294560436276),(1239,136905506611381),(1240,131957033582759),(1241,29319845722928921377816598),(1242,1117015867790123191),(1243,138555110113523),(1246,11437373169657520209951),(1247,34155991790804699544371238),(1248,1139540463198109884),(1249,1139543212715376828),(1250,36574286084320138514137113),(1251,1288047087694594065),(1253,14698602650),(1254,16308986039),(1255,9445827471305524863159),(1258,9445602264933594505265),(1260,12618009843415447429145),(1261,68461732787898108778399429138489737248),(1262,6957500395825312273116320831569952),(1263,9445818460257979449527),(1264,9445818460257979474103),(1266,5192891128091365998974315441422480),(1267,1085473625619144864),(1272,133606435258599),(1276,15090940898555117887506),(1277,4464548965583463874585),(1279,12618099930801560543254),(1280,1925351),(1281,139101174456474),(1282,9335160519312491135166),(1283,8080529691580627828893),(1284,1089975575979147418),(1285,29319845686869884500394006),(1286,1396214294534086678),(1287,1950157048700657686),(1288,1540287703315832854),(1291,9445840980455743799486),(1294,15839617199),(1296,9187586566722613395646),(1298,1112495222980583577),(1301,8929079918971267236020),(1302,181970382438406),(1307,609138438937614911677258981398),(1310,10551785325185745502233),(1312,32039854976035745423245318),(1313,9445602263284059603117),(1315,1121528814004191399),(1319,34156139337730741036646417),(1320,1035945574924869696),(1322,10551929453568162258958),(1327,633901771793504325239814955153),(1328,103916332564659),(1332,1661881594719895584),(1333,4169450606599229603872),(1334,12987052816778589241376),(1336,100067437822119),(1338,34155991763778151360233489),(1340,16926990841650492131713038),(1343,633901471628318969759236808884),(1344,2023659),(1345,609139646351094299023111520422),(1346,67102393575606632236392590),(1347,34156139337718097458356256),(1349,9445827471306129129662),(1350,9445827469656861687998),(1351,1585329197751697440),(1352,9445854489604351525047),(1353,128655075008566),(1354,9664847919),(1355,1139516820946280621),(1356,1116992773347090489),(1358,102266796220470),(1360,1842004685268148230),(1365,122060489056415),(1366,104466155479194),(1369,9445872510600199184563),(1370,1094479175673667765),(1373,120409141239967),(1374,77378373754333815486283933),(1375,9113560868307818774685),(1376,15532703509397612847192),(1377,77378373754333815150731409),(1381,135256239194294),(1382,1121502422705299632),(1383,1108016365720486062),(1391,1445686270402904102),(1392,1974507),(1393,1139532766213546138),(1394,77380587606847830393061553),(1395,8486511180284925698087),(1397,139104933036275),(1398,16980582643),(1400,86871082655759),(1401,1657386792259026961),(1402,12617969311018801094687),(1403,8855274911783164182555),(1404,12987070831177165439005),(1405,26296202859679909463449614),(1408,7010596014008063877262),(1409,77380587624863328548389044),(1410,104466155511989),(1411,1071961177335390377),(1412,77380587624863328481271981),(1413,76473487170543716476027053),(1414,8781492448434943377550),(1415,96217938911248),(1417,1925295),(1418,1585329197751664672),(1421,36574175471427282584936465),(1422,122060220588191),(1423,14429905055),(1426,9150620988537844391975),(1427,9445827471305525092542),(1429,869298644482162856),(1430,1121523865061171383),(1432,120410953179295),(1433,9187347847900856393888),(1434,1139547611231781052),(1437,77380587606847830393061548),(1439,16309215410),(1440,633900564823282805945486737575),(1441,42540407648905925585199459272481996967),(1442,8744797145060078903469),(1445,1139516821147680944),(1448,9445854489604351516841),(1454,138550948642846),(1457,136349643120727),(1458,9150404799260976144438),(1459,1008923974476701785),(1460,103915929870504),(1462,1117015863091470423),(1463,12322888965331752443921),(1465,77378373754333265327890592),(1467,1117015867252736089),(1468,122058072834134),(1472,133605092704438),(1473,9445840980455139557551),(1475,842273747646120104),(1479,9445602263833748349104),(1480,633883637795520631962732953768),(1481,824257699600760999),(1482,1135033558256771143),(1483,633900564749477784462659281063),(1484,1139516821281865896),(1487,7084252339176946802713),(1488,74962477695186041887326374),(1489,135255433797798),(1491,9298276032309361516649),(1493,1008885488952279121),(1495,67102393575606632236400793),(1498,135255433863343),(1499,15503646895),(1501,1135039063466533041),(1502,9150675058121249792105),(1504,1860043276859138070),(1505,106115557187752),(1506,9187564022332975931565),(1508,9335115474518849102011),(1511,16175169771),(1512,134156727574711),(1514,15101296859),(1518,9445602263284059594925),(1519,77378373754336014710988969),(1521,1841989291971141638),(1522,1917043),(1524,7121285486199533084817),(1526,136904701305007),(1527,1139534415615213723),(1530,5192923331157036152180845588152492),(1531,42540427928839346926844221211933089964),(1532,77380587606847827305947308),(1533,131957369184428),(1534,1135041808822624435),(1535,5192923331157036152180845588152497),(1542,9445840982104205877438),(1543,9445827471305323765950),(1546,981870484633411611),(1551,1523827),(1552,1982650),(1553,34155733486820580227538966),(1554,11437373169657520111647),(1555,9445602263833278406801),(1556,1139545961963937973),(1557,11806425149670160719904),(1558,11437247068317056942099),(1561,77378373754336013972668561),(1563,1504258906229702670),(1566,2105579),(1572,14899961883),(1573,8781505959783715618831),(1576,101716839465128),(1577,1085473625216540847),(1579,15237276345301798739990),(1584,36574175471427282584993817),(1586,29319845686869884500394001),(1589,1139516820946149533),(1591,7896026205551489368087),(1594,42540407648905925585199459272481988775),(1598,9076653872110431019174),(1599,4990071982908164497597329575370921),(1602,65288746582760457151651976),(1615,1071961176731140142),(1616,102816619585650),(1617,136345952133207),(1622,26296202859679909463449626),(1624,1917053),(1626,2064626),(1633,1004388484850630684),(1636,131951059804241),(1638,869297544702034088),(1639,8781519478279716069545),(1640,871584749912597875665628561425),(1644,1288055334098952214),(1645,10551929449170115747865),(1650,14966808759),(1651,1982555),(1653,1000352270272777440785355505693),(1660,128657893621851),(1664,139104933011679),(1668,1982698),(1673,1139533313822007450),(1677,47755779860478496921092122),(1678,1925343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576210 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ac1a683010845 0xdc40e7854b055e 0x441908cb50b8e 0x9de1ce8c36839f) (w 0x41a150c311039d 0x1e3c250803d073a 0x1e243cb87930dea 0xbde3748c36820f)) (q (w 0x171c00882ab0381 0x70613382a10642 0x62444684491091 0x17ac1b880090f66) (w 0x73c00883210382 0xf408641c18542 0x203c5d586ff15e6 0x8e3e187e30046))) (q (q (w 0x1f4c09b80cd022d 0xbac2c584470e6e 0x14c1f689530f5e 0x1f401183ad0212) (w 0x8040db8107050e 0xc1c1a4834d062a 0x12e400880090556 0x70454685510bd6)) (q (w 0xa840e785c70642 0xbdc36b402383d2 0x1f4c00a8935073a 0x162c3e087db0fae) (w 0x112429582eb0b32 0x7a4118888d0a82 0xab43d987870116 0x241a4834b0516)))) (q (q (q (w 0x2a342f5801106e2 0x73c2e383210382 0x8c5cc80230542 0x78400882a106e2) (w 0xc8415085c706e2 0x13bc3b340118022 0x66427681f8802b 0x6742778ba08047)) (q (w 0xfd43c640538aaa 0x2c4c18e408b8f12 0x4260088767020f 0x1b5a086cb130ecd) (w 0x1d9a08bc8271782 0x1ac209bc555176a 0xfd456041c18642 0x1bfc2608754839f))) (q (q (w 0x443b341e1878e 0x87c4a181888543 0x5e00b83210ece 0xfba17bc55106b9) (w 0x13b431243319706 0x1fa41fa87ce8673 0x1d9c2a8833086b7 0xc84084801105ee)) (q (w 0x4262bf87868023 0x8fc29184e91351 0xfbc1908551139e 0x15ec3fc42f78b92) (w 0x2ac2b24361900e 0x2b440c811d00ae 0x1b34362883b0bf2 0x2ef402bc39d15e6))))) (q (q (q (q (w 0x2ae392875d0e0e 0x2e9c3b080570e15 0x18d405585790e52 0x5e457885f700af) (w 0x4cc58f84f30157 0x2b610080090022 0x13ca1b2c1350e71 0x4f437c43778012)) (q (w 0x15c049845a827b 0xc1c0db8af10506 0xbec17f85f70312 0x2b458e834912a2) (w 0x155c19089890402 0x2ac1bb40ad8022 0x83405340ab8266 0x13cc0bc85f7014f))) (q (q (w 0x2b41a68b1d0156 0x2ae00480110642 0xa9418e80c90311 0x42056c0ab0556) (w 0x29c02b40c9963a 0x4cc0bc8af10bee 0xd2a02bc00909e6 0x2b406480571656)) (q (w 0xc8405582a50556 0x442ab89b70ece 0x29e11c8b9280af 0x2622055cb8705b9) (w 0xd7418e40ad89da 0x442ab8057015a 0x29e5ee80a680af 0x4402b85570c61)))) (q (q (q (w 0x2bdc4e3870480af 0x3260b381790eb6 0x32202bc057094d 0x26dc02b40c98266) (w 0x31fa02bc0110aae 0x30402b431d830a 0xc8415582b48183 0x30606084a6856b)) (q (w 0xc84546835f07dd 0x1e3202bc0570182 0x155c35440c18f52 0x2af21aec0570022) (w 0xc84019435f854a 0xd7e190835e8067 0x442ab82f706b9 0xc844ef80570642))) (q (q (w 0xaac18e401180ae 0x9e41f540578642 0x2fd45ff8a4308e2 0x9e62ab830111ce) (w 0x1eca17bc3210c11 0x5cc074435d8832 0x13341ae81971406 0x27c17b84631606)) (q (w 0x8041a18b1f0c36 0x155c13c82810602 0x2d2a0cbc0110542 0x9e414081970c1e) (w 0x7520cbc0110542 0xd2c01983490556 0x441808321032e 0x65e008830100ce)))))) (q (q (q (q (q (w 0x19c18081c10bdd 0x65e0088301032e 0xc040eac8e717fd 0x280c09181f68543) (w 0x75418083211696 0xa8400841238602 0x1ecc2508a6a83ab 0x2ddc3dc87b50f7a)) (q (w 0x11240eb41f78266 0x13340fb817301d2 0x2e3c1568b031406 0xc0409181d51696) (w 0x8a091c1970022 0xc841408ccd0436 0x2ffa0eac2790047 0x754091834b0066))) (q (q (w 0x65c01183010642 0x8645c840238022 0xce19081c1043e 0x65c01980670045) (w 0x3084011c0110602 0x19e4c3894a8067 0x48e3c7858b0fa5 0x1e1c3d989530131)) (q (w 0x8c3b380110012 0x1cac0a486ee832f 0x1d3a049c09301fe 0x2e3a07fc733026a) (w 0x8c0d24135861e 0xcc19081970672 0xce2c487e08047 0x1e3a0cbc43d0e95)))) (q (q (q (w 0x16143f241c18b0a 0x16143c941d58f1a 0x7de2c2879683af 0xd3210cc08b0f2d) (w 0xc845b942798436 0xa861b881888503 0x32217bca970311 0x3c3b340c982e6)) (q (w 0xd2c2f58bfe8673 0xd0e1b883210602 0x27021aec3131865 0xc5423e834b0a0e) (w 0x254c1464377889e 0x15541908a170672 0x14a1bdc0110046 0x13bc312882f00ae))) (q (q (w 0x8c2aa832106f6 0x4601189e10022 0x8e00881210ecd 0x8a029c14512b1) (w 0x8e00885c7020e 0x4401185c70151 0x8e14f881a8023 0x1ed43cd87b90e2e)) (q (w 0x16542cb874c80af 0x15e02b87668153 0x41e3cd815b161d 0x251a090c1590e2d) (w 0x8fc1938551127e 0xc461888cb482b7 0x4c202bc01100ad 0x41e099809b020e))))) (q (q (q (q (w 0x27e3d7809f16f1 0xdee3cd81470e9d 0xe062c8858f1189 0x1e121d1c32f175d) (w 0xcbc54243a78afe 0xf96008879a875b 0xf9409080f900ad 0x3e619382e080af)) (q (w 0xb9418583ab1189 0x1d9c105846501f2 0x3e61f283110862 0xc463d889cd19cd) (w 0x33ac23583c90ccd 0x206432b869b104e 0x1854404839f074a 0x1eea1d2c119131e))) (q (q (w 0x1f40ad8b790106 0x1d3c39984a1074a 0xc4407280e30f6a 0x1d9c1f280f9018e) (w 0xfd404f80568107 0x2ebc3a740838106 0x51c0998057064e 0x1d3a02bc3e50106)) (q (w 0x37c399409f8136 0x51c02b874f01f3 0x1ee41f2808302a6 0x20e53484fe80af) (w 0x1d9c250820b0732 0xfd44da87ae82b7 0xf943da846502b6 0x27c197812c82b7)))) (q (q (q (w 0x51c0ac87170e9e 0x27e1f2815b0266 0x4c216bc2d70e99 0x3843994131865e) (w 0x54c0a3874f0166 0x4404f879b02b6 0x18aa02bc7b900ae 0x160404fc7b709da)) (q (w 0x1ebc1fa89cd0f76 0x162404f415b8942 0x1ebc0ad83f50f0e 0x11943da84a1136a) (w 0x51c395409f80ae 0x4820adc2d702a6 0xdec196879b020e 0x1ee402b8011013e))) (q (q (w 0x1e4c2c587d680af 0x15e02b87bc813f 0x2aca083c3271291 0x15fc15842d784c2) (w 0x11dc68442b1972a 0x6944e68057196a 0xc4457080568623 0x1e6c0a980f88623)) (q (w 0xe9667387b081f3 0xb2a1d5c1530e65 0x5cc1bb42cb8772 0x1d6c011870e86ef) (w 0xee62aa882c8047 0x11ea0c8c19118dd 0x151451543e58b9e 0x1066486876e87fb))))))) (q (q (q (q (q (q (w 0xb438e85670ea9 0x91615c8244805b 0x16fa20fc299146d 0x2cca211c4e90646) (w 0xe6c632443d8456 0xafc49d8b328883 0xf437c42bf8b96 0x116e1cc87d68887)) (q (w 0x1d5213cc2bd04f1 0x56c3d087390272 0x118e44f811882b7 0x1b4a232c3990eb5) (w 0x5be0b784678646 0x251223cc2291665 0x26dc228848188b2 0x130c12b44518a9e))) (q (q (w 0xca403844878b72 0x1ccc0a5871680e3 0x129627484f8891b 0x23da254c32905c1) (w 0x12ae06f832b08c2 0x256a080c10105b9 0x2bc40f744b5852a 0x130644f8cd88977)) (q (w 0x1c6a269c6030cb1 0x1dd226bc7210b0e 0x6fc19a44d99526 0xfb44088826837f) (w 0x63c1f087b910a6 0x1ed43b385b909ca 0x1edc4b18a1d0986 0x27343b8879b0b0e)))) (q (q (q (w 0x148429585290466 0x2402261c7bd0a9e 0xa7226dc40708ea 0x136c2298413016e) (w 0x121c18f83e107d6 0x168429b859b0986 0x30a44e685210b3a 0x2643d8878708a2)) (q (w 0x6443a440998a9e 0x63c05d41918a16 0x1d5c57d87788177 0x39c218429d8f8a) (w 0x115c214844b01cf 0x121e22c83e088a3 0x101422c854907c1 0x136e01d811c8987))) (q (q (w 0x622271c53d1455 0x7442b744e592fe 0x6ac0f641d186d6 0x210426980ae8357) (w 0x6ae0d585d686d7 0x1fc05780610231 0x197c2f3803080c3 0x195c41b89348063)) (q (w 0xa7c30a88091032 0x134e32b89da80ff 0xf2412c839f1359 0x11bc23584a30702) (w 0x206443585650ac6 0x21041b586590cba 0x249a12cc20b053e 0x190c11b436b8b8e))))) (q (q (q (q (w 0x8343b243818a6a 0x16d41538284873f 0x98c2d342a78b7a 0xf2622b87b084c7) (w 0x1062251cb051455 0x5c423d44199532 0xf843d744f1889e 0x13e62248bd489e7)) (q (w 0xb7227dcbcf0f6d 0x170415445078652 0x4fc4b342a98a96 0x197c41d8337102e) (w 0x2f7a286c13f0b7a 0x148e2de85af0556 0x16bc5ee85bd0156 0x21c26d40ab85f6))) (q (q (w 0x5e40bb86ed0e1a 0x139c28745258266 0x13dc237450f895a 0x195c34d85650676) (w 0x13de30a88091032 0x1215cc2b90591 0x12f41cf42c982ee 0x185c363863709fa)) (q (w 0x68c0fc439f841a 0x11b61d4846c8347 0x14be0f18b350945 0xea4236895f09f9) (w 0xc144bf85a488db 0x6c60d886be860b 0x237a27ec31f068d 0xc8c13c4531863e)))) (q (q (q (w 0x14d62d9849684f3 0xfdc23788b30769 0x19844fc8674876b 0x1a41eb83510766) (w 0x162c2c486e90d0e 0xd461ab846f0d36 0xc0ec82551205 0xcec03080af035e)) (q (w 0x13220d7c11d0162 0x6bc19b425589ba 0x1e5c14a8784835f 0x16bc2e580108767) (w 0x14de2ca87a089bb 0x1c220f6c20b03d9 0xd3229cc6eb0532 0x5b615781eb02da))) (q (q (w 0x16bc1968bc31721 0x2ae15280aa8a83 0x2f7410b82fd1251 0x150e2dc85af065a) (w 0xeea24ac54d0929 0xef61ed83dd077a 0xb821eec6c90aed 0x151606f830b0656)) (q (w 0x6b22a8c5830f61 0xca427681fb036e 0xc7c44789788acf 0xcac18586da8ad3) (w 0x145c28e86a28adb 0x15de01c88e48adf 0x1d9c00d83930fd1 0x8fc2598a7e8037)))))) (q (q (q (q (q (w 0x10c41d243938472 0x4a611f812b0252 0x16043db8b1300a1 0x146094823f0f76) (w 0xe92094c4570749 0x4a400280a508ba 0xc9c2dc81ff047e 0x308a052c05104fe)) (q (w 0x1d9c3dc800906f6 0x11240d68a210f66 0x10a43df87b70866 0x152c1d285790b02) (w 0x2943a787bb064e 0x14411f827f00fa 0x29655583a480a3 0xe92094c23f00a2))) (q (q (w 0x14411f812908be 0x5ec07e85a880a3 0x253c5a589e50aea 0x4a618485af00ba) (w 0x1c743aa813f0a6d 0x2eac3f140a98152 0x29fa0d6ccc90257 0x31d20ffc2b30962)) (q (w 0xacc0ff82870632 0xc9c11f854b0312 0x253a0ffc0510472 0x6418b427f824a) (w 0x16bc1578b090ece 0x2c0a00cc23f0a86 0x290c0f18be90252 0x8fc2de85af0032)))) (q (q (q (w 0x1417e81830472 0x150c00d40198a86 0x344c09283428253 0x49612f85af1612) (w 0x64092827f03d5 0x6611f82fd0252 0x5ec29f81c706d5 0x13f430d8be900a2)) (q (w 0xe5c15580050692 0x16bc18081890a46 0x8e411f85bd0b6a 0x333c0c441258032) (w 0x8e4094c5bd0b72 0x6609280190036 0x22fc19c80ab1725 0x642da85bd0506))) (q (q (w 0x150c47985408037 0x6c19c82ab0b7a 0x13140f340198032 0x16bc2d285b90a76) (w 0x16bc60780988037 0x2152055c5bd0b72 0x49617b828b0a56 0x2ddc09281331175)) (q (w 0x14fc17b82ad0156 0x16942d484330036 0x642de85af0a46 0xc4c18781288037) (w 0x148418e401b8036 0x167c18781890556 0x2ae2de85b50626 0xa9446485b917f5))))) (q (q (q (q (w 0x6c05585230312 0x31843dc40ab8032 0xab409987b50e2e 0x22b426f8b450516) (w 0x16bc00d80ab152e 0xf1a00dc7bd0b7a 0x87412e82a70136 0xab41a4834d1112)) (q (w 0x2ae09985bd0b5e 0x12c23388fd1585 0x2ac01b85f1043a 0x4cc2de85b90b5e) (w 0x2ae4db87ba806f 0xfba092c8e907dd 0x71e00c801b1a3a 0xabc54b85b90249))) (q (q (w 0x71c10b8acd0032 0x71e043811c824b 0x129a092c1250f65 0x98411d83910036) (w 0x16d42d7828518a6 0xa943d980190b7a 0x1e3c2bf87f283cf 0x200405c870a8473)) (q (w 0x86405c425d86b6 0x9742bf87930dea 0x1ef421f845d0472 0x8043d980190036) (w 0x129a00dc21d043e 0x97600c80b9935e 0x14f41ef80b51131 0x9742da85af0552)))) (q (q (q (w 0x4cc0f382a50036 0x6402a84a683cf 0x79c09a85bd068e 0x16d44b582a50b5e) (w 0x2d0400d40558b72 0xdc63e82690cd2 0xd7c00b834d0692 0x16bc152805506e2)) (q (w 0x7a400c85bd0b6a 0x4a200bc7b3024a 0x2a0a00bc017024a 0xce200dc1b7037e) (w 0x8741a64037802e 0x2241ed405582f2 0x912094c3f7024b 0xc040b641bf8b96))) (q (q (w 0xa120b6c4dd03d6 0x29e26e8287014e 0xc841838b690699 0x140c2bb41e789ba) (w 0x71a122c6f50e96 0x1bb438687350072 0xc540f541c78e56 0xd74150425d82e6)) (q (w 0x13741908179060e 0x91620e824484bf 0x7aa13fc4dd0b25 0x79e157837103ce) (w 0xa8618982231599 0x2f2152c1670815 0x137411d82b91362 0xccc0e3423b8a96)))))))) (q (q (q (q (q (q (q (w 0x71e0f886390bca 0x36c15d81a10725 0xabc26e8321159a 0x14f4152857081b7) (w 0x2e5c0ce81890476 0x29c02882830332 0x152c157816d17ba 0xa1a053c4dd0642)) (q (w 0xc8405e805180a2 0x9fa05ec2af0a96 0x152c26e8c750922 0x8a427241a1855e) (w 0x171c1178ae50446 0x2c2a13fc31f0602 0x2b7c42042a7830e 0xaae1fa846a8553))) (q (q (w 0x152c19380510505 0xab634389fe80a3 0xace3db857b0f7d 0xae63c285890f49) (w 0x86215dc30d1a11 0x156c3d783f50066 0xbde21081a48067 0x2186c85d0741)) (q (w 0xb3c00e800301de 0x47403080b1015e 0x197c41d8607066e 0x4fc4b283d90d1e) (w 0x13e41f74003810e 0xc94446430f9092 0x1cbc2c4873c862f 0x8a415e83448633)))) (q (q (q (w 0xcce1858a06864f 0x56c1a1c0e505c5 0xd6e2d885c70666 0xc040ad832b0685) (w 0x56c13f834a8687 0x4cc16f80e503c2 0xcac18f815a83c3 0x56c18081e183c2)) (q (w 0x16f422f84570666 0x254c1a1415b8b5e 0x78213fc15b091e 0x56c247827f12a6) (w 0x17141ad415b834a 0x1f420adc1a502b6 0x56c14641e199f2 0xc1a0adccb10f7e))) (q (q (w 0x171c09a427f89ba 0xa0626e8280826b 0x5b2183c4eb0929 0x5d4193416d863e) (w 0xcce18f84f4864f 0x108a1a1c3231159 0x1714278435b8b9a 0xd7e22f8aaa86bb)) (q (w 0xc7202ac32300a9 0xbfc2b4431d865a 0xdc62a583fc865b 0x11021bbc5cf06ed) (w 0x77c2974391828a 0x5760a0815c8727 0x71a12cc40104b1 0x13b40fd40938126))))) (q (q (q (q (w 0x171c1a141c78652 0x1562e780548687 0xdc2188c55b0621 0x8442b143718b6e) (w 0x7452a421187b2 0x18c1c040018002 0x2bc138824d079a 0xfec04482991222)) (q (w 0x1b5c347864d0c0e 0x95c46340638d0e 0xb8e19582e3049b 0x38622f80e111e9) (w 0x6921c0c9dd07b1 0x12842f442e385c6 0xacc23881a4872f 0xf1e1fa8854834b))) (q (q (w 0xca001c3fb0005 0x240a019c3d1061e 0x1b400e800d0492 0x2bd41ed81d90352) (w 0x26ac52a827304e2 0x20ec32686870676 0x158c36f86d70cbe 0x149c2958033112e)) (q (w 0xae40ad8d09052a 0xb8c1e28095034a 0x342418682bb04de 0x21743de400d8566) (w 0x1eca019c2b31a12 0x246c2198449078e 0x16d42ad84290ee2 0x14ac0d2815b0576)))) (q (q (q (w 0x342401985270566 0xd8c12481b080db 0x195c2b08563066e 0x2024101820b1032) (w 0x336440a8afb0c2a 0x14a20d8c0950092 0x1aa036cd0900da 0x26f4177801d0016)) (q (w 0xcdc52a89ab184a 0x2e32f883b0c9a 0x1ae3ac85870ea5 0x9240ec81a905f1) (w 0x202432b83370676 0x25465684631356 0x80c2ec81b083b3 0x205457d818f031a))) (q (q (w 0xca43b380490982 0xc2c06380d505be 0x16340ad873d03b2 0xa5400682c70566) (w 0x25401981a50a66 0x1b426c82e300d6 0x109206ac5870576 0x8dc21c8369076e)) (q (w 0x604108863f0d02 0xbbc17981a90c3a 0x1b7c32b83370676 0x118c404868f0d2a) (w 0x33c360800b195a 0x56c684851301aa 0x14cc14a800d058e 0x1ac04a8033034a)))))) (q (q (q (q (q (w 0xaec03684d905c6 0x1eba005c06d0f62 0x36684800b167e 0x1cda019c2011895) (w 0xdaa036c73d0b0e 0xdc00840d58a56 0x56c22b801082b7 0x4668e801082b7)) (q (w 0x4415d823f1091 0x460088d0902b6 0xabc2a583210035 0xad200dc1850022) (w 0x4415784af017e 0x120200dc01b017f 0x2a0a0adc0110a96 0x152c157832115d6))) (q (q (w 0x6960088135031b 0x41c22b81a11311 0x1f40638353050a 0x32408e811b00a2) (w 0xabc2a584dd0642 0x1c1401d81330022 0x3260b3875b02f2 0x2a0c1a385751669)) (q (w 0x60c1898a970542 0x152c26e8321030e 0x41e00880bd055e 0x63600880bd0319) (w 0x152c0c28ba31241 0x18ec13b41a18022 0x77c05c81888353 0xabc190834d03d6)))) (q (q (q (w 0x2e6008816d09ba 0x1e2401e83570351 0x6cc12886f50f1e 0x1014143807d0396) (w 0xafc0db876707da 0xd3405c827f0502 0x152c26e832102da 0xa1205cc011055e)) (q (w 0x5e437c41a9854a 0x2ff433841b18172 0x152c26e85730d4e 0xabc028819d0336) (w 0x2bcc06441cb8022 0x18e440f85e50d86 0x6c40c5817303e2 0x1d9c57881cb093e))) (q (q (w 0xabc1298051033a 0x2e40b381790022 0x6ec1d78acc8193 0x80406441b18022) (w 0x94c028819b0362 0x36a064c011055e 0x94c008854b014e 0x6a45a840a78192)) (q (w 0xbf40d881ff037a 0x94c02880a70682 0x152c15783210172 0x2d42053c4dd0022) (w 0xc4c0c481bd054a 0xd340d28135159a 0x29c5a584dd0642 0x6641448011055e))))) (q (q (q (q (w 0xc4c0d2818906de 0xc8456681351696 0x44053854b055e 0x62454b84d08173) (w 0x152c190801b1242 0x32600882af066a 0x14f40c48a97132d 0x3240288b41036e)) (q (w 0x13742a582af0172 0x2a4205cc011014e 0x11cc23a882f0922 0x6740bc85751382) (w 0x1440b68301036e 0x44157854b09ba 0x65a06dc0b9014e 0x2bc40498575166a))) (q (q (w 0x59c0bc8341048a 0x4412e86470266 0x29c0ad801b0402 0x2792049c0db0ece) (w 0xc840c5809303ce 0x6c00882af09ba 0x8c2049c0a701b6 0x6c049810704be)) (q (w 0x622049c0a701b6 0x41e54b819d0342 0xabc06d801b0126 0x24e05c80a70022) (w 0x2d2c18980bf0311 0x2e40498acd026a 0x24e00882af014e 0x634004836f03a9)))) (q (q (q (w 0x62405f80930ece 0x2d2c09a8acd0626 0xc72004c011055e 0xc4c0c4800915d6) (w 0x152c56681351696 0x41a004c011055e 0x32400d8011055e 0x6e04983390012)) (q (w 0x642df81f50671 0x14426e854b0126 0xc840048011055e 0x24c19c40098036) (w 0x6e5f680108033 0x2400880bd04a5 0x6245ee825280a3 0x4415784dd0476))) (q (q (w 0x6c02881990012 0xfb42b840a78032 0x1edc37c84cf149e 0x8743d987bf0f72) (w 0x7ac1a381330402 0xc840538b4304d2 0x13742a58b410012 0x44049801b055e)) (q (w 0xcc200dc01900a2 0x6400b801b015a 0x1374008854b0642 0xcfa004c0090126) (w 0x152c190806706ea 0x5e0048011055e 0x24112822b00f5 0xd5c2f08c368033))))))) (q (q (q (q (q (q (w 0x152c01b835a8037 0x24008800f0ece 0xd340b3804c801f 0x2426e821f00aa) (w 0xc8400882af001e 0x77c0d38188806f 0xc840f5843d069a 0x2400882af09ba)) (q (w 0x2410f8016809b 0x640ff84a6802f 0x137402e8225002e 0x288200bc0090022) (w 0x152c21f83ef08ae 0x24007832100ba 0x2f140ff40198022 0x44004805d09ba))) (q (q (w 0xa9459640198032 0x64142800f009a 0x4415783210a96 0x13a401b81fa801f) (w 0x5c004800f148e 0xc842a580190506 0x1c72004c011055e 0x7ea007c5f106ca)) (q (w 0xa7c3cb40119776 0x35429940178e26 0xde68e82a28033 0x290c11181c90255) (w 0x1461d9876c809b 0x2082033cd1d02d1 0x2bb401b407b853e 0x24e14c8b1a806f)))) (q (q (q (w 0x29e589845d0519 0x11840518459000a 0x153c1f38067139a 0x1d5c011875e80cf) (w 0x29c00284128047 0xde01b845900ce 0xf5a033c29918c1 0x6448840a786ae)) (q (w 0xa6410986d709a6 0xe94006823f09b2 0x225426940199092 0xe2c35788e0815b) (w 0x1db42c2877e8173 0x2fe1ee84a6817b 0x3082064ca9d0f05 0x22438f40d595da))) (q (q (w 0x36e05383d90ef2 0x94a083c3990f4d 0x5042f140d581aa 0x4d642c86f48257) (w 0x3543cb858b0fb5 0x5a62e3846682b7 0x22e20b6c2790311 0x1eea0c6c03d041a)) (q (w 0x4e419d4197966a 0x33c068872e8333 0x16e42658256819f 0x8843b340d18792) (w 0x3054067878a8337 0x1e6c09c8732819f 0x696115850e8343 0x69e00483151201))))) (q (q (q (q (w 0x1d3a0d4c1fd0ee9 0x6843a741b1810e 0x6f6453811e8377 0x6540e6820503dd) (w 0x17f431185d10c3a 0xf0c12580770bf6 0x1bc057801304e6 0x21d431b835706b2)) (q (w 0x237453c88a10c06 0x149401d86150c2e 0x2140bc86ed0266 0xa641fd81670e56) (w 0x98a01dc0090e5a 0x1de2d7806f84ca 0xf620cac08f1859 0x72634388950a32))) (q (q (w 0x9f45658071159d 0x170c54583eb0a52 0x1c627380370a9e 0x1d520a5c14b0e71) (w 0x12720e5c777195a 0xe920ecc4eb0a9a 0x2ad20efc45d006e 0x1be20f3c31f05f6)) (q (w 0x1bfa0a1c79b0286 0x1bf437786eb02ba 0x82c04141eb8df6 0x1f6c0ae875e8107) (w 0x5763e687e70e4e 0x2c520f7cb671389 0x1eea0f8c84110da 0xa5c3cd41f59596)))) (q (q (q (w 0x7ee3df87b90f6e 0x420fec4eb10cd 0x4627681c7043e 0x1ddc38e85e90fcd) (w 0x7fe4ec87ae838f 0x80e32086650775 0x2632102c3f515f1 0x8360428a3d0532)) (q (w 0x3362108c0e30a61 0x137c4e14221810a 0xfd41ed42258612 0x9c214423186ae) (w 0x31c08d88090d36 0xa6413940278862 0x4961fd8124846f 0x68a11dc01d01b9))) (q (q (w 0x170c25241a38306 0x916004879a847f 0x11ea000c0010231 0x2bb43dd4249889e) (w 0x95e59f87ba8497 0x976361869b08d9 0x2c9a12fcbf71675 0x79c0c44263806e)) (q (w 0x13f418f8b0703cf 0x346a132c5c70602 0x141c0b180c70466 0x4cc14588eb0952) (w 0x45a134c0090ee2 0x14843da87b90a56 0x16cc27784e90112 0x223c132871716c6)))))) (q (q (q (q (q (w 0x1dc457687bd04d2 0x243d784fd0696 0x45e2e38301063e 0x45c10d821703cd) (w 0x171c1808bf8822f 0x86c0c4897f043e 0x128c27e41e7863e 0xc0418f800903ce)) (q (w 0x45c15381170b8e 0xa9a08bc31f0012 0x13f20f3c31f0012 0x834036421b91d6) (w 0x135c26c806b07a6 0x3441bb80e880d7 0x2402036c94f063e 0x241a4834b0726))) (q (q (w 0x61c180831f0b8e 0x5ac2ba821a841b 0xc042e380090a36 0x954036421b8306) (w 0x8340bc821b0892 0x2232036c1e7022e 0xc7c0bb899f17de 0x23ac32842558602)) (q (w 0x2412a806d00ba 0x78c264824c80db 0x1b40b3834b133e 0x1b62e38301063e) (w 0xc5c4cf80e508a5 0x1b418081630a8a 0x1e04656875e81cb 0x1f9a12ac1cb078e)))) (q (q (q (w 0x9963af8709028a 0x1bcc2b188111379 0x6f2134c14507ea 0x1bfc4de80950072) (w 0x11a20dec2690eee 0x1d5441983f51072 0x14ac12a8265037a 0x10cc16e85a50466)) (q (w 0xa2c16081e3018e 0x279c4cf8333111a 0xc7c3d783490696 0x1d9c03685c70602) (w 0x6f607281170012 0x20ec132c9610235 0x89441986df195a 0xfd421988230ac6))) (q (q (w 0x1ebc47d81cb04aa 0x1b408b8301063e 0x6f40ba813301ca 0x12fc00482c10516) (w 0x9a6656826484ab 0xbb43778a4f0eb5 0xfd4352883b04d2 0x253c06381cb0556)) (q (w 0x149c26684330466 0x14ac284836b03a6 0x79c18087af04aa 0x45c004876700da) (w 0x6f40ba813301ca 0x23ec4b841cb8516 0x1c2404a803904ab 0xb040e587810ebe))))) (q (q (q (q (w 0xc0418f87af0516 0x39408b80090ece 0x72e0de81750266 0x9a63848cd10fcd) (w 0x1f843f1804d073d 0x1a6c13482ab0dfe 0x26ac132404d9012 0x1363b38009009a)) (q (w 0x293c40f84bd0975 0x1d7c3ac83f504ba 0x134377875b0eaa 0x2cd406384330992) (w 0x8040f1894f0a36 0x5d40e58b4b086a 0x1d9c07281bd0266 0xc0418f85c70f5e))) (q (q (w 0x13603681e7022e 0xf1c26b829909b1 0x114a072c3d303c2 0x86c07e817b1576) (w 0x45c5a584350446 0x1344a7820d00da 0x1b6180831f03ce 0x1340368aed0589)) (q (w 0x240c3818303ce 0xc7c00484e2809b 0x28aa036caed0602 0xc040048aed063e) (w 0x5e4540889881fb 0x96c5a583490aea 0x45c18f80fd030a 0x1340368b3b0a12)))) (q (q (q (w 0xb742e3805d0602 0x2d2a036c301063e 0x2451584a306fa 0x1de207ec301063e) (w 0x2d944b0871109aa 0x45c099806d0f5e 0x21d416141838012 0x61e0c7811d0c2a)) (q (w 0xc7c0c187b515e2 0x45c3b381330602 0x1d3c00481670322 0x2c14480418382ce) (w 0x240c181bd8692 0x1b4180831f0b8e 0x60c0bc81bc8307 0xc0418f85c70012))) (q (q (w 0x240de418380da 0x1b4180831f0b8e 0x14ec11e85268397 0x1f8c25081c683c7) (w 0x71e3f38ae70fbe 0x3920f3c51f0ab1 0x11ba072cb3b0a56 0x1bac099817f82fe)) (q (w 0x1d9c38f819102ca 0x60c0368b770396 0xe6c08b80090f5e 0x240c881650dd6) (w 0xe6c0bf420d8396 0x83404487790de6 0x1b45bb87670266 0x59408b87af0306))))))))) (q (q (q (q (q (q (q (q (w 0x5fe0e580090322 0x1ebc0bf89250eed 0x28420bfc1830012 0xa64139864b0d1a) (w 0x2b9c3ef87770e3a 0x1b45bb87670fce 0x45c00487af0306 0xa6412a420d82fe)) (q (w 0xc7c3ab87f10092 0x1d3a10dc7670602 0xf6c347883b0442 0x1d9c099821b06ae) (w 0x60c0368b770396 0x86e0bf81170f5e 0x19ec1398b6f0a71 0xf6c347868b0c9a))) (q (q (w 0x1d9c110c18f06ae 0x1ebc0c1806d16ee 0x594106817f022e 0x1a9211ec1cb0436) (w 0xe6c23782dd141e 0x8f43f887010532 0xc0418f821b02ca 0x1b45bb81cb0266)) (q (w 0x86e106817f0306 0x8340bf81650441 0x72c3b3821b0e3e 0x1ebc0c1806d16ee) (w 0x1240c34221822e 0x86c38f82210e1e 0x1d9c0998301063e 0x61e0bf81170396)))) (q (q (q (w 0x2ddc3b3812b0e91 0x60c10681170f5e 0x61c3bc871100da 0xe6c4bb421b8012) (w 0x594379822186ae 0x8340c387790436 0x2ddc0e5813302fe 0x2403687af0306)) (q (w 0x2fd41308b3a82ff 0x14b41e7418385ba 0x2041ea896d00ea 0xed4040c35906aa) (w 0x1eec5558775086e 0x61e237869d0f5e 0x2a34288835f0ee9 0x1ba41c58781030e))) (q (q (w 0x7620c3c46f0d36 0x1eec0f189f10c32 0x10dc28883d90102 0xd640c381b506da) (w 0x1a1c207838b06aa 0x11bc34d869d0dd2 0x59c39687770736 0x171c18f810f0a8a)) (q (w 0x1ebc5b2817f009a 0xf4388806d0f02 0x4cc08b80090ec6 0x11bc27c87768103) (w 0xd541c1836d0eea 0x7340c0418786b2 0x199c065802b0052 0x6241d882cb048e))))) (q (q (q (q (w 0x1df436a81a50f76 0xe7406881730076 0xe243bb838f072a 0x1a6c0098187081e) (w 0xd541ac86030cf6 0x184c30a86171012 0x1d2426d88dd1142 0x171c09980810322)) (q (w 0x2d940bf804d063e 0x1c4403687810f5e 0x45c0048763007a 0x171c00486f3037a) (w 0x4e0368301063e 0xe3c58281a50311 0x1a6c117846f09fa 0x336417a88090efa))) (q (q (w 0x5943bb81910e92 0x4c0e5813302f2 0x243d78b650ec6 0x45c180831f0b8e) (w 0x4e0bf806d009a 0xa627385350935 0x2cec12f851f0931 0xc1c251402b85ba)) (q (w 0x6e40e280290056 0xc7c2e3822909fa 0x12dc015c0090602 0xee0bf804d00da) (w 0x147413a818b092d 0x46430a896510ea 0x4c3d78a03018e 0x60c27587bb16ee)))) (q (q (q (w 0x134036818903c6 0x5fc2e3831f0602 0x4cc0c8802b0076 0x134004806d02fe) (w 0x1a6a01dc17902ca 0x1194411846f0392 0x1c3c3af87550532 0x6240f187bb0076)) (q (w 0x5945bb81910056 0x5fc009813302f2 0x13400487af00da 0x8bc58284fc8077) (w 0x171c01581890076 0x1b40268301063e 0x24c4247402b82fe 0xac0bd83a50077))) (q (q (w 0x2aec0f183a48103 0x20618081e30102 0x12b427e81b90051 0x171c04081890456) (w 0xa60bf804d0602 0x1424282819f0a69 0x6145828b4b04c2 0x34400484e70b7e)) (q (w 0xb74014817f0b8e 0x90c1808117063e 0xa406886d505ba 0xc0418f85c70012) (w 0x31c035402982fe 0xc7c2708bc905c2 0xa4036804d0602 0x8cc004817302ce)))))) (q (q (q (q (q (w 0x1ac54680fc80d7 0xac0bf831f0b8e 0xb7408b80d10052 0x11aa035c301063e) (w 0x3f2040c959085e 0x32e014802b022e 0x24420b3cabb0e9d 0x135c29580810db2)) (q (w 0x2cec0f083d30806 0x6dc0e183068103 0x171c54680f51696 0x151404080f5863e) (w 0x78c0c481670e9e 0x1342e383010196 0xac099801302fe 0xa4036806b16ee))) (q (q (w 0x57400c84d68027 0xe4219811d1012 0x2ddc3d781eb01ca 0x663b3850b021e) (w 0x1340f180f50311 0xc042e3801901fa 0xa4099817f009a 0x4c08b800900da)) (q (w 0x5ec01d802b00d6 0xac0358013021e 0xc7c004806d037a 0x29c2009c5c70602) (w 0x1344478b4b0012 0x125a00cc013022e 0x78c2ac83050a0a 0x2402e822b0312)))) (q (q (q (w 0xb242df80191696 0xc04026888f0692 0x171c0098117063e 0xb740f38b3a8033) (w 0x16fc515854d0996 0x241be85bf06e2 0xd2416481751696 0xc7c180804d111e)) (q (w 0x642e38013022e 0x140418281888033 0xa618f85c70456 0xe41d4843310f1) (w 0x1be40748429012a 0x1dc43dc87b30e9e 0x1ebc06380190052 0x2d2c0048767065a))) (q (q (w 0x58c0ba81770266 0x13444783490592 0x45c2e3831f0602 0x902009ca030026) (w 0x2124006844905ae 0xa644a86008033 0x10b2015c5130485 0x5043d940398892)) (q (w 0x1ae29487ba809b 0xf9a036c553105d 0xe740c6408191de 0x101c22c84f28197) (w 0x153c27940e587a2 0x184207ac3d108b2 0x11408a8be3042a 0x3f668082b2808b))))) (q (q (q (q (w 0x1e6a06ec0f101b9 0x153c3dd40f18756 0x57629087ba822f 0x1eea0b3c5270f75) (w 0x27343dd41738a9a 0x5de2d187ba82eb 0x1eea0bcc9f10f75 0x2a343dd417b9122)) (q (w 0x6065c087ba82ff 0x1eea0c1cbd10f75 0x5ac3dd41858636 0x61e1ff87ba82d7) (w 0x7520c6c513094d 0x2643dd419f8a26 0x69625a87ba8133 0x1eea0dac5130945))) (q (q (w 0x144c05241b7860e 0x6e62898a08814b 0x1eea05ec5130179 0x144c05f4037806e) (w 0x1c603887ba817f 0x1eea0dec2630f75 0x3f43dd40f581ea 0x70e589824c81fb)) (q (w 0x118458984310519 0xfd43ed41c38386 0xa405741c58fa2 0x72644e811e8053) (w 0x1eca026c04d0e2d 0x2602090c79b0242 0x2620e5ccdb07ee 0x246c23140998896)))) (q (q (q (w 0x1d9c3a781bb031e 0x31c16d87b5088a 0x1c405a823f06be 0x6044e5807d0826) (w 0x45c1f5825707c2 0x1124226826b006e 0x59c1848a6080e3 0x41427d40b583a6)) (q (w 0x246c0dd83c6820b 0x14ac082801306be 0x1ecc03887af016a 0x10cc22684490f7a) (w 0x7d2038c4df04d6 0x89421480b58b6a 0x1c6125826b00e2 0x1c426f858109f5))) (q (q (w 0x1ec42c384fa80e3 0x1eca038c4df00e2 0x4163a7879b028e 0x1e1439781530f19) (w 0x54e246879a828f 0x1d3c0e6c66b0f65 0xc9c432834483a7 0x131c3d941d5845e)) (q (w 0xc5409981d503b3 0x243b8807103a6 0x1363a78105009a 0x1eca038c44d0aa1) (w 0x5640a541d582b2 0x52c5cf87a08297 0x11242a8414b8e2e 0x78e2f8875483c3))))))) (q (q (q (q (q (q (w 0x7843d980710119 0x101c04040718e2e 0xc7c52f4081813a 0x82c3cd41e78b8e) (w 0x1a41e080a683d7 0x12034c6870732 0x2ab40c440a79626 0x86e2198a8e841b)) (q (w 0x1d3a112c2ff0695 0x50438941d983b2 0xc7c112422b8e96 0x8be0448236844b) (w 0x111a11bc52b02b9 0x303211ec22d0026 0x1b4009423f8a92 0xe3c219846880db))) (q (q (w 0x472120c6971232 0x197c41d833b0066 0x90e0a087e88067 0x215423585170c89) (w 0x91e14c80850282 0x91a011c0490045 0x2c3410642478802 0x83627683290ace)) (q (w 0x1c5c3cd813f0e9d 0x115c1218760827f 0x45c1f5424388be 0x1eba12dc03704ab) (w 0x14ac0c1425d87ee 0x97e1fb846e8307 0x26ac01a80c70419 0x229c08c420d94aa)))) (q (q (q (w 0x187c339426184e2 0x996277854684c7 0x3a134c0d106b9 0x43c067400f821e) (w 0x3e00781e2819f 0x215a07cc0f906f5 0xc7c00841e38012 0x72e0a081ca8023)) (q (w 0x69a0d1c4ed0345 0xfdc09541a78b8e 0x9de5f280fc8257 0x28da0cec19d0065) (w 0x3a213cc5b90b6a 0x1c00040e982e2 0x1a34058806107b6 0x26f432586050bca))) (q (q (w 0x20442af4001810a 0xf8403e83ed04ea 0xe64013400787d6 0x1864528562804f) (w 0xfac1f084070145 0xa3201bc117006e 0x113407341719626 0x187c09240e78852)) (q (w 0x21413041258e46 0xe3c4be40858532 0x8b4071827a84fb 0x45c055422d96ba) (w 0x3642a281f484f7 0xfcc004811704f6 0x31ac03781a684f7 0x4cc2e3807100df))))) (q (q (q (q (w 0xfcc038c0f7064a 0x9ee0a6873304f6 0x15aa13fc2c7017d 0xc940df84790b96) (w 0x1be4046827b0266 0x1c5c0a0874f02ae 0xc942e3806e811b 0x55e04687b280df)) (q (w 0x1e1c0dfc5850301 0x40a140c00904f7 0x40e59887b11406 0x11c43df857904ad) (w 0xd241148c5084af 0x40c12b82d9184e 0xc94099828100be 0x1cca02fc1570b9e))) (q (q (w 0x1c5c081c6f90292 0x2fc08b414980be 0x60212bc1df07c2 0x2412b840500e2) (w 0x5260a4807182ae 0xc940ef804f025d 0x4bc06f8102825f 0x52402f81e90e2e)) (q (w 0x1c4081405f8266 0x8740258b0080e3 0x1c4192800900aa 0x1d9c0e181570e2e) (w 0x4f43a7404b80be 0x1e1c13f803680ab 0x77c0ab85cf044a 0x17e02580090266)))) (q (q (q (w 0x16dc55f8b050f0d 0xdc05183eb04fe 0x1ecc00481df0312 0x4cc02f82290446) (w 0x1c5c07f804b011a 0x1c5c02580550096 0xf940f080f68097 0x12c20380f503be)) (q (w 0x30c2ed40558266 0x307c0fa405f944a 0x2dc076800901f6 0x17c1f583d109e6) (w 0x3dc055407183be 0x13cc20480710b8e 0x12c0ef805f07a2 0x1540ec805503a6))) (q (q (w 0x17e04e825480ab 0x1c602581df00aa 0x13e192804f0819 0x152046c5c705e1) (w 0x13e099804b009e 0x171c027834302d9 0x12c02a8325011a 0x79c13d404f8266)) (q (w 0x12c0998009009e 0x13e0ef805e8097 0x12e02580f700e1 0x2c7c13d4055820a) (w 0x1c620383e280bf 0x28e39781390e95 0x4fa05bc1430e9d 0x16ac24340c38096)))))) (q (q (q (q (q (w 0x17c06140ed88fe 0x51a027c04f0187 0x77c02780bf0b0a 0x77c04e80710096) (w 0x1714124404f8186 0xf4408b84f280e3 0x30e061840703be 0x2fc2c280a305cd)) (q (w 0x28c06181048147 0x13e02581df009e 0x1e603c83030215 0x101c0ef805b01d9) (w 0xf842db81b480b7 0x16c64280c5006e 0x154203813303be 0x1e201bc04f0606))) (q (q (w 0x77c03880371102 0x154203804f0266 0x15201bc04b0376 0x4040d0405b81ca) (w 0x11ec3a7802b0372 0x16ac2db8557022e 0x12c09981df00b6 0xdc02a8407009e)) (q (w 0x12c09f804b016e 0x10aa01bc0810057 0x15f407b87b10132 0x123406f85450f7e) (w 0x12c0ef879b006e 0x4b201bc04f0056 0x52c04e87b301f2 0xcac025813303be)))) (q (q (q (w 0x15601b804f0056 0xdc02a84ab0241 0xae025804f0056 0x1d9a01bc2bd07d1) (w 0x28340b3404b99b2 0xf1c352852b0c9a 0xde44d6404f88d6 0x159403a807306ce)) (q (w 0x11bc2358af91222 0x21ac36b80af0162 0x9c432588950c0a 0xa640068be50466) (w 0x77c3d740558802 0x1c5c0ef825c80b7 0x12a038c0d10f66 0xb9435284a91076))) (q (q (w 0x10cc21389fb08d6 0x14541c288228097 0x27741c0811d07b6 0x1efc2d7804b00fe) (w 0x1a6a025c29f0af2 0x1ce4ae83c7055a 0x208c172802f08c9 0x10cc1c0851503de)) (q (w 0x77c2d7804b00e6 0x1efc5f2845f00e2 0xbe3d9829f0af2 0x6c412287bd183e) (w 0x12e2a8845f00b6 0x4042804512e1 0x1642b782470532 0x1162c2819f017a))))) (q (q (q (q (w 0x114009802f0f35 0x6442bc87bf0f7a 0x77c038804b0f5e 0xbe2a8845f082a) (w 0x90c009822b033d 0xbc05485790b0a 0xbe0ef855108be 0x197c41d8607035d)) (q (w 0x97c4c786a501ae 0x12e1a88976808b 0x16601781750165 0x143436f81831269) (w 0x8ea039c29f1942 0x259c08e82cf01e6 0x215436f83bf1076 0x61c295856303de))) (q (q (w 0x1d3c043829f0006 0xe03881df048a 0x31841cc80450f1d 0x2772022c087053e) (w 0x98c57b83db089a 0xa7c22f85af0c3e 0x117c0018045010e 0x1ef402d8477082a)) (q (w 0x116038802f00b2 0x1d6c232807b0ead 0x16c0018477008a 0x16420a845f0f7a) (w 0xe004879b005e 0x5f44fd8591078d 0x1efc1d38045853e 0x1ef400480710006)))) (q (q (q (w 0x1cc3a7400380b6 0xbc001879b08be 0x16c3de80590012 0x336c13e81ca8007) (w 0x16e42d78bb70ece 0x6743b3407380e2 0x124c58a82590d4a 0x1c42de85b900e6)) (q (w 0x21c0068ca1053e 0x8c4295806080e7 0x21c039841b02ba 0xa7c0068ca1078a) (w 0x1e6c22f80710b6a 0xbc3de805b0006 0xe3d980590012 0xe00181d50489))) (q (q (w 0x1662dc85b5083d 0x315c13840618112 0x128404f40738c9a 0x8c451b812280eb) (w 0xa6404485b90b6a 0x8d42f6864080f3 0x97c23589110796 0x1a6c36b80af04e2)) (q (w 0x1a1c03186070c9a 0xa6410a80790d1e 0x10fc2ee858d0112 0x1ebc017807102b6) (w 0x1ffa03dc1df0006 0x2c4c23b876703e2 0x1fe3ed857d100e 0x11dc3b381f10ef9)))))))) (q (q (q (q (q (q (w 0x1ebc02287831626 0x8dc1e3408183be 0x20403189d9082e 0x1ebc02282c70b6a) (w 0x1f4a040c07103be 0x224031823104f2 0x1fc02280810eea 0x77c3d7802f00e2)) (q (w 0xc54c807b058e 0x8cc2e984d280ff 0x34044804f0866 0x16bc1e9821309b2) (w 0x77c3d7802f00e2 0x1fe03f80031532 0x16d405580130f35 0x77c03d807f005e))) (q (q (w 0x1fe001877080f7 0x2d203dc07b0f65 0x1a6a040c003005e 0x1ef2039c6a500e6) (w 0x8c3b3405980b2 0x49427b820d14aa 0x1143df806308ee 0x1c454c80590f7a)) (q (w 0x117c0c887af005e 0xb1c00181df00f6 0x1ef2011c07f0102 0x77c3d7807100c2) (w 0x2944094404580fe 0xb1c2c6801300c6 0x62c43a822e80b3 0x87c10681f90c2a)))) (q (q (q (w 0x1cea030c5bd0b72 0x8cc34d8211040a 0x336c095829d1012 0x187a031c7af0092) (w 0x202446e869b162a 0x441068061006a 0x117c3cd80630ece 0x1ebc02c87bf0532)) (q (w 0x8c02287bd03be 0xc03d802f00e2 0x117c3a7807f0102 0x3bc014401180f6) (w 0xa4c65682710002 0x4c11984190f56 0xb1c3d78361001a 0x24441e680dc8003))) (q (q (w 0x1a3436b80af13b2 0x7432588950c0a 0x8cc042897104e2 0x414c804f001a) (w 0x10543d7802f00e2 0x77c03d845f0322 0x1fc04082c70006 0x2b43a640018022)) (q (w 0x10cc119801304e2 0xa64027800d0522 0x1fc00880010ebe 0xbc03885af0102) (w 0x1ec22f81910f5e 0x63d9800303be 0x5e412080750245 0x24442b2852b093e))))) (q (q (q (q (w 0x1e4343869b0dae 0x2a2008c299087e 0x283c347401d847a 0x29440a581290ada) (w 0x8e0ac80890026 0xa601785b50155 0x7401480450045 0x1c43de82990022)) (q (w 0xc3d78771005e 0xe000814103be 0x10ec2268077034d 0x330c054802d045a) (w 0x4cc2de841508be 0x6000814d0282 0x1ecc00080030519 0x9da000c71701a2))) (q (q (w 0x4001c5b90996 0xcc0c582728003 0x2410b81a28023 0x8e651805a803b) (w 0x1f42014c0a70001 0x34745f2402d903a 0x16e43268010805f 0x2410440118b7a)) (q (w 0x40b880048067 0x443478230808b 0x1ef448d8a368023 0x16e42da80230ee2) (w 0x1ebc136829b19ca 0x1d3c14d81df19ca 0x8e3d9804508be 0x3f2027cce50ee1)))) (q (q (q (w 0x8e01780230052 0x42017c04f0535 0x1ef43cd87b51236 0x4002802f012a) (w 0x1d3c0ef80230f5e 0xc3d9804508be 0x6022845f020a 0xa415940038066)) (q (w 0x40ef80030026 0x2354241400181a2 0x1650088488007 0x1f404a825b0f5d) (w 0x8e08780e68023 0x10a2014ca0117c9 0x6143d7402f8002 0x407380aa8067))) (q (q (w 0x43c002802902e6 0xa65718738800b 0x15a022c0010621 0xe4014404f8002) (w 0x462440298002 0x1f404a80328073 0x401180b28067 0x401340238f7e)) (q (w 0x8c458a87ec804f 0x94520405787ea 0x9661b838d06e6 0xef2011c1090045) (w 0x9434186790d12 0x44408980d31542 0x9601587af06ae 0x1b0c3628069039d)))))) (q (q (q (q (q (w 0x44505405987ea 0x16e500828c8023 0x1200cc01907dd 0x240fa400581aa) (w 0x18e18a816880c3 0x4cc1a6821d03b1 0xb4442240698646 0x1cb2038c1c9023e)) (q (w 0x143da407595c6 0x29d44ea807280ef 0x7c37e81c500a6 0xc540de816f0f5e) (w 0x33c0ad84a10b8e 0xe4091809f087e 0x13b419180050012 0x162c06a858504ce))) (q (q (w 0xb401480c08073 0x1d40644029818e 0x33401480390352 0xb60008009018e) (w 0x18ba01cc0090301 0x39c06a82390462 0x2544d586150d12 0x1408780390f5e)) (q (w 0x116c4c740398002 0x6f43d7801f038a 0x2401c843f0b8e 0x1ecc06a84ed0646) (w 0x16142c5802d0ee2 0x7ca00fc2670012 0x56c47c84a112f6 0xcc0018123013e)))) (q (q (q (w 0x20d2016c091022a 0x9d402186490006 0x56c47c80bb0942 0xb42188123013e) (w 0x35c06982d305aa 0x162c2c284b9018e 0x9543d7402d8002 0x42c2807d012a)) (q (w 0xe602480708067 0x1a2401c80571649 0x464404869b0c2a 0x3543b381bf0f5e) (w 0xfc11a80028093 0x1c413a848b0086 0x1f7c3f18ae7101e 0x21d449780490b0a))) (q (q (w 0xb401981190c2a 0x1d9c13384b90012 0x1dc406a8005003e 0x18c3a140038012) (w 0x6a00fc0d50c5e 0x1ebc01283990326 0x44c2c585850056 0x62415e800e804b)) (q (w 0x5a40348943062a 0x87419181330b8e 0x6cc5d38024801f 0x7403b86f9001e) (w 0x99c25c810f0646 0x35400280090ee2 0x9600181450afe 0x943b380bb0f69))))) (q (q (q (q (w 0xac3d78095000a 0xc08980090ee2 0x33401482d505a6 0x15941478674804b) (w 0x19ec36b81db0cc2 0x1a1c27f89b306fe 0x1641cc89910d16 0x8e41fa82b107b6)) (q (w 0x7c00781b3174e 0x43c0a2813b0df2 0x1ebc04a81330972 0x35400487710056) (w 0x1ecc0028323003a 0x1dc0c78038800b 0x1dc401587af012a 0x143b380250012))) (q (q (w 0xc2c2858b0afe 0x2b84133400384ce 0x2ca001c7870006 0xe001810f08a2) (w 0x19410140058e9e 0x3e1e080af04e2 0x78c60f8a8100d5 0xc3a78325187a)) (q (w 0x83a001c78704ce 0x7fa00ec0a1047e 0x158c0e0851503fa 0xa6434388191636) (w 0x3540fb869b0d3a 0x1c4c37a801d108e 0x70200ec0010f26 0x89c00e806709d6)))) (q (q (q (w 0x16142a881d703ee 0x594192816301aa 0x6342e38003000a 0x1e3a00ecbe5033e) (w 0x1c4c37a87970126 0x961ab804a803f 0xa64044800f120d 0x9406d871f0fe2)) (q (w 0x181c32686871032 0x11bc352869b0d3a 0x162c0c087af16ee 0x6b40b18009003e) (w 0x74001800502ca 0x5cc030400f8f72 0x35400e800f003f 0x7623b800f8f66))) (q (w 0x122409a80890441 0x45c3d78b770472 0x58c007818d0b92 0xc0028165064a) (w 0xa606a8001003a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,223),(1,12953534624),(2,12953534622),(3,4990022472859981071959969950482470),(4,1581239),(5,15704932439),(6,1917106),(7,8855446067812470546464),(8,282279648802753585205951586330),(9,139102583791803),(10,16040910894),(11,9150422813657874776121),(12,1153050162568315062),(13,3837386685927330725902),(14,76473229069252370675195936),(15,127006546542706),(17,1523743),(18,282281462375986494279235624992),(19,8080182864371138158606),(20,581901339963767212391187013664),(21,1761313),(23,1802459),(24,71949455215093598750850704387978035214),(27,9445602264932320223377),(29,139102919286941),(34,126456119107681),(38,1139543211909562401),(39,1117024664419754081),(40,9150449853955188408377),(42,579392511970517377058615795734),(45,1892570),(46,139104932995265),(47,14429929631),(53,16510238834),(54,9335124485016840052923),(55,626472621396655201239675674776),(65,279805884528870633537433624608),(69,8265105217604838694970),(70,9334921800490868277401),(79,131956026589296),(82,122058341343347),(85,138555110113394),(89,1786042),(92,36574175471417937675730958),(100,138550948839478),(101,4169428079252425007121),(106,2039994),(108,85772108308513),(112,8080529675635695755414),(116,8302016706409355501713),(120,105563586043937),(131,1080969470195408960),(134,1925166),(139,16577650802),(145,126458468450406),(147,100615985487896),(152,8191178615430451478670),(155,15503646766),(168,1139516820207952017),(169,105563586494497),(173,14631256184),(174,16510779506),(181,1139547609687883890),(184,1786031),(185,16577781874),(186,12550856818),(187,1139547610761887858),(189,120411020517490),(191,9445791438660215226482),(192,118209983725682),(198,16912957555),(202,11437373171306787553299),(203,1139547610761625714),(204,11806208971939439173661),(205,1085471973532876846),(210,1042419866480822024533505925158),(213,6125540257300004097690147737665578),(214,131956428898385),(219,1058473471284396146),(227,5030631862445970836595770831593519),(228,16624574865262352122691598),(230,123155771564063),(232,32342123342433154566053902),(238,128655343943704),(241,9445602264933461287072),(242,16912957547),(245,105560699969583),(246,11142342363015744405542),(248,34155733468816078933450784),(250,135252413956210),(253,623994323982949507254440026144),(259,13208337187767973240879),(268,9150593984536695742522),(269,1585388572453380128),(293,16980582514),(294,128655411110043),(296,2064443),(297,2064570),(304,16926990841650492131721238),(306,9445854489054998413487),(307,1916987),(308,1139534415279661201),(311,128655344189494),(326,1917146),(340,279794095989347741577211330592),(345,2064618),(347,10603585551),(373,119859250855952),(379,1917111),(396,128655343976476),(414,31435871654542306642878486),(423,1080963972637270070),(431,14698373279),(451,1616854395612930118),(456,436899743470403601),(459,36574175471421784959795225),(464,136355146842232),(465,8191178615430451511449),(470,8191178615430451503246),(476,1117024664957018295),(503,16913350842),(545,9664061455),(571,16980517099),(609,16711950551),(636,16980386011),(680,1785971),(686,1020099166546597742856454406176),(716,119859250921496),(755,3547439),(806,3547447),(815,3547457),(816,100957481266341228285886534),(817,3099395317538511470598),(830,3514703),(848,34156139337732941200875552),(862,11142297321521979711530),(1028,3383583),(1031,9150621011627119288416),(1037,299615645461891771489036132384),(1039,3383599),(1046,1117027963626176743),(1048,36573843430029008950460454),(1056,11806425149669892284448),(1077,3514721),(1090,31435871654537908059422734),(1112,9150593984536427307062),(1136,13208413754460270542886),(1165,136352327213111),(1180,299615645646426766220475121711),(1235,1585386372356341792),(1247,34155991790804699544371238),(1280,1925351),(1282,9335160519312491135166),(1302,181970382438406),(1320,1035945574924869696),(1334,12987052816778589241376),(1344,2023659),(1347,34156139337718097458356256),(1351,1585329197751697440),(1354,9664847919),(1392,1974507),(1395,8486511180284925698087),(1418,1585329197751664672),(1462,1117015863091470423),(1522,1917043),(1551,1523827),(1557,11806425149670160719904),(1566,2105579),(1615,1071961176731140142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576210 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xa40bf801d0319 0x14192800f0b9a 0x423e401d8002 0xb600084308053) (w 0x4c2019c0011409 0x41d140398002 0x10e00080a4807f 0x1b2024c0010759)) (q (w 0x4132404b8002 0x6000800680a7 0x1540c080890f5d 0x2f941d0831903ba) (w 0x74007800900ba 0xc002815f02c6 0xe3d9801d07de 0x7d2003c4f90aa1))) (q (q (w 0x1c004800f9502 0xde01b8188803b 0x1d9a02ac4f90165 0x14c3b340578652) (w 0x1660b8876680a7 0x1ba02ec02b0f5d 0x23401b4061889a 0x18e0a88325006f)) (q (w 0x71c099806101b1 0x174099800900c6 0x1ef2030c0050006 0xd5c22187b90172) (w 0x1840d6818f00ba 0x1863da810d0006 0xc940018133006d 0x166201bc00502a2)))) (q (q (q (w 0x63c0ad809f072e 0x27c06582ea80c7 0xc02e8063006e 0x94c08680610246) (w 0xde06a8ae1187a 0xc9409981e30015 0xc002803700ba 0xc2e381e48007)) (q (w 0x2804001c0370f6e 0x7c001400597ca 0xe0048771000a 0x643c38251003a) (w 0xe00185cf0012 0x692002c0230e9d 0x206c32c8219022e 0x9ac02887851082))) (q (q (w 0x63c3cb84a10006 0x2e001879a8013 0x2435e82d10551 0x195c40f820b031e) (w 0x43460f87b51082 0x2600582950f72 0x19f433081951459 0x1ad435983870c9a)) (q (w 0x23842c58021008e 0x12840c789bf0036 0x1e843d3810714a2 0x6600187850f46) (w 0x12840c783571061 0x1ed43dc83f5052a 0x24015805d0032 0x198a00dc4b9021a))))) (q (q (q (q (w 0x1041c383f107f2 0x81c418808f012e 0x82c1ab833d110a 0x1f7c3f18ae7101e) (w 0x17400c82950036 0x12e413580090056 0x2657087bd021a 0x241358007001d)) (q (w 0x1e50080d504a6 0x5da004c1f10f25 0x1974266886b0436 0x1a82007cc2b150e) (w 0x5ac0cb8433099a 0x99a007c00f05ca 0x1eca003c787000e 0x1c064401983f6))) (q (q (w 0xc00c87868037 0x7600387708033 0x35400e8137009d 0x7e02f8004803b) (w 0x9400d800f1161 0x1dbc3b6834f0ef2 0x7460f80070006 0x354027801f0f5e)) (q (w 0x62c16681ec8037 0x207c32f81b71856 0x1574352849f04de 0x22c43c08b150106) (w 0x307c003876d069e 0x2c105801f0036 0x58437a4021803a 0xc401a803d0072)))) (q (q (q (w 0x2400b8a6d0d4a 0x307c0b987970116 0x14197820b0f5e 0x7c00580210732) (w 0x20b2004c01d0036 0x307c133817309d6 0x6aa004c0090036 0x30ac12782e9059a)) (q (w 0x5c352865f0bce 0x26c5b681f1162a 0x1400380210012 0x7c3d7801b090a) (w 0x2600e800b0416 0x24500800f0031 0x307c00e801b0016 0x1efa004c7b30f72))) (q (q (w 0x243c3857f00aa 0x1ec40e887b68013 0x7ac07084eb006a 0x49c09b83b90092) (w 0x3c402783990e2e 0x1e6c09987b302b2 0x2ca005c32f0f72 0x14197809b01c2)) (q (w 0x94a007c0070ee2 0xac007841104d2 0x1dc43c380050016 0x3e0018009000e) (w 0x3ac00bc4f904a5 0x4cc0078153007e 0x1dc43c380050016 0x2e0018009000e)))))) (q (q (q (q (q (w 0x1240708a9500b1 0x53c38b81270e66 0xcbc09986f902aa 0x3c06a800a801f) (w 0x243b8879b000a 0x1ef2001c0070006 0x1c3b8804501aa 0xcc12940098f66)) (q (w 0xcbc00484e70aaa 0x1c3b88003000a 0x38c001c0b3002e 0x1e1708002800b) (w 0xa004c0570005 0x5d4001400b85b6 0x5e1af8002801f 0xa00cc0430005))) (q (q (w 0x4c001401b849a 0x7602580028027 0x14a001c03b0005 0x9a00fc0090b82) (w 0xb400287b3039a 0x13e450082b28043 0x1d3c3dc82b70042 0x197c10081988047)) (q (w 0x1a9448d879b193e 0x2a3c00f801d006a 0x1ecc0e684550042 0x14399802f0866) (w 0x1dc400a8009005a 0x13e41594009826e 0x8c0868009002b 0x2602d874f0f72)))) (q (q (q (w 0x26004801700b5 0x12841ab80010f5d 0x14ac11987bd0172 0x574035824b031e) (w 0x3c54087bf0ee2 0x1ee42c1828d0afa 0x763d880090f6a 0x1ee43d980210732)) (q (w 0x1ebc04a81c8803f 0x2ac03584c30466 0xacc26585790b66 0xb427c80c70f7e) (w 0xa407480068043 0x57437c859d0b3e 0xe3c1ce87bf0b76 0x132c2648a81187a))) (q (q (w 0x1544146801d0afa 0xadc00f87b90f62 0x63c01040078e9e 0x1efc2bc800f0ee2) (w 0x243da800709f2 0x1e3a782b7003e 0x31c21981cd0021 0xb401780030ee2)) (q (w 0x1641598be505ee 0x1ecc1cc87b3021a 0xe003874f0f72 0xc086801500b1) (w 0x4c3cd4003800e 0x1ef425089390002 0x92c0c7852b0466 0x1dc4266815d00d6))))) (q (q (q (w 0x3c2648a810f7e 0x1ee400c828d0afa 0x5c3d880090f6a 0xc00b80590006) (w 0x1a6c4d3817a8003 0x46c23b880917ca 0x31c002843308aa 0x1ecc000802d005e)) (q (w 0x246a001c7af00ba 0xf4404a82610026 0x2f941258003009a 0x8cc17b87710566) (w 0xa3401680c7001a 0xe3a7800115c2 0xd415b819b0df1 0x2c3a780030722))) (q (w 0x10cc01680c7001a 0xa3427c87b3005e 0x6c0008ae10566 0x4570828d005a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h59 h61 h67 h85 h97 h101 h103 h105
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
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
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u39 := (R (R u97 Z4080 97) u103 103)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have good : Claims4 f s2576210 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4164,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1182,Z2242,Z3432⟩,⟨Z516,Z1388,Z2499,Z3704⟩,⟨Z707,Z1530,Z2889,Z3912⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1923 34),(R u63 (R u61 Z3135 61) 63),Z4048⟩⟩,⟨⟨(R u1 Z207 1),Z1218,(R u61 Z2295 61),Z3493⟩,⟨Z557,Z1414,Z2652,Z3762⟩,⟨Z751,(R u127 Z1586 127),(R (R (R Z2959 u105 105) u113 113) u125 125),Z3935⟩,⟨(R (R Z966 u67 67) u81 81),Z2026,Z3222,Z4070⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1282 u73 73) u81 81),Z2343,Z3560⟩,⟨Z615,Z1439,(R u61 Z2720 61),Z3823⟩,⟨Z784,Z1646,(R (R Z3016 u106 106) u114 114),Z3958⟩,⟨(R u82 Z1008 82),(R u34 Z2125 34),(R u127 Z3291 127),Z4114⟩⟩,⟨⟨(R u1 Z411 1),(R u82 Z1323 82),(R u127 Z2427 127),Z3620⟩,⟨Z648,(R (R Z1497 u85 85) u125 125),(R (R Z2802 u102 102) u114 114),Z3866⟩,⟨Z808,(R u34 Z1802 34),(R (R Z3093 u59 59) u64 64),Z3980⟩,⟨(R u82 Z1114 82),(R (R Z2217 u99 99) u105 105),Z3333,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1190,Z2259,Z3445⟩,⟨Z522,Z1393,(R (R Z2615 u55 55) u59 59),Z3719⟩,⟨Z716,Z1535,Z2906,Z3916⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u63 (R u61 Z3139 61) 63),Z4054⟩⟩,⟨⟨Z218,Z1225,(R (R (R Z2323 u101 101) u105 105) u125 125),Z3500⟩,⟨Z565,Z1424,(R Z2673 u50 50),Z3773⟩,⟨Z761,(R u127 Z1594 127),(R (R (R Z2964 u105 105) u113 113) u125 125),Z3939⟩,⟨(R u18 Z971 18),Z2031,(R Z3227 u125 125),Z4076⟩⟩,⟨⟨(R u39 Z320 39),(R u18 Z1293 18),Z2358,Z3577⟩,⟨Z619,(R u61 Z1454 61),(R (R (R (R Z2751 u85 85) u101 101) u113 113) u125 125),Z3830⟩,⟨Z788,Z1655,(R u127 Z3050 127),Z3964⟩,⟨Z1021,(R u34 Z2134 34),(R u127 Z3295 127),Z4120⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1332 82),(R (R Z2456 u47 47) u64 64),Z3637⟩,⟨(R (R Z666 u69 69) u73 73),Z1502,(R u127 Z2841 127),Z3881⟩,⟨Z814,(R u39 Z1854 39),Z3106,Z4025⟩,⟨Z1129,(R Z2221 u99 99),Z3341,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1199,(R (R Z2273 u100 100) u106 106),Z3460⟩,⟨Z529,Z1399,Z2627,Z3726⟩,⟨Z725,Z1540,Z2911,Z3923⟩,⟨Z936,(R u39 Z2013 39),(R u61 Z3184 61),Z4060⟩⟩,⟨⟨(R Z272 u2 2),Z1231,(R (R (R Z2328 u101 101) u105 105) u125 125),Z3525⟩,⟨Z590,Z1428,Z2691,Z3789⟩,⟨Z775,Z1606,Z2978,Z3946⟩,⟨(R u18 Z983 18),Z2067,(R u127 Z3252 127),(R u97 Z4084 97)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),(R u18 Z1302 18),(R (R Z2376 u102 102) u106 106),Z3591⟩,⟨Z628,(R u61 Z1465 61),Z2767,Z3848⟩,⟨Z792,(R u34 Z1723 34),(R u127 Z3057 127),Z3970⟩,⟨Z1038,Z2170,Z3317,Z4124⟩⟩,⟨⟨Z460,(R (R Z1364 u31 31) u59 59),Z2463,Z3661⟩,⟨Z678,Z1513,(R Z2855 u103 103),Z3900⟩,⟨Z818,(R Z1877 u33 33),Z3118,(R u97 Z4037 97)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2226,Z3375,Z4156⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1212,(R u61 Z2284 61),Z3465⟩,⟨Z536,Z1404,(R (R Z2644 u99 99) u113 113),Z3756⟩,⟨(R (R Z747 u31 31) u47 47),Z1546,Z2922,Z3929⟩,⟨Z948,(R u39 Z2019 39),(R Z3203 u64 64),Z4064⟩⟩,⟨⟨Z308,Z1262,Z2338,Z3542⟩,⟨Z609,Z1433,Z2700,Z3799⟩,⟨Z780,(R (R Z1630 u31 31) u64 64),Z2995,Z3952⟩,⟨(R u82 Z998 82),Z2080,(R u127 Z3260 127),(R u97 Z4096 97)⟩⟩,⟨⟨Z385,(R u18 Z1308 18),(R u127 Z2414 127),Z3616⟩,⟨Z633,Z1479,Z2781,Z3860⟩,⟨Z796,(R u39 Z1764 39),Z3068,Z3976⟩,⟨(R u18 Z1087 18),(R (R Z2193 u47 47) u59 59),Z3324,Z4130⟩⟩,⟨⟨Z497,Z1370,Z2482,Z3683⟩,⟨Z698,Z1525,(R (R Z2880 u55 55) u64 64),(R u97 Z3905 97)⟩,⟨Z823,(R u34 Z1916 34),(R u63 (R u61 Z3125 61) 63),Z4044⟩,⟨(R Z1177 u85 85),Z2231,Z3399,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4165,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1184,Z2247,Z3434⟩,⟨Z517,Z1389,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3706⟩,⟨Z709,Z1532,Z2895,Z3913⟩,⟨(R u82 Z906 82),(R u39 Z1959 39),(R u63 (R u61 Z3136 61) 63),Z4049⟩⟩,⟨⟨(R u1 Z211 1),Z1222,(R u61 Z2296 61),Z3495⟩,⟨(R (R Z559 u67 67) u73 73),Z1418,Z2664,Z3763⟩,⟨Z752,(R u127 Z1588 127),(R (R Z2960 u113 113) u125 125),Z3936⟩,⟨(R (R Z967 u67 67) u81 81),Z2027,(R Z3224 u125 125),Z4073⟩⟩,⟨⟨Z317,(R (R Z1285 u73 73) u81 81),Z2344,Z3561⟩,⟨Z616,Z1440,(R (R (R Z2747 u101 101) u113 113) u125 125),Z3826⟩,⟨Z785,Z1649,(R (R Z3017 u106 106) u114 114),Z3959⟩,⟨(R u82 Z1009 82),(R u34 Z2126 34),(R u127 Z3292 127),Z4115⟩⟩,⟨⟨(R u1 Z414 1),(R u82 Z1325 82),(R Z2430 u103 103),Z3632⟩,⟨Z654,(R (R Z1499 u85 85) u125 125),(R (R Z2805 u102 102) u114 114),Z3868⟩,⟨Z809,(R u34 Z1813 34),(R (R Z3094 u59 59) u64 64),Z4017⟩,⟨(R u82 Z1115 82),(R (R Z2218 u99 99) u105 105),Z3335,Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1191,Z2268,Z3449⟩,⟨Z524,Z1394,(R (R Z2616 u55 55) u59 59),Z3721⟩,⟨Z718,Z1536,Z2907,Z3917⟩,⟨Z917,(R (R (R u39 Z1983 39) u47 47) u55 55),(R u63 (R u61 Z3140 61) 63),Z4055⟩⟩,⟨⟨Z249,Z1226,(R (R Z2325 u105 105) u125 125),Z3505⟩,⟨Z573,Z1425,Z2678,Z3774⟩,⟨Z768,(R u127 Z1595 127),Z2965,Z3940⟩,⟨(R u18 Z972 18),(R (R (R Z2059 u100 100) u102 102) u103 103),(R u127 Z3249 127),Z4077⟩⟩,⟨⟨Z334,(R u18 Z1296 18),Z2359,Z3578⟩,⟨Z620,Z1455,(R (R (R (R Z2752 u85 85) u101 101) u113 113) u125 125),Z3831⟩,⟨Z789,Z1656,(R u127 Z3051 127),Z3965⟩,⟨Z1025,(R u34 Z2135 34),(R u127 Z3297 127),Z4121⟩⟩,⟨⟨(R u1 Z423 1),Z1341,(R (R Z2458 u47 47) u64 64),Z3639⟩,⟨(R (R Z669 u69 69) u73 73),Z1503,(R u127 Z2843 127),Z3895⟩,⟨Z815,(R u39 Z1866 39),Z3111,Z4030⟩,⟨Z1135,(R (R Z2222 u99 99) u105 105),Z3353,Z4153⟩⟩⟩,⟨⟨⟨Z158,Z1202,(R (R Z2275 u100 100) u106 106),Z3462⟩,⟨Z530,Z1400,(R (R Z2641 u99 99) u113 113),Z3729⟩,⟨Z726,Z1541,Z2912,Z3924⟩,⟨Z937,(R u39 Z2014 39),(R u61 Z3185 61),Z4061⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z1235,Z2329,Z3536⟩,⟨Z597,Z1429,(R (R Z2696 u100 100) u114 114),Z3791⟩,⟨Z777,Z1617,(R Z2989 u50 50),(R u97 Z3948 97)⟩,⟨(R u18 Z984 18),Z2068,(R u127 Z3257 127),(R u97 Z4086 97)⟩⟩,⟨⟨Z353,(R u18 Z1303 18),(R (R Z2377 u102 102) u106 106),Z3602⟩,⟨Z630,(R u61 Z1466 61),Z2768,Z3849⟩,⟨Z793,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z3061 127),Z3971⟩,⟨(R Z1048 u17 17),Z2179,Z3318,Z4127⟩⟩,⟨⟨Z471,(R (R Z1366 u31 31) u59 59),Z2465,Z3663⟩,⟨Z681,Z1514,Z2859,Z3901⟩,⟨Z819,(R u34 Z1906 34),Z3119,Z4039⟩,⟨(R (R Z1155 u31 31) u55 55),Z2228,Z3378,Z4157⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1213,Z2285,Z3467⟩,⟨Z544,Z1407,(R Z2645 u99 99),Z3758⟩,⟨(R (R Z748 u31 31) u47 47),Z1551,(R u61 Z2929 61),Z3930⟩,⟨Z952,(R u39 Z2020 39),Z3215,(R u97 Z4066 97)⟩⟩,⟨⟨(R u39 Z309 39),Z1265,Z2339,Z3543⟩,⟨Z610,Z1436,(R u61 Z2708 61),Z3800⟩,⟨Z781,(R (R Z1631 u31 31) u64 64),Z2998,Z3955⟩,⟨(R u82 Z999 82),(R Z2089 u33 33),(R u127 Z3261 127),(R u97 Z4098 97)⟩⟩,⟨⟨Z392,(R u82 Z1316 82),(R u127 Z2418 127),Z3617⟩,⟨Z634,Z1485,Z2783,Z3861⟩,⟨Z797,(R u39 Z1765 39),Z3071,Z3977⟩,⟨(R u18 Z1089 18),(R (R Z2195 u47 47) u59 59),Z3325,Z4131⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z1371,Z2484,Z3684⟩,⟨Z700,Z1527,(R (R Z2881 u55 55) u64 64),Z3907⟩,⟨Z825,(R u34 Z1917 34),(R u63 (R u61 Z3126 61) 63),Z4045⟩,⟨(R Z1179 u85 85),Z2233,Z3412,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4166,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1185,Z2255,Z3437⟩,⟨Z518,Z1390,Z2594,Z3710⟩,⟨Z712,Z1533,Z2898,Z3914⟩,⟨(R u82 Z907 82),(R u39 Z1965 39),(R u63 (R u61 Z3137 61) 63),Z4050⟩⟩,⟨⟨(R u1 Z212 1),Z1223,(R Z2298 u47 47),Z3496⟩,⟨(R (R Z560 u67 67) u73 73),Z1421,Z2665,Z3764⟩,⟨Z754,(R u127 Z1589 127),(R (R Z2961 u105 105) u125 125),Z3937⟩,⟨(R (R Z969 u67 67) u81 81),Z2028,(R Z3225 u125 125),Z4074⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z1286 u73 73) u81 81),Z2345,Z3572⟩,⟨Z617,Z1444,(R (R (R Z2748 u85 85) u113 113) u125 125),Z3828⟩,⟨Z786,Z1653,(R u127 Z3045 127),Z3960⟩,⟨(R u82 Z1011 82),(R u34 Z2128 34),(R u127 Z3293 127),Z4118⟩⟩,⟨⟨(R u1 Z415 1),(R u82 Z1329 82),Z2435,Z3633⟩,⟨Z660,Z1500,(R u127 Z2834 127),Z3874⟩,⟨Z811,(R u34 Z1814 34),(R (R Z3096 u59 59) u64 64),Z4019⟩,⟨(R u82 Z1120 82),(R Z2219 u105 105),Z3337,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1192,(R (R Z2270 u100 100) u106 106),Z3452⟩,⟨Z525,Z1395,(R (R Z2619 u55 55) u59 59),Z3722⟩,⟨Z721,Z1538,Z2909,Z3918⟩,⟨Z922,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3177,Z4056⟩⟩,⟨⟨Z261,Z1227,(R (R Z2326 u101 101) u125 125),Z3506⟩,⟨Z574,Z1426,Z2680,Z3784⟩,⟨Z773,(R u127 Z1597 127),Z2968,Z3944⟩,⟨(R u18 Z973 18),(R (R (R Z2060 u100 100) u102 102) u103 103),(R u127 Z3250 127),Z4078⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),(R u18 Z1297 18),Z2365,Z3579⟩,⟨Z621,(R u61 Z1456 61),Z2753,Z3832⟩,⟨Z790,Z1657,(R u127 Z3055 127),Z3966⟩,⟨Z1026,(R u34 Z2137 34),(R u127 Z3299 127),Z4122⟩⟩,⟨⟨(R u1 Z424 1),Z1349,(R (R Z2459 u47 47) u64 64),Z3641⟩,⟨Z671,Z1504,(R u127 Z2847 127),Z3896⟩,⟨Z816,(R u39 Z1867 39),Z3112,Z4034⟩,⟨(R (R Z1151 u31 31) u55 55),Z2223,Z3355,Z4154⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z1205,Z2276,Z3463⟩,⟨Z531,Z1401,(R Z2642 u113 113),Z3741⟩,⟨Z735,Z1542,(R u61 Z2918 61),Z3925⟩,⟨(R Z940 u17 17),(R u39 Z2015 39),(R u61 Z3186 61),Z4062⟩⟩,⟨⟨Z300,Z1247,Z2332,Z3539⟩,⟨Z598,Z1430,(R (R Z2697 u100 100) u114 114),Z3792⟩,⟨Z778,(R (R Z1628 u31 31) u64 64),(R Z2990 u50 50),Z3950⟩,⟨(R u18 Z985 18),Z2076,(R u127 Z3258 127),(R u97 Z4092 97)⟩⟩,⟨⟨Z377,(R u18 Z1305 18),(R (R Z2381 u102 102) u106 106),Z3613⟩,⟨Z631,(R u61 Z1467 61),(R Z2776 u50 50),Z3854⟩,⟨Z794,(R u39 Z1751 39),(R u127 Z3062 127),Z3972⟩,⟨Z1076,Z2185,Z3319,Z4128⟩⟩,⟨⟨Z472,(R (R Z1367 u31 31) u59 59),Z2474,Z3670⟩,⟨Z694,Z1515,Z2875,Z3902⟩,⟨Z820,(R u34 Z1910 34),Z3120,Z4040⟩,⟨Z1162,Z2229,Z3395,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1216,(R u61 Z2286 61),Z3488⟩,⟨Z545,Z1412,(R (R Z2646 u99 99) u113 113),Z3760⟩,⟨(R (R Z749 u31 31) u47 47),Z1552,(R u61 Z2931 61),Z3931⟩,⟨Z961,(R u39 Z2021 39),Z3220,Z4068⟩⟩,⟨⟨(R u39 Z310 39),Z1268,Z2341,Z3546⟩,⟨Z612,Z1437,(R u61 Z2709 61),Z3813⟩,⟨Z782,Z1637,Z3004,Z3956⟩,⟨(R u82 Z1000 82),(R u34 Z2119 34),(R u127 Z3262 127),(R u97 Z4100 97)⟩⟩,⟨⟨Z394,(R u82 Z1319 82),(R u127 Z2420 127),Z3618⟩,⟨Z643,(R (R Z1495 u85 85) u125 125),Z2788,Z3863⟩,⟨Z804,(R Z1770 u33 33),Z3091,Z3978⟩,⟨(R u18 Z1093 18),(R (R Z2196 u47 47) u59 59),Z3327,Z4132⟩⟩,⟨⟨Z512,Z1379,Z2485,Z3686⟩,⟨Z701,Z1528,(R (R Z2883 u55 55) u64 64),Z3908⟩,⟨Z827,(R u34 Z1918 34),(R u63 (R u61 Z3127 61) 63),Z4046⟩,⟨Z1180,Z2235,Z3417,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z92 1),Z4167,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1187,Z2256,Z3439⟩,⟨Z519,Z1392,Z2604,Z3716⟩,⟨Z713,Z1534,Z2901,Z3915⟩,⟨(R u82 Z910 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u61 Z3138 61) 63),(R u97 Z4052 97)⟩⟩,⟨⟨(R u1 Z213 1),Z1224,Z2306,Z3498⟩,⟨(R (R Z564 u67 67) u73 73),Z1423,(R Z2670 u50 50),Z3765⟩,⟨Z757,(R u127 Z1592 127),(R (R (R Z2963 u105 105) u113 113) u125 125),Z3938⟩,⟨Z970,Z2030,(R Z3226 u125 125),Z4075⟩⟩,⟨⟨(R u39 Z319 39),Z1288,Z2354,Z3575⟩,⟨Z618,Z1447,(R (R (R Z2750 u85 85) u101 101) u125 125),Z3829⟩,⟨Z787,Z1654,(R u127 Z3049 127),Z3963⟩,⟨(R u82 Z1012 82),(R u34 Z2132 34),(R u127 Z3294 127),Z4119⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1331 82),Z2446,Z3635⟩,⟨(R (R Z665 u69 69) u73 73),Z1501,(R u127 Z2837 127),Z3875⟩,⟨Z813,(R u34 Z1815 34),Z3101,(R u97 Z4021 97)⟩,⟨(R Z1126 u85 85),(R (R Z2220 u99 99) u105 105),Z3339,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1196,(R (R Z2271 u100 100) u106 106),Z3458⟩,⟨Z528,Z1398,(R (R Z2620 u55 55) u59 59),Z3724⟩,⟨Z724,Z1539,Z2910,Z3919⟩,⟨Z935,Z2011,(R u61 Z3183 61),Z4059⟩⟩,⟨⟨(R Z270 u2 2),Z1228,(R (R (R Z2327 u101 101) u105 105) u125 125),Z3524⟩,⟨Z588,Z1427,Z2682,Z3787⟩,⟨Z774,(R u127 Z1598 127),Z2977,Z3945⟩,⟨(R u18 Z982 18),Z2065,(R u127 Z3251 127),(R u97 Z4082 97)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),(R u18 Z1299 18),Z2371,Z3582⟩,⟨Z622,(R u61 Z1457 61),Z2755,Z3847⟩,⟨Z791,Z1658,(R u127 Z3056 127),(R u97 Z3968 97)⟩,⟨Z1037,Z2140,(R u127 Z3300 127),Z4123⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1363 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3651⟩,⟨Z677,Z1512,(R u127 Z2850 127),Z3897⟩,⟨Z817,(R u39 Z1868 39),Z3113,Z4035⟩,⟨(R (R Z1153 u31 31) u55 55),Z2224,Z3363,Z4155⟩⟩⟩,⟨⟨⟨Z184,Z1210,(R u61 Z2282 61),Z3464⟩,⟨Z532,Z1403,(R (R Z2643 u99 99) u113 113),Z3745⟩,⟨(R Z746 u47 47),Z1545,(R u61 Z2919 61),(R u97 Z3927 97)⟩,⟨(R Z941 u17 17),(R u39 Z2016 39),(R u61 Z3187 61),Z4063⟩⟩,⟨⟨(R u39 Z307 39),(R Z1260 u17 17),Z2333,Z3540⟩,⟨Z601,Z1432,(R (R Z2699 u100 100) u114 114),Z3794⟩,⟨Z779,(R (R Z1629 u31 31) u64 64),Z2992,Z3951⟩,⟨(R u82 Z997 82),Z2077,(R u127 Z3259 127),(R u97 Z4094 97)⟩⟩,⟨⟨Z378,(R u18 Z1306 18),(R u127 Z2411 127),Z3614⟩,⟨Z632,(R Z1468 u31 31),(R Z2778 u50 50),Z3858⟩,⟨Z795,(R u39 Z1763 39),(R u127 Z3063 127),Z3975⟩,⟨(R u18 Z1081 18),(R (R Z2191 u47 47) u59 59),Z3321,Z4129⟩⟩,⟨⟨(R Z484 u2 2),Z1369,Z2476,Z3680⟩,⟨Z695,Z1516,Z2878,Z3903⟩,⟨Z822,(R u34 Z1911 34),Z3122,Z4041⟩,⟨(R Z1176 u85 85),Z2230,Z3397,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1217,(R u61 Z2293 61),Z3489⟩,⟨Z548,Z1413,Z2647,Z3761⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 Z1583 127),Z2942,Z3934⟩,⟨(R (R Z964 u67 67) u81 81),Z2025,Z3221,Z4069⟩⟩,⟨⟨Z314,Z1274,Z2342,Z3559⟩,⟨Z614,Z1438,Z2710,Z3816⟩,⟨Z783,Z1643,(R (R Z3015 u106 106) u114 114),Z3957⟩,⟨(R u82 Z1007 82),(R u34 Z2122 34),(R u127 (R Z3263 u125 125) 127),(R u97 Z4102 97)⟩⟩,⟨⟨Z397,(R u82 Z1322 82),(R u127 Z2424 127),Z3619⟩,⟨Z647,(R Z1496 u125 125),Z2794,Z3864⟩,⟨Z806,(R u34 Z1801 34),(R (R Z3092 u59 59) u64 64),Z3979⟩,⟨(R u82 Z1113 82),Z2203,Z3328,Z4135⟩⟩,⟨⟨Z513,Z1381,Z2486,Z3688⟩,⟨Z703,Z1529,(R (R Z2884 u55 55) u64 64),Z3909⟩,⟨(R u18 Z891 18),(R u34 Z1922 34),(R u63 (R u61 Z3128 61) 63),Z4047⟩,⟨(R Z1181 u85 85),Z2240,Z3424,Z4163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
