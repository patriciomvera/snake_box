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
private def s2555587 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 105565599039546) (lf 548875) (lf 548875)) (lf 8560118009301034123400) (lf 15906611405) (lf 1711436585663037532)) (node (node (lf 25840603766799) (lf 15705350250) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607913) (lf 1777753) (lf 3473729)) (node (lf 118209782145171) (lf 101717107875993) (lf 1941733) (lf 3416479)) (node (lf 53328528793625) (lf 12953460897) (lf 13503521123394619293742) (lf 14362001438))) (node (node (node (lf 9597689991) (lf 12885688384) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 114912656949392) (lf 3326211)) (node (node (lf 82209907429036952849072140) (lf 138554169589866) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 133602945163411) (lf 136903762026649) (lf 3162451)) (node (lf 6789122479188201341064) (lf 1414162721943142426) (lf 108807456308923179341512744) (lf 9664462864)) (node (lf 105563922071696) (lf 1630279) (lf 1990771) (lf 12886237248))) (node (node (node (lf 900812294115631238) (lf 16643981379) (lf 900812294115631238) (lf 900812294115631238)) (lf 3154468903) (lf 1744981) (lf 3408159)) (node (lf 1812111379) (lf 12685090997) (lf 53332555767837) (lf 3539297)) (node (lf 12550627467) (lf 68723839311925) (lf 130307900334251) (lf 117657945423896)) (node (lf 1482921) (lf 5436416009) (lf 68727597867093) (lf 16644333688))) (node (node (node (lf 7453250302387237781643) (lf 128657222615126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446957) (lf 14832803989) (lf 3309875)) (node (lf 99516339658901) (lf 12416639143) (lf 1585320401323098192) (lf 3424627)) (node (lf 8117414157133615939724) (lf 1581239) (lf 130307900154029) (lf 117658213859356)) (node (lf 6715398561535624495238) (lf 13758980235) (lf 9298262528114529304756) (lf 136351119769646)))) (node (node (node (node (lf 1335431) (lf 12483035194) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 5436465167) (lf 139104664527069)) (node (node (lf 43432789794827) (lf 16643981413) (lf 43432789794827) (lf 43432789794827)) (lf 1466419) (lf 66526963769431) (lf 3178821)) (node (lf 1253401) (lf 136902151184565) (lf 7047274535) (lf 3383707)) (node (lf 35736342732825) (lf 680003) (lf 7584194609) (lf 15704342558))) (node (node (node (lf 10134610055) (lf 128655746220096) (lf 10134610055) (lf 10134610055)) (lf 15906218155) (lf 12470386349580669698066) (lf 3547567)) (node (node (lf 97316510998665) (lf 136355683172466) (lf 97316510998665) (lf 97316510998665)) (lf 8929061900174174208146) (lf 14832787659) (lf 3359063)) (node (lf 7969822190145161576584) (lf 103916399583387) (lf 136904835915977) (lf 131951059927056)) (node (lf 417827) (lf 98531217785703672605851654) (lf 1666395641519685682) (lf 14362632278))) (node (node (node (lf 2885804043) (lf 827470) (lf 2885804043) (lf 2885804043)) (lf 11879702699) (lf 7852466261) (lf 3178789)) (node (lf 5570453523) (lf 16443220149) (lf 12839366271999003951132) (lf 3211625)) (node (lf 121506840682651) (lf 139100906021045) (lf 129758144512170) (lf 131951596797976)) (node (lf 1876149) (lf 14564270279) (lf 136905641320661) (lf 102266258800686))) (node (node (node (lf 95118293049483) (lf 138552827412566) (lf 95118293049483) (lf 95118293049483)) (lf 91882494582086001678942224) (lf 1540279456911474758) (lf 3506487)) (node (lf 17044108140563) (lf 66524279136309) (lf 1859683) (lf 3252619)) (node (lf 18144022421519) (lf 1499311) (lf 9298226494919463764140) (lf 128653330300956)) (node (lf 7046766631) (lf 6241787981) (lf 1693419988130267192) (lf 12214362166)))) (node (node (node (node (lf 89070240874630) (lf 128655343566906) (lf 89070240874630) (lf 89070240874630)) (lf 129205167022219) (lf 53331750412365) (lf 139104597409980)) (node (node (lf 81605370723237347941498886) (lf 128658296356966) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 63225878470707) (lf 66526963769429) (lf 3293509)) (node (lf 84122774184073) (lf 136902151184537) (lf 128108608643239) (lf 10939924496)) (node (lf 53330676293661) (lf 11953940565911115726914) (lf 132507057856721) (lf 16912449566))) (node (node (node (lf 13355901063) (lf 138551351017536) (lf 13355901063) (lf 13355901063)) (lf 12684992653) (lf 118211795902611) (lf 3457297)) (node (lf 114910844690577) (lf 4094074931) (lf 14765670602) (lf 3539287)) (node (lf 32437673615379) (lf 1548349) (lf 132506789159081) (lf 85772107743256)) (node (lf 1466531) (lf 127008023044231) (lf 134706483585203) (lf 15436374118))) (node (node (node (lf 11476770955) (lf 16107044942) (lf 11476770955) (lf 11476770955)) (lf 11745452199) (lf 14564368595) (lf 3326245)) (node (lf 12013723795) (lf 30239992635415) (lf 16980353229) (lf 3244397)) (node (lf 121506572230797) (lf 106115557073053) (lf 1941613) (lf 10469228572)) (node (lf 56628540137479) (lf 15638077641) (lf 134706483601589) (lf 117659421818926))) (node (node (node (lf 112711552966797) (lf 15704342624) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849705) (lf 119311441748167) (lf 3440955)) (node (lf 30238650327059) (lf 66524279136297) (lf 1089997568963535010) (lf 3449251)) (node (lf 1288047087694561294) (lf 35738222010401) (lf 925775) (lf 138548935098396)) (node (lf 11879653543) (lf 6241755149) (lf 136905641238713) (lf 12214640694)))) (node (node (node (node (lf 4764852231) (lf 138550948364346) (lf 4764852231) (lf 4764852231)) (lf 3288703019) (lf 62128917192721) (lf 3162371)) (node (node (lf 95667176464518) (lf 138553901154406) (lf 95667176464518) (lf 95667176464518)) (lf 133602945179827) (lf 119311441764505) (lf 3457353)) (node (lf 101715094446217) (lf 32439015923739) (lf 127558852591782) (lf 105562780467216)) (node (lf 106113677893785) (lf 1745101) (lf 132506990739632) (lf 12215148598))) (node (node (node (lf 84122371432583) (lf 827459) (lf 84122371432583) (lf 84122371432583)) (lf 1433647) (lf 14430134419) (lf 3244315)) (node (lf 7674638256168252850316) (lf 12416622771) (lf 120960373571738) (lf 3408225)) (node (lf 102814874558603) (lf 68723839311931) (lf 1925227) (lf 102264782405656)) (node (lf 1384611) (lf 5436416071) (lf 133605831098546) (lf 16107462768))) (node (node (node (lf 13624270987) (lf 14362083414) (lf 13624270987) (lf 13624270987)) (lf 35737416622125) (lf 14832836821) (lf 3309867)) (node (lf 14161436819) (lf 1396146674501730326) (lf 139103053652125) (lf 3309935)) (node (lf 121508719730829) (lf 139100905906333) (lf 132507057873101) (lf 102265050841116)) (node (lf 127004935774343) (lf 15638012041) (lf 139104664330421) (lf 126455514972206))) (node (node (node (lf 17043571204107) (lf 16912449632) (lf 17043571204107) (lf 17043571204107)) (lf 106114751766673) (lf 972895731106496662) (lf 3350935)) (node (lf 47832447049751) (lf 66524816023577) (lf 893029) (lf 3187075)) (node (lf 18144022470673) (lf 1441187618913386528) (lf 876591) (lf 12482723870)) (node (lf 15637815465) (lf 13758980237) (lf 136904768684216) (lf 131953610063926))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12482797626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 14832738445) (lf 1711436585663037500)) (node (node (lf 43432789811215) (lf 16107044965) (lf 43432789811215) (lf 43432789811215)) (lf 132503030800529) (lf 53332287348821) (lf 3506497)) (node (lf 118209782145159) (lf 136901614297257) (lf 2007269) (lf 3441021)) (node (lf 35736342749201) (lf 106115557171377) (lf 1974385) (lf 786462))) (node (node (node (lf 10134560903) (lf 12885729344) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 1728595) (lf 3350935)) (node (node (lf 79724190736521) (lf 133057014022256) (lf 79724190736521) (lf 79724190736521)) (lf 133603213598867) (lf 136903761928345) (lf 3277139)) (node (lf 7969714099905612644488) (lf 12685107379) (lf 136905372803303) (lf 9664503824)) (node (lf 1335331) (lf 47834058006599) (lf 64329148424243) (lf 639011))) (node (node (node (lf 1138699) (lf 16912449603) (lf 1138699) (lf 1138699)) (lf 3154468879) (lf 5973385299) (lf 3440927)) (node (lf 1812127763) (lf 12416622741) (lf 68725987057741) (lf 3162467)) (node (lf 837755303000948874) (lf 35738221912093) (lf 130307900137643) (lf 10201333784)) (node (lf 1876137) (lf 7047159881) (lf 68727597867061) (lf 16912449571))) (node (node (node (lf 24740957921293) (lf 131955757547606) (lf 24740957921293) (lf 24740957921293)) (lf 35737416572945) (lf 16443416725) (lf 3359031)) (node (lf 117108525703317) (lf 12282290327) (lf 1585320401323098144) (lf 3506547)) (node (lf 8117414155484147122316) (lf 1581231) (lf 139104396091597) (lf 10469769244)) (node (lf 1384489) (lf 15772246155) (lf 9298276040562678857908) (lf 138550143057966)))) (node (node (node (node (lf 1204363) (lf 12483076154) (lf 1204363) (lf 1204363)) (lf 129204227498123) (lf 5302181903) (lf 139104664527037)) (node (node (lf 25840603750407) (lf 16644874360) (lf 25840603750407) (lf 25840603750407)) (lf 32439284441139) (lf 53332287348761) (lf 3195205)) (node (lf 31338296188951) (lf 136901614280857) (lf 6913024039) (lf 85771570872336)) (node (lf 53328528777241) (lf 811075) (lf 7584161873) (lf 16107044894))) (node (node (node (lf 11208351879) (lf 131954281152576) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 12470512450370236071954) (lf 3383707)) (node (node (lf 97317584773261) (lf 138554706460786) (lf 97317584773261) (lf 97317584773261)) (lf 8929061901273685835922) (lf 14832787611) (lf 3408215)) (node (lf 7969822190145161560200) (lf 12550824107) (lf 136904835915945) (lf 133050571571216)) (node (lf 811043) (lf 127008023060679) (lf 1666395090623021106) (lf 786467))) (node (node (node (lf 2885902347) (lf 1876046) (lf 2885902347) (lf 2885902347)) (lf 11879702695) (lf 5973385237) (lf 3195173)) (node (lf 10134659219) (lf 9002857885867424759956) (lf 12839492372788570325020) (lf 3228009)) (node (lf 86322065875085) (lf 139100906021037) (lf 129758144315562) (lf 133051108442136)) (node (lf 1026919682631073954) (lf 15638012103) (lf 136905641320629) (lf 105564793733166))) (node (node (node (lf 112710479093899) (lf 827488) (lf 112710479093899) (lf 112710479093899)) (lf 97318524526737) (lf 1540279456911474710) (lf 3522871)) (node (lf 30238650343447) (lf 35737953558569) (lf 106993846205060452603936802) (lf 3375481)) (node (lf 17044242358287) (lf 105565600006318) (lf 9298240007367613317292) (lf 131951865233436)) (node (lf 3825606697) (lf 7315529805) (lf 1693419988130136120) (lf 12214452278)))) (node (node (node (node (lf 1105927) (lf 131953878499386) (lf 1105927) (lf 1105927)) (lf 6862972516324592599178) (lf 53331750412361) (lf 139104597278908)) (node (node (lf 96216999387275) (lf 131956831289446) (lf 96216999387275) (lf 96216999387275)) (lf 63225610002451) (lf 66526963769417) (lf 3342661)) (node (lf 101715094462613) (lf 136901614182553) (lf 127558852821190) (lf 95667175669776)) (node (lf 53330676293657) (lf 1679561) (lf 132507057856689) (lf 11677319203))) (node (node (node (lf 13356032135) (lf 639043) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 16309199059) (lf 3522833)) (node (lf 6493974569610265067656) (lf 4094107701) (lf 120960373571738) (lf 3244381)) (node (lf 32437673615371) (lf 35738222026805) (lf 8855486620552901755048) (lf 10200793112)) (node (lf 1859747) (lf 117661167575174) (lf 134156727894226) (lf 15704342563))) (node (node (node (lf 13624254603) (lf 16241279054) (lf 13624254603) (lf 13624254603)) (lf 11745452175) (lf 14832804051) (lf 3162407)) (node (lf 14161207443) (lf 11437233557518980268054) (lf 14832738461) (lf 3309933)) (node (lf 103914654638221) (lf 139101174472877) (lf 68726792233005) (lf 10940022812)) (node (lf 88859811084653856798556166) (lf 14027399305) (lf 139104933028053) (lf 11677728814))) (node (node (node (lf 918828891648401546) (lf 16107044960) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751783057) (lf 119311441649815) (lf 3473723)) (node (lf 47830836371475) (lf 66524279136281) (lf 1089999767986790562) (lf 3473785)) (node (lf 1288046537603203086) (lf 11806208974138999439392) (lf 925743) (lf 1335326)) (node (lf 12416524455) (lf 14027432139) (lf 136905574121688) (lf 15369420854)))) (node (node (node (node (lf 2617434119) (lf 12885450816) (lf 2617434119) (lf 2617434119)) (lf 3020251149) (lf 132505178579089) (lf 3187075)) (node (node (lf 95667109314694) (lf 131957099724906) (lf 95667109314694) (lf 95667109314694)) (lf 133603213615283) (lf 136903762043081) (lf 3359055)) (node (lf 119307280490633) (lf 1414163272303001642) (lf 127008761233574) (lf 9664225296)) (node (lf 106113677893777) (lf 1876173) (lf 1085497268139327664) (lf 12482723875))) (node (node (node (lf 92919001391241) (lf 15435874371) (lf 92919001391241) (lf 92919001391241)) (lf 3288719403) (lf 133605092909203) (lf 3391773)) (node (lf 7674638256168252850312) (lf 12685058227) (lf 14094516378) (lf 3440993)) (node (lf 10537361547) (lf 33539064438813) (lf 7315742763) (lf 105563317338136)) (node (lf 1417379) (lf 7047028807) (lf 2007157) (lf 16241279011))) (node (node (node (lf 11476885643) (lf 14362124374) (lf 11476885643) (lf 11476885643)) (lf 35737416622121) (lf 16443449557) (lf 3359023)) (node (lf 7748434236364146507923) (lf 1396146124410372118) (lf 1135028616360984732) (lf 3482023)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 132507057873069) (lf 105563585773596)) (node (lf 127005875364007) (lf 8560262142083443769480) (lf 9298276040563618513108) (lf 128654538260526))) (node (node (node (lf 43431850270731) (lf 15435874405) (lf 43431850270731) (lf 43431850270731)) (lf 132504104607917) (lf 118761685926038) (lf 3375425)) (node (lf 118207768879251) (lf 101717107974297) (lf 958565) (lf 3219847)) (node (lf 35736342749213) (lf 1441187618644951072) (lf 843855) (lf 12885426206)) (node (lf 12416524425) (lf 14832771277) (lf 1121530463204868280) (lf 133053121708086))))) (node (node (node (node (node (lf 1138823) (lf 12482887738) (lf 1138823) (lf 1138823)) (lf 90068884478223274941366282) (lf 15906480269) (lf 1711436585662906428)) (node (node (lf 43433863553039) (lf 16108003440) (lf 43433863553039) (lf 43433863553039)) (lf 132504104607889) (lf 66526426882133) (lf 3522881)) (node (lf 819738705199775878) (lf 136901614297241) (lf 1892455) (lf 3506557)) (node (lf 53328528793617) (lf 869298094524989600) (lf 7584194665) (lf 1875998))) (node (node (node (lf 11208302727) (lf 15369502784) (lf 11208302727) (lf 11208302727)) (lf 11879686315) (lf 63227757764691) (lf 3449251)) (node (node (lf 97316511015053) (lf 136355548954736) (lf 97316511015053) (lf 97316511015053)) (lf 6863008549520194945170) (lf 1117012018962530504) (lf 3293523)) (node (lf 7969822190145161576596) (lf 12685107371) (lf 132506789404873) (lf 15369109520)) (node (lf 319523) (lf 43435608825863) (lf 1666395641519816786) (lf 1335374))) (node (node (node (lf 1006739467) (lf 14362001486) (lf 1006739467) (lf 1006739467)) (lf 3154436111) (lf 6241820755) (lf 3490079)) (node (lf 5570224147) (lf 16443187381) (lf 53332555702301) (lf 3309923)) (node (lf 85837127663781805736280084) (lf 68723839311917) (lf 129207851638955) (lf 126454038577176)) (node (lf 1482925) (lf 99135754527527676485877768) (lf 112434528969722038816768052) (lf 16912769148))) (node (node (node (lf 9887797121271134789642) (lf 133055269191766) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 62126769446953) (lf 9003002018649834406036) (lf 3408183)) (node (lf 954862087519248530) (lf 1515577) (lf 1585320401323032608) (lf 3539315)) (node (lf 8117414157133615890572) (lf 1532087) (lf 139104396091565) (lf 15369207836)) (node (lf 3288670247) (lf 128656552321162) (lf 2039929) (lf 102266795671606)))) (node (node (node (node (lf 1335435) (lf 15369453626) (lf 1335435) (lf 1335435)) (lf 129205167055019) (lf 12322785372643846045710) (lf 139104127525053)) (node (node (lf 43432789794823) (lf 16912449637) (lf 43432789794823) (lf 43432789794823)) (lf 63225878454323) (lf 66526426882121) (lf 3227973)) (node (lf 84628054252200188107210772) (lf 106115288604825) (lf 6912794663) (lf 9663922192)) (node (lf 35736342732817) (lf 630857) (lf 7584161841) (lf 16241279006))) (node (node (node (lf 13355835527) (lf 133053792796736) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 14430150867) (lf 3178765)) (node (node (lf 114910844559501) (lf 138555109113976) (lf 114910844559501) (lf 114910844559501)) (lf 1482805) (lf 14832722075) (lf 3424599)) (node (lf 1269787) (lf 12550824091) (lf 136905372803273) (lf 136349106503696)) (node (lf 1368227) (lf 118210990497927) (lf 134706483716307) (lf 1335392))) (node (node (node (lf 9597722763) (lf 15435874382) (lf 9597722763) (lf 9597722763)) (lf 97318524477583) (lf 6241820693) (lf 3227941)) (node (lf 12013707411) (lf 1499191) (lf 16980353237) (lf 3309929)) (node (lf 103914386186389) (lf 106115557138589) (lf 1062978719843958954) (lf 136349643374616)) (node (lf 1368103) (lf 13490512009) (lf 139104664576213) (lf 11677491246))) (node (node (node (lf 95118293082253) (lf 1876064) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 1540279456911376406) (lf 3359035)) (node (lf 47830836387863) (lf 35737953558553) (lf 133606435250403) (lf 3408249)) (node (lf 1288047087694594070) (lf 1581121) (lf 925803) (lf 133051376877596)) (node (lf 7046832169) (lf 5436448781) (lf 1693419987324829752) (lf 117659958689846)))) (node (node (node (node (lf 1543626759) (lf 133053390143546) (lf 1543626759) (lf 1543626759)) (lf 8633913991695816810658) (lf 62128917192783) (lf 139104060407996)) (node (node (lf 96216999387271) (lf 133056342933606) (lf 96216999387271) (lf 96216999387271)) (lf 63225878437907) (lf 66526963769369) (lf 3162439)) (node (lf 101715094462601) (lf 7084382990303170461848) (lf 127558852821158) (lf 100065222246416)) (node (lf 53330676293649) (lf 1745097) (lf 132507057660081) (lf 11678277678))) (node (node (node (lf 7305658333200028598407) (lf 14362001475) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 14295916691) (lf 3178773)) (node (lf 7674566190327676371080) (lf 3825639445) (lf 14765670554) (lf 3318163)) (node (lf 10404224881745549475850) (lf 35738222026797) (lf 9150634525732254580904) (lf 95667712540696)) (node (lf 368675) (lf 126457260597382) (lf 134156727894194) (lf 15704809578))) (node (node (node (lf 10403045515) (lf 16643981390) (lf 10403045515) (lf 10403045515)) (lf 792729753094504590) (lf 16443416787) (lf 3309863)) (node (lf 12013756563) (lf 1396146674501828646) (lf 16980353181) (lf 3342701)) (node (lf 103914386137229) (lf 139101174472861) (lf 110016382146554406048989228) (lf 95667980976156)) (node (lf 127005338443943) (lf 15638143177) (lf 139104933028021) (lf 11677769774))) (node (node (node (lf 918828892453707914) (lf 16241279072) (lf 918828892453707914) (lf 918828892453707914)) (lf 132504104607919) (lf 118211661586583) (lf 3506491)) (node (lf 30238650327047) (lf 66524816023605) (lf 827491) (lf 3506553)) (node (lf 1318945) (lf 1441187618913452080) (lf 876647) (lf 11677319198)) (node (lf 15637749927) (lf 14832738507) (lf 136905574121656) (lf 126456051843126)))) (node (node (node (node (lf 4764917767) (lf 12885540928) (lf 4764917767) (lf 4764917767)) (lf 7315234859) (lf 132505178546321) (lf 3227907)) (node (node (lf 1187857) (lf 133056611369066) (lf 1187857) (lf 1187857)) (lf 133602810945683) (lf 119311441666201) (lf 3440975)) (node (lf 119309428007061) (lf 1414163272303001626) (lf 1908841) (lf 9664315408)) (node (lf 106113677861009) (lf 1876181) (lf 132506990543024) (lf 12483584058))) (node (node (node (lf 110511187435657) (lf 15704342595) (lf 110511187435657) (lf 110511187435657)) (lf 3288719399) (lf 16309182611) (lf 3490077)) (node (lf 7674638256168252833928) (lf 12148170901) (lf 1810525) (lf 3490145)) (node (lf 12550643867) (lf 68723570860077) (lf 7181459499) (lf 10201096216)) (node (lf 1482915) (lf 5973352521) (lf 68727597867123) (lf 16241680498))) (node (node (node (lf 13624369291) (lf 15369683030) (lf 13624369291) (lf 13624369291)) (lf 35737416622097) (lf 14564368533) (lf 3211569)) (node (lf 10182981059645284720658) (lf 12416639155) (lf 53332555800609) (lf 3359091)) (node (lf 8117288054694580748428) (lf 9298023808194401697964) (lf 139104127639757) (lf 10469531676)) (node (lf 127005338427527) (lf 1663051) (lf 9298276040563618513076) (lf 131953073193006))) (node (node (node (lf 17043571204103) (lf 15436914790) (lf 17043571204103) (lf 17043571204103)) (lf 132503030833297) (lf 118761685827734) (lf 3408193)) (node (lf 118207768879239) (lf 136901614297269) (lf 1876195) (lf 3375485)) (node (lf 53328528793629) (lf 12953559225) (lf 843823) (lf 548894)) (node (lf 15637881001) (lf 15906513101) (lf 2072701) (lf 136351656640566))))) (node (node (node (node (node (lf 1204359) (lf 117660227125306) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 5436465223) (lf 1711436585126035516)) (node (node (lf 25840603750411) (lf 16242221170) (lf 25840603750411) (lf 25840603750411)) (lf 7084346957107568115856) (lf 53332287348809) (lf 3547567)) (node (lf 963870385950048390) (lf 106115288703129) (lf 7047274595) (lf 3539325)) (node (lf 53330676293663) (lf 581699) (lf 7584194641) (lf 15435874334))) (node (node (node (lf 13355786375) (lf 126456722931776) (lf 13355786375) (lf 13355786375)) (lf 12684992683) (lf 63227757748243) (lf 3514795)) (node (node (lf 114908697059465) (lf 138554572243056) (lf 114908697059465) (lf 114908697059465)) (lf 8929061901273753084066) (lf 977398781112287384) (lf 3342675)) (node (lf 7969822186296669536392) (lf 103916399648939) (lf 132506789404841) (lf 128652524994576)) (node (lf 352291) (lf 56630687948871) (lf 1666395641519816754) (lf 14362001443))) (node (node (node (lf 1812062219) (lf 786510) (lf 1812062219) (lf 1812062219)) (lf 11142049619144025096206) (lf 6241853525) (lf 3522847)) (node (lf 5570256915) (lf 12685058197) (lf 68725987057693) (lf 3342691)) (node (lf 85837127663781805736280076) (lf 68723839311901) (lf 129758144512202) (lf 128653061865496)) (node (lf 1876141) (lf 14027399367) (lf 139104933028083) (lf 100067235512366))) (node (node (node (lf 86321394720907) (lf 136353804124246) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446929) (lf 1761367) (lf 3424567)) (node (lf 1237015) (lf 35737953558581) (lf 1585320401054597152) (lf 3309941)) (node (lf 18144022454295) (lf 1532079) (lf 132507057627309) (lf 126454307012636)) (node (lf 3825541159) (lf 1679437) (lf 1693419988130267224) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 126456320278586) (lf 1335443) (lf 1335443)) (lf 129204361715851) (lf 1712209) (lf 139104597410012)) (node (node (lf 43433863667727) (lf 16913309820) (lf 43433863667727) (lf 43433863667727)) (lf 32439284424723) (lf 66526426882073) (lf 3260741)) (node (lf 84628054252200188107210760) (lf 136902151184553) (lf 128108608643271) (lf 9663963152)) (node (lf 53328528777233) (lf 696397) (lf 7583965233) (lf 16643981342))) (node (node (node (lf 11208417415) (lf 136352327729216) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 133605092925651) (lf 3244303)) (node (lf 114910844559497) (lf 3825639475) (lf 14161633435) (lf 3490135)) (node (lf 32437673631771) (lf 102816351084699) (lf 136905372803241) (lf 138548129792016)) (node (lf 1400995) (lf 127007083520135) (lf 134706483716275) (lf 15435874339))) (node (node (node (lf 10403029131) (lf 15704342606) (lf 10403029131) (lf 10403029131)) (lf 11879702671) (lf 7852433429) (lf 3309861)) (node (lf 10403111059) (lf 31339772796951) (lf 14832803997) (lf 3342697)) (node (lf 103914386186381) (lf 139101174472885) (lf 129207784521898) (lf 138548666662936)) (node (lf 30239724199943) (lf 14564335817) (lf 139104664576181) (lf 11677581358))) (node (node (node (lf 112710479126669) (lf 15435874400) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 1540278906820018198) (lf 3391803)) (node (lf 47832447000599) (lf 66524816023607) (lf 1053968771944571042) (lf 3424633)) (node (lf 1288047087694594062) (lf 35738222010417) (lf 925799) (lf 136349911810076)) (node (lf 7046897705) (lf 7315628109) (lf 136905641238745) (lf 12214599734)))) (node (node (node (node (lf 2617368583) (lf 136351925076026) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 53331750412305) (lf 1139544861982818492)) (node (node (lf 95667176464522) (lf 136354877866086) (lf 95667176464522) (lf 95667176464522)) (lf 92484965266054652776169490) (lf 136903762043093) (lf 3211591)) (node (lf 119309428007063) (lf 9150449853405433594024) (lf 1044962122311188646) (lf 102264245534736)) (node (lf 88521223381137) (lf 1876169) (lf 132506990739664) (lf 12214255651))) (node (node (node (lf 1122313) (lf 786499) (lf 1122313) (lf 1122313)) (lf 8707709976289488486540) (lf 16309215443) (lf 3522841)) (node (lf 7674638247921714299016) (lf 7852204085) (lf 14765605018) (lf 3375457)) (node (lf 10537361555) (lf 35738222026781) (lf 9150666052578913616040) (lf 100065759117336)) (node (lf 10773348927599370633250) (lf 1646665) (lf 134156727763122) (lf 16107044899))) (node (node (node (lf 11476787339) (lf 16912449614) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 14295916693) (lf 3244331)) (node (lf 14161240211) (lf 1396146674501828630) (lf 139103053717661) (lf 3285391)) (node (lf 121508719730837) (lf 139100905971869) (lf 139104396091627) (lf 100066027552796)) (node (lf 127005875314855) (lf 14564270217) (lf 136905641074869) (lf 15369355310))) (node (node (node (lf 1171471) (lf 16643981408) (lf 1171471) (lf 1171471)) (lf 132503030849681) (lf 118761685926086) (lf 3522875)) (node (lf 47830836371463) (lf 66524816023593) (lf 860261) (lf 3539321)) (node (lf 18144022470681) (lf 1441187618913452064) (lf 876623) (lf 12214255646)) (node (lf 12416589993) (lf 15906480331) (lf 136905573990584) (lf 128655075131446)))) (node (node (node (node (lf 4765048839) (lf 117660629778496) (lf 4765048839) (lf 4765048839)) (lf 3288702989) (lf 131955422757064) (lf 3293443)) (node (node (lf 44533509398543) (lf 136355146301546) (lf 44533509398543) (lf 44533509398543)) (lf 133603213631667) (lf 136903762043033) (lf 3457359)) (node (lf 119309428007049) (lf 1414163272302936090) (lf 66528037642343) (lf 117657408552976)) (node (lf 105563922071704) (lf 125358554317000) (lf 132506722107568) (lf 12885426211))) (node (node (node (lf 110512261243017) (lf 16107044931) (lf 110512261243017) (lf 110512261243017)) (lf 3288719375) (lf 1089988771796639890) (lf 3359007)) (node (lf 1543675923) (lf 16443154611) (lf 68725987057749) (lf 3514795)) (node (lf 12550627475) (lf 68723570860061) (lf 130307900334283) (lf 10201186328)) (node (lf 1417385) (lf 7047094345) (lf 66528306159669) (lf 16643981347))) (node (node (node (lf 13624500363) (lf 126458199326806) (lf 13624500363) (lf 13624500363)) (lf 35737416605713) (lf 16443482325) (lf 3244337)) (node (lf 86321931657363) (lf 101717107957911) (lf 53332555735073) (lf 3391859)) (node (lf 8117414157133615939732) (lf 1581243) (lf 139104127639725) (lf 10469621788)) (node (lf 127005875298439) (lf 15772262603) (lf 9150688575524852891828) (lf 133052584837166))) (node (node (node (lf 43431850270727) (lf 15704342629) (lf 43431850270727) (lf 43431850270727)) (lf 106114751733905) (lf 118211594469526) (lf 3440961)) (node (lf 118209782161559) (lf 136902151184567) (lf 1908965) (lf 3391869)) (node (lf 35736342749209) (lf 12953526449) (lf 647215) (lf 639006)) (node (lf 15637749897) (lf 14027432077) (lf 68727329235005) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22be2b785711099 0x1f62458c3cf073d 0x1f72459c8930ae6 0x22ce459856f0afa) (w 0x19ec31fc7090c7d 0x1a1245bc16d116b 0x22e61bd86858c52 0x19141bd86270d05)) (q (w 0x22f637886ee9177 0x23062f488bf8cfe 0x13b428948c386f6 0x231e24e839e918b) (w 0x1aea32dc7090cb5 0x139c464c6ef0de2 0x61c27348cb8bd6 0x233e31f86b6919b))) (q (q (w 0x19b2468c7090dd5 0x2344331466d8e12 0x234e0fa853691a3 0x191a46ac3f31161) (w 0xcdc3b546478c52 0x236607e847c91af 0x236e0c381830e41 0x23760d882a30021)) (q (w 0xdd246fc2ef05a9 0xb142f143758672 0xf1c1e7847c91c3 0x604075817091c7) (w 0x239e15c82a491cb 0xc6c474c66d0cf5 0x23ae0c3833906ee 0x1a32476c5570b2d)))) (q (q (q (w 0x13241c886b30dd2 0x23be0ed85148993 0x16da478c49f0bf1 0x22d40b848f38b8e) (w 0x1c0435c48f586f2 0x14b42f948f78dfe 0x23ee1b1877491f3 0x1af247ec62b0df9)) (q (w 0x23fe34186bd8d7e 0x1b6c34f490189ca 0x189631286668d3f 0x19f2333c8cf09c9) (w 0x42481c6ff0e02 0x19ba482c1370276 0x241e320866f8e02 0x241609e879d1209))) (q (q (w 0x42484c7c50021 0x1eb400847a18f42 0x1e763ce80108f5b 0x11da463c499118d) (w 0x23fc1bc490b886e 0x198e3848662921b 0x17aa468c8d105b1 0x198c33d490f917e)) (q (w 0xc72489c2d91223 0x189c33449158512 0x1404281860e922f 0x1ab637886ac9233) (w 0x2476236891b8c86 0x1bac354c7090d51 0x24863128642923f 0x42491c0cf020d))))) (q (q (q (q (w 0xbbc43347998f32 0xe7a492c81f0fda 0x12243fe492789a2 0x1ada494c7ef0fda) (w 0x1c0437f492b8d52 0x24b6188812a8dff 0x17da313c6270c89 0xbbc43b4645893e)) (q (w 0x72a497c7ef1042 0xe423d4c85d0f52 0x140c30849318d12 0x1f140e549338a02) (w 0x15c43bf47c5911e 0x15c440e49358f16 0x194249cc82b126f 0x1a4c311c1b70c46))) (q (q (w 0x12d215ac391056a 0x171c2fb465181a6 0x24f621c847a9277 0x42106c20d0a95) (w 0x171c2da493f81aa 0x250e27685489283 0x17ca34dc7090d35 0x148c42f49458b8e)) (q (w 0x158c2ce494790c6 0x75429385189293 0x1f6429187dc9297 0x11840ab80e4929b) (w 0x24740b8494f858e 0x1dfa4a8c7750fa2 0x1e224a9c7870af6 0x1dc24aac77f0aee)))) (q (q (q (w 0x1f8a4abc339066e 0x20724acc755068e 0x25763e5895b8afe 0x424afc8bb02e1) (w 0x15ec42f49618f2a 0x1e940084963908a 0x13f428185b28f4b 0x1264218847a92cb)) (q (w 0x7c40fa859e8863 0x16641e8853492cf 0x4bc3b349698b3a 0x17d23b3c80f0f0e) (w 0x167a4b5c4ff0a06 0x1f724b6c3cf07aa 0x1f6a4b7c89b0af2 0x25be4b785730ada))) (q (q (w 0x25c602e854b09e5 0x25ce3e884890fc1 0x25d63e9857910e1 0x152a4bbc52507b5) (w 0xdea4bcc2270466 0x1bc4370497b84ba 0x1b724bec6710dc3 0x7dc14347098e12)) (q (w 0x2606481837692ff 0x19924c1c42d073d 0x1b724c2c6df0e02 0x7f41ed48fd91fa) (w 0x26262808568930f 0x19244c5c6f90c31 0x17a24c6c1b70006 0x12542f5498f8a3a)))))) (q (q (q (q (q (w 0x264e2de878e9323 0x169a36fc7010dbd 0x1e42315c62b0dba 0x186400146dd9326) (w 0x16f42d446198c36 0xbb4177874c8c37 0x264e474831e8e9b 0x26563e382ef0f95)) (q (w 0x2642314c6290ced 0x13f4278467785e6 0x19b437e44f18366 0x153a4cbc31d1323) (w 0x18124ccc05b00ba 0xf442104997932e 0xdea4cdc5990b3a 0x155c2a4499d85de))) (q (q (w 0x26862ab860e933f 0x16aa4d1c2ef0ef5 0x133449349a58522 0xb5a4d3c4b1124f) (w 0x3ec23c49a99222 0x16ec30949ab918e 0x1854164860e935b 0x26c6148831c935f)) (q (w 0x165a4d9c27f0165 0x117c30a49b58a4a 0x1a8637c86a0936f 0x16f442b49b98d12) (w 0x26f6179882e9377 0x1d6a4dfc4370975 0x23442f449c1867e 0xbc019847e91a3)))) (q (q (q (w 0x271622c839e9387 0x165c2ce81f90a69 0x271e22d839e8a6b 0x11ea1f2c05d07c9) (w 0xf241cf44af895e 0x17e416285e09393 0x123c2f549cb8be6 0xc4c58688891f)) (q (w 0x6e400846898722 0x17cc28189ca8373 0x273622d860e9317 0xeca277c4fd09dd) (w 0x243427149cf8792 0x106620c84e693a3 0x23624e9c43708f5 0x117c2d949d5918e))) (q (q (w 0x276621984b513af 0x276e2f981fd0bed 0x277623f83c908f5 0x277e25d83f50969) (w 0x60c18e890702dd 0xf1c28c49e18672 0x13b42d949e387a2 0x12d41f284b093cb)) (q (w 0xb5c490817087cb 0x27a61a3837693cf 0x15a2487c90f06ed 0x11cc23245698802) (w 0xa042cc447388ea 0x27ae291859e88eb 0x27b6236892b09cd 0x167c2cb822f0ad1))))) (q (q (q (q (w 0x27be46784e68ad3 0x20c20b89f182de 0x27d6097816c93e7 0x14da4fbc55d0a8d) (w 0x17442e481cb0ab6 0x27ee1f1854e93f3 0xb5a48bc9170d5d 0x27fe0b689fd9242)) (q (w 0x5b2057c0af0241 0x24740b649ef93de 0x149c28a491d81f2 0x280e20984e69403) (w 0x482349c6930721 0x7645004a058072 0x14520ecc1cb0ad6 0x6fc4fc85130066))) (q (q (w 0x16cc2e885cd03b2 0x181a4fcc39909da 0x1afc35749039206 0x84610888dc8d5f) (w 0x27a2500c3b508ed 0x19aa503c6c10d0a 0xc423d466b8d0e 0xce43e54a0988ee)) (q (w 0x1f642bd87ce9417 0x12c402e893e941b 0x16cc2dc845f13b2 0x1e5450684ed13f2) (w 0x2824500493f8fae 0x10041fb84b093f3 0x1f5c49f839f1403 0x283e07c816c927f)))) (q (q (q (w 0x11aa508c433073d 0x2842509c6bb0d5a 0x7cc2fc4a158ab2 0x145250bc52b0a2a) (w 0xe4250cc52b03ae 0xcc1d9468d8d1a 0x28762898a1b8a2a 0x234e28988d30a35)) (q (w 0x287e3ee85710f9d 0x287a510c5230be5 0x24fe49f87d7142a 0x1f2a50ac5c70c1d) (w 0x5f43ba4a1f91f6 0x28964938a149447 0x12c2348c6910721 0xafc2f14a2787be))) (q (q (w 0x179a514c5b30b72 0x16ec2708a2b9192 0x28b630a8611097a 0x125423d80fb0e69) (w 0x26e41c84a2f8902 0x1f2c14287129373 0x17da518c187030a 0x50425d4a338942)) (q (w 0x28de24b89f8946b 0x287a51cc0f905ad 0x1f6250fc1810326 0x13343074a3b8af6) (w 0x281e50384e2947b 0x1f1a51fc45b13f1 0x14742cc4a4181f2 0xfec2584a4384ae))))))) (q (q (q (q (q (q (w 0xcbc19087c8948b 0xa2410189d9025a 0x25cc28e85e6865f 0xcba523c7e1143a) (w 0x291c37786f10ce2 0x276406a80111412 0x116c2dc85bb0f2a 0x1f4c02f85b30b92)) (q (w 0x24fc27685471286 0xf7c1cf432f941a 0x151c3eb832f0ddf 0xcbe49f8a0d09da) (w 0x5ba378c5230b2d 0x6cc27747958106 0xaa60d882a889df 0x176a0f0c1ad03c1))) (q (q (w 0x140c2ef45db8a06 0x178628185e08bbf 0x84a279c1b309e5 0x6bc10a4213835e) (w 0xaae0d882aa842b 0xa9a2eec5030bb9 0x6c415242a78362 0x238628188e0854b)) (q (w 0x14ca2f1c5030bc5 0x13fc29b453389fe 0x15ae280856a8a6f 0x812473c1b111cd) (w 0x13dc2904205834e 0x171627d85c48a43 0x155214bc1a9052d 0xe24215455589f2)))) (q (q (q (w 0x10a61c484288857 0xea20e9c1a503a5 0x6ac27543a9870e 0x10c607d843089d7) (w 0x7624b8c1b312e1 0x187c00141d98012 0x188631080028c3f 0x6da001c61d0005)) (q (w 0x192c0db461d8c92 0x192e32681b68c93 0xe420dbc64f036d 0x1a3c1c8464d8d16) (w 0xf1634c83c48723 0x18ea2c0c6d90b01 0x1b6c318463b8e02 0xf1636d83c48c63))) (q (q (w 0x18ca31ec6bf0c79 0x1a1c31b46338d0e 0x193e37c86c28c6f 0x194a343c6f90d29) (w 0x1bec32446538df2 0x193637d864c8c93 0xa345c6e90d95 0x1ba432540038dd2)) (q (w 0x1a36374868c8c97 0x1a921c8c6d70721 0x1ad430f468f8d6a 0x1a4635a86908c3f) (w 0x42310c6790c41 0x6f400841ad835a 0x6ce0d98010837b 0x420d1c1a30021))))) (q (q (q (q (w 0x6c400841af835e 0x6ee0dd80108363 0x4233cc7730021 0x1ef400846958f62) (w 0x1a963dc80108d33 0x4235ac7530021 0x1ed400846bf8f82 0x4638880108d87)) (q (w 0x72a004c0090395 0x3c0e5400d801a 0x13d41c584ea801f 0x13ae27e84f28397) (w 0x27ca279c05b12e1 0x14040ec46cb830a 0x1234242869083b3 0x123613d8212890b))) (q (q (w 0x239a36bc1df0549 0x240d842df85be 0xcdc1bb46d9801a 0x1ba6200859c8db7) (w 0x275a37cc68506f1 0x11542dc46fb88a6 0x8bc4c447018b6a 0x1882388c5970b3e)) (q (w 0x1d4e0b880f701e6 0x28823b9c3450c45 0x240c1bc47b18b92 0xdec45f85ec8f6b) (w 0x165c12b851d0f73 0x244b047bd8b3a 0x1ed23e0c00d001e 0x165c2cf855104ae)))) (q (q (q (w 0xd8452047b58a46 0x4f43e448fb91f6 0xddc3aa89718672 0x108c25a49d793d2) (w 0x16ec2d949f3825a 0x29061d8847e941b 0x1f5c184830f0f81 0x292e14889fe9493)) (q (w 0x153c526c2290ad5 0x155434886d2949f 0x1924364852094a3 0x2824067896094a7) (w 0x1744b04a5588f6 0x282425884b5019e 0x29662168a5788f6 0x26ae4d580fd12c1))) (q (q (w 0x183a52dc12d0969 0x148c50e4a5d8ba6 0x2986164861494bf 0x183c30a82c90bbd) (w 0x1f063eb87c094c7 0x1f02532c1ef0a41 0x13641cf4a6788ea 0x136630a84d789ae)) (q (w 0x61c3aa87cb06aa 0x16aa534c7d702fa 0x11644e64a6b89d2 0x29b613e87c0939b) (w 0x64c1bb4a6f8506 0x1814111855494e3 0x1b442aa4a738c02 0x29d629285128aab)))))) (q (q (q (q (q (w 0x290c1bd4a778756 0x1f241b289950bd2 0x7824cac7cb0672 0xe345394a4381fe) (w 0x188c36786d50a42 0x17ac11181ef0566 0x22f430086050bce 0x138435c86bb0dfe)) (q (w 0x1b560e585a6871b 0x29da53cc3ab0a25 0xf1c2cb4a7b89da 0xf442cc4a7d8796) (w 0xdec3e54a7f8b3a 0x23661d888d89503 0x1dd2541c4ed1451 0x13b42a34a859462))) (q (q (w 0x2a2621785b2950f 0x2a22545c1d70a31 0xeac28c4a898b9a 0x2a3e47d87ca951b) (w 0x165c2cc8a6f0841 0x147453183950732 0x183c2dd82c90bce 0x6da537c7e10c2a)) (q (w 0xdec156834305ee 0xa0c3e587c106f2 0x1e4c3ea8257050a 0x11b4062842a8687) (w 0x5a43ba40c588d2 0x24fc29288c49523 0x1f2c54283849527 0x29f4462437186e2)))) (q (q (q (w 0xf7c3e0839f0a4e 0x2a1c11382c90b9a 0x155c30a860f1286 0xf8c25b4a958fae) (w 0x10f44b08a978276 0x2a4c1ca83af1452 0x2a5427687d7127e 0x31254cc5770fb6)) (q (w 0x26e620384131372 0x1f5c1cf8433065d 0x10f41d789609537 0xe542928a29118a) (w 0x2a1c02f83df1536 0x131c3aa8a991286 0x1f5c2768a950fc6 0x2a762bb87db097a))) (q (q (w 0x1674389827d0685 0xd0e207841709be 0x132c1a18a2309cd 0x1f5434686910d66) (w 0x8ac2cc43438f9a 0x7ec1e287c10a3a 0x39c0918125006e 0x287c39a83a308da)) (q (w 0xde20984e702ea 0xfa42738a690ee9 0x1aa435e80370686 0x1bac37986f50d0a) (w 0x116c23183950dee 0x183c5318a6f0592 0x1f843f185570c2a 0xde4b987d1097a))))) (q (q (q (q (w 0x7ee2f38a650bd5 0xce41bd82cf052d 0xac412b82850f96 0x23ec50582968687) (w 0x12d214bc2b1059e 0x109c14b8a8f13ae 0x137c234846d0846 0x1f1a14bc4bd080e)) (q (w 0x61c14887cb06c2 0x12d409e87750f92 0xac62d284e70846 0x1af42d38603052e) (w 0x1a1435487090dfe 0x1bdc37586ed0dea 0x1b1433081cb03f6 0x1f5432686910d92))) (q (q (w 0x130c2c184bd0f9a 0x154426387550b7a 0x14fc25c42978aee 0xce43e48a47027a) (w 0x22f430188fb0f96 0x1f4435c86bb0dfe 0x61c54742cf8aa2 0x1f4416784e70eea)) (q (w 0x11a4236842312e6 0xdc2167c9730fa2 0x17ac198817505ca 0x1aec375860309ce) (w 0x1aac35686a90dfe 0xedc20983a3059e 0x1f4425e8551052e 0x1f843ef85bd12e6)))) (q (q (q (w 0x2a7401b84c70eaa 0x15ec3ec85770fb6 0xde41a185a6852f 0x1bdc37586850e12) (w 0xa142f381cb0f96 0x95c21386c50cc2 0x11b434887130a3a 0x137c2cb859d08d2)) (q (w 0x103c2038413082e 0x130c2bb87cd0faa 0x2a4420642cf8b7a 0xac42d3434388da) (w 0x1bac37a87090d7a 0x1b2436281fb0396 0x1f343ea864d0d22 0x1d542de85770b06))) (q (q (w 0x1f4447d89948563 0x2a3a1b8c7e10b7a 0x166412b837106f2 0x1a1445e85e70a3a) (w 0x1f4427386c10d76 0xdc63f085bd12e6 0x1cd421080e3015d 0xb9408585970b32)) (q (w 0x22f42f385eb0a3a 0xf7c1a1839f0d3a 0xdc40ba84b107ba 0x11a4236842301ce) (w 0xb3c15883b70746 0x25cc3e884bd0fae 0x1f843ef85bd0986 0x2a7401b84c70eaa)))))))) (q (q (q (q (q (q (q (w 0x15ec3ec85770fb6 0x1b240fd40af852e 0x2a14273410b8c9a 0x14742cb8599081e) (w 0x1aa435d86eb0bce 0x16f414b80af0d5a 0x1f8454e87df006e 0x1f6c2bd87d912e6)) (q (w 0x2a5453140378aee 0x110425f87e30aae 0x1f642bb87db006e 0x144a01bc4bd0af6) (w 0x1f72057c5a509d2 0xde01b82978ae2 0x169c2d280c90851 0x42c37587090193))) (q (q (w 0xac649886a10b7a 0xb3e21b8a7b065d 0x1a4415886c50395 0xf7c4638a548563) (w 0x1f5c25884b507c6 0xdc61ef85468687 0xe7c27483c58ab2 0xd0c211842d0b4a)) (q (w 0x1af42738a1f0e6a 0x1f5c37586f50e12 0xec44e185188997 0x12d41f1813712c2) (w 0x106c2cd44df8962 0x84c36582250e26 0x16c096813d0eea 0x15641ef854b096e)))) (q (q (q (w 0x147426f842d073e 0xedc20984cb0bce 0x130c2de87550562 0x1f343ea87d7098e) (w 0xb3c3ef8467097a 0x15c43ee85770fb6 0x2962158c57b0fb2 0x155c4d08a6308b6)) (q (w 0x1f8c25f82b08997 0x1f743ed82cf0996 0x15ec2b885770fb2 0xac601b84bd0fc2) (w 0x12dc21c813b12c1 0xd3400644df8962 0x25841d589d48cc3 0x1f5c1ef83e3073e))) (q (q (w 0x1a7446c84de8d3b 0x1f6c1a18a590872 0x1d542bd85770fb2 0x1cd424084bd098e) (w 0x132c3ed4343892a 0x137e2b885770fba 0x12f42d083430fc6 0xd0e3f082b1006e)) (q (w 0x1f7a34ec43714ad 0xac4240869d0686 0x29ca01bc4bd006e 0x42c36886ed0dfe) (w 0x1b42158c5bd0d1a 0xd0e53981fb0d16 0x1aac35486ff0dd6 0x1044158842508d2))))) (q (q (q (q (w 0x15dc2bd84070826 0x15ec2de838d0b7a 0x149c53642b18aee 0x105c476859d0e26) (w 0x1bd435e84e1081e 0x26845378a630bb2 0x1f6c15887e30aae 0x1f542bd85770fb2)) (q (w 0x1f743f087930f9a 0xdc2b887d10b42 0x1f2c1a78a66871b 0x95c198822b13a2) (w 0x1fc03d86208d17 0x2bc03184270142 0xab40f786cf0c46 0x16ec2ef85eb03f6))) (q (q (w 0x22f43458a2d0c22 0x1aec0c786330e12 0x138438986c10d6e 0x23b412b840f083a) (w 0x149453e8a7f0eaa 0x133449384d5076e 0x1f643ed87e30aae 0x1f5c2bd85770562)) (q (w 0x1f843c987cd0faa 0xdc2b887dd0fa2 0x1d52031c38d0b42 0x247c4dc407b9446) (w 0x1044209857b0216 0x7bc31186ce80ff 0x17ac0fd82230566 0x1bac30086050bce)))) (q (q (q (w 0x11a435586a90dfe 0x1fc2208a830846 0x1fe20984070af6 0x17c195827d0425) (w 0x2be4a18a870b3a 0x1f6c0578a9900f5 0x138c2bd87d90aee 0x16d44dc86ad0d76)) (q (w 0x1c4c03f85bb0b82 0x1f5c2078411082e 0x1f843c987cd0faa 0x2a543f184ed0fa2) (w 0x15c43ee85770fb6 0x1f6403187df006e 0xedc529407b8af6 0x291c11182b303de))) (q (q (w 0x180430285e70bd6 0x1f643f087930faa 0x2a1c1ef8a9a80ff 0x2be4628a930a4a) (w 0x11a403f84231419 0x1aec35486ff117a 0x1f8c27086b70d72 0x13b43e88a9500f6)) (q (w 0x15dc3ed80af0742 0x18c3ef857b0fb2 0x1ee01b85710fba 0x14402b80b50e25) (w 0x138c4b0841702ea 0xf341e383af09c2 0x153c356893f0d76 0x10f42548469150e)))))) (q (q (q (q (q (w 0x1461d084ed0846 0x2a0c197855714f9 0x2bc03d86fb00a2 0x15dc3ec87db09da) (w 0x1f743e887d70af6 0x18c3ef80370ae2 0x1474542859e80a3 0x22f41a140638bce)) (q (w 0x16f435c86bb0dfe 0x1544518859c80f7 0x1bb437f86010eea 0x104403d84e300c6) (w 0x16f43ee840f0826 0x29cc1c780c880c7 0x1a3c32786d10396 0xacc0db861d0c96))) (q (q (w 0x179c2f5822303de 0x1bfc45e86050c02 0x1adc35c86bb0e12 0x1f542de806309c2) (w 0xb3c3ef84670f26 0x15ec3ec85770fb6 0xbc0f040638fba 0x23b40f888e305c6)) (q (w 0x29fc1d585250a32 0x1f8c26f8557124e 0x1f643ed82cf00c6 0x1f843eb857b0aee) (w 0x4ec26d40638fba 0x18242cb407b937e 0xdc2b8806280ff 0x23dc271405180a2)))) (q (q (q (w 0xa444cb40638c0a 0x5043aa87c9067e 0x1f1c25d812d0276 0x28244b080ff07c6) (w 0x1cd42408a2f08f6 0x322057c5bd092a 0x1a840e58a7311fa 0x1a4449886c50da6)) (q (w 0x10740c287128217 0x1af41ed84e50eea 0x3fc0f086e3007e 0x275423e85190b4a) (w 0x29dc1d5852509d2 0x42c1f38411073e 0x14e40578423085a 0x12043e687d50fae))) (q (q (w 0x1cd424884890926 0x14142de8583092a 0x3fe2bb87da815f 0x2be51d87df015e) (w 0xf8c1c9839500f5 0x258407f8437065e 0x10dc34e8a2f1412 0x120401b85fd015e)) (q (w 0xde3f0805112e6 0x11f428c81f11485 0xeac2928a7f13aa 0x1f5c265892709a2) (w 0x89c109407b8aae 0x2be25a86150652 0x249c53e89ab08f1 0x298a057c7d7015e))))) (q (q (q (q (w 0xf8c057842d0952 0x13c42a3854907be 0x120407f855700f6 0x14424a873512e6) (w 0x1ee01b87e30fc2 0x11dc49383ab1475 0x1f8c03d84370d3a 0x25cc24087d7006e)) (q (w 0x4ec4df403780a2 0xde01b829680a3 0x145203dc03b0401 0x138a057c51b0796) (w 0xec423e410b9426 0x80653e847683df 0x23b2111c66702d9 0x804156c3cf07aa))) (q (q (w 0x35c21f42018aae 0x4b448a42b1896e 0x1c42159c4b50b6e 0x23b2167c3930a4a) (w 0x1f643ed83298a4a 0x3921a1c57b0aee 0x396094812b0196 0xd0e2b883430fb9)) (q (w 0xe7a01bc0370fa5 0x29321c6c4d3099e 0xe3e2a3854f0802 0x17d2213c49b073d) (w 0xddc30282e50b76 0x1b0435c86850dfe 0x11e63da840f09ca 0x132e32586570409)))) (q (q (q (w 0x23b223cc52308f1 0x103c20a87dd0a5a 0x18ce01981e089bf 0x144a32bc5630c1d) (w 0x11f2319c5150c66 0x273a345c3ab0936 0xb840ef85f908e2 0x14fc28986330a2a)) (q (w 0x2562346c4b5096e 0x18fc33d837912e2 0x1f2c346812d02de 0x95c51882850506) (w 0x105c2cb859f0e26 0x148c3f1840f0812 0x1f6401b85710fba 0x273c4e5468d8af6))) (q (q (w 0xcc4b08439086a 0x1a3e3eb85130a2a 0x148c51084551395 0x1a7422888d48d3b) (w 0xf8c347853f0b2e 0x148c3eb84b5096e 0x17e417086328d1f 0x12c2170c515142e)) (q (w 0xf2423884970dde 0x145401982e1139e 0x29b421046b38a26 0x14fc2cc859703ee) (w 0xe541cc85d70962 0x28844e585f90d3a 0x1a763eb85230d66 0xdec364c2e50be9))))))) (q (q (q (q (q (q (w 0xa1446a87cb08b6 0x14fc2cc859704ae 0x106c2cb46d18fae 0x23fc36846d38ab2) (w 0x14fc2cc8a3109ce 0x109c21f46d18902 0x1b4425880d708a2 0x120436587130da6)) (q (w 0x1a3c09686b30d3a 0x1f643ee85230d1a 0xdc3eb857b0ae2 0x14b41cf44278fa6) (w 0x126c24b839e8d1b 0x109e21387748d1f 0x153c2b0805b0425 0x14a453c469d8a8e))) (q (q (w 0x1b4608181ee8d67 0x1b8e28983c91439 0x1bce25184a1073d 0x1bd62118a5b141d) (w 0x3b4203840912a1 0x120434787350fa2 0x133c1c689cb0946 0xa143e5847912b2)) (q (w 0x167c38984011462 0x1f5c20784170b2e 0xdc29184bd0fc6 0x288422f89ca8e27) (w 0x292454047938a46 0x25b42fa825705ca 0x156c300839f0b76 0x12f43eb85510802)))) (q (q (q (w 0xfec45847b588b2 0x28c43da47c988b2 0x1bfc3e485970b3e 0x138436086b90d0a) (w 0x148c38987930902 0xdc25e87e30fae 0xe5429689ca8e27 0xa5c3898a3a8f6b)) (q (w 0x109e3ba84270fa6 0x17e411581f70f81 0x148c30a85990baa 0x12c2389c5571342) (w 0x25e430a42b18562 0x1c4c14b47d58abe 0x15741cf4713806e 0x1f2a3f0c6150fbb))) (q (q (w 0x139c23a86c10df2 0x95c115840f0f82 0x165c2ea8a690662 0x148c15686150b32) (w 0xa5c24085571342 0x17e237cc0370e26 0x1be451d47138622 0x1be621387750fa6)) (q (w 0xdec3e0827b0f95 0xb9453f825703ee 0x17e42ea8609052e 0x1f5c49385290be6) (w 0x1f241a14297806e 0xa5c51d43438fae 0x139436086850686 0x135426f875502fa))))) (q (q (q (q (w 0x109c37c84bd124e 0x1dd43e980370fae 0xd0e19c8376852f 0xde2213c1370969) (w 0x11541f244df8672 0x23414a898c8df3 0xddc0b7831d055e 0xa5634286470c52)) (q (w 0xabe2ea82fd0be9 0x27da14bc29701fd 0x3b44f6475587be 0xf444e547d78302) (w 0xb242f047e3872a 0x23de1ac86149163 0x7dc2fc48fb8abe 0x23f62ab852f0b32))) (q (q (w 0x253248ac225050d 0xcba49fc57b0ae2 0x13b41e486e308e2 0x2604302432f918a) (w 0x254650b8632929b 0xb824acc43d0b71 0xce423c42e189da 0x25c6119861292c3)) (q (w 0x28524b9c0eb02d9 0x2804347497989a2 0xfec1cf4995886e 0x26ae49f8036932f) (w 0x26ac14b832f1475 0x26544bc40ff81fe 0xb843ed432f8d1e 0x15ec2bb893f0fb2)))) (q (q (q (w 0x1f6e03680b28fb3 0x3fc01b87d9052d 0x3fe2b28610806f 0xa5e1cf85631429) (w 0xe7a3ecc4ed0d65 0x8a410949798ab2 0x9a4324865c932b 0x26ae22a839e8cbb)) (q (w 0x26e64938a5d073d 0xea24e5c38d096d 0x762358469003a 0x273e2f6858d06f5) (w 0x138a4ebc5bd0c09 0x99431149f79192 0x3e40b84a0b84c2 0x1a4437385c4941b))) (q (q (w 0x1b9e1fa89c48b8b 0x16ca170c52305c1 0x27341cf4a138866 0x1b0250fc557055a) (w 0x7dc2cf48b99172 0x181c29d831a9447 0x149c23a4a2d8672 0x28c60ef8518945f)) (q (w 0x139a213c43d084d 0x158c5314a2b9456 0xc4c2fc4a3b8732 0x7c40f04a438a56) (w 0x29262de890e948f 0x1f3a526c34d02b5 0x17542fb4037806e 0x183c3e485f294ab)))))) (q (q (q (q (q (w 0x296607589e694af 0x165a52ec5cf0c25 0x12d2532c39f0802 0xc3c2fc4a678286) (w 0x29b622d85e094d3 0x7e429b4a6f8bea 0xfe40394a7387aa 0x234e27688d287f3)) (q (w 0x29e601780d30359 0x2a063fb85770fd5 0x139a542c3390fc9 0x112c15a4a8f9172) (w 0x5140f5821f07da 0x61c3bb42b5828e 0x281e2638a069523 0x2a4e1a384c713a1))) (q (q (w 0x181a54ac2f90ff9 0x240c26f4a99867e 0x4c409986209207 0xbd41a083769537) (w 0xddc15b8604953b 0x96c30e42b78682 0x264c26f4a9f84b2 0x106c4a44aa18672)) (q (w 0x96412d81b69293 0x1fd42bd87ea9547 0x3c0068798954b 0x92c4b64aa78fe6) (w 0x15ec3fa83c90a32 0x15c43fc857f0f8e 0x9345234aa987aa 0x2aa43f5424d8056)))) (q (q (q (w 0x2a9e0048aa6948f 0x1ddc3f2818309bd 0x1f9c38a8aa986ce 0x167412b827504ee) (w 0x1f9a555c57f0f8e 0x180c1b18367150a 0x1a1437f8aab0aa2 0x16f42f386f70dda)) (q (w 0x14742bf87c70902 0x287c4938a3a8ddb 0x2aae1258518950b 0x2abe2918aad8b3e) (w 0x2a143ff86ed1559 0x1fd43e38aaf0ffa 0x1fec3f5857b0afe 0x2a165408a470fe6))) (q (q (w 0x2ab622d84510b65 0x2abe27683c5073e 0x2a0452387f3154a 0x15c43f54a85950a) (w 0x2a165428ab18ff2 0x12dc09686cb0eed 0x1fcc3e48ab38902 0x1fe43f7841b0e2a)) (q (w 0x2ad654283f30ae2 0x7ac04482190529 0x137c1bb816f063e 0x1b0434286470c52) (w 0x1f940c388cd0672 0xd8c1b387e70eee 0x1e5c3f484b5025a 0x1fbc2bf87c70fe2))))) (q (q (q (q (w 0x1fec228840f0902 0x1ffc2bd87f5155e 0x116c2b887f91342 0x1f245238ab5073e) (w 0x2ab214ac7f3150a 0xa543f54a8589da 0x24ac46642959502 0x2abe29d86029257)) (q (w 0x12c255ac2c10241 0x1ffa55bc4b701ae 0xde426f83310c2a 0x65427386c10d0a) (w 0x83438a87e70fca 0xfcc20d825704ea 0x1bc42cc840f0f92 0x15fc3e384810ab2))) (q (q (w 0x15ec3fa85230fde 0x15dc3fb85710ff2 0x1dda106c7f30fd6 0x2ae63f7840f0fae) (w 0x1c543bb84170fad 0x1fb455c859f04ee 0x834379868f0e6e 0x12043f985230fde)) (q (w 0x15ec3fa82950742 0x15fc3e385710ff2 0x1a14554420d8fd6 0x105c0ca84e70d82) (w 0x9d413b87e70e2a 0x1ffc2cf827584ae 0x15dc3fb848111da 0x15fc3e385710ff2)))) (q (q (q (w 0xd9c53347d78fd6 0xc40138121032e 0x231c1d98005000e 0x17ac17282f90e6e) (w 0x120454287fb0b7a 0x1fd42bb87f7052a 0x116410687fd0af6 0x291c1cf845108ba)) (q (w 0x1fac2bf87c70fe6 0x1ffc24088cd1192 0xe7c22c845b1342 0x1fdc2b887f90fe6) (w 0x108420787eb0aee 0xd8c3f34a67948e 0x15fc3e387d714ce 0x75428a47d78fd6))) (q (q (w 0x1f5e3eb87769553 0xd8c3bb8a670fcd 0x299e3f5857f0f8e 0x1fd44f286ed0ff5) (w 0x114410687fd0af6 0x116c4d087ff0fae 0x1fcc523839f08b2 0x15dc3fb85710ff2)) (q (w 0xf12106ca670fd6 0x15ec3fa859b0a1e 0x1fdc2b887f90ab2 0x9242a446ed8aee) (w 0x9d43ff88ed0a1e 0x1f1c2bd87f50dda 0x15c43fc85590afe 0x1c5213ac5770fee))))))))) (q (q (q (q (q (q (q (q (w 0x1f241f9841b1566 0x83414a82750fe6 0x12043f585710ff2 0x114425a420d8fde) (w 0xa563f98aa684eb 0x1bb654384ed149d 0x1b8c3ebc3d5073d 0x2562523c4ed150a)) (q (w 0x16d2527c79911ba 0x1672533c29b0b96 0x63c3a84aa78456 0x2ace49384b4831f) (w 0xb6255cc2910b4d 0x16ec17285a5130a 0x108255dc5f30bf2 0x116425a4abd87e6))) (q (q (w 0x264c1bc4abf873e 0x244e489837a9583 0x265a561c0d10361 0x265e25d84b708a6) (w 0x16e42d982bf0549 0x11ec1e483b4958b 0x10dc2dc43b588fe 0x16cc15f85b8958f)) (q (w 0xa942dc4ac9886e 0x2afa565c4371592 0xbb44894abf93be 0x146c0fa81e09227) (w 0x6341bc4acd8a26 0x26542a34acf866e 0xf5428c49958a9e 0x11ec4ee8abe95a3)))) (q (q (q (w 0xcdc26a876095a7 0x2b5e1d5839e95ab 0x222a56cc97d0b51 0xa4416a496b92d6) (w 0xe2c27a898c95b7 0xf541e5847c89eb 0xac016851a931b 0x11ec1d58abe8057)) (q (w 0xeac23e4abf88fe 0x2b7e12e84de95bb 0x145221fc453087d 0x157c36c4ae18a46) (w 0xae427f832b0a92 0x17dc4ed85f311ce 0x153c254861295c7 0x16cc2da832b0646))) (q (q (w 0x1f5c2fa43238b8e 0x1f5e15288e70392 0x16cc06c8ae30646 0xa92191c5c70b6a) (w 0xfd415d854d064e 0xc9e2ae860f0c22 0x1b642af834b0c21 0x17cc47382b909fe)) (q (w 0xc8a2a6c5f713b6 0x364193854d155a 0xc8e2e385b50b66 0x6fc0fb859f0ad5) (w 0x23541ea85f5062a 0x153c28086f3073e 0xcac533835f0a92 0x16cc06c83230fae))))) (q (q (q (q (w 0x153a193caad0b6a 0x27822a6c54907ee 0x1e2c41588a70106 0x1f5e42887291026) (w 0x1c7442b82671541 0x2a862b8880484cf 0x77428d83b1094d 0xa940e281af0426)) (q (w 0xeca571c0d90656 0x141078acd08e2 0x24dc2b8826695cb 0x4840ba87d71542) (w 0x239c101828915c6 0x9c05b8031057a 0x12dc096802b0492 0x84c0d781dd0a36))) (q (q (w 0x36419582a5038a 0x14cc572821306c6 0xff41fb84050ab2 0x7140e083930802) (w 0x3642a6832b054a 0xcac47385f506e2 0x36419183270a9a 0x99e55685b50b66)) (q (w 0x216042808f0e19 0x2143bf80810e39 0xc9e07c846a810b 0x20843bd81850e31) (w 0x1dfc097875e86e3 0x4bc3b543f7900a 0x138a299c8130f16 0x156c2a447d7898e)))) (q (q (q (w 0x8242a68a10955b 0x17dc15c86d911ce 0x99c2f984ff13b6 0x28462da85b301b2) (w 0x22ca571c0f913cd 0x16cc06c88e706ce 0x2ab450885290b6a 0xae436c88e70412)) (q (w 0x17cc27f89db0bee 0x16d42d980d904ce 0x284621b85b284cf 0x221c00680090d31) (w 0x34004879c95cb 0x1e140064ae7901a 0x2bae3c2800895d3 0x2ba65758ae90cf1))) (q (q (w 0x2ba2573c00f15cd 0x1e82574c785001e 0x2094004800d001e 0x26261fe8988904b) (w 0x17aa575c5990b3e 0x2bc1d949f793ee 0x2bbe276851a95db 0x177a578c4ed0a29)) (q (w 0x25c430745df936e 0x81c2af854892e3 0x17762ef85dc936f 0xed22efc5570b31) (w 0x26ec4294af38876 0x2bd62e386109377 0x2cc05d83ff00e9 0x2be61148ae895ef)))))) (q (q (q (q (q (w 0x2ab257dc9270c29 0x4ec25b4afd840e 0xe541cc842095ff 0x2c0e0fb85989603) (w 0x2c1616282b90b69 0x145428983c712cd 0xa0c5744b078a62 0xf40914b0984fa)) (q (w 0x2ba2586c19d1617 0x165c2cf856503e2 0x7cc0f88384961f 0x155c53089a09623) (w 0x2c4e291859894c3 0x1dd2553c565154d 0x29fc1368b158afe 0x1dfa58bc77f0aca))) (q (q (w 0x1f544aa4b198afe 0x2c5c2108abd07f6 0x2c7602e81429637 0x1ccc21884b11566) (w 0x28ac24484950f02 0x1e3c3c285990a3a 0x133430784550b76 0x1e0c1cf81911372)) (q (w 0x1d443bd8b1b0836 0xd2c1ac822b06a6 0x1e142078b1715f6 0x14b44934b178aca) (w 0x64c45c84e29637 0xb9418487330ef6 0x17cc2fa84810de6 0x22e625e85d50f0a)))) (q (q (q (w 0x276c2fc86091605 0x14bc5114b1f8a5e 0x17d2590c7850f92 0x2c7c3e48b2100fe) (w 0x254a03fc52f0f0a 0x2c7e0f984eb0a2a 0x2c8628a85750f0d 0x14bc47e8b1f0bf1)) (q (w 0x17ca58fc9db0b8e 0x249c3094b238baa 0x17543c282c1164b 0x155c3084b278a5a) (w 0x2c8c59385f69653 0x2c7e58f8ae90baa 0x17bc4d085750f11 0x14b449385230f0e))) (q (q (w 0x22e2591cb1f0f0a 0x158c3c1859f04ae 0x1f242cb87850f92 0x1fc57448b98f0a) (w 0x1fe5918b1f1172 0x2c8245cca230be9 0x22e42e384eb161e 0x139a45cc8ed0f12)) (q (w 0xcc43c18195121a 0x103c240878515f6 0x1654386877b079e 0x22e412b8b090502) (w 0x1a1436483768b2b 0x1b260c984e70d82 0x1b243bd830f0be9 0x1e0c2e986130662))))) (q (q (q (q (w 0x158c379839f0e66 0x12043c285950b32 0x2ba445c83cf081e 0x165603f8b23163e) (w 0x175430982c10be9 0x1fe591807f0b2a 0x12d22cac41d073d 0xd5c30946c9827a)) (q (w 0x2436268860e9173 0x2c261ea83c91189 0x754152800b1329 0x8445748b0f83ae) (w 0x13b42d985b90b96 0x2c862958514963f 0x2ba42938b0f0a29 0x153c37682290422))) (q (q (w 0xeca587c4ed150e 0x7540578b23957e 0x13b43c28ae90426 0xf2c5914b2780be) (w 0x2c9c0df82070c66 0xa7415080d501a2 0x13b43c2800701b2 0x6fc1b48212964f)) (q (w 0x2ba41038b149657 0x16cc2e882a51656 0xebc1ef839f0866 0x13b43c28b270cf2) (w 0xcae195805f0efe 0x10ee1d8843b0cf1 0x1bbc1d7843d0cf1 0x17c19585b90e02)))) (q (q (q (w 0x19e2195c4ed0f0a 0x24d2593c43d07c6 0xebc5938a290aae 0xcac2a48785072a) (w 0x3445914b2b89da 0x14da591c00701aa 0x76450e81bf155a 0x173459186790762)) (q (w 0xf8c21985b30ba2 0x2cac1cf87010a92 0x13b43c2832b0a9a 0x16cc2e88b0e8657) (w 0xe64380842f1512 0x1f745144a8989da 0x1e141d8843b1512 0x1f761958a8709da))) (q (q (w 0x16cc2e885cd03b1 0x24d20ecc3990866 0xecc0ec839f078a 0x153c54382290f0a) (w 0x1f720ecc4ed0656 0x153c0ec89bf00b6 0x2c520ecc4ed0656 0xcac2a7877f041e)) (q (w 0x182425c43b389da 0x16cc2dc8a2901aa 0xebc1d98679087a 0xcac54381d9072a) (w 0x2ba20ecc4ed0f0a 0x153c114832b942e 0xf241d78b27150e 0xece0ec85cb09da))))))) (q (q (q (q (q (q (w 0x1534543852b15f1 0xecc1cf86ef143a 0x172427687850876 0x2c7a1d9c1d90b96) (w 0x2ba429585150066 0x7642768a870452 0xcc15086788877 0x10ea304c5150c66)) (q (w 0x1e141cf854d07be 0x13b40ec85cb0b92 0x182457e89348877 0x14a419584ed037e) (w 0xecc2dc843b0792 0xcae0ec84ed0b96 0xece2da829904cd 0x2a14377443b89da))) (q (q (w 0xb741b485f7132a 0x16cc2da80d9054a 0xa7c13342dd89da 0x19e41d7843b05ba) (w 0xcac2d985b501b2 0xa7e0ec84ed0f0a 0x13b414f820b13f5 0x76414c8a1915d2)) (q (w 0xd9c4a842dd89da 0x15341cf83c90a52 0x17242e582a50422 0x2c00284ed0f0a) (w 0x99c16e81d9053e 0x8460ec84ed05ba 0xa7c0028b270a9d 0xb7627682110b72)))) (q (q (q (w 0x15641cf896d142d 0x14ac28a81f1126a 0x17c1058a8715d2 0x16d438085cb05ba) (w 0x1e140ec829f0422 0x14941cf41d989da 0xe4c37642118ab2 0xa7e2e782110a6e)) (q (w 0xa642da87010b96 0x82c5438acd15d2 0x1e14002805f041e 0x2314276851b03ea) (w 0x77433c420b83b2 0x16cc2da821301b2 0x84a14cc5cb14ce 0x36414d867903ba))) (q (q (w 0xa7a14dc5b30b6a 0x2ba414c829b0ba2 0x7d43c282290a86 0x76446284ed0a36) (w 0x2c643ba429f8416 0xcae0ee8b2685bb 0x17442e78a2905ba 0x1e140e282990536)) (q (w 0x82c0ec84ed0a36 0x19e214cc29f150e 0x10ee06c829b8dae 0x1c042f185290ddd) (w 0x82c3c2843b0b6a 0x17f4104829f150e 0x146c0fa829915d2 0x10ee0ec88c509da))))) (q (q (q (q (w 0xa6c00382a11599 0x12f430a429b8a36 0x182658b859c8a87 0x1e4430485730f15) (w 0x1dd414d85b90876 0x2ba411282070412 0x7d4105829f0532 0x76446284ed0a36)) (q (w 0x15cc19587748417 0x1e2c57485cf0b66 0x146c0fa85570abe 0x15242a781d9118a) (w 0xa9214cc4ed0416 0x76e0e281db06ce 0x16d40ed85730ee9 0x7d429b83950bc6))) (q (q (w 0x1e2c0ec88c50a36 0xa642a6856b038a 0x76e276820b0a92 0x14a41cf85c91425) (w 0x764462878503b6 0x76e276820b0a9a 0x84457485d11425 0x7d43c281db155a)) (q (w 0x15240ec88c50a36 0x1c020edc4ed0416 0x2ab41088ae9053a 0x231428d81f50f0a) (w 0x13b4105854903b2 0x1724469429983b6 0x14a41cf429b872a 0x2ba42af829b1452)))) (q (q (q (w 0x1e1406c829d0b66 0x764462851b03ea 0x13b4105854d0a92 0x178a0edc29903b6) (w 0x15aa14dcae90abe 0x14a414d81c50b9e 0x76c2da8701073e 0x82c2a4854d0532)) (q (w 0x764462851b03ea 0x11f20ecc78509da 0x125439941db85c6 0x16c406c82a88417) (w 0x122c42240d9857e 0xf2c4fc42998e7e 0xd34574429b88ee 0x1014039429f86a2))) (q (q (w 0xb8e0ec878c8553 0x12d2195c17712e5 0x6543c14405897a 0x22e221dc8db0e1a) (w 0x157430a45d18b9e 0x15641ef854a8daf 0x9e413f82948ddb 0x1dd6070812a8ddf)) (q (w 0x1f1c3eec57f0fd5 0x17641cf47c786c6 0x184c1fe89c68bb3 0x234e1e787c915f6) (w 0x236e379830b0ee9 0x25461c98399094d 0x1f1a1fcc05307f1 0x15fc49f47c786c2)))))) (q (q (q (q (q (w 0xdc621d8370927f 0x1b6221dc5cd1479 0x13f427946d9801e 0x1ed61cb87b489e7) (w 0x8420d5c1ab09e9 0x259451442118a02 0x171627d85c489eb 0x236a4b2c1911525)) (q (w 0x1404c48db8392 0x18bc0484097812e 0x203457340918006 0x1c042f185b48133) (w 0x1400381428c5f 0x23142768a1a901b 0x215c20b872e92e7 0x1c2c20b875e938f))) (q (q (w 0x13fc28085989427 0x145405785369437 0x151c02f82128a6f 0xb242fa42138a92) (w 0x15242a6856a9453 0x3400786be947b 0x146a533c88b0012 0x16f44344a8995da)) (q (w 0x13543094a9390ca 0x18262b28608955b 0x3fe2b285dd01fd 0x222c44385bd111d) (w 0x24242de8ae49117 0x24006800f0d7e 0x3c0d946bf9116 0x222e27e8009001a)))) (q (q (q (w 0x1782447c00f0359 0x16f445145e188aa 0x20c3f54ae7914e 0x2be62de87fc95db) (w 0x28d2587c4371411 0x15433c4a3587c6 0x184258ac029019e 0xf244e24b178bba)) (q (w 0x17da58fc47b08fe 0x17e2591c5d308b2 0x12da593c3d1079e 0x108c2024b2b80b2) (w 0x1e340ec8788880b 0x17d453685f8965b 0x2cbe14882d694db 0xc0e17e83031115))) (q (q (w 0x16e02d805f137d 0x4b42118ad90641 0x1b0a02fc4b70962 0x2204007800d0012) (w 0x3c00481ae9103 0x3400487a495b3 0x1662598c84b001e 0x167a599c5f50c16)) (q (w 0x14bc469c5f911a6 0x234a0e1c1c30502 0x2bea469c5e512d6 0x2cd62e9839f0ac6) (w 0x184c2b18b23073d 0x234c2968b350c22 0x17d2469c5e512d6 0x164e46986110b26))))) (q (q (q (q (w 0x1f02591c5230c65 0x267c440827b0af2 0x3c0068009035e 0x164c28185d51116) (w 0x234c13d81c306c6 0x164e1b187c08387 0x6bc4cf88810af2 0x3c00680091116)) (q (w 0xd3c1a985e512d6 0x171c2fa47c18386 0xa042978b3291a7 0x164a0e1c1c30f82) (w 0x70c18783090aca 0x155c2b288810af2 0x1f060e1830f0612 0x21f24b5c57d0d29))) (q (q (w 0x25ac0048b338afa 0x25ae0e1830f0612 0xc3c4b58b330019 0x16624b5c1c30612) (w 0x25ac00784ff0706 0x70c184830f0f82 0x25ac00785030c22 0x70c18783090f82)) (q (w 0x222c17f82391646 0x164c0e18309061e 0xbfe0e1830f0612 0xc2607c80eb0e81) (w 0x70c30885f10b31 0x1f0417f835304f6 0x3c00487ac8387 0x13c03942ff801a)))) (q (q (q (w 0x1fb2027c16502be 0x1ce184873701da 0xbfa008c00d0021 0x2434a42ff90da) (w 0xc2643e800d001e 0x2b4a1c1c00f15c9 0xf544854593886e 0xf3c48543cb8796)) (q (w 0x143c14d45f1878e 0xe7c37386fb1216 0x12d44ef89bf0796 0x3e416c46e7886e) (w 0x21f6097832a8f83 0xdda4b5c17b0f05 0x211a4dfc2ed02fe 0x2cce3e98ae58afe))) (q (q (w 0x29e1e980a70081 0x2cd628184ff0be5 0x2cde2bf8579109d 0x292e3f680731495) (w 0x2ce6430856d10c5 0x1e0259dc8fb0aca 0x1a4259ec859030e 0x14144b14b3f897e)) (q (w 0x2d0e17c8a709683 0x1a4a3b9c3410ee5 0x21125a2c4c3097e 0x2d264318b478ae2) (w 0x2cfa501c4931405 0x15fc4224b3f8986 0x2d362bb88449697 0x74a5a7c1e503a5)))))))) (q (q (q (q (q (q (q (w 0xba43114b518036 0x16ec4604b5385e2 0x2d5621185a49183 0x2d5e4328a931571) (w 0x74a5acc4ed10bd 0x2d6e00d861d0ca6 0x18ba5aec2071285 0x7c43194b5f838a)) (q (w 0x2d2e5a587d096c3 0x258a5b1cb4d10c1 0x2d9643085b509da 0x217a5b3c1330c31) (w 0x2dae2768b698ade 0x16725b6c5230be9 0x163c4318b6f8ab2 0x120437988cd081e))) (q (q (w 0xde449282570bee 0x1af442e818711d6 0x19ec4df87410cea 0x207c19c831b0cda) (w 0x5c0b84b718fda 0xc7c54d80f505b2 0x2d1431f86630cda 0xddc4a684930cf6)) (q (w 0x20d44338925121e 0xce43f687a710b6 0x2c825b9c81f030e 0x2dd62768b2183aa) (w 0x2dcc2e587a912c6 0x81c1018b650b76 0x192c2aa4b6590c2 0x8842c484c30aab)))) (q (q (q (w 0xde42dd86030c0a 0xb9c33d86fd16e2 0x23ac33682e505d6 0x2d9443282910636) (w 0x1fb43d3885b030e 0x2184101881f0672 0x201c5a6878110b2 0x167c12b837496cb)) (q (w 0x231438383c70d0a 0x16ec1cf82110c06 0x15442ac85b50e02 0x258c19c894309da) (w 0x2d7c51e4b7390ba 0x24945b9886316d6 0x1bca5afc81f0bfa 0x156c5a44b6b8dda))) (q (q (w 0x2dd413385cb0f52 0x2d7c4b1894309da 0x2a6c3634b5f90c2 0xc745ab801b0396) (w 0x19b438488df165e 0x17f43d388350cc6 0x2d5e43282910672 0xf0c1f7858914a1)) (q (w 0x275c3018221088e 0x1bf41ba85eb0bd2 0x2a4c5ab867b0dd6 0x216c41a8867124a) (w 0x219440f83390bfa 0x10a42d545898fda 0x2a6c27486a70853 0x73400d80f10a2a))))) (q (q (q (q (w 0x1c2416a8b2f063a 0x12fc33d86630cda 0xce40c3847906ee 0x20d442c85230522) (w 0x258c5a488650f4e 0x148c5b585f888f3 0xbb43a08b4910ba 0x14142c4847905ca)) (q (w 0x1fb4430881f12c6 0x2d345af878108f3 0x21622c4c80716ca 0xd8c2c44a93830e) (w 0xef422785c48b13 0x13940a2860507d6 0xfae26384e30c0e 0x2d2618f890702e5))) (q (q (w 0x1544430894312c5 0x28b619c8607145a 0x57c0b180ab07f1 0xa940e282bb057a) (w 0x28b425e8427096e 0x4b433e86ff0492 0x19b418e812f0ec2 0x95c54983790cf6)) (q (w 0x1624144881f0672 0x2d3423c40ab900e 0x19b418d80ab0406 0x95c54983790cf6) (w 0x207c19c85890512 0x167a055c781100e 0xe7c29288c5078e 0x13b409683c513b2)))) (q (q (q (w 0x20c430886313c2 0x21144b185770ae2 0xa2442e81970e3e 0x21621fcc807103e) (w 0xddc17782e707d6 0x18f435e867b0dfa 0x4bc18e86750cda 0x1fb441a83f90ec2)) (q (w 0x201c40f83390512 0x26a44df43f98b42 0x1fb43a0807305da 0x2d5e549881e945b) (w 0x4943ba8023020d 0xa7614e82bd0572 0x1ea400381d51511 0x2bf4523829d054a))) (q (q (w 0x218443184ed078a 0x21144b185770ae2 0xce451683f910ba 0x1e040558b57103e) (w 0x2ae40385890512 0xddc15b82ef07d5 0x18f435e867b0dfa 0x131c18e86750cda)) (q (w 0x20d40558761025e 0x168440f83390fda 0x1624144878116ae 0x2182055c859100e) (w 0x11e4101885916e2 0xa9c5a682bf0572 0x201c2c482890156 0x3d430c40ab8f02)))))) (q (q (q (q (q (w 0xade1018254853b 0xb4c18d8077039a 0x18fc331866d02e2 0xf41c642bd8cf6) (w 0x541de868885a7 0xfb4022844f017e 0x5b427184e50c0a 0x1bf40a3814502de)) (q (w 0x19b431e86270d7a 0x4bc263831d0cea 0xd8c0554015867e 0x2184578885e8157) (w 0x7c4431856d0ade 0x1ea205fc27103f2 0x2ab21f5c35706b2 0x14bc43143f98b9e))) (q (q (w 0x11e629385de889f 0x135a2c4c55716c5 0x2ab62b2861514fe 0x218442f855f16b9) (w 0x2ab4431856d0ade 0xfe43d44af190ba 0x24942dd898e87f3 0x2854307859910ce)) (q (w 0xfac13683f8931f 0x13b405743f9817e 0x249a5a6c85f03aa 0x16725abc60d14fe) (w 0x1bcc2ab89a107f6 0x250429185f709de 0xb9449288d30b8e 0x2fc1f544ef90ba)))) (q (q (q (w 0x19dc4334b5d90d2 0x2d7430985bb0b8e 0xdec33f88bd09aa 0x95c176886910b2) (w 0x18fc1954b5d8fda 0xcdc09783730cf6 0x1e0412b8b5d0ec2 0x29c2195c7ed05da)) (q (w 0xbb442c887d116a 0x250429b487d866e 0x15bc430885f09da 0x2fc1fc88630ada) (w 0xfe605588690496 0x183c2da853f16c5 0x147c554885e94e3 0x263c2f488630a3a))) (q (q (w 0x171c30585ad10ce 0x12dc25a8a710b76 0x15d4430451f825a 0x217c2b788630bbe) (w 0xada4c7c1d503ea 0x5bc18f82b780ee 0x147a538c66d0c7e 0x19fc45e8a7109aa)) (q (w 0x263c40f83770cf6 0x14ac5b4451f87d6 0x249427788d310c6 0x13be1f5851f05ca) (w 0x12d42d6851512c5 0x263c28e8a71025a 0x173c43387a90bd2 0x135430985bb0b8e))))) (q (q (q (q (w 0xddc33d867f117a 0x128c26b451f95e2 0x24942e385f70c26 0x2174277851f05ca) (w 0x278c42f44ef903e 0x218429885750b3e 0x21742b18557073e 0x21845a687e08a3f)) (q (w 0x147c431856d0ade 0x17342e787a9131e 0x173642e86130c2a 0x13bc1988af109aa) (w 0x21a43c0880707f2 0x29743d443f98156 0x2d040e944ef87d6 0x4cc00b861f0caa))) (q (q (w 0x198c53888e505b2 0x263c33d828f0c7e 0xfac4df8a2d03c6 0x201c3d388350662) (w 0x1cc05588690472 0xa3e3f6874105da 0x21622e6caf10b99 0x2ac43485cd051e)) (q (w 0x2ac3a0878116ba 0x21a440f83f909aa 0x26845b1428f8156 0x15bc5ac886087f3) (w 0xfe443145cf8ada 0x5121fcc5b50b9e 0x18d449880dd098a 0x3d414580490c32)))) (q (q (q (w 0x5bc18e831f01e2 0x18fc336863b13ea 0x124c248867b0cfa 0x219c492890f06ee) (w 0x20d41fc85bb0b8e 0xcdc3f687a710b6 0x2164084812f103e 0x201c05588690ec2)) (q (w 0x1a2206ec781051e 0x3d4022844b07da 0x51427284e301e2 0x1af44fa816f028e) (w 0x19f4341863f0c76 0x17da0a2c12f0cf6 0xddc17289250946 0x216449383b7028a))) (q (q (w 0x1e9c42e885b106a 0x207c19b87810fda 0x51442c428b897a 0xf0c3d3885b106a) (w 0xddc33f88bd0bd2 0x171c4338925121e 0x37425e828b0b76 0x1e0405588690fda)) (q (w 0x201c1478761066e 0x21f43a040dd903e 0x201c147876101ba 0x3763c0881f0fda) (w 0x16ec430853d0b4d 0xfac3d4861314c2 0x2d1c431826d04e2 0x19ec33687090636))))))) (q (q (q (q (q (w 0x2194148881f06f2 0x21a20a2c2570fda 0x2d6a145c3310c26 0x237c597850903d2) (w 0x216c43389250bd2 0x1fb443282910f4e 0xa3e40f8333066a 0x1ea42b688fb10c1)) (q (w 0x217c28a81f9128e 0xede27481cd0a16 0x4cc190804902dd 0x12607880f50356) (w 0xedc56d82db05d6 0x16ec2d3828f0baa 0x19b438488bd0516 0x19ec33f863f0cc6))) (q (q (w 0x1fb4432829110d2 0xa2e40f8333066a 0x169c1db804905b5 0x18fc331866d0e12) (w 0x1062024c8650522 0x218c2fc871f0902 0x216413881f904de 0x9b447d8b38876f)) (q (w 0xfb41db87a887db 0x16ec2ea80490d6e 0xb9449282eb0c26 0x8e43f6828b06f6) (w 0xcd4198825710d2 0x1e04024c81f0666 0x16620a2c869028a 0xa2e1f5860b0a5e)))) (q (q (q (w 0x23ec2408a430f51 0x163c430885f119a 0x72a1dbc56d0ade 0x14f430f86c51682) (w 0x108c0b885ab01ea 0x80c12a84b500ee 0xc6c09681310266 0x18fc336870914e2)) (q (w 0x219414887a7106a 0x17d41db844e87f3 0xddc1bc82e5124a 0x263c1fc867b0d6e) (w 0x1fb445c861307d6 0x27cc2d443eb903e 0xfe63368709063a 0x2ab43d4898f0a3d))) (q (q (w 0xedc431828b0c2a 0xde449285d50ba6 0xfe433d86b706ee 0x21a442e83eb0b76) (w 0x2194148881f0156 0xa2e42c88070fda 0x1b1c37581cb0c55 0xdec2c68a0b0bd2)) (q (w 0x1e9c42d8867124a 0xede2b7856d103e 0x218c2b6856f0395 0x263c30e851f0c9e) (w 0x17542e987a903c6 0x1c2445e85a7051e 0x216c33d867f0cc6 0x219414882390f4e))))) (q (q (w 0x207c19983350fda 0x1624431428f8b76 0x1fb44328291076e 0x16ec30a881f0666) (w 0x290a1dbc3310c26 0x218442f86d70de6 0x147c431856d0ade 0x17542e987a9131e)) (w 0x185459d828f076e 0x217414583310c26 0xa3e0558869100e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,564555065922452710034360025104),(10,20771215915279992755492794126762762269),(14,846849518089030855946956030024),(21,127008760782983),(27,1425454),(36,181105996905802598436333946996741024740344295646822431),(39,544755279439118145865691332752),(40,1094492920508293259),(45,133605092581515),(47,66498373085891165921099818),(49,37783211944482009621430304),(57,963870386016215063),(61,70124486732194071539032209),(63,1139547611097038878),(66,9664061455),(72,1582191371073917348503010435743750),(75,11678122127),(76,837768498281513018),(83,941344690694856838),(85,7896044233145682206806),(87,127008761258150),(95,8966081487461623865430),(98,103375628089503363965288518),(100,111838108835827811588161620),(108,134704335896755),(110,4929155430059472405827459687825440),(114,534854176828936409132123234440),(127,76473708765689468830515373),(133,29319845722928921511723030),(162,2698689653065839386527746126007154952590811168),(199,702614870398582801),(209,80273610948643),(213,29922832695026112912244742),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(219,14905419600110310195234),(220,92918531571846),(221,95117554827398),(222,99515601338502),(225,139104932995265),(229,194620672491619),(233,10847144907794660253702),(236,133606435250206),(237,972895730301067431),(240,819750800968704134),(247,1040450275608019079),(253,931039717331005828323848421448),(256,9335137998014275797193),(258,10994736874783114616842),(261,684613670324084766),(262,14564114486),(264,8892398125847945208020),(265,8707921672960638042284),(266,1053944579064430763),(273,29319845686869884500394006),(294,100067437764751),(307,9187577560622870315190),(314,120960843423898),(325,181105996905802599101049359418538682090257726954536991),(327,22107665637915356335577314382145835216095913705503),(330,819754099772031030),(331,626472924476876542457211945160),(332,963853889651286094),(333,1049465171511795922),(334,963137299869344482792256454666),(335,869298643206905886),(338,837769598330101906),(339,1089973376620331187),(340,1067447679351627914),(341,1089973376620322962),(342,1139543212648243401),(343,1139547610493149365),(344,1089992070465749194),(345,94909679945352030299062331),(346,212523165492200682788326650029407069528578917757329434),(347,792729752825061391),(350,436951805691962506513655571898978661556246),(359,9298244509318174605513),(361,8412710679451136041097),(366,1425438),(367,837771247530205330),(368,75264598474127207284015278),(369,129208119345182),(383,98967590600800),(385,1121521114201645228),(388,1035926881885814886),(401,9335174031210683580598),(403,12617969311018801094687),(404,9335137998015349522633),(405,330790021187876264519591125053867628429337),(407,9335174031210213744855),(417,11806479192865622130720),(440,12886081569),(442,11806479192865622130736),(449,8929251051358054056050),(454,125359158263965),(455,9298240006267967611082),(456,14794739153262386675778),(468,12027736546106405347334),(473,9187577560622870315189),(474,1035946125889290374),(482,132506923581645),(485,133606300901577),(498,128657626120396),(502,626464158694484920604176916566),(507,102265051004955),(514,10335526995),(524,12987016787981636993041),(531,133605428011155),(532,916177787546131376591931326482),(533,1522279351851835410),(536,118211795427475),(541,139104530301141),(543,1089992620221554834),(569,73752592532275843088703636),(570,1085497268139204777),(572,9335137998015349260457),(578,122408203798455938494070850),(582,72844901912760708811284618),(583,13872496542762007986201),(599,972895730636382358),(612,247617025508219547944967749660),(613,2150183021712667094620374800023562),(619,1139536064882999453),(620,9335115476166841434269),(623,11806479192865622065184),(629,16242262243),(631,626471110239475265143055818838),(632,16242229475),(633,1090000867430719627),(634,9298276039463033012434),(656,13282160193960348811304),(665,1080966175620202523),(666,74962293209726508034818248),(667,9150666051479267508390),(673,139104060145757),(678,129207784546474),(682,2271899778577775211286597128749090),(692,76171219020335037466517712),(693,1135039063399170220),(704,14905473672996545216558),(713,1094500068206264470),(714,8892357580805304320145),(738,297140974714950986839901093940),(742,5132051335081781444113906560901206),(744,1139544311152943261),(748,9335156008563756302517),(749,1135043461982863572),(750,9150688575525389566132),(751,1139543212648366256),(752,1135041812513841332),(753,1135043461982617780),(760,133605092892873),(772,1139543208688459806),(780,14351864145614343323654),(781,13651153631026661179442),(782,14315123789751604543522),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,3449143),(787,3514655),(788,3547451),(791,9298276039463032750258),(792,3481873),(793,8560329705972183711912),(795,3547417),(797,3416349),(798,3514653),(799,3383583),(802,1121530462063755417),(803,3547423),(804,14499591230488700059682),(805,14647165183078376472610),(806,14499591248083033849922),(807,3187043),(808,120956615057555),(809,3186983),(811,1139544862318362829),(813,3383599),(814,2271877479334687806636249575604240),(816,68915893012521213693763723),(817,3383607),(819,1292586425543950368),(821,3547447),(822,3383611),(823,3416379),(827,13872496542762679066649),(828,80273610948638),(834,3547457),(835,3187015),(836,2028448957264014187361744988487686),(837,1121523315238314134),(838,9187564044325960188108),(839,1121521666105204940),(840,14942313105852063088706),(841,15052993570294320398402),(842,1035908187906162790),(844,1089951383434608754),(845,3383631),(846,71032730754029767500349595),(847,3481935),(848,3187027),(850,1080944184179867760),(852,3383639),(854,3449175),(855,3514711),(857,1121523315976626377),(858,702641815480746012),(862,3514721),(863,76171477310752275358351477),(865,1053922586415644778),(868,120960373448861),(869,3579064710499651502097),(872,1040450275608289415),(873,1085496718383489169),(874,111838699131638170830815282),(875,1139539913106628796),(876,1026919683100868776),(877,11806208973589243494429),(878,1135043453391888414),(879,3416435),(880,3449203),(881,1044962122311344342),(883,1094502817858248858),(884,1085489020191482032),(886,132506923409578),(887,7121262966551994310710),(888,1121528814205984976),(889,1121521666105114777),(890,86446313061697219199238175),(892,1103510566331916492),(893,133605831188693),(895,3416445),(896,133605831123122),(900,3383667),(904,9298244509318241714380),(905,1121523865061171353),(934,1116976274834137143),(937,8296213655892576140887563882840074),(938,139103993348301),(947,1035930179346415643),(953,123617277192009961460531234),(954,65288783476248604570755208),(969,623997044361412295409798979800),(970,10551893412126692425745),(972,819735405792378934),(974,837749804301860922),(976,864771402066083904),(978,80273610948686),(980,963869287847886934),(982,80273610948704),(984,9187573055923462799573),(986,9298280542513911234761),(988,36573843362462369216593952),(990,596758433233301074223644999712),(992,11437373169657520111647),(994,1135006073687965820),(995,1581110),(996,125359158403281),(1002,1139539913106604205),(1003,12987070831177165439005),(1004,9187573052624927908041),(1005,53199119357155448965939336),(1006,12214255663),(1009,76171514204266814009647305),(1030,102265051635847),(1042,864790096045736000),(1088,1053941280395296874),(1093,124806650757288),(1095,68915413320611904489603206),(1111,1884273),(1112,1135041812513849533),(1113,16108011694),(1114,2629919),(1115,1445673074652561430),(1116,1139544860908757149),(1117,1292568830941724704),(1118,3449209),(1119,3088705),(1120,1445790178681356344),(1121,36574286156377732283760672),(1122,1094503917638443206),(1123,1026940026482163865),(1124,3088737),(1125,36574286124865180886564896),(1126,12986944725439260139551),(1127,2892063),(1128,36574286156372784414244886),(1129,1139547611231748280),(1130,1026940026280878283),(1131,8855139778499468304443),(1132,1040450275608043655),(1133,75263159357832243644145800),(1134,1094477525801844870),(1135,11437526296992653131814),(1136,1135043461982617785),(1137,118211527385238),(1138,10551974489564368805902),(1139,837771247731761298),(1140,2629947),(1141,309514328670813196232205615135),(1142,1139543212648366288),(1143,1044962122311065775),(1144,1121523864993988761),(1145,1139547611231568050),(1146,19647258394216945615552526),(1147,1139540462862180509),(1148,1121530463808848073),(1149,1139539913106366621),(1150,9335174030111171870889),(1151,2892097),(1152,1445708812874547232),(1153,309517654212968340240143351840),(1154,86322065752122),(1155,2580767),(1156,1134987379708313724),(1157,133605160050886),(1158,139104597409997),(1159,36574286084320138514333728),(1160,2629943),(1161,19647073926779507122053142),(1162,7084346957107501006992),(1163,2810167),(1164,16980418780),(1165,2810143),(1166,26599578080272879938953242),(1167,3088727),(1168,2547999),(1169,963870386218524806),(1170,9150548936445525671993),(1171,139103523545288),(1172,1117010367546597430),(1173,12654903332112488210463),(1174,75263602133733207933354120),(1175,1116998272918749241),(1176,14315123807345938333762),(1177,16980418748),(1178,1966110),(1179,12885827648),(1180,16107700288),(1181,1139547611231617208),(1182,118761685434515),(1183,136904835448911),(1184,1139547611231699122),(1185,1094504467595583658),(1186,1139547611231748312),(1188,1139543210634641553),(1189,1085494517078286505),(1190,37783211921949166198521888),(1191,121508719665298),(1192,119311374590104),(1193,1884190),(1194,1916958),(1195,1134992872366907451),(1196,133605830836371),(1197,12885426223),(1198,12886327360),(1199,19647110820264355939139598),(1200,5050916748228279694518374927654944),(1202,4612122915974116933661),(1203,132505111175335),(1204,74962293209726508034556072),(1205,52780920479773),(1206,132505715417264),(1207,16108044462),(1208,139104597278893),(1209,8966176093294126874824),(1210,15704899680),(1211,72846304000435343800713352),(1212,8892398125847609508040),(1213,11806208971939372072977),(1214,3039547),(1215,7084382987553988771984),(1216,1715907196183052320),(1217,1026938926702100680),(1218,3039543),(1219,65289669010057027776749704),(1220,1135037413930442924),(1221,9298280542513307254996),(1222,128107534688406),(1224,3121467),(1225,1445688469694529562),(1226,8670987639222433071242),(1227,1026935627563204762),(1228,129207784136843),(1229,1085497266260017296),(1230,11806461178466844147744),(1231,1139543212648317098),(1232,1139544862318485724),(1233,864757652734271518),(1234,13651108582383788974135),(1235,1139536064144818376),(1236,1445686270402904086),(1237,1103507267192979656),(1238,139102986403957),(1239,139104060407989),(1240,11585073225236054728730),(1241,58336906516558436010918024),(1242,1085497268072218825),(1243,1139539913509036205),(1244,9335174027361922941128),(1245,1135040155125456974),(1246,9150449786876590481433),(1247,11806208974138932191257),(1248,7084252354570109820987),(1249,118211594215559),(1250,1026942225639637192),(1251,1134986279256858705),(1252,1026940026280837319),(1253,1026931779137937562),(1254,139104060383445),(1255,931027628072796158036596424736),(1256,29319845722916825407553568),(1257,133605160050838),(1258,8412683683694915035271),(1259,14020088512500852293692),(1260,133605831123098),(1261,136905573990569),(1262,118211594494102),(1263,14094540954),(1264,309504657042854804172140847118),(1265,127007620407462),(1266,1099011915513651410),(1267,16926990841650492131688462),(1268,11806479192865420607517),(1269,1121528813870252208),(1270,29319698144468883111936022),(1271,29319698112917294823981078),(1272,29319698112917294823981070),(1274,10551803340134145040406),(1275,36574286124867380446691360),(1276,1035946675981140168),(1277,129207784259723),(1278,1292563883072307222),(1279,16926990841650492131721238),(1280,15906521293),(1281,12987052816778052313120),(1282,55616491349509745386070151),(1283,37782510927659966457446429),(1284,118761685926023),(1285,123616834470152191827386402),(1286,10551929453568162258958),(1287,10551929453568162258970),(1288,134156727894231),(1289,702640713217220636),(1290,1139547611231781084),(1291,1121523315976634537),(1292,1121523315976364201),(1293,16175112368),(1294,1044962122311319752),(1295,9335137998015148269772),(1296,1121530463808970968),(1297,1085495067505270953),(1298,9335174031210750705864),(1299,129207381934285),(1300,1121523863249158325),(1301,36574286156395326617550880),(1303,1085497268072095913),(1304,1044962120432017543),(1305,1121530461929537689),(1306,129206710657163),(1307,9187514494833447813320),(1308,11437373169657520209951),(1309,9335169527061703000269),(1310,9298240006267967209642),(1311,9039940542243771400392),(1312,1040449725516660871),(1313,1121523315305160857),(1314,115462748348618),(1315,73450914551760238665187532),(1316,309521584070535900715876286496),(1317,35560540662162895937369245264870891546),(1318,58337349238422802915295372),(1319,73450582312183234219262006),(1320,2271899778577775247328590166507564),(1321,2271889873848535090615370251567138),(1322,1139547609419415733),(1323,76473745668182069678473425),(1324,16926990841650492131713038),(1325,14765670427),(1327,9187564043226314358984),(1328,1139543212648267957),(1329,9335169527061367455956),(1330,72846340947973834312122568),(1331,1116991675178483832),(1332,1121523865061171369),(1333,1666456664415027250),(1334,9298280542513306992820),(1335,76171514204269013099806900),(1337,1117024664621359281),(1338,1085494518957547718),(1339,1085494518957662409),(1340,116009685147786),(1341,8966203116541158547657),(1342,132506990485703),(1343,132506990485680),(1344,15704965174),(1345,623996742166823858302160109778),(1346,1094503917571219669),(1347,1094504467595583690),(1348,1040455773099180166),(1349,1044962120432017577),(1350,1044962121573015718),(1351,29319698112935438443741216),(1352,819708462857895969),(1353,963817603619627039),(1354,9150404751430072582169),(1355,129207381500043),(1356,14020088505352482938909),(1357,123615100291544634567647238),(1358,11806479223652350337056),(1359,117269494144196338226946082),(1360,12483174458),(1361,122105197422654854925770786),(1362,15436529718),(1363,1139543210836074669),(1364,1044962122311000233),(1365,1044962120431968431),(1367,14020088509751536091179),(1368,16107618358),(1369,1139536064144801946),(1370,57128423418805974448898184),(1371,14765605011),(1372,13651113095330338922551),(1373,5050894460773731803735194545209366),(1374,114912589840528),(1375,8523422700980447428758),(1376,19647258443765338347929626),(1377,98416425255046),(1378,8966135548799832473746),(1379,133605831139506),(1380,133605831139509),(1381,8966135551548611543186),(1382,8523413684433464967302),(1383,11806208973588706598929),(1384,1040450824424702118),(1385,1026938926634582166),(1386,76472712515323478541836347),(1387,8523422700980582056135),(1388,8412526040113959207050),(1389,11437499272096421175334),(1390,1040450275608436886),(1391,96718677547955175890878481),(1392,1121528813870399654),(1393,26296202859679909463449614),(1394,786479),(1395,9298249016208954138736),(1396,98967590600734),(1397,9298244509318241452204),(1398,819684821075894287),(1399,1094503917571063974),(1401,8966153565944704819334),(1402,1139547611231781052),(1403,435806883542358030672054009992),(1404,9150404784419448447030),(1405,1139540463399272636),(1406,1085496717980590253),(1407,120959836332171),(1408,14295900304),(1409,1085497268139139241),(1410,133605830893749),(1411,1085494518957547689),(1412,1094503917571219657),(1413,65289410570967669760229521),(1414,65289410719586457463455889),(1415,133605160050823),(1416,869298093518282912),(1417,1121528814205984944),(1418,85222285762590),(1419,9335169527061367193780),(1420,385054),(1421,9335174030111037751517),(1422,914332989407846546),(1423,8412710711340798935190),(1424,1121523315976298665),(1425,75264524642109965081100456),(1426,1139544861445783740),(1427,136903225057464),(1428,1139544862318485692),(1429,120956614992011),(1430,127001244287006),(1431,11437499272096421175318),(1432,98967590600782),(1433,1425504),(1434,16711983320),(1435,1916975),(1438,117653516066849),(1439,122408351372412926619615298),(1441,11806461196059701379097),(1442,123315045737123898500644930),(1444,18136064199188363872485390),(1445,14362722390),(1447,10847144909444330348550),(1448,10847144907794660253719),(1449,123617129618052973334986786),(1450,1666447868389384290),(1451,9335137994166387581104),(1456,70126220951324129169359015),(1459,963137300016918435382201303046),(1462,1121530463808970936),(1463,1085496716772876464),(1466,9187573052624927580329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2555587,get4 s2555587 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2555587 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158c29786f30bf1 0x51414743b78626 0x3743c080ab100e 0x158c2c78862851f) (w 0x216424086f3119a 0xfae42e860f0bee 0x1e4430856d04d1 0x192c0d585490cbe)) (q (w 0x18541ad8217044e 0x6ae27487a710b6 0x21741db85650f51 0x282c36381ca84d3) (w 0x9a4431856d0ade 0x16ec2ea85a70356 0xb9c07880f507d6 0x5bc172892505d6))) (q (q (w 0x216c1bb837913ea 0x2ac43482390f4e 0x19ec33886e10d7a 0xc7433a86270cda) (w 0x4bc3f688650522 0x201c40f8761066e 0x3743c0828f0357 0xfb405f84ee84d3)) (q (w 0xc740978761028a 0x95c1bc867b0cda 0x2fe3c0881f10d2 0x173421383570549) (w 0x51614580ab10d2 0xb9449285c707d5 0x1af433d837706f2 0x4bc18e86750cda)))) (q (q (q (w 0x2fc0a287610356 0x207c0558869100e 0x2fe13482890f02 0x58c30b81970551) (w 0x3340e282bf02be 0xaac153800b01aa 0x65c11a82a8828b 0x354066815f02c6)) (q (w 0x16bc06c8ac50016 0x1d840a286130c2a 0x9a405f8331066e 0x207c0558869100e) (w 0xa4406e8864817f 0x3363f688070512 0x1cc12b89a906e5 0x1fb43a082ed0f02))) (q (q (w 0xbb415e89be81b3 0x3643a087ed00e6 0xcac02440d98f02 0xcdc3b087410f02) (w 0x21a2024c81f01b2 0xcdc3b083310b9a 0x2fc024881f01b2 0x12640380ab019a)) (q (w 0x16a42118a5b1495 0x2cbc33286df0b76 0x184c40387ed00e6 0x364198804910ca) (w 0x201c05f874105da 0x207c05588690fda 0xc72024c0cd0f02 0x2fe097867b0cda))))) (q (q (q (q (w 0x3c407a80450c31 0x187409789f502de 0x18f43138147043e 0xbac173831d0cea) (w 0x216c41a837906ee 0x12f440f87ed0f4e 0x13543b080bf025e 0x12440f8ad50f02)) (q (w 0x2ac4348807019a 0x11640f87811526 0x592024c5bb1341 0x171c30940ab88ba) (w 0x19ec33689b0817f 0x2d2c1b18044819b 0x25b4200839e808b 0x16ec55c40d98b3a))) (q (q (w 0x5160988b6681bb 0xc8a0a3c0f10539 0x278c4da416389da 0x72c2df85a68357) (w 0x187a10fc6c5036e 0x1672134c08b010e 0x1cc3c0428b8aae 0x36622c80d8851f)) (q (w 0xa765a583690089 0x16742cf85670d19 0xa9e20d8594854b 0x1b405c42a5854a) (w 0xb1416086108553 0xc8e1e289b8857b 0x167a195c41d1369 0x57a1b9c525083a)))) (q (q (q (w 0xf2428c43b781c2 0xfb619584d887d7 0xc1429484a30bf1 0x112e4bc859c87f3) (w 0x1dd2150c2a112b1 0x15dc429444f85f6 0x17fc2f544d9913a 0x2152277c6eb06ee)) (q (w 0x18e409a450b8106 0xe2423740038006 0x98c1bd4135870e 0x283a29ec2eb0a3f) (w 0x23d22b3c0f913fa 0x15842a545898102 0x16361a3875e8ac3 0x7664aa81d912a5))) (q (q (w 0x1656119822b1625 0xe8c243841313d9 0x162612e85888747 0x16be2bb856d10a1) (w 0x21321ecc3d90081 0x14622dac57f0afa 0xf5425345cd8a56 0xf562fb85f508b2)) (q (w 0x173e2bf857310a1 0x182e3a68a950e6d 0x185e3a689bd0e75 0x119c03980ef0e65) (w 0x1cfc2bb87468c57 0x18e60068ad88c6b 0x18f62ea830b0bed 0x192e13e82830db1)))))) (q (q (q (q (q (w 0xe0a32fc91b1419 0xbbc38a4383910e 0xf8c2a5468d8e5a 0x1cde14184788e3f) (w 0x15f42e78b31109a 0x1a4a2bec57f166e 0xde2260c4c50982 0x19bc33d831f0476)) (q (w 0x17e2262c6410c7e 0x24443e047418a46 0xaa613e82a88e9b 0x2f23b0c03b0165) (w 0x1dcc5a24781881e 0x2400780108f4f 0xafe15f86d88023 0x1ea645984ed12dd))) (q (q (w 0x41a11bc331046d 0x1bc0ae47e18052 0x133c071815c8fdb 0x216e070812090b3) (w 0x217609d81370f49 0x103c430c5270b3d 0x21f601d812090cf 0x227622c84610245)) (q (w 0x22ce3f582ef10a9 0x34004800f0d49 0x16641198aea924b 0xd74118815c928f) (w 0x256655e86f08463 0x12e24b1c3131115 0x5f43ad44b98846 0x263e112863892f3)))) (q (q (q (w 0x222a4d4c35301fd 0x1c2a4dec353069e 0x1c324f1c17d030a 0x27d20c7c9e3031e) (w 0x61438e49e382fa 0x27f60bc876293e7 0x28b60c381810e75 0x64e0c381930e65)) (q (w 0x292e0c0817d0e61 0x292c399818b0ea1 0x28be2ab8a2e8317 0x2152492c8851249) (w 0x2982525c73f092a 0xbf452a4a5d89aa 0x46392801094e3 0x1c963a784951159))) (q (q (w 0x1d3e3af84c710ad 0x2492549c57f0e7d 0x1d1254ac279050a 0x9e41c247458916) (w 0xd341c14aad8336 0x1b6636c89409573 0x84a4a0c1c51351 0xd4455649a98aae)) (q (w 0x19861a88660955b 0x223e0068009111d 0xe1256ac19b02bd 0x56a56cc1990cc2) (w 0x2bc60338aeb8276 0xe641ef838f0561 0x1d2424588629673 0x8601080a69677))))) (q (q (q (q (w 0x18aa053c4ff0dcd 0x9fc54a462b859a 0x25060e189408dcf 0x1f8a4b4ca1b12d1) (w 0x71407f47e3872e 0x294627c8a5081ff 0x16222aac4f90aa9 0x5f400a45898306)) (q (w 0xa960e382a4802b 0x3623f1c3cf0fc5 0x9f415240d99436 0x281e0c88a06854b) (w 0x18e254ac3c51671 0x28ec2ec42298452 0x2ce60e489270c26 0xe125a0c21d0635))) (q (q (w 0x12244044b47869a 0x15ec4284807900e 0x2262449c8af1126 0x211a457c8a10aea) (w 0x215a5a5c86f0af6 0x27f43c14b4d8af6 0x21a20c7c18f0e42 0x203a434c8790912)) (q (w 0x1d8a4fec8110aea 0x10dc2584b5982ee 0x2d76097831c96b7 0x2b741cf4b5f867e) (w 0x2d8e2bb884c95bb 0x21ca44ccb4d1131 0x2d3645288630912 0x1062403c807102d)))) (q (q (q (w 0x9fc1c24419830a 0x2d9e2b8884696cb 0x24f25b4c1af1479 0x64c3bd4b6b8202) (w 0x54c05b4a2d945a 0x15bc34a41538176 0x61c3c546958d4a 0x2dce20a881c96e3)) (q (w 0x12dc21184bd0215 0x65c090410b8976 0x11ec14e4b7781be 0x1dea5bcc4810912) (w 0xec006497992f2 0x27ee10789fa96f7 0x273a5bec19702b5 0x1b0435d8685117a))) (q (q (w 0x163c2c587b8939f 0x1d422c5c9cf09ce 0x163e4bc8191030e 0x1dfa3dcc1870cf1) (w 0x12d24bcc81d030e 0x61c3c349cf89aa 0x1ee43d04787904e 0x1dbe26a876e8f73)) (q (w 0x147a5bfc1870f1d 0x89c07f42f785ee 0x18a28fc9a9133e 0x15ec42740638b7a) (w 0x2d8c44849a98aea 0x15ec40248919352 0x16d401b480f901e 0xda5b1c3691353))))))) (q (q (q (q (q (q (w 0xcfc0314b8186d2 0xcfe160835a80c7 0x35606a80d70b71 0x12c25c1c45913f1) (w 0x14042cb4b8587c2 0x2e141f24b8789fe 0xeac0ed8518970b 0xf941f184b083b7)) (q (w 0x26064c086029713 0x25f64d8897d0b55 0xa3a520c0e71481 0x940f0428f8c56) (w 0x14641ed89670496 0xf92012c5250b3e 0x2da2315c3990866 0x242a5b4c1b30376))) (q (q (w 0x148c3714b8b95ae 0x2e3630b87e68dc7 0x226e2d785711135 0xb6016802908f9) (w 0x60e0c1817b0e15 0x211a385c0830e5d 0x61c414497992f2 0x65438e4b8f90e2)) (q (w 0x1e225c8c847103a 0x1a1426f4b8f971e 0x1cec0bb877a9727 0x5fc39841778eb6) (w 0x26fc07588b68e63 0x2e562e58a20916f 0x20a640e85771051 0x209a374c3fb0dd1)))) (q (q (q (w 0x213a413c81d0af6 0x16be2d7889b9136 0x16ca16fc0d105bd 0x1cc22d9c5f30a1e) (w 0xeb44ea473182f6 0x20844b58762972f 0x15dc438496b8b1e 0x9dc1b94b99908e)) (q (w 0x37c07d81229737 0x2e7e2ab8a7e973b 0x1ee25d0c2f50c39 0x235c41540938126) (w 0x1ccc0c4875091af 0x215a0bbc1770e62 0xa0c04c41898b1a 0x7542e6458d84fa))) (q (q (w 0xec40ee851a83ab 0x114e2298b828b9b 0x1c32398c11302b5 0x21ca0c6c751031a) (w 0x21da0c8c76b0322 0x2a443f7470d96fe 0x2bee2ab8afa9523 0x222c36c49339266)) (q (w 0x20744af877e8db3 0x60e0c1818c96ff 0x227a0c6c9bb10a9 0x22824ddc8550aee) (w 0x275a450c8570aee 0x9524c8c31d1322 0xb6412b8077039a 0x191c335837b02e2))))) (q (q (q (q (w 0x14bc5344b838d0a 0x704297830f14de 0x246414b430f8386 0x1cc1478776852f) (w 0xa3e48d846e80e7 0x21143f58ae30efd 0x29a604181709233 0x1782537c363006d)) (q (w 0x2e8e5108741058a 0xc525d2c06702b9 0x22d40b74ba7858a 0x2eae0978acf1753) (w 0x17e42fb852d1355 0xe7c2eb83829357 0x107e1f9841e975b 0x1e325d7c12f02dd))) (q (q (w 0x9dc3954bb1830e 0x111406386889767 0x11340608688818f 0x149c180807a888b) (w 0x10b423d407b83ae 0xc062e98a2083af 0x8be378822f13d5 0x9f4226c55b1625)) (q (w 0x434060816c8d13 0x26cc1c140c181d2 0x3a61a8834d029e 0x2cc556827f0705) (w 0x446088811301c2 0x4ac4d9c3070705 0x5943e4827904fe 0x221c08880b50166)))) (q (q (q (w 0x14642b78894976b 0xc1c46d812b14e6 0xa1413f88a30706 0x1db40a5806f00da) (w 0x26ce18689b28adf 0x2ed4036856f070a 0xbc011803101d2 0x33c09d86990052)) (q (w 0x1db4395874b105a 0xf3c13a84a481d3 0x3f405d812b0de6 0x1a62011c8870046) (w 0x56401184a58ca2 0x1bc033838502aa 0xaaa011c06d1366 0x176c16580d106be))) (q (q (w 0xd8456a845909aa 0x3841a688db0eea 0x8c13f80a90706 0x1db4036806f1366) (w 0xe0c13f87608047 0x4440ad8351069a 0x4aa011c76d0046 0x1a62088c15d0f92)) (q (w 0x444065894f1656 0x15be0148887017a 0x15bc02681590949 0xe141a683830076) (w 0x2932252c9b30052 0x29413f838301c2 0x1cc455640a5894a 0x8c052806d06a2)))))) (q (q (q (q (q (w 0x1d2c395876d01d2 0x1e340c0818502fa 0x8e5d8882d02ea 0x228c052c57110a5) (w 0x118408c80bd054e 0xd44556816102b6 0x3a6443827900da 0x2f41e788d5132d)) (q (w 0xe0c13f803b0252 0x26cc44380e301c2 0xec55c44a581d2 0x26cc252812102b6) (w 0x2d941c144a581d2 0x15be4d980e102aa 0xec0548b470705 0x26cc252856f0242))) (q (q (w 0x5f4395876d01d2 0x20b40ba878d030a 0x482074c0231762 0x53c0a583850152) (w 0x2542b987de8153 0x37c05980550d32 0x2f2252c8a30232 0xb4c2b7c1230f92)) (q (w 0x2f234cc88702ca 0x46407184a5054e 0x1b41a88aad0d32 0xe0a252c88704f2) (w 0x26cc1a6814d10fa 0x48416981648d33 0xe1413f838301c2 0x12944d980a90d32)))) (q (q (q (w 0x6140be872b0eda 0x2ec44168175110e 0x8e3c680e90046 0x8c3a581810f19) (w 0x2a60a880b48047 0x5ca056c0ad02c9 0xff42a540e9825a 0x8e011887482a3)) (q (w 0x46e0ae811b0179 0x2d5a169c6f5064d 0x4bc2b343838456 0xb0430944a58522) (w 0x1e3a34cc5d50bee 0x2484597407f80fe 0x1cc614888128deb 0x2e323b0c91b08d5))) (q (q (w 0xa4416d460b8c16 0x288414d85f290fb 0xc8e2ab832291b7 0x208247bc56511ed) (w 0x13aa490ca2d02fe 0x14bc4a28a1711fa 0x1af42a184e491fb 0x9b43e7897b0d06)) (q (w 0x103c38e88471722 0x8bc15285951626 0xc0440e8b310aca 0xb9451085d511fa) (w 0x241c18f45438e82 0x6f421a846492f7 0x2c0c2fd42c7858e 0x15d443849b38a5e))))) (q (q (q (q (w 0x17cc58d860e90e3 0x16d457e87ce8c1f 0x171c3074a179122 0x22442ab884b09e2) (w 0x14b42fd460f8a86 0x26cc5988323057a 0x177a15ec5571096 0x1754598852f04e2)) (q (w 0x1f3c3078a17057a 0xaf62a188910b6a 0x150e075817f1225 0x144a2fdc17f116d) (w 0x2072307ca1d078e 0x13b444947cf9166 0xd9c01b48b78b5e 0xd9c2bf87d09227))) (q (q (w 0x25401c80ba8fa3 0xd7c1b080449367 0x48a40fcb3d103e 0x2ec0a58a178052) (w 0x2f250ec039017a 0x2112526c06f0836 0x28a2022c0450fa2 0x143c2f947d18582)) (q (w 0x17cc5d385f8908b 0x24ec37983d49453 0x294e0f68a5294e7 0x165c12b851d1185) (w 0x1f2447e48c38b3a 0x7042ab8615162e 0x13ac278852711da 0x16c419684b4955b)))) (q (q (q (w 0x120c24386928b63 0x97c1318ba09573 0x2d22581c37906ee 0x2c7425a4b178662) (w 0x5ec36d4b1b8962 0x2cae0c38872963b 0x40608081030d49 0x40e40b82ef1001)) (q (w 0x1fec3c680231419 0x2d1e1f78554967b 0x19bc37f8aaf0635 0x6fc2b28968955f) (w 0x2d264838b5e92d3 0x245e2368917165d 0xd0a5b2ca1f0579 0x10aa5c6cb2f1222))) (q (q (w 0x10ae236846f0886 0x272a221c2a70895 0x4b426c876d07be 0x1d2c17685fb140e) (w 0x127c24d868f10ea 0x1fec3c68481110e 0xd8c416833906d2 0x11b2225c57f0fbe)) (q (w 0x1aa459e8a078816 0x1e343fd80f90c7e 0x10544f588a29723 0x95c43a84e7081e) (w 0x2e4433d86b709be 0x112c432857b112a 0x1f7c1b18369105a 0x105624080230afe)))))))) (q (q (q (q (q (q (q (w 0x112e30a82270a91 0x1d0243ac333036d 0xbbc3a588a90de6 0x2e4644382e505da) (w 0x14bc57e854d1759 0x1d042fc85f709e2 0xbbc45484150f6a 0xda43fd888705ca)) (q (w 0x10b456e4ba19156 0x2254569874b118e 0x4b407380eb10ca 0x5bc0b88b3d0af6) (w 0xd0c33d863f0dda 0x8c44388ab1742 0x1dc1b487fb0f1a 0x23044d04add84a6))) (q (q (w 0x2c4c26683771152 0x13c41cf83311722 0x152c28e83f315f6 0x2e7c2ef828b133e) (w 0x93c1298add0aae 0x1fec4298023110e 0x1e545d9424f86d2 0x2acc28e812d0bbe)) (q (w 0x26842dd84550bd2 0x1e340118887124e 0x19fc45e867b0c7e 0x27345c883011152) (w 0x13c41b487fb0732 0x298a129c557133e 0xe7c1f983f50de2 0x155c2a5888704a6)))) (q (q (q (w 0x2aaa129c99f09e2 0x155c53e8b9f0a4a 0xfcc5c8837a87eb 0x8c2ef88ed04ae) (w 0x22a412b899c9183 0x2304288852304aa 0x152c27883f504a6 0xda43fd8023133e)) (q (w 0x13c419142538aae 0x2e7c2ab88871626 0x16ec49389a08647 0xddc33f88bd0bd2) (w 0xcc419188a905de 0x2e7c2ef851d15f6 0x8c44382530492 0x93c1b487fb10a6))) (q (q (w 0xe8407c846e84a7 0x108c4c1851b10ca 0x272c25a854507be 0x4bc44a876d071a) (w 0x1aa418f857b025a 0x214c3c688870cda 0x8845a343238406 0x17dc2dd86030c0a)) (q (w 0xb9c17788a9082a 0x137c1a182e503d6 0x8c3dd867b0dfa 0x94419143f58672) (w 0x260a191c3690ff6 0x4b44328ad30dda 0x29a43ca8b3d01ce 0x1e3401188870106))))) (q (q (q (q (w 0x1d2c46381d6882b 0xb6443280e701d6 0x9541cc81cd0f82 0x105439582770886) (w 0x1e3444383231742 0xce412783690ff6 0x198c31f82531156 0x231c01241d790a6)) (q (w 0x2194471874b0756 0x29a459e80e701d6 0xe4c5cd872b0106 0x18fc2bd889503ae) (w 0x1fec12988ab07ea 0x1e34011888706d2 0x8e29c88531146 0x8c012c57f006d))) (q (q (w 0x205405284d910a6 0x2961b180248047 0x8e011882d10a6 0x1d20ebcba906f1) (w 0x39c0b6424f809a 0x33c32842538c8e 0xfd60cb8b0a8647 0x105614581f911d9)) (q (w 0x257a221c393172d 0x2962237c2ed01d6 0x271226cc2ed02fe 0x1cae090812507ae) (w 0x2b2054c1490151 0x27242fc40ad8162 0x49a058c5f50ba6 0x67405e414981c6)))) (q (q (q (w 0x3e41478a0c8e97 0x3663e480d8851f 0x28b43a189210f05 0x5461f981508edb) (w 0x107a3c6cb3b10e5 0x128418a43d187a2 0xa942e487b116da 0x2db218ac1bf038a)) (q (w 0x129a17ec2fd0b96 0x2db43a0845b12da 0x122c077846c883f 0x129e22f84da8943) (w 0x1cea3cacb4913e9 0x19ec1bb882f091e 0x123e321863f117a 0x2c923ddc4d11475))) (q (q (w 0x138a3fdc3950ba6 0x10b455948158912 0x14bc2cf482d872a 0x8a6280822890cb) (w 0xe12443c9cf12d5 0x1c6244ac27f061a 0x60c3ad877b02f2 0xaf60e182bc8307)) (q (w 0x2252451c1091241 0xa0c03d419d833a 0x1fee1ce87fa80f7 0x362237c17f08dd) (w 0xe7441640d99436 0x15a65c38568873b 0x2a5229acb870a69 0xe54229482d8eaa)))))) (q (q (q (q (q (w 0x132e0d384ca88a7 0x294a44ac17b1755 0x65c50e48a989ee 0x24860e18b649183) (w 0x31a163c2c9058d 0x13f455640c78712 0x110e1cb84428593 0x206040825d03ad)) (q (w 0x220ebc49f161d 0x262227ec30d060e 0xc5658989eb062a 0x1dda4b6c48913ed) (w 0x16b423b49899346 0x1c2e3858790933b 0x131c25b89050eb1 0xb7c2db4905897a))) (q (q (w 0x16ce2e485b285bf 0x268e0c58b590e85 0x20ba118c23102bd 0x40c3f2470d8e1a) (w 0x20ac17788a48207 0x15c445249c58ff2 0x116e22d85e29393 0x8ce05f82331429)) (q (w 0x2dda2f1c2ef0685 0x231c5ce49cd81f6 0x36e07d80da942b 0x255c3ac83471031) (w 0x21542bd88968eb3 0x12dc21f84ba92af 0x12ee19c8902887f 0x8a62a382290a9d)))) (q (q (q (w 0xc8419c82911155 0x1f24532454f863e 0x2dcc41548ab88b2 0x1461f180509207) (w 0x219250ec49f08f5 0x172c1d9486584e2 0x33c0d985b88767 0xf8c23d84b51586)) (q (w 0x28ee5ad84371412 0x2d12529c3b30451 0x296627184e70826 0xc6c02582190995) (w 0xef415a4a65863a 0xef61b1876c856b 0x1e0a264c3ef0991 0xe43ed4a958316))) (q (q (w 0x1e4a556c0951557 0x48a561c5231156 0x2ea161c1290586 0x171c4ed424f849e) (w 0x1d7c19b881c93b7 0x2b762bb888095a7 0x2332585c27108f1 0x190c356846d080e)) (q (w 0x138a466c63f0d6e 0xde41bb84e5056a 0x18fc31d867b0d6e 0x2bca15ac3370c82) (w 0x16843da463b800e 0x112e2af844a8f6b 0xff658983fd13d5 0x1e0c41088951011))))) (q (q (q (q (w 0xb0436c47638ec6 0x2fc49d89db166a 0xb0627680d4817f 0x1b6619b89931639) (w 0x200249dc7bb143d 0x11c001499386ce 0x30416c8b2f002e 0x18dc33588e502da)) (q (w 0x1f5c2f586f70c8e 0x103c47688310b7a 0x12543cf881b09ce 0x264a023c0eb1146) (w 0x306075866b165e 0x17b428e80471205 0x30436086f709ce 0x182c3f3882f092a))) (q (q (w 0x240a023c73b1146 0x16f428e883111da 0x125437b86770bda 0xf0422240c1881e) (w 0x43416c8017010e 0x19ac472816d021e 0xfa406086470c6e 0x206c41184e709c6)) (q (w 0x3ac45184950f3e 0x239412282d8810f 0x21c36086470cd6 0x1cec0758047006e) (w 0x11e30587e7105e 0x21e07d80fd0f41 0x3061458415050d 0x2c8a05fc233017d)))) (q (q (q (w 0x4365708b1303e2 0xf62087c5c714e5 0x2c241cf43c183fe 0x2af452243d9950a) (w 0x10562f884370842 0x1e2a222c4510245 0x95c11b44959656 0x216a11bc37b06ee)) (q (w 0x115c22242fb85f6 0x18de2b8875e888b 0x14da33bc57f0ebd 0x13ba0fec51503fa) (w 0x13be35886a90d0a 0xe7c1e3899d14ed 0x25141cf87d90e22 0xff434787b11442))) (q (q (w 0x2b8229bc5231436 0x14523ebc88f1116 0xb7c2fb47d996c2 0xb7e21785c908f6) (w 0x216e2978a230bf1 0xe5424b842f13f1 0x21164228476885f 0x228e1a68351001d)) (q (w 0x1a3c1cf85b308ed 0x1d163a2886e8b67 0x5c40b6807d0289 0x8e1b3802280fb) (w 0x46a429c57f10a5 0x214c3ef411b832e 0x30455380fe8fbf 0x8e01187de8183))))))) (q (q (q (q (q (q (w 0x2eba3efc2f305b1 0x2682429cb5f120e 0x2e7c57d490396ae 0x8bc291860e9327) (w 0x276e203891c933b 0x1f2e1b083690f95 0x288e39f85710e91 0x8c2dd84370565)) (q (w 0x132e265831e8567 0x291627683c5148d 0xe7a539caef0045 0x1d0a16fc68f05be) (w 0x2a4c39a41938326 0x2b1c011473586c6 0x28ee1ec8a3a8e87 0x1cd60c987350e75))) (q (q (w 0x1cb2542caed0e29 0x15fc419450b8a16 0xafe28182be9527 0x112281c5b90045) (w 0x17bc48645b981f2 0x23cc01145ef8aba 0xfae29483ea91e7 0x1f5a31dc63b0045)) (q (w 0x2832486c22f172a 0x1adc32386a9140e 0xda503c0f90d82 0x64c39d486590ca) (w 0xa441738a648327 0x10244f6473b83d6 0x27b646681710816 0x29a2076c0ed0916)))) (q (q (q (w 0x8a333c4170cce 0x13b41d949439286 0x82e105878e8767 0x8a21bc4370045) (w 0x16dc01145cb8b96 0x13b627680228b6f 0x8a2edc5a10bb5 0x168427548dd91ba)) (q (w 0x16b62d6802289d7 0x8a2e3c5c70045 0x10f401144338866 0xaae2d082aa887b) (w 0x8a2e4c5c90045 0x168427942a38546 0x13c62d084f089e7 0x8a4c5c5a11315))) (q (q (w 0x13d401149d993b2 0x2996541802289eb 0x8a531c5a114c5 0x29ec01147b18f62) (w 0x2316462802294f7 0x8a37dc6fb0045 0x10ec01147018e02 0x1e4e2d087928877)) (q (w 0x8a170c2e10045 0x242c0114a83950e 0xcbe19780229217 0x1f8a158c5a10561) (w 0x109c01147e38b42 0x2a1e5658022884f 0x8a563cac90045 0x1684458426784ce))))) (q (q (q (q (w 0x293e52780229163 0x1772523ca470045 0x2c1401145dd8b42 0x18be31780229593) (w 0x8a4b9c9730045 0x28440114acb961e 0x3fe2d080fe9423 0x1afa573c5a115cd)) (q (w 0x2bd401146bf8b42 0x234e469802295db 0x8a562cac50045 0x2894011405b80b6) (w 0x29e0538022944b 0x8a2f8c5f10045 0xf2c01145938b26 0x58e0b180228797))) (q (q (w 0x8a577cb750045 0x1ea401141d983b2 0x27964f280228f53 0x2502579c5a11671) (w 0x168441649418b42 0xa861508022905b 0x1eea28fc5a10a3d 0x35401147bb8b42)) (q (w 0x18ae315802281ab 0x8a57acb5b0045 0x2e2c0114afb972a 0x6362d0818c960b) (w 0x2e8a187c5a1061d 0x25140114b098b42 0xa5e14b8022928b 0x8a2f0c5a10bc1)))) (q (q (q (w 0x168416445b18b62 0xbf617e80228593 0x29b218ac3150045 0x75c0114a6d8b42) (w 0x10fe2d0843e83af 0x8a119c2330045 0x16842a745d18ba2 0x14602880228a9f)) (q (w 0x8a529ca530045 0x1684561410f821e 0xb0616080229587 0x8a1ecc3d90045) (w 0x168406045b38b66 0x2fe05f80228183 0x8a4e9c9d30045 0x14dc0114415882a))) (q (q (w 0x10be21780228a6f 0x8a2d0c5a11275 0xb7c011493b948a 0x28ee51d802285bf) (w 0x8a486c90d0045 0xecc01148b7916e 0xece34687188047 0x181a346c8d71025)) (q (w 0x9ac00647198aa2 0x15dc408426b84de 0x198c597426f900a 0x158c2ec4a458cf6) (w 0x7260e486150c26 0x204a2ecc579006d 0x5f43c44aa19542 0xf7c1584b0f8ed2)))))) (q (q (q (q (q (w 0x13441584b2b8732 0xac259ac39907be 0x180a59cc4b108a2 0x13262de89d70992) (w 0x188a3e3c7c70fcd 0x1f1a311c6030442 0x8ac1ae47c79522 0x2a462b887f886bb)) (q (w 0x2bb259ec6ff0c05 0x165a119c2330706 0xeca1c1c3cb0be2 0x25b451587cf082e) (w 0x24bc46143b38912 0x165c28e83b31042 0x21521d9c9b512ae 0x68407243cb8afe))) (q (q (w 0x2b940c1896d0c2e 0xecc3e483d30796 0x18442dd8383008a 0x8ac18b8183006e) (w 0x29fc13e827b04da 0x10ec0df81c5059a 0x249c26a84bd0aca 0x8ac4b440e5838e)) (q (w 0x159407286150343 0x26ec2448a2a8707 0x60c57a80451732 0x103c1538abd0a3a) (w 0x250c53f8aa70b32 0x8ac11385bb0706 0x185447b897106a6 0x10ec0e382cd01ca)))) (q (q (q (w 0x15940e382330aca 0xdc2bf82bc81cb 0x29fc2cb826d0f92 0x15940e389270a5a) (w 0x8ce09684b88307 0x89c278899f1121 0x3942b286150b2a 0x68407f41838306)) (q (w 0x298a0d0c0e50306 0x71c49389710df2 0x8ac2b28a7f0f76 0xaf6072818301fe) (w 0x2834093860b091d 0x844068923008a 0x2acc23b860900ee 0x71418b896b04aa))) (q (q (w 0xcc44a081bf059a 0x168455383590696 0x89c2a485110a1e 0x115423185bb0b32) (w 0x240c53f87bb073e 0x71c15e81a10aca 0x3940c180ff0456 0x3fc1a5836a8043)) (q (w 0x250416680210306 0x29f453a402181ca 0x1f0456d8778824f 0x68628e85ec8307) (w 0x7162f488bf06ed 0x71e3e78855103a 0x181a0e2c2ef0389 0x1934324833d0aa6))))) (q (q (q (q (w 0xeec00f83a90d2e 0x2d4416a41e983d2 0x5f43b2422785ae 0x1d2a15ec86d0f0a) (w 0xa14153839f007a 0x1d418bc4cd05ab 0xa144a4434b8016 0xaf41a589a286a7)) (q (w 0x1f1c010818f06a6 0xd2e26a896b06c2 0xd2c3c183170315 0x8415e835300ea) (w 0x25ac0c783610f8e 0x4aa18bc00b09aa 0x321a5c4fd0072 0x2dea1c1c307061a))) (q (q (w 0xe0c1c2812b069e 0x1164230834b0cf2 0xb5401e824e8753 0x62c1d482a7073e) (w 0xa1415e83170f06 0x840ba818f06a6 0x62e4b583610f8e 0x166400681ff0255)) (q (w 0x18344a7834f01b2 0x1ad2127c383070a 0x2bda1a7c7ad02fa 0xe416a889d0052) (w 0x268c1278075069e 0xd4c3e380210316 0x63c15e8361050a 0x135418b817512d6)))) (q (q (q (w 0x62e58881e080eb 0x63e0028ad71599 0x2b420c5c3610315 0x13544d1424f8792) (w 0xaf426a8a94857b 0xd8c2b987d2857b 0x29ba16ac17d10e6 0xb543b583178ae6)) (q (w 0xb5418b878a85ab 0x5c216ac07512d6 0x80455843178ec2 0xd3e3f98927086e) (w 0x1d0c06a80d10b25 0x15d43fa40d5950e 0x16c450843538fee 0xea63f980d50e86))) (q (q (w 0x2c143cc8a3506a5 0x10dc4ef868f1596 0x1fcc06a87430546 0x2dc377819e8767) (w 0x11fc0138a85016a 0x5b40b780e700ee 0x1adc31f87770f8e 0x2b2c0eb848109c6)) (q (w 0x136c52783fb0806 0xecc096813d0282 0x2b1c21b87c709ea 0x1bec25e87f301aa) (w 0x1b041298b1e816f 0x1fbc05b84e309a2 0x293c3bb8acb0902 0x35421b87c70282))))))))) (q (q (q (q (q (q (q (q (w 0xd4a05bc4bd0fe6 0x270c0188517069e 0x13d43f98593014e 0x29e21b86fb0766) (w 0xd9c51a818f06a5 0x10dc4ef80a70f32 0x1fcc06a87430546 0x4b405b40a78df6)) (q (w 0x1fd2053c3a9014e 0x13b455240b78af6 0x15dc3fb40a7814e 0xa52053c7eb014e) (w 0x2b844ce874103e6 0x246c0b7413d95f6 0x18843508089018a 0x3dc34989311536))) (q (q (w 0xca43ff40c581e6 0x31422084bf073e 0x280c27383e9081e 0x1fa43cb87f1102a) (w 0x29c02287f30f8e 0xe7a062c4ed078a 0xf142ab843b024e 0xe544b9412789da)) (q (w 0x49c2f384f50a3a 0x11a421189e50b76 0x1adc35d86a9117a 0x4f43fe8929018a) (w 0x1143f984ed1276 0x15c43fc80b7014e 0xab447c40c58fca 0x4f62ab8a250b8e)))) (q (q (q (w 0x2b32062c0c50fdd 0x2b1415f800715fa 0xe7c219870113ca 0x7d454883c50a4a) (w 0x1fd42768a73118a 0x1fcc06283a1074e 0x7ea062c0a7008a 0x1fc459f8af90d9a)) (q (w 0xff20a0c7fd0fd2 0x15c4409418f84ee 0x203c4028741033f 0xb6414882e50206) (w 0x15c414c41f585b6 0x2e6424489ba83f7 0xa8e14c884684a7 0x1d0451082c50fad))) (q (q (w 0x2cc2156c27104da 0xafe2d7827115ba 0x1ed2194c2ef06ed 0x20c21a7ca5f0dc6) (w 0x20521d3c7591382 0x212a1d4c32911fe 0x212a1d9c8850ae2 0x9dc21043bb8afe)) (q (w 0xeee1dd80368797 0xe5c2cb83cb1435 0xeec28084ff0736 0xbbc244858a872f) (w 0xe5e1cb83b28737 0x1dc07380e91629 0xece3dc87ac81d3 0xeee235891f0bd9))))) (q (q (q (q (w 0x5721e5c87110dd 0x2e92029c05300ba 0x21a4456405d832e 0xe9c3ac880082bb) (w 0xf4e495846a874f 0x14e0ba805312d5 0xb2a201c3970cc1 0x242c15584d50bb6)) (q (w 0xb2e2e780368557 0x2a5c1f0821500c1 0x8561b182ca80c3 0xfe01f803b0841) (w 0xfc0958157152d 0x251c2cf8559118e 0xa041c2835508ea 0xfe1cb8199061a))) (q (q (w 0xe7c4fc84570255 0x1820abc397118e 0x293404b86e90276 0x14c40ff815700d6) (w 0xa041af803f0a4e 0xd8c0cc81bf061a 0x231c0358aea807f 0x38400283c10eea)) (q (w 0x1ac0b24061872e 0x1043ba88c71156 0x1061cb80e1000a 0x13c09583cd0555) (w 0x1041c98395093a 0x34070806111e2 0x2b641af828504f6 0xe5c201819906c2)))) (q (q (q (w 0xe0c0348aea801b 0xfc201800d0226 0x41c0828199042a 0x161cb8361000a) (w 0x1407e80250f49 0x8d44cd400d86c6 0x156c59b403f80e2 0xfc0b286e91336)) (q (w 0xa427e83510fb6 0xd8c01b800d020e 0x454089819906c2 0x572006c37f072e) (w 0xa62f485ed0b7a 0x235201fc397073d 0xe5c4634041872e 0x1861cb8926809f))) (q (q (w 0x260a034c39713a9 0xe5c532406b872e 0x3e1cb800e80e3 0x1e4a004c3970011) (w 0xe5c4dc4097872e 0x41e1cb868e820b 0xcba08ac397143d 0xe5c3e44157872e)) (q (w 0x6fe1cb838c82bb 0x1bca0ffc39714ad 0xe5c26b4235872e 0xa061cb899684f7) (w 0x2aca155c397134d 0xe5c55f432f872e 0xe0e1cb8a4686ff 0x164a1c6c397163d)))))) (q (q (q (q (q (w 0xe5c1f6439f872e 0xf361cb86388783 0x192a1f6c3971395 0xe5c5824441872e) (w 0xa9e1cb82a688af 0x15ba230c3971649 0xe5c0884469872e 0x11d61cb89aa8223)) (q (w 0x1caa23fc397131d 0xe5c490448f872e 0x13361cb888e8973 0x13f2058c3970161) (w 0xe5c45544d7872e 0x43e1cb810e89fb 0xf6227fc3971585 0xe5c4c943d9872e))) (q (q (w 0x145e1cb85b28a03 0x228a298c3970fad 0xe5c4814549872e 0x15be1cb85a08aa7) (w 0xb7a2c9c3971475 0xe5c48642df872e 0x16861cb893a8b2f 0x2852135c39704d5)) (q (w 0xe5c1a545b1872e 0x3561cb80d48697 0x4f2093c397024d 0xe5c156413d872e) (w 0xe5e1fd8568855b 0x27d2077c0ef0fbd 0x5ec07c8b1d116a 0xfee2bb883282f7)))) (q (q (q (w 0x15a60df813702bd 0x191c4fa83671005 0x16ce07c81350d62 0xcdc12f82e70995) (w 0x206c567853d163a 0x18fc1b1866f0cf6 0x200c0978baf0c82 0x20e4041817906ce)) (q (w 0x2792000c2390002 0x71421685bb0b7a 0x210428e82111086 0x27ac2cf859d0516) (w 0x88a0bcc3fb107a 0x11ec58d80e7097a 0xa9c24c842d0862 0x17ec39e8179081e))) (q (q (w 0x5f41b1881b066e 0xd9c401812f04ee 0x438d88370eba 0x16cc41a83fb0eba) (w 0x641b875d02fa 0x5e61b384ed01a9 0x137a111c3631035 0x206c19c83430e76)) (q (w 0x1b94342862906c6 0xe2c0bc82910b56 0x8e416683891072 0xfec41e83671006) (w 0x54412784208997 0x9dc124824b055a 0x14f62ab8b130de2 0xca412b83310a01))))) (q (q (q (q (w 0x7122d9c2ef06f6 0x1474198827b0092 0x155c2cc8501173e 0x9244d289428093) (w 0x16cc33d87090092 0xd8c40d853d1082 0x200c26588430aae 0x20f41c4838b06ce)) (q (w 0x88a000c00107f6 0xe2c4d24223830e 0x21021c5c8030712 0x206c15385e313d6) (w 0x49c1b189d91086 0xd9c401838b09da 0x1c6c5078277025a 0x20c34286470dbe))) (q (q (w 0x4d414786b10d56 0x88c000883501f2 0x20f41c48387106e 0x1f32000c83307f6) (w 0x600081359526 0x284401f845f0b25 0x88e2768a7b078a 0x20ea000c0010ef9)) (q (w 0x641980010af6 0x20fa147c4d505a9 0x641980010ae2 0x138216ac5a105c1) (w 0xcdc5ae42e1897a 0x1fa41b48134870f 0x1ac25a40018002 0x6fc1c4c3df026b)))) (q (q (q (w 0xa9c2ce438b87da 0x5b445a837687f7 0x14f645d816e8997 0x17b42f585bf1151) (w 0x16fe2eb803e8b27 0x29e403585250a31 0x176e50483b103de 0x50e25b8ab70285)) (q (w 0xe322f8c443007d 0x25ec0b6460980d6 0x16d443288928c17 0x185e276862e8c1b) (w 0x22c41ca842d147d 0x18e63a2885e8c5f 0x262a324c48909cd 0x18a325c9eb1602))) (q (q (w 0x101c2504063898e 0x24d2250c6430d5a 0x24f2263c4e7140e 0x2a32326c0fb093e) (w 0x5f44394661931a 0x17ea347c76b0f16 0x1e2c1b1882b0d1a 0x218c50e89c48d2f)) (q (w 0x189c33d8a0f163a 0x6441c386750cda 0x1a5c3a483631056 0x1e2c06b80cf025a) (w 0x204c14881370ed6 0x16ba09fc7f9027e 0x4fa355c8930582 0x4fe35582cb06d2))))))) (q (q (q (q (q (q (w 0x27da24ac4951055 0x229443982f30302 0x1aae25e84810936 0x1ad63c5818110e5) (w 0xfc35584571125 0x1d242db85bb08be 0xe7c07d80d10f16 0x10f409f84b513be)) (q (w 0x1e2c50388508dd3 0x12d425e8b3b09c6 0x1ba4431843d027e 0x102442846ef8ff2) (w 0x17da379c78b141a 0x20ac188810f094e 0x1edc3b58533056a 0x21cc40984bd1106))) (q (q (w 0x20aa087c001046a 0xad617283110686 0x65c453803d0256 0x43c4e781bf01be) (w 0x204c25a863f0cf6 0x10f409f89df046a 0x4ac34282b4821f 0x65c36088a7007a)) (q (w 0x13944e781bf01be 0x43c50786f30a66 0x1e2c11a8813097a 0x12d4374886310e6) (w 0x43e21e813f13be 0x1ca415ac66710a1 0x1bbc3c580f9021e 0x4fc25a84bd10e6)))) (q (q (q (w 0x1fe43748863087a 0x129e2dd8604821f 0x1ca4415803d1259 0x8d406f8185030e) (w 0x1ad40df874910e6 0x43c0ba878b0d1e 0x10f409f84b513be 0x34447085b6821f)) (q (w 0x37c0cd83f50256 0x1b423446ef807a 0xc3408b86e7124a 0x16da08bc19b060e) (w 0x9cc3d4445b88b6 0x116c1a6838509ea 0x1bbc08b848f01a2 0x3460cd80df007a))) (q (q (w 0x11b42f6850d03d1 0x1aa437f88bd01de 0x281c2e085c30cd6 0x1b0435b86b90d76) (w 0x1ad4179881512da 0x3e425e88830f6e 0xad2077c0010f16 0x1d240688729030a)) (q (w 0x133c0df88a701de 0x12d425e89df139e 0x2294409843d027e 0x21cc431878b01f2) (w 0x2052068c6e9169a 0x1dac34789f5119e 0x12d425e887301a2 0x2294409843d027e))))) (q (q (q (q (w 0x1ba4431878b01f2 0xce44e788a681a3 0x20ac0c383a90d1a 0x12f43c5887301a2) (w 0x204c21e813f096a 0x34645286e910c6 0x342077c8b70541 0x34607787f9021e)) (q (w 0x237428183670f51 0x2c21e80d1000e 0x3be367852081a3 0x61c43180ed0e91) (w 0xda416540ed90e6 0x1dac3478794821f 0x173c48941178f16 0x7a657388a48337))) (q (q (w 0xbb4075817f1719 0xad607d838c82ff 0x131c250840911c9 0x60441583610ff2) (w 0x21443a480ed0f1a 0x3b643988630f16 0x12d45958435007d 0x23ec49242cb837e)) (q (w 0x262c2f982c509aa 0xb2c1ca85290bf2 0x224c2d780d1027e 0x278c4838386871b) (w 0x224c521838c886b 0xd8c41584350ed6 0xa444398481169a 0x3e4068819b1026)))) (q (q (q (w 0xe362e7803710c6 0x61c0b88409098d 0x11b221ac0f9119a 0x116e20384090cbe) (w 0xe3421a83631055 0x21cc431878b10a2 0xe362e7803701da 0x108c20382e10969)) (q (w 0x1fe2170c46b08da 0x1a5a1c6c38d021e 0x7a435544358a66 0x6fc1d584770936) (w 0x1d243fc8435139e 0x277c1bf82b50202 0x224c2e78037096a 0x4fc005838d0872))) (q (q (w 0x3463c5819b01a2 0x2832080ca450db5 0x11ea09fc329116a 0x4242419b81f6) (w 0xad6000861e83d3 0x1d4a1c6c0010c41 0x41c844358002 0x11a600086908723)) (q (w 0x1a4a242c0011261 0x430c448f8002 0x131e00085c48943 0x294227ac0011535) (w 0x459f45038002 0x17160008b448b87 0x9a200ac0010029 0x40a342698002)))))) (q (q (q (q (q (w 0x5160008144828f 0xa260c0010981 0x455c40038002 0x24600080908c33) (w 0x1f230fc00114b1 0x43d3407d8002 0x600084c88c43 0x20aa229c45309b5)) (q (w 0x2c00244c996e2 0x197e0c28666800b 0xb6a333c3050e81 0x2241c642938526) (w 0x1a4621b84b48d1f 0x106e20d828516dd 0x21e40c380a51061 0x28c2349c8570f22))) (q (q (w 0x4ec1f646978762 0x17ac2d182d68d57 0x65454745a385de 0x192a0cac09d138e) (w 0xfda325c523055a 0x203c56087670af6 0x12c18e46b5904e 0x3341bc404b8636)) (q (w 0x1a342998191019b 0x138a0c8c8131056 0x1aa435e846b080a 0xef218ec67b0d06) (w 0x4260c082dd0212 0x27cc16ec36305b9 0xef61b180370afe 0x13b4562468d86e2)))) (q (q (q (w 0x24e04a80928d73 0x14442cc853f0d55 0x2e420e820f04aa 0x24c0ba858f00ce) (w 0x1a342bf803704ee 0x27ec4bc85710992 0x1ee44bc857f006e 0x5a419087788a23)) (q (w 0x60c206846d05a2 0x19ac314869b0d52 0xf7409686f70dd6 0xb9456484b50bda) (w 0x111424480090a8e 0x149c2c88121113a 0xe84018870d0a3a 0x146c5708515103e))) (q (q (w 0x2ab401c83670b9a 0x26cc15380e3081e 0x163c084819302ea 0x24c0ee82550406) (w 0x9dc28883690f8e 0xdc34685710992 0xeea018c9790afe 0x12c43ba842305ca)) (q (w 0x39c24481bf1672 0x240348035103e 0x1474293850f0e1a 0x15142a085991626) (w 0x107412a803109da 0x26cc0ee8aad149a 0x9dc04985110072 0x15fc2b880370992))))) (q (q (q (q (w 0x64c346817512f2 0x1de2018c58f0212 0x20c201ac801030e 0x5920b4c791030e) (w 0x1ee20c1c06d06b2 0x5d405c89b300ce 0xdc4049858f145a 0x1c7a049c371054e)) (q (w 0x1cc43fc4193841e 0x95607589fe841f 0xb46453857110ad 0x1b02179c2f304a9) (w 0xa4417943599726 0x26c4474832885e7 0xd5c13d81c88777 0x111614188608393))) (q (q (w 0xb0a288c6870909 0x24a161c0fd0072 0xae42db409384ee 0x42439a42b9858a) (w 0x149e1b18b32858b 0x13b431942c5858a 0x3f400281b88a83 0x13c1f982808373)) (q (w 0x253c0aa811b093a 0x6e4090814d0252 0x67401d830d139a 0x46e0ba82c504fe) (w 0x3e06f8183001d 0x60e1a683510f89 0x6ec0b2811d0059 0x7f434a41b980da)))) (q (q (q (w 0x38c08c80bd054e 0x1bd407441fd82ca 0x52c027812301ce 0x3540fe806f0146) (w 0x222c26b8099099a 0xc4417283610372 0x4ec09b8385060e 0x265402784ae8147)) (q (w 0x1a94361800d0dda 0xd8c01b85730af2 0xc1c44584d7079a 0x3609d8137058a) (w 0x28c0068aab0375 0xd843e381370276 0x5d41c284bd0236 0xd8c04d400d858a))) (q (q (w 0xfc23e83c70176 0x47408c811309ae 0x1bc036806701c6 0xe14006816115aa) (w 0x3625e8175058a 0x14ec2c2821d0aa9 0x179c30182e905e2 0x1bac37e831b0bd6)) (q (w 0x186c37287090c52 0x19141488a670d7e 0x2172051c4230bc2 0xd8c24f8713127e) (w 0x141c28a830881d3 0x1afc2f385a70a3a 0x22f437080e914ce 0x12d409689b10ce2)))))))) (q (q (q (q (q (q (q (w 0x68c26e837d0146 0xbfc26180d50522 0x222c04c8009099a 0xd4420185490306) (w 0x341988355069a 0xb141b087c7097a 0x14c4317400d8236 0x19142bc86c316d2)) (q (w 0x241b18311006e 0xc6c1208a6e8147 0x59c335862905b6 0x299c4eb89910e0e) (w 0x26406a82910146 0x100c2a481831116 0xd541a68351053e 0xd843e382c50662))) (q (q (w 0x2cc2006c00d0236 0x46c1b180370afe 0x5d40068385060e 0x6fc0dc40a3858a) (w 0x6ec01c84430fb6 0x46447180bc81d3 0x4ec0b0815b037e 0x28c03680e9000a)) (q (w 0x5d40068385058a 0x15a424e8b0c8147 0x3405180fb01be 0x361af8175058a) (w 0x15a2051c0fd1409 0x3a607089cd007a 0x28c0748af10379 0x1b9a051c30701c2)))) (q (q (q (w 0xb1405180e98ae6 0x34139803702ea 0x28c1a680e88147 0x360068273006e) (w 0xda051c17d0a4d 0x3405183630cee 0x3ec0308b1a801b 0x10dc48589d30756)) (q (w 0x3600682dc8147 0x2cca074cb6710e5 0x361b1800d077a 0x13a089c3ab007d) (w 0x46e4e984371402 0x2ee05d83ff0165 0xdc08ec57f12f1 0x1bc05a80950297))) (q (q (w 0xe44b58175009e 0x256006876d06e2 0xfc00483ad130d 0x2d20adc06f00da) (w 0x4a4071815b005a 0xe404a82c30246 0x1db44b5837101fa 0x21ba04ac00d02ea)) (q (w 0xd4404415b8f0e 0x59e0068370806b 0x340b380390ed9 0x15b40a88b8e82cf) (w 0xb0c09481f708fe 0xb4221803f0176 0x48c07182a7092a 0x25ac3b6816701fa))))) (q (q (q (q (w 0x5d40068371012a 0x25e42b88494805b 0xdc40168499054e 0xb600680950eda) (w 0x25621c81370965 0xb404a8aff0765 0xf6a05dc00d12d6 0x21cc29283ab054e)) (q (w 0x1db401e85711696 0x48e006897906e2 0x15fc2648093006d 0x25e41b881230ae2) (w 0x134c02784cf001a 0x25ac05d876d037e 0x13c1fa4093801a 0x24c07d80df037e))) (q (q (w 0x25ac3b680bb09a6 0x1a4a049c00d06e2 0x25ac21c8137110e 0x5a443c40bb801a) (w 0x2cc13580248247 0x38c4bc803f007a 0x14c02c83e101c2 0x48c1d984d500ce)) (q (w 0x1db401681750176 0x24c006837112d6 0x584070835c80a7 0x11da02ec06700ba) (w 0x2cc1e3805d0952 0x13c01f803d016a 0x19c02c83e110b2 0xdc44b5876d02ea)))) (q (q (q (w 0x16c202cc5fd001a 0x17626981bf007a 0x1740af82bb0461 0xecc06f843901b6) (w 0x1db4016817500b2 0x17f4006837112d6 0x4ec09b83b280b3 0x25ac049805300b2)) (q (w 0x2b92016c02d001a 0xc441440538212 0x17607d863a80b3 0x11ec01f80d70fd9) (w 0x19e07d80df0862 0x52a049c277006d 0x36006802d06ce 0xb63a381810f11))) (q (q (w 0x37c5bb80cf0221 0x53402084b6816b 0x4a4090815d01c6 0x2cc05e80b50fc2) (w 0x9fc01d800d06c2 0xd441a68881061a 0xfa059c175171e 0x1f840a983cf04ea)) (q (w 0x220413f8361001a 0x19445c78351069a 0x53c037812b0242 0xec059815902aa) (w 0xd341a88881061a 0x25ba01dcb8f02ea 0xc1c1c28273050a 0x6740ba806d1102)))))) (q (q (q (q (q (w 0x226a059cb8f0076 0xec0ba8385050a 0x47c3a540b5971e 0x15436140bb82ba) (w 0x16da02ac0b91182 0x204447380f9165e 0xb943fb81390f12 0xe450b87da8173)) (q (w 0x17ac2dd80b90d86 0x1b0435d866b117a 0x2ec02a840f09c2 0x2df40b284bd0956) (w 0xb94059836102ea 0x207c188889f0912 0xc1c4408279001a 0x2e3c01d819d016a))) (q (q (w 0x2f415385ae80ab 0x9e402a80e30232 0x5d405a83071102 0x2cc5c7803b033a) (w 0x37c09b8b7c80ab 0xb401d80b300aa 0x7c40fc8518805b 0x1c9c0c287888077)) (q (w 0x29ba016cb0f005a 0x2cdc01b4055966e 0x11b41dc84e68167 0x2d626185c50c32) (w 0x198c506801705b5 0xca200bc0f90c7e 0x16ec34286130662 0x2e627388cb0d82)))) (q (q (q (w 0xda05dc57b0c71 0x14a403040bd84da 0x2fe05f8945019f 0x1dea06bc1d5006d) (w 0x1ef2023c821008e 0xce452440db881e 0x42620484e681f7 0x4464668a0702e2)) (q (w 0x189435685a308d5 0x108c18b4119917a 0x1ec422c80aa823f 0x2ae03682a50b2a) (w 0x2cc429885711249 0x74c15a86548243 0x4ae1b7873a8253 0xcd45814139965e))) (q (q (w 0x3dc15a84a1036e 0x1a1432382f702e2 0x139c09881330d82 0x2a1438a84170d96) (w 0x4ee3f587970fe2 0x201c40281111001 0x27c048414b81f2 0x4c4099837b0c92)) (q (w 0x27fc33f86bb0032 0x1f3c48c8119122e 0x3e408887a310aa 0x192204fc291008a) (w 0xf4a08cca0708b6 0x13d20a7c9ef0466 0x137c066867b002e 0x5e19c82911416))))) (q (q (q (q (w 0x19ac314813909bd 0x15dc4bc41398d0a 0x3e443e4153971e 0x225c2ba889e82ab) (w 0xee400f80c682b3 0x11b419382d909ce 0x130c09986630d7a 0x132c33d868309de)) (q (w 0xbbc19c85e30752 0x58613b83fa803f 0x1f94494813b0ff9 0x1cb209dc29d0fce) (w 0x59e40b878f13c2 0x6fc272840f059d 0x1e8c00f4169897a 0x9bc07c81111092))) (q (q (w 0x94c41489bb1502 0xf43c0401f83b2 0x65c25e81bf09ca 0x3e406287ea8303) (w 0x17740e08286818b 0x3fc2808b290782 0xce44d840ff8aae 0x60e41787fd115a)) (q (w 0xa720c2c3390775 0x1faa0a5c8090296 0x67640e88550b66 0x21543f585e310ad) (w 0x9ea0d1c81d100a 0x3fc30a824b0356 0x21d207fc5570092 0xad458182f7066a)))) (q (q (q (w 0x174444541b98942 0x15fc5c041bd91ee 0x74e2b98b808383 0xf8c25e87190a95) (w 0x15e04d8057152e 0x75620884c309c9 0x1b41548859054d 0xe7453141d9832e)) (q (w 0x1c1435e818083e3 0x26c0268057152e 0xfb41ef804e809b 0x15e070803d024a) (w 0xfc2a98455065d 0x26e3dd8501173e 0x1712092c1c11009 0x1c8c0b68a0309ea))) (q (q (w 0x18fc35e84e50e1e 0x1a0c204808d0106 0xce426f88f50cf6 0x13545808a628303) (w 0xad2060c5570182 0x72c12386c50036 0x108c2d485a50632 0x275c25e81f7896a)) (q (w 0x4c432d87090dfe 0x19ec33e812d0266 0xce456f80810b12 0x1d7c060818d10ae) (w 0x215438e825d112a 0xdc2bf80850f46 0x49429c850506d2 0xc8c5bc8a2a8103))))))) (q (q (q (q (q (q (w 0x177c58d840f0a3a 0x15f411588f7154e 0x298430a85bb08aa 0xcac030803f1342) (w 0x15fc42a87bb0aae 0x4cc09881f68183 0x14e40b788f5025a 0x19ec384865b0c7e)) (q (w 0x72c06441f786f2 0x1b1c35380b503f3 0x90c18f816b09ea 0x12f425f81f70116) (w 0x1c2437f86bd0c0a 0x19f4341866d0d52 0xce429c83790cf6 0x181454e8b468117))) (q (q (w 0x18fc37f867b0c06 0x15c17d41f78c82 0x13414e81d91662 0x1ec0cb801301ee) (w 0x2a8c172873f056a 0xdc54e83431686 0x95c19c87a31092 0xa345a3404d81ce)) (q (w 0x1bfc18d86030c0a 0x13433d867d0cda 0x4b4099813107ee 0x8ec0fb816f02e2) (w 0x22c12d8259047e 0x3040c688570672 0x21243d18855108e 0x2041b480370afe)))) (q (q (q (w 0x160c29c8505024a 0x298425e84e4809b 0x8434180990d7a 0x241202bc5b31616) (w 0xe84272840d07ba 0x7bc23e869b0d7a 0xdec073867b0d06 0x23242f4408192be)) (q (w 0xd0431088a909ca 0x1b32060c8cb0926 0x2534092c5210b86 0x97c13180c1038a) (w 0x52c24084930102 0x141440c85bd1196 0x1f9440b879b1016 0x201420b80830206))) (q (q (w 0x15c01240819012 0x202438b84170102 0x160c40288170fca 0x1dbc5304025809a) (w 0x1cb42858a67112a 0x284c48085b280af 0x185425e84d50eae 0x2062ab8331066e)) (q (w 0x284c4da81c90021 0xa72008c40f082e 0x139432484bd03e2 0x5bc5d7812d0022) (w 0xeec0b582d68023 0x306542829105de 0x1fac0e4c0f50569 0x30c09987a30b02))))) (q (q (q (q (w 0x30447a816f0022 0x1a0c31f86630d7a 0x141404083790cf6 0x15c2ab85830a72) (w 0x20c52e87628023 0x44423872105fe 0x13411c8b0b04da 0x155c4cd8257004a)) (q (w 0x46026836b0f76 0x754316821b00c9 0x1af40a3831b0142 0x1a0c099866d0c62) (w 0x59c47a867b0d02 0x105c44a833909be 0x1cb428588ad0522 0x1392032c7bf0ffa))) (q (q (w 0x1af424780a107e2 0x124c24884f50c62 0x65407a86810d06 0xbbc29e895f06f6) (w 0x1f0c446872f138e 0x1b140fc40a18ffe 0x11a40da86a3086a 0x13e42818391091e)) (q (w 0x7545018133097e 0x1af40b789d70c06 0x1a0c31f87090dfe 0x16f426f867b0cfa) (w 0x602050c0a10672 0x2a14385818502d6 0x722032c0650142 0x19b402580a18262)))) (q (q (q (w 0x6145c683390b02 0x1f3c42b867b0522 0x1e8c42a81a30fd6 0x1f2025c50500ca) (w 0x19d430e8627028e 0x98c12f812b05ce 0x81415a865880cb 0x23ac060c0f500fb)) (q (w 0x4cc0988065171a 0x22b4148825f02ce 0x1efc3fe872d0a16 0x261411340659112) (w 0x2422061c655043e 0x12040f7847b0872 0xad402181330d96 0x39c07880f50186))) (q (q (w 0x98c57189e7053a 0x1cbc14882ef04be 0x14143ff87c3111a 0x6fc54b8798828f) (w 0x7bc23d83ab0872 0xbd4524416788fa 0x1d5c0b3813b1252 0x7dc5348baf01ce)) (q (w 0x83438a825f04c6 0x1342c185390f2e 0x4ee2de80250672 0x69c10c85c30185) (w 0x253427b81ed0786 0xbbc0e288eb1492 0xce42de813b0522 0x12c0328505028e)))))) (q (w 0x13401280110b06 0x5ac5c6413b8a72 0x2a1438582ef030a 0x160c02580650276) (w 0x14e402680250022 0x277 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,63140865400600210235890982374546571292),(1,17530678889124769464139782),(2,106113409409163),(4,98967590600839),(6,1761313),(7,5131994377749018893908951772061841),(8,2821381867769869709623806294901971535926657055),(10,309515236545769524621889232925),(11,37361029557394780168056576227783341733437218488351),(14,846849518089030855946956030024),(15,41210814428604843402273183805750304800),(16,139104395567159),(17,1121525515335147634),(18,2765620475870267142454750510725574003486097439),(20,931007081019790585770514645048),(21,127008760782983),(22,128649974784033),(24,8671010151720326799393),(26,105565598990369),(27,1425454),(29,127006882013353),(31,14228750536),(32,119311240405195),(34,14362787926),(35,74962071650612846535794752),(36,5132046387853694033956232042569760),(37,103679242297248556039422088717478455560790201189219988792936759327),(38,337600155745882219537933587594190887583775),(39,119311441690777),(40,1058464120469282930),(41,3154386969),(42,1917121),(43,2821381867769869563539626554674795251929317407),(44,8523260533453126893601),(45,118208976740466),(46,1035946122064060530),(47,66498373085891165921099818),(48,16980353224),(49,309521584070576445756839034909),(50,1544941097816703795761552444413452290647392453722980483103),(51,4462664967887481000125215976611985),(52,968386083359498375),(53,118211661627592),(56,76171477279255118197964914),(57,117659959230487),(58,139104395960353),(61,8892371075658583056529),(62,262457192598933338477446643718),(63,1139543208419590174),(64,344405803084179656173842813033697786683424),(66,9664061455),(67,7932964726946336424000),(69,175859296278795655150561026660500970449561565136158751),(72,193132550029904561722414415878),(73,132503030603822),(74,990910129078771859),(75,76171514199764863985320051),(76,837768498281513018),(77,76473708761182569862742131),(79,22655661819732338073735397391267656818873543688223),(80,1002749265506292325988241170442),(81,626467483314446979961258713202),(82,1581135),(83,118209714733110),(84,66800826086393288456257672),(85,616566985867926131068355354738),(86,66498631664601462463430801),(87,127008761258150),(88,9335174025161289031864),(89,1917102),(90,67797768039999964398932169738355474454),(91,126456051654710),(92,42041297796421577053251128640680681504),(93,1035945572240662607),(94,132503030833198),(95,1139547610426310770),(96,17613386590582119542692636629502410762),(97,36904265694237312910972332772828237290134542024738),(98,71031254910872694150127639),(99,2028471242300489109506482273075206),(100,111838108835827811588161620),(102,284745856294081232413839851546),(103,1139547610560651485),(104,16107331696),(106,1017931725769457778),(107,1121523314097201198),(108,132505983983792),(109,596758430023418982762189094944),(110,13651694059682269716535),(114,1139543208486649911),(116,1966176),(118,131955757875312),(119,15053047625036465766440),(125,309521584070535900715809177632),(127,23112760260770772661238221772779503024629979996192),(128,284745856257174233466464870422),(129,9150449853955188408377),(130,1139547610761756872),(131,136903762043084),(132,12986944725439192760335),(133,61056435924611024069853206),(134,75264524664630714949877934),(135,1966263),(136,1967611635298177712997310776205334),(137,1040449725651321031),(138,1139543212648243404),(139,72541305124040277894774806),(140,2454411749009051605876224420995094),(141,1067471319455678578),(142,12885286945),(143,63774084003459423694667790),(144,1121523312889266344),(145,138551351017505),(146,2535578530763325079263331691855912),(147,1139543212648358002),(148,252553672137058329290067755014),(149,52174531574135881825906638357912756270),(154,990910129213341850),(156,589389831027239135962893374267281216110614),(157,185597648390793039306664478178214267808098491459436575),(158,1139547611097555058),(159,299607786041985620508739362830),(160,4192877687674215211631825992392432482469347382),(161,990902981179441290),(162,14351832620417824284678),(164,65289853400914029070958728),(165,614082944101285424735499583519),(167,36557867171012091341769419206670147606),(168,129206643695786),(169,15705047073),(170,93695994163116321102151711),(171,1139547609486778482),(172,136355147202680),(173,126456722931745),(174,14832836817),(176,1085497266796880017),(177,9335174026812368273522),(179,581901641900173287865934069814),(180,7140032175111602569348905951830048),(187,105563586494497),(188,8671010164367127076978),(189,26296534919090934823247901),(191,37783174906860529969782809),(193,6369300612286909530330409959120922),(194,309521584070432314625576140826),(196,1134992873239355453),(197,7121289984850552684678),(198,1135043453391888462),(199,9187564043224904753297),(200,594269254159215454343223762992),(201,129758144094347),(205,972895731106128019),(206,6490997545790706143284233966829600),(207,131953878229050),(208,1693481561116835896),(209,792357796619728951528634564640),(213,1085497268072161446),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(219,14905419600110310195234),(220,435581536260639390488881671462789463490566),(221,95117554827398),(222,76473450443706896271777906),(223,14832697501),(224,1499215),(225,139104932995265),(226,36574286156377732552253472),(227,614076294640027436117242904608),(229,194620672491619),(233,1499249),(234,12987070831176561827872),(235,1121514514984001650),(236,72844163912380725442257038),(237,8560329700476840386743),(240,819750800968704134),(244,14942407690241203429452),(247,1040450275608019079),(250,6288081825264291465718382450753558),(252,7505368117057444026128615544111188),(253,963853890725093465),(255,9335174031760506552529),(256,9335137998014275797193),(261,1116976276981882910),(262,14564114486),(263,8855274924974552252467),(264,8892398125847945208020),(265,8707921672960638042284),(266,1966273),(273,1085496718316462194),(275,767611684168065468537604784168),(276,1058470170803470504),(279,1121528813870252205),(280,5111711971772808855189187672096916),(282,136903761952921),(283,792352958149339777467081490464),(294,100067437764751),(295,127008157278374),(297,136355146047575),(298,16926990841650492131721241),(307,9187577556224219463794),(308,14942074387581001416719),(311,15704997946),(320,114912522731674),(325,1139543212648169648),(327,16980353057),(329,11437499269896189689875),(330,819754099772031030),(331,76473745654662473360932978),(332,963853889651286094),(333,1049465171511795922),(334,14362820694),(336,124257096065138),(337,117657945448526),(339,132505379938449),(341,139102315430088),(342,9187564043225642967215),(343,1139547610493149365),(344,990909579994415219),(345,94908794375479071382929467),(346,1823976541990764550),(347,792729752825061391),(348,115461137539186),(350,139103053217825),(351,1053941280730898604),(352,1058472916428152946),(355,66498890031615083761713286),(356,9335137993614417010803),(357,71032288009629259174928499),(360,16913399932),(361,846837433184266311048850833439),(362,75264524660127114517135474),(366,1581086),(367,9187446934790850691186),(368,871613156496518836574168408086),(369,129208119345182),(377,299616248301339463385859964953),(382,9187564043223428407410),(383,98967590600800),(384,9335174030110903435477),(385,1121521114201645228),(388,1035926881885814886),(391,1121528811319795827),(394,41875732783973988881666786822137716850),(395,26599578134303431016497166),(398,97021979058146242017361942),(401,14765187219),(403,12617969311018801094687),(404,11806461178467179749408),(405,1085497268072161425),(415,7084401006901038776476),(417,11806479192865622130720),(421,534848433988481306033139097735),(423,76171514199764864320847987),(425,128658296979510),(428,13023964301730452471840),(440,12886081569),(441,1085494517279621265),(442,11806479192865622130736),(447,1040449725516693654),(449,8671010165468786425970),(451,11584848044704326213661),(452,8670960624772635492506),(453,1058464123355111578),(454,1841990940500246534),(455,9298240006267967611082),(456,1805998431794724936),(459,9298244509318241820877),(461,36574175444400187866800160),(462,139102651064474),(463,118207835979890),(465,3579060206902842753046),(467,1135012671697158205),(473,864771402066083873),(474,1035946125889290374),(475,66497856869815823421882521),(477,299616248522722925113529073690),(478,106112536551457),(482,132506923581645),(485,15705358432),(486,98967590625448),(488,131957033410763),(490,9187577548526832779416),(492,1058472920589369458),(498,128657626120396),(501,1121523315372531878),(502,111064097464474),(507,102265051004955),(508,1121523314298642585),(510,1121528813870227632),(514,10335526995),(522,118211526918258),(524,12987016787981636984849),(525,1085496716571451537),(527,75264524642103368145567896),(531,120956816351346),(532,916177787546131376591931326482),(533,103375628089502813068115986),(535,1121522765482598514),(537,14295916658),(539,14430134386),(541,139104060350578),(542,14161174642),(543,963881381267652723),(544,1085466478256726161),(546,1085494517749325969),(549,1139539913509404845),(550,9187564045425672847533),(551,65288746582760457151651976),(553,9298194962574374174876),(555,8523368657785053610098),(557,217903744039531901117022855190),(560,139104597115068),(564,1824012830304206920),(567,2398324453952106733582),(569,73752592532275843088703636),(570,9187564034978970435768),(572,9335137998015349260457),(578,1747451636638908488),(582,72844901912760708811284618),(583,1837523629186318408),(594,284752505349182113926925770781),(595,1711502556964552764),(604,9335174030111171772494),(605,37782916774043986778521632),(608,15052993577442286829597),(610,86742825904327641916506138),(611,36272091640008665385730100),(612,1080969471202172961),(613,19647258430245742634549270),(620,2398324455051618361358),(623,11806479192865622065184),(629,15705333875),(630,129208120270962),(632,15436898419),(633,1062974317032202355),(634,15089702383366206349318),(638,1085495068377948360),(639,76171514199764863985188979),(640,1139543212648005808),(641,33853944816845430664527916),(648,1472732059369308232),(651,75264155635162102235725938),(655,626472622171607639805522198643),(659,1581152),(664,9187564043223227007144),(665,1080966175620202523),(666,9150670557827942711496),(667,9187564043225575850098),(670,19647110820264355939172366),(672,71032952232041246404968562),(673,2398324453952576544793),(678,129207784546474),(679,777502511240898437642916806682),(688,1058458625931321514),(691,26296202859679909463449626),(693,1135039063399170220),(695,9335169526511544508531),(704,14905473672996545216558),(709,36574175444400737622622240),(710,8892168412026620747834),(713,511804786755282129721090455014657052999714),(714,1121528813870096557),(715,75264524642104469267742834),(720,8892389116448593330290),(726,134705409843314),(727,1966314),(729,792358098593123057195991621664),(730,1884207),(731,134154512908402),(732,963870379506655255),(735,1121531011081502901),(737,14942425704640249831496),(738,15053106169082507141192),(739,139104933027954),(740,136905641074802),(741,136905640812658),(742,1040455773166362759),(743,1966127),(744,1139531664151781490),(748,1425515),(749,72846304000439192292245639),(751,1139543212648366256),(753,96718677800160054364004384),(759,9335174026812502778061),(760,968390481808662663),(765,2398346975798534291481),(772,995413728840712342),(773,18136064199188913963876374),(774,136904634400937),(775,1044962122311319761),(779,76171477279255116050219122),(780,15052993577442018517068),(781,13651153631026661179442),(782,14315123789751604543522),(783,1010265462141132823407404638240),(785,67964488909673283996701188193312374818),(786,3449143),(787,3514655),(788,3547451),(789,128657626144882),(793,8560329705972183711912),(794,15704719384),(795,10469908508),(798,1139547609419391129),(799,3383583),(803,3547423),(804,12987052816778589241376),(805,623997044324473763016211562611),(806,136903627317395),(807,3187043),(809,3186983),(811,1139544862318362829),(814,2271877479334687806636249575604240),(815,3579082724898160951313),(816,1040449724912812182),(817,3383607),(819,9187564043225643016345),(821,3547447),(822,3383611),(823,3416379),(828,80273610948638),(834,3547457),(836,9187564045425672822929),(837,1121523315238314134),(839,123615579794298910191771654),(840,120960708722802),(843,1044962121572868231),(844,1139547609688113333),(845,3383631),(846,71032730754029767500349595),(847,3481935),(848,3187027),(850,1080944184179867760),(852,3383639),(854,3449175),(855,3514711),(857,1121523315976626377),(858,569510453373507818604376440864),(860,71032915243979706371031154),(862,3514721),(868,120960373448861),(872,1040450275608289415),(873,1085496718383489169),(874,111838699131638170830815282),(875,1139539913106628796),(876,19647221536763092773609498),(877,11806208973589243494429),(878,1135043453391888414),(879,3416435),(880,3449203),(881,9187564043226314383574),(886,132506923409578),(888,1121528814205984976),(895,3416445),(896,124259109585010),(900,3383667),(902,136352327729185),(904,9298244509318241714380),(905,1121523865061171353),(914,9298275989428407902297),(923,9335137998015349203089),(928,1121528813870317752),(929,124259243802738),(934,11843201539279130247199),(935,1134992874514653262),(938,139103993348301),(950,12886147105),(953,123617277192009961460531234),(970,37781108803955435071840278),(974,837749804301860922),(976,864771402066083904),(978,80273610948686),(982,80273610948704),(986,9298280541962477576307),(988,7084207325725359611937),(989,1139547061341495411),(990,596758433233301074223644999712),(992,11437373169657520111647),(994,1135006073687965820),(995,12214255649),(997,12281446446),(999,1116998272918601785),(1000,136904768463029),(1002,1139539913106604205),(1004,8560329705972183736494),(1005,53199119357155448965939336),(1006,12214255663),(1009,1135044009322422387),(1021,139104932765884),(1027,1117010367815032890),(1030,102265051635847),(1031,15436562490),(1034,12987052816778924843040),(1039,14362001441),(1042,864790096045736000),(1043,15436611648),(1044,15705047104),(1046,1058470171608981619),(1058,75264635322574959376261330),(1065,37781108803955435071840270),(1069,1121528812863619241),(1070,86322065752142),(1074,1121528812326428718),(1075,1085494515601842257),(1093,124806650757288),(1096,1917158),(1097,1966310),(1100,16913318012),(1104,16913350780),(1111,138554170458236),(1113,1116992768381034553),(1116,1139544860908757149),(1118,3449209),(1122,1058473471284658290),(1125,36574286124865180886564896),(1128,36574286156372784414244886),(1129,1139547610493157490),(1131,8855301932278463569979),(1132,1040450275608043655),(1133,9187577559522083528914),(1135,11437526296992653131814),(1141,309514328670813196232205615135),(1142,1139543212648366288),(1143,1044962122311065775),(1144,1121523864993988761),(1145,1139547609016713330),(1146,19647258394216945615552526),(1147,1139543211641249949),(1149,1139539913106366621),(1150,9335174030110903435433),(1151,2892097),(1159,36574286084320138514333728),(1160,2629943),(1161,1531950),(1162,7084346957107501006992),(1163,284752808613717738307371589654),(1166,26599578080272879938953242),(1172,1117010367546597430),(1175,1116998272918749241),(1177,1139543212648104124),(1178,1966110),(1179,12885827648),(1180,16107700288),(1185,1062978720179241074),(1186,1139547610493419634),(1189,1085494517078286505),(1190,37783211921949166198521888),(1192,119311374590104),(1193,1884190),(1194,1916958),(1195,16644882552),(1196,75264524664630713406521488),(1197,12885426223),(1198,12886327360),(1200,5050916748228279694518374927654944),(1201,9187500967539676381337),(1202,4612122915974116933661),(1203,132505111175335),(1205,12886179873),(1209,8671014676764995158130),(1210,15704899680),(1211,72846304000435343800713352),(1212,12885540897),(1214,284755830743754298146871984154),(1215,7084382987553988771984),(1216,37783211994006760236449824),(1220,864791192133902366),(1221,9298280537014675341427),(1228,129207784136843),(1229,1085497266260017296),(1230,9187564043226314358957),(1231,1139543212648317098),(1232,1139544862318485724),(1236,1884334),(1238,139102986403957),(1239,139104060407989),(1240,11585073225236054728730),(1241,62870636662092568835793031),(1243,1139539913509036205),(1245,16644915320),(1246,1139535513248047272),(1247,11806208974138932191257),(1250,9150666030035837517881),(1252,136355548954703),(1255,139102315061402),(1256,29319845722916825407553568),(1257,118761685434482),(1259,14020088512500852293692),(1260,124259109388402),(1261,217903744039531901117022855194),(1262,118211594494102),(1265,10551974491763392094230),(1266,1099007517198532722),(1267,16926990841650492131688462),(1268,11806479192865420607517),(1269,1121528813870252208),(1270,240186967199484584104573526038),(1271,29319698112917294823981078),(1272,29319698112917294823981070),(1277,129207784300683),(1278,128658297012282),(1279,16926990841650492131721238),(1280,15906521293),(1281,12987052816778052313120),(1283,106690950599804599530684447),(1284,118761685926023),(1286,10551929453568162258958),(1287,10551929453568162258970),(1292,1121523315976364201),(1296,1121530463808970968),(1297,16107372568),(1299,129207381934285),(1300,75264192533143952200892568),(1301,36574286156395326617550880),(1303,9335137998015349399721),(1305,1121530461929537689),(1307,9187514494833447813320),(1308,11437373169657520209951),(1310,9298240006267967209642),(1312,1040449725516537879),(1313,1121523315305160857),(1316,309521584070535900715876286496),(1317,1116976276981882958),(1321,9187537018878160076914),(1322,1139547609419415733),(1325,14765670427),(1328,1139543212648267957),(1329,9335169523761758765171),(1331,1116991675178483832),(1333,1666456664415027250),(1334,9298280537012527595635),(1335,1581102),(1336,1139547609419407541),(1337,1058472919313989746),(1339,1085494518957662409),(1343,132506990485680),(1344,15704965174),(1345,1062978720179503218),(1348,1040455773099180166),(1349,1044962120432017577),(1355,129207381500043),(1356,14020088505352482938909),(1358,11806479223652350337056),(1359,117269494144196338226946082),(1360,16107651130),(1362,15436529718),(1364,1044962122311000233),(1367,126035128903319903525101618),(1368,16107618358),(1370,57128423418805974448898184),(1371,14765605011),(1373,5050894460773731803735194545209366),(1374,114912589840528),(1376,19647258443765338347929626),(1385,864776895597092923),(1389,11437499272096421175334),(1392,1121528813870399654),(1396,98967590600734),(1399,9187537021625127215218),(1401,76473708761163329214783603),(1402,120960709116018),(1406,1085496717980590253),(1411,1085494518957547689),(1412,76171514199764863649734771),(1413,9335137998015349252265),(1417,1121528814205984944),(1419,57123921881760154756759566),(1420,385054),(1421,990907379225952402),(1424,1121523315976298665),(1425,75264524642109965081100456),(1427,136903225057464),(1429,1058466873074098291),(1430,127001244287006),(1431,11437499272096421175318),(1432,98967590600782),(1434,1139539912703975539),(1435,1916975),(1436,990911229396074611),(1438,1878069771875745852),(1440,11585046203638290464813),(1445,1884256),(1447,10847144909444330348550),(1449,123617129618052973334986786),(1450,1666447868389384290),(1457,1884343),(1460,9298240006262598221958),(1461,118761685704851),(1471,58031317285805668635426830),(1472,1499182),(1473,8782716688776668839248514517295126),(1474,128657626120331),(1476,120960373588107),(1478,309519768837001462063827255318),(1484,1917024),(1485,1085494517279613073),(1487,1139543212648112304),(1495,10551803340134145040398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2555587 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e342c081330141 0x1fac3e78857030a 0x12c032813b0f46 0x1342c185390a0a) (w 0x2025c011004a 0x19f422383c30dfe 0x29244a681c50003 0x16f414885e310a6)) (q (w 0x1fbc49780830672 0x21dc423872110f2 0x974045406590d6 0x1e8c38e818d10ae) (w 0x194025857f1092 0x13428280250022 0x163423c80988023 0x84195806114c2))) (q (q (w 0x1a840fc40258aae 0x124423484850d8a 0x1af42f581d51406 0x1a0c2338709117a) (w 0xdec0a5867b0cfe 0x2024402880b0a0a 0x26ca025c8170b7a 0x10e4216879d054e)) (q (w 0x65c001804306fe 0x20643cd83a7068e 0x7b40924003825a 0x29244a681c50926) (w 0x171427240658b7a 0x224204838d0107 0x280c39c800302de 0x39c07880f501d6)))) (q (q (q (w 0x22f446886430d76 0x19740f681e50bd2 0x202c04e8583006e 0xd141a082570f36) (w 0x52c032857f1032 0x9440c85bd0096 0x205c3f281031012 0x14e4282880b100a)) (q (w 0xe008804d0b06 0x8401b8b0b14cd 0x9642a87fd0afe 0x11dc3f789291455) (w 0x103c28e89b70a1e 0x2c2c14585df052a 0x1fac2bf803704ee 0x12d409680250776))) (q (q (w 0x18542dd84550662 0x18401f89a114c2 0x1eec2ab856f0656 0x104c1d2840c804b) (w 0x1b1415a85c3011a 0x108c1ee85ab0396 0x14e425e84b5096e 0x87420985028097)) (q (w 0x181425d84e50892 0xc6c0ea804b13a2 0x1a6c38486ff0d7a 0x4b409981310cda) (w 0x33433d867d0d06 0xce4148853909be 0x88402586068117 0x197434f86e10dfa))))) (q (q (q (q (w 0xb9c33986710cda 0xa4429c81eb0256 0x4c4099812d0672 0x2e3410c80c08097) (w 0x4cc098804b11d6 0x12e04582910a72 0x1a9c25f81cb0851 0x3c41c684e50d8e)) (q (w 0x283c044808d0812 0x1af4370816f02da 0x60c33a86710c4e 0x1efc44485390096) (w 0x15fc3fe8291115a 0x1a8c0fc404b90aa 0x170c1c884890d8a 0x75450184bf0282))) (q (q (w 0x1bfc45e86bd13ae 0x19f433f86830e12 0x2662de87f10cf6 0x23420484f50105) (w 0x24a40a088148107 0x5c40738167053a 0x280c09787570106 0x18a435e88bd063e)) (q (w 0x1c1c38287030c8e 0x197411082190c06 0x2a7426f834303d6 0x1ffc19c85bd0132) (w 0x14143f88797041a 0xe241f640998a72 0x14f415b854e8143 0x19840df80a1025a)))) (q (q (q (w 0x734073829d0ee2 0x237c5978a39070e 0xdec33d86630cda 0xeda060c2ef0522) (w 0x76427287c5097a 0x1de0cb80770812 0x39c23e83ab0715 0x1204392807713ce)) (q (w 0x1bac50185930052 0x2b6c33486630d7a 0x19740f181ed03ca 0x141419883350666) (w 0xbbc148809d0b06 0x1dc4096888d0f86 0xad40614077825e 0xc6c00d81e50432))) (q (q (w 0x198c33688df165e 0x4c403b83290cf6 0xa4429c85050266 0x6e44687c305de) (w 0x5bc2a7808900f9 0x19a433286270cde 0x3d432e81e515b6 0x27fc19a833301e2)) (q (w 0x2234060801b0776 0x2742c185390f86 0xbbc148803704ee 0x1de1c685c48037) (w 0x69c07a849309ee 0x7144a681330262 0x6144758b8d1492 0x6c03ec3390b7a)))))) (q (q (q (q (q (w 0x15fc04c829105de 0x27400180250096 0x14142c1804d0022 0x124c26180c68037) (w 0x253409980f50c36 0x6145c687091492 0x215c33d82910672 0x68c3f587cf031a)) (q (w 0x12c00d88490f46 0x9404e85830a0a 0x6e02680110006 0x7144a6812f0001) (w 0x16f40c285e31492 0x21e43f7892f0672 0x9400d886b10ee 0x602680110006))) (q (q (w 0x408740039542 0x12040d085188023 0x39c14e81ef0762 0x22f40ee8b2f1472) (w 0x19fc35280370cc6 0x135454b85cf0cf6 0x6e068819106f6 0x19ac46f85cf169d)) (q (w 0x19540e585ab0dca 0x4c27a82b50d8e 0x135454b84230d4a 0x4cc0988533139e) (w 0x3443db8539025a 0xec436b80688027 0xa7426a8a970d4a 0x159c19888d70e92)))) (q (q (q (w 0x6c00983bb05e6 0x34410787f9138a 0x442b885051392 0x282008c0030002) (w 0x7bc33084d510ba 0xe1c0e680e70ebe 0x198c3368adb165e 0x26b406440138522)) (q (w 0x72c11386650dbe 0x135432786530d42 0xcc41998ad30c3a 0xdec194826104ca) (w 0x120424880130cf6 0xa441cd858b053a 0xdc1b487eb0f9e 0x21243d188550b9e))) (q (q (w 0x14e4282801110a2 0x192008c0030002 0x2714453808b0672 0x27243db88830ff2) (w 0x4282810f0ae2 0x2cf2009c0110006 0x68c0e3867d0b0a 0x173c19c803706d2)) (q (w 0x4c428818d10ae 0x3a400180010022 0x52c3f240018002 0x67c00082230382) (w 0x3dc08f80708007 0x13b4096814513b2 0x1af40418a0e8023 0x23d433d86830c7e))))) (q (q (q (q (w 0x4e19c83a309be 0xb9c30c84c70c45 0x1adc1bb81d503d6 0x190431f86ff0cf6) (w 0x1aa4215401b8906 0x13d435b80258d4e 0x23420581310106 0x27b400d8171141e)) (q (w 0x1ff445683390026 0x4e1d188890f7e 0x4c00dc48913d9 0x88c14e81c1018a) (w 0x4e0018001024e 0x6c4e4404b821e 0x12c06a829d018a 0x4e00084ed0026))) (q (q (w 0x102c09884f50049 0x4fc265867b011a 0x1fbc49780c50bc6 0xce42bf803706d2) (w 0x49c1118879053a 0x21dc3d580030002 0x15c443940038026 0xe00980030037)) (q (w 0x90c18e812d1581 0x182a009c8f506f2 0x8fc11d8a9f0022 0x52401f40138026) (w 0x77c53980af004e 0x1d7c25e8a970f4a 0xa841ec896513a2 0x13140b7402589da)))) (q (q (q (w 0x9411f8a9f0022 0xbd439f801301ce 0x122419c82e505f2 0x21243d1885510ae) (w 0xfa4288801c8027 0x192440a8423077e 0x22f435e89e50bda 0x1a0c2dd85c10d52)) (q (w 0xd0c487867b0cfe 0x7624483390a0a 0x743e780131701 0x49c1118857053a) (w 0x201442484ed078a 0x74c428401390aa 0x400188470026 0x3541cd829c803b))) (q (q (w 0x4c428801d0fd6 0x13b40018855108e 0x92453f40018002 0xe2ab80610a96) (w 0x734372866b03e9 0x11f428c85a701ce 0x127453b83ab09d2 0x543ad81bf0a4a)) (q (w 0x1e7c00188310b7a 0x20043f382911046 0x4e2ab8a628007 0x2a5c37685f10f41) (w 0x5402f875b0406 0x10b400988310b7a 0x1e7c0018ab70962 0x1f9c148882f1046))))))) (q (q (q (q (q (q (w 0x276c4f740039002 0x122407c810b025a 0x1f9c0238003053a 0x20bc4ad80370f96) (w 0xe000881d1042 0x176c23d84390f41 0x462009c04f010e 0x4c14e848901f2)) (q (w 0x256c3e587e7008e 0x20bc00183df07c6 0xe000881d1042 0x102424280111239) (w 0x19240ea84bf080e 0x3141d18a07102a 0x12244ad87cb0fce 0x49c1118831053a))) (q (q (w 0x2004411879f0006 0x440e8821105e 0x462b8882a8007 0x6000881d0006) (w 0x276421982c10d71 0xce44eb400389da 0x4e25e80750246 0x7600081c112f1)) (q (w 0x298447b8b0b05fd 0x30c1f781e8804b 0xc6c30185eb0432 0x16f41ba81ed13ae) (w 0x9409180290672 0x1bfc33d86eb0026 0x198c43980370cde 0x28e42b8857f0cca)))) (q (q (q (w 0x743e3892f0522 0x207c29c850512f2 0x344b5870d006a 0x40c3886b0f56) (w 0xdc4fd83b28027 0x844462857f075e 0x10f42548a83071e 0x6fc26784d500e2)) (q (w 0x1f6a00ec4ed12d6 0x113c30b82ff0882 0x13b4015803900f6 0xa9c1d78976804b) (w 0xf140128003007e 0xe427681270b42 0x2a5c21387ad0036 0x1db40ba8979003a))) (q (q (w 0x340c3837112d6 0x1f2a009c0130002 0x1af4170401b8afe 0x180437e87050d52) (w 0x4dc13b859b0aa2 0x1f1c07c805912ba 0x16f4292841d0036 0x13542b888310992)) (q (w 0x12241b884bd037e 0x2074006881f1042 0x23dc39b88248037 0xf455a401d94c2) (w 0xb2c118815f01a6 0x16409b80df096a 0x1db40068175003a 0x25ac00d882106e2))))) (q (q (q (q (w 0x440008013105e 0x162008c013103a 0x133c26a8071087a 0x6c21380588037) (w 0x4c000882112d6 0xda405940018022 0x27a009c0010023 0x2a045cc8b3704a6)) (q (w 0x253200ec29d0037 0x26ec45082ef0b7a 0x29dc03083a71502 0x4275826f003a) (w 0x42d78013097a 0x149447780b2803b 0x6c137402589d6 0x13ac53b8025053a))) (q (q (w 0x740df85af0002 0x6e00081530002 0x29dc3dd806b07c9 0x122404f401d89d6) (w 0x1ecc03b4025853a 0x1f4450402790fe 0xa441778025003a 0x9bc59b80111502)) (q (w 0x42d789bb1732 0x4600081530036 0x280c24784910c3d 0x44414401b83aa) (w 0x2d4c26040118002 0x1adc4d888150676 0x190431f83b90cde 0x12944f1891d13de)))) (q (q (q (w 0x7607c8489025e 0x6f2012c0011375 0xa626a836b1296 0x1d0a015c00104dd) (w 0x109c5c281b10366 0x42201ac43709aa 0x1af40518baf0902 0x19ec34187470c7e)) (q (w 0x4bc19b86db0bf6 0xe62bb82ef0ed2 0x35401a83b10051 0x1ef41f982aa8053) (w 0x46c4ee8481009e 0x132c39f80e70146 0x10dc1fb8ad30bf6 0x29c014803905de))) (q (q (w 0x13d407a81708053 0x3c434740358106 0xd4265816f01ea 0x280c43f87b30036) (w 0x18fc19c82ef0aee 0x178c34186bd0cf6 0x2a6429d86d88037 0xd63af83f70e9e)) (q (w 0x132a01cc1690d21 0xe4096885d1482 0x1af400d884f006a 0x178c33e86830dfe) (w 0xbbc01488a10672 0x2cc200dc0a7086e 0x174405c82bf10ce 0x5ec4f6875f09aa)))))) (q (q (q (q (q (w 0x2a0417780f901ca 0xac00d829d0912 0x9400080110026 0xa400f88a08053) (w 0x4015801b053a 0xdac00980250022 0x16bc0008b990026 0x4600081530002)) (q (w 0x4600880011051 0x4427883690a3d 0x444488011154a 0x2034163835a8027) (w 0x14044cd82a7095a 0x15bc2ab828b0136 0x7e008880e8037 0x15c5a580810d69))) (q (q (w 0x6c12b827104ee 0x4c0108755059a 0x155c2a3851f0326 0x44278899f0406) (w 0x1244ab401b803e 0x135453083cd04e2 0x13c428f899f0036 0x224400980210022)) (q (w 0x4444940138022 0x192009c0130037 0x1ebc3fa808b05de 0x9619c857b10f6) (w 0xa44284866311bd 0x21343f581c70cf6 0xce45b180250346 0x22644ab8b4b0b7a)))) (q (q (q (w 0x160c0098011101e 0x4c457801b8036 0x6c0ac40138022 0x2abc01340258022) (w 0x4cc09883c301ea 0x3ec5c6894d0cfa 0xbbc2f18185038a 0x16f45b183530522)) (q (w 0x27f40098339004a 0x6c1e580110036 0x15444c040138022 0x4400988268037) (w 0x9603c81b88027 0x10542ab82010a69 0x13e43014027886e 0x2dc3e7402989f6))) (q (q (w 0x9438a402b85de 0x3cc07b86850f2e 0x27c436084fb01f2 0x103c32488cb13de) (w 0xc72012c4890f7a 0x12240128035825a 0xddc013829d018a 0x10ec5a581610102)) (q (w 0x2d8c0158557006e 0x7c4ab88910b6a 0x4444980130022 0x114a012c0111132) (w 0x16c0288b1b0dda 0x129a005c4370016 0xa2434885b7097a 0x10dc26582d7025a))))) (q (q (q (q (w 0x6fc159890e804f 0x27741da880d0902 0x9c073839f13a6 0x198c19c8437014e) (w 0x19f437f867b0cda 0xd426540278686 0x9c14e80c50912 0x2d2c1b4802b0686)) (q (w 0x7c01289570672 0x42a009c0110026 0x26a200fc16d025a 0x4444880110026) (w 0x2d2a009c011104e 0x209c0098011030e 0x174c15340118022 0x4e2ab88ed03fe))) (q (q (w 0x27ac3a082ad12fd 0x148c307899d0dc6 0x259c1258286804b 0x2c8a013c22f13d6) (w 0x11142988277055e 0xae291822f13d6 0xa9c30784970601 0x165a015c5230056)) (q (w 0xc2c2fa403990b6 0x174c01f403d8b96 0x12627a848e808f 0x167c2ac852d05bd) (w 0x9dc153804b8b3a 0x13fc24d8096809b 0x15e1ef810680a3 0x14425a84b71612)))) (q (q (q (w 0x16434b885c80b3 0xf8c3ea405b8a46 0x1a62f7810680cb 0x29c40d980651115) (w 0x18403486d116d6 0x12da032c5290a56 0x29c4598406b871e 0x19403480610896)) (q (w 0x2a2a032c5290a56 0x2cc4181855d0162 0xf8c25b87d509e6 0x15c55b4069855e) (w 0x2864114405796d6 0x15c3d283e300d2 0x15e0328697055e 0x15c030849b03b5))) (q (q (w 0x2841fb405780ca 0x55c05f4065825a 0xe5424d845680d3 0x10b451b40718726) (w 0x1de24d87b480eb 0x10dc2e3815711b5 0x4c275802a80f3 0x159414a40138a46)) (q (w 0xab4514830b1626 0x148c10688fd0e82 0x16ec00d8b128057 0x2884156833905ca) (w 0x6e10687ff0e82 0x1f62fc84750535 0x39c0e684231575 0xeac345851908ee)))))))) (q (q (q (q (q (q (q (w 0x53419f40818a52 0x10b4232855f0bee 0x4142e987fb073a 0x1acc030c061007e) (w 0x21e3aa81070eaa 0x117c1918b890365 0x10b4422847b1412 0x262c294803e8113)) (q (w 0x63c4ac40898112 0xe5c1b58a0115ea 0x1a421b85230a2e 0x1a606a84ed00e2) (w 0xc52038c1d70365 0x148c13b8b9b12e6 0x79c0d28128811b 0x11f421681128133))) (q (q (w 0x276027809b88f6 0x2cbc098809905b5 0x172451940998522 0xfa40248320813f) (w 0x205412081cf0772 0x1adc0aa846d09ce 0x109433786250d5a 0xc5c32086430c7e)) (q (w 0x122414880f9141a 0x189c35782d28093 0xdcc16d81bf0cd2 0x1240428245050a) (w 0x3e414884890ebe 0x1e8c3f58855003a 0xd842bf85cf1092 0x19a435e8418803b)))) (q (q (q (w 0x4c409980990122 0xa7400e8a6e8093 0x3e422d84e6803b 0x20143f28807140e) (w 0x149c14e8361003a 0x14945838540803b 0xc1e2803f0123 0xdc59b809989da)) (q (w 0x2861b0821506c6 0x1bfc19e8b410c05 0x279c3208b530cde 0x3f43d240a382e2) (w 0x80c02f4005800a 0x134c02a86ed07be 0x63442b80630ebe 0x3ac39f809d0f76))) (q (q (w 0x1fac148885501ce 0x1b7c36a405586c2 0x5c405186410d8e 0x19c002405f8522) (w 0x66420d804f013a 0x161428373037e 0x6fc313806502d9 0xa1416d83730cd2)) (q (w 0x1d7c02f8085048a 0x14140c6885700c6 0xa4442a87a31092 0x85402a83610fd6) (w 0x2cdc2ec80a1003a 0xbc0c5404f806e 0x140457983810356 0x45459889bd0136))))) (q (q (q (q (w 0x842ab851f145e 0xdc59b804f0f76 0x1fac10a80a1003a 0xe32017c36306c2) (w 0x10e424787a50086 0x2740f7847b07ce 0x212407380f101ea 0x1404240438f46)) (q (w 0x215c00a805f0ebe 0x1e8c4248505031a 0xd843f5829110aa 0x2bcc0f081aa800b) (w 0x27459889bd01fa 0x842ab851f145e 0x176459b80050f76 0x12440218215006e))) (q (q (w 0x120452588550926 0x741b087eb005e 0x29440283630142 0xc82002c0a5108e) (w 0x13f4595401d8486 0x1c4c017c2350946 0x1f8c1428abc8087 0x70c29f86f11626)) (q (w 0x169c2ff84e2809f 0x19bc36f86b71362 0x7c09686410c7e 0x211c151804f0216) (w 0xa440e1885709d2 0x10c1b087eb01f2 0xc3c2918633053a 0xd840028215166e)))) (q (q (q (w 0x7e01b857f100a 0xfc1fe848d0dd9 0x12c43af842d152e 0x2124423804f002a) (w 0x1fac14888570f46 0x1dc028880506c2 0x15fc59b801f0386 0x148c1b080370c66)) (q (w 0xd8c0028215061e 0x2cdc11182d4802b 0x8541b1801f806e 0x25d2002c005002a) (w 0xd2a00ac5d9005a 0x57c3d2845106a2 0x340ba82cb096a 0x5ca016c0e3152e))) (q (q (w 0x1994313866f003a 0x2c5c1c2401d8cd2 0x5541728241048a 0xb4096801d165e) (w 0xdcc0df8b2b007e 0xef40be82850ebe 0x5d402988470e7e 0xa44006881f01f2)) (q (w 0xdc2bf83610f8e 0xd8c0028215002a 0xb62bf8804803b 0x7600e8363006e) (w 0x52021c4ed0121 0x7400283610132 0xd8c4d48363042a 0x56083807c800b)))))) (q (q (q (q (q (w 0x266200ec4390335 0x12c425b842314d6 0x236400e867907c6 0x10e4191847a809f) (w 0x1600282dc80a7 0x78202ac0bb0545 0x81c01b405f8472 0x19611c828680c7)) (q (w 0xda033c23906d5 0x92401b407784a2 0x24611c897e80fb 0x1a7204cc2390c65) (w 0x2bf401b40a18472 0x29611c8b228147 0xda053c2390425 0x27ec01b40b395de))) (q (q (w 0x2e65c18036816f 0xda05dcb21006d 0x2e6c01b40bf8b9a 0x30e11c89148183) (w 0xda062c9b3006d 0x2aa401b40c7936e 0x34611c810c8193 0xda069c2390fb1)) (q (w 0x5e401b40df855a 0x396325803681c7 0xda079c193006d 0x8e400f40f59616) (w 0x10e11c8042803f 0xda046c08d006d 0x6c01b402b8056 0xde02680368037)))) (q (q (q (w 0x17da026c52d007d 0x254a023c529008e 0x192207bc0050022 0x95206dc48901b6) (w 0x1342fc40fd85da 0xfa026c235013e 0x1d608387b500ea 0x267c082807d173d)) (q (w 0x2cc204fc3c50aae 0x17e401f852f0bae 0x1cfc11a85f70f6a 0x14bc2eb83088207) (w 0x17dc3da85f9007e 0x40c2bd81110902 0x5fc07c8b8d05ca 0x27c03a8899008a))) (q (q (w 0x203c5a5882712a6 0xb3405180f7000a 0x1d644984f1078a 0x27e0ad857b12f1) (w 0x1c203ac00500ea 0x4f406a800b00ba 0xddc4888a388017 0x10ac27a86a680bb)) (q (w 0x1aa43e0850d03a2 0xddc265867b0cc6 0x4b4140407181f2 0x80c03e860b0b3a) (w 0xe4c376855907be 0x121c041884c8147 0xc740388a0d0052 0x6a431f86ff0d7a))))) (q (q (q (q (w 0x19f4341812d0262 0xddc265805d0cf6 0x3e4051804d05ca 0x254c5a5800b008a) (w 0x224c09e88990672 0x209c07b8075059a 0x52005c80f000a 0x1f444586ed0572)) (q (w 0x1054306804b017a 0x10bc06a8437006e 0x26fc01a85fa802b 0x15403989ed0e7e) (w 0xce40058015008a 0x2d2c166813d1132 0x254c4078005104e 0x27c07b889300ea))) (q (q (w 0x14033400b800a 0x1e52005c00b059a 0x449a401581f2 0x36a014c0050016) (w 0xd5c574403591fe 0x1e3c01080f501fe 0x12f402740378ef6 0x2534240820b0e12)) (q (w 0x178c19c80fb0cf6 0x262401b87910dba 0xa443bd82cd0f1e 0xd42d940378f06) (w 0x122407d87910aae 0x1bb43048134806b 0xc6c0e682030cc2 0x4b4331866d11be)))) (q (q (q (w 0x4041dd867b01ce 0xdc3a883370db6 0x1e3c4c48035008a 0x1e0c148877b059a) (w 0x4dc1b982ca806b 0xdc44b580930062 0x1de43c18035001a 0xa4002800b0002)) (q (w 0x2c000877e8053 0xa6014857f000a 0xb8a018c4bd1299 0x2c00280010052) (w 0x20ac00289368003 0x8d431e4029800a 0x1a640678a28806b 0x136400c8048806f))) (q (q (w 0x1cfc148891701fa 0x27b455080ed0f46 0xd401b80198902 0xa428280f90242) (w 0x1d5403380c70176 0x40058087008a 0x12649a82cd000a 0xd424089ed0e7d)) (q (w 0x407c812114aa 0xd4399404b8016 0x1d54022804b15d2 0x19c06380bb010e) (w 0xb3400280010016 0xa402482e505da 0x41c04080608093 0x1360058001000a))))))) (q (q (q (q (q (q (w 0x6cc44583b101ad 0x26bc0a180950faa 0x157426883df01e6 0x40058067009a) (w 0x13627482cd000a 0x1b942f980dd1541 0x18c08280b90a52 0xd411a81210abe)) (q (w 0x62027c00b0002 0x11407c800b0a0a 0x157c0824019859a 0xdc51481210a52) (w 0x2cd4274804f0032 0x124026804501f2 0x400580670052 0x245a00cc2cd000a))) (q (q (w 0xc4c55080ed03f6 0x14ac06b83a10162 0x11407c8b350032 0x2c0338049009a) (w 0x6616680050002 0x120411a81110e7d 0x157c08285290bf2 0x2c406b403781f2)) (q (w 0xbb401b804b0a56 0x2c033801905ca 0x11401480050002 0x1240268b35059a) (w 0x11c2fc4019926a 0x15743084037846a 0x11e2ea8357006a 0x7fa00cc01901d1)))) (q (q (q (w 0x3d447685310baa 0x6429180210aae 0x4166800500ce 0x7cc05840198016) (w 0x12629585150a26 0xd400780090f71 0xdc43b6896b051e 0x19c0ba80c7016e)) (q (w 0x34002882d0092 0x640058001059a 0xdc47d89628013 0x11c0068b35051e) (w 0x4002876d12d6 0x22e2007c0190016 0x175401a8177057a 0x260078008806b))) (q (q (w 0x157c04c85290209 0x12401a82ff018e 0x4166800d105a 0x2400280190016) (w 0x3145444009801e 0x5d400683710eda 0x6fc475875a801b 0x32c23982e50f2a)) (q (w 0x26c2fb8b6901ce 0xfc05b8107017e 0x245c2458a22801f 0x296a00cc2e50616) (w 0x8d4228891d07aa 0x3e400c85f70902 0x24d4148800f008a 0x3407482d11542))))) (q (q (q (q (w 0xf441d0803f0bae 0xf3428a851b015e 0x151c05d807700fa 0x28f42b58203014e) (w 0x2400082cd000a 0x26640d6400d8016 0x144083805900a6 0x2b84289834f0066)) (q (w 0x24000800d0a46 0x2fc0d7400d8016 0xe3c55b89990142 0xf7c2a6882d00d6) (w 0x24005800d078a 0x7446c81b2801b 0x660838088801f 0x17dc44585290b7d))) (q (q (w 0xb9411a8a430bf2 0x61c0bf805d1446 0x24e449a82910672 0x1407482d11542) (w 0x240068019008a 0xce166800b0002 0x2c4c3f180930841 0x25c25840358de2)) (q (w 0x9c1f540479612 0x2ce427e815d0182 0x148c01a853f008e 0x33440240278032) (w 0xe9c0bb895b0afe 0x117425a80ad025a 0x175c510823508a2 0x13fc01f888b0fa2)))) (q (q (q (w 0x1f8c21082570506 0x9c29186f11626 0x4004800d0066 0x10fa01ac0050016) (w 0x136c02f80a9000e 0xf5c4b38065049a 0x57406c845907d6 0x14fc0238b3909fa)) (q (w 0x148c00c8027006a 0x416680050066 0x1e006800b0012 0x5fc511849f001d) (w 0xb445508939126a 0x240058001000a 0x5431b8116801f 0x2a8449a829101f2))) (q (q (w 0x2cac269896b05a2 0x14079800f008a 0x1c0068009059a 0xa4419c897c801f) (w 0x4b41688aa11272 0x28042008423096e 0x13a40048005001e 0x173c00383df001a)) (q (w 0xac4238803a801b 0x11c03e80c3144e 0x1bb41fe86d309fe 0xe641ef800d0a46) (w 0x400280070726 0x14c2003c0090016 0x8d43a08a430616 0x3e584847a801b)))))) (q (q (q (q (q (w 0x3424f83991315 0x158400c40158a46 0x23640dd80b707c6 0x5fc511849f003a) (w 0x173c49c8063126a 0x240038aa105a2 0x66002800b0002 0x2d427285870c0d)) (q (w 0x5c35886c10e0e 0x15c442487a30272 0xce402e82e701f2 0x170c32f40178522) (w 0x22c0db83a30cba 0x5c3db888310a2 0x3e402e82e705d6 0x24d419c82910a72))) (q (q (w 0xb3400c8045042e 0x2a8449c80e905a2 0x2c00480070a0a 0x108200bc5cf000a) (w 0x1f8c13e82250dda 0x5c00cc22f089a 0x1c004800b0002 0x3a40c38934802f)) (q (w 0x400c80170052 0x1e00380090016 0x15442fc82e51301 0xe0c01f89430a52) (w 0x4842dd83df00c6 0x13b4011826714a6 0x38c16883390166 0x58c55089390006)))) (q (q (q (w 0xb3400580070002 0x3a2001c5cf000a 0x14e45968029030e 0xe001800b000e) (w 0xf6401f83c70071 0x99c46283c50b92 0x1c27680030a46 0x6166800b0002)) (q (w 0x444aa40038b5e 0x107a003c001000a 0x23f40f98037020e 0x34405280d30ac6) (w 0x2242004c5230a2a 0xf24230400b8002 0x14c42ea87d11442 0x13ac00485130192))) (q (q (w 0x148c0108001059a 0xa5a00bc003000e 0x23cc127845109fa 0x28e43e08289039a) (w 0x148c46982e5128a 0x661668079008a 0xc9c271812d0809 0x189c35786bd141e)) (q (w 0x8403f80190cd2 0x2e644a284810bca 0x41668079008a 0xc0058523002e) (w 0x5c0054019800e 0xe4c27e8656802f 0x74006876c803b 0x148c00b85c7128a))))) (q (q (q (q (w 0x8400380190016 0x3ba00bc003000a 0xf44a840198ee6 0xe443287110a62) (w 0x59200ec523045e 0x16540368463032e 0x5451080e51316 0x2c6a011c523093e)) (q (w 0x127c32680231612 0x13ac0bf834f0c6a 0x2284001800b000e 0x144148955002e) (w 0xf92011c00104de 0x288406f85ad07fa 0x1204020814e804f 0x3e4012840f004e))) (q (q (w 0x18ac022808d003a 0x258425e802300d2 0x25544148b9904de 0x416680051142) (w 0x1c00580170006 0x2cdc000800502a6 0x2e043bb40018002 0xe00080050022)) (q (w 0x173c5c080011561 0x2e0028370800f 0x443bf857f0005 0x2e043f34003800a) (w 0x2a92008c001000a 0x5e2da8b810002 0x760008b810fc9 0x40028b810055)))) (q (q (q (w 0x2e0400d4023800e 0x400e80110046 0x144ad4011800e 0x6e00180170022) (w 0x2cdc2bf80570fd5 0x12e200ec0110002 0x1c59b857f166a 0x7400180170022)) (q (w 0xa6200ec003002e 0x1fac00384810cce 0x2ce402340238002 0x95c1ac84e6804b) (w 0x14fc3788b13081e 0x16c1a78023004a 0x215c4b0874f097a 0x2cdc2bf87eb108e))) (q (q (w 0x44016801b003a 0x1c00b80030002 0x37c5c0820c8023 0x2a0200dc0070002) (w 0x14dc30784ed1702 0x148c000801b13d6 0x1c008801f000e 0x592008c0170006)) (q (w 0x8d43e880e100de 0xfe43a08a6d09fe 0x143b6896b060a 0x400887c702ea) (w 0x1c00b80130a46 0x15ec0ad40178006 0x2ac03d85308037 0x25e43b6801b05fa))))))))) (q (q (q (q (q (w 0x1f1c005801712d6 0x14001801102ea 0xd7c000c0070002 0x1648980008007) (w 0x2003c3490001 0xd94000400b8412 0x5e19680008023 0x200dc3250001)) (q (w 0x16d400240018d92 0x17ac1e18018803b 0x19ec37583290bd2 0x3c4149401985de) (w 0x11bc11e82d8803f 0xdea011c0eb05da 0x16f400c402583da 0x9e3ee80048033))) (q (q (w 0x12014cb370009 0x19ec0ce402b9632 0xb60b8857f0c7e 0x1143dd856f0135) (w 0x1401680e701f2 0xa4015801d0006 0x1c39b8b30805b 0x23c042832b1266)) (q (w 0xac00e8005005a 0x1e01485570042 0x2c9c01f801b02a1 0x19404885d30592) (w 0x1bc4291801303fe 0x155c00380091626 0xa400180050042 0x9c00285cf003a)))) (q (q (q (w 0x262e78004800f 0x8da007c49f001d 0x2c2ad844d045a 0x1cfc478801505ca) (w 0x18fc312867b0046 0x2e2bf85230c86 0x39c075800f0e7d 0x142bf800b02e2)) (q (w 0xb944f4875e8017 0x25c58487410002 0x1cfc291802f10ae 0x189433d857f0046) (w 0x11450686430c7e 0x14001895b0016 0x14001895a8003 0x18fc12d80188017))) (q (q (w 0x21241b6817116fe 0x942f4400f8f46 0x18fc45e867b0032 0x62401840138c86) (w 0xe4c1ef83ed096e 0x4b40c68857013a 0x1cfc00985b902de 0x215400780e701d6)) (q (w 0x1e8c42b88b3031a 0x4005857f1092 0x1c00e8505000a 0x1458c80090b06) (w 0x1cfc344800c8003 0x1b4c122823f0a86 0xc40e85cf0a46 0x140478085003a))))) (q (q (q (w 0x72c5aa400d8002 0x39c24086c508f6 0x7c16c85eb04d2 0x19fc3318709117a) (w 0x20743e7837b0cf6 0x1e8c29c85050006 0xdea007c08f10aa 0xc40e87cf0e9a)) (q (w 0x91411f800f008a 0x74047800d031a 0x2c640028001000e 0x440138029000a) (w 0x2c1b6811c8003 0x1c02000c0050002 0xfa001c9d9002e 0xc00283c50086))) (w 0x44004800109da 0x29003a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h55 h59 h79 h95 h97 h103 h109 h112
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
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
  have good : Claims4 f s2555587 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4050,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1021,(R u98 Z1948 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z308,Z4144,Z308,Z308⟩,Z1226,Z2223,Z3617⟩,⟨Z554,Z1428,(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨Z784,(R u95 Z1640 95),(R u55 Z2829 55),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4070 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1089 18),(R (R Z2059 u103 103) u112 112),Z3327⟩,⟨⟨Z377,Z4161,Z377,Z377⟩,Z1277,Z2265,Z3697⟩,⟨Z612,(R (R Z1473 u31 31) u61 61),Z2670,(R Z3909 u112 112)⟩,⟨(R (R Z827 u79 79) u112 112),Z1746,Z2912,Z3988⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4099,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u55 Z1142 55),Z2117,Z3462⟩,⟨(R u1 Z411 1),(R u82 Z1325 82),Z2342,Z3764⟩,⟨(R u109 Z664 109),Z1513,Z2733,Z3929⟩,⟨(R u82 Z907 82),(R u34 Z1812 34),Z2977,Z4014⟩⟩,⟨⟨⟨Z244,Z4119,Z244,Z244⟩,Z1197,(R u98 Z2161 98),Z3560⟩,⟨Z497,(R u95 Z1372 95),(R (R Z2456 u47 47) u64 64),Z3837⟩,⟨Z721,(R u127 (R u95 Z1586 95) 127),Z2789,Z3950⟩,⟨Z964,(R u109 Z1887 109),Z3016,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4056 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1058,(R u55 Z1968 55),Z3220⟩,⟨⟨Z315,Z4149,Z315,Z315⟩,Z1235,Z2229,Z3632⟩,⟨Z565,Z1433,(R u55 Z2601 55),Z3881⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),(R u55 Z2863 55),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4074,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1109 82),(R Z2086 u45 45),Z3339⟩,⟨⟨Z391,Z4165,Z391,Z391⟩,Z1286,(R u109 Z2307 109),Z3716⟩,⟨Z616,Z1481,Z2681,Z3914⟩,⟨(R u18 (R u1 Z838 1) 18),Z1769,(R (R Z2935 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4106 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u95 Z1157 95),(R u34 Z2131 34),Z3488⟩,⟨(R u1 Z426 1),(R u82 Z1332 82),(R Z2351 u45 45),Z3794⟩,⟨Z701,Z1533,(R (R Z2748 u119 119) u125 125),Z3936⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),Z2994,Z4018⟩⟩,⟨⟨⟨Z281,Z4123,Z281,Z281⟩,Z1205,(R (R Z2191 u47 47) u59 59),Z3578⟩,⟨Z513,Z1398,Z2488,Z3854⟩,⟨Z729,(R u127 (R u95 Z1597 95) 127),Z2804,Z3956⟩,⟨(R u18 Z974 18),(R u34 Z1916 34),(R (R Z3093 u59 59) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4060,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1069,Z2013,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z323,Z4153,Z323,Z323⟩,Z1248,Z2235,Z3639⟩,⟨Z593,Z1439,Z2624,Z3899⟩,⟨Z793,(R u34 (R Z1729 u2 2) 34),Z2897,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4078,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1119 82),Z2094,Z3395⟩,⟨Z399,(R u18 Z1293 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3724⟩,⟨Z630,Z1500,Z2692,Z3918⟩,⟨(R u82 (R u65 Z864 65) 82),Z1792,Z2948,Z4006⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4110 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u95 Z1166 95),(R u98 Z2145 98),Z3496⟩,⟨(R u65 Z446 65),Z1355,(R u109 Z2363 109),Z3813⟩,⟨Z706,Z1540,Z2753,(R Z3940 u79 79)⟩,⟨Z937,(R u98 Z1837 98),Z3001,Z4023⟩⟩,⟨⟨⟨Z293,(R Z4136 u112 112),Z293,Z293⟩,Z1215,Z2198,Z3593⟩,⟨Z524,Z1403,(R Z2538 u97 97),Z3861⟩,⟨(R (R Z749 u31 31) u47 47),Z1618,(R u63 (R u55 Z2814 55) 63),Z3960⟩,⟨(R u82 Z997 82),(R u34 Z1923 34),Z3112,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4064,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1077 18),Z2031,Z3317⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4157,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1265,Z2253,Z3656⟩,⟨Z605,Z1464,(R (R Z2645 u119 119) u123 123),Z3903⟩,⟨Z815,(R u98 Z1739 98),(R (R Z2907 u119 119) u128 128),Z3984⟩⟩,⟨⟨⟨Z172,Z4087,Z172,Z172⟩,Z1129,(R u109 Z2103 109),Z3445⟩,⟨Z403,(R u82 Z1316 82),(R (R u109 Z2327 109) u125 125),Z3759⟩,⟨Z652,Z1504,Z2700,Z3924⟩,⟨(R u82 Z901 82),(R u34 Z1800 34),(R (R Z2964 u123 123) u125 125),Z4010⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4115 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1184,(R u98 Z2154 98),Z3524⟩,⟨(R u65 Z452 65),(R (R Z1366 u31 31) u59 59),Z2375,Z3824⟩,⟨Z717,Z1546,Z2782,Z3945⟩,⟨Z953,(R u98 Z1841 98),Z3010,Z4028⟩⟩,⟨⟨⟨Z302,(R Z4140 u112 112),Z302,Z302⟩,Z1222,(R Z2218 u111 111),Z3613⟩,⟨Z531,Z1413,(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z779,(R (R Z1630 u31 31) u64 64),(R u63 (R u55 Z2821 55) 63),(R Z3965 u79 79)⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R (R Z3122 u123 123) u128 128),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4051,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,(R u98 Z1949 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z309,Z4145,Z309,Z309⟩,Z1227,Z2224,Z3618⟩,⟨Z558,Z1429,(R u98 (R u82 Z2587 82) 98),Z3876⟩,⟨Z785,Z1643,Z2859,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4071,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1094 18),Z2064,Z3328⟩,⟨⟨Z380,Z4162,Z380,Z380⟩,Z1280,Z2269,Z3703⟩,⟨Z613,(R u95 Z1474 95),Z2678,Z3910⟩,⟨Z830,Z1751,Z2922,(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z194,Z4101,Z194,Z194⟩,(R u55 Z1145 55),(R u34 Z2119 34),Z3463⟩,⟨(R u1 Z417 1),(R u82 Z1328 82),Z2343,Z3765⟩,⟨(R Z665 u79 79),Z1514,Z2736,(R Z3931 u112 112)⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),Z2978,Z4015⟩⟩,⟨⟨⟨Z261,Z4120,Z261,Z261⟩,Z1199,(R u98 Z2163 98),Z3572⟩,⟨Z498,(R u95 Z1384 95),(R (R Z2458 u47 47) u64 64),Z3840⟩,⟨Z722,(R u127 (R u95 Z1588 95) 127),Z2793,(R Z3952 u112 112)⟩,⟨Z970,(R u109 Z1898 109),Z3017,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4057,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1059,(R u55 Z1977 55),Z3221⟩,⟨⟨Z317,Z4150,Z317,Z317⟩,Z1236,Z2230,Z3633⟩,⟨Z571,Z1436,(R u55 Z2607 55),Z3896⟩,⟨Z790,(R u34 (R u1 Z1669 1) 34),(R u55 Z2865 55),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4075,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1113 82),(R Z2089 u45 45),Z3341⟩,⟨⟨Z393,Z4166,Z393,Z393⟩,Z1287,(R u109 Z2309 109),Z3718⟩,⟨Z617,(R u95 Z1484 95),Z2682,Z3915⟩,⟨(R u18 (R u1 Z840 1) 18),Z1780,(R (R Z2938 u59 59) u61 61),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4107 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u95 Z1160 95),(R u34 Z2132 34),Z3489⟩,⟨(R u65 Z434 65),Z1337,(R Z2354 u45 45),Z3795⟩,⟨Z702,Z1535,(R (R Z2750 u119 119) u125 125),Z3937⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),Z2995,Z4019⟩⟩,⟨⟨⟨Z282,(R Z4133 u112 112),Z282,Z282⟩,Z1211,(R (R Z2193 u47 47) u59 59),Z3579⟩,⟨Z518,Z1399,Z2511,Z3858⟩,⟨Z735,(R u95 (R Z1600 u79 79) 95),Z2805,Z3957⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),(R (R Z3094 u59 59) u64 64),(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4061,Z88,Z88⟩,Z1070,Z2016,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z329,Z4154,Z329,Z329⟩,Z1251,Z2240,Z3641⟩,⟨Z594,Z1440,(R (R Z2641 u119 119) u123 123),Z3900⟩,⟨Z796,(R u98 Z1735 98),Z2898,Z3981⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4079 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1120 82),(R u109 Z2096 109),Z3399⟩,⟨Z400,(R u18 Z1299 18),(R (R u109 Z2324 109) u111 111),Z3745⟩,⟨Z632,Z1501,Z2696,(R Z3919 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1794 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),Z4007⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4111 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u95 Z1169 95),(R u98 Z2148 98),Z3498⟩,⟨(R u65 Z447 65),(R Z1362 u31 31),(R u109 Z2364 109),Z3816⟩,⟨Z711,Z1541,Z2773,Z3942⟩,⟨Z940,(R u98 Z1838 98),Z3003,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4137 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1216,Z2205,Z3594⟩,⟨Z525,Z1404,(R Z2539 u97 97),Z3862⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1627 u31 31),(R u63 (R u55 Z2815 55) 63),(R Z3962 u79 79)⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4065,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1082 18),Z2053,Z3318⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4158,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1268,Z2257,Z3680⟩,⟨Z606,(R (R Z1469 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3904⟩,⟨Z817,(R u98 Z1740 98),(R Z2908 u119 119),Z3985⟩⟩,⟨⟨⟨Z184,Z4091,Z184,Z184⟩,(R u55 Z1133 55),Z2106,Z3452⟩,⟨Z404,(R u82 Z1319 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3760⟩,⟨(R u109 Z653 109),Z1508,(R u55 Z2704 55),Z3925⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),Z2965,Z4011⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4116,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1187,(R u98 Z2157 98),Z3536⟩,⟨Z455,(R (R Z1367 u31 31) u59 59),(R Z2381 u112 112),Z3830⟩,⟨Z718,Z1547,Z2783,Z3946⟩,⟨Z961,Z1850,Z3012,Z4029⟩⟩,⟨⟨⟨Z304,Z4141,Z304,Z304⟩,Z1223,(R (R Z2219 u111 111) u123 123),Z3614⟩,⟨Z542,Z1423,(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z780,(R (R Z1631 u31 31) u64 64),(R u63 (R u55 Z2823 55) 63),(R Z3966 u79 79)⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),(R Z3123 u128 128),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4053 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1046,(R u98 Z1950 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z310,Z4146,Z310,Z310⟩,Z1228,Z2226,Z3619⟩,⟨(R Z559 u79 79),Z1430,Z2594,Z3878⟩,⟨Z786,(R Z1658 u128 128),(R u55 Z2860 55),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4072,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1103 82),Z2067,Z3333⟩,⟨⟨Z382,Z4163,Z382,Z382⟩,Z1282,(R Z2270 u112 112),Z3704⟩,⟨Z614,(R u95 Z1475 95),Z2679,Z3911⟩,⟨(R u18 (R u1 Z833 1) 18),Z1753,(R (R Z2933 u59 59) u61 61),(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4103 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u55 Z1148 55),(R u34 Z2122 34),Z3465⟩,⟨(R u1 Z421 1),(R u82 Z1329 82),Z2344,Z3773⟩,⟨Z694,Z1515,Z2745,Z3934⟩,⟨(R u82 Z910 82),Z1824,Z2989,Z4016⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4121,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1200,Z2166,Z3574⟩,⟨(R Z510 u66 66),Z1394,(R (R Z2459 u47 47) u64 64),Z3841⟩,⟨Z723,(R u127 (R u95 Z1592 95) 127),Z2794,Z3954⟩,⟨(R u18 Z971 18),(R (R Z1901 u97 97) u103 103),Z3071,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4058,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1064,(R Z1980 u47 47),Z3223⟩,⟨⟨Z318,Z4151,Z318,Z318⟩,Z1242,Z2231,Z3635⟩,⟨Z588,Z1437,(R u55 Z2613 55),(R Z3897 u79 79)⟩,⟨Z791,(R u34 Z1719 34),(R u55 Z2866 55),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4076,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1114 82),(R u109 Z2091 109),Z3372⟩,⟨⟨Z395,Z4167,Z395,Z395⟩,Z1288,(R u109 Z2311 109),Z3719⟩,⟨Z618,(R u95 Z1485 95),Z2690,Z3916⟩,⟨(R u82 (R u65 Z859 65) 82),Z1781,Z2946,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4108 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1161,(R u34 Z2135 34),Z3491⟩,⟨(R u65 Z440 65),Z1341,(R u109 Z2361 109),Z3799⟩,⟨Z703,Z1538,(R Z2751 u125 125),Z3938⟩,⟨Z917,(R u98 Z1829 98),Z2997,Z4020⟩⟩,⟨⟨⟨Z287,(R Z4134 u112 112),Z287,Z287⟩,Z1212,(R (R Z2195 u47 47) u59 59),Z3589⟩,⟨Z519,Z1400,Z2525,Z3859⟩,⟨(R (R Z747 u31 31) u47 47),Z1606,(R u63 (R u55 Z2808 55) 63),Z3958⟩,⟨(R u18 Z983 18),(R u34 Z1918 34),(R (R Z3096 u59 59) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4062,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1071,Z2019,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z332,Z4155,Z332,Z332⟩,Z1254,Z2242,Z3642⟩,⟨Z599,Z1441,(R (R Z2642 u119 119) u123 123),Z3901⟩,⟨Z797,(R u98 Z1736 98),Z2901,Z3982⟩⟩,⟨⟨⟨Z139,Z4081,Z139,Z139⟩,(R u82 Z1121 82),(R u109 Z2097 109),Z3412⟩,⟨Z401,(R u18 Z1302 18),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3756⟩,⟨(R Z643 u45 45),Z1502,Z2697,Z3922⟩,⟨(R u18 Z886 18),(R (R Z1795 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),Z4008⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4112 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1178 u119 119),(R u98 Z2151 98),Z3505⟩,⟨(R u65 Z449 65),(R (R Z1363 u31 31) u59 59),(R u109 Z2365 109),Z3817⟩,⟨Z714,Z1542,Z2776,Z3943⟩,⟨Z950,(R u98 Z1839 98),Z3004,Z4026⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4138 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1217,Z2211,Z3595⟩,⟨Z529,Z1407,(R u34 (R u18 Z2551 18) 34),Z3863⟩,⟨Z777,(R (R Z1628 u31 31) u64 64),(R u63 (R u55 Z2817 55) 63),(R Z3963 u79 79)⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4067 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1083 18),Z2056,Z3321⟩,⟨⟨Z353,Z4159,Z353,Z353⟩,Z1271,Z2258,Z3683⟩,⟨Z607,(R (R Z1470 u31 31) u61 61),Z2647,(R Z3906 u103 103)⟩,⟨Z820,(R u98 Z1742 98),(R (R Z2909 u119 119) u128 128),Z3986⟩⟩,⟨⟨⟨Z185,Z4093,Z185,Z185⟩,(R u55 Z1136 55),(R u109 Z2109 109),Z3456⟩,⟨Z405,(R u82 Z1322 82),Z2329,Z3762⟩,⟨(R u109 Z654 109),Z1509,(R u55 Z2713 55),Z3926⟩,⟨(R u82 Z903 82),(R u34 Z1810 34),Z2966,Z4012⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4117,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1190,(R u98 Z2158 98),Z3546⟩,⟨(R Z483 u2 2),(R u95 Z1368 95),Z2448,Z3833⟩,⟨Z719,Z1548,Z2787,Z3947⟩,⟨Z962,Z1852,Z3013,Z4030⟩⟩,⟨⟨⟨Z305,Z4142,Z305,Z305⟩,Z1224,(R (R Z2221 u111 111) u123 123),Z3615⟩,⟨Z547,Z1424,(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨Z781,(R u95 Z1633 95),(R u63 (R u55 Z2824 55) 63),(R Z3967 u79 79)⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),Z3177,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,(R u55 Z1964 55),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z314,Z4148,Z314,Z314⟩,Z1229,Z2228,Z3620⟩,⟨(R Z564 u79 79),Z1432,(R u55 Z2595 55),Z3879⟩,⟨Z787,(R u34 (R u1 Z1663 1) 34),(R u55 Z2862 55),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4073,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1107 82),Z2080,Z3337⟩,⟨⟨Z386,Z4164,Z386,Z386⟩,Z1283,(R Z2271 u112 112),Z3706⟩,⟨Z615,Z1478,Z2680,Z3913⟩,⟨(R u18 (R u1 Z836 1) 18),Z1763,(R (R Z2934 u59 59) u61 61),Z3995⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4105 u103 103) u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1150 u31 31),(R u34 Z2128 34),Z3467⟩,⟨(R u1 Z424 1),(R u82 Z1331 82),Z2345,Z3774⟩,⟨Z695,Z1516,(R (R Z2747 u119 119) u125 125),Z3935⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),Z2992,Z4017⟩⟩,⟨⟨⟨Z275,Z4122,Z275,Z275⟩,Z1202,Z2170,Z3575⟩,⟨Z512,Z1395,(R (R Z2460 u47 47) u64 64),Z3848⟩,⟨Z725,(R u127 (R u95 Z1594 95) 127),Z2795,Z3955⟩,⟨(R u18 Z972 18),Z1905,(R (R Z3092 u59 59) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1065,Z2011,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z320,Z4152,Z320,Z320⟩,Z1247,Z2233,Z3637⟩,⟨Z590,Z1438,Z2623,Z3898⟩,⟨Z792,(R u34 Z1723 34),(R u55 Z2869 55),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4077,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),Z2093,Z3385⟩,⟨Z398,(R u18 Z1290 18),(R u109 Z2320 109),Z3722⟩,⟨Z621,Z1490,Z2691,Z3917⟩,⟨(R u82 (R u65 Z862 65) 82),Z1782,Z2947,Z4005⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4109 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u95 Z1163 95),(R u34 Z2137 34),Z3495⟩,⟨(R u65 Z443 65),Z1344,(R u109 Z2362 109),Z3800⟩,⟨Z705,Z1539,(R (R Z2752 u119 119) u125 125),Z3939⟩,⟨Z934,(R u98 Z1836 98),Z2998,(R Z4022 u103 103)⟩⟩,⟨⟨⟨Z288,(R Z4135 u112 112),Z288,Z288⟩,Z1214,(R (R Z2196 u47 47) u59 59),Z3591⟩,⟨Z522,Z1401,(R Z2537 u97 97),Z3860⟩,⟨(R (R Z748 u31 31) u47 47),Z1617,(R u63 (R u55 Z2811 55) 63),Z3959⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),Z3111,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4063,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,Z2020,(R Z3229 u128 128)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4156,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1256,Z2252,Z3644⟩,⟨Z601,Z1442,(R Z2644 u123 123),Z3902⟩,⟨Z814,(R u98 Z1737 98),(R (R Z2906 u119 119) u128 128),Z3983⟩⟩,⟨⟨⟨Z141,(R Z4085 u112 112),Z141,Z141⟩,Z1126,(R u109 Z2102 109),Z3439⟩,⟨Z402,(R u18 Z1303 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3758⟩,⟨(R u109 Z651 109),Z1503,Z2699,Z3923⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R (R Z2961 u123 123) u125 125),Z4009⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4113 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,(R u98 Z2152 98),Z3521⟩,⟨(R u65 Z450 65),(R (R Z1364 u31 31) u59 59),Z2374,Z3823⟩,⟨Z716,Z1545,Z2781,Z3944⟩,⟨Z952,(R u98 Z1840 98),Z3007,Z4027⟩⟩,⟨⟨⟨Z300,(R Z4139 u112 112),Z300,Z300⟩,Z1218,(R (R Z2217 u111 111) u123 123),Z3596⟩,⟨Z530,Z1412,(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨Z778,(R (R Z1629 u31 31) u64 64),(R u63 (R u55 Z2820 55) 63),(R Z3964 u79 79)⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4068,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1088 18),(R (R Z2058 u103 103) u112 112),Z3325⟩,⟨⟨Z363,Z4160,Z363,Z363⟩,Z1274,Z2259,Z3684⟩,⟨Z611,(R (R Z1471 u31 31) u61 61),Z2652,Z3907⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2910 u119 119) u128 128),Z3987⟩⟩,⟨⟨⟨Z187,Z4095,Z187,Z187⟩,(R u55 Z1139 55),(R Z2114 u97 97),Z3460⟩,⟨(R u1 Z408 1),(R u82 Z1323 82),Z2341,Z3763⟩,⟨(R u109 Z663 109),Z1510,Z2732,(R Z3928 u103 103)⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),Z2969,Z4013⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4118,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1196,(R u98 Z2160 98),Z3547⟩,⟨Z486,Z1370,Z2450,Z3835⟩,⟨Z720,(R u127 (R u95 Z1583 95) 127),Z2788,(R Z3949 u103 103)⟩,⟨Z963,(R u109 Z1886 109),Z3015,Z4031⟩⟩,⟨⟨⟨Z307,Z4143,Z307,Z307⟩,Z1225,(R (R Z2222 u111 111) u123 123),Z3616⟩,⟨Z548,Z1427,(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨Z783,(R u95 Z1637 95),(R u63 (R u55 Z2826 55) 63),(R (R Z3969 u79 79) u103 103)⟩,⟨(R u82 Z1012 82),(R u98 Z1944 98),Z3196,Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
