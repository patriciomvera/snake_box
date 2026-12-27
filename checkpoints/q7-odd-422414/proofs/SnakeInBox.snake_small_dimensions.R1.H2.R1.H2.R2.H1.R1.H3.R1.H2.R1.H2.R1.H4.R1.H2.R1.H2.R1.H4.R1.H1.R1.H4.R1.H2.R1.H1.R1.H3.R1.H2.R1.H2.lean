import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2577759 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 96218677297294) (lf 1013430876934635680) (lf 1876142)) (node (lf 6420178585566483398790) (lf 8389107771) (lf 1990843) (lf 136353804124246)) (node (lf 101715094462601) (lf 14027432139) (lf 3318163) (lf 101715094462601)) (node (lf 6509830175) (lf 66526426882073) (lf 136349643374616) (lf 6509830175))) (node (node (lf 11208417415) (lf 12416622771) (lf 127558852821190) (lf 15704965174)) (node (lf 10403111059) (lf 1630403) (lf 3514795) (lf 1884389)) (node (lf 50031738724379) (lf 114912858316945) (lf 3342709) (lf 50031738724379)) (node (lf 1008894837821505688) (lf 136904298930329) (lf 133051376877596) (lf 1008894837821505688))) (node (node (lf 9597722763) (lf 100617327796375) (lf 1990771) (lf 1687619)) (node (lf 1237015) (lf 1468213065706651654) (lf 3359031) (lf 138555109113976)) (node (lf 8043618171440365453450) (lf 8929188018558074372242) (lf 1335440) (lf 8043618171440365453450)) (node (lf 1876149) (lf 53332555817037) (lf 15704768542) (lf 1876149))) (node (node (lf 87420906365067) (lf 136901614280857) (lf 66528305946681) (lf 16913031292)) (node (lf 118208171532435) (lf 15638077641) (lf 3547567) (lf 118208171532435)) (node (lf 1288047087694594062) (lf 1540279456911474710) (lf 85772107743256) (lf 1288047087694594062)) (node (lf 15637881001) (lf 139103322218653) (lf 1884323) (lf 15637881001)))) (node (node (node (lf 1597575) (lf 1466419) (lf 8929260084949279064226) (lf 16644423800)) (node (lf 114908697043081) (lf 103916399665309) (lf 2072701) (lf 15369715802)) (node (lf 119309428007061) (lf 15906513101) (lf 3490145) (lf 119309428007061)) (node (lf 6509830169) (lf 119311441764505) (lf 11678220316) (lf 6509830169))) (node (node (lf 92918464454791) (lf 16443187381) (lf 136904835915977) (lf 12482797626)) (node (lf 14161240211) (lf 630857) (lf 3359007) (lf 16643981413)) (node (lf 87421711769747) (lf 123709085556881) (lf 3424633) (lf 87421711769747)) (node (lf 1368227) (lf 9150593986187708924056) (lf 10940039198) (lf 1368227))) (node (node (lf 10403045515) (lf 100617260679318) (lf 1666395641519685682) (lf 14630469699)) (node (lf 47832447049751) (lf 118210990497927) (lf 3522871) (lf 47832447049751)) (node (lf 121506840682651) (lf 5973385237) (lf 1179715) (lf 121506840682651)) (node (lf 127005338443943) (lf 68725987057741) (lf 1425443) (lf 127005338443943))) (node (node (lf 96216999387271) (lf 1116994424494424216) (lf 206716306915384) (lf 1876174)) (node (lf 118209782210711) (lf 8560262142083443769480) (lf 3162443) (lf 118209782210711)) (node (lf 720663361889681550) (lf 119311441649815) (lf 100065759117336) (lf 720663361889681550)) (node (lf 96218878664843) (lf 9298154428528259072156) (lf 16643981347) (lf 96218878664843)))) (node (node (node (lf 1335443) (lf 102816485367955) (lf 1876195) (lf 13087719478)) (node (lf 936836693155233932) (lf 499769) (lf 208915598639164) (lf 136354072559706)) (node (lf 7969714099905612644488) (lf 114912858300559) (lf 3260771) (lf 7969714099905612644488)) (node (lf 88521357598865) (lf 136903762043081) (lf 13087506460) (lf 88521357598865))) (node (node (lf 756688309946753158) (lf 9002857885867424759956) (lf 15772442827) (lf 119859250413626)) (node (lf 86321931657363) (lf 1745091) (lf 3522847) (lf 1917158)) (node (lf 120407060603027) (lf 1728595) (lf 3391869) (lf 120407060603027)) (node (lf 160535408967714) (lf 1558296054712582170) (lf 10603749406) (lf 160535408967714))) (node (node (lf 13624369291) (lf 8120639543) (lf 68727597867123) (lf 1876163)) (node (lf 118207768879251) (lf 127008023044231) (lf 3506491) (lf 118207768879251)) (node (lf 6936696433977169445004) (lf 14295916693) (lf 14630912090) (lf 6936696433977169445004)) (node (lf 127005338427527) (lf 139103322218715) (lf 12483584058) (lf 127005338427527))) (node (node (lf 113811198713999) (lf 1414163272302936090) (lf 136905573990584) (lf 16644685944)) (node (lf 7896026205551489900690) (lf 129206509478091) (lf 3424599) (lf 7896026205551489900690)) (node (lf 87971601760398) (lf 118761685926038) (lf 13825671192) (lf 87971601760398)) (node (lf 129204361715851) (lf 193520556802080) (lf 12483674170) (lf 129204361715851)))) (node (node (node (lf 9597689991) (lf 8929043885775664726162) (lf 128108608643271) (lf 123157516910646)) (node (lf 1812127763) (lf 581699) (lf 3293443) (lf 15705309280)) (node (lf 7969822190145161560200) (lf 114363102478478) (lf 3391859) (lf 7969822190145161560200)) (node (lf 123705863938201) (lf 123709622493337) (lf 123155772080156) (lf 123705863938201))) (node (node (lf 5033287691) (lf 1396146674501730326) (lf 1062978719843958954) (lf 15704997946)) (node (lf 117110136316053) (lf 1745101) (lf 3326245) (lf 16242262130)) (node (lf 102815008776331) (lf 118211795902611) (lf 3383707) (lf 102815008776331)) (node (lf 1482921) (lf 120410684874907) (lf 119857371365406) (lf 1482921))) (node (node (lf 95118293082253) (lf 101717107974297) (lf 139104933028053) (lf 1917123)) (node (lf 100615582834823) (lf 14564270279) (lf 3408193) (lf 100615582834823)) (node (lf 8117414155484147122316) (lf 16443482325) (lf 1917072) (lf 8117414155484147122316)) (node (lf 8486322024707295297670) (lf 139103322218709) (lf 14362632278) (lf 8486322024707295297670))) (node (node (lf 96217938911367) (lf 846779546229620890) (lf 2072795) (lf 15369683030)) (node (lf 1253401) (lf 129206509461643) (lf 3391835) (lf 1253401)) (node (lf 2214846493) (lf 53332287348821) (lf 15369175064) (lf 2214846493)) (node (lf 12684992653) (lf 1013430876934635680) (lf 14362722390) (lf 12684992653))))) (node (node (node (node (lf 1138823) (lf 11745443982) (lf 1859683) (lf 1884334)) (node (lf 114908697059469) (lf 68723570860061) (lf 1925339) (lf 138552827412566)) (node (lf 119307280507017) (lf 14832738507) (lf 3375457) (lf 119307280507017)) (node (lf 2214830105) (lf 66526963769369) (lf 138548666662936) (lf 2214830105))) (node (node (lf 13355901063) (lf 16443154611) (lf 127558852821158) (lf 133053121708086)) (node (lf 12013723795) (lf 1663171) (lf 3547567) (lf 1917029)) (node (lf 50031738740763) (lf 123709085573321) (lf 3252619) (lf 50031738740763)) (node (lf 352291) (lf 136903761928345) (lf 136349911810076) (lf 352291))) (node (node (lf 10403029131) (lf 101167352135846) (lf 64329148424243) (lf 1687747)) (node (lf 30238650343447) (lf 118211393167559) (lf 3408183) (lf 30238650343447)) (node (lf 8043618172539877081226) (lf 8929206032956583854226) (lf 1425552) (lf 8043618172539877081226)) (node (lf 1026919682631073954) (lf 68725987057755) (lf 133051511095326) (lf 1026919682631073954))) (node (node (lf 96216999387275) (lf 136901614182553) (lf 206716307144792) (lf 14362984534)) (node (lf 118209782145171) (lf 14027399305) (lf 3178821) (lf 118209782145171)) (node (lf 1288047087694561294) (lf 1540279456911376406) (lf 86871619387416) (lf 1288047087694561294)) (node (lf 1400875) (lf 139103053717661) (lf 1916963) (lf 1400875)))) (node (node (node (lf 1204363) (lf 63225878470707) (lf 8929278099347788546210) (lf 16912859260)) (node (lf 114909770817673) (lf 103916399599773) (lf 208915598835804) (lf 15436824666)) (node (lf 101715631349897) (lf 14027432077) (lf 3514795) (lf 101715631349897)) (node (lf 88521357631641) (lf 123709622509769) (lf 100066027552796) (lf 88521357631641))) (node (node (lf 110511187370119) (lf 12685058197) (lf 136904835915945) (lf 13087752250)) (node (lf 14161436819) (lf 11953940565911115726914) (lf 3408159) (lf 16644874360)) (node (lf 87421711769739) (lf 123709085524113) (lf 3449251) (lf 87421711769739)) (node (lf 1400995) (lf 1794139) (lf 11678236702) (lf 1400995))) (node (node (lf 11476787339) (lf 1515577) (lf 1666395090623021106) (lf 14631329882)) (node (lf 47832446984199) (lf 127008023109831) (lf 3359035) (lf 47832446984199)) (node (lf 121506572230805) (lf 14564368595) (lf 1597584) (lf 121506572230805)) (node (lf 127005875314855) (lf 68725987057693) (lf 1425571) (lf 127005875314855))) (node (node (lf 113809185431687) (lf 1531963) (lf 136904835801273) (lf 1884366)) (node (lf 118209782145159) (lf 1663051) (lf 3342667) (lf 118209782145159)) (node (lf 720663361889681550) (lf 118211661586583) (lf 102264782405656) (lf 720663361889681550)) (node (lf 129204361732267) (lf 1843297) (lf 16644333688) (lf 129204361732267)))) (node (node (node (lf 1597587) (lf 102816619585683) (lf 1908965) (lf 13825916982)) (node (lf 936836693155233928) (lf 499745) (lf 16980549853) (lf 138553095848026)) (node (lf 7969822190145161576596) (lf 114912858267791) (lf 3309923) (lf 7969822190145161576596)) (node (lf 123705863954585) (lf 119311441666201) (lf 13825703964) (lf 123705863954585))) (node (node (lf 900812294115631238) (lf 1499191) (lf 15772442795) (lf 123157785346106)) (node (lf 99516339626131) (lf 1679561) (lf 3178789) (lf 16242229362)) (node (lf 102814874558603) (lf 63228026216531) (lf 3416479) (lf 102814874558603)) (node (lf 1384611) (lf 1558295504352788506) (lf 13087522846) (lf 1384611))) (node (node (lf 13624500363) (lf 66524279136281) (lf 68727329415221) (lf 1884227)) (node (lf 87421443301511) (lf 8486430125394151096454) (lf 3522875) (lf 87421443301511)) (node (lf 8117288054694580748428) (lf 14832836821) (lf 15033565280) (lf 8117288054694580748428)) (node (lf 127005875298439) (lf 123709890977949) (lf 1335363) (lf 127005875298439))) (node (node (lf 96217938911371) (lf 1414162721943142426) (lf 136904768684216) (lf 16913121404)) (node (lf 7896026202252887867526) (lf 113813212455051) (lf 3490135) (lf 7896026202252887867526)) (node (lf 87421510402190) (lf 118761685827734) (lf 117657945423896) (lf 87421510402190)) (node (lf 8633913991695816810658) (lf 193520556769312) (lf 1425475) (lf 8633913991695816810658)))) (node (node (node (lf 10134610055) (lf 8929061900174174208146) (lf 128108608643239) (lf 12214640694)) (node (lf 3422773267) (lf 614467) (lf 3326211) (lf 133055940280416)) (node (lf 1269787) (lf 114363102445710) (lf 3424627) (lf 1269787)) (node (lf 123705863938193) (lf 136903762026649) (lf 15369207836) (lf 123705863938193))) (node (node (lf 2885902347) (lf 1396146124410372118) (lf 130307900154029) (lf 133053390143546)) (node (lf 117110136348821) (lf 1876173) (lf 3244331) (lf 16644915320)) (node (lf 120407194820747) (lf 133605361377491) (lf 10201727000) (lf 120407194820747)) (node (lf 1876137) (lf 990912328639266970) (lf 123155906297886) (lf 1876137))) (node (node (lf 112710479126669) (lf 136901614297269) (lf 136905641074869) (lf 16241942642)) (node (lf 118207768879239) (lf 15638012103) (lf 3440961) (lf 118207768879239)) (node (lf 8117414157133615890572) (lf 14832803989) (lf 16241524850) (lf 8117414157133615890572)) (node (lf 12416524455) (lf 123709890928797) (lf 14630469667) (lf 12416524455))) (node (node (lf 113810124955783) (lf 1548349) (lf 2072763) (lf 15436791894)) (node (lf 48932092846101) (lf 8634058123378647646346) (lf 3440987) (lf 48932092846101)) (node (lf 53328528793629) (lf 53332287348809) (lf 15436283928) (lf 53328528793629)) (node (lf 96218744414351) (lf 123709823844512) (lf 14631157850) (lf 96218744414351))))) (node (node (node (node (lf 1204359) (lf 11745411214) (lf 1594329250314862626) (lf 1917102)) (node (lf 88520417992841) (lf 8389107765) (lf 1925307) (lf 123159932829786)) (node (lf 119309428007063) (lf 13758980237) (lf 3408225) (lf 119309428007063)) (node (lf 53328528777241) (lf 123709622509781) (lf 86871887822876) (lf 53328528777241))) (node (node (lf 13356032135) (lf 12685090997) (lf 127558852591782) (lf 136351656640566)) (node (lf 14161207443) (lf 1728707) (lf 3277077) (lf 1917157)) (node (lf 50031738707987) (lf 114912858284177) (lf 3375481) (lf 50031738707987)) (node (lf 417827) (lf 8265118743802991411352) (lf 138548935098396) (lf 417827))) (node (node (lf 11476770955) (lf 101167352135830) (lf 1666395641519816786) (lf 14362001475)) (node (lf 47830836387863) (lf 127007486189767) (lf 3424567) (lf 47830836387863)) (node (lf 1286173) (lf 8929206034056095482002) (lf 12214992950) (lf 1286173)) (node (lf 1368103) (lf 53332555816989) (lf 136350046027806) (lf 1368103))) (node (node (lf 113809185431691) (lf 833265998702641304) (lf 206716307144760) (lf 14631419994)) (node (lf 100615985488007) (lf 15638143177) (lf 3342661) (lf 100615985488007)) (node (lf 1288046537603203086) (lf 1540278906820018198) (lf 10939990040) (lf 1288046537603203086)) (node (lf 163830118498314) (lf 139103053652125) (lf 1917091) (lf 163830118498314)))) (node (node (node (lf 1335435) (lf 92484965266054652776169490) (lf 827491) (lf 102266795671606)) (node (lf 720655664502898824) (lf 139100905971869) (lf 208915598835772) (lf 15705260122)) (node (lf 119309428007049) (lf 15906611405) (lf 3539297) (lf 119309428007049)) (node (lf 88521357631633) (lf 136904298930391) (lf 102265050841116) (lf 88521357631633))) (node (node (lf 92919001391241) (lf 16443220149) (lf 1049465172316979368) (lf 13825949754)) (node (lf 7748434236364146507923) (lf 1646787) (lf 3440927) (lf 16912449637)) (node (lf 120407194837147) (lf 941365585509941392) (lf 3187075) (lf 120407194837147)) (node (lf 1466531) (lf 1558296054712647754) (lf 100066161770526) (lf 1466531))) (node (node (lf 13624270987) (lf 3825655861) (lf 1099011914909499570) (lf 15033172035)) (node (lf 87421443301523) (lf 118211393151111) (lf 3391803) (lf 87421443301523)) (node (lf 121506572230797) (lf 14832804051) (lf 1687696) (lf 121506572230797)) (node (lf 100617059360903) (lf 123709890978005) (lf 12214255651) (lf 100617059360903))) (node (node (lf 96217938927759) (lf 1414163272303001642) (lf 136905574121688) (lf 1917134)) (node (lf 6715326495144419672198) (lf 1486229663507824650) (lf 3359063) (lf 6715326495144419672198)) (node (lf 87971601793174) (lf 118761685926086) (lf 10201096216) (lf 87971601793174)) (node (lf 102816082649227) (lf 193520556802136) (lf 16912769148) (lf 102816082649227)))) (node (node (node (lf 873787397950750854) (lf 133602945163411) (lf 1941733) (lf 117659958689846)) (node (lf 936836693155217544) (lf 175925887434784) (lf 1139544861982818492) (lf 15369764960)) (node (lf 7969822186296669536392) (lf 114363102478534) (lf 3285391) (lf 7969822186296669536392)) (node (lf 123705863954577) (lf 136903762043033) (lf 117658213859356) (lf 123705863954577))) (node (node (lf 900812294652502150) (lf 1396146674501828646) (lf 129207851638955) (lf 15369453626)) (node (lf 99516339658901) (lf 1745097) (lf 3227941) (lf 16644882552)) (node (lf 102815008776339) (lf 120410953392339) (lf 3441021) (lf 102815008776339)) (node (lf 1417379) (lf 14832853203) (lf 13825720350) (lf 1417379))) (node (node (lf 86321394720907) (lf 8120639541) (lf 112434676557187076642734132) (lf 1884355)) (node (lf 100615985504407) (lf 8486466154191170060422) (lf 3350935) (lf 100615985504407)) (node (lf 8117414157133615939732) (lf 16443449557) (lf 1876112) (lf 8117414157133615939732)) (node (lf 6715398561535624495238) (lf 121510733455517) (lf 1597603) (lf 6715398561535624495238))) (node (node (lf 113810124955787) (lf 12550824107) (lf 2072819) (lf 119861129461846)) (node (lf 7896026205551489900678) (lf 129207314800843) (lf 3539287) (lf 7896026205551489900678)) (node (lf 1318945) (lf 118211594469526) (lf 119856968712216) (lf 1318945)) (node (lf 8633913990596238000266) (lf 123709890961617) (lf 1597614) (lf 8633913990596238000266)))) (node (node (node (lf 11208351879) (lf 4094107701) (lf 128108608413863) (lf 15369420854)) (node (lf 10134659219) (lf 680003) (lf 3350935) (lf 136354475212896)) (node (lf 32437673631771) (lf 113813011087502) (lf 3506547) (lf 32437673631771)) (node (lf 123705863905425) (lf 136904298930377) (lf 15436316700) (lf 123705863905425))) (node (node (lf 5033385995) (lf 101717107957911) (lf 1067481769849749676) (lf 136351925076026)) (node (lf 954862087250813074) (lf 1026937276964864194) (lf 3326251) (lf 16913350780)) (node (lf 8043618172539944263826) (lf 8929206034056162730178) (lf 10470162460) (lf 8043618172539944263826)) (node (lf 1482925) (lf 1810525) (lf 15369224222) (lf 1482925))) (node (node (lf 918828891648401546) (lf 136901614297257) (lf 9298262528114529304756) (lf 16643981379)) (node (lf 118209782161559) (lf 13490512009) (lf 3506497) (lf 118209782161559)) (node (lf 1302559) (lf 1761367) (lf 16644178040) (lf 1302559)) (node (lf 15637749927) (lf 139103322218701) (lf 14631067738) (lf 15637749927))) (node (node (lf 113811198697607) (lf 4094124085) (lf 1990891) (lf 15705227350)) (node (lf 101715631349911) (lf 1679437) (lf 3490139) (lf 101715631349911)) (node (lf 2214846489) (lf 66526963769431) (lf 15704719384) (lf 2214846489)) (node (lf 96218677297294) (lf 123709823778976) (lf 15033811040) (lf 96218677297294))))) (node (node (node (node (lf 1335431) (lf 96218677297294) (lf 133606435250403) (lf 16241770610)) (node (lf 114908697059465) (lf 8389107741) (lf 1794235) (lf 14630559834)) (node (lf 119307280490633) (lf 14832771277) (lf 3440993) (lf 119307280490633)) (node (lf 6509830173) (lf 136903762043093) (lf 10940022812) (lf 6509830173))) (node (node (lf 84122371432583) (lf 12416622741) (lf 127008761233574) (lf 138550679928886)) (node (lf 12013756563) (lf 1859779) (lf 3522845) (lf 16242221170)) (node (lf 50031738707979) (lf 123709085573265) (lf 3408249) (lf 50031738707979)) (node (lf 811043) (lf 9150562459341049888920) (lf 10603487262) (lf 811043))) (node (node (lf 13624254603) (lf 101167352037526) (lf 1666395641519816754) (lf 14362894422)) (node (lf 47832447000599) (lf 127008023060679) (lf 3506487) (lf 47832447000599)) (node (lf 85837127663781805736280084) (lf 7852433491) (lf 12483428410) (lf 85837127663781805736280084)) (node (lf 100617059377319) (lf 68725718605853) (lf 138549069316126) (lf 100617059377319))) (node (node (lf 87420906365063) (lf 1116994424628740264) (lf 1693419988130136120) (lf 15034073184)) (node (lf 118208171532423) (lf 14564270217) (lf 3342663) (lf 118208171532423)) (node (lf 88521357582479) (lf 119311441748119) (lf 11678187544) (lf 88521357582479)) (node (lf 102816082665643) (lf 9298167940976811344076) (lf 16241680498) (lf 102816082665643)))) (node (node (node (lf 1597579) (lf 100617462112403) (lf 958565) (lf 12214362166)) (node (lf 7674566190327676371080) (lf 139100905906333) (lf 1711436585662906428) (lf 133055537627226)) (node (lf 6789122479188201341064) (lf 14832738445) (lf 3162467) (lf 6789122479188201341064)) (node (lf 123705863954589) (lf 123709622509721) (lf 10469531676) (lf 123705863954589))) (node (node (lf 110511187435657) (lf 16443154581) (lf 1117020815994978472) (lf 117660227125306)) (node (lf 10182981059645284720658) (lf 1679555) (lf 3490079) (lf 16913309820)) (node (lf 102814874558611) (lf 1008921229187940496) (lf 3375485) (lf 102814874558611)) (node (lf 1859747) (lf 1558296054712647706) (lf 102265185058846) (lf 1859747))) (node (node (lf 11476885643) (lf 3825655833) (lf 2007157) (lf 15033983072)) (node (lf 100615582834835) (lf 127007486173319) (lf 3440955) (lf 100615582834835)) (node (lf 121506572181645) (lf 16443416787) (lf 14362476630) (lf 121506572181645)) (node (lf 127005875364007) (lf 123709890977997) (lf 12215148598) (lf 127005875364007))) (node (node (lf 113810124972175) (lf 1414163272303001626) (lf 136905574121656) (lf 16242032754)) (node (lf 7895918115861830975622) (lf 120410416455883) (lf 3408215) (lf 7895918115861830975622)) (node (lf 87971601793166) (lf 972895731106496662) (lf 13087473688) (lf 87971601793166)) (node (lf 129205167055019) (lf 1585320401323098144) (lf 12215238710) (lf 129205167055019)))) (node (node (node (lf 4764917767) (lf 6863008549520194945170) (lf 2007269) (lf 119858981978166)) (node (lf 5570207763) (lf 1597507) (lf 3162371) (lf 15436873824)) (node (lf 7969822190145161576584) (lf 936862535504150670) (lf 3359091) (lf 7969822190145161576584)) (node (lf 88521223381137) (lf 136904298930389) (lf 119857237147676) (lf 88521223381137))) (node (node (lf 2885804043) (lf 1396146674501828630) (lf 15772246187) (lf 15436562490)) (node (lf 117108525703317) (lf 1876169) (lf 3260709) (lf 16913318012)) (node (lf 120407194820755) (lf 133605092925651) (lf 3539325) (lf 120407194820755)) (node (lf 1482915) (lf 14698569931) (lf 117658348077086) (lf 1482915))) (node (node (lf 112709673787531) (lf 8120639513) (lf 136905641320661) (lf 1916995)) (node (lf 118208171548823) (lf 14027399367) (lf 3375425) (lf 118208171548823)) (node (lf 8117414157133615939724) (lf 14564368533) (lf 1884304) (lf 8117414157133615939724)) (node (lf 8486322021408760414342) (lf 121510733389981) (lf 1687715) (lf 8486322021408760414342))) (node (node (lf 113811198697611) (lf 12550758555) (lf 2072811) (lf 123159664394326)) (node (lf 7896026205551422750854) (lf 120410416439435) (lf 3359067) (lf 7896026205551422750854)) (node (lf 18144022470681) (lf 1777753) (lf 123155503644696) (lf 18144022470681)) (node (lf 12684992683) (lf 123709823844560) (lf 1687726) (lf 12684992683)))) (node (node (node (lf 13355835527) (lf 3825639445) (lf 127008828350631) (lf 15436529718)) (node (lf 10403094675) (lf 811075) (lf 3449251) (lf 138553498501216)) (node (lf 50029859676187) (lf 123709085573325) (lf 3539315) (lf 50029859676187)) (node (lf 725166411895472272) (lf 123709622395033) (lf 15704752156) (lf 725166411895472272))) (node (node (lf 5033517067) (lf 101717107859607) (lf 1135037413527748780) (lf 138550948364346)) (node (lf 954862087519248530) (lf 1630279) (lf 3277107) (lf 138554706460786)) (node (lf 8043618172539944263818) (lf 8043744303020015894674) (lf 10604380190) (lf 8043618172539944263818)) (node (lf 1876141) (lf 53332555817045) (lf 15436333086) (lf 1876141))) (node (node (lf 1171471) (lf 136901614297241) (lf 2039929) (lf 16644595832)) (node (lf 100615985488019) (lf 14564335817) (lf 3522881) (lf 100615985488019)) (node (lf 1288047087694594070) (lf 1540279456911474758) (lf 16912613500) (lf 1288047087694594070)) (node (lf 12416524425) (lf 123709890863261) (lf 15033720928) (lf 12416524425))) (node (node (lf 113811198828687) (lf 4094124061) (lf 1990875) (lf 133055269191766)) (node (lf 119307817394327) (lf 6241755211) (lf 3539291) (lf 119307817394327)) (node (lf 53328528793625) (lf 53332287348761) (lf 133051108442136) (lf 53328528793625)) (node (lf 11745444006) (lf 123709555343520) (lf 1425509) (lf 11745444006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b0e30180710aad 0xc62362c2df0579 0x12a2363c31d05ae 0x1b2626b84a98a72) (w 0xc842a146cb82be 0x1b3e1c1857a8d9b 0xc62368c12302bd 0x1b5603886d38642)) (q (w 0x1a5a26fc4a309bd 0x14a2367c6b50d9e 0x1b5e26d85298a56 0x48c31946d988ca) (w 0x1b761c982bc8db7 0x149236fc4a90a05 0x14e426546e18a72 0x1b8637084c08997))) (q (q (w 0xc6a371c1dd085d 0xc0436246e58036 0xaf2374c31b0dcf 0x12c2375c321064a) (w 0x7bc10344b18946 0x1bbe03f82028ddb 0xdca378c07f0409 0x48c0b046f381b6)) (q (w 0x1ba6374831c8deb 0xc6a37bc1810aa5 0x6540b846f9864e 0x5fc06181628df7) (w 0x85e11082168dfb 0x167a37fc4cb09ad 0x1c062cb859305ea 0xffa381c1cf0845)))) (q (q (q (w 0x14cc2824705873e 0x35c0b847078a62 0x1c2e06b816c8e13 0x35c386c07f0cc5) (w 0x5ba387c16d02de 0x176400a471180fe 0x1fc30947138c8e 0x142c28447158bde)) (q (w 0x131238bc4dd0a13 0x1b7c1f8449f893e 0x14c429984d8898b 0x13de29c84f68e33) (w 0x1284268471b8a06 0x133629984cc8e3b 0x1c7427e471f8956 0x192c2ee80148e3b))) (q (q (w 0x1c8627b852e8bbb 0x19862f686610029 0x177e2ef864f0029 0x174631585d10029) (w 0x12da391c1290256 0x2bc0d884a50a2a 0xf6419182bc815f 0x12961fd83ff07ba)) (q (w 0xff225bc2cb0629 0xe6415e83dd063e 0xaf2392c4a5073e 0x1b72393c3dd07b2) (w 0x1c9433246dd8712 0x17f2394c64b0d12 0x4f2395c66700fe 0xaf209ec13f0016))))) (q (q (q (q (w 0x14e4260413f863e 0x1b5e36b84668983 0x131a396c4c109ad 0x14ac278472f8942) (w 0xd8c398c4ad09e3 0x13b629c84ec8e67 0x127c25647358a4a 0x18442e78014895b)) (q (w 0x185412886808b9f 0x1ce60e782488e6f 0x186430a837d0c49 0x14c629985308e77) (w 0x11c2250c4a1095d 0x94434e44af872a 0x1d40b7473d8c32 0x19e42ec81c28e7f))) (q (q (w 0x138e27182aa8bb3 0x17b635785ed0385 0x12760d8849d0971 0x5b225cc07302dd) (w 0x6b41244741819a 0x7bc0ff47438352 0x1d1e03981728e8b 0xa941ba47498272)) (q (w 0x1fc0b9474b8542 0x1d3e26684c28e9b 0x5b23a8c23b04de 0x73c1024753826e) (w 0x1d5e29984f88eab 0xc0c1fe475989de 0x1d6e03f831f0632 0xaf23aec2a105a9)))) (q (q (q (w 0xff418a82a30606 0x73c103475f863e 0xa0413f85a48ec3 0x18dc13f859c8ec7) (w 0x1624143860a8ecb 0xa8415384268ecf 0x172c2fa80148ed3 0x1d2c3a180148ed7)) (q (w 0x190c2eb80148e87 0x166408f86848baf 0x1dbe0f682028edb 0x10ec21c477180ee) (w 0xdc221dc2f103d6 0x1dd61c487738672 0x1dde209841708dd 0x1de606782130489))) (q (q (w 0x1dee2fc837d0c11 0x166434f83c70d09 0xad415c832e8efb 0x1e06167831a8eff) (w 0x133c28dc52b0a35 0x145e29c85168a57 0x1c429f453989ae 0xa84152836e8f07)) (q (w 0x123c38c82948f0b 0x146429984c28e33 0x1e260f082e88f0f 0x1e2e07380e10029) (w 0x9ba3c6c1e70405 0x125a3c7c2950dfe 0x6c400084b30a5a 0x1e4622885c4892f)))))) (q (q (q (q (q (w 0x171a28cc5330a31 0xb5c3ae47918f22 0x1e56011831a8f27 0x177a3cbc4510891) (w 0x1b842344799826e 0x1e4c18c46e18472 0x9442c04793863a 0x128c269479b849e)) (q (w 0x134e12886708947 0x10260d784110811 0x5c23cec4cb0a5d 0xbd418e479f80f6) (w 0x1e8e3a782348f43 0x112a3d2c2510cbd 0x7dc10147a78416 0x1ea6105826e83ef))) (q (q (w 0x150a3d5c34f0681 0x13a23d6c07f00de 0x114433944e98a5a 0x1ec6165831c8f5f) (w 0xaf21e7c3cf0579 0x1fc18c47b386a6 0xd561aa82bc8f6b 0x1ede1c2838b0579)) (q (w 0xff23dcc2cd06e9 0xe7415e47bb831e 0x1efe1a682bc8f7b 0x11b4239822908b9) (w 0x1f0e1e683ce8f83 0x10b23e2c38108cd 0x1f1e236847103c2 0x4fa3e4c1f1040d)))) (q (q (q (w 0x1fc18e413f8646 0x15bc2b280148f97 0xdc41a683fa8acb 0x6ce0d980148f9b) (w 0x1f3e23684170f81 0xfea3e8c06102dd 0xe9c3e9c3ff060e 0xfea3eac2b30572)) (q (w 0x16523ebc3fd05be 0x1bca3ecc6750242 0xbd418a46f38dba 0x11b40f084708fb7) (w 0x1f7e39883608fbb 0x9123f0c0c502bd 0x14cc25547e3841e 0x1f961c683708a67))) (q (q (w 0x1f9e11b84ad02c5 0xa523f4c2870529 0x66c19646d78dae 0xae415a83f707f6) (w 0x13e629984f88fd7 0x14ce09183b10da2 0x1fb61cf83990579 0x70a3dec3970f79)) (q (w 0x7440e4801503d2 0x1b7e36f83f28fdf 0xd23f8c11d02bd 0x1fce04a80910032) (w 0xc623fac2cb06e9 0xfba3fbc0510092 0x13aa3fcc3af0e36 0x4176849b09aa))))) (q (q (q (q (w 0x1ff60c881708ff7 0xa4e1f882930921 0x5a23ffc12d02dd 0x13ca400c0610322) (w 0x12b411b472f8e5e 0xd8439881629007 0x201e36f815e900b 0x159a399c73302bd)) (q (w 0x6042d5480982fe 0xaae27282aa9017 0x150a272c0650a85 0x142c279480d864e) (w 0x132627084c889e7 0x203e1b6802306e1 0x204618c801f0629 0x9ba409c01b0639))) (q (q (w 0xb4c1b648158506 0x1bc2d54817901e 0xc5440882d49033 0x150c037880a85ab) (w 0x20461c687c69017 0x57a40dc71b07e1 0xc241fb481d8192 0x72c211430d861a)) (q (w 0x20861678426903f 0x1b8e21086e3084d 0x344404c8090b55 0x17d42e580150f16) (w 0x1e2e0ee842c8b97 0x150a411c44f091d 0x3741d448258336 0x11c21d4c36d06ea)))) (q (q (q (w 0x142c27e48278736 0x142e064823689fb 0xffa414c80b0631 0xdb2415c3fd06a6) (w 0x1e74247482d8596 0x10261538408905f 0x75210dc1ad0435 0x6a40ec41d58352)) (q (w 0xcfe152833e83b3 0x102a22ec41708b9 0x6b410c440b835e 0xd0e15283428433) (w 0x7d20f9c1ab03e5 0xa9419e41f58356 0xd061528340867b 0x75a1a2c2a50689))) (q (q (w 0xa8416941d78352 0xbee15182fa85a7 0x19aa21ec4150879 0xa8c37348318d86) (w 0x10b6209842c8dcf 0x10fa217c413085d 0x6b410b443f882a 0x1eae15287aa842f)) (q (w 0xbb20f2c1a303c9 0x103c22a42ed8536 0x6960d2820c881f 0x1012106c2990581) (w 0x3443ba41a7834e 0x101603987c88583 0x1fba22ac3db0fd5 0xa6c3fd47758356))))))) (q (q (q (q (q (q (w 0x1d7e159875e8f93 0x224cc4990001 0x12cc0d840018936 0x6c625a81b08937) (w 0x143a253c4e1094d 0x148c0d844b38a5a 0x12d628a85108363 0x12f224cc5010931)) (q (w 0x135400044bd89aa 0x6a60d480148003 0x520dbc1b70029 0x6ac00a41af835e) (w 0x6b60d680148357 0x520dac1b50029 0x16a400a44d58ba6 0x14062f0801489c3))) (q (q (w 0x52287c5e70029 0x17ac00a45118b0e 0x148e2f280148a2b 0x70a00ac5410029) (w 0x340e14007800e 0x4600881c2801b 0x69a0e1c5d50385 0x102a0d3c40d053e)) (q (w 0xa9c0d7440b8822 0x135614b84d4835f 0x13820e1c6510385 0x195428044e18b66) (w 0x143e32d850e8a03 0x1452288c5910a21 0x196429145158cbe 0x562a580148a47)))) (q (q (q (w 0xc5215dc2bb0ebd 0x48440a452d857e 0x85e11e82168a83 0x16222c3c27f0529) (w 0xef41ef83af0242 0x174e12b87e88b53 0xd822eac47d0c09 0x20722f0c4670e6a)) (q (w 0x13417d45e5823e 0xec22f3c31b062a 0xf1c09084910e42 0x95c14a45eb8506) (w 0x8ac05e46518502 0x5b40a98157013a 0xca40cd83fc813b 0x16c04840bd87be))) (q (q (w 0x44003876a8ebf 0x140a047eb801a 0x38c075876a8fdf 0x205639083ae8ff7) (w 0x17e4419c82d0bed 0x178606385e0906b 0x123a41bc52f0921 0x20561418121102a)) (q (w 0x17c441cc4850c09 0x114419988151077 0xef430188350c12 0xd341a985d50c0e) (w 0xf342fd83db0b12 0x180415e83d90c16 0x13dc41b48358bea 0x17c41418121075e))))) (q (q (q (q (w 0x182c1de88390666 0xf6c1ec85f90b12 0x175430383cd0bf6 0x20e62fa8601057a) (w 0x123c2a08443075d 0x180441987c6907b 0xd6441a834d1072 0x17d430082bd06a6)) (q (w 0x137c2e985669067 0x123c2a18537033a 0x5d422883c7050e 0x20d606383608ba7) (w 0x178241cc01d0351 0x1343b545e184a6 0x21060338170907f 0x1f82421c1930e11))) (q (q (w 0x1f7e2d580c50fbe 0xfdc3f0c80d0bed 0x120c302480d9066 0x2052423c5fb108b) (w 0x1f841fe4815878e 0x47c3ef47e19066 0x20940ca85890b56 0x1f7e19981750a86)) (q (w 0x1b5a412c5310919 0x182c22882570502 0x17ec24384790be2 0x159c3f081750fbe) (w 0xddc1c283990bf2 0x17d430082bd101a 0x1f7e2ea86070c12 0x1f861e381211079)))) (q (q (q (w 0x180415e83971019 0xeba3efc7df0bea 0x119a406c11f078e 0x146c27d483384ae) (w 0x1fae30087ea907b 0xaf2424c0d706e1 0xd0a1f1c3e307ca 0xf961b9836d014a)) (q (w 0x172c07380db1011 0x202638383ee8b97 0x1c5e14a871707dd 0x108a425c4830bf5) (w 0xdca426c42705b6 0x13140af484f85a2 0x21460538244898b 0xb5e15a82d707c9))) (q (q (w 0xb1e15a82c707c9 0xf5e1eb83d50579 0x6c60d884bb03c9 0x108c210802503a9) (w 0x91c110821a8977 0x3940e982218492 0x214e070876a83a7 0xaf2373c34b0dcd)) (q (w 0x108242ac391070e 0x3ac42748578852 0xe8c1cd82bc909f 0x21661ac87c08747) (w 0x1b161a983070d89 0x1f0242dc2810529 0x92242ec2b505c2 0x1164236485f8426)))))) (q (q (q (q (q (w 0xad415c87de90c3 0x10b40dc845c90c7 0x117620d8246885b 0xec2432c4770c15) (w 0x11ac22e48678e36 0x21a612f847088bb 0x180a296c2eb0a59 0x21b6178886b896e)) (q (w 0x21b23f0c2830fc1 0x18042fa88550d9a 0x6340b746cd8bee 0x14b41d6486f80de) (w 0x14b627684f706be 0x415484e70419 0x26401e80018f92 0xd841d683af002e))) (q (q (w 0x13b427b820d86be 0xaa619983ed0a06 0x17242f986cd0bf2 0x139e425860706ee) (w 0x1812366c2cb0841 0x1812273c5fd09ce 0x26400047c988ee 0x214e42985aa8003)) (q (w 0x752438c86b0bed 0xc6c213801b0ff6 0x180c165842b06e6 0x1814438843105f2) (w 0x1b941b947fb8bee 0x20b430146e5859a 0x1fec23687c1069e 0x1fee3e485f70c02)))) (q (q (q (w 0x1daa438c0650639 0x206a3b5c06b00ca 0xbac17c83ad0b96 0xce43bf876b063a) (w 0xb2c19883e506e6 0x180c1d585fd105a 0x17dc27387fb0c0a 0x138c27482ec8757)) (q (w 0x17bc065849689d3 0x113c229847104be 0xafc1b2848b0132 0xbac01e8567062a) (w 0x14c41d683af06fe 0x141427684f70a5a 0x17242f985ff0a06 0x16aa04cc3330bee))) (q (q (w 0x5d40c0880b02de 0x13dc297829288a7 0xeb417588288527 0xccc2fb83f10526) (w 0x204cc8650132 0xf41af8361002e 0x65c02c81508003 0x9843f58767016e)) (q (w 0x113c13d84710fba 0xaf4197848b0922 0xdfc274856705fa 0xf4000837b06f2) (w 0x14c41d683af0236 0x140c28284ed09ee 0x17cc2ff86010bea 0x182c19985fd0b92))))) (q (q (q (q (w 0xebc08d84528003 0x217400083f10526 0x17dc2fe86010c16 0x26423b86070666) (w 0x139c1d585f90c0e 0x20d2000c6050bfa 0x4425401786fe 0x20fc18d40018c0a)) (q (w 0xf616584b70dca 0x30400d816310a5 0x13dc1d6833106ea 0xfbc28685030962) (w 0x17c36e85670312 0xc6c17582f105f2 0x18042fa82cb096e 0xfb204cc3770bee))) (q (q (w 0xa4e199852d0a06 0x17f41bb80990bf2 0xdca04cc6070bee 0x20b4165803d014a) (w 0x17e43bd8292807b 0x42fe8099007a 0x118a01ec6070bee 0xccc106409988a2)) (q (w 0x14a404c8864841b 0x18241bb83ed0a0e 0x10c418e42938c0e 0x1b8c3bf83390ed6) (w 0x20b416582c707ca 0x1dec15442fd8c02 0xf414982fd0bf2 0x17f42fb85c90be6)))) (q (q (q (w 0x180c30385fb0002 0xad416183e48003 0x141c2948098807b 0x120c000429387da) (w 0xaa617286e28003 0x1812172c451091d 0x3240b140018002 0xeae199852c85fb)) (q (w 0x2229c3030f65 0xbc436940018baa 0x125e178831488c7 0x139e18e805102dd) (w 0x1efa274c0c90da1 0x13dc10645058606 0x8361f7850309da 0x17f400083c3108d))) (q (q (w 0xb3c18e40018c16 0x172e1a583428b93 0xb2c1b980a51059 0x63e480008bfb) (w 0x17fe05480a10fe9 0x1472154c2a90841 0x98c23946d389e6 0xb1442b477b8856)) (q (w 0xc2618482bc8f7f 0x5aa3e4c33306c1 0xccc1af47dd8252 0xc1618280908fd7) (w 0xeb419984810c0d 0x58c2f884ab0eae 0x17e42d580c50a66 0x1bc17585ab02fa)))))))) (q (q (q (q (q (q (q (w 0x17ec18d831500be 0xef41e982d90ace 0xff43ef87ed0f6e 0x218c09f83ff017a) (w 0x66c2fa86010bee 0x114436b45ab8002 0x1fee16586028daf 0x1f7c405c2f10c09)) (q (w 0x4fc18c831b05b2 0x18042fb800110c6 0xccc40247df8bea 0x21b4302481b818a) (w 0x4fc40d85f90f6e 0x18042fb800110c6 0x181a40dc3770bea 0x17c40d85d58baa))) (q (q (w 0x1f7e2b385fb0fbe 0xd9240dc0df02d9 0xc62414c3ad0eb2 0xbc4205480b9016) (w 0x20d615986e3062a 0x17da2d5c5ab0a85 0x1f8441d47fb8ff6 0x13d427784a30eae)) (q (w 0xccc29687eb0a5e 0xaec15f87fb0bf2 0xffc1fe837707d2 0x17dc0008863027e) (w 0x17ec1e385f50c02 0xaee2d585890c16 0x4fc30182cb1069 0x18042fb800110c6)))) (q (q (q (w 0x41c687b70bea 0x1fee22085f50c02 0x150c40587df1031 0x114430487bd0742) (w 0x14b42978767091e 0xddc3fd85f90666 0x17dc0008863027e 0x17ec1e385f50c02)) (q (w 0x5d42d585890c16 0xc0c435452d8576 0x14b41fb85ab07d2 0x17d43008863027e) (w 0x9c23efc5f70002 0x78c2d481210e3a 0x106424284390be2 0x18142e986090f82))) (q (q (w 0xb5418a830d0882 0xfdc1f483030566 0x1804431813f0a5a 0xccc3b385f70bea) (w 0x162430585fb0576 0x16ac00087df0bf2 0x181423b85d5108a 0xaee1ac82bc8003)) (q (w 0xffc1fe839d0e4d 0xc3606187e685ab 0x5c220cc31f0f79 0x4841d7452d81aa) (w 0x8405281a88b53 0x5e40b785ac8b57 0xb341b945d382ea 0x17c603685ee8bab))))) (q (q (q (q (w 0x2ba2fbc0530405 0x3ec1a4821f012e 0x13dc14a8147075e 0x143428184df094e) (w 0x4a42e7409784fe 0x3ee1c78372815f 0xbea0a3c2570c49 0x80a10fc31d0642)) (q (w 0x4ac057434983c6 0xe0c12b8716815f 0x9541428294894f 0xf7c1ed82bc850b) (w 0x1b52300c3f70bf7 0x342e7460985e2 0x1512305c61d0022 0x17bc309871780e2))) (q (q (w 0x1f7e23b86208ecf 0x184c16f87670635 0xf143fc42d985b2 0x182e003860a8ecf) (w 0x17bc30987170635 0x1f9e03885ee8e2f 0x80a034c0690409 0x17bc18e87f9886e)) (q (w 0x151238ac6130e2a 0x1fee3098717064e 0xf0c091886707d9 0x11dc24286270c1a) (w 0xcba405c37705d6 0xb64405831d0fce 0x1c542d686130e2e 0x1c5615c87fb0c32)))) (q (q (q (w 0x184415e83210a89 0x184c38b82d90c3a 0x188424186170e2a 0x1c5e03b831c8e2b) (w 0x80a3f3c34b067d 0x1dc31087fb83e2 0xf0c1f6480b8bde 0x15a4228883287db)) (q (w 0x186420c83990c4a 0xddc30e861107da 0x15a21f6c5250a06 0xe640ba86250ca2) (w 0x19461a983fd072e 0x48c2d6886f0a89 0x18641e183af0236 0x137c19983ed0ca2))) (q (q (w 0x128c3f0858b09da 0x13bc3ab853109ea 0x1c5415f83770fd6 0x48c3a085ac87db) (w 0x8341d781750236 0x183c1f583c3074a 0x1d5c19982d90b9a 0xddc30a87eb09de)) (q (w 0x16b2106c715057e 0xff40ba818f0dea 0xf7c09f831900be 0xaf4178820d0c32) (w 0x14c43f0858b07da 0x13bc25884a30eae 0x18542e787eb09ea 0x184430f82cb059e)))))) (q (q (q (q (q (w 0xafc16c83770c3a 0x11dc313880b0e2a 0x11f431184850c1a 0xf3a106c4830c2e) (w 0x83431042d986a6 0x63c0b7420d8c26 0xf3e03f831a874b 0xbea1f6c0230eb9)) (q (w 0x8410245cd8602 0xecc3ac835e8ca3 0x182e30e860a8e2b 0x5523acc32707f9) (w 0x75a405c0b3025e 0x7240ff41d783ba 0x5540fc805c9033 0x47c0b041f982a6))) (q (q (w 0x20d642c846c9067 0x10b63e0842d0f8d 0x1f061b685ab06e5 0x1b8621381c50dc1) (w 0x6b23e3c5cb06e5 0x173418d483b8146 0xdca41fc7cb0b9b 0x1f2c373c31b0dce)) (q (w 0x1d4a3dcc2cd0f72 0x7b40fe475381c2 0x21160e6820483fb 0x1c62423c1cf048d) (w 0x6a4103484b88a2 0xa8c3e548538356 0x39c3dc48578542 0x1d427347b980fe)))) (q (q (q (w 0x109c0ee81d489cf 0x6242ba41d58842 0x1e6609d879890b3 0x5b23d1c7a304dd) (w 0x3842b2486381c2 0xb2c21348658ae6 0x75616581d490cf 0x11221bac7c706e9)) (q (w 0xc1c19747c78416 0x8d61058234860f 0x104420986cd0d41 0x1ec437387f490d7) (w 0xb2c21246e78596 0x7400f842690db 0xc00580f290e7 0x90c072883a90eb))) (q (q (w 0x27c0b64877848e 0x129420c82d490f3 0x1296162872685ab 0xd8243dc2db0eb9) (w 0xa1c2cc43618192 0x21fe0e8820490fb 0x1c2e8487390e6 0x5c2440c635001a)) (q (w 0x7fa441c0d300f2 0x3400381ab0352 0x12441c48858386 0x220241cc20303fe) (w 0x120410c48818022 0x44442488784f2 0x1c00684e0910b 0x22262de80110b7a))))) (q (q (q (q (w 0x222e066813502e5 0xcfa446c1911081 0xac088488f869a 0x29e05382488057) (w 0x1e4039806d0029 0xf0c1e285a49123 0x22560c981709127 0x225e2d183830ac1)) (q (w 0x226631983c50b19 0x922431c12910c5 0x19c3a1489b839a 0x1a4a44ec0e900c2) (w 0x224e44985970796 0xdd23d7c7af0cdd 0x1f4c1f443758902 0x28c443489f87f6))) (q (q (w 0x9dc10348a184f2 0x2296187805c9147 0xfa615982b507d1 0x1f5a3bec8930ef9) (w 0xcac15e43e987d2 0x6c32848938652 0x10e423e84088ca3 0x22a60178110914f)) (q (w 0x22ae1fd8359113d 0xd0c1f2800505a5 0x22b61e185b885a7 0x1782457c42b0845) (w 0x1c418c45e18702 0xe042b448b1864e 0xb8421748b38c4a 0xdf41c08576916b)))) (q (q (q (w 0x16041bf869c916f 0xe0c2b948b7916e 0x29c40d43838cee 0xb8415d40a781be) (w 0xaee1ff87d307f6 0x22e615a82b90659 0xe0e45b83830d01 0x1c4a111c2230485)) (q (w 0xdfc2be47438e86 0x12c0ff48bb8d32 0x90c051821a8097 0x10f424a421b848e) (w 0xca1ecc2b907b2 0x12c102443d85c6 0x1f24369844a8097 0x38442946d38666))) (q (q (w 0x1dbe039876e917b 0xca25ec4bd09d5 0x1bdc29f42dd85ba 0x1bde3db83fe89d7) (w 0x173a16cc38b05b1 0x102a45fc0cd01a6 0xa942d5440b854e 0x1e2e209878a8b57)) (q (w 0x114a3b5c0710ed5 0xa9428244538546 0x22fe06a88be8a0b 0x2232405c2891015) (w 0x3ac44d488d81a6 0xb5e16f82d69137 0x74a379c0090de5 0x104c15d41d3800a))))))) (q (q (q (q (q (q (w 0x3c400280f48577 0xf61c8803c81e3 0x129a07ac48706e9 0x1fc41f43758312) (w 0x25e09080968723 0x882253c6351101 0xbd4458483f839a 0x230601081709103)) (q (w 0x75a3f7c0030fdd 0x206a0ebc025083a 0x14c3c948c38252 0xafc1758714918b) (w 0x10cc20547158632 0x108c426842e918f 0x213622983fc885f 0x232606f88511035))) (q (q (w 0x5b2465c12b02dd 0x7340d448cd81aa 0x39442948cf90ee 0x1b437d48d181be) (w 0x1f403b84e08df7 0x235614182e491a7 0x145246bc01110a5 0x1aac003800d0022)) (q (w 0x214606f885091b3 0x236e00182f90f25 0x233c46888510e99 0x19da428c85700fe) (w 0x237634d86850f92 0x237e33f84510d05 0x1c864068721091d 0x10ba406c0dd0489)))) (q (q (q (w 0xf1c34748e1839e 0x114431248e38b42 0x172603e85c891cb 0x9a2411c82308e1) (w 0x12142d740f981f2 0x23a61c087c891cf 0x7600e801b048d 0xb8617082df08e5)) (q (w 0x23ae1c683a101dd 0x912476c1cf0095 0x73c12148ef81c6 0x23ce23e85c091e3) (w 0x14ea47ac20b046d 0x39c43248f780c2 0x442b2486586ba 0x15e40038579001a))) (q (q (w 0x34003852291f3 0x6aa47dc6a50022 0x90a47ec011000e 0x4742cb48ff841e) (w 0x78c0ff49018246 0x30c2b94903838a 0x1c2ef49058192 0x52483c00d0022)) (q (w 0x24260068011000e 0x242e09081230b09 0x1852486c11f0b19 0x243e4828569018a) (w 0x1402483c695120d 0x1a840068011000e 0x93c0be82949223 0x54402d83e69227))))) (q (q (q (q (w 0xccc3e343e782aa 0x11c415d84728f8f 0x24560c982bb8742 0xce17180870065) (w 0x5c40b6809f0222 0x104c2364087819a 0x124c455409f882e 0x5f42df449387f6)) (q (w 0xf1c39048ab8af6 0x12c43b4721850e 0x1c160c9870490ef 0x1c4a48bc4770cf9) (w 0x19d248cc16f0256 0x110410d491b8786 0x20860e88820923b 0x5ba3c0c06b0f01))) (q (q (w 0x1dc101491f80da 0x1652491c1f11243 0x1f410249258796 0x1f4609587d0924f) (w 0x11c2494c2f70b55 0x724457492b8742 0x24b619383fe915f 0xffc1fd83db1125)) (q (w 0x24c605e87ed125f 0x5e433b854f0b2a 0x191c33c81750302 0x24ce23e867c8cf3) (w 0x23d414a8679121d 0x133c265849f09ae 0x19e42b949358c2a 0x120c33a467982fa)))) (q (q (q (w 0x9bc33e89378246 0x19fc1058281126a 0x11ba49ac5b70c2a 0x123418e844f03ae) (w 0x81410184370cc6 0x128429786f500be 0x48c13784d10996 0x19e414084830cea)) (q (w 0x19fc10585b70cfa 0x24cc49a87370496 0x1d32331c6150c5e 0x62c38749358236) (w 0xfc2387c11b0fb2 0x9bc26887d98a12 0x1c3e33a83c30e1e 0x15ca49cc04f0e25))) (q (q (w 0x3343ee493b9106 0x80c32889388fbb 0x1c340b8816f0142 0x8d4481826c9273) (w 0xa5426b84c10996 0x240e33f820b0502 0x19f2387c2810e1d 0x245433b870f0906)) (q (w 0x1cdc12785730c8e 0x19fc10589030496 0x24ec389470f8c2a 0x81c47a804f049e) (w 0x1d4426781c5093e 0x30408d80a104de 0x5d4386817102de 0x24cc33f820b0e1e)))))) (q (q (q (q (q (w 0x18bc30a82810cc6 0x9c402f8348893f 0x17c102434982c2 0x7140608750899f) (w 0x198e44983fe8c2b 0x1312387c31f0fd9 0xfda39bc1230786 0xf142d44903827e)) (q (w 0xd1e1a3840e9277 0x103e24f89170d05 0x1b43ee88831231 0x56a24fc18b0a9e) (w 0xe64449491986ae 0xc6249ec3fb07fa 0x246a183c6c7060e 0x1ef41ff491b8906))) (q (q (w 0x24fe1ed83df027e 0xff41ff83df0f79 0x250625981a687bf 0x112a207c40f0bf1) (w 0x14840d38447068e 0xd1e24d849d0966 0x14b224dc90f0b6d 0x14862b981750e1a)) (q (w 0x1362386c06d0409 0x6044a1c295104a 0xdd42908718928b 0x103c31782810cee) (w 0xe0c0c486d686eb 0x148634086770ae6 0x19dc1ba849f1249 0x19dc14089450b6e)))) (q (q (q (w 0x237c29085f90c5e 0x1a0c14089330cfe 0x20ea1bac6810c5e 0x211c12180d90096) (w 0x103c323867b039e 0x92c12b85730bf2 0x233a1bac68106ea 0x78c3b0449f8256)) (q (w 0x24dc1a4452180be 0xd2631784a90996 0xd24297891b0921 0x18bc34182810cee) (w 0x1f6426e43498bf2 0xa04125829509bb 0x1a0c33b83c30c5e 0x21dc0e7867a8d03))) (q (q (w 0x16dc24186750d02 0x17e420786470692 0x12c328883a8693 0x1a060e788470486) (w 0x5a21a4c3490cf9 0x35403687dd093e 0x15cc2a7825f0bf2 0x61c0c485b70b2a)) (q (w 0xdd41a481750302 0xd2633b840f0c8e 0x48c37a852104e1 0xd2648b834886eb) (w 0x1a0224fc1e1103d 0x148614082950496 0x230c0e984050e25 0xdd42ca85b7031e))))) (q (q (q (q (w 0x14c424186750fc2 0x136425484cb09ee 0x19ec0e7852109ae 0xd24323847d0cfe) (w 0x103c31786830502 0x19f423b867d0bf2 0xd260e3821a83a7 0xfea1bac4551125)) (q (w 0x67449e45218f7a 0x16dc49c85f88a9f 0x74c2b9c1750cf2 0x17e6081808e83a7) (w 0x162a33bc2510529 0xccc224467984a2 0xa6414e83648893 0x1a0e10180008cf7))) (q (q (w 0x20723ecc07d10fd 0x123a3eec0c91006 0x1f410348038786 0x10ae2158424903f) (w 0x51e3cd81470ad1 0xd7448780c70ac5 0x21fe0e3820490ef 0x237e0e1800d11f9)) (q (w 0x1faa47ec26108e1 0x9442a24917857e 0x6a4121491b8aba 0x22b645685c6924b) (w 0x185a0e5c1cb0435 0x55a33ac6750192 0x16c0a9415780b2 0x55e14781569267)))) (q (q (q (w 0xa3e1ea80b702a5 0x2d605a828d02a9 0x14f2146c1ad1249 0x33c27043d5830e) (w 0xd4c1ad8110924b 0x3c0098500926f 0x24f622d88fc9273 0x5a6069806702d1)) (q (w 0x168a4a2c6c502a5 0x134c30946798cf2 0x182c12888d889a7 0x1c0088510928f) (w 0x4ac4004949801a 0x252e0c385929003 0x253610583330895 0x253e35e83c30d19))) (q (q (w 0x49609281270931 0x158a093c377122d 0x177224cc1810312 0x245e008800d000e) (w 0x5ee0bf817b0ac1 0x5ec2b181850b09 0x616344891682f7 0x1b42484c5551211)) (q (w 0xdca48bc7c90e62 0x3ac0d749518552 0x21ac4a8495381c6 0xbe443849518596) (w 0xb1c49484b690e3 0xaa437188b5105a 0x10bc165886b0d9a 0x72e0dc81ca916b))))))))) (q (q (q (q (q (q (q (q (w 0xdca494c4130841 0xa8c37449558596 0x255e16587b10dd3 0xc7244cc8990c61) (w 0x33c3f146e98dd2 0x1fc436885968fc7 0x25262cd894892b3 0x1cfa45dc8bb0cf9)) (q (w 0x4ec0b7473f8256 0x21024aec06112b7 0x3a40b8495f81ca 0xb8c01a489d913a) (w 0xca01ac08d0122 0x1fc46940338032 0x219606b886491a7 0x1f4243bc23310ed))) (q (q (w 0xadc42e47d1831a 0x21e002808690bb 0x2172498c1971261 0x37c0d5485d85be) (w 0x4843b340df81ca 0x25863e885de8ecf 0xcb41ff882b074d 0x4842d243a78faa)) (q (w 0x18c41e3858c8fab 0x25961a583ba92c7 0x24661ed891907f5 0x259e29d81770a79) (w 0x15f233dc67b0c89 0x18ca4b4c67d0702 0x1a02317c62f06fa 0x236a4b5c1cf0ed2)))) (q (q (q (w 0x11f4358496d80ee 0x5de0bb859892df 0xac615082b10751 0x80a1d4c8970b31) (w 0x6e41a4489783d6 0x1a2c1e182928373 0x120c35986970d9e 0x25440ee88b48693)) (q (w 0x9ba0eec6cd10ce 0x1f3245ac283023a 0xca43a588930f6e 0x23561e388d48f9b) (w 0x241a4a8c9670a7d 0x23662ec88d906fa 0xac2317c62f0c79 0xc6a158c2ad054a))) (q (q (w 0x18c3fd49078ed6 0x25c624286b092cf 0x206a4b9c1890ad5 0xd2435b481b831a) (w 0xd264b786b107d6 0x1ff24bac0dd0e85 0x120c34547fd80da 0x1adc35982930786)) (q (w 0x202440149778d62 0x2ac11048098786 0x96400849798492 0x2ac15e880d0876) (w 0xb0c35087430582 0x1024358866b1246 0x71c1b983eb0562 0x3741bb837112f2))))) (q (q (q (q (w 0x25dc1be81d30692 0x236a158c00112e2 0x25bc158434980ca 0x102642b88528563) (w 0x20e221dc0d51249 0x1d0e027800b001e 0x11a2406c9750ac9 0x141e1f985070a52)) (q (w 0xac441cc4770d61 0x6cc0db80f88563 0x161207cc80d051a 0x16d2406c1870302) (w 0x6042df48db8302 0x25be0c084e0924b 0xd24b8c02f011d 0xac435a41a18342))) (q (q (w 0x4d409c85148563 0x25de0c588cc92eb 0x14ea4bcc1970225 0x61c288497b8312) (w 0x25fe0c7817092fb 0x15c24c0c1cd124d 0x1fc204498382fa 0x229e21f88a68813)) (q (w 0x4fa272c07709c9 0x4422aac3270aaa 0xa8c18a498586a2 0xa841b649878542) (w 0x354134436d854a 0x6a40d6828d0492 0xaa2134c1b70366 0x6bc43342a99252)))) (q (q (q (w 0x17f616585fd0f82 0x17d2494c335027d 0x127c0e545f590ae 0x127e29587a88397) (w 0x1eda295c11b0f51 0x126a4c4c2a305e2 0xbe42fe449b90ee 0xaf243bc6e5096e)) (q (w 0xe341c586ab0cbe 0x210607388409317 0x15c24c6c17507fd 0x60c29e498f8702) (w 0x1e7e069879e9323 0x6a60d481b3085d 0xdba425c2871095 0x113c38c436f8592))) (q (q (w 0x1c66239846d0496 0x7040dd82650eed 0x26561c783fa9327 0x2fa4cbc19307f5) (w 0x2fe0888117044e 0x16324ccc9910a75 0x24cdc56b0306 0x1f54349499d90a6)) (q (w 0x267e25c80008fab 0x7e00f801b06e5 0x14f21b9c2050001 0x5e42c949a182f2) (w 0x269609183ae9347 0x199a4d3c6d109f2 0x60434c48db91b6 0x26ae0be85769353)))))) (q (q (q (q (q (w 0x16e24d6c47d0cd9 0x26a42e049af8302 0x267e095899e9363 0x26ce2dc81790b2d) (w 0x15f24dac17d0ac1 0x30c36549b78312 0x25ec2a949139226 0x26be4d7868492f7)) (q (w 0x85a411c24b1045 0x5e44da40a38146 0xcac0ce83fe842f 0x1bce16486f2936b) (w 0x23a4dbc9b70d31 0x5e42dd49b980c2 0x442406c80d0b32 0x9ba4ddc0b101a2))) (q (q (w 0x60c2c249bd9216 0x16924dfc2170ac6 0x74403449c182f2 0x10ae0e4842a80d3) (w 0xb4616881d1084d 0x205a4e1c1ed0355 0xffa1a9c34d06a6 0x199a4e2c32b032a)) (q (w 0x6042e2494b9296 0x6042d649c78d3a 0x26ac2dd49c98c32 0x268429f49ab8932) (w 0x205c1a982d29343 0x1ebc33842d3935a 0x23543ce854086a7 0x92c104878e8f3b)))) (q (q (q (w 0x9260e788470492 0x16b2169c7c305a5 0xd9224dc90f0936 0x1c742d447318e62) (w 0x12ac3ab83ae8f1f 0x57c368890c8f5f 0x23561008000902f 0x17f2486c0710ab5)) (q (w 0x1540a9490f803e 0x273649885a09397 0x9924e7c19b0ab5 0x3840b842298452) (w 0x92c340800084cb 0x88c2384681852a 0x6542ad422384b6 0x23be10788ee93a3))) (q (q (w 0x17523b9c0e30ee5 0x4a428745d581d6 0x156c400888d02da 0x6242bf81870b42) (w 0x20060ba81810b86 0x33406987d10a1d 0x15fc2d0855b1002 0x6040c481870b86)) (q (w 0x34c066850e9003 0x444362809493a7 0x5360a6808e93ab 0x274c02185f91259) (w 0x1bc193816f02e2 0x200434d81750cde 0x5e44e645f98ab6 0x196c35385f90b86))))) (q (q (q (q (w 0x17e62ad88010d36 0x247c05086510a1d 0x200434d81750df6 0x15fc2ad817d0b86) (w 0x17ea4e6c6070bf2 0x26e24e2c3fb138a 0xfd417389cd00aa 0x60c2d089c50bf6)) (q (w 0x15fc0be85c30ab6 0x5d4400869b0bf2 0x54a1fac6a70cb6 0x27344dcc0550256) (w 0xfd41fe889306ae 0x170c2ad85a1138a 0x17e42bf817d0306 0x1a9c0ba88010d36))) (q (q (w 0x1fb420043f58cb6 0x207c03b81ac8803 0x17e62e6831c8aff 0x23a422887350f89) (w 0x20060e784268e6b 0x1f12451c8a302e5 0x127c3e347c588a2 0x13e627c83b2893f)) (q (w 0x36006800711ad 0x7d400180771189 0x12942f341f383e6 0x98446f41f5930e) (w 0x1bbc2a1426384c6 0x65444983fc894b 0x1e8e10587a28a87 0x23161f0819b07f5)))) (q (q (q (w 0xfea46bc7030001 0x191a4e6c3e1031e 0x20f41d7464786da 0x48c27c86f4907b) (w 0x275e19983ae93a7 0x205e4ac88170c61 0x18642bb876d1225 0xbb425e81e49227)) (q (w 0x26941d9803f05fe 0x147425184fd04e6 0xfe091844b0a3e 0x2520f2c0270125) (w 0x2176c02702ea 0x16c04a42ff8ca2 0x25160418944897b 0x11ca4acc0b102a5))) (q (q (w 0x1c92114c46d0452 0x2ac10c446d8326 0x8661cf89b48157 0x80a4dac54f0e4e) (w 0x121433e49d983de 0x74440f440f881e 0x207e037831a8cfb 0x221225ac4b5097d)) (q (w 0x1f1a25fc28b0512 0x3241b088f508c2 0x146c27884ff0992 0xaaa1b0c33309f6) (w 0x2052155c37906f6 0x2bc0b6437988a2 0x64085803088c3 0x109418d81db010a))))))) (q (q (q (q (q (q (w 0xb141ff847305d2 0x161a00cc39d0852 0x1b2c14a403182f2 0x42e0bc859e810b) (w 0x1fac1b186750b71 0xba6128863c83b7 0x22d21cec1790b45 0x1cbc47a44258e3e)) (q (w 0xe0406383630d97 0x23d4396885a910b 0xb7e16f832e916b 0x30406486e70cfd) (w 0x65c454467f8d4e 0x3041bb89549153 0x27760c787d693b7 0xc36127817d0619))) (q (q (w 0x43c08982e70f65 0x5260a4814c85cf 0x536064873105f9 0x24e23d9c2410095) (w 0x84c0d682410ed2 0x413a82069273 0x24e411e801d0482 0x2f40cd8520803b)) (q (w 0x1d40fe423d8bf6 0x43d9801c83fb 0x90645685ba803b 0xf7a13ac09f0cc5) (w 0x11ca290c19b064e 0x5c2331c25f0742 0x1ece03f87110142 0x23444b681f10ec1)))) (q (q (q (w 0x24e603f885701d2 0x277e15082a30639 0xc0618e83010635 0x200a212c4250fe1) (w 0x9bc221c9a50886 0x12ac26687570a62 0x200e1e186f50246 0x91a3c5c41d0f15)) (q (w 0x260c2da401d803a 0x7600e8242848f 0x10ea121c06d0ab1 0xe144c5443b81b2) (w 0x6619180189307 0x206a12cc2590fc5 0x6344dc47e38252 0x1f061b687c09037))) (q (q (w 0x2182379c2b30de5 0x27c41a4397872e 0x21861b68876906b 0x6c2006c1c30019) (w 0x94c44241a38346 0x70e0c689c48363 0x10b20edc35d03b5 0xdb4169442d813e)) (q (w 0xc9c037831885a7 0x221622f82b090ef 0xd92379c2b70de5 0x1bbc000498b857e) (w 0x271612885ac9373 0xc2636383090631 0x15d24f0c1210b31 0xccc3cb40c5818a))))) (q (q (q (q (w 0x27962dc85c513c7 0x18ca16dc2db0f15 0x5dc2bb478b92e6 0x30c30b417782f6) (w 0x10c0ad417b8aea 0x18b20adc143027a 0x25ce2da86650246 0x17120f0c1e1085d)) (q (w 0xba430649e7938a 0x27a6128885a85d3 0x20220b0c6df02c1 0xf0c33946df8502) (w 0x1634143863e93d7 0x56c0aa49ed8ec6 0x27ae4f5866482b7 0x81a4b3c967036d))) (q (q (w 0x33c41d81f10afe 0x15fe42388f1039e 0xc9c43b884d1259 0x1cbc1b243e987d2) (w 0x82439c472f8476 0x1d3407f87109077 0x238e47186be909b 0x68a1eac3d50aa5)) (q (w 0xee137826d0076 0x27be2b182570b89 0x8f208cc35b0231 0x114a4f8c3df0656) (w 0x22c4496854f0432 0x27ce24285c088a7 0xf8446287d706a9 0x1edc193837486ab)))) (q (q (q (w 0x21bac0bd0dee 0x26fc3f447838f06 0xeac2da47e98b0a 0x16dc4df868109ae) (w 0xddc1c683a10d8a 0xa1c3e185b9077a 0x170c2e385fb0b0a 0x16f42d9872711e6)) (q (w 0x13dc29887e08757 0x1fa426b84d90996 0x16bc10d824b04be 0x40e784850446) (w 0xeac2e185850b82 0x17ec3e185b911e6 0x16f42d987270b8e 0x158c12b87e88437))) (q (q (w 0x69c25a81a48447 0xde41d784450136 0x17142dc833313ca 0x3744aa85b48137) (w 0x8cc12a809b0b6e 0xb94297851709ee 0x16da0d2c2870b8a 0x9540d2809b071e)) (q (w 0x145c294822308ca 0x14bc29a84df09ee 0x8cc3c882e50a6e 0x17142e38585050e) (w 0x26c47985c28137 0x1c9c3e183bd0436 0x26e2de85b30bf6 0x141409f84b70679)))))) (q (q (q (q (q (w 0x20b20d2c7c3069a 0x1c743d4421b871a 0xa0c48585a90447 0x16dc24283330b5e) (w 0x1e7210dc5850436 0x171447382558416 0x16e41de81a50436 0x16b42fd85850f86)) (q (w 0x171c04d88f30b86 0x16d42de85b30e4e 0xccc2f0409b8b82 0x86e12f892a834b) (w 0x166a04dc09b0b7d 0xb9604d828782f2 0x442143c2870b79 0x16321d5c117044e))) (q (q (w 0x1c9a232c11f1216 0x12d61f0859b0b22 0x14de48084650c61 0x164a2d4c7af02bd) (w 0x1e943f645b784fe 0x5e42c845e1841a 0x1c9e12785748e3b 0x12dc18d804d0bf9)) (q (w 0x95c2b0479d8dca 0x15840c385768f4b 0x6240c185988f5f 0x1f742dd47e18f5e) (w 0x20bc13847e98c32 0x1eee2fd87ba905f 0x1c5a473c2190f85 0x17f416588f385f2)))) (q (q (q (w 0x242e22887c69203 0xccc4f2c1230765 0x1fae1bb87ea93eb 0x4424c0c9810001) (w 0xdf41af49f78696 0x15744f1855e93f3 0x1b2436849e38aa2 0x1441f49fb90b6)) (q (w 0x1e5600d8794907f 0x24fbc35113ed 0x1c5c00049fd8ec2 0x27c3e683fe93ff) (w 0xfec17287cc9403 0x26840ba821907fe 0xb9640689bf071e 0xffa06ec9bf01ba))) (q (q (w 0x86440647cd871e 0x210cc9a1137e 0x14dc41e4a0380e2 0x84e10482130f2e) (w 0x9123cbc98d1019 0x1fb41878095021a 0xc9c0ba82150f2e 0x20344d08013019e)) (q (w 0x4f241ec287137e 0x43410980ad0ef2 0x26cc04a8333020e 0x1f0c187833d073a) (w 0x8643f683990742 0x3742b981750f2e 0x26d44e080cf064e 0x26fc143880d0026))))) (q (q (q (q (w 0x20f41fa83bd1342 0xa1c4df80130a9e 0x144204ac9a1101a 0x1ac0f240cf82f2) (w 0x11c18c406b864e 0x1ac06780650122 0x20340ba8327012a 0x1fb2035c9a1137e)) (q (w 0x2561ff854f061e 0x164a06ec47d0b3d 0x20344d08175125a 0x5d42298000820f) (w 0x26842c985910b36 0x4f62c2880d042e 0x79600081cf0b39 0x9b2109c4cb04d9))) (q (q (w 0x1dc400042178e9e 0xc3e193853c8433 0x164a0f0c1e10845 0x16442cf859d1202) (w 0x1df4241859e8733 0x36c1cc439d8912 0x16242c9859d12aa 0xea41be85950a7b)) (q (w 0xa4c2cc85a306ee 0xa4e2d18599073a 0x14f21cec4830b2d 0x14c424543a9871e) (w 0x168c22880990a4e 0x1c0423285a88133 0x1ec4376858512a2 0x6c3dc8331064e)))) (q (q (q (w 0x20b443080c103a2 0x166c1d489550732 0x16742c985890b3e 0x14bc4f6848e8733) (w 0x12242c689a509ee 0x168c2cf848508a2 0xc3c2c944658b2e 0xb143e1430f8526)) (q (w 0x64c2c284650fb6 0x166c18783f707fe 0x16742c9859f0b22 0xe642ca83810ac2) (w 0x2642d1829306ee 0xc3c199839c861f 0x167c14983990b2a 0x7fa04cc09906ee))) (q (q (w 0x7742c481e5118e 0x119a0f2c59d0b26 0x132429288f513b6 0x82c223851f0a2e) (w 0x7942c584850b1a 0xea40ee87a50806 0x16742c985a30882 0x1f142b041e58b3e)) (q (w 0x944285430f8f4a 0x149418781930b0a 0xe6628f85170992 0xea62ca890b0739) (w 0xfec1fe870f061d 0xea428b83990a4a 0x16542c8859b0416 0x5d408d8710861f)))))))) (q (q (q (q (q (q (q (w 0x128c340826f137a 0xe66224851f09be 0x92c09e86d910b5 0x82439c88f11272) (w 0x162422885910732 0xe742cf859d0b26 0x1634187858b13da 0x16542cf85930912)) (q (w 0xef42cf81e5090a 0x168c22882930132 0x26406e85a08133 0xff438783fa81bb) (w 0x124438383f083cb 0xc3e18082bc8527 0x157a1ccc0c30da1 0x1fc4ab439d90b6))) (q (q (w 0x22f40b843a990d6 0x111e036818d0fa2 0xc3e165886b061d 0x167a224c71b0759) (w 0x63c46144659276 0x122e0ca891e88cf 0xf621bac19b06e9 0x224c1aa891900b2)) (q (w 0xd561f083fd017a 0x12e21ecc05505f5 0x6c376448f8256 0x19fc337451f8042) (w 0x188c26884a10fe2 0x8140f181cf04e2 0xa0c0ba86070406 0x16842e186b3023a)))) (q (q (q (w 0x19ba293c63b0d7e 0x149e3038527121a 0x48429ec4830d1d 0xf2c0ba82928b13) (w 0x168414189d10d36 0xa0e29386bf0c76 0x51a118c2610461 0x1a041ef83f90bc2)) (q (w 0xc9c30483bd11c6 0x156c24886b31102 0x181c32d86a70d72 0xa0a248c489052a) (w 0x19ba141c26b139e 0x135c29782830922 0x122414082710996 0x1ae41e1853c84e3))) (q (q (w 0x9c434d82810526 0xc7402985f884e3 0x12461be85068507 0xc72293c1cf10bd) (w 0xb3617a82cd00fa 0x4a435987d90a1d 0xbd630386ef03e2 0xbd617a886f0ab5)) (q (w 0x9c613884770d7d 0x18ec17a85a10b12 0x1bbc0f183f503de 0xbd633786b90c0e) (w 0x181c10181e304e1 0x181c091890d07ea 0x2762138c2f50b86 0x1a3c138863b121a))))) (q (q (q (q (w 0x19bc35c86070906 0xbd618f849684e3 0xfa1fac3d307f5 0x11f4138450f8666) (w 0xbc425b857a88fb 0x15c42bc856f0f6e 0x15bc2b8813f0afa 0x9c229ec3850af2)) (q (w 0xb2c3ce447f88fe 0x15e610488f08ab7 0x1626000848b0a75 0x15ec00089010ae1) (w 0x159a2cac56f0afa 0x23dc2c4804f0406 0x14ec37d85668b13 0xfea2c4c58910ca))) (q (q (w 0x82c01f45a187c2 0xcc42b484030aea 0x203c42782d1059a 0x15f42bd80010ae2) (w 0x16242b1853d0b2a 0xb42166c56b04e2 0x15f42bd8001080e 0xb3629e82cd0b2a)) (q (w 0xb46140882310b5 0x2203c4850af9 0x101c166453d8a3e 0x2843288564859b) (w 0x123c48f806d02e2 0x8a445b40a18ace 0xf04271440786ee 0x2843d743bf877e)))) (q (q (q (w 0x5d44bd85770932 0xf06190875e8143 0x1bac15e82c3103d 0x11d623a82708587) (w 0x1a420fac3d103e9 0xd9419985750702 0x31c46e438186c6 0x120413843d18aee)) (q (w 0x241406182cc8903 0x80c038855c8933 0x544452880a89c7 0x6f409782890166) (w 0x6f61ee81f482a3 0xe84083c179020d 0x16d20fac80d137e 0x26844df83a1125a))) (q (q (w 0x7d60fa8175101a 0x5d449681070b69 0x153a083c80d1342 0x268414385b30136) (w 0x26fc4068107073e 0x27040bc80dc8137 0xa1c04d871d136a 0x7d440689bf1342)) (q (w 0x14fc0be853a8137 0x48c140826e81bb 0x82c126803a820f 0x7d619d82708077) (w 0x102a137c44d04e1 0x11041a142878882 0xcde19b82708677 0xd0219ec4410679)))))) (q (q (q (q (q (w 0x11041a243418882 0xd1622b82708687 0x1eaa10ac21504e1 0x11043e743dd8882) (w 0xf9622083e48817 0x2172163c441058d 0x110416b444d8882 0xf6220803c85af)) (q (w 0x10b2110c4410441 0x110441a442d8882 0x77622081dc88af 0x72a0dcc4410371) (w 0x26b413841cb8882 0xd4e220835284e3 0x20fa29dc4410b95 0x110405545658882))) (q (q (w 0xf4622083d08157 0x17f2220c8e70a9d 0x2c009800510aa 0x165603f86e68acf) (w 0x14451802501e9 0x175a07ac07901ce 0x4d409c85c38812 0x121429145cb81ea)) (q (w 0x90c0b940f581ea 0x3d607a85cb01c2 0x3d2121c2511095 0x150207ac76f090a) (w 0x1cc3fd45cb8f1e 0x181e09587468bc3 0x247a311c5890f5d 0x60c4c885110e86)))) (q (q (q (w 0x35c07081750c46 0x1b844c1462381ce 0xa84157836d06ee 0x62400a85df088e) (w 0x123c43281af049e 0x30407080e70c46 0x218c448444782ea 0x2a4448462382ea)) (q (w 0x26442c4838f06e2 0x5c4036862307aa 0x111e0ba844702da 0x162626b84c111e9) (w 0x188e342837d0d21 0xf143b3809707e1 0x1aa42f4869d0b46 0x11e434640978c7a))) (q (q (w 0x62405043c588ee 0x18ee42089608bd3 0x1182328c4770cd9 0x11863e8888d117e) (w 0x27232dc9b50a89 0x7e204ec2bd0616 0xe141ab8875128a 0xe940b6809d0572)) (q (w 0x4b41e989dd07fa 0x72438641f9831e 0x19be0c1858a86af 0x15a40c4861907c2) (w 0x61c32d86188cff 0x19fc32dc6110c3a 0x1a3e48f85ee8d03 0x52c454469b815e))))) (q (q (q (q (w 0xf8c34d816901a6 0x5220a5c61d0c22 0x1b1434d816900ce 0x18441f1802f0296) (w 0xf842a289c90c3a 0x5d433f86810b16 0x18744da89c88293 0x25642e7414b8c22)) (q (w 0x20c0308067015e 0x5c20b4c08d0107 0x20c0b48055117e 0x182a041c5f10126) (w 0xb40578157016a 0x5d40a58083004e 0x196c2c540838292 0x19bc2b440838106))) (q (q (w 0x83446240af8106 0x20c2b481890c32 0x5f42d64083815e 0x20e0418544815f) (w 0x424086809513a9 0x18742a786c5020a 0x10c34740b58c22 0x24dc45f8061011a)) (q (w 0x110405a889f0a9e 0x60c2b4861d0c22 0x5d40bc85ad0106 0x162c0c386190a8a) (w 0x2d63fe85ee8087 0x60c2b480430202 0x162c2a281790b5a 0xae41ad82e68087)))) (q (q (q (w 0x13c10185ee8203 0x40401988bf0ba6 0x16b4308854f1056 0x61c30c817502f2) (w 0x151401680430c3a 0xce2c581830ad2 0xcc44f81030169 0x61c30c844102ea)) (q (w 0x15a430e85450c22 0x162c0bc85ad0306 0x21e408740338106 0x18403388bf0b9e) (w 0x15140c1856902ea 0x10c2c581790b5a 0x46444940678066 0x25404740838d8a))) (q (q (w 0x10c01980670106 0x18642b485450a9e 0x18742c581870306 0x24c2019c1750c22) (w 0x10e30e80330c22 0x17ec02d80890801 0x11844e4402f805e 0x1514021803302ea)) (q (w 0x18740e185448087 0x83405780330c22 0x1862019c0430ad2 0x10c2b480330312) (w 0x10e0cd892e8067 0x19e30e8611041a 0x1512041c47d0c41 0xa04246406780ce))))))) (q (q (q (q (q (q (w 0x23e25a84948113 0x2562c681870c65 0x2be2c881830add 0x1a1205ac1e91241) (w 0x25bc327410193c2 0x1542082c009001e 0xcf2084c4f30f92 0x1e1c4a6410d8696)) (q (w 0x7bc143410f846a 0x1e40e882068233 0x52e111893a8293 0x13cc28483ef07a1) (w 0x1c9c45a869282af 0xccc00b416990b2 0x81e3ec840883d3 0x131c27984870701))) (q (q (w 0x222c06081470472 0x138c4ba89c302e6 0xb9e03f88570c4a 0x8e419ec24f0af9) (w 0x8341b184f50992 0x7240e2822906ee 0x4d444581730182 0xd6e20e82bf00fe)) (q (w 0x12e442680fd08e5 0x10243a4813910ea 0xafc20e82e706b6 0x1bc40e282871042) (w 0x1af414986988273 0x1dbc24385f885cf 0x1fc4ec807f0272 0x37c29389c28273)))) (q (q (q (w 0x73c4c0876103fa 0x188206fc07f10ae 0x7f627a84c90472 0x121c1c882bf0702) (w 0x130426b867686b7 0x1bc40e2835a8703 0x30422f888b028e 0x4d40b9800b090a)) (q (w 0x37c207813900fe 0x19f408c882081bf 0x4643b784088233 0x7f41b140df81be) (w 0x37c242866c8233 0x170a09ac00101bf 0x275a09cc12b0252 0x14bc1684173878e))) (q (q (w 0x13fc27b88e509be 0x7f61e38173102a 0xa0413f808f0d5d 0x105420b82b704f6) (w 0xade23e86a4811f 0x24421adc8e10001 0xd8e0e081bb037e 0xe46209841111ae)) (q (w 0x48c3a8820b08f9 0x1a242428635011e 0x7040df85d90192 0x187436686a50376) (w 0x104c21181c50722 0x1ddc4a343d18822 0x6fc0dd81c10496 0x264c1d0809e8803))))) (q (q (q (q (w 0x19a41e886a0813f 0x1056435866887a3 0x104c20884230d41 0x12ec223861c882f) (w 0xe4420884130d42 0x11861e885bd0376 0x18d408d808f0f45 0xadc33480df0e22)) (q (w 0x1874200817508c2 0x105c0e283d10b7a 0x104420986a10976 0x8d2230c1bb0722) (w 0x37c31a808f0702 0x1aac200861d056e 0x7141e885bd013e 0x104c35084bb082e))) (q (q (w 0x11840dd83910822 0x1214352408f882a 0x37e24186a4813f 0x944248408f811e) (w 0xac407585648703 0xe4623b86a481d7 0x166c2de81390e99 0x1cbc2e580c10192)) (q (w 0xf0c43585d90666 0x82c06f86890cd2 0xafc00087030c3a 0x108c21081c5004a) (w 0x23c34a84130822 0x6ec1c885ed0c6a 0xadc1b181c1037e 0x66c1fa4025813e)))) (q (q (q (w 0x27e4b785de811f 0x37e24084870685 0x10ec29f83490b81 0x6ee4c080ee8273) (w 0x6ea09cc0a50272 0x234c3aa41bb814a 0x4e60008139014a 0x1c5a0dfc44907e1)) (q (w 0x14fc03280010bee 0xd9c2ea84e106d6 0xc5a09cc0a50272 0x7fa0e0c0650dd6) (w 0xa9403b85ab0356 0x41b385d5014a 0x5d40a989a0856f 0xade15b831c862f))) (q (q (w 0xd26368812309f1 0x175415285f710a5 0xadc00080a506ce 0x6ac0ff808086c7) (w 0xa941b1804d0b56 0xadc1b385d5014a 0x1754152899c809b 0x2943b580a506ce)) (q (w 0x8fc46a4081809a 0x14c040804d00ca 0x1ac2040c2b70102 0xbe4026806513fa) (w 0x20414682b700a6 0x29415283670baa 0x364280404d8376 0x6ba026c0a5009a)))))) (q (q (q (q (q (w 0x29402684271302 0x10418b404d8b56 0x1440a940418092 0xd243194081808e) (w 0x14c49041bb8d0a 0x664040423f809a 0x27fc11f8000856f 0x940e0404d809a)) (q (w 0x8fe0e5835a8383 0xc5e241828710d2 0x1d720e5c1cb11c1 0xf7415a834b062e) (w 0x3bc06f847f0682 0x1341b580a50046 0xd6e0cb89ca862f 0x46c1ad8481102d))) (q (q (w 0x12040e9436382be 0xd6c02789fc8723 0x13d425883630136 0xafc1a8806506ca) (w 0xad43ae83910662 0x13e4478343067e 0x13c1a1847d0ab1 0x3bc09c80c1062e)) (q (w 0x1341b580a50046 0x1d74434842e809f 0x1f9c19f82b5069e 0x6bc0d985ab01de) (w 0x8c152804f06d6 0x27f215ac0a5009a 0x2364442880500be 0x1c4c0d981ab0a2a)))) (q (q (q (w 0x177c0c081b7036a 0xc5c12f828c862f 0x240a18bc331054a 0x21ec214834f0f86) (w 0xa9447586630436 0x3bc02782b5062e 0x4e4026836b0046 0x3be01280c1014a)) (q (w 0x6bc077842f0a01 0x8c02785ab0366 0x13605282a5009a 0x3da027c021124d) (w 0x3be02680a505fe 0x8c18e82eb037d 0x1bac48341398036 0xcdc1b580a5054a))) (q (q (w 0x520dfc02501de 0x6fc00080a500ee 0x5215ac0ef01b6 0x36c15a831d05f2) (w 0x6fc077836b014a 0xad61e18138837f 0x218bc4350401 0x6fc0768363809e)) (q (w 0x13120dfc0a5009a 0x4e21c8c1bb0a6e 0x4e62dd85b9115a 0x134076877f0dc9) (w 0xdac0df83e5014a 0x14021e8c0ef06ce 0x1dfc2ad831505f2 0x21eec3e5054a))))) (q (q (q (q (w 0x36c1ee43f591e6 0xdac0df80a507a2 0x17421e8c0ef06ce 0xf0c4d383dd890a) (w 0x177c2ee84770cc2 0xcc406080db09c2 0x18fa200c0ef014a 0x3041a482b50a7a)) (q (w 0xad429e81ba856b 0x5a431841bb8182 0x185c34280010a3e 0xcc406081390376) (w 0x6c18e82eb037e 0x294026840101da 0x4e623b80ef06d6 0x3bc09c80db013d))) (q (q (w 0x21c409c89ab014a 0x120c077836b07a2 0x16ac43386b08273 0x3bc09c81f5050e) (w 0xedc077836b13fe 0x6ee00d85f882d3 0x18fa0dfc1390b81 0x1a2a0fac6930692)) (q (w 0x1a3215ac6390692 0xe461c888990692 0x843b881d503b1 0x764406839083b3) (w 0xc74175805106b6 0x3b42f3877f00ca 0xcc406087c10042 0xa1c05281bf009a)))) (q (q (q (w 0xd341a882b90272 0x3bc1b3836b07ca 0xa0c100402182d2 0x5a41b5800100ee) (w 0x8609c80ef0042 0x8417d88130a45 0xdac1f282b9014a 0x4e4077816906ce)) (q (w 0x1a341a486388043 0x4198871705d6 0x4e40b480c10432 0x146077836b037e) (w 0xbcc02389710579 0x9437580650382 0x3b4028817509d6 0x13405282a50006))) (q (q (w 0x3bc010833706d6 0x2940dd80148043 0x8409c816906d6 0x1c42fc404781de) (w 0x5a401080470002 0x86077836b0272 0x6c023c0710029 0x24a418d4051814a)) (q (w 0xa9402885f900cb 0x9401080ef06d6 0x94152806480a3 0x146028800080cb) (w 0x1bdc0ba89d307b9 0x125c18a85dd05d6 0x3bc1b583310fb6 0x14400d84e100be)))))))))) (q (q (q (q (q (w 0x9415280a50042 0xc4423b88a68273 0x6ac0da8139063e 0x294152801b121e) (w 0x14401080ef06ce 0x2942fe85008273 0x5a607782a506ce 0x18dc105821711e9)) (q (w 0x51c033815904f6 0x7ac02e83fb033e 0xc9c408820103c6 0xd3c1a883230a0a) (w 0x1bb4152813f066e 0xc5c433405d804a 0x1e84376814300ba 0x418d8301063a))) (q (q (w 0x14409c816901b6 0x13405280c10b56 0x84077836b06ce 0x268415b831c80a3) (w 0x1dc415a40418082 0x3f425781dd0a7e 0xd3c143804107f6 0x4fc282833706a2)) (q (w 0xc6c1758323064e 0x23cc03b871700ca 0x14400180ed0002 0x3bc1b3836b0042) (w 0xcc415280c1009a 0x1f2a010c025014a 0x39c1b588530bee 0x8403f82a5014a)))) (q (q (q (w 0x265c02780f28083 0xa9409f834d0696 0x9405280410042 0x102400040418002) (w 0x84027c0a5009b 0xff43e187e680a3 0x3cc0c9870507fe 0x17601280a5054a)) (q (w 0x841b583cf0001 0x1e5402e40658082 0x106020802100ca 0x2941fb83b5111d) (w 0x176010804101d2 0xd2c032c34108fd 0x3a4052805d0fce 0xd0a02ec0210082))) (q (q (w 0x7ca077c47d0906 0x2d610280b5039e 0x442980df094a 0xd341fd816701de) (w 0x174193813f0696 0xa9402080e501d2 0x1060128021014a 0x17603f80b50ddd)) (q (w 0x172032c065067d 0x1fc429893901be 0x3a407280a5054a 0x26e202ec0010042) (w 0x39c02740b580a6 0x1d4341404f8042 0x13c0298021009e 0x2941b180f2809f))))) (q (q (q (w 0xcfa027c05d009e 0x132029c2b905de 0x13c06980a505f2 0x2d417d40df8042) (w 0x8402780d700a6 0x132029c0df014a 0x13c069805305ee 0x1dfa027c021014a)) (q (w 0x20843da80f30322 0x841a086050e22 0x120c143804f0082 0x14e052805d08fe) (w 0x39c1b587cb03a9 0x13c02e802100a6 0x14e241847f050e 0xc74363836b07d9))) (w 0x103a05ac02100fe 0x30415f836b06ca 0xd38662 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(3,1026919682631073927),(6,8412526041763293757582),(8,1026919682631073939),(10,80274013634694),(11,12618009843415447429145),(12,1121523315909451977),(14,102816686727334),(15,118761685377159),(16,116012369559703),(18,229),(21,65289410570967669760229511),(23,4624946521289065194346043797512329),(24,1441184320109928477),(25,12214255649),(26,50780788066544879878111366),(29,94904920041278295457079351),(30,9187460451637516640371),(31,34760233285631685872205855),(32,123709219790999),(33,8412728726287990104209),(35,7637740256724490731654),(37,11745411211),(38,932332543839125638),(39,116012369928343),(40,950373330963218566),(41,8523382166384576512151),(46,116012369764503),(50,117661972979858),(51,123707273224246),(52,127005338247303),(53,7637776292119451017247),(64,8117481711128026448011),(65,12214747190),(66,2213861508018545573910),(67,65289705754905495026737299),(68,208915598835771),(71,1013430327178403985),(74,1008908581581832225),(75,614085966194338458522377404448),(76,1116978477884399644),(77,10604478497),(78,310374076702168319229126953599075557261464),(79,8264852994036614610977),(80,123155503128600),(81,102266997989527),(83,824250002012627091),(85,950359589014364275),(87,107212853936161),(90,8486452647240779817111),(94,123708816728209),(95,534854175943384603354314457224),(98,8043465012764586795031),(103,5756041752418271371295),(105,1540347084393595031),(110,86871620321313),(117,614087780653114179370368262241),(120,963870386419859607),(122,118210050777247),(124,614083246406513842272831848534),(125,1013428126947156118),(128,8265123215508995792923),(130,1008913529519095841),(131,11585118278274758623263),(132,129665337582666690517983254),(133,128653329702943),(134,981904030141407347),(135,284755831075917288663650066470),(140,579410947757369242907366965270),(146,122407096840672632358789126),(147,12618550336945597931607),(154,1040449174217416819),(158,86871887847452),(163,136351656902713),(164,1040427732599824519),(165,2332717292293651395036583345496090),(166,26297162157928485549760526),(168,56523960509000858683441290),(171,583961764442307558823894739001171610361888),(173,4462669911486872350414054800654482),(176,3579064684661128249358),(185,104576695600647841765367834),(187,8264852999535111446559),(189,8043600154838469697559),(194,981883686357368922),(208,4543675746829500006292267658739846),(209,54979071401994),(210,36574286205931623916429337),(211,2900067),(212,74961924229789240857280646),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(216,36574249186331140179812377),(217,873791246241448070),(218,873793445264703622),(219,873797843311214726),(220,6863017558368448749683),(222,626468390562272581384421376207),(225,68917073725751215067996305),(229,74961924229784845294100595),(233,14362820694),(235,128106460790951),(237,846816880043695580120248672326),(238,9150625516333104226419),(240,1117019716349010086),(242,68917073743772762751893657),(244,103367400765086945107173401),(250,5111707018196975146580953457221654),(251,103915594293390),(252,4624946528846954662411009099276440),(254,2408728227775945879062373678428570992215564314),(259,8523328103394617475210),(262,14564114486),(265,1860019635412680746),(266,100617327632498),(268,13893066891),(269,1121530462734835865),(271,579421832554398342737652990090),(272,6863013045421294633075),(273,12802558334100885135386),(276,9187523502580377649304),(280,75264635128894884081246356),(282,11437499272096421175334),(286,75264044999728158022541457),(287,9150625516331157872755),(288,9298167939323516395550),(289,37783396492987537794793501),(291,113260302106657),(292,571983612963129055019895357466),(298,37783396492986988307603485),(300,100617461899411),(305,9187505471138766872729),(306,968361891486392462),(308,74960558977053760920043654),(311,1099002567986659442),(312,1687666),(314,75263934278737916188688529),(321,8634058125027579355278),(322,1441220608355901472),(323,15705333875),(326,7158165463545855164550),(327,66196547657538609962229900),(329,563003285909766176),(340,1117019716349272262),(341,123314123386405015691821122),(344,1117019163707097185),(349,9187491965288492302489),(352,118211795427475),(353,564565645499289536211063136401),(355,8523377665534265466995),(358,123709487775768),(360,940931153109909574209830871072),(361,569521335145023207765188395208),(362,76473745596118426648592544),(363,981902930294153331),(364,68917073748282960992985282),(365,15637995687),(366,896308694488260742),(367,1008925627570028688),(368,136903225057464),(370,968360791773462561),(371,9298212978613895528480),(372,1116994974383554617),(374,7674534665130150518817),(378,1058469621383405766),(381,1053962173263995018),(382,10551929453568162258958),(383,1237127),(384,113813212414094),(386,7674768884197953249422),(387,8265136754352538648718),(388,71637267482341324170477710),(390,247725469376651278),(391,69823399137573463825858702),(413,981901281160478835),(414,128653061464119),(415,981902380739747986),(417,981902380672106611),(418,136905641074802),(419,916113110199326003556279271458),(420,27506087995559712257204246),(425,1135043459364593779),(426,5132029054579331801896032163569809),(427,1040427732532715665),(429,66496713050082214595928203),(432,859166961513258265664530341919),(438,14497276099),(439,7969961829224621981831),(441,1360014),(442,8412728725738234290321),(444,37783396492986989851140125),(448,544988887064698912),(449,1117015867252736089),(459,1139547610493493461),(460,86441553675610017862246425),(462,11807051193449007480864),(465,9187505488733100589209),(466,1013397337870123150),(467,614086269459036254273870692496),(468,69823472938063306794852511),(469,7969808679346279465096),(479,117269494288334069109948482),(480,7637875372410832822414),(482,2072666),(490,123155772473377),(491,8412710713539151020189),(492,70730204146717879035895949),(495,75264044999732556069077149),(497,9335079443521531822237),(499,41875225666782005104206695762565955729),(500,5111731788788256146312184233951377),(506,129206509420683),(514,1058442130840871051),(515,70125962498741015371522135),(516,7637740263871517638790),(517,9298280537014675341427),(519,14362787926),(524,75264044999737504878420162),(530,37781108803955435071840278),(533,1121523314097250473),(534,76171514150217021142925427),(542,941344690761965702),(543,138554371571884),(544,8412728727937257513105),(545,517286689366230118061172669833153459150879),(547,8523364132191635693601),(550,1135044009322422387),(553,564568667629312569306548215953),(554,1013428677710037149),(555,9298280537015010918515),(558,75264229494205337832972438),(561,1058459725644046478),(562,104580717175506793973563451),(563,1013410532143898771),(566,76472970819346635487961241),(570,2072690),(574,1925234),(575,1794162),(576,1532018),(581,1013406134097363089),(583,788217906391654539),(585,9039918025895102906524),(588,1013393482733314071),(589,963870386419859479),(590,224856839192610),(591,287236849089221411937397956634),(592,3514655),(593,3547451),(594,113810863284368),(595,837768498281513018),(596,3383583),(598,2547999),(600,3547423),(601,3187043),(603,1040449725382910154),(604,788217906391629963),(606,7674768860558251925640),(607,8412566580757211185309),(608,3383607),(612,3547447),(613,3383611),(614,3416379),(615,11745411087),(617,136353267761209),(618,80273610948675),(622,176478126571552),(624,711649014735487006),(626,13892706443),(627,932353985255563403),(628,86441553801713007995387935),(629,123155906691105),(630,3383639),(632,3449175),(633,3514711),(635,3383643),(638,3514715),(640,126453636219014),(642,1026942225236975816),(643,544988887131815968),(645,11437373169657520209951),(647,34760233285634434651275295),(648,702641815480746012),(651,3383667),(652,3416435),(653,3449203),(656,75264044999732006313238673),(657,128652659474566),(660,3449209),(661,11585253399457786454071),(662,824246703410585742),(664,3416445),(665,27808651491856696322809878),(667,8043618172539943247899),(668,3039553),(669,981904029939548275),(672,11585118278274758623261),(673,68917073743775511530954897),(679,8412728728487013326993),(682,1013426478418354370),(691,75264155693711646371971219),(697,14362001441),(700,1040432681274695731),(703,4766938247725361725835215040094342),(707,1441184320109936669),(708,11843327641718031310870),(714,69823878766430177478303894),(720,1139534415279685789),(724,27808651527870649867649046),(731,113260167143483),(740,1040445326933483655),(741,37782326473739374294351901),(742,70730204160228680669446282),(747,113259496685702),(751,1008886590141939808),(752,129204361617547),(754,86441553801710807428620317),(756,123155503652897),(757,562999986166915101),(762,13893132447),(764,8634058125027579117706),(765,8412728729037172129949),(767,1040449725315375251),(768,68917073725758914401157277),(771,788217356501565579),(772,1058459725644292241),(778,50478224155869445255217178),(785,9150593986729276547159),(791,9150593984536695742522),(797,554662123266328911722218397792),(803,14497112150),(808,2072782),(826,8043744286519219970071),(827,1441218405239021600),(828,1116992773615460380),(829,188030850195478),(833,1392782),(865,15436734607),(866,1026942225639678146),(867,113813011112078),(868,2629919),(869,12654984380961251581974),(871,1117019166458708057),(872,10551947470165694996502),(873,34760233285634986286137366),(874,932357836364963985),(875,37783396492985339107278880),(877,8264979067335235330075),(878,8412692696941886718105),(879,37783211944481459865608224),(881,9150625517433353994438),(883,8523422700980246069390),(884,8412692695292820635790),(885,8412670175645416308881),(889,118210990121095),(890,10551947470165694996494),(892,1013423728900579470),(893,1013406134097330321),(894,10551974489564368805902),(895,2629947),(900,968361891486441614),(901,968361891486449817),(904,932341340871843994),(906,4219253764885110406635521900691482),(907,932356186829086859),(908,75264192533107112520679456),(911,2580767),(912,4612208486017445126173),(913,6862904954082770862138),(914,76472970819346635487969433),(916,9335065931070697578586),(917,123155973791840),(918,2629943),(919,26297162157928486757777430),(920,1292580927314640918),(921,26599578080260235488083990),(922,309521584070549423609117614102),(923,37782510941167465194053654),(924,1040432131183337622),(925,9150593984536427307062),(926,1117015865104793657),(927,932333094467510411),(928,720663361889706131),(929,11745321099),(930,129205167055014),(933,14430003350),(934,932341340804694166),(936,18136064257745605194104854),(937,986406526632845459),(938,127005875363982),(939,3416411),(940,1013430876330262673),(941,8301967191003851128991),(944,1040432130981970062),(945,138548934582331),(946,126456320720957),(947,29319808829438023770046493),(948,15503745190),(950,8265123215508995563547),(953,972895731307700371),(954,571997214079711165617330774162),(957,1121523315305160857),(958,1135030266030686301),(959,123159598211216),(960,1040445877024596103),(961,113810057846814),(962,118761685803158),(963,3039543),(964,65289669010057027776749704),(965,1008908581313396769),(966,102816082665614),(968,9298275992726473170974),(969,8486466158039661658246),(972,8265127720761850642528),(973,136349642858551),(975,932333094467477639),(976,1058466322848465038),(979,13651108582383788974135),(980,11585073225236054728730),(982,13892837519),(984,1040449725315760270),(985,932341340871843987),(986,936862535503962271),(987,8412728726839155589314),(988,8412683685342639022215),(989,68917073689725718932742301),(990,9187505493132019597506),(991,1121523315976560841),(993,8412728729038447247554),(995,111829918476942290041921591),(996,12618090910408166268950),(997,932356186829086879),(998,1013428127618302105),(1000,87421711687819),(1001,123709555318944),(1002,9298140883638609731611),(1003,123709823721632),(1004,127007485976711),(1006,26296202859679909463449626),(1007,16980033590),(1008,123155772538913),(1009,824246153520504977),(1010,1121520016703504534),(1012,4543710409148386094868209466605594),(1013,12618550290764498919494),(1015,981886983818403975),(1016,10551803340134145040406),(1017,62871522074282909435568268),(1018,1040449725517127830),(1019,114363102093451),(1020,129206240796814),(1022,788217356233130129),(1023,986376289995956366),(1024,1040455772025577647),(1025,2535585955985303143781221217329166),(1027,3579064684661128249366),(1028,37783211944481459865616416),(1030,123155906789409),(1032,75264635318071910108684488),(1034,4612208486017445355549),(1036,127005338452137),(1037,8117283551094550700171),(1038,10551929453568162258970),(1040,1040455772629491847),(1042,229256563949628),(1043,1121530461929537689),(1044,27808651550416138681237526),(1046,1040450275608510671),(1047,37783211921946417352228890),(1048,1884303),(1049,10551947455322220896270),(1051,226507784683580),(1052,2072806),(1053,1040432130981806131),(1057,1013428124329910414),(1058,100617059156103),(1059,1040432681274695830),(1060,972895731106177177),(1064,7637780809464249835658),(1066,9187505488733838868674),(1069,1441220604195176480),(1073,968361891486474387),(1074,968361341193633816),(1075,1040455773166624934),(1078,1044962121573064870),(1081,127008761045127),(1082,963870386017198219),(1083,1013423729169129617),(1086,1008892086827352125),(1087,100617059377294),(1089,788217906391621767),(1091,56826413423925238221193362),(1092,810742502202261534),(1094,87421443252359),(1095,995415378779332754),(1096,96217938935951),(1097,8412728724089973784721),(1098,1013397337601654926),(1099,129204361732238),(1101,968374537145409671),(1102,7932924198398517723281),(1104,56826413423925238221193367),(1108,65289410557456870878118033),(1109,126454441639969),(1111,1121523315976298665),(1112,1013423729169260689),(1113,9150404799260976144438),(1114,37783174879837282938126358),(1116,117112015798416),(1117,1053965472469549145),(1120,752189109372567687),(1121,824246703410618515),(1124,828762947488833683),(1125,720663362090942603),(1126,824246703410593945),(1127,58639691477383589835980938),(1128,58639654547857848767987850),(1130,11409866894),(1131,127558852821175),(1133,123159128031265),(1135,1026919682631098536),(1140,103367622207080622914215958),(1142,127005875363979),(1143,968375087236817043),(1144,1040432681274720431),(1145,1058459725174530187),(1146,11437499272096421175318),(1148,810742502202212376),(1149,128654941454504),(1150,1121530462130839705),(1151,828762948898177171),(1153,68917073743777711762563266),(1156,98967590600848),(1161,4543799548086983461980589080707103),(1162,9187491965288492294297),(1163,284753715345052498618726211606),(1165,136351656837177),(1166,6863017558368784269427),(1167,788217906391629969),(1169,129206509232267),(1170,126454441189409),(1173,1121530462734844057),(1174,1013428677307007121),(1176,8412728714190879137937),(1177,66498483964537087903039633),(1178,932341340804661275),(1180,8670902060383414247575),(1182,1121515068766724249),(1183,616563056637867653262143127709),(1184,3186787),(1185,563013729122713632),(1188,810742502202245148),(1189,123159128014881),(1191,1135035763588341853),(1193,1022435325195247754),(1194,1040450275608486038),(1197,986376289995833483),(1198,986376289995858059),(1199,824246703410520199),(1201,8043618171438351753274),(1202,8117553800061904306330),(1203,71031550054307812940587142),(1204,1053959970750406745),(1205,127005942538415),(1206,8671005660219421614219),(1209,981897980947972123),(1211,824246153520562329),(1212,65288783368158364753363089),(1213,123155504037921),(1214,5756041752418271895585),(1215,1013397337870090382),(1216,13893034119),(1218,65289853522512868277403784),(1219,13960339651),(1220,71032804631086303169601739),(1221,1540340479806816278),(1222,123709555343393),(1223,927825094242934871),(1226,1013430876867133593),(1228,85772108693537),(1229,837755302798901281),(1230,873778601589293190),(1231,87971601817739),(1232,86871888756769),(1233,113260166914079),(1236,128657893105695),(1237,123155906756641),(1239,1008926173902356513),(1240,128657894129697),(1241,981871590655082529),(1242,9335079445720152088721),(1243,128657894080545),(1244,13892927647),(1245,65289927079803932852248712),(1247,86871888822305),(1249,7158178969948368552070),(1250,819742001720664094),(1251,1117015863494377505),(1254,1139534415279677597),(1259,12765664863547799822362),(1262,1013430875927601309),(1263,13893132430),(1265,916151800548384049514618216498),(1266,12765556771658043711519),(1267,1116992773749678110),(1268,11806479223651947700256),(1269,1135026966690013277),(1270,138550948626493),(1271,1116979579207491614),(1272,75264044999724857205956753),(1273,12550651934),(1274,104576326557677776622018591),(1275,7859263322892843270280),(1276,12618117935304398225478),(1277,37782289436121743336136726),(1280,75263934278739563174346897),(1281,13892722831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577759,get4 s2577759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c02980b50001 0x2d63e5800080a7 0x13206fc021009e 0x14c09d80df0046) (w 0x253a029c021014a 0x10434c83f108ea 0xdac05280530686 0x17406984ed0a06)) (q (w 0x2941b5834308fa 0x8402780b500a6 0x39c1a1847c809f 0x14e17d80a50042) (w 0xee406fc7110001 0x8c18e830100a6 0x5d4010805100f6 0xd440404023809e))) (q (q (w 0x1f8419282c30a0a 0xc7418d830112f6 0x104152887506d6 0x1d4027817500ba) (w 0x14601280210046 0x1df2029c17509cd 0x46c34683af08ea 0x1dfc03a881b02de)) (q (w 0x34c277847d0eae 0xcfc447835100a6 0x10405283310686 0x14406b802302ea) (w 0x10602e804f0042 0x1d4027817512b5 0x1fdc0b740518042 0x8c03a80510082)))) (q (q (q (w 0x8602781750042 0x941b483890dd1 0x10619d82708047 0x1c92027c0250579) (w 0x9436e4051804a 0x17601287b680a7 0x1b8a03ac0250ee9 0x94374407b804a)) (q (w 0x29601288108103 0x42069c0250f79 0x940034011804a 0x3be0128854800f) (w 0xf5a079c0250d89 0x941d140fd804a 0x4fe01286008273 0x1ee20a1c0250831))) (q (q (w 0x941f14159804a 0x5a601286e682cf 0x24fa0ddc0251125 0x942a741bf804a) (w 0x75601283de8383 0x237a0ecc0251261 0x944c441f3804a 0x85e01287c28403)) (q (w 0x98a15ac0250bf5 0x940064263804a 0x70e01281c2801b 0xb4a15bc0250a85) (w 0x9425f42bd804a 0xb4e012846c8587 0x1baa177c0251369 0x9429042f3804a))))) (q (q (q (q (w 0x8f6012823c85f7 0xc2216ac02505a9 0x941f44309804a 0xc5601289f08623) (w 0xdd218bc02508a5 0x94481431f804a 0xc9601287ba8647 0xd520f2c02503c9)) (q (w 0x942204337804a 0x6f601281bc867f 0x16521a0c0250acd 0x9404e4343804a) (w 0x7e601281f8813b 0x10a017c025005d 0x9416c4043804a 0xc436487f0804b))) (q (q (w 0x222018c1790192 0x11444f985af0a6a 0xb661c780dc8113 0xd2e32280c90cf5) (w 0xd36416802112a9 0x4c40aa40ef81de 0xa7c3d3413181fa 0xa6c4f24155853a)) (q (w 0x24d42d84355853a 0xa7414d83550766 0xd9e1c6834c86c7 0xda614e829913f1) (w 0x11f21b5c0710a91 0x55632b851d02aa 0x18a41bac4850cad 0x248c2f9415582aa)))) (q (q (q (w 0x304073867a8723 0x192401f83630b62 0xa7c03e82cf0f42 0x135203ec657053a) (w 0x82c32b807d0722 0x194c2f983750c52 0x1f60aa84fd09e6 0x46c09b83b30c91)) (q (w 0x19ec2d880c10e9a 0x17cc14e829b0696 0x4de0aa84fd09e6 0x18a42d8817f0731) (w 0x3842b686490c9a 0x8c3d08201090a 0x55425087b102d2 0x194c09b82cb069a))) (q (q (w 0x80617a805c82ff 0x5fe2f9836b02fd 0xea402f86fd0b61 0xe1c180864d0ada) (w 0xaa41a0838d072a 0xd34165817f050e 0x17cc329807d026e 0x1f632081550942)) (q (w 0x46c09083a50b1d 0xa6c1aa83b30b62 0x1f423e4137853a 0x11f432b407d8cae) (w 0x5fe0de83f682ab 0x6f60b4807f0be5 0x1ce40e7804b11a1 0xa5c32085f300fe)))))) (q (q (q (q (q (w 0xa5e329807d0c1e 0x15b412f88470be5 0xda4060837f0cba 0xa64322867b06be) (w 0xa6603e860f053a 0x1f430780e90379 0x13cc32982990c82 0xa5c104844b0a3a)) (q (w 0x19340aa829d053e 0xd3407984b6837b 0x11a41258846852f 0xd341bb88f312a6) (w 0xa6e0e788670596 0x23cc32e895308b9 0xb2c1a6886d0536 0x149414c864110ce))) (q (q (w 0x112c28e851709e6 0x55414e829f0412 0x194c2f981cf0c9a 0xa6e32b807d0c1e) (w 0xbd625884cf02c5 0x226c071804b09a9 0x30417a84f50532 0x16c40c0829b0e72)) (q (w 0x183c0e7864d037a 0x38e32985f300fa 0xb2c1a683850101 0x11dc14381ca837b) (w 0x4dc03f85b08533 0x4de2f980e306aa 0x19ec22580c11075 0x4dc27d84f10a36)))) (q (q (q (w 0xa7c40086410596 0x55403e860f053a 0x22c42a4407d8be6 0x10c432085f301c6) (w 0x195c241864900fa 0x1f61ba86530c52 0x38e2408485050d 0x37209bc45b009d)) (q (w 0xa6e4df8155863e 0x12b417e429d9356 0x16cc0be856e853f 0x416009810485eb) (w 0x21a0c1830b0d 0x23fc48e41f183e2 0x8dc256815e8697 0xd7e2e687b086ab))) (q (q (w 0xd8e1a6839503b9 0x6644dd81df0225 0x22d20efc0b1071e 0xda612780c302fa) (w 0xad21b5c5890b0d 0xe3c4244375873e 0xe460c6891e86ff 0x216a1ccc24f06d5)) (q (w 0xd021cfc3c309ba 0xbc0484341849e 0x792017c3270126 0xf6c2aa41e586ea) (w 0x7941bac3ff07f6 0x82c1aa41e58332 0x49603e81248747 0xefa155c07d0555))))) (q (q (q (q (w 0x9ac0e9407d80fa 0x5de0ae817684d7 0x17a21d2c15d0a6d 0x57403543a987d6) (w 0x546005815080d7 0x55a0bbc1771225 0x14ec3fa415786ba 0x23b435843af869a)) (q (w 0x1ac21dac0010906 0xc5c4df43b78906 0xc5e0ba880d1342 0x1dc17b87b1076d) (w 0x4660a38118876f 0xefe06487311039 0xf3e2e080c90c41 0x1dfc18380650775))) (q (q (w 0xbdc03b83190016 0x2592032c743076e 0xa3c40640f381e6 0xd60ba816f006a) (w 0x126c20382290231 0x3f405d835b0fa2 0x84a05dc40f001e 0x18e431084d70416)) (q (w 0x22c08940fd852a 0x3dc0d080b9022a 0x51c0c884b88117 0x3f412584730116) (w 0x3cc01a80bb13da 0xafc36388b105e6 0x121c23c84830632 0xed40eb81c508fe)))) (q (q (q (w 0x12c03a81c90e2e 0xc1db87930016 0x1d0c101804503c6 0xd6007807705ee) (w 0x324397820b0c71 0x842a2874d0a7e 0x19410b83bb0662 0x11fc02581c5006a)) (q (w 0x103c3a18483090e 0x1c5c36382bf076e 0xed417b800f00ee 0x97c4b540358002) (w 0x1964238000808b 0x203ac1ef0001 0x7343a2407783da 0x6c0e682208117))) (q (q (w 0x81423e808b000a 0x74a00dc001039a 0x1532045c0c102d2 0x102205cc06d00fe) (w 0x1ecc20440bb9182 0x1534079c73f0f3e 0x62405081750002 0x3de1f583d509d6)) (q (w 0x2b207ec0cd0ff9 0x123c2eb4115821a 0x407e894b00d2 0x62405080f702ea) (w 0x3cc000406987d6 0x220c4b3800c81e7 0x43d9889706ae 0xfac0c480a102ea))))))) (q (q (q (q (q (q (w 0x1a407b806f13be 0x3de0c085ae80d3 0x208cc7b3040d 0xab403d416f9002) (w 0xe3c076407b8542 0x277a0c8c74b06da 0x190c00081ab008e 0xd52023c0130356)) (q (w 0x82c12981a18186 0x1ea437f86768357 0x7363aa80008393 0x20f6c96b0001) (w 0x9c1d541ef912e 0x218c31d420381b6 0x26604c85a4840f 0xdc2031c0630001))) (q (q (w 0xd3205fc0bf130a 0xaa011c1690046 0x232015c39301b6 0x5c2046c0930616) (w 0x1e4000409382ea 0x24e073809300f3 0x39c109c07902e1 0x2425e805c81cf)) (q (w 0xa43f9422181ba 0x1c16487888053 0x2402d8059009e 0xbb41ff84ea800f) (w 0x26aa02cc09302ea 0x5d402c825387fe 0x5d412940598126 0x53c01542538126)))) (q (q (q (w 0xae00483f9056a 0x45c08880b7000d 0xac27580270406 0x5d402c825301b6) (w 0xffc40640078126 0x1e0498175000e 0x18ca015c9250d2d 0x9c25e405981ee)) (q (w 0xe3c029880d09d6 0x1c049800902ea 0x26ac110800681ef 0x24c07b89bf02ea) (w 0xe2c02e805b0052 0x3dc4d589bf01ba 0x24c0048175000e 0xe3c15a83fa800f))) (q (q (w 0x5d406e84eb1342 0x1c17180930012 0x26ac18f89be8053 0x24c0048029004e) (w 0x24c004829a804f 0xad4020836e8053 0x2dc2aa83fb07a6 0x4440038009000a)) (q (w 0x5d4014838f01b6 0x36c1c780bf004e 0x9c00281750052 0x1bcc046804e800b) (w 0x36c08880b7003e 0x2440689ab004e 0x24c002817509d6 0xe2417988da803f))))) (q (q (q (q (w 0x144d584eb003e 0x160048093000e 0x23a003c4831361 0x5f400a82cd071e) (w 0x265200fc00509c2 0x55400383d302ea 0x7e003801f001e 0x26fc4d0800f067d)) (q (w 0x9c06784e0804f 0x7e0038005003e 0x4c4df833f1341 0xc7c16c83fa804f) (w 0x7c009802707a6 0xfea003c175000e 0xf4c1dd82a303f2 0xf340dd8998803f))) (q (q (w 0x2bc0ba83fb07fe 0x9415b8998804f 0x7c0578027070a 0x5d40b680d701d2) (w 0x963fe8000803f 0x54166802790ca 0x4ec09685110306 0x5d43a98005003e)) (q (w 0x242443b85d6803f 0xee40db81b50366 0x5d43a980050276 0x2422014c01f054a) (w 0x6cc0c188f9067e 0x1428881b7036a 0x2662020c1750ea6 0x5d4020870b12ba)))) (q (q (q (w 0x277404e83248083 0xa4020870b07a6 0x5d400f82a5066a 0x5401380a0803f) (w 0x1d4c00285df0312 0x9e003801f02ea 0x1c0138175133d 0x1844be85de804f)) (q (w 0x1f841ea80d702d6 0x5d43a98005004e 0x1e62013c007003e 0x9c09d812d12fa) (w 0x5d40038753003e 0xbcc18c4007800a 0xf5406b8024803f 0xddc1a640258fc2))) (q (q (w 0x940ba8206804f 0x10644880008053 0x940ba817110c6 0x23c06b83a8811f) (w 0x5d443140298052 0x5d44cf8005002a 0x960128029011f 0xfec13882d70569)) (q (w 0x52014c05d06ea 0x2a41bf4093933e 0x210c0b680490282 0x5d4047899901ae) (w 0x99a003c025000e 0x44c016889d036e 0x21241a889f70672 0x5d450080050376)))))) (q (q (q (q (q (w 0xffc06b838f0f0a 0x175a016c175071e 0x2047c00501c2 0x23e047809d8df6) (w 0xa8c0ba830500b9 0x23c037887707fe 0x70c4a4406f82ea 0x6dc0da81b30306)) (q (w 0x23e0ba8265000a 0x23c036c06d0001 0x1402047c2cd06da 0xa9c15080130552) (w 0xca4047838d00ba 0x94002802d00de 0xaf41fd402d800e 0x1741958033088e))) (q (q (w 0x5d4005889d0652 0x1c0168001001e 0x15c048406f804a 0x18400783ff00ba) (w 0xc9c037405782ea 0x94003802d00ae 0x96007831e800f 0xb62c681790b5d)) (q (w 0x26a02bc9a30b69 0x26a012c007004a 0x1dcc07c4061800e 0xd740dd805d062a) (w 0x176194800502ea 0x17417a838f06d9 0xc7c009819080bb 0x94030805d000a)))) (q (q (q (w 0x77c21e4025800e 0x140ba80d11376 0x942a6405d871e 0x2012c00711b6) (w 0xd34015404b8096 0x13ac082832100a6 0x18601280071356 0x1400a800f03c9)) (q (w 0x1c06e89a100ba 0x960308025064e 0xbd414d4061931a 0x23e003806f9356) (w 0x23c01281750f99 0x236a047c0070056 0x2a449940af800e 0x2c41608371009e))) (q (q (w 0xa5c05740a981a2 0x4c15a804f0606 0x22a2057c08f0582 0x17fc46d40bf8726) (w 0x16c0548153071e 0x5d405f804f015e 0xb040688013000e 0x26ea02dc0b1011e)) (q (w 0xe3c0ef80fb05ba 0x140ba805b09d6 0x34417280d1000e 0xd3446d405b800e) (w 0x1860038061011e 0x1402d8063013d 0x1c030838f09d6 0x13ac04f80550122))))) (q (q (q (q (w 0x16c030838f101a 0x94003800502ea 0x26c2003c00700de 0xffa012c007090a) (w 0x191c0ba82c10376 0x33a02ac38f06ba 0x191c02a84e10086 0x941c7800506ba)) (q (w 0x5402e83fe8087 0x5d41c780431342 0x160378025000a 0x7941c7892d1341) (w 0x3c0128175053a 0xa2021c057000a 0xffc3e98043090e 0x1c0ba829d071e))) (q (q (w 0x16002800f004a 0x14012c0f50001 0x1f442914005800e 0x148a003c16d019a) (w 0x2234003812b0252 0x1e04167821e800f 0x1c2cf40038006 0x26c44db8559030e)) (q (w 0x2003c17507d6 0x840b840298f66 0xaac1f9402180fe 0x132411b40438792) (w 0x16e0f3800080ab 0x1b5a02ec42b0001 0x1b2c3e440618502 0x1be0e7800080c7)))) (q (q (q (w 0x2047c24b12d5 0x71c00040af91e2 0x2fe0e282388163 0xea066c6db0d09) (w 0x16a201dc8f50522 0xccc09186a900fa 0x188c1be837b0192 0x1a42067c26b0e76)) (q (w 0xa0414940d18702 0x189c074c3c301b7 0x1324251803a81eb 0xdf422886de8077) (w 0x17144f3850681ef 0x3ee064891681f3 0x58a082c2b507f1 0x19c2c541118962))) (q (q (w 0x44e14083790392 0xc208bc281093d 0x185c2cb869104a2 0x4ee13f81c8825b) (w 0x189436082810f51 0x54e0608248829f 0x27ec083824b0af1 0x55636884ab099a)) (q (w 0x5520b5c2810391 0x54e091828102a6 0x20aac9630485 0x61e360818382a6) (w 0x1602013c02703a5 0x197c40380530186 0x1fa2029c3770d3a 0x1cec1be820b04a2)))))))) (q (q (q (q (q (q (q (w 0x64638a831a8187 0xa040a981c90c25 0x25cc33886730002 0x22a0a9c15d0c5a) (w 0x1bd436884e900be 0x18940a784d10942 0x27b4042408b8246 0xa64000414f874a)) (q (w 0x56a0a9c66502a6 0xb1c054833b06a2 0x59c2a6819706e2 0x19cc1bb80c1058e) (w 0x15c413d85b703a6 0xe040b5850706aa 0x134c10581ab0392 0x57432186710c26))) (q (q (w 0x199c0a9862d0246 0x11dc19b40a98cca 0x194433941538336 0x26520adc62d0306) (w 0x19cc0e983e10332 0x5ac3ee85b70ae2 0x134c10581c90356 0x18b409186710c26)) (q (w 0x2a633280a902b6 0x40adc0710ea9 0x18ba0cbc54702cf 0x1d820ccc377069a) (w 0x72c0388287086a 0x6ce00081ab9162 0x1aea0cbc1970151 0x74a0c3c18708ee)))) (q (q (q (w 0x6ee1bb837d069a 0x23c2a981c38a0e 0x2a40c3800102b6 0x59c2a8408f832e) (w 0x157a047c08f0152 0x72c0d5828708ee 0x23c0cb81830002 0x6ac2a8415b8152)) (q (w 0x2a4047815b0002 0xba42838632811f 0x33a0adc1990c7a 0xccc07d803f1282) (w 0x1894105869d03a6 0xfc029834c807f 0x1aec2ae807108c6 0x56c09180010c4a))) (q (q (w 0x141a01fc0a9011e 0x154c1c08027804e 0x25e2029c91b0a8a 0x304179858b016e) (w 0xccc48b81910ece 0x83401181d30e76 0x92c12881470e7a 0xe8a05bc9df0246)) (q (w 0xd340b4820d0182 0x3ec2838618819f 0x2dc06781d30186 0x48c01f805300e2) (w 0x2a40ae800102b6 0x944013403f811e 0x1a4434286170702 0x9e04780a9007e))))) (q (q (q (q (w 0x51c01fc49906a9 0x48c105855d05de 0x197c31e86250116 0xd34165820080a7) (w 0xef40cd87588117 0x3241df8829074a 0xbac15f81d30666 0x1c4458831b037a)) (q (w 0x18340008547064e 0x2de054808f004e 0x8341c7820b007d 0x82c3ee403f869a) (w 0x246c01f81d30a8a 0xbbc313403f8246 0x6441df81131166 0x1be40e982bf0666))) (q (q (w 0x261c0008071037a 0x2dc091803f064e 0x9c04780a900a6 0x1a4c3948574807f) (w 0x4b445a81b10336 0x1be40e98675057e 0x42a88071037a 0x18c4348861704a2)) (q (w 0x2a40478027007e 0x9c0ae88da804f 0x145c297848c807f 0xd4c33984450502) (w 0x15340e582ef0806 0x18b40008643048e 0x142b9815d0666 0x15d2029c03f004e)))) (q (q (q (w 0x192c4d9855103b2 0x9c0be815d00a6 0x45c3394053807e 0x91c2a682ef06a6) (w 0x57431681230c86 0xcc33280050ae6 0xfe013803f00a6 0x574029c16709d5)) (q (w 0x1c44c5831c811f 0x131c00082eb09e6 0x3241b088f50766 0xccc04780330e7a) (w 0x271c4d784eb019a 0x6042b9815d00b2 0x23e01f8027000a 0x6ac3b481e501b9))) (q (q (w 0x5740358001039e 0x1ae013808f007e 0x15ac054ca03005d 0x278a05bc62b0a8e) (w 0x152c02888f50f0e 0x15cc0ba80dd1236 0x146019820b000a 0xc6c1bb82c50209)) (q (w 0xc9c03889870322 0x2dc091800100a2 0x1ac01980c9027a 0x15cc0ba815d0666) (w 0x9c002817d02f2 0x15d2028c08f007e 0x192c4d985510152 0x5f401f808f00a2)))))) (q (q (q (q (q (w 0x9e0ae802702ea 0x9c23e403f84e2 0x60c23a86bc80a3 0x9c23e863880d7) (w 0x9c23e806b011f 0x2a623e868c80d7 0x3b2035c06b004e 0x5a4011835f0016)) (q (w 0x4001c0710006 0x186439d85068017 0x2de12886208047 0x141c00080030aa5) (w 0xd341658377016e 0xe0434c40c382ba 0x74c05b8023019f 0x1ac01f86bb0186))) (q (q (w 0xc2ac402380a2 0xe0ae82cb0002 0x1af413d81530ab1 0x27ec042859f0cb2) (w 0x2dc31080c90062 0x8c35d800303a6 0xfc028808f0246 0xe01380a900d6)) (q (w 0x57406e854b03c9 0xf041ec80908047 0x8c19388b100e2 0x26a40ae809b02ea) (w 0x4001803f00a2 0x8e2e480008007 0x8fa013c4830005 0x19b2018c027050e)))) (q (q (q (w 0xd2c146403f804e 0xc423f4051839e 0x11e400140318006 0xc4013862080d7) (w 0x2460138638811f 0x1af2054c2510d75 0x32404880a9116a 0xa1c0ee81d3011e)) (q (w 0xfe013806b007e 0x21431c811d0b3d 0xfc23f406b93da 0xa04412403f8006) (w 0x23d435e84c308a2 0x32405486bb0c72 0xc401980050ae6 0xc013803f08f2))) (q (q (w 0x7943ac80dc8063 0xc423f403f82ea 0x119434c40038006 0xc41c40318d1a) (w 0x14c42218106810b 0x135c26c84cb09ee 0xa140d1408f8502 0x20bc047861b006e)) (q (w 0x48c1e1880302d6 0x1a2a01bc28108a2 0x3ac00040919012 0xdc34540b78006) (w 0x2441be81d3016e 0xc35a84510502 0xc31b86b70906 0xde0018697010a))))) (q (q (q (q (w 0xde01b80030d61 0x21600188390d6d 0x262048c38f03a5 0x1c4175802f0bd6) (w 0x15ec2ab819d1162 0x122412b84830d16 0x1954301866b0d6a 0x18dc14089430d62)) (q (w 0xdc04286b508a2 0x211400040378006 0x2de17588b0810b 0xdc001847d0d61) (w 0x22ac418802e806f 0x5742ab86550b3a 0x1a5c335817902ea 0xbe01b80030302))) (q (q (w 0x23ba01bc459009d 0x21fc00640c384b6 0x11400040eb912e 0x41612e81b8808b) (w 0x277c1a68387061d 0x45e1a288268227 0xb7a08ec98f0ce1 0xd343d884b700e2)) (q (w 0x14cc05b855880e3 0x2de346859f078e 0x44203dc2a700f5 0xfcc091850d02f6) (w 0xf1c2e5411182c2 0x68a09ec333025b 0x9cc4fa8039043a 0x1d5c0b288f50f52)))) (q (q (q (w 0x103425884c90946 0x1f2436984f509de 0x142b980c906ee 0xe609180330416) (w 0x242003c0070d31 0x812048c4990192 0x1fe03f87b30176 0x2ee3d985e10811)) (q (w 0x20a9c03d0225 0x1504339415d8f6a 0x7a434941618b26 0x1fbc38841658b06) (w 0x6bc0d441678176 0x5ae0f5800082d3 0x20bcc1d10001 0x1cc000417b83fe))) (q (q (w 0x5f60fd800080e7 0x20c3c1f70001 0x101400041918daa 0x6663048000832f) (w 0x20acc1590001 0x220c000419b9032 0x68e4588000833b 0x20d4c74d0001)) (q (w 0x214400041ab919e 0x6c63c68000835f 0x20dcc9230001 0x25b400041c78ff2) (w 0x73e45780008397 0x2006c00d0001 0x1ce400041d18586 0x77e49c800083b3))))))) (q (q (q (q (q (q (w 0x20f3c57f0001 0x21cc00041e98fb2 0x7de245800083d7 0x20fcc9c30001) (w 0x208400041fb8686 0x8061ab800083ff 0x20a4c1490001 0xe4400042038c0e)) (q (w 0x81e18b8000840b 0x210ec75b0001 0x8400041198232 0x2e605c80008043) (w 0x207ec0fd0001 0x41400040eb81d6 0x1460288000820b 0x203fc07f0001))) (q (q (w 0x1c400040bb8176 0x2de05b800080e3 0x11a000c1670001 0x15ca023c009001e) (w 0x1e443e34167800a 0x10a401b8470843f 0x8860e28750806f 0x1a3415f83330e5d)) (q (w 0x16fa11bc0c1038a 0x1eb41b94239805e 0x46c3b281c88487 0x35c38481a90316) (w 0xe04283840f0d9e 0x8cc31b86970f5a 0x3ca06bc2510472 0x46c0d440f38316)))) (q (q (q (w 0x1044ce42478182 0x94e09487408493 0x35e33580d708f9 0x62405d879f0141) (w 0x35c12bc1750d2e 0x35e35a866b0472 0x1d8c1b582470391 0xf52123c2510b4a)) (q (w 0x168404d426584a6 0xbfc05d409b82ea 0x19ac3d6818f12fe 0x40ca85568177) (w 0x19ac05dc0bb0906 0x26fa06bc23901ae 0xe8406980dd017a 0xe8417a40bd8136))) (q (q (w 0xa4a04dc0bd0136 0x3a435b40bd8786 0x132c29581a881d3 0x216c45a84d70182) (w 0x3a434542678502 0x11dc31b86970906 0x812015c02b01d3 0x2540ce85470e46)) (q (w 0x19aa04ac1750f16 0xae074802b04ae 0x12ac26681070d6d 0x48c105847702be) (w 0xd3c21640e98d16 0x103c01e87e5014a 0x3a406080c90122 0x11dc11984830b7e))))) (q (q (q (q (w 0x19ac31b80d70056 0x93c48a856a807b 0x2ec01540918496 0xf6335803d014b) (w 0xb405dc3150a8d 0xfa016c1750c56 0x57e0ba80e9837e 0xac32a80e9040d)) (q (w 0x19ac01e817501ae 0x4069837481d3 0x19ac2fa8483043a 0x35c01e817501d2) (w 0x50c0ea40018056 0x10a015c18f06ea 0x11f201ec293093a 0x93c0d040018002))) (q (q (w 0x13a438f810681af 0x93c063805481d3 0x1560b2858309ea 0x27b42d287d50295) (w 0x1a4c199805501e6 0x50e31f820b0d3e 0x52e12780c71169 0x59614a872d0a15)) (q (w 0x3e20d0c0c90849 0x6fe2e285bb06fa 0x267207cc0f90b75 0x1eb40ac81fb01c2) (w 0xb2c1bb83f501f2 0x21d410140e1869a 0x23d408484c681f3 0x63409481a90182)))) (q (q (q (w 0xe0c07c8119009a 0x8cc20780f3028e 0x34434240f983d2 0xccc0dd809681a3) (w 0x25e119840f01a2 0x25c3b383810b45 0x8cc20780d10666 0x1664080813a812f)) (q (w 0x6fc07c80970d3a 0x9c0ad8483081e 0x38204bc2330002 0x9c119809700f6) (w 0x9c2da40978002 0x386431816881a3 0xe7c07cc4770ce5 0x199c332867104a2))) (q (q (w 0x25e04b862d0906 0x403d808b01a1 0x39c4cf80e081a3 0x19ca070c07b031e) (w 0x264332867104aa 0x120c23b862d01c2 0x403d808b01a2 0x14e44f440d1812e)) (q (w 0x16e423b85c7043e 0x1714119840f0906 0x34400080270b5e 0x63c4cf811881c3) (w 0x55431f40e78002 0x39c2c6848308ee 0x18f407080970c5a 0x5b40c9857081cf)))))) (q (q (q (q (q (w 0xdac08d80c1018e 0x9442db85930392 0x94c2eb41018ce2 0x3e2084c99f033a) (w 0x424338811d00c2 0x1860c7899f0232 0x15d42cb80c70731 0x158408d813a81f3)) (q (w 0x47606080c70352 0x131c2b084f311d1 0x3e408e88f506d6 0x3e6133824705a6) (w 0xb4c1b580c70b01 0x99c07c86c10b46 0x1b02030c0610202 0x3cc1698679025a))) (q (q (w 0x94434886710666 0x82c24180610f36 0x25c00080e101ce 0x18611980d1081e) (w 0x4c2d9804d0bad 0x9c0308009001e 0x49413940618002 0x130c0d384cd0a26)) (q (w 0x7140f18235021e 0x82c06583730d06 0x16e403181671406 0x16ec1be85b50906) (w 0x2714030816709d6 0x169c2d782330b8a 0x22204bc001004e 0x17142e3821f0a36)))) (q (q (q (w 0x2241f0803e8113 0x16d40b384830b72 0x16bc04b85b5040e 0x9e0308001004e) (w 0x199a01fc1b90231 0x5d4013803f00d2 0x18b2044c00100c2 0x1840ba8027007e)) (q (w 0x30404e40978002 0x1f5c1bb83a700c6 0x15c204ec9cd07c2 0x199404e8353034a) (w 0x27633881090906 0xd4c33988150131 0x120c332833308ee 0x25c3388251013a))) (q (q (w 0x4013803f0112 0x1840b3800502ea 0x9e23e800100f6 0xde09c803708e5) (w 0xfe13e8519068d 0x18602e81270ef5 0x41ca834d0ccd 0x33406b8577004e)) (q (w 0xa4a03dc6330416 0x10a409b40898796 0x276014804c812f 0x162065c3c307e1) (w 0x13dc28180cb00d2 0x18c41e18333075a 0x11dc00086330c7e 0x171c287869281a3))))) (q (q (q (q (w 0x934286803c81af 0x176c33a81650076 0x8cc20786870b72 0x2f401ec2810416) (w 0x3a434240bd8502 0x103c06b80bd0b76 0x2f6201820b0466 0xd9402f82bf0639)) (q (w 0x140c25884ed05fa 0x38606483f10a1a 0x11c202cc09500b1 0x129c1308473012e) (w 0x5c2b5813900c2 0x18c4077840f0666 0x9c119862b0c66 0x1c200bc4830002))) (q (q (w 0x10e2030c0ef0546 0xbe41fa804b083e 0x11c21c404b83e2 0x32a023c2a70546) (w 0x5c276850300b2 0x11dc319863f0c62 0xccc0fa40178906 0x1c62e386930192)) (q (w 0x61404ac1391279 0x90414940978aea 0x52c04b80e90b76 0x120c01380710502) (w 0x82c23b843f008e 0x26ac04a80108197 0x13c4dc80cb013e 0x10dc0e781ff0f7e)))) (q (q (q (w 0x103c02382eb0862 0x12c119802700c2 0x5c0008477087e 0x1a4c0a580968197) (w 0x39e09c88fc812f 0x158a02ac0550d3d 0x39c02a814b01d2 0x13c0f9845b012e)) (q (w 0x2f40e787bf0872 0x184207843f008e 0x134202ac20b0466 0xb6c136840702ae) (w 0x1df4341837303c6 0x3f4100818d13da 0x134162832f0052 0x15405a87ad02ba))) (q (q (w 0x9c030840f0906 0x11dc21f804b0466 0x32c01180170416 0x25400640178002) (w 0x280c00f81390ef6 0x5d404e84eb1356 0x12c0658023002e 0x10fc02380270002)) (q (w 0x27ac06d400d88ee 0x11dc31686670ce6 0x7e0c58108802f 0x34011c483002d) (w 0x12e4658248808f 0x199c0c080690b69 0x4006804700ab 0x11e199814c801b))))))))) (q (q (q (q (q (q (q (w 0xddc1ca805f0221 0x8cc1a6815300f6 0x1a1203dc0270002 0x157a01ec693007a) (w 0x1ec207803d01d2 0x151c10582330a7e 0x11dc241800d0332 0x102c27987ea812b)) (q (w 0xdcc13681d709a2 0x25e15f843903c6 0x25c219841f11a9 0x103c0a185510502) (w 0x1eb405a81530612 0x8cc2a3820b012a 0xae42418477004e 0x341788199055e))) (q (q (w 0x3cc1ea40958002 0x66404a84eb12f6 0x15400b400d801a 0x362418001001a) (w 0x38200bc07b0a7d 0x103c19980d105d6 0x6644dc80610b5e 0x18fc31885470786)) (q (w 0x9c00082330c66 0x120c006816b08ee 0x1eb4501801680c3 0x120c013800102a6) (w 0xdec03e401780c2 0x3ec06484b30b52 0x171c19981a70246 0x82c356869301ae)))) (q (q (q (w 0x82c074803c80f7 0x7ba01ec233081e 0x1ec01e853f1406 0x184119840f001a) (w 0x1ee23b8483002e 0x1ec34f803d0b75 0x5c030848308ee 0x8c006816b1372)) (q (w 0x8e5018682802f 0xf6034816b09d6 0x324066822111a9 0x59c27585bb1406) (w 0x12a030c05902d6 0x18439581490052 0xa04199812d0b32 0xf4327869f0d0a))) (q (q (w 0x40b580590416 0x59c0ba800d08ee 0x2006c483002e 0x36006801700aa) (w 0x79422787210b19 0x92c127856b1256 0x151a00bc62b004e 0x32400b814f047a)) (q (w 0x11dc31f862b0032 0x103c24186310666 0x4013800d06ce 0x18ac04840178466) (w 0x46c0fb8546807b 0xa5426b84f713ae 0xac4f68963007a 0x18fc31880170b5e))))) (q (q (q (q (w 0xd9c20784770c56 0x4013800d0906 0x68c2af40178466 0x11dc03882eb007b) (w 0x342418367081e 0x12e1198001004e 0x192c2ba81e50b2d 0x161202ac0e90342)) (q (w 0x158c19981e5025a 0x52c02a85b90b66 0x120c1b3840f0096 0x8cc0008027001a) (w 0xf2025c0170416 0x4f42b0403d838e 0x99c12589150aea 0x1eb4015803d0296))) (q (q (w 0x5c105804b0bea 0x120c1b3840f08ee 0x8cc0008027001a 0xf60af8206802f) (w 0x4c15181a30029 0xf601e8009001e 0xfd40cb81d708ad 0xac069814107f6)) (q (w 0x17d410e802901be 0x11dc00b8175007a 0x8cc013800d0906 0x702014c62d002f) (w 0x14bc168854d077a 0x15c426583a109ae 0x19cc2da8369020e 0x11dc014820b0cca)))) (q (q (q (w 0x120c00b8027001a 0x15600b86428097 0xe34207404b8096 0x1134196814b0fa6) (w 0x7c0ea83150ae2 0x7e3398233031e 0x164c26583c7106d 0x7c140820b02c2)) (q (w 0x120c01486650ce6 0x3423b804b00aa 0x9d200fc017004e 0x190c2a6803908aa) (w 0x120c33285b500ae 0x9c0068233005a 0xa600f8175002e 0xb631581750175))) (q (q (w 0x129c043804103dd 0xffc315891504c2 0x266c1d0877b0742 0x1532016c175005a) (w 0x164c3218175062a 0x19943398333025a 0xb410581670906 0x3400b801f0052)) (q (w 0x11f4000802708ee 0x15f41a0859e8003 0x42c18a8558801b 0x5e0ba85c10cb2) (w 0x64200fc0010d61 0x49c0bf402785d6 0x1554027840f0602 0x1efc1b387ad0bea)))))) (q (q (q (q (q (w 0x33c35d4029850e 0xa1c0ee840f005b 0x8cc00f80010cda 0x1a340c787fe8073) (w 0x31c1cc80630b3e 0x103c128857d12d2 0x17d401c82d30466 0x1aec0ee85c10f5a)) (q (w 0x19b400f82870006 0x15f2001c0010c72 0x17c3d685c1061a 0x19b43df83630226) (w 0xfc2614039850e 0xfe105850b02ca 0xccc1a480270ab1 0x170433684790d1a))) (q (q (w 0xc01c840f079e 0x8cc00f86390416 0xdc2be40278002 0xfc1258027049e) (w 0x122435185e30cb2 0xc01c840f08be 0x8cc00f86390416 0x88a013c0010b82)) (q (w 0x167c018827f0242 0x93c06380628063 0xc4079857d1176 0x8cc20783330cda) (w 0xe401383c508f2 0x7c31c820b0006 0x75c1cb40318002 0x13cc1b982830052)))) (q (q (q (w 0x4843d484d1094a 0x11e40ca859f04fe 0x17d416a802b078a 0xc01880270f5a) (w 0x4119866d0c72 0x9944bd4003803e 0x9e03681750082 0xbc0c0809b0d31)) (q (w 0x8dc27340298b82 0x1fc0b88373006a 0x18e410580290f5a 0xc0ba81670cda) (w 0x10c17340038002 0x1a6401d849d0a1a 0x59412685e30d46 0x15f2014c20b0502))) (q (q (w 0xa432c802b83ca 0x103c1e781a10b3e 0x1704017803906d2 0x1af4336801f0466) (w 0x431c820b0006 0x3cc044859e8053 0x93c14086990afa 0x1af4014866d04ce)) (q (w 0xc600086390006 0x93c01889150af9 0x99c2fa824b0152 0x19b435e86390052) (w 0xba014c0030002 0x1c33685c1007a 0x46c30a83728063 0xc43d680df02e2))))) (q (q (q (q (w 0x1af431c82810416 0xc01481750cda 0xa623a80038002 0xdca01ac0010c71) (w 0xd3201bc0c1017e 0xa435e4039872a 0x253c149403b8002 0xa423f82810002)) (q (w 0x1a6400180350076 0xee00080070002 0xfe0c7899f00fd 0xde3d680371129) (w 0x14a401b896908d1 0x6f426b84db0982 0x1af435d87ad13d2 0x7c05485c10cda))) (q (q (w 0xa401d8035005e 0x85c191401f8002 0x1ac1258117016e 0x6435e83a103ca) (w 0xde32c86b10cda 0x19b432c82fb0ab1 0x106000803b003e 0xdc020833d00d5)) (q (w 0x1ac41b3840f079e 0xc11985c10cda 0x4014803b006a 0x106c1374037803e) (w 0x8424983730146 0x64c48a88950e32 0x863d6847f0742 0xec42ac82eb10ed)))) (q (q (q (w 0x48400684d709ee 0x1a342cf83c70042 0x196423f803f0502 0xdc33686b10d7a) (w 0xc0008029006a 0xc4006c03b003e 0xc442ac401f8002 0x7c336847f007e)) (q (w 0xec00180010052 0x132000c00d02ea 0x6a43d68129010a 0x36000861e8007) (w 0xc3f782b10d2d 0x6e400681df0352 0x1ac401784830b7e 0x19406c81e68007))) (q (q (w 0x16ec0e1824b13de 0x42d685c50b66 0x185a00fc003005e 0x120c207862701ee) (w 0x1894106834d08ee 0x734000860d0c32 0x7e001801f0f5a 0x7c143823f0c41)) (q (w 0xdca00fc0030002 0x16b403780218f06 0xa601780030002 0x734000801f0105) (w 0xe00180290f5a 0x267406181ef0021 0x7e0dc898113be 0x9140b5820f03e5))))))) (q (q (q (q (q (q (w 0x1cdc12580c10d06 0x200c047805f10b6 0x1a2c28082810786 0x26042df86370d6e) (w 0x11dc0dc8483020a 0xa634b800d0006 0x6e40d7825b01d5 0xc01487ad001a)) (q (w 0xa6358847d0d62 0x562728a030029 0x1f7a018c4830c41 0xc430b80f50002) (w 0xc6000860d0c32 0x4401ac16b02f5 0x14412d806f002a 0x4144c081cd09ca))) (q (q (w 0xa4018806f0ed2 0x280c2ac40038006 0xa40188003039a 0x3bc15981128007) (w 0x400180828063 0xee01481cd006f 0x58c25484d70739 0x2bc0ec824b0182)) (q (w 0x280c29f8015042a 0x260431c803b00be 0xdc001847508fa 0xdc03782430052) (w 0x96407540038052 0x13ac4d5809f1406 0x77c0b840159302 0x5d40e58015004e)))) (q (q (q (w 0x40018033000a 0xca002c003000e 0xdca00ac00100a6 0x140378015004e) (w 0xe00080030066 0x6c00f81c70f25 0x1b0c11c800d020a 0x1635880a508fa)) (q (w 0x189c199812103f9 0x120c23b820d0c2e 0x1404581d308fa 0x19c2c586110c1a) (w 0x431080010006 0x11f40d9853e801b 0x140068003005e 0x58c37a80c4802b))) (q (q (w 0x7c01a8888803f 0x151c1ce84d70952 0x144125825f04b6 0x41402f8a0309ca) (w 0x54241847d039a 0x22c0e984770036 0x3403787690006 0x1eb40e64015800a)) (q (w 0x560068005002a 0x6e037802f0041 0xffa00fc005001a 0x97c235813f033e) (w 0x280c272831300a2 0xa1c0e6816f11ae 0x544c0806f0ed2 0xc00f8019001a))))) (q (q (q (q (w 0x60c2a84019800a 0x734501853f0abe 0x6423f84750c72 0x90c0068015000a) (w 0x36002800d00de 0xcc001803d0035 0x90c0028001001a 0x14006803300de)) (q (w 0x1f442cc40038002 0xaea002c97b0bbe 0x4309400d84be 0x120c33240158006) (w 0x19ac31685b50306 0xc00a86730006 0x66001866d08ee 0xc33580b90399))) (q (q (w 0x19aa00ac0150032 0x1cc0d640198006 0x6e0e681d900f2 0x7e0c784670125) (w 0x9a4010c0e50425 0x9e0c78467133e 0xa6037806d06e5 0xbe01780030b69)) (q (w 0x5401980190052 0x35400d40358002 0xf544bd88c30037 0x400a803302ea) (w 0xde01a8019005e 0x9c053801b1331 0xd401b817500de 0x54019802f0032)))) (q (q (q (w 0xd6413a401b8002 0x26fc1d0821b0382 0x1f4c0274027862a 0xe8412f88b905c2) (w 0x13ac4d080dd03aa 0xcc00d81750006 0x62017c001002a 0x5401989ab008a)) (q (w 0xbc013801b0002 0x54019801b02ea 0x12414640278002 0x97c466852d1192) (w 0x1f8c0c48004805f 0xbc05087e1028a 0x6aa002c17512be 0x230c4bb812b04be))) (q (q (w 0x5d400283d512f6 0x62002c0010066 0x9c00080330052 0x7c0194019802a) (w 0x5d401080050002 0x9c00080330032 0x344cc801b002a 0x6c01380050032)) (q (w 0x400a803302ea 0xc00785d68003 0x600080090026 0x121c0004003890a) (w 0x261088000800b 0x2006c2890001 0x4cc000400f80ea 0x5613b80008027)))))) (q (q (q (q (q (w 0x200cc12f0001 0x9e4000401b88f6 0x862408000803f 0x2013c05b0001) (w 0xa2c000402980ee 0xce10c8000805f 0x201ac8a10001 0x74400040378362)) (q (w 0x7600e80008077 0x201fc9f30001 0x7e4000404182a2 0x9601280008087) (w 0x2022c1350001 0x221c000404981c6 0x974058801c8003 0x13600186b08097))) (q (q (w 0x7201bca03006d 0x9c0be81f304b6 0xb4310401d8096 0xc14381dd081e) (w 0x1e001804d000e 0x1c8439a802b0131 0xccc00d86bd08a2 0x17041e7868d04a2)) (q (w 0x103c00286210d76 0xc143804d03ba 0xc3368021000e 0x1a340238620800f) (w 0xb6001866c8057 0xb2c433817d0505 0x10741414047801e 0x5ca025c00f06e6)))) (q (q (q (w 0x12ac35e868d0eae 0x7840f64051903a 0x134003804900de 0x1042f2859e800f) (w 0x12c404685c10d1a 0x13d4078810301fe 0x43402781db015a 0x116c1178377041a)) (q (w 0x103c004846f08e6 0x3c408a82288083 0xafc0208263044e 0x24014804b0bf2) (w 0x11c01381cf03e6 0x13400387bf000a 0x14fa014c00f050e 0x280c21382bf0056))) (q (q (w 0x103c014805f02fa 0x3c1438005008e 0x10c007866d009a 0x17043b687328053) (w 0x13b4060850307de 0xddc08681db015a 0x47c028402b881e 0xa1c0f5804c8083)) (q (w 0x116c1184047801e 0x2cc006813107ce 0x1efc40689ab09d6 0x134003801b007a) (w 0x199a024c1750012 0x12401f8181002e 0x7cc02380430052 0x1c0078287039e))))) (q (q (q (q (w 0x3e00a8027009a 0x561d7836301d9 0x23ec0c384e50369 0x3c0cd80030002) (w 0x1042cf4001809a 0x401981b6802f 0xd405587f48003 0x174008802f003e)) (q (w 0xa7c11d40278596 0x71402f8621079e 0xdc29f817b0d06 0x66c01d801f0412) (w 0x66c008840f0006 0x3c0268007004e 0x12c441940278002 0xfbc346859f0a1a))) (q (q (w 0x1a7c43e81768053 0xddc02f853f0052 0xd3401880390efa 0x134003801b06ce) (w 0x5c346402f806e 0xdc00bc53f0c42 0x66c008802f081e 0xc026801b001e)) (q (w 0x460008005004e 0x17c29f802902ed 0xc401c877d0016 0x1c00d83670596) (w 0x280c00b400b809a 0x1df401582bf0102 0x2b407883a10736 0xddc005840f021a)))) (q (q (q (w 0x8ac112822d08e2 0xc00f827b001a 0x6c00080110012 0xb4002800f000e) (w 0x6400985228003 0x52004c0010006 0x1442cf400b8bfe 0x2c20786210b82)) (q (w 0xc14380050012 0x408d804d0036 0x5e40bd4001805a 0x8c01e84ea800b) (w 0x4001866d000e 0x84026800f000a 0xdcc00e817a8003 0x134003800100de))) (q (q (w 0x401280448003 0xa84000c021009a 0x1615180008007 0x14001831d0059) (w 0xc501802c8007 0xc2a580008007 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u120 := (R u56 Z2859 56)
  have u54 := (R u56 (R u55 (R u24 Z2863 24) 55) 56)
  have u52 := (R u56 (R u55 (R u24 Z2866 24) 55) 56)
  have u40 := (R u56 (R u55 (R u24 Z2869 24) 55) 56)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u53 := (R u63 (R u56 (R u55 Z2808 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2811 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2814 55) 56) 63)
  have good : Claims4 f s2577759 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1178 u88 88) u119 119),(R Z2487 u128 128),(R Z4027 u23 23)⟩,⟨Z347,(R u32 Z1504 32),(R u127 (R u125 Z3163 125) 127),Z4122⟩,⟨Z599,(R u98 Z1932 98),Z3756,Z599⟩,⟨(R u32 Z787 32),Z2233,Z3938,(R u32 Z787 32)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1316 82),(R (R Z2641 u119 119) u123 123),(R Z4045 u53 53)⟩,⟨(R u65 Z443 65),(R u98 (R u65 Z1689 65) 98),Z3337,(R Z4142 u51 51)⟩,⟨Z628,Z2041,Z3849,Z628⟩,⟨(R Z826 u96 96),Z2268,Z3958,(R Z826 u96 96)⟩⟩,⟨⟨(R u65 Z221 65),Z1381,Z2912,(R Z4079 u39 39)⟩,⟨Z512,(R (R Z1769 u39 39) u51 51),Z3572,Z4167⟩,⟨Z669,Z2114,(R Z3899 u8 8),Z669⟩,⟨(R u82 Z914 82),Z2331,(R Z3976 u53 53),(R u82 Z914 82)⟩⟩,⟨⟨Z328,Z1436,Z3087,Z4102⟩,⟨Z551,(R u98 Z1837 98),Z3620,Z551⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2193 u47 47) u59 59),Z3918,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1011 82),Z2371,(R Z4006 u51 51),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,Z2538,(R Z4032 u23 23)⟩,⟨Z392,Z1532,Z3177,Z4126⟩,⟨Z607,(R u98 Z1943 98),Z3762,Z607⟩,⟨(R u32 Z796 32),Z2253,(R Z3943 u23 23),(R u32 Z796 32)⟩⟩,⟨⟨Z173,(R u82 Z1329 82),Z2681,Z4051⟩,⟨(R u65 Z450 65),(R u34 Z1719 34),Z3460,Z4149⟩,⟨Z645,Z2052,Z3860,Z645⟩,⟨(R u82 (R u65 Z859 65) 82),Z2275,Z3962,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1393 u95 95) u123 123),(R (R Z2935 u59 59) u61 61),Z4083⟩,⟨Z531,Z1781,Z3579,Z531⟩,⟨Z701,(R u34 Z2132 34),(R Z3904 u8 8),Z701⟩,⟨Z950,Z2343,(R Z3981 u23 23),Z950⟩⟩,⟨⟨Z332,(R Z1446 u96 96),(R (R (R Z3096 u52 52) u59 59) u64 64),(R Z4107 u39 39)⟩,⟨Z557,Z1850,Z3661,Z557⟩,⟨(R Z771 u95 95),Z2205,Z3923,(R Z771 u95 95)⟩,⟨Z1052,Z2380,Z4013,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1267,(R u98 (R u82 Z2577 82) 98),Z4037⟩,⟨(R Z403 u88 88),(R u32 (R u24 Z1617 24) 32),(R (R (R Z3201 u54 54) u61 61) u64 64),Z4131⟩,⟨Z613,Z1988,Z3771,Z613⟩,⟨Z808,Z2257,Z3948,Z808⟩⟩,⟨⟨(R Z188 u66 66),Z1337,(R u125 Z2743 125),Z4055⟩,⟨Z486,(R u98 Z1732 98),Z3467,(R (R Z4153 u51 51) u53 53)⟩,⟨Z651,Z2064,Z3874,Z651⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R (R Z2300 u47 47) u61 61),Z3967,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1401 32),Z2966,Z4090⟩,⟨Z542,Z1792,Z3595,Z542⟩,⟨Z718,(R u98 Z2152 98),(R Z3908 u8 8),Z718⟩,⟨Z962,Z2358,Z3986,Z962⟩⟩,⟨⟨Z336,(R (R Z1471 u31 31) u61 61),(R (R Z3120 u123 123) u128 128),(R Z4112 u39 39)⟩,⟨Z561,Z1881,Z3719,Z561⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2219 u111 111) u123 123),(R Z3928 u39 39),(R (R Z775 u95 95) u111 111)⟩,⟨Z1065,(R (R (R Z2459 u40 40) u47 47) u64 64),(R Z4018 u23 23),Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1285,Z2623,Z4041⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1663 1) 34),Z3325,(R Z4136 u53 53)⟩,⟨Z617,(R (R Z2008 u111 111) u119 119),Z3835,Z617⟩,⟨Z816,Z2262,Z3952,Z816⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1366 u31 31) u59 59),(R Z2749 u119 119),(R Z4060 u53 53)⟩,⟨Z501,(R u98 Z1739 98),Z3496,(R Z4159 u53 53)⟩,⟨Z658,Z2094,Z3881,Z658⟩,⟨(R u82 Z907 82),Z2320,Z3971,(R u82 Z907 82)⟩⟩,⟨⟨Z287,Z1423,Z3003,(R Z4094 u53 53)⟩,⟨Z546,(R u98 Z1827 98),Z3615,Z546⟩,⟨Z722,(R u98 Z2160 98),(R (R Z3913 u8 8) u53 53),Z722⟩,⟨Z969,Z2367,Z3996,Z969⟩⟩,⟨⟨Z343,(R Z1494 u95 95),(R u127 (R u125 Z3153 125) 127),Z4117⟩,⟨Z565,Z1894,Z3735,Z565⟩,⟨(R u32 Z780 32),Z2224,Z3933,(R u32 Z780 32)⟩,⟨(R u82 Z1119 82),(R Z2483 u111 111),(R Z4023 u23 23),(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1179 u88 88) u95 95) u119 119),Z2488,(R (R Z4028 u23 23) u51 51)⟩,⟨Z383,Z1510,(R u127 (R u125 Z3164 125) 127),Z4123⟩,⟨Z600,(R u98 Z1936 98),Z3758,Z600⟩,⟨(R u32 Z789 32),Z2242,Z3939,(R u32 Z789 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1323 82),(R (R Z2642 u119 119) u123 123),Z4047⟩,⟨(R u65 Z446 65),(R u98 (R u65 Z1692 65) 98),Z3339,(R Z4143 u53 53)⟩,⟨Z634,Z2042,Z3854,Z634⟩,⟨(R u18 (R u1 Z836 1) 18),Z2269,Z3959,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1389 u95 95) u123 123),Z2922,(R Z4080 u39 39)⟩,⟨Z518,Z1777,Z3574,Z518⟩,⟨Z670,Z2115,(R (R Z3900 u8 8) u23 23),Z670⟩,⟨(R u82 (R Z916 u66 66) 82),Z2332,Z3978,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z329,Z1440,(R (R (R Z3092 u52 52) u59 59) u64 64),(R Z4103 u39 39)⟩,⟨Z554,(R u98 Z1838 98),Z3632,Z554⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z2195 u47 47) u59 59),Z3919,(R (R Z749 u31 31) u47 47)⟩,⟨Z1023,Z2374,(R Z4007 u53 53),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1248,Z2539,(R Z4033 u23 23)⟩,⟨Z397,Z1534,(R (R (R Z3198 u54 54) u61 61) u64 64),(R Z4127 u51 51)⟩,⟨Z608,(R u98 Z1944 98),Z3763,Z608⟩,⟨Z804,Z2254,Z3944,Z804⟩⟩,⟨⟨Z176,(R u82 Z1331 82),Z2682,Z4052⟩,⟨(R u65 Z452 65),(R u34 (R Z1729 u2 2) 34),Z3462,Z4150⟩,⟨Z646,Z2055,Z3861,Z646⟩,⟨(R u82 (R u65 Z862 65) 82),Z2276,(R Z3963 u23 23),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1394,(R (R Z2938 u59 59) u61 61),Z4084⟩,⟨Z532,Z1789,Z3589,Z532⟩,⟨Z704,(R u98 Z2145 98),(R Z3905 u8 8),Z704⟩,⟨Z952,Z2345,(R Z3982 u23 23),Z952⟩⟩,⟨⟨Z333,Z1447,Z3117,(R (R Z4108 u39 39) u51 51)⟩,⟨Z558,Z1852,Z3670,Z558⟩,⟨(R Z772 u111 111),Z2211,Z3924,(R Z772 u111 111)⟩,⟨Z1053,Z2435,Z4014,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1273,(R u98 (R u82 Z2583 82) 98),(R Z4038 u39 39)⟩,⟨(R Z404 u88 88),(R u32 (R u24 Z1620 24) 32),(R u125 Z3209 125),Z4132⟩,⟨Z614,Z1991,Z3773,Z614⟩,⟨Z810,Z2258,(R Z3949 u39 39),Z810⟩⟩,⟨⟨(R Z190 u66 66),Z1341,(R u125 Z2744 125),Z4056⟩,⟨Z491,(R u98 Z1735 98),Z3488,(R Z4155 u51 51)⟩,⟨Z652,Z2076,Z3875,Z652⟩,⟨(R u82 Z901 82),(R (R Z2302 u47 47) u61 61),Z3968,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1404,Z2972,(R Z4091 u51 51)⟩,⟨Z543,Z1795,Z3596,Z543⟩,⟨Z719,(R u98 Z2154 98),(R Z3909 u8 8),Z719⟩,⟨Z963,Z2359,Z3991,Z963⟩⟩,⟨⟨Z340,(R (R Z1473 u31 31) u61 61),(R (R Z3122 u123 123) u128 128),(R Z4113 u39 39)⟩,⟨Z562,Z1882,Z3722,Z562⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2221 u111 111) u123 123),Z3929,(R (R Z776 u95 95) u111 111)⟩,⟨Z1071,(R (R (R Z2460 u40 40) u47 47) u64 64),(R Z4020 u23 23),Z1071⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1286,Z2624,Z4042⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1666 1) 34),Z3327,Z4138⟩,⟨Z618,(R (R Z2009 u111 111) u119 119),Z3837,Z618⟩,⟨Z818,Z2265,Z3954,Z818⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1367 u31 31) u59 59),Z2789,Z4062⟩,⟨Z504,(R u98 Z1740 98),Z3521,(R Z4160 u53 53)⟩,⟨Z659,Z2102,(R Z3895 u8 8),Z659⟩,⟨(R u82 Z909 82),(R Z2324 u111 111),Z3972,(R u82 Z909 82)⟩⟩,⟨⟨Z288,Z1424,Z3007,Z4098⟩,⟨Z547,(R u98 Z1828 98),Z3616,Z547⟩,⟨Z723,(R u98 Z2161 98),(R Z3915 u8 8),Z723⟩,⟨(R u82 Z998 82),Z2368,Z3997,(R u82 Z998 82)⟩⟩,⟨⟨Z344,Z1500,(R u127 (R u125 Z3154 125) 127),(R Z4118 u51 51)⟩,⟨Z581,Z1903,Z3737,Z581⟩,⟨Z781,Z2228,(R Z3934 u51 51),Z781⟩,⟨Z1167,(R (R Z2484 u111 111) u128 128),(R Z4024 u23 23),Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z2511 u51 51) u53 53),(R (R Z4029 u23 23) u53 53)⟩,⟨Z384,(R u32 Z1513 32),(R u127 (R u125 Z3165 125) 127),Z4124⟩,⟨Z601,(R u98 Z1938 98),Z3759,Z601⟩,⟨Z790,Z2250,Z3940,Z790⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1325 82),(R (R Z2645 u119 119) u123 123),Z4048⟩,⟨(R u65 Z447 65),(R u98 (R u65 Z1694 65) 98),Z3417,(R Z4144 u53 53)⟩,⟨Z637,Z2044,Z3858,Z637⟩,⟨(R u18 (R u1 Z838 1) 18),Z2271,Z3960,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1390 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),Z4081⟩,⟨Z519,Z1778,Z3575,Z519⟩,⟨Z671,Z2116,(R Z3901 u8 8),Z671⟩,⟨Z917,Z2333,Z3979,Z917⟩⟩,⟨⟨Z330,(R Z1441 u96 96),(R (R (R Z3093 u52 52) u59 59) u64 64),(R Z4104 u39 39)⟩,⟨Z555,(R u98 Z1839 98),Z3641,Z555⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z2196 u47 47) u59 59),Z3921,(R (R Z750 u31 31) u47 47)⟩,⟨(R (R (R Z1046 u22 22) u23 23) u53 53),Z2375,(R Z4008 u53 53),(R (R (R Z1046 u22 22) u23 23) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1256,(R u34 (R u18 Z2551 18) 34),Z4034⟩,⟨(R Z400 u88 88),Z1545,(R (R (R Z3199 u54 54) u61 61) u64 64),(R Z4128 u53 53)⟩,⟨Z611,(R u98 Z1948 98),Z3764,Z611⟩,⟨Z805,Z2255,Z3945,Z805⟩⟩,⟨⟨Z184,(R u82 Z1332 82),(R Z2696 u120 120),(R Z4053 u39 39)⟩,⟨Z455,(R u98 Z1730 98),Z3463,Z4151⟩,⟨Z648,(R Z2060 u120 120),Z3866,Z648⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2297 u47 47) u61 61),Z3964,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1395 32),(R Z2962 u123 123),Z4085⟩,⟨Z539,Z1790,Z3591,Z539⟩,⟨Z706,(R u98 Z2148 98),(R (R Z3906 u8 8) u39 39),Z706⟩,⟨Z960,Z2356,Z3983,Z960⟩⟩,⟨⟨Z334,(R (R Z1469 u31 31) u61 61),(R (R Z3118 u123 123) u128 128),(R (R Z4109 u39 39) u53 53)⟩,⟨Z559,(R (R Z1875 u39 39) u53 53),Z3716,Z559⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2217 u111 111) u123 123),Z3926,(R (R Z773 u95 95) u111 111)⟩,⟨Z1063,(R (R (R Z2456 u40 40) u47 47) u64 64),Z4016,Z1063⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1277,(R u98 (R u82 Z2586 82) 98),Z4039⟩,⟨(R Z405 u88 88),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z3229 u128 128),Z4134⟩,⟨Z615,(R (R Z2005 u111 111) u119 119),Z3823,Z615⟩,⟨Z812,Z2259,Z3950,Z812⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1363 u31 31) u59 59),Z2745,Z4058⟩,⟨Z497,(R u98 Z1736 98),Z3491,(R Z4156 u51 51)⟩,⟨Z656,Z2091,Z3876,Z656⟩,⟨(R u82 Z902 82),(R u125 Z2308 125),(R Z3969 u39 39),(R u82 Z902 82)⟩⟩,⟨⟨Z275,(R u32 Z1407 32),Z2991,(R Z4092 u51 51)⟩,⟨Z544,Z1796,Z3613,Z544⟩,⟨Z720,(R u98 Z2157 98),(R Z3911 u8 8),Z720⟩,⟨Z964,Z2362,Z3992,Z964⟩⟩,⟨⟨Z341,(R u125 Z1491 125),(R u127 (R u125 Z3151 125) 127),Z4114⟩,⟨Z563,Z1892,Z3724,Z563⟩,⟨Z777,(R (R Z2222 u111 111) u123 123),Z3930,Z777⟩,⟨Z1074,Z2472,(R Z4021 u23 23),Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1299 18),Z2630,Z4043⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1668 1) 34),Z3328,Z4139⟩,⟨Z621,(R (R Z2010 u111 111) u119 119),Z3840,Z621⟩,⟨Z821,Z2266,(R Z3955 u51 51),Z821⟩⟩,⟨⟨(R u1 Z212 1),Z1370,(R Z2802 u120 120),Z4063⟩,⟨(R Z509 u66 66),(R u98 (R Z1745 u66 66) 98),Z3525,(R Z4161 u53 53)⟩,⟨Z667,Z2111,(R Z3896 u8 8),Z667⟩,⟨(R u82 Z910 82),Z2329,Z3974,(R u82 Z910 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1429,Z3016,Z4099⟩,⟨Z548,(R u98 Z1829 98),Z3618,Z548⟩,⟨Z724,Z2170,(R Z3916 u8 8),Z724⟩,⟨(R u82 Z1000 82),Z2369,Z3998,(R u82 Z1000 82)⟩⟩,⟨⟨Z345,(R u32 Z1501 32),(R u127 (R u125 Z3161 125) 127),(R Z4119 u53 53)⟩,⟨Z597,Z1905,Z3739,Z597⟩,⟨(R u32 Z783 32),Z2229,(R Z3935 u53 53),(R u32 Z783 32)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z2485 u111 111) u128 128),(R Z4025 u23 23),(R (R Z1176 u88 88) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1181 u95 95) u119 119),Z2525,(R Z4031 u23 23)⟩,⟨Z386,(R u32 Z1516 32),(R u127 (R u125 Z3166 125) 127),Z4125⟩,⟨Z606,(R u98 Z1942 98),Z3760,Z606⟩,⟨(R u32 Z793 32),Z2252,Z3942,(R u32 Z793 32)⟩⟩,⟨⟨Z172,(R u82 Z1328 82),(R (R Z2646 u119 119) u123 123),Z4049⟩,⟨(R u65 Z449 65),(R u98 (R u65 Z1695 65) 98),Z3458,Z4148⟩,⟨Z638,Z2046,Z3859,Z638⟩,⟨(R u18 (R u1 Z840 1) 18),Z2273,Z3961,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1392 u95 95) u123 123),(R (R Z2934 u59 59) u61 61),Z4082⟩,⟨Z522,Z1780,Z3578,Z522⟩,⟨Z694,(R u34 Z2125 34),(R Z3902 u8 8),Z694⟩,⟨Z948,Z2339,Z3980,Z948⟩⟩,⟨⟨Z331,(R Z1442 u96 96),(R (R Z3094 u59 59) u64 64),(R Z4105 u39 39)⟩,⟨Z556,(R u98 Z1840 98),Z3651,Z556⟩,⟨Z755,Z2200,(R Z3922 u23 23),Z755⟩,⟨Z1051,Z2376,Z4012,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1264,(R u34 (R u18 Z2561 18) 34),Z4036⟩,⟨Z401,Z1546,(R (R Z3200 u61 61) u64 64),Z4130⟩,⟨Z612,(R u98 Z1949 98),Z3765,Z612⟩,⟨Z807,Z2256,Z3947,Z807⟩⟩,⟨⟨Z185,(R u82 Z1334 82),(R Z2699 u120 120),Z4054⟩,⟨(R Z483 u2 2),(R u98 Z1731 98),Z3465,Z4152⟩,⟨Z650,(R Z2063 u120 120),Z3873,Z650⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2299 u47 47) u61 61),Z3965,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1400 32),Z2965,Z4086⟩,⟨Z541,Z1791,Z3593,Z541⟩,⟨Z715,(R u98 Z2151 98),(R Z3907 u8 8),Z715⟩,⟨Z961,Z2357,Z3984,Z961⟩⟩,⟨⟨Z335,(R (R Z1470 u31 31) u61 61),(R (R Z3119 u123 123) u128 128),(R Z4111 u39 39)⟩,⟨Z560,Z1880,Z3718,Z560⟩,⟨(R (R Z774 u95 95) u111 111),(R Z2218 u111 111),Z3927,(R (R Z774 u95 95) u111 111)⟩,⟨Z1064,(R (R Z2458 u47 47) u64 64),(R Z4017 u23 23),Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1282,(R u98 (R u82 Z2587 82) 98),Z4040⟩,⟨(R u1 Z415 1),Z1659,Z3317,(R Z4135 u51 51)⟩,⟨Z616,(R Z2006 u111 111),Z3833,Z616⟩,⟨Z814,Z2261,Z3951,Z814⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1364 u31 31) u59 59),(R u125 Z2746 125),(R Z4059 u51 51)⟩,⟨Z498,(R u98 Z1737 98),Z3493,(R Z4157 u51 51)⟩,⟨Z657,Z2093,Z3879,Z657⟩,⟨(R u82 Z903 82),(R u125 Z2319 125),Z3970,(R u82 Z903 82)⟩⟩,⟨⟨Z277,(R u32 Z1413 32),Z2994,(R Z4093 u53 53)⟩,⟨Z545,(R u98 Z1826 98),Z3614,Z545⟩,⟨Z721,(R u98 Z2158 98),(R (R Z3912 u8 8) u51 51),Z721⟩,⟨Z967,Z2364,(R Z3994 u39 39),Z967⟩⟩,⟨⟨Z342,(R u125 Z1493 125),(R u127 (R u125 Z3152 125) 127),Z4115⟩,⟨Z564,Z1893,Z3733,Z564⟩,⟨Z778,Z2223,Z3931,Z778⟩,⟨(R u82 Z1107 82),(R (R Z2482 u111 111) u128 128),(R (R Z4022 u23 23) u39 39),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1302 18),Z2636,(R Z4044 u51 51)⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1669 1) 34),Z3333,Z4140⟩,⟨Z622,Z2039,Z3841,Z622⟩,⟨(R Z824 u96 96),Z2267,(R Z3956 u53 53),(R Z824 u96 96)⟩⟩,⟨⟨(R u1 Z213 1),Z1375,(R Z2805 u120 120),Z4064⟩,⟨(R Z510 u66 66),Z1746,Z3559,Z4166⟩,⟨Z668,Z2112,(R Z3897 u8 8),Z668⟩,⟨(R u82 Z912 82),Z2330,(R Z3975 u51 51),(R u82 Z912 82)⟩⟩,⟨⟨Z300,Z1430,Z3071,Z4100⟩,⟨Z550,(R u98 Z1836 98),Z3619,Z550⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z2191 u47 47) u59 59),(R Z3917 u8 8),(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1010 82),Z2370,Z4000,(R u82 Z1010 82)⟩⟩,⟨⟨Z346,(R u32 Z1503 32),(R u127 (R u125 Z3162 125) 127),Z4121⟩,⟨Z598,(R u34 Z1910 34),Z3741,Z598⟩,⟨Z784,Z2230,Z3937,Z784⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2486 u111 111) u128 128),(R Z4026 u23 23),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
