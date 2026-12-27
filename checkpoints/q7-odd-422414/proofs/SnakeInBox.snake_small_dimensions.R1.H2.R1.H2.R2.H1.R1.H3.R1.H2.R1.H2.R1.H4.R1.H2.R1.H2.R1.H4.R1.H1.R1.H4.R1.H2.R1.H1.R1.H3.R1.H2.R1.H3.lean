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
private def s2575820 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119857371365406) (lf 155655) (lf 155655)) (lf 6509830169) (lf 15906611405) (lf 68727597867093)) (node (node (lf 43432789794827) (lf 136351656640566) (lf 43432789794827) (lf 43432789794827)) (lf 8633913990596238000266) (lf 14832836821) (lf 3482023)) (node (node (lf 810733705035423890) (lf 128657893703776) (lf 810733705035423890) (lf 810733705035423890)) (lf 3825655833) (lf 14832853195) (lf 3342667)) (node (lf 50031738724379) (lf 98531217821732469624815622) (lf 2007269) (lf 10201727000))) (node (node (node (lf 4765048839) (lf 1335363) (lf 4765048839) (lf 4765048839)) (lf 352291) (lf 1712209) (lf 942167)) (node (node (lf 113810124955783) (lf 13826023502) (lf 113810124955783) (lf 113810124955783)) (lf 1466419) (lf 119311441748167) (lf 3375389)) (node (node (lf 87421443301511) (lf 136354877866086) (lf 87421443301511) (lf 87421443301511)) (lf 1414163272303001642) (lf 68725987057693) (lf 3539291)) (node (lf 120407194820755) (lf 5973352521) (lf 7047274569) (lf 15704653930))) (node (node (node (lf 92919001391241) (lf 16241680498) (lf 92919001391241) (lf 92919001391241)) (lf 1876141) (lf 941365585509941392) (lf 136905574121688)) (node (node (lf 936836693155233928) (lf 16912449603) (lf 936836693155233928) (lf 936836693155233928)) (lf 3825639475) (lf 53332287234073) (lf 3244331)) (node (lf 7896026205551422750854) (lf 11658900734477227950108) (lf 9298167940976811344076) (lf 3342697)) (node (lf 6936696433977169445004) (lf 50033081294923) (lf 1062978719843958954) (lf 123155503644696))) (node (node (node (lf 11476787339) (lf 15704899690) (lf 11476787339) (lf 11476787339)) (lf 15637749927) (lf 133605092909203) (lf 2072701)) (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (lf 3825655859) (lf 136904298930329) (lf 3408193)) (node (lf 119309428007061) (lf 1859779) (lf 123709823778976) (lf 3309941)) (node (lf 720663361889681550) (lf 8634058123378647646346) (lf 7718330451) (lf 119857237147676)))) (node (node (node (node (lf 1204359) (lf 126454441230366) (lf 1204359) (lf 1204359)) (lf 88521357598865) (lf 1695823) (lf 136905641320661)) (node (node (lf 96216999387275) (lf 113262180548666) (lf 96216999387275) (lf 96216999387275)) (lf 15906218155) (lf 14832803989) (lf 3424519)) (node (node (lf 17044108140563) (lf 15435874405) (lf 17044108140563) (lf 17044108140563)) (lf 11511308765289750364184) (lf 14698504347) (lf 3490127)) (node (lf 50029859659787) (lf 118210990497927) (lf 6913024071) (lf 1425552))) (node (node (node (lf 13355786375) (lf 14362001443) (lf 13355786375) (lf 13355786375)) (lf 1400995) (lf 5436465225) (lf 712759)) (node (node (lf 7600770206283894702214) (lf 14631329882) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 63225878437907) (lf 118761685926086) (lf 3408159)) (node (node (lf 118207768879239) (lf 138554169589866) (lf 118207768879239) (lf 118207768879239)) (lf 12685107371) (lf 123709890977949) (lf 3473761)) (node (lf 8043618172539944263826) (lf 14027399367) (lf 1049465172316979368) (lf 85772107743256))) (node (node (node (lf 900812294115631238) (lf 16912769148) (lf 900812294115631238) (lf 900812294115631238)) (lf 100617059377319) (lf 1728595) (lf 136904768684216)) (node (node (lf 1812111379) (lf 123159127523406) (lf 1812111379) (lf 1812111379)) (lf 7852204085) (lf 136903762043093) (lf 3277107)) (node (lf 84626873552489231146975240) (lf 139100905906333) (lf 1843297) (lf 3506539)) (node (lf 8117414155484147122316) (lf 58829174300683) (lf 8389501005) (lf 133051108442136))) (node (node (node (lf 13624500363) (lf 102266795671606) (lf 13624500363) (lf 13624500363)) (lf 1400875) (lf 8929206032956583854226) (lf 1711436585126035516)) (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (lf 11437233557518980268054) (lf 9150593986187708924056) (lf 3522881)) (node (lf 7969714099905612644488) (lf 1679555) (lf 106994141352965631956762658) (lf 3309943)) (node (lf 87971601760398) (lf 6241755211) (lf 16443662547) (lf 128653330300956)))) (node (node (node (node (lf 1335435) (lf 138549069316126) (lf 1335435) (lf 1335435)) (lf 123705863938201) (lf 1504245711217672206) (lf 136905641074869)) (node (node (lf 113809185431687) (lf 12483076154) (lf 113809185431687) (lf 113809185431687)) (lf 1062952877763674252) (lf 5973401683) (lf 3244303)) (node (node (lf 30238650327059) (lf 16241279077) (lf 30238650327059) (lf 30238650327059)) (lf 136901614297257) (lf 53332555817037) (lf 3293523)) (node (lf 102815008792731) (lf 127008023044231) (lf 128108608413863) (lf 1597584))) (node (node (node (lf 11208417415) (lf 15033172003) (lf 11208417415) (lf 11208417415)) (lf 160535408967714) (lf 123709085573325) (lf 8121131097)) (node (node (lf 114908697059469) (lf 15435874371) (lf 114908697059469) (lf 114908697059469)) (lf 102816485367955) (lf 118211594469526) (lf 3522847)) (node (lf 118209782145171) (lf 1548349) (lf 121510733389981) (lf 3162467)) (node (lf 1286173) (lf 14564335817) (lf 58830516477995) (lf 11678187544))) (node (node (node (lf 2885804043) (lf 1597614) (lf 2885804043) (lf 2885804043)) (lf 127005875364007) (lf 50033618214931) (lf 2072763)) (node (node (lf 3422773267) (lf 128656685744206) (lf 3422773267) (lf 3422773267)) (lf 16443154611) (lf 123709622509721) (lf 3211577)) (node (lf 84122774184073) (lf 1597507) (lf 1585320401323032608) (lf 3375473)) (node (lf 1288047087694594070) (lf 129206509478091) (lf 1067481769849749676) (lf 10940022812))) (node (node (node (lf 95118293049483) (lf 117659958689846) (lf 95118293049483) (lf 95118293049483)) (lf 102816082665643) (lf 7852433491) (lf 3162371)) (node (node (lf 29138736029715) (lf 126458467762266) (lf 29138736029715) (lf 29138736029715)) (lf 100617327796375) (lf 50033349713947) (lf 3227973)) (node (lf 7969822190145161560200) (lf 1876169) (lf 8929278099347788546210) (lf 3219847)) (node (lf 2214846493) (lf 5436448781) (lf 16309313715) (lf 10940039198)))) (node (node (node (node (lf 873787397950750854) (lf 12215148598) (lf 873787397950750854) (lf 873787397950750854)) (lf 1008894837821505688) (lf 936862535504150670) (lf 991335)) (node (node (lf 96217938911371) (lf 133053390143546) (lf 96217938911371) (lf 96217938911371)) (lf 96218677297294) (lf 47834326425623) (lf 3211543)) (node (node (lf 84023517546404981246148614) (lf 16912449637) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 833265998702641304) (lf 68725718605901) (lf 3359067)) (node (lf 102814874558603) (lf 1646665) (lf 1044962122311188646) (lf 15033565280))) (node (node (node (lf 145140366778374) (lf 15436374118) (lf 145140366778374) (lf 145140366778374)) (lf 1417385) (lf 123709085573265) (lf 136905641238745)) (node (node (lf 720655664502898824) (lf 16241279043) (lf 720655664502898824) (lf 720655664502898824)) (lf 6863008549520194945170) (lf 53332287348761) (lf 3260709)) (node (lf 118209782145159) (lf 68723570860085) (lf 123709890863261) (lf 3359079)) (node (lf 121506840682651) (lf 14564270217) (lf 1630361895557480490) (lf 13087473688))) (node (node (node (lf 10403029131) (lf 15033811040) (lf 10403029131) (lf 10403029131)) (lf 8486322021408760414342) (lf 133605092925651) (lf 1925339)) (node (node (lf 10134659219) (lf 119861129461846) (lf 10134659219) (lf 10134659219)) (lf 12685058197) (lf 136904298930389) (lf 3522875)) (node (lf 101715094462601) (lf 811075) (lf 123709890896033) (lf 3482023)) (node (lf 88521357615255) (lf 129207314800843) (lf 7852679267) (lf 10469531676))) (node (node (node (lf 112711552868493) (lf 15369420854) (lf 112711552868493) (lf 112711552868493)) (lf 102816082649227) (lf 14564368595) (lf 3260675)) (node (node (lf 117108257235091) (lf 138553095848026) (lf 117108257235091) (lf 117108257235091)) (lf 101167352037526) (lf 1558295504352788506) (lf 3211591)) (node (lf 32437673631771) (lf 1630279) (lf 958565) (lf 3473789)) (node (lf 6509830175) (lf 13758980237) (lf 2007157) (lf 10603749406))))) (node (node (node (node (node (lf 155659) (lf 123155906297886) (lf 155659) (lf 155659)) (lf 88521357631641) (lf 14832738445) (lf 68727597867061)) (node (node (lf 43432789794823) (lf 138550679928886) (lf 43432789794823) (lf 43432789794823)) (lf 8633913991695749628042) (lf 16443449557) (lf 3514795)) (node (node (lf 954862087250813074) (lf 133055940280416) (lf 954862087250813074) (lf 954862087250813074)) (lf 8120639543) (lf 14698569931) (lf 3359055)) (node (lf 32437673615379) (lf 118211393167559) (lf 1892455) (lf 10470162460))) (node (node (node (lf 79187223900077411688054791) (lf 1597603) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 417827) (lf 53331750412365) (lf 942135)) (node (node (lf 113811198697607) (lf 14362001475) (lf 113811198697607) (lf 113811198697607)) (lf 32439284441139) (lf 119311441748119) (lf 3391773)) (node (node (lf 100615985504407) (lf 138553901154406) (lf 100615985504407) (lf 100615985504407)) (lf 1414163272303001626) (lf 123709890978005) (lf 3318163)) (node (lf 102815008776331) (lf 7047159881) (lf 13282196222757368004680) (lf 16241524850))) (node (node (node (lf 110511187435657) (lf 16643981347) (lf 110511187435657) (lf 110511187435657)) (lf 1876149) (lf 1008921229322190992) (lf 136905574121656)) (node (node (lf 936836693155217544) (lf 16913031292) (lf 936836693155217544) (lf 936836693155217544)) (lf 3557187605) (lf 66526963769369) (lf 3309867)) (node (lf 1253401) (lf 103916399665309) (lf 9298167940976811344028) (lf 3359083)) (node (lf 8117288054694580748428) (lf 58829174317131) (lf 1941613) (lf 15369175064))) (node (node (node (lf 13624270987) (lf 16241770610) (lf 13624270987) (lf 13624270987)) (lf 12416524425) (lf 8929206034056162730178) (lf 1711436585663037532)) (node (node (lf 12013723795) (lf 128657222615126) (lf 12013723795) (lf 12013723795)) (lf 3825655847) (lf 136903761928345) (lf 3440961)) (node (lf 101715631349897) (lf 696393) (lf 123709555343520) (lf 3342709)) (node (lf 720663361889681550) (lf 8634058124478159274122) (lf 7718330419) (lf 123155772080156)))) (node (node (node (node (lf 1335431) (lf 128653464518686) (lf 1335431) (lf 1335431)) (lf 123705863954585) (lf 1504246261309063238) (lf 136905641320629)) (node (node (lf 113809185431691) (lf 117660227125306) (lf 113809185431691) (lf 113809185431691)) (lf 12684992653) (lf 16443416725) (lf 3326217)) (node (node (lf 17044108140551) (lf 15436914790) (lf 17044108140551) (lf 17044108140551)) (lf 101717107974297) (lf 990912328639266970) (lf 3539279)) (node (lf 50031738740763) (lf 127008023109831) (lf 13208337187768711561254) (lf 12214992950))) (node (node (node (lf 10134610055) (lf 14362632278) (lf 10134610055) (lf 10134610055)) (lf 1466531) (lf 6510223439) (lf 13798705061769037660214)) (node (node (lf 7600842263877932630150) (lf 15033172035) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 92487031301390908245950482) (lf 972895731106496662) (lf 3440927)) (node (node (lf 118209782161559) (lf 136355683172466) (lf 118209782161559) (lf 118209782161559)) (lf 12550824107) (lf 139103053766869) (lf 3490145)) (node (lf 8043618172539944263818) (lf 14564270279) (lf 1117020815994978472) (lf 86871619387416))) (node (node (node (lf 900812294652502150) (lf 12215238710) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005338443943) (lf 50033618231379) (lf 2072819)) (node (node (lf 3422724115) (lf 13825253454) (lf 3422724115) (lf 3422724115)) (lf 4094074901) (lf 119311441764505) (lf 3309875)) (node (lf 84628054144109948558278664) (lf 1135011022429913260) (lf 53332555800657) (lf 3539307)) (node (lf 8117414157133615890572) (lf 99740291179273090748661770) (lf 13429788191944845590604) (lf 136349643374616))) (node (node (node (lf 7453250302387237781643) (lf 12214362166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 58827831861259) (lf 8929206034056095482002) (lf 16980549853)) (node (node (lf 14161436819) (lf 123159932829786) (lf 14161436819) (lf 14161436819)) (lf 101717107957927) (lf 1794139) (lf 3547567)) (node (lf 7969822190145161576596) (lf 1745091) (lf 133606435250403) (lf 3342711)) (node (lf 87421510402190) (lf 7315497035) (lf 16443662515) (lf 133051376877596)))) (node (node (node (node (lf 1597579) (lf 1425443) (lf 1597579) (lf 1597579)) (lf 123705863938193) (lf 114912858300559) (lf 9298262528114529304756)) (node (node (lf 96217938927759) (lf 15369453626) (lf 96217938927759) (lf 96217938927759)) (lf 96218744414351) (lf 5973401671) (lf 3424531)) (node (node (lf 47830836371475) (lf 16242221170) (lf 47830836371475) (lf 47830836371475)) (lf 136901614297241) (lf 68725987057755) (lf 3342675)) (node (lf 120407194837147) (lf 7896134315035445444742) (lf 127008828350631) (lf 13825605710))) (node (node (node (lf 13355901063) (lf 15033720928) (lf 13355901063) (lf 13355901063)) (lf 1384611) (lf 114912858316945) (lf 8121131065)) (node (node (lf 88520417992841) (lf 15436636262) (lf 88520417992841) (lf 88520417992841)) (lf 102816619585683) (lf 1777753) (lf 3178789)) (node (lf 100615985488007) (lf 4094124085) (lf 139103322218709) (lf 3195235)) (node (lf 85835946946058649289785356) (lf 15638077641) (lf 1630362445917470794) (lf 100065759117336))) (node (node (node (lf 5033287691) (lf 13825851470) (lf 5033287691) (lf 5033287691)) (lf 127005338427527) (lf 63228026183699) (lf 1990891)) (node (node (lf 5570256915) (lf 133054732320846) (lf 5570256915) (lf 5570256915)) (lf 12685090997) (lf 136903762043081) (lf 3359035)) (node (lf 101715094462613) (lf 581699) (lf 1585320401054597152) (lf 3408241)) (node (lf 1288047087694594062) (lf 113813212455051) (lf 1135037413527748780) (lf 11678220316))) (node (node (node (lf 112710479093899) (lf 119858981978166) (lf 112710479093899) (lf 112710479093899)) (lf 96218878664843) (lf 5704933397) (lf 3187075)) (node (node (lf 46731190542357) (lf 128657491050586) (lf 46731190542357) (lf 46731190542357)) (lf 101167352135846) (lf 1558296054712647754) (lf 3293509)) (node (lf 1269787) (lf 1745101) (lf 827491) (lf 3375485)) (node (lf 53328528793629) (lf 7315628109) (lf 16309182643) (lf 11678236702)))) (node (node (node (node (lf 4764803079) (lf 12482723875) (lf 4764803079) (lf 4764803079)) (lf 1008894837821472912) (lf 114363102478478) (lf 991319)) (node (node (lf 113810124955787) (lf 136351925076026) (lf 113810124955787) (lf 113810124955787)) (lf 11745443982) (lf 5839151127) (lf 3277079)) (node (node (lf 87421443301523) (lf 16913309820) (lf 87421443301523) (lf 87421443301523)) (lf 1116994424628740264) (lf 68725718605853) (lf 3391835)) (node (lf 120407060603019) (lf 5973286983) (lf 127558852591782) (lf 1179749))) (node (node (node (lf 84122371432583) (lf 15704342563) (lf 84122371432583) (lf 84122371432583)) (lf 1482921) (lf 123709085556881) (lf 136905641238713)) (node (node (lf 7674566190327676371080) (lf 16241942642) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8929043885775664726162) (lf 48934106505241) (lf 3309861)) (node (lf 6715326495144419672198) (lf 68723570860061) (lf 139103322218653) (lf 3178857)) (node (lf 121506572230805) (lf 15638012041) (lf 15772442827) (lf 113259898847256))) (node (node (node (lf 11476770955) (lf 1425509) (lf 11476770955) (lf 11476770955)) (lf 8486322024707295297670) (lf 118211795902611) (lf 1925307)) (node (node (lf 10403094675) (lf 123159664394326) (lf 10403094675) (lf 10403094675)) (lf 16443154581) (lf 123709622493337) (lf 3326269)) (node (lf 119307280507017) (lf 1630403) (lf 123709823844560) (lf 3506545)) (node (lf 88521357615247) (lf 120410416439435) (lf 7852679251) (lf 13087506460))) (node (node (node (lf 112711552966797) (lf 126456051843126) (lf 112711552966797) (lf 112711552966797)) (lf 129205167055019) (lf 14832804051) (lf 3293443)) (node (node (lf 99516339626131) (lf 15033213024) (lf 99516339626131) (lf 99516339626131)) (lf 100617260679318) (lf 121510733439179) (lf 3342663)) (node (lf 50029859676187) (lf 47834058006599) (lf 1876195) (lf 3506557)) (node (lf 2214830105) (lf 14832771277) (lf 68727597867123) (lf 13087522846))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10604027934) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521357631633) (lf 15906480269) (lf 112434528969722038816768052)) (node (node (lf 1216014781350232070) (lf 12482797626) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 12684992683) (lf 14564368533) (lf 3547567)) (node (node (lf 954862087519248530) (lf 136354475212896) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825639449) (lf 120410684874907) (lf 3408207)) (node (lf 50029859659795) (lf 127007486189767) (lf 7047274595) (lf 10604380190))) (node (node (node (lf 9597689991) (lf 13825064995) (lf 9597689991) (lf 9597689991)) (lf 811043) (lf 5436465229) (lf 843863)) (node (node (lf 113811198828687) (lf 14362894422) (lf 113811198828687) (lf 113811198828687)) (lf 32439284424723) (lf 119311441649815) (lf 3522845)) (node (node (lf 118208171548823) (lf 133056611369066) (lf 118208171548823) (lf 118208171548823)) (lf 1414163272302936090) (lf 123709890977997) (lf 3375457)) (node (lf 120407194820747) (lf 5973286921) (lf 136904835915977) (lf 16644178040))) (node (node (node (lf 110512261243017) (lf 16644333688) (lf 110512261243017) (lf 110512261243017)) (lf 1026919682631073954) (lf 1008921229322158224) (lf 136905573990584)) (node (node (lf 1204243) (lf 117661569302606) (lf 1204243) (lf 1204243)) (lf 4094107701) (lf 103972048106303450790821912) (lf 3162419)) (node (lf 31337759301653) (lf 103916399599773) (lf 9298167940976811278492) (lf 3391851)) (node (lf 8117414157133615939732) (lf 58829979639883) (lf 8389501035) (lf 126454038577176))) (node (node (node (lf 11476885643) (lf 16644423800) (lf 11476885643) (lf 11476885643)) (lf 15637881001) (lf 8043744303020015894674) (lf 1711436585663037500)) (node (node (lf 14161207443) (lf 133055269191766) (lf 14161207443) (lf 14161207443)) (lf 3825655831) (lf 8265118743802991411352) (lf 3473729)) (node (lf 119309428007049) (lf 11953940565911115726914) (lf 1013430876934635680) (lf 3211639)) (node (lf 87971601793174) (lf 1679437) (lf 7718199347) (lf 15369207836)))) (node (node (node (node (lf 1597575) (lf 133051511095326) (lf 1597575) (lf 1597575)) (lf 123705863954577) (lf 1504246261309063182) (lf 139104933028053)) (node (node (lf 87420906365063) (lf 119859250413626) (lf 87420906365063) (lf 87420906365063)) (lf 15906349229) (lf 9003002018649834406036) (lf 3293453)) (node (node (lf 30238650343447) (lf 15704342629) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297269) (lf 1810525) (lf 3162451)) (node (lf 87421711769747) (lf 118211393151111) (lf 128108608643271) (lf 12483428410))) (node (node (node (lf 11208351879) (lf 14630469667) (lf 11208351879) (lf 11208351879)) (lf 1859747) (lf 6510223437) (lf 2039929)) (node (node (lf 7600842271574514024582) (lf 15033983072) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 100617462112403) (lf 118761685926038) (lf 3473695)) (node (node (lf 100615985488019) (lf 138554706460786) (lf 100615985488019) (lf 100615985488019)) (lf 12550758555) (lf 121510733455517) (lf 3514795)) (node (lf 8043618171440365453450) (lf 15638012103) (lf 1925227) (lf 10200834072))) (node (node (node (lf 1138699) (lf 12483674170) (lf 1138699) (lf 1138699)) (lf 127005875314855) (lf 63228026200147) (lf 2072811)) (node (node (lf 3422740499) (lf 15369617486) (lf 3422740499) (lf 3422740499)) (lf 93091568025198314593337364) (lf 123709622509769) (lf 3473717)) (node (lf 84628054252200188107210772) (lf 499745) (lf 1585320401323098192) (lf 3244397)) (node (lf 1302559) (lf 99740291233316286277107722) (lf 139104127393965) (lf 138548666662936))) (node (node (node (lf 147339658502154) (lf 13087719478) (lf 147339658502154) (lf 147339658502154)) (lf 1342104577679573002) (lf 1744981) (lf 16980549821)) (node (node (lf 7748434236364146507923) (lf 14630559834) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107957911) (lf 51133398278219) (lf 3178821)) (node (lf 7969822186296669536392) (lf 1679561) (lf 8634112179769926238370) (lf 3449251)) (node (lf 1318945) (lf 6241787981) (lf 134706483585203) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 1425571) (lf 1335443) (lf 1335443)) (lf 123705863905425) (lf 114912858267791) (lf 9298276040562678857908)) (node (node (lf 113810124972175) (lf 126456320278586) (lf 113810124972175) (lf 113810124972175)) (lf 96218677297294) (lf 5973401623) (lf 3277077)) (node (node (lf 30238650327047) (lf 16643981413) (lf 30238650327047) (lf 30238650327047)) (lf 136901614280857) (lf 53332555816989) (lf 3424599)) (node (lf 102814874558611) (lf 8486430125394151096454) (lf 127558852821190) (lf 14362476630))) (node (node (node (lf 13356032135) (lf 1876131) (lf 13356032135) (lf 13356032135)) (lf 1417379) (lf 123709085573321) (lf 8121032793)) (node (node (lf 114908697059465) (lf 15704342595) (lf 114908697059465) (lf 114908697059465)) (lf 133603213631667) (lf 53332287348809) (lf 3195173)) (node (lf 118208171532423) (lf 4094124061) (lf 123709890928797) (lf 3309923)) (node (lf 85837127663781805736280084) (lf 14027399305) (lf 1630362445917470762) (lf 102264782405656))) (node (node (node (lf 2885902347) (lf 14362722390) (lf 2885902347) (lf 2885902347)) (lf 127005875298439) (lf 102158438002440724053245970) (lf 1990875)) (node (node (lf 5570453523) (lf 136353267253326) (lf 5570453523) (lf 5570453523)) (lf 12416622741) (lf 119311441666201) (lf 3391803)) (node (lf 119307280507029) (lf 614467) (lf 123709890961617) (lf 3441009)) (node (lf 1288047087694561294) (lf 129207314784459) (lf 202317388120144) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 123157516910646) (lf 95118293082253) (lf 95118293082253)) (lf 129204361732267) (lf 5973385237) (lf 3195139)) (node (node (lf 10182981059645553156114) (lf 133055537627226) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101167352135830) (lf 1558296054712647706) (lf 3342661)) (node (lf 17044376608787) (lf 1876181) (lf 860261) (lf 3391869)) (node (lf 2214846489) (lf 14027432139) (lf 133605898215603) (lf 100066161770526)))) (node (node (node (node (lf 1543626759) (lf 12483584058) (lf 1543626759) (lf 1543626759)) (lf 1008894837687255184) (lf 114363102445710) (lf 991287)) (node (node (lf 113811198697611) (lf 138550948364346) (lf 113811198697611) (lf 113811198697611)) (lf 11745411214) (lf 5839052823) (lf 3424537)) (node (node (lf 100615582834835) (lf 128658296356966) (lf 100615582834835) (lf 100615582834835)) (lf 1116994424494424216) (lf 68725987057749) (lf 3473755)) (node (lf 120409073885339) (lf 7047028807) (lf 127008761233574) (lf 1876112))) (node (node (node (lf 92918464454791) (lf 15704809578) (lf 92918464454791) (lf 92918464454791)) (lf 1876137) (lf 123709085524113) (lf 136905641107641)) (node (node (lf 936828446616682632) (lf 16643981379) (lf 936828446616682632) (lf 936828446616682632)) (lf 8929061900174174208146) (lf 53332287332377) (lf 3326245)) (node (lf 7895918115861830975622) (lf 8389107765) (lf 139103053717661) (lf 3211625)) (node (lf 121506572230797) (lf 8560262142083443769480) (lf 15772442795) (lf 117657945423896))) (node (node (node (lf 13624254603) (lf 1876142) (lf 13624254603) (lf 13624254603)) (lf 12416524455) (lf 133605361377491) (lf 1794235)) (node (node (lf 12013707411) (lf 14362124374) (lf 12013707411) (lf 12013707411)) (lf 9002857885867424759956) (lf 136904298930377) (lf 3350935)) (node (lf 119309428007063) (lf 1663171) (lf 1013430876934635680) (lf 3539313)) (node (lf 88521357582479) (lf 129206509461643) (lf 7852679219) (lf 113260167282716))) (node (node (node (lf 918828891648401546) (lf 128655075131446) (lf 918828891648401546) (lf 918828891648401546)) (lf 129204361715851) (lf 16443416787) (lf 3326211)) (node (node (lf 99516339658901) (lf 15369764960) (lf 99516339658901) (lf 99516339658901)) (lf 1515577) (lf 14832853203) (lf 3408201)) (node (lf 50029725442067) (lf 56630151028807) (lf 1908965) (lf 3539325)) (node (lf 53328528777241) (lf 15906513101) (lf 68727329415253) (lf 113260301500446))))) (node (node (node (node (node (lf 1138823) (lf 15369224222) (lf 1138823) (lf 1138823)) (lf 123705863954589) (lf 8707854109071898132620) (lf 139104933028083)) (node (node (lf 87420906365067) (lf 13087752250) (lf 87420906365067) (lf 87420906365067)) (lf 11611234445) (lf 16443482325) (lf 3383707)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 8120639513) (lf 14698569883) (lf 3457359)) (node (lf 32437673615371) (lf 127008023060679) (lf 7047274567) (lf 1335440))) (node (node (node (lf 11208302727) (lf 13825761358) (lf 11208302727) (lf 11208302727)) (lf 1368227) (lf 53331750412361) (lf 843831)) (node (node (lf 6420178585566483398790) (lf 14630469699) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 63225878470707) (lf 118211661586583) (lf 3359007)) (node (node (lf 100615582834823) (lf 136355146301546) (lf 100615582834823) (lf 100615582834823)) (lf 1414162721943142426) (lf 139103322218715) (lf 3408225)) (node (lf 120409073901723) (lf 99135754527527676485877768) (lf 136904835915945) (lf 16912613500))) (node (node (node (lf 756688309946753158) (lf 16912449571) (lf 756688309946753158) (lf 756688309946753158)) (lf 1324087979878400006) (lf 1008921229187940496) (lf 1121530463204868280)) (node (node (lf 1543675923) (lf 119860592590926) (lf 1543675923) (lf 1543675923)) (lf 3825639445) (lf 123709622509781) (lf 3195187)) (node (lf 48932092846103) (lf 139100905971869) (lf 9298154428528259072156) (lf 3457387)) (node (lf 8117414157133615939724) (lf 50033081278475) (lf 7315742797) (lf 128653061865496))) (node (node (node (lf 13624369291) (lf 16912859260) (lf 13624369291) (lf 13624369291)) (lf 15637749897) (lf 8929188018558074372242) (lf 1711436585662906428)) (node (node (lf 12013756563) (lf 136353804124246) (lf 12013756563) (lf 12013756563)) (lf 3691405335) (lf 9150562459341049888920) (lf 3506497)) (node (lf 6789122479188201341064) (lf 1646787) (lf 1859683) (lf 3252619)) (node (lf 87971601793166) (lf 5436448843) (lf 16443662563) (lf 126454307012636)))) (node (node (node (node (lf 1204363) (lf 136350046027806) (lf 1204363) (lf 1204363)) (lf 88521223381137) (lf 1504246261309030414) (lf 139104933028021)) (node (node (lf 96216999387271) (lf 123157785346106) (lf 96216999387271) (lf 96216999387271)) (lf 15906218125) (lf 1761367) (lf 3326221)) (node (node (lf 47830836387863) (lf 15705350250) (lf 47830836387863) (lf 47830836387863)) (lf 101717107875993) (lf 53332555817045) (lf 3277139)) (node (lf 87421711769739) (lf 127007486173319) (lf 128108608643239) (lf 1179715))) (node (node (node (lf 13355835527) (lf 14631067738) (lf 13355835527) (lf 13355835527)) (lf 434211) (lf 6510223433) (lf 8121131113)) (node (node (lf 88520417992845) (lf 1876163) (lf 88520417992845) (lf 88520417992845)) (lf 133602945179827) (lf 118761685827734) (lf 3490079)) (node (node (lf 118208171532435) (lf 138555109113976) (lf 118208171532435) (lf 118208171532435)) (lf 846779546229620890) (lf 139103053766861) (lf 3539297)) (node (lf 8043618172539877081226) (lf 13490512009) (lf 59930564976683) (lf 10939990040))) (node (node (node (lf 1812062219) (lf 1425475) (lf 1812062219) (lf 1812062219)) (lf 100617059360903) (lf 63228026216531) (lf 2072795)) (node (node (lf 5570224147) (lf 126457662455886) (lf 5570224147) (lf 5570224147)) (lf 12416622771) (lf 136904298930391) (lf 3359031)) (node (lf 84628054252200188107210760) (lf 175925887434784) (lf 1585320401323098144) (lf 3285391)) (node (lf 18144022454287) (lf 120410416455883) (lf 1135037413930598572) (lf 86871887822876))) (node (node (node (lf 86321394720907) (lf 113261912113206) (lf 86321394720907) (lf 86321394720907)) (lf 1342130965958639626) (lf 5973385299) (lf 1139544861982818492)) (node (node (lf 15944596496403) (lf 15369715802) (lf 15944596496403) (lf 15944596496403)) (lf 101717107859607) (lf 51133398278171) (lf 3195205)) (node (lf 7969822190145161576584) (lf 1745097) (lf 8929260084949279064226) (lf 3187075)) (node (lf 18144022470681) (lf 7315529805) (lf 16309313747) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 12214255651) (lf 1597587) (lf 1597587)) (lf 725166411895472272) (lf 114363102478534) (lf 991347)) (node (node (lf 113811198713999) (lf 128655343566906) (lf 113811198713999) (lf 113811198713999)) (lf 11745444006) (lf 5839151175) (lf 3326229)) (node (node (lf 47830836371463) (lf 16644874360) (lf 47830836371463) (lf 47830836371463)) (lf 136901614182553) (lf 68725718605909) (lf 3211609)) (node (lf 120407060603027) (lf 8486466154191170060422) (lf 127558852821158) (lf 14630912090))) (node (node (node (lf 1122313) (lf 15435874339) (lf 1122313) (lf 1122313)) (lf 1482915) (lf 114912858284177) (lf 8120901689)) (node (node (lf 114909770817679) (lf 15705071722) (lf 114909770817679) (lf 114909770817679)) (lf 133602945163411) (lf 66526963769431) (lf 3227941)) (node (lf 118209782210711) (lf 8389107771) (lf 139103322218701) (lf 3342691)) (node (lf 85837127663781805736280076) (lf 15638143177) (lf 1630362445917274154) (lf 10201096216))) (node (node (node (lf 5033385995) (lf 14631157850) (lf 5033385995) (lf 5033385995)) (lf 6715398561535624495238) (lf 120410953392339) (lf 1990843)) (node (node (lf 82814444134824463330082835) (lf 138552290541646) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16443187381) (lf 136903762043033) (lf 3506491)) (node (lf 101715631349911) (lf 680003) (lf 123709890961569) (lf 3457393)) (node (lf 1288046537603203086) (lf 120410282221707) (lf 1990771) (lf 102265050841116))) (node (node (node (lf 112710479126669) (lf 12214640694) (lf 112710479126669) (lf 112710479126669)) (lf 102815948431499) (lf 7852433429) (lf 3227907)) (node (node (lf 86321931657363) (lf 136354072559706) (lf 86321931657363) (lf 86321931657363)) (lf 828762948696850582) (lf 1558296054712582170) (lf 3162439)) (node (lf 17044376608779) (lf 1026937276964864194) (lf 893029) (lf 3416479)) (node (lf 53328528793625) (lf 14832738507) (lf 1099011914909499570) (lf 102265185058846)))) (node (node (node (node (lf 4764852231) (lf 1597475) (lf 4764852231) (lf 4764852231)) (lf 319523) (lf 113813011087502) (lf 942183)) (node (node (lf 96217938911367) (lf 13825065027) (lf 96217938911367) (lf 96217938911367)) (lf 96218677297294) (lf 12617969311018801217558) (lf 3522841)) (node (node (lf 118207768879251) (lf 133056342933606) (lf 118207768879251) (lf 118207768879251)) (lf 1531963) (lf 68725987057741) (lf 3490139)) (node (lf 102815008776339) (lf 4899528713) (lf 1908841) (lf 15436218470))) (node (node (node (lf 110511187370119) (lf 16241279011) (lf 110511187370119) (lf 110511187370119)) (lf 1482925) (lf 1008921229322191048) (lf 136904835801273)) (node (node (lf 936836693155233932) (lf 16644595832) (lf 936836693155233932) (lf 936836693155233932)) (lf 1482805) (lf 66526963769417) (lf 3309863)) (node (lf 7896026202252887867526) (lf 8389107741) (lf 139103053652125) (lf 3309929)) (node (lf 121506572181645) (lf 1663051) (lf 129207851638955) (lf 119856968712216))) (node (node (node (lf 10403045515) (lf 15436464230) (lf 10403045515) (lf 10403045515)) (lf 11342766217) (lf 120410953375891) (lf 1135040162709586106)) (node (node (lf 14161191059) (lf 15369683030) (lf 14161191059) (lf 14161191059)) (lf 1499191) (lf 123709622395033) (lf 3375425)) (node (lf 101715094446217) (lf 1728707) (lf 123709823844512) (lf 3277173)) (node (lf 87421577519247) (lf 8634004080183119200394) (lf 64329148424243) (lf 117658213859356))) (node (node (node (lf 1171471) (lf 133053121708086) (lf 1171471) (lf 1171471)) (lf 8633913991695816810658) (lf 14295916693) (lf 3350935)) (node (node (lf 117108525703317) (lf 126458870415456) (lf 117108525703317) (lf 117108525703317)) (lf 3825655861) (lf 121510733439131) (lf 3195211)) (node (lf 32437539397643) (lf 56630151012359) (lf 1941733) (lf 3383707)) (node (lf 6509830173) (lf 14027432077) (lf 68727329415221) (lf 117658348077086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x102a498c45d0951 0x25c3cf49338856 0xec41bb493590be 0x107c1d4841a926f) (w 0x1ce63bf87389273 0x1b7c49dc77f0d4d 0x1e2249fc1d1127b 0x1dfc36f49418866)) (q (w 0x25160c581d09287 0x23dc407889b03f2 0x25c219841a928f 0x1ba634286e89293) (w 0x16524a5c18b111d 0x13541bb494d8ad6 0x25460fc8552929f 0x254e478818b1129))) (q (q (w 0x7544aac93b0e49 0x1b4e3bf86d292af 0x16aa4acc2fd05e9 0xac20e495b84c2) (w 0x257e1fa893692bb 0x1dfc3a84961883a 0x10cc21b837692c7 0x1ac634286b092cb)) (q (w 0x172c37887670e99 0x9ec14f45cb86ca 0x1d36052829a8de3 0xa724b3c10705e9) (w 0x4a42574969814a 0x186430d88e092d7 0x248431288e692db 0x62c0e9496d92da)))) (q (q (q (w 0x219430d885492df 0x186c314888092e3 0x239c30e887092e7 0x258420f497592e6) (w 0x186430e887a92c3 0x2204313892092ef 0x7e43cc497792ee 0x25ee10681e892f3)) (q (w 0xaac359876f0d89 0x4dc0f546c58462 0x25fe1e9841692fb 0x12a4c0c2d70c29) (w 0xec42574983804e 0x4340ea49858752 0xb3c15c498783ee 0x262e36986de9313))) (q (q (w 0x7e419b834f0642 0x263e1288596931b 0x158a4c8c4d70c91 0x1ddc393499389be) (w 0x4940f449958eea 0x266609281e4932f 0x21c24cdc7f310aa 0x26760f28123024a)) (q (w 0x79c09280a51189 0x2940f3499f83ca 0x229441580189343 0x219c04c80189347) (w 0x1dca4d2c8491186 0x13540b449a78d0e 0x1cb439549a9824a 0x1c1a4d6c6e71357))))) (q (q (q (q (w 0x1cb438447078eb2 0x1a9e4d386a68e13 0x1b824d7c9550aa1 0x624d8c7750eee) (w 0x1c624d9c1970336 0x26de39289b58efe 0x1b524dcc6830dad 0x26ee35486d58eee)) (q (w 0x22324dcc9b90e3d 0x26ce443881d1366 0x20be454882f0031 0x26cc0ce81950332) (w 0x26ce4da8772833b 0x26f642488c30031 0x20ce41988ad0031 0x2076443881d0031))) (q (q (w 0x1af41b2867f0de9 0x27061c58416937f 0x270e29b853306ed 0xa5a4a7c4cb129d) (w 0x3c0d449c584a2 0x10c41bb41a98356 0xddc41a80188357 0x1b3e3bf86ce906b)) (q (w 0x24ba38ac76d0e29 0x21ba4e3c8e90c36 0x1ffa4e4c8d50c3a 0x624e5c7f50c52) (w 0x239a40cc86d1032 0x220a4e6c8710606 0x94417d49cf8c52 0x274e297837693a3)))) (q (q (q (w 0x1aba3bac7770ee9 0x135c32246838d06 0x275613082448d5f 0x275e43a83031209) (w 0x8c436887710d69 0x236c30d89048d6b 0x237c415824493b3 0x276e37683649057)) (q (w 0x212648d88490489 0x2776445861b1135 0x1ffc4efc61b101d 0x1344270897493c3) (w 0x1fd430e880e93c7 0x8c433f86bc93cb 0xd9416386f50cff 0x1af602f829e858f))) (q (q (w 0x7924f3c09903cd 0x182c4ea49e98236 0x89c32286490b02 0x27ae22f84ac93ab) (w 0x27b6113822b05f5 0x7aa4f7c27b052d 0xd7c25849f18132 0x2940f549f386b6)) (q (w 0x21d430e890493eb 0x269e4d3870293ef 0xa724fcc1a103c9 0x1dfc38149fb84a2) (w 0x1c6a4ffc72513fb 0x181c3204a018eee 0x281638386ac9407 0x1aa503c35b072d)))))) (q (q (q (q (q (w 0x28261fb85250352 0xa7a505c2510b35 0xe5c0348a0d84a2 0x283e04e841d0836) (w 0x284619b83350fdd 0x284e44a83350fcd 0x28563f583351131 0x285e3e9833f10cd)) (q (w 0x28661ad83610b39 0x6235ac6b50611 0x6250dc81510a2 0x4124f6c9f313da) (w 0x287606d84890376 0x209e45088270031 0x27450fc2790535 0x14fc1a481c89443))) (q (q (w 0x289622d84ac9447 0x17ac15e4a278996 0x187c47245eb85a2 0x5e43f34a298c4a) (w 0x190a515c8951012 0x1d5a516c57d0b02 0x12dc43246818d02 0x146c475475790aa)) (q (w 0x111a517c7e3120e 0x1d0a518c36f06e6 0xe3c20e4a338efe 0x49410181e4946b) (w 0x28e604b8784946f 0x12aa51dc5c50cd1 0xd3a51ec35b06be 0xcfc51fc6671362)))) (q (q (q (w 0x290e0c681e49483 0x62522c2650779 0xa6a523c135025e 0x262c1914a4984e2) (w 0x1dbc3384a4b869e 0x8c400286b3149b 0x19cc3388004949f 0x19ce1d48a068ce3)) (q (w 0x1d4a3a1c7430b6d 0x1a1c3a14a518eea 0x294e019841c8e87 0x106a52ac1a11065) (w 0x1992339c41f0ce6 0x1dcc51d4a578b8a 0xc0418187ca94b3 0x29764c5832494b7))) (q (q (w 0x17143314a5f869e 0x298e2e285b294c3 0x1f82342c6850db1 0x15ec2b746d98676) (w 0x1b4c3b9456f845a 0x299e19b866494cb 0x1992534c33f0ccd 0x24c3cc4a6b8b86)) (q (w 0x1c0e4b1870294db 0x274a4b1c269053d 0x1dbc359452b8a56 0x1d1a4e9c2310e1a) (w 0xa1414d4a6f8eb2 0x1d163bb874494e3 0x1c32539c47d08cd 0x1e22386c6ed0ede))))) (q (q (q (q (w 0xdda53ac0a5012a 0x12c42568383098e 0x13341c184ae94ef 0x29ee1c5841e94f3) (w 0xdda53ec38306ed 0xd42584a7f8a4a 0x12041bb4a818062 0x2a16052841a9507)) (q (w 0xdda543c0650535 0x12c2544c4c7099a 0x81c2b04a8b871a 0x2a3e26e8376951b) (w 0x184a548c47b06ed 0x2a4e320864905ae 0x190254ac52314fd 0x16a254bc59f0bf2))) (q (q (w 0x2a66320864504ca 0x6aa54dc27d053d 0x29420f41ab886a 0x1ee43d78018953b) (w 0x1a1c3b986688f5f 0x1452686ec8d0f 0xa9452746ed86ca 0x11ec2af4a4d8546)) (q (w 0x8cc00c4a9f895a 0x19042c08a928467 0x2a8e04381e69543 0x2a962b183fb0abd) (w 0x157a4dfc9bf0461 0x1f7a553c5610762 0x19a2554c8d90302 0x79a555c5c50a36)))) (q (q (q (w 0x15b2556c087041a 0xeac1c9456d8af6 0x150c1b98544955f 0x1516396875a8a87) (w 0x25aa558c20d0f11 0x2ab43c4496b929e 0x2ad61ec84169567 0x2ade32082650c89)) (q (w 0x2ae61fd84030179 0x74255dc29b0f11 0xab417a4abd821e 0x2b063bb86a8957f) (w 0x1bb61e083c70dd9 0x2b0e1d983a90b35 0x2af44ddc9bb0649 0x133c2564ac582f2))) (q (q (w 0x2b2619f834e958f 0x156c2af82130881 0x1c62565c37306de 0x2b3627986878d0e) (w 0x10ac20689ff0a99 0xa41d7804a959f 0x1c6a568c2630053 0x13dc4a2871b9582)) (q (w 0x136c1bb4ac18316 0x13645474ad389be 0xf140bd84f6951f 0x1d1c3ac871c95ab) (w 0x1d664aa85528e8f 0x17da56bc17903a1 0x12a56cc6410b1a 0x2b6e06180bf004a))))))) (q (q (q (q (q (q (w 0x13da56ec38b0961 0x17c20d4adf8a26 0x26dc2a74ae180ce 0x7a2572c4f515c7) (w 0x15143954ae78412 0x1aee35d82308a8b 0x1cae2d0842f0ba9 0x782574c19303cd)) (q (w 0x102a575c0870412 0x1e22576c55313fe 0x1d640e84aef842a 0x2bce21585d495e3) (w 0x1e2257ac4270aa5 0x7dc3d84af7810e 0x2bee215855095f3 0x19a237ac6f506c9))) (q (q (w 0xcdc100834f1362 0x2bfe03f81d495fb 0x106c39284210aa1 0x2c0e19b884c9603) (w 0x1e22582c08b0f11 0x25540e84b078872 0x12a401984ac92ab 0x106c01784169613)) (q (w 0x2c3619d83229617 0x2c3e2ea85450a99 0x24cc588c7030ba9 0xe542544b138856) (w 0x2543f94b159612 0x2c2c1cb4b178f12 0x133c54c4397882e 0x2c66267855a9617)))) (q (q (q (w 0x2c6e3e982070fe5 0x154258ec20b0fe5 0xff42ad4b1f936e 0x2bbc2734b218802) (w 0x2bbe10a87b089cf 0xbd258ecb1d0f61 0x9342cb4b2381ca 0x198a593c5a7164b)) (q (w 0x18c4528c5d514a2 0xd41c94b298c6a 0x1672595c5950b2e 0x256c2ce4b2d871e) (w 0x167c2ea495b8b2a 0x10841df8396965f 0x2cce39285509663 0x47c57ccaf90fe5))) (q (q (w 0x214440a8019148e 0x2cde50b8666966b 0x199a59cc2610b51 0x84c3c44b3b8bf2) (w 0x2cfe21d8788967b 0x62c27b4b418ab6 0x1bce37983649687 0x2d1618381fb069d)) (q (w 0x625a3c4cf1629 0x291c0f4818d011a 0x1fcc3e98789031e 0x7b40fc81ff1336) (w 0x20562478851102a 0x1c7a386c70d06c9 0x217454c471f8e5a 0x250e4a187188e5b))))) (q (q (q (q (w 0x158a4cdc61910bd 0x12a2523c5610902 0x29943334b498716 0x1dfc3b98b369697) (w 0x1f4c0bd84f50e32 0xde4207471990ce 0x2cde583855a8eff 0x260a2b7c3610add)) (q (w 0x8b42b6425f84be 0xaf611582bc8adb 0x96a12bc22704ad 0xd7c232425b844e) (w 0x184e2c0861288cb 0xe4a2b8c22d0ae1 0x8ac15d439386b6 0x11a61af84688577))) (q (q (w 0xa0213fc22904fd 0xd7c23142818452 0x119e1af846688c7 0x962235c35f08d5) (w 0xd6c1ca4259844e 0xae611582b8872b 0x18524c0c5811301 0x8a414146158b02)) (q (w 0xf861ae83e08507 0xf7a2e8c57f0ba1 0xd741f143df86ba 0x257e1ae895e87c7) (w 0x16aa2d4c57d0b51 0x15fc2e945ab8afa 0x15fe2bf85ce8ba7 0x17aa2e7c22b1311)))) (q (q (q (w 0xd7c53945eb8456 0x26261ad8aae9307 0xe02137c22104dd 0xd541e6438186a6) (w 0xf2e1aa83ca879b 0x18122d1c5750b45 0x88c15546058af2 0x87e10f82468557)) (q (w 0x9b2123c35708a9 0x8942b4426d8442 0x115608f8a26844b 0x2a6a2b4c07b1445) (w 0x88c3624a238132 0x289e29a8aca8d8b 0x283a504c5391411 0x27cc53b4a0f8026))) (q (q (w 0x1bb61aa86ec94e7 0x1253bc0990539 0x19f4002467b8cf6 0x19d633a80048cfb) (w 0x1233bc6770009 0x1a2401140058cf2 0x35e34980d68047 0x8c233cc6b30461)) (q (w 0x1ae411846898d6e 0xb3636682cc8463 0xe9a1b2c6ef06c9 0x1d9431543a78dfa) (w 0x1ace3b4862a8d27 0x1a8a315c76b0c55 0x1db434e46a38eee 0x8e3b680228d3b)))))) (q (q (q (q (q (w 0x1a7a06bc76d01ad 0x1bac352469f8dd6 0x1ade3b787308d4b 0x1cca35cc76f0ded) (w 0x1dc436346cd8ee2 0x1bae3b886fe8d8f 0xd9233ac7710ce9 0x1d9c33b43658ee2)) (q (w 0x1a263b386888cef 0x8c2002c74f0009 0x1c8c34642318e9e 0x1bbe39187108d1b) (w 0x1bca33dc7230cf5 0x1b7434546f38e46 0x1a3e36e868e8d17 0x1b6a34bc6dd0d2d))) (q (q (w 0x1b7433e46db8dba 0x89e11380188cfb 0x6211bc2370031 0x8a400c422d845a) (w 0x8ae11580188453 0x6211ac2350031 0x1fc400c46dd9042 0x1bf641c80188def)) (q (w 0x6237fc8410031 0x211400c47118fa2 0x1cc641e80188e47 0x91200cc7870031) (w 0x44122400b8016 0x5600a82448023 0x892122c8230489 0x15b2112c57306b2)))) (q (q (q (w 0x15ec2b8457386c2 0x8b61b0822c8ae3 0x91236ec3510db9 0x1fec37b4245915e) (w 0x1bf645986fc8def 0x1c4237fc8bb0dfd 0x22fc39147118fb6 0x1cc645b87308e47)) (q (w 0x282200cc7910031 0x1c50747338806 0x1d960f78ac48e9f 0x21523b3c64b10cd) (w 0xddc22c87698c4a 0x1dae42f885110ba 0xc8a3b6ca010e09 0x1da442f476f8daa))) (q (q (w 0x1dde0c08b0c8ee3 0xc8c36987731555 0x14d43e981810676 0xa843298861166e) (w 0x1e4617685ce8f0f 0x1dc426387871629 0x17dc42b885d06ee 0x195c426864b10ce)) (q (w 0x15b632988510ada 0x15b4304861910c9 0x214442e837710be 0x8aa2b6c6550ed6) (w 0x2af23b5c0110016 0x81c3d887f30316 0x1f4a3b8c1ed0422 0x2ac43f94787967a))))) (q (q (q (q (w 0x1fc619a834e8fa3 0x14e427a81810fa5 0x266c43248218a1a 0x20e626787689047) (w 0x1cb6411885f0e5a 0x156c2188b150ed1 0x91c37786ca907b 0x189423986cb8556)) (q (w 0x32c4da88210c4e 0x1a140da87770586 0x199c3be87730d4a 0x14e43e981810676) (w 0x20f40f688570a1a 0x217c2eb8851154a 0x181c43385f90ada 0x195c426872d1046))) (q (q (w 0x17a442f88231072 0xf3c1cb40cb8e5a 0x32e32a80ca872f 0x74a239c76f0d51) (w 0x181e208856d940a 0x1cb603f817303cd 0x105c3b7c06307c1 0x26d452c4821883a)) (q (w 0x19a44d984f69047 0x20e619d851b0302 0x20f62638a8f12e1 0x171441c87d3144e) (w 0x215c42983c5109a 0x195c32588670caa 0x2184428885d06ee 0x2c1c20b48418ca6)))) (q (q (q (w 0x1ddc4b882a115b2 0x1714334877d0d0a 0x21841df8b490676 0x219c23d84870a1a) (w 0x20e2422c5350fa6 0x1f4c42288af8b8a 0x211643388610a6a 0x2cda502c6a70cd1)) (q (w 0x194c420883d108a 0x214442e83770196 0x215c32b884d0c96 0x146c56a483d8caa) (w 0x21165588aa49083 0x26d43b9833f0cd1 0x171442287f315aa 0x211629c87d30a1a))) (q (q (w 0x285c28d868715a9 0x1f44343c6610fa6 0x282607284648fa3 0x71c06c82d90205) (w 0x1cda16cc1e50386 0x158239bc2250cfa 0x283e29c843b0426 0x1fca54dc7d30f12)) (q (w 0x270442946878d0e 0x1c4a555c3bf078a 0x286a557c2470cfa 0x2b1600880150016) (w 0x2af2565cb3f1079 0x2aac4b84ad982f6 0x1f4c45783fb161b 0x218441e80cb0a72)))))))) (q (q (q (q (q (q (q (w 0x213432588670ca6 0x2c344304b378cae 0x2c3656580cb0ca6 0x2d3627b851b1535) (w 0x2d340c581811635 0xc1c1a786df136a 0x25c426887b1066e 0x156c2b081ed161a)) (q (w 0x20f44328b371596 0x195c426864b10ce 0xadc09682f4961b 0x74c2d78a049637) (w 0x1d9619d81ef0eca 0x214c20d807f162e 0x20e4502c181078a 0x1ec442a87d30b8a))) (q (q (w 0x133c28683f70a72 0x2184552856109c2 0x74c58e4b1790ce 0x19a43be86b1140a) (w 0x1f4c0c0833b0b8a 0x7b4433850d0a72 0x1fc5558855162e 0x21841e288530836)) (q (w 0xa844ac4a05877e 0x13b43b28a9a92b3 0x74c3558715093e 0x7b43f9818b021e) (w 0x2ac43d8807f10aa 0x28142ad84b309c2 0x214c20d841706f2 0x21841df83c51556)))) (q (q (q (w 0x1f4a276cb1710ce 0x219c4308539115e 0xc0418286c48ecb 0xc8c27c834f08a2) (w 0x62c36a8a010dbe 0x1dc43f986a91276 0xcdc45787d3040e 0x2c6427088550f62)) (q (w 0x7b427687650ab6 0x21345868acb162e 0x216c325865710ce 0x32c32988610bae) (w 0x4e450d40cb907a 0x195442b44ed8262 0x12c2065c0cb0ecb 0x114c37647718722))) (q (q (w 0x20f63b684f28ddb 0x13d2502c6e9069d 0x269c2054a9b9366 0x269e2e283c50cc6) (w 0x2ac62e283c51599 0x199a565c71b09e9 0x2a6e19d81811536 0x218c566c61710c9)) (q (w 0x1fca58bc0cb161b 0x1c1c2084b1d826e 0x2d363108854966f 0x13d25a7c0cb10c6) (w 0x2d4633387770bbe 0x2d4e0e8893d069d 0xc4c3f987b103f6 0x604311884b026e))))) (q (q (q (q (w 0x41c17e884d0676 0x1754381840a96ab 0x1a1e106868696af 0x2d5c21087d10ac5) (w 0x196c43085c5078a 0x2a645a4885316aa 0x1f4c065886310ba 0x12b4320859f0c8a)) (q (w 0x11ec5a784a906f2 0x215c29a853310ce 0x12042438b170a46 0x1f46428885d06ee) (w 0x12ba5a7c1d10fe5 0xb41134b55820e 0x1cfe379873e96b3 0x7a25adc0631435))) (q (q (w 0x10842b04b5d811a 0x265e105899696bf 0x26fa54dc51b1535 0x68450d4b618b92) (w 0x1dd43324b63834a 0x2d9e2e285d496cb 0x17942ed8b4b0eed 0x1a143bb4b698a36)) (q (w 0x1c6427a85dd0e42 0x1714343471996d2 0x156c4298441144e 0x21741bb84d90fa2) (w 0x12b2343cb1710a2 0x1c644264b6b8892 0x146c0bd833f0cb6 0x8343e988610fe6)))) (q (q (q (w 0x218c2208a270d0e 0x13642af855b0196 0x1f44428885d06ee 0x1912343c661162e) (w 0x13e238cc2fd0bf2 0x1b4c4da83230bca 0x5ec19a834f0dbe 0x289c10687d30fe6)) (q (w 0x7b406588630882 0x21343e8855f0ab6 0x193443083c50ca2 0x183432282fd10a6) (w 0xddc26c868710ce 0x1a1e58b885110ba 0x2d4628d818116a1 0x1f442ad8b070d0d))) (q (q (w 0x214442e837709b2 0x17743324687962e 0x1aa436a87750646 0x115c256810703a2) (w 0x5e419f862110aa 0x171410687d30fe6 0x32c4318441144e 0x197442681ed0ab6)) (q (w 0x21741bb84d90abe 0x219c58b87d110a2 0x215c32c88610c9e 0xbbc2cb46878d0e) (w 0x156c583868696db 0xddc58b84d90fa2 0x13d2343c85110ba 0x1a1a3e8c17b0a36)))))) (q (q (q (q (q (w 0x36c0814b07967e 0x12c258bc1cb038e 0x75c3f94b6f805e 0xe041b1824696e3) (w 0x34c33e86fb0e26 0x13cc27b801f009e 0x21745624b739266 0x1c363868246958b)) (q (w 0x24cc5bac01f0701 0x15325bbc42b081a 0x19f437d4b799356 0x2ddc229804f003e) (w 0x13cc27b8933081a 0x4942564b778856 0x14f429f837696f7 0x14fe374870a8a7b))) (q (q (w 0xd3a5bec2010f61 0x20543d84b7f8402 0xde422484a8902b 0x21825c1c4f31703) (w 0x3942344b858c9a 0x13d25c3c4af0952 0x2e2e0b98b898892 0x2e36018812b04ad)) (q (w 0x165240ac2011029 0x1d9c4314b8f870e 0x194c4304b91959a 0x21945c88b290b8a) (w 0x2ca62158acd10c6 0x89412386ef0e69 0x2b7c27985b301a6 0x198c3b989b51466)))) (q (q (q (w 0x10345ba840a9723 0xf145b98ace96eb 0x27f44da865310c2 0x153430c861b0e4a) (w 0x2194409884f0856 0x2ca65948acd10c6 0x13c00f80d30e6d 0x103427b84f30b66)) (q (w 0x27f44da8a330816 0x1cde1e2854d0e4a 0x1be4123836316e9 0x34c00286750e1e) (w 0x13dc279804f003e 0x27f44da840b081a 0x12ba069c54d0e4a 0x144c3b3470f8256))) (q (q (w 0x1d9e56688631652 0xfb61f683e90815 0xf32594c19b1435 0xf36207840b00a6) (w 0x2cd409a812915f1 0x2cd609c877095f3 0x219430b865510c5 0x172a3b3c76710ae)) (q (w 0xfa42d945cb87e6 0x19fc3a04b7387e6 0x2e564ca854e9727 0x26b42a74b978cce) (w 0x215a5cdc34f1733 0x193c42b4b9d8cb2 0x16741d68596973f 0x2e8e2158aec9743))))) (q (q (q (q (w 0x7425d2c391095d 0x10f43c44ba7935e 0xbd25d5c55b1753 0x18045b04bad81ce) (w 0x2d8633486670c06 0x2bbc3e98a171689 0x2ea40654aef8f12 0x2bbe59e8aee968b)) (q (w 0x2ebe21285c90ba9 0x2ec61b783a9170d 0x2ece1b78387170d 0x4dc3f987d10f0d) (w 0xe1c25484af0892 0x186430e885f1096 0x157457786df136a 0x219432a8857168a))) (q (q (w 0x2c3406584cd10ce 0x1e1e3b3885912e2 0x32c2668b450ac5 0x1d9c42c8971161a) (w 0x2bbe0838b6a92e3 0x195459ecb3d0a8d 0xdb41b7878712e2 0x1d9c42c8b0d0196)) (q (w 0x5c406c81048ecf 0x2bbc27a478782de 0x2b2e56581d092e3 0x2c325a2c67f0ec5) (w 0xdda3b3c7670c96 0x9ba296c5310a5a 0x2e92586c6890d82 0x2cd45b14bb5826a)))) (q (q (q (w 0x79c57b8af896c7 0x7b442a87f303ca 0x1cfe39f85a295ef 0x2be60f282050f11) (w 0x26543344bb78326 0x148419d8551132b 0x2ee45db87d29773 0x188c42a884b026e)) (q (w 0x218c21585c50c42 0x2134433886110b2 0x187c42f4bb78cba 0x1fcc5db88569777) (w 0x141c5b14bb7973a 0x188c42a8af71096 0x2edc5dd87f30c42 0x141e42c885710c6))) (q (q (w 0xbec17c82cf0579 0x2ede099825516c7 0x1f4a283cb9f0a0d 0x9b41cc8bb90a5a) (w 0x1d0436083c90b46 0x19fc3448a630b6a 0x175433185ff0bb2 0x216c42e88510b8a)) (q (w 0x1a043928a331026 0x154439387750e52 0x134c25743c98a1a 0x1fc3bf4b9f870e) (w 0x257a3bfc1eb095e 0x13241bb495f88f2 0x16942ca4bbd89a6 0x2e3e2d28b8e977f))))))) (q (q (q (q (q (q (w 0x2caa5e0c1391749 0x2a4a595c5950756 0xfec49b4bc3890e 0x169454949378902) (w 0x19142fc8a66978b 0x299e3a987750ece 0xbf45e3c337069d 0x299e3ae86e914ce)) (q (w 0x299c2ea83a30e7d 0x147428f865d109a 0x213c42d85510aa6 0x219c21585830c5a) (w 0x2db4256473f8ece 0x167c549864908ae 0x1cfc39486810baa 0x2154311884b03f2))) (q (q (w 0x1d9c42e842b0c42 0x1cfe43385c510c6 0xefc28581971651 0xde4250839115da) (w 0x2ee42cf87d30b2a 0x1a0442a884d0baa 0x154c39486210cba 0x12cc21585c503f2)) (q (w 0x21442b888630e7e 0x218c5dd886710c2 0x2e74283885910ae 0x97417782568e7f) (w 0x299e25785990062 0x1cfe42b864f0e7d 0x2ca6307830d0c85 0x160c21581f90791)))) (q (q (q (w 0x218443187670c5a 0xf264318bbb10ce 0x16941c38a670c91 0x187c42a885f177a) (w 0xf24295852f0c42 0x21445ce85710e7e 0x215c431876710ba 0x2a4a1e4c50710b2)) (q (w 0x2c1c283c36f0766 0xf243b3885d0ab6 0x217c30f88628a57 0x148c2928687178a) (w 0x1d9c1e488570a56 0x1714597452b90ba 0x14ac2938b408a5f 0x1a1a39fc3c910ae))) (q (q (w 0x149c2ad873f1752 0x14ae1e488570a56 0x2d3239fc59f0b29 0x1d9c2958a67899e) (w 0x1dfa1e4c8630792 0x14ae09b84ad1716 0x24ca3bfc97103a1 0x13c44b8c4a906f2)) (q (w 0xacc17d4b078892 0x198c54b85d4965f 0x1c9c3ba87290d02 0x2d061868644952f) (w 0x14aa5b6c62110c5 0x286a295c9fd136a 0x2bdc0f480e900be 0x14ac392855103da))))) (q (q (q (q (w 0x212c5e08137095a 0x144c43187f30c46 0x1dfa295c8550792 0x1cbc39286b1136a) (w 0x14ac0c581f90aa2 0x144c5b688550856 0x213442c83c910ce 0x14ae4318bbb0cb6)) (q (w 0x19223bfc60d0c81 0x5ba57bc5a70622 0x19342954b8b8082 0xdbc1b986868a57) (w 0xfd41fb8b18973b 0x2ae403080ac9793 0x83410a8b190052 0x16342e087890876))) (q (q (w 0x102455285a70722 0xeb43438b211792 0x2a4c1e484eb170e 0x2db442a8b9d10ba) (w 0x184a55cc52b0ece 0x2c2c590c5a90476 0x2a4c5c383ad1572 0x13ac42e8b6d10aa)) (q (w 0x14ac5ce87670792 0x270c59f8b188a57 0x19342954ab98d0e 0x2cfe5198a628a57) (w 0x175452887510bb2 0x218c2cf842b0b8a 0xf242898861078a 0x2f2e54b855096db)))) (q (q (q (w 0x1ec4100842b0b8a 0x188c324884b0626 0x144c43088630ece 0x21644338b6d0792) (w 0xd245624b6d8a56 0x62c1364bcd868e 0x1c42e8426d8fe6 0x116c1b98a1b0392)) (q (w 0x12a45c38bc108fe 0x16cc2f084f902e6 0xde43a889b51466 0x13ac2e18b130baa) (w 0x188442a8861078a 0x188c425861f10be 0x17aa5e7c42b10c6 0x164417c82f30262))) (q (q (w 0x19bc306863b170e 0x1f4c5e68bcf0ca2 0x167c275850d0a2a 0x188c425862110aa) (w 0x218c30f885f0b4e 0x27f44da8b768bd7 0x175458787510736 0x2dde21583c51626)) (q (w 0x11240fc8b1d0959 0x280439484f30aa2 0x13ca58ec7050e0e 0x2e1a583c4f7160e) (w 0x2dd437c836508da 0x2804393854d0736 0x2c744998379160e 0x10ac2f58b770b8e)))))) (q (q (q (q (q (w 0x187c31188551096 0x213c42d859f0c42 0xf1443184eb1026 0x21641e4852b10c2) (w 0x15a22f5c76716da 0x12b423480e901be 0x2ecc1bb859705de 0x18343078af7158a)) (q (w 0x192442a885f1096 0x188430f86230c82 0x218c42e85150fa6 0x14ac2b883c909d6) (w 0x1d9c5b6885910a2 0x26d458346f98bd6 0x154458e872515ef 0xc4c3d882010856))) (q (q (w 0x188431188551096 0x21841e288630c92 0x1d9c42c83c90a56 0x2d5a2f5c6f90bd6) (w 0x2e1c58c83790842 0x17143108855108a 0x2f1454986870b3e 0xf14275886310ba)) (q (w 0x1d9c1e4852b10c2 0x2eec43385eb173a 0x2ecc55c452b90c6 0x218c42e862110aa) (w 0x17ac1e4885109d6 0x218c5dd852b0ece 0x17ae22686ec8a57 0x53c0a582c501e9)))) (q (q (q (w 0x4dc3f9817b039e 0x4dc5a7414b820e 0x164417c414f820e 0xb162c782f8839f) (w 0x1a544ed839f0295 0x1433884b10cce 0x11242ed844d08a6 0x13cc1bc801f009e)) (q (w 0x1dd4205840d15be 0x1c9c34f89fd136a 0x216c2a6872f0e4a 0x21542898813109e) (w 0x218c311884b0c42 0xce4586414b8966 0x17942788667064e 0xf14409885b0bb6))) (q (q (w 0x4dc57c4339878e 0x6040c587d30fe6 0x212c19c84f502e6 0x218c31088550c46) (w 0x1c944da872f0d0a 0x144c2a687270eea 0x213429584b30792 0x52c1e288610cb6)) (q (w 0xf9426b87b10856 0x218c3108855177a 0x14ac3b3885110ba 0x4dc136414b8792) (w 0x19ec25885b90d86 0x13c22484530bc2 0x13dc2798379003e 0x27f44da8a330816))))) (q (q (q (q (w 0x213c567854d0e4a 0x212c31088551026 0x2ea136c42b0c46 0x154c03f878903da) (w 0x27f44d5825f081a 0xde43a8875b0b3a 0x10141fe8b130baa 0x1f4c5e6866f0b86)) (q (w 0x15c4136850d0a2a 0x169c215864d10c2 0x12cc1e4859f0c72 0x2ef442c814b10ce) (w 0x135c269885110ba 0x1d9c431862110aa 0x193443343398a56 0x634081439f8296))) (q (q (w 0x7dc0e381cb0fe6 0x2f34576807b03da 0x16545938379158a 0x14543e98b290f62) (w 0x21745de84b30a1a 0x9b426b84c910a2 0x2154311884b0966 0x21842b8842b0c42)) (q (w 0x219c1e48339073e 0x14ac43188590296 0x13da136c8510ece 0x18fc1624339936e) (w 0x9b41e28b84858b 0x21640a588670792 0x14ac53388631776 0x2d020a5c76710c6)))) (q (q (q (w 0x194c0a5426d8c16 0x213c21580d2873f 0x171458740d39026 0x34a1e4c42b078f) (w 0x1c92069c14b0bae 0xf242a68585167e 0xf1424780d30856 0x34e28984b310c2)) (q (w 0x144c21585c50e6d 0x219c06988550c4a 0x52c2eb8813109e 0x12cc1cf886110b2) (w 0x24cc24b84f281a7 0x153439289fd136a 0x192c06943c98856 0x27f457b40d38296))) (q (q (w 0x10ac2e285d50ea2 0x2184202c513078a 0x11bc279444d8b3e 0x15343b98b91136a) (w 0x269c54b86630b0e 0xf1421585c5080a 0x19042fc848f0a26 0x21843b3814b0bae)) (q (w 0x24ca202c867089a 0xf242498491107a 0x219c289840510aa 0x28121e4c861078a) (w 0x192c1e444058662 0xe7c42c814b01a6 0xe7e08681d081a7 0x1d221e4c19b0385))))))))) (q (q (q (q (q (q (q (q (w 0xc4c322444d9356 0x52c069876489e3 0x14ae2158b6681a7 0x156a2c7c33d0cfd) (w 0x32c1b68563167a 0xecc5ce869589d6 0x52c06980cb09ba 0x24c43b446ed8ece)) (q (w 0x217c1d686ed10ae 0x34c06584dd0b4a 0x217a376c7670296 0x269c2ca8a510b0e) (w 0x1a5443083a90b8a 0x219c5ce86530bce 0x137437686410bf2 0x1d9c069814b0196))) (q (q (w 0x285c51f469590ae 0x52c32a86948df3 0x7b410986f88d2b 0x1a5421087890ac6) (w 0xbf432085f910ce 0x32c26e86ed0c92 0x1a563b3814b01a6 0x137434a850d1755)) (q (w 0x1d9c069814b0196 0x105a069c14b0c96 0x2ef41c583d11282 0x188430f885510be) (w 0x214c431885d10a2 0xcec5a8414b81a6 0x1bb610281e68d2b 0x1fcc3e986f9812a)))) (q (q (q (w 0x1cde0b9818b0302 0x2b7417a80eb1435 0x25fc2ce84ed04aa 0x188c42f884b0716) (w 0x1784531475b8c3e 0x26d45198aab09e6 0x153c30f872510be 0x218443388630402)) (q (w 0x10841e3476790ae 0x135c3d88767078f 0x21842cf88670966 0x1d9e4318b4d0296) (w 0x187c42f83c71381 0x21744288bbd079e 0x167c25980d310a6 0x52c4308767169a))) (q (q (w 0xf1e431886710b2 0x16523b3c9c11775 0x2d345dd87698716 0x52c2b880d310a6) (w 0x52e1e3886310a2 0x19342b889410eb5 0x218c0a580d310a6 0x18fc428885d177a)) (q (w 0x1da43268570878f 0x2144431861f10be 0x34c42983c71027 0x52e4318b4d0296) (w 0x105c20f808b1461 0xbbc2ce857107ba 0x12bc23e84ed0c8a 0x212c5a4838b170e))))) (q (q (q (q (w 0x187c311885510be 0xf1e43188510c42 0x12ba276c5ff137d 0x2a6241ec38d12ba) (w 0x107a422c36f0c1a 0x2e342ce485b8116 0xe2c3b485a7095e 0x2440458a1a9283)) (q (w 0x214c27583c692bb 0x15424bfc14b01a6 0x804210807f12ae 0x1ec43f98417083e) (w 0x41c095813707b6 0x2f0422f84af1436 0x217c4258b490716 0x188430f862310aa))) (q (q (w 0x25fc42b80d310a6 0x52e0a5886310b2 0x270441e8b5b0839 0x394257497f8716) (w 0x25fe5a4838b12fe 0x269e1b78383170d 0x256a502c0610835 0x4c456e4a17876e)) (q (w 0xddc50d825708ae 0xedc1e783db005a 0x21444bf89c1083a 0x286e130838b10ba) (w 0x199a07cc0f901d9 0x52c5664aab8bf6 0xb04362414b90c6 0x2b16329814a9573)))) (q (q (q (w 0x2c0a566c3bf0835 0x1dd43348af78cae 0x219c43085c50e4e 0x1fc04a8b7095f3) (w 0x13dc24d83bf0836 0x1dcc35889b509ea 0x1cdc57b86690efa 0x195442b8657109a)) (q (w 0x1812581c0d310a6 0x2c0a3b0c6f30ec2 0x2152583c8610b8a 0x10843c48b07102a) (w 0x2b1457c854f0a9a 0x2b160a5885910ce 0x2b1257cc3f71505 0x26fa562c14b0c96))) (q (q (w 0x21524dfc42d085e 0x10844bf87891606 0x17140698853152e 0x154254bc65310c2) (w 0x17bc210894116fa 0x1e224bfcb4912fe 0x167c52884211606 0xc4c32286490bf2)) (q (w 0x21842e286291096 0x215425c87b10ca6 0x214c2598a9712fe 0x25fe433886501a6) (w 0x26d40a78b6b09e9 0x19a43be87730d62 0x20543c48af70e6e 0x189c312884b10aa)))))) (q (q (q (q (q (w 0x195c42680d310a6 0x21842e2865510ae 0x217c43384b30ca6 0x2d14302414f92fe) (w 0x20561d684168e6f 0x25fe23081310959 0x2b140a5814f10b1 0x1c3a0a5c14b0c96)) (q (w 0x187442f884b0716 0x12cc06988530c32 0x18b43ab84c30f62 0x52e0a58859158a) (w 0x12b20a7c3d1082d 0x1dbc20e475788c2 0x2a423b7c38b1382 0x15142a94a9787ee))) (q (q (w 0x286c2108ac58baa 0xe2c3b4859d0b3e 0x107c3588afe9437 0x175428181070eba) (w 0x12cc2a584a9095e 0xe2c3b48a1b0b3e 0x34c429814b10b2 0x171430f885f169a)) (q (w 0x144c42b865910c2 0x19642b888590296 0x219c289885710a2 0x152e43188590296) (w 0x1fcc0c986f90f11 0x214c29087d30a96 0x52c289885701a6 0x215c32a885910ce)))) (q (q (q (w 0x21640a588670a26 0x1be612a8b2c8a97 0x1d6a3b2c5130ec9 0x2f342b8866f07fa) (w 0x18fc31c85a70c9a 0x217c1e38813177a 0x214430b861f10ca 0x11a21e3c86310ba)) (q (w 0x3945a4475b88f2 0x2b72409c38b095e 0xf82430c0e901c2 0xf1c42a4a1b8c9a) (w 0x14340698853078f 0x215c28a87d30a96 0x165257bc8590296 0xc5c3244a17942e))) (q (q (w 0x188457b4aff8b4e 0xe145df4af790c6 0x152c3278af69607 0x25022a5c54b0c96) (w 0x1884432885509ae 0x214432c85710c2e 0x152c10087b110c6 0x52c433851310ae)) (q (w 0x2eec069885310b2 0x1d940a5454b90c6 0x152e433854b10b2 0xf1e4318621078d) (w 0x2fa3b2c18d03c5 0xfe405f486780de 0x14541e387d287f3 0x52c286854b10b2))))) (q (q (q (q (w 0x52e069885310ae 0x193c0a5864b0a95 0x195c431414b8a96 0x1aa450084f3089e) (w 0x43c56081d5109a 0x1fcc0fa88550fe6 0x105c03f8095077e 0xeac3d88857083a)) (q (w 0x2b4c544850d0a52 0x158c50785610d0e 0x34c4298b9d0356 0x52c109885110ba) (w 0x152e09681e4878f 0x175c31089a710a9 0x105c1e885708fe7 0x1e22426c36d12b6))) (q (q (w 0xe2c42643c7878e 0x52c5ce81ab1336 0x214442e80d310a6 0x52c2678a8910ca) (w 0x21362eb885110ba 0xfdc3b34857969a 0x215c2ad83c70a8e 0x214442e8b9d0356)) (q (w 0x1d9e06988530296 0x2d3242cc9b90649 0x140420b47678ece 0x6ac29286870756) (w 0x34c429814b173a 0x25063b3885110ba 0x139a533ca670295 0x139e0a58b9d06da)))) (q (q (q (w 0x105c1ec85710b29 0x139c34383b70756 0x158453388651336 0x52c5ce81ab1282) (w 0x214442e80d310a6 0x139e3b3884d0bae 0xe0c20b84fb0951 0x34c4298b9d0356)) (q (w 0x1494343885110ba 0x6ac2ad8b4d0296 0x214c428885d173a 0x1d9c273814b01a6) (w 0xeac329882089cf 0x2e740d585470ab6 0x214442e80d310a6 0x218c065836d078e))) (q (q (w 0x218c32a814b09ce 0xe0c25443c789ce 0x215c43144e788ba 0x218c3f989c28d0f) (w 0x2e740d586870ab6 0x34c429885110ba 0xf1a069c3c70296 0xf1c32780d30c96)) (q (w 0x52e307864481a7 0x270a1e3c48706ed 0x1a1e2b1856109ba 0x2a3a3b3c7090e91) (w 0x48c0f447f38862 0x214e0c084f4909b 0x215e01880e5044d 0x7b40f881e70fe9))))))) (q (q (q (q (q (q (w 0x25061c684ae90bb 0x1e2a4cdc0931095 0x1a414d4a67840a 0x25d41c5897695ef) (w 0x2c4e215886e960f 0x6d41f88475058d 0x63440c42c7836e 0x11d626884ae87e3)) (q (w 0x212c58ec0930f15 0x2cb61838880964f 0x2cf620f843307c1 0xa6a59fc33b0cd1) (w 0x11e44b04b4184d2 0x2d16545838d095e 0x2e6a1f8c18f07e1 0x19f25a6c4c3060e))) (q (q (w 0x199a5a7c183030e 0xcf619e834f0592 0x6160c281890cf5 0x2d4629c853506ed) (w 0xc141a74b5b8ab6 0x4440c4b6d8666 0x1e2a5b8c879002a 0x193443e4b77812e)) (q (w 0x2dde5bb884a96fb 0x1cfa5b8c00b16e1 0x23c14e473f8ace 0x62c19c854c970b) (w 0x2e3604e841e8673 0x1b125c8c47908c9 0x120453f4b9d81aa 0x2eae10381e694ff)))) (q (q (q (w 0x7aa5ddc0a50839 0x11e45044b1d963a 0x2efe1fa83e09413 0x20625e2c0310539) (w 0x2dc25e6c1a3033e 0x10e42b04b7190f2 0x3ec0ca81c4979f 0x71c06d81ca97a3)) (q (w 0x2f56130825897a7 0x2f5e0f4802f095d 0x1f25ecc24b052d 0x1f60e181c50516) (w 0x1f02145c17b03a5 0x275e18089d709ae 0x2a625e1cbc30c81 0x12ba590ca931642))) (q (q (w 0x7aa5edc4a910ae 0x12ba5eec12f0342 0xe345458bdf8eb6 0x2a2e071822a871b) (w 0x2f862e28b410b6d 0x2a745dfcbbf0839 0x10744af84ae97c7 0x27e609789f892bf)) (q (w 0x12b45f2c3ab0729 0x2fa622f8be78962 0xa725f5c2790529 0xf7c2854bed849e) (w 0x2fc612882f897df 0x2fce1148227053d 0x2fd61ad835d1539 0x95a5fbcaf70835))))) (q (q (q (q (w 0x95e2ca859d04c2 0x29524ebc9d710e9 0x4bc0f24a55834a 0x1ef409787ae97f3) (w 0x2ff61c5859c97f7 0x95a5ffc38706ed 0x2f7c2584c018716 0x15f43b4890a97bf)) (q (w 0x257c56e4c038af6 0x106a4afc38b14f6 0xe2c2cd4c0587a6 0xedc1d684ae980f) (w 0x2adc16983189813 0xbc5f242d38c8a 0x16725f2c4b1095a 0x12b2605c02d005e))) (q (q (w 0x12042564c0d81d6 0x4b44d14c0f88b6 0x3c09f4c118266 0x10845664c13800e) (w 0xbcc0998a8a982b 0x36c0f24c1785f2 0x5f407781b481b7 0x5f6215879281df)) (q (w 0x153a562c42b1589 0x94c14e4c198a42 0x18a446c4c1b9816 0x10ac2064c1d90e6) (w 0x4400586fe983f 0x27c0f44c219226 0x89c14b4c238242 0x914008800b0452)))) (q (q (q (w 0xa5c02f8b58984b 0x195c15d4b598536 0x546124c27865e 0x13fc23d8468984b) (w 0x2c00886f689ff 0x30a64038015100e 0xa5a615cba10725 0x8245ae4c2d84ba)) (q (w 0x30c61bc859c985f 0x5a2619c47b08c9 0x39c17d403f807e 0x30de04f81ea986b) (w 0x27c04c80930031 0x144c28a87ee9873 0x68c0cf88329877 0x27c14e4c3d911e))) (q (q (w 0x23dc26187be987f 0x310e1e2840a9883 0x72a622c18d17f1 0x311e29c856107fe) (w 0x2fe2624c46117cd 0x4d461b4bf9833e 0xde459b871c986f 0x4dc4f64b3789e6)) (q (w 0x313612782fa9897 0x1902627c45b06ed 0x2344f64c518b22 0x722629c137010e) (w 0xbc0f54c558a5a 0x148447c4c57895e 0x2f7a61dcc3b0fc2 0x2a942a34bdf8cae)))))) (q (q (q (q (q (w 0x38c6134c598abe 0xcb414f4c5b865e 0xdb41b7854698bb 0x28be61d8a2e98bf) (w 0x202a630cc5f154d 0x2c2409d4c638b8a 0x22437b4c65895a 0x10f41bb4c67811e)) (q (w 0xac5e24c698876 0x1704329856e978b 0x19141db8b388adf 0xdb42224c6b8c86) (w 0xc4c3fa44438886 0x11163ff89e10c52 0x31b614e80610501 0x30b612e8239185a))) (q (q (w 0x12a2637c04302d1 0xf1427b4c718b1a 0x2740518a8a98e7 0x31d614e82f305f2) (w 0x31de2af848718b1 0x11a45c380090729 0x9941db85aa98f3 0x144c4004c7b8c7e)) (q (w 0xedc1d5894c98fb 0x31fe2d38596929b 0xe4e1c9800908c9 0x320621c80970835) (w 0x320e29e83490cdd 0x16aa642c03517b5 0x30d42a54c878766 0xecc1e34c35825a)))) (q (q (q (w 0xf1e2b18aa50abe 0x17b4644c0eb0579 0xdcc22045ed85a2 0xf144944c8b86de) (w 0x323e16882f2991b 0x1bda648c9ed1345 0xeb458a4c938262 0x18414b4c958952)) (q (w 0xbcc07182bc80c3 0x17443374c9785f2 0x1222e8c3730a66 0x2745fb4c99876a) (w 0x186030829c9937 0x327630b86531019 0x2fca64fc2610539 0xf8449c4ca1825e))) (q (q (w 0x7bc1cf4ca386da 0x329604c8a1e873f 0x1e12653c3af0091 0x2a242b1497992f2) (w 0x32ae2668a7e9953 0x32b608d81211031 0x215a2b8c3610ae1 0x128c504485786be)) (q (w 0x13fe07484fe9413 0x257259cc57d1671 0x4dc608495d812e 0x2be61ae8af89823) (w 0x32b254bc35f152d 0xd0c5e84cad8246 0x1dae00a876a97a3 0x3132617c121185d))))) (q (q (q (q (w 0xec45d84c4d8272 0x32be2698bb29763 0x25aa56cc1ef15b1 0xd5c386496b801a) (w 0x21161ba88448e1b 0x1d825dbc009176d 0x15f41e347618af2 0x31ae5168c6a878f)) (q (w 0xe5a641c2411905 0x345a2439786da 0x1dae122876a968b 0x2f7a4d3c4d3134d) (w 0xcec5b44bdf8cba 0x2d361008b4c96d3 0x2125f1c0a517c5 0x2dba042c6770d22))) (q (q (w 0x93c5b146778056 0x2dbe01881e88d23 0x2f5601a859117a9 0xa02658c9ab0a9d) (w 0x32ce14b80610512 0x2f9a65ac3c51071 0xe542574cb78892 0x32ee3ba8a3a9973)) (q (w 0x6342a54cbd8e4e 0x33061288c6a997f 0x330e09682b705f5 0x2f8e5f18ca3140d) (w 0x15c2662c0690ce5 0x2e842d54cc78b7a 0x2eb42a54cc98b2e 0x63c0f34ccb825a)))) (q (q (q (w 0x333e09181e4999b 0x89a5c9cb930b45 0x2fca668cc17049e 0x25ea669c12d0266) (w 0x27437b497b8126 0x28c5294cd58146 0x336654582f299af 0x336e32182d105e9)) (q (w 0xabc3058cc105e5 0x337600a8bf29983 0x2c00880150e45 0x30ac2ce4cdf922e) (w 0x2eb60968bac9857 0x338600383dd0ce5 0x33446698bad13e9 0x27ca671cbf5014a))) (q (q (w 0x339600689a31822 0x2a2673c62111b5 0x33a614e80610056 0x2f2675c3bb0095) (w 0x4ac17a4ced812e 0x33c629c8a8899df 0x3322679c51b0fcd 0x11f43094cf584a2)) (q (w 0x1fb428d88f68c27 0x33e62fd888099ef 0x205267dc4871641 0x21f240ac5a90766) (w 0x2c2267ec5c50cb6 0x32f457d4cff88ba 0x3406085867c997b 0x202a681c33f1475)))))))) (q (q (q (q (q (q (q (w 0x2cec3224d058cb6 0x34260ca832e9a0f 0xc72685c03305f1 0x195c3fb4d0d8286) (w 0x27cc1d58a829a1f 0x324a688c4ad0962 0xac17c4c93989a 0xec43244d13805a)) (q (w 0x9440304d158766 0x346609882f49a2f 0x202a68dc25105e5 0x347e4068d1d8ca6) (w 0x1e02690c13717e1 0x21c3c04d2398d2 0xbf40f68a409a4b 0x4d45fd4a418bf2))) (q (q (w 0x543d74bfb891e 0x1f0c00587c30022 0x5400582289a4f 0x4400588269a53) (w 0xbca695c8cd002a 0x5e43f04d2d855a 0x34c60e9896f1a5f 0x34ce46483c511d5)) (q (w 0x2b02697c18b1a5d 0x9a414b4d35878a 0x345488b089a6f 0x34e6313891e9523) (w 0x4400a800b1065 0x5400580189a77 0x346424d3d8022 0xa0414d4c85800e)))) (q (q (q (w 0x6040c587ce9a7f 0x350e0bd87d69a83 0x1ed43fb810f1115 0x34ee47e8d3a9a8b) (w 0x4400a800b0df9 0x546104d479216 0xeb41db89309843 0xea41d889309a93)) (q (w 0x35360bc839e9a97 0x26026a7c3330cfd 0x7d41a744838906 0x15413749818602) (w 0x23926a8c3210646 0x19226a9c6230c52 0xf1e2708645078e 0x2d40244d558416))) (q (q (w 0x15f43204049876a 0x19ac63b40b58b02 0x194c43f4c778abe 0x18460b4d5790fa) (w 0x264e1058992982f 0x71a42cc85909ed 0x1fc49c4d598a1a 0xf1434188c512de)) (q (w 0xc9442c86d7077e 0x357660881e49ab7 0x1bd26afc51d0de5 0x2bd26b0c51f0a3a) (w 0x147c6af4af5897e 0x358e2eb8c969abf 0x10bc2ea83a30aa5 0x359e1df8b429acb))))) (q (q (q (q (w 0x28d26b4c0970f29 0x24c0f340918122 0x35ae04e829a946b 0x302c6154d6d84fa) (w 0x19f437d83809adf 0x35ce051829c9ae3 0x215a6bac18f1545 0x18dc6584d7787b6)) (q (w 0x32c63338a3f0ef6 0x32c431986311735 0x2e6e0c386708c67 0xede32283b70b51) (w 0x190c32284dd0b51 0x35e627086449963 0x2d0a63fc24b18fd 0x158a6bdc34f1286))) (q (q (w 0x1b046a84d7d8872 0x354629a8c688d83 0x2b4c6bfc5630abe 0x1e543ef8d81941e) (w 0x7d40f887bd1b07 0x32ec3704d8583da 0x32ee0fc8513069e 0x158c3ca8d510fbd)) (q (w 0x7b40f884e10abe 0x237c4c0834f0f7a 0x36144a24d51914a 0x24ec369832305ce) (w 0x32ec46d8d510dbe 0x21c445288df12ea 0x236a65dc18b066e 0x7b40fc81f11b06)))) (q (q (q (w 0x25126a8c8a511be 0x354417282e108e6 0x62c65d83010f7a 0x195432988d911c6) (w 0x11ce3ff833710e2 0x32ee0fa8d510f79 0x222c43884731aa5 0x5cc5d58aa888e7)) (q (w 0x360e0b989f49aa3 0x5cc5548203133d 0xefc2108a84933f 0x1c7c4d58adf0aa2) (w 0x144c4cf83230dae 0x2f144d1499f91b2 0x36160498794950b 0x268a52bc5f914ad))) (q (q (w 0x26ac57d4d8780ca 0x1d926c4c34f0dce 0x28ec36047658236 0xb8434287750d12) (w 0x237457d872f0e4e 0xbfc28983371052 0xa6c5e28d868d13 0x36140f481e701c2)) (q (w 0x23826c3c1ed0d83 0x28ea6c5c8710c4e 0x16bc27b4d8d8a26 0x138409f4d8f8cd2) (w 0x7a40f3855f01c2 0x143428d87df040e 0x9a414f82531b1e 0x363446d8d51064a)))))) (q (q (q (q (q (w 0x26d43ba8d8512ea 0xd3c36f86e10da6 0x267a6c6c8d9066e 0x236c34488c505c2) (w 0x273418087bd1aaa 0x21c44528d8d05fa 0x238c32a88d9066e 0x222c6c38d8b0ca6)) (q (w 0x11ce4388d5308e6 0x74c192807f1681 0x267e03f829c8d13 0x1a221cbc431072d) (w 0x238a4e6c6b10d0a 0x31a42b14b418ca6 0x361e08a86709aab 0xd3a6c6c0830ce1))) (q (q (w 0x10c45694d9185ca 0x2d0651d8b409b27 0x36560c58513174d 0x1a226cbc65511b1) (w 0x23a2344c93b0da6 0x156a239c4730c96 0x14544294d998356 0x11cc6a988709b37)) (q (w 0x158426d8c6888e7 0xb8419144db8abe 0x60c5cd4d9d869e 0x361e0888d869737) (w 0x14e40d58a8f0ac5 0x14e45474d9f8a6a 0x21526d0c5610ac6 0x183c081447388e6)))) (q (q (q (w 0xffc1fe8bd30cde 0x2a3c27084d9188e 0x14ec1038da10abe 0x237c19883350fbe) (w 0x270c2af43fd914a 0x18cc2898d96988f 0x222c19b88db03f2 0x36144264da391ce)) (q (w 0x2d3431987bd03da 0x236c32a88d90a26 0x11cc473888b066e 0x268a6c2cda30ffe) (w 0x368e0f08aeb011a 0x36164748d8510a9 0x3696472861711cd 0x80c4ce4d859b0a))) (q (q (w 0x148446c87df0326 0x363c192499d8a26 0x1b4c4da87751b4f 0x2cc26d4c6df0dc2) (w 0x363c5a185511ab6 0x1c84397877d04a2 0xd3c17e89cd18ea 0x2364289818b1b52)) (q (w 0x2294329865511c6 0x7e444588e9066e 0x2d0a598c47311b6 0x27344718721078a) (w 0x356e445818b0ca6 0x222c47483370a26 0x2cc446288db03f2 0xc444154b319b2e))))) (q (q (q (q (w 0x1c5c2624d97861a 0x2cc43ff4dab86ca 0x28242fb4b3190aa 0x34455c4dad85e2) (w 0x2d02068c3250642 0x20aa5a0c6e10eea 0x30e4124829b04e6 0x330458d8c1719a2)) (q (w 0x22945a0834f05fa 0x2364289888b066e 0x11cc6c28b310caa 0x2d0642a88e911b6) (w 0x31aa660c18f19a1 0x1b4c12a87731676 0x5cc0c783231346 0xbd417c8da30542))) (q (q (w 0xc4c091899d1636 0x8043ef87bd0f2a 0x2cc45a081ed03fe 0x23a419b88db05be) (w 0x26762398d851116 0xa5c128861f11c1 0x23946c28d9704ea 0x2cc62398855133a)) (q (w 0x2cee03f82691419 0x325c0308d2d1509 0x28a4470825117e2 0x11cc42a899d1662) (w 0x2cc651488e0950b 0x14743328d6509d9 0x1dd434089ab0a3e 0x1b8437286e715fa)))) (q (q (q (w 0xbf4189834f0f7a 0xcdc41488dd1146 0x13b647284731116 0xbcc0308bc51515) (w 0x2cc45a0c25117e2 0x236c45284ed1b2f 0x267423988551b0a 0x23a454288e30b8a)) (q (w 0x1d9466081e089db 0xc4c42a81230126 0x1ffc3ef87bd0f2a 0x7b40fc81ff0402) (w 0x11cc4528d8509da 0x2cec19244ed91b6 0x268a3b2c18b12de 0x192c2b847bd823a))) (q (q (w 0x11cc61682511992 0x23843258a2891b7 0x302c6b48c2a933b 0x94414e864b0ae2) (w 0xeda4cec473133a 0x26721dbcb290c1e 0x13b627688550c9a 0x19224cec2651649)) (q (w 0x138e18985a509c6 0xcdc1a782fd1681 0x185c32988e4950b 0x2d7c2ea4b2591ce) (w 0x1f7c31787ff040e 0x143428d86650eca 0x195451d85c511b2 0x2c94471861711ca))))))) (q (q (q (q (q (q (w 0x24ec36987750d02 0x2a1436f86e10dca 0xcdc27688a512da 0x11cc473888b11d2) (w 0x288c4d148e790aa 0x1ffc1038cbf176e 0x236434a87650fbe 0x1b4c4da87750cb2)) (q (w 0x2a1436f86e11276 0x239451488e104a2 0xcdc27688a50ca6 0x1d96239888b11d2) (w 0x2152592c2131b41 0x1a2436f47658eca 0x2ca6445818b066e 0x199412485f91961))) (q (q (w 0x2d7e45285c518ea 0xc8c5cec2c11739 0x20c0678aae98eb 0x1a0c4b789450102) (w 0x13e428b8c750dae 0x2d7c46283c51ab6 0x1a244e687730e42 0x2ca41a78a8505fa)) (q (w 0x20a446e88a30316 0xcdc27682df114a 0x238c473888b11d2 0x1a262eb84730eca) (w 0x354410380991ab9 0x11cc44581731552 0x2a3c21d87949053 0x1f7c1038da10abe)))) (q (q (q (w 0x237c6d4850d0a36 0x36b2462c337114a 0x20ac4ea81eb0c16 0x26414d827300ca) (w 0x2c6c60b8cd10492 0xd3c54282fd0ae6 0x1a243ff8829118a 0xcdc27688a50cbe)) (q (w 0x11cc473888b11d2 0x215446c876511c6 0x1e542108b248d13 0x263c2cf85c50baa) (w 0x1b94340861f11c2 0x23a427688a511be 0x15c447288e311ce 0x1d9423986890caa))) (q (q (w 0x23765428b30918b 0x22940bc87df118a 0x215432a888b11d2 0x2382462c4730d12) (w 0x187c0e983251676 0x11cc445893b0da6 0x239c36f88dc91cf 0x23a419b88a5118a)) (q (w 0x215432a88e51116 0x30aa462c4730d12 0x23841288bb712d2 0x15c447284730c3e) (w 0x295c32147658eca 0x1d943ff48dd8b3e 0x1a2442a8655118a 0x2d023b2c64d0d13))))) (q (q (q (q (w 0x22943b2896d11b6 0x231642a868908e6 0x283246dc99f12dd 0xc946158269014a) (w 0x1ffc1fe8829176e 0x187c470825111b6 0x11cc32588e50ae2 0x193444586d31276)) (q (w 0x13b434488c511b2 0xff6344864f10aa 0x22941a782fd1b2d 0x18ec337482988e6) (w 0x9444c78b411966 0x1f7c29d8a2911c2 0x22944148331066a 0x192c2b8888b09da))) (q (q (w 0xff436f87650d12 0xff642a8473118a 0x325a276c275052d 0x289c63446898492) (w 0x20a6547855e8ecb 0x215226dc21509b5 0x7b465d87ff0d82 0x24aa1fec3fd0d83)) (q (w 0x23da42ac61b0c42 0x34a462c92f0a26 0x144c3cb48db8536 0x153c24d895491cf) (w 0x1254565495595ca 0x199a4aac9550922 0xb4432249698a26 0x18a4312887a939b)))) (q (q (q (w 0x296c59687b2944f 0x2a16124829c94af 0x2aa612280111a51 0x2abe30783150c89) (w 0x1a620b6c10502d9 0x3082565c1190cea 0xc0c3c54b1b9226 0x89c17943038f4a)) (q (w 0x2bec2a28af2964b 0x2ca61e28ade8a8b 0x2042473c8e70f4d 0x1ac41454b2d98fa) (w 0x25560c589549663 0x2cee46381810fb9 0x325a35ac2c10d69 0xf143d0424d849a))) (q (q (w 0x1f5430e87ec96bf 0xd841ad8594982f 0x31d603a81c69843 0x70a63ec18b10d1) (w 0x18343224c9780ee 0x31d61a48c749963 0x32ee07e83470389 0x234a592c22b1649)) (q (w 0xc3c5c54cc18c2e 0x1a6634c81189717 0x24ec36a86df1b39 0x1bc05d4d298d52) (w 0x356e1e287e89aa3 0x36926aec1ff0f05 0x17ac27a485590aa 0x12240b445eb89ee)))))) (q (q (q (q (q (w 0x5c37e4d698902 0x2340f04d858026 0x17144684d978242 0x368e49b81c29b3b) (w 0x362a4e7c9cf11d1 0x543884a27944e 0x247a6c5c0110016 0x238651488e10c42)) (q (w 0x369640786191011 0x23ca575c18f15d5 0x198a6d4c9290a26 0x188c37f46639366) (w 0x2dc40058011002a 0x36b631187f49367 0x187c43d4daf901a 0x34e443f4db18c46))) (q (q (w 0x2cc43904d399b62 0x14544d7828a9663 0x23dc30e88729b67 0x22744b788109b6b) (w 0x220c30e892e9b6f 0x2cc659888409b73 0x2b5a6ddc61f1239 0x187444d4dbd83e6)) (q (w 0x8043d54dbf90d2 0x189c3e24dc183f2 0x2c4174dc38f66 0x1ea26e2c0150022) (w 0x1f3a6e3c1f703e6 0x371e6e387ab03fa 0x226a6e2c8ef1b89 0xc340a54dc98986)))) (q (q (q (w 0x34f63ce8d3c8297 0x20aa6e4cdc90f69 0x1894478482b8c36 0x18944914dcb91b2) (w 0x186c46c48e991d2 0x186c3ef48d991ee 0x186c3d24dcd8fda 0x235c6ce86689b9f)) (q (w 0x12c401a8be69b3b 0x36dc47c4dd185f2 0x374e50b84ae9b6f 0x375644a86191135) (w 0x12c56883b9095d 0x4c409c822c9baf 0x185c30c891e9bb3 0x1e7c30c87a49bb7))) (q (q (w 0x377e30f892a9bbb 0x37863d186170f49 0x374e1c58c031ba5 0x270242dc3dd10b5) (w 0x321c5a48bb31aee 0x300c3b48a1712b6 0x35de66485830716 0x9326e9c5831ba5)) (q (w 0x377c490424d8476 0x15f42ca4ddf9bb6 0x330666088d49bc7 0x3796467861f11a5) (w 0x13a26f3c38b095d 0x13a625684b10756 0x29ec4b0c35d12c1 0x12944c44de98716))))) (q (q (q (q (w 0x258420f49898066 0x1f5c0bd888c92c3 0x47608e8abe9bd7 0x2afe56b89450fc1) (w 0x1ffa6c5c7e51b15 0x18644854ded8c42 0x247431288e29bdf 0x1f9c31287de9be3)) (q (w 0x1ed425c888a8fbf 0x21c0d281e69117 0x37d60998b5c9be7 0x314e629813703d1) (w 0x249a6fbc09b12bd 0xed40254df98c32 0x7aa6fdc0b9017e 0x99c6754dfd8136))) (q (q (w 0x126012804899d7 0x2fea66ac0a519a9 0x4c6724bfb824a 0x35d61028d7499cb) (w 0x324a66dc30d19b5 0xda41cb4c93826e 0x141e1b88506872f 0x172a2bac5751725)) (q (w 0x83c6c045778aee 0x29361118a4c8b97 0x141a5c9c01719c9 0x7cc6d945078762) (w 0x4cc096822899cb 0xa261448aa89b03 0x337a3cacdcf0f29 0x32246e8482b9056)))) (q (q (q (w 0x344c4f64c8985ea 0x7940f4805f1996 0x17144804cdf826e 0x373e0878ad69b67) (w 0x37463ff86211019 0x1fba6ffcd751065 0x146c3eb4e018302 0x7bc3f74e03911a)) (q (w 0x28645a04e059022 0x2746704e0784a2 0x382630c892299c3 0x1f8a702ce050f99) (w 0xde45aa4e0b83de 0x383613a829a96ab 0x35da344c23b0d11 0x1da45fe8dd304c2))) (q (q (w 0x1f240f787ea84c3 0x31a45448a9e9aef 0x2ffa54fc43b13e6 0x374e4f984af154a) (w 0xa5a707c199065d 0x26dc6394c6d98da 0x604708c51515f6 0x350469788009c27)) (q (w 0x202456b87e69c2b 0x38661598d189c2f 0x346270dc95d0839 0x4c44f54e1d856e) (w 0xa6c1438dfa93d7 0x388610087b49c3f 0x377a2a5c2050a95 0x19544784e238cae)))))))))) (q (q (q (q (w 0xcdc5a68e258a26 0x375430c89230f8a 0x32425a6ce231bbe 0x24c5734e278256) (w 0x144c5ca896895cf 0xbec0758b62972b 0x186471286329c53 0x2b9a712cdd5066e)) (q (w 0x18643cf88090246 0x38947044e2b83f2 0x388c6ef80d31c56 0x10ac6214b4d969a) (w 0x38ae5fa8bf29c4b 0x1ef2716c0930439 0xd1c00a47bd8256 0x10c29e8c75038a))) (q (q (w 0x27b2717c0f70082 0x13a2608c1a11822 0x91c08c846d0286 0x19f400287130d36) (w 0x25144b7801d019e 0x2b9439784490d62 0x11b60c585490a9e 0x13a637a8b6d0cfd)) (q (w 0x2b965a6864b1bb5 0x3c0098b5901a5 0x4c5ac4b4d80ca 0x2cba6edc065001e) (w 0x389c3d74e318262 0x8cc11b8d0c9c4f 0x1f3a686ce27164a 0x1ff2713c1ff03f2)))) (q (q (w 0x7e44044e3383f2 0x38de0fc86f69c6b 0x219271cc0430175 0x1ac44a34e3b95ca) (w 0x11b42a781070e5e 0x23dc44d88bd1086 0xf4c580446d901e 0xe0c27a8377136a)) (w 0x12b4257844908b2 0x1603 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,80274013634694),(17,127242025229758921382625287),(20,109412682498185),(31,65289410570967669760229511),(36,114910240563337),(48,11745411211),(62,544755278406032920444406988938),(66,23576488605835282509545478),(72,1040445877024596103),(90,16711983320),(101,133605763907758),(104,777460802746696892727100358698),(105,174),(107,127242468005662085500534803),(109,720663361621237907),(119,703177750965524787600633831443),(124,64383048328715367900954771),(142,828762948898070675),(165,1139547609419407541),(167,1058460275534569670),(182,4381525416582647045594305558364296),(190,113259362132049),(194,122407096840658888262115334),(206,707150362641645626),(212,981886983952629915),(213,8412728724089973891266),(231,8597223179276330131606),(271,161631833481222),(274,194621209362531),(275,873790146729820294),(276,873792345753075846),(277,873796743799586950),(278,124804368777350),(280,220458792681506),(281,873791246241448070),(282,873793445264703622),(283,873797843311214726),(290,107214464712872),(291,12470512451469814947858),(294,8929264565456276480169),(299,8523413684433464967302),(300,1035927981128999046),(301,1035927981531652230),(303,109962371203209),(304,9150675058678522634447),(310,1121529912375042229),(311,163834346430474),(319,1053944579064430763),(320,1053944578930204810),(321,1053944579064422538),(324,1067478468093370536),(325,10551947455322220896270),(341,11289920813158069854226),(348,837769598330101906),(349,1089971177462849682),(350,1089973376486105234),(354,75264229494205337832972438),(355,25942769225122153660684405521167855158816384720922),(358,128150416794022560659816468),(361,9187577545776375971992),(364,544757696257681158551681302668),(385,136351656837177),(412,240188176272918691969226989599),(414,14020966716625668972576),(434,14499591248083033849922),(448,12027736550504451858438),(454,73148055835488931839885447),(457,65894353330339971014918343),(458,1035941177416278150),(459,8486515704233438339277),(463,10551785325185745502233),(467,125732122559049518329413640),(475,76473745605103084304244904),(483,9187491965288492302489),(484,66499000473371151367766155),(485,12175328513094859710474),(486,827043686533867342118183862342),(495,1053955576194228362),(496,1053962173263995018),(497,1053962173398212746),(502,1504253408134668358),(504,6715331001493094449206),(508,7674768884197953249422),(510,14362820694),(514,238056951447584),(545,123159329751184),(546,963872035687309342),(550,2974049),(554,118211795427475),(561,1089990970954121427),(562,981902380739747986),(563,1089988771796639890),(564,1089990970819895442),(565,1089990970954113170),(566,185595547259120667671809864640910470168296757668347914),(569,117660227911766),(570,1013428126947156118),(577,1135043461982658745),(621,8412728728487013326993),(625,1121523314298642585),(627,8966104026902922125513),(628,53171148280353898930339657901171539993),(630,129204361732262),(632,1121530462130856089),(639,133055739748507),(643,1135044011537080521),(661,13577366647034503503951),(662,8412710713539151020189),(663,1657452764366463056),(670,9335079443521531822237),(671,2744641),(673,1135030266232520860),(674,3984965147614998290464),(677,6752224489640446550161),(692,9334975834338937225364),(694,1508723469435748366),(695,1062978720112394410),(696,16242262243),(697,15705358563),(698,4427691511731091570722),(699,37480722275694266527842370),(703,138554371817644),(711,1842040973782655010),(721,1621361843598311496),(724,128108541313192),(725,136355079848104),(741,8412728714190879137937),(743,837771247731761298),(744,76473561155699287719903404),(745,138554371571884),(757,57491443542417847953778846112267059206),(758,134704335896755),(770,13724918087124272185396),(771,23879015370781403396653070),(777,1135041812513841332),(778,1135043461982617780),(789,15053083658781287170102),(793,4612231007314788188192),(817,1562817797959811164),(824,14351864145614343323654),(825,8486466158039661658246),(826,14499438098204019736582),(827,118211594018951),(828,213311967100962),(829,14942159955973048975366),(830,15089733908562725388294),(831,224856839192610),(832,3481969),(833,3514655),(834,3547451),(835,76473745596118426715701408),(836,8929061902373466005673),(837,3350793),(838,3318029),(839,3350797),(840,73146875099735434166681735),(841,14462787848422581518390),(842,940939013525403965817992208413),(843,3350805),(844,118477903405421912725274630),(846,3449113),(847,3547417),(849,3416349),(850,3547421),(851,3121439),(855,1121530462063755417),(856,3547423),(857,14905509706191610757174),(858,36271464193988486148407320),(859,3187043),(860,3187015),(861,222108060123170),(862,788223404419539083),(864,14362001441),(866,4206308038458818846738),(867,3219763),(869,282276323961615250046836957202),(870,3219811),(871,3383607),(873,3383611),(874,3416379),(876,8043483046404751335483),(877,3350845),(878,80273610948675),(884,3547457),(885,3219787),(886,716158662750642318),(887,3318099),(888,1058448728514674830),(889,14942313105852063088706),(890,15052993570294320398402),(891,711649014735487006),(892,1040455772629557383),(894,1035908187906162790),(895,1089951383434608754),(897,3023183),(899,3481935),(900,3514703),(902,282280555275775397087943393298),(903,972895730301067417),(904,702641815480746012),(906,3449175),(908,136903694131257),(909,2842911),(911,3514715),(913,1116972981198831736),(917,1657384043413250121),(918,87971600752655),(920,1053922586415644778),(921,557139818393957665187208216715),(923,36272091640017462015459362),(924,3383655),(927,127006881423459),(929,1860046026913169450),(930,3416427),(931,2974043),(934,113811198918815),(935,64685206127272410331078795),(939,1094493471136465043),(940,1292586425275514912),(941,1089990971155439762),(944,297140974714950986839901093940),(946,564568667961421533672442667153),(947,2974031),(948,1044962122311327951),(949,1026919683100868776),(950,2842959),(951,70730683825120790760251596),(952,1040449725516660871),(954,3416445),(955,11585118278274758623261),(959,1139547610493419733),(963,534854176828936409132123234440),(968,837771247530205330),(970,16644751504),(983,684627416971264024),(990,6752197464743073595478),(1000,12765709898993713274909),(1007,126458199769116),(1016,1441184320109936669),(1017,75264044999737504878420162),(1033,1040450275608486035),(1034,1049465170907709608),(1036,819735405792378934),(1038,837749804301860922),(1040,8634058125577939419334),(1041,1562817797355700284),(1043,927821796849270862),(1044,75264044999739153810210976),(1045,1117010367413059752),(1047,981864992377716826),(1049,1008886590141939808),(1050,64080595611984007657504902),(1052,4612172457219889520669),(1054,972895730972352647),(1056,104576695564619044209549341),(1058,1139547610359202005),(1060,1135006073687965820),(1062,824246703410585742),(1065,12765561280206010277917),(1066,16644980950),(1067,116009685147786),(1068,27808651491857247890653210),(1069,1058459725174284427),(1070,6715308475241841565725),(1072,1040449725315375251),(1075,7674566196924947480715),(1093,7896044216647773003834),(1111,4612167953620262150173),(1122,9298276025712023183453),(1132,136354073329754),(1133,1392782),(1134,114857140170669537048207420),(1136,16242229462),(1139,1135026962529263709),(1140,138553901891708),(1176,1094495120471548102),(1177,1504255607157899334),(1178,126457729900646),(1179,1026942225639678146),(1180,113813011112078),(1181,3383583),(1182,2629919),(1183,1445673074652561430),(1184,972895730904776839),(1185,2842945),(1186,10551947470165694996502),(1187,708176663915671796788658708502),(1188,932357836364963985),(1189,8264979067335235330075),(1190,1094503917571219657),(1191,8412692696941886718105),(1192,1585320401054597151),(1193,8486484160886587252763),(1194,29319845736439718850330655),(1195,1589788262728384526),(1196,100615380738099),(1197,9150625517433353994438),(1198,113809252556943),(1199,8523422700980246069390),(1200,8412692695292820635790),(1201,96218408665131),(1202,8412670175645416308881),(1203,101167352135703),(1204,14020088509750865256508),(1205,8412683683694915035271),(1206,16644882646),(1207,10551947470165694996494),(1208,100953275899650753730043978),(1209,16644489303),(1210,16644751542),(1211,16644882614),(1212,123155906691105),(1213,1013406134097330321),(1214,968374535870169230),(1215,1094493471136735379),(1216,1441184869798633497),(1217,1103514963975757970),(1218,118211527385238),(1219,10551974489564368805902),(1220,119310837670039),(1221,2629947),(1222,37782510797050629058805791),(1223,1044962122311065775),(1224,1121523864993988761),(1225,1013424278857834649),(1226,1589839395187032124),(1227,1013428124329910414),(1228,968361891486449817),(1229,819742553087795254),(1230,1040455771153162409),(1231,11745411087),(1232,932341340871843994),(1233,963850593868234838),(1234,9297875165764312416380),(1235,9187568539678377894089),(1236,64987179116067311202762888),(1237,3514721),(1238,2892097),(1239,1292586425543950368),(1240,3121473),(1241,8929251052458102587560),(1242,3383643),(1243,2892123),(1244,2842939),(1245,1292566082363932698),(1246,1134987379708313724),(1247,30226724537062932370325538),(1248,1040449725382910154),(1249,9335079445721964413122),(1250,127005875364010),(1251,138555109851260),(1252,136353267761230),(1253,117659959279646),(1254,1121515066820567219),(1255,138552827887740),(1256,1040432131183337622),(1257,186373932220450),(1258,9187573042176412975271),(1259,8265118744350733107257),(1260,136354475982944),(1261,14315123807345938333762),(1262,136353804664890),(1263,136350045757470),(1264,136353804435486),(1265,123709622239385),(1266,136351656951838),(1267,788217906391629963),(1268,720663361889706131),(1269,986407080079843475),(1270,7932924192900087103622),(1271,129205167055014),(1272,788217356300238987),(1273,14430003350),(1274,932341340804694166),(1275,136354475720800),(1276,986406526632845459),(1277,127005875363982),(1278,3383631),(1279,2892111),(1280,3416411),(1281,1139547611231748312),(1282,936862535503929483),(1283,1035945575462789254),(1284,119861331779735),(1285,1044962120432017583),(1286,1040432130981970062),(1287,123708816728209),(1288,138548934582331),(1289,1035930179346415677),(1290,1089973374874959933),(1291,9150625517433354133702),(1292,15503745190),(1293,1139530566184034442),(1294,121508115734677),(1295,102816082411659),(1296,113812004266123),(1297,1058442130840871051),(1298,972895731307430035),(1299,15436791990),(1300,16242098279),(1301,8486340030308973068315),(1302,16711983288),(1303,1135030266030686301),(1304,123159598211216),(1305,3383659),(1306,788217906391629969),(1307,968361341596418201),(1308,932341340737495070),(1309,1711436585058926652),(1310,118761685803158),(1311,4612208486565724749856),(1312,9039737850567819231261),(1313,720663362091008147),(1314,65289669010057027776749704),(1315,123709354016928),(1316,102816082665614),(1317,2213875032012842336282),(1318,30225580726326077035724806),(1319,30225580694789332557447174),(1320,4612208495364770857040),(1321,936862532081139847),(1322,8265127720761850642528),(1323,136351656902713),(1324,1855551773134782524),(1325,136349642858551),(1326,1445688469694529562),(1327,2213875032012305465370),(1328,1711436585663029340),(1329,1630371791766306890),(1330,3121467),(1331,819743653539061814),(1332,1711436585662906397),(1333,1711498158918238268),(1334,1008902534469902432),(1335,3481963),(1336,103915594293390),(1337,68917073721256414755258518),(1338,13892837519),(1339,96218408804491),(1340,1013428127551529110),(1341,1040449725315760270),(1342,68916704772862492213305538),(1343,68917073748282960992862402),(1344,118211594215559),(1345,8412710712439907877058),(1346,100617059377294),(1347,96217670467723),(1348,8412728726839155589314),(1349,873796744135131270),(1350,1013430876397363357),(1351,9187505493132019597506),(1352,68916926151810173283926151),(1353,76171514204269013838266580),(1354,8412728729038447247554),(1355,1026942225236975816),(1356,9187577553475574890696),(1357,4612208486017445355549),(1358,932356186829086879),(1359,68917073721255861844885649),(1360,9298280542513307254996),(1361,720663361889640587),(1362,123709555318944),(1363,123709823721632),(1364,1026919682631098536),(1365,14020088512500852293692),(1366,1013397337668722827),(1367,1139547609419391129),(1368,37782879880570134554337340),(1369,1013405584341549195),(1370,1058466322915647686),(1371,136905573990569),(1372,4206308040108220506130),(1373,11409686670),(1374,10551929440923711389721),(1375,86446239585456102966550550),(1376,27808651491856696322809878),(1377,127007620407462),(1378,3984965147614729855008),(1379,1121520016703504534),(1380,1441220603993653277),(1381,1744450650320982378149293051691014),(1382,114363101986891),(1383,3579082729849184927758),(1384,109413823348873),(1385,8412728726838417309849),(1386,104576031414278396255133725),(1387,10551803340134145040406),(1388,10551947485558790660121),(1389,62871522074282909435568268),(1390,1040449725517127830),(1391,12765709902292852490266),(1392,114363102093451),(1393,1562802403186245664),(1394,1117019163706990689),(1395,788217356233130129),(1396,986376289995956366),(1397,5866771764703841624203),(1398,29319698112943136233275424),(1399,118761684885527),(1400,29319698112917294823981078),(1401,1657384043480358991),(1402,12987052816778052313120),(1403,111612175433867),(1404,1026942225639629000),(1405,1585320401323024416),(1406,37782916796576828322414617),(1407,1121523315305160857),(1408,181855016517266741512382910843271767105364459308449818),(1409,1121523315976560841),(1410,113811131588747),(1411,136353335009462),(1412,118761685926023),(1413,75264635318071910108684488),(1414,3911160132179350274058),(1415,3984965147614998364240),(1416,184175446261840),(1417,927841585306673206),(1418,69521204589670402503540930),(1419,544757697290793403921059741836),(1420,1121520017039089872),(1421,1089970077414260850),(1422,6715403060186577027126),(1423,1562802403186180128),(1424,623997044361362754163825082568),(1425,950360688727310483),(1426,7158165463545855164550),(1427,100066229608502),(1428,104576695564622343550132250),(1429,70126220951343373106135234),(1430,9298140884736309698590),(1431,842273746773524627),(1432,309517351944682983435171766286),(1433,1855536378965262368),(1434,1040449725516931207),(1435,60147454136610015368790030),(1436,128108541313191),(1437,8043708243427744768027),(1438,579421832554398342737652990090),(1439,14020088505352482938909),(1440,1040438178900009135),(1441,12765561280205473407007),(1442,8412683685340961161351),(1443,616563661100750440629039333570),(1444,1040450275608510671),(1445,1418702609883824188),(1446,1269899),(1447,123615100291544634567647238),(1448,8412728729037172129949),(1449,2213861508018545573910),(1450,118761684787223),(1451,3984965138268276998214),(1452,873794546387083410),(1453,68917073725758914401157277),(1454,720663361621205127),(1455,1053921483749449803),(1456,7707625170971151912696707281289250),(1457,8929061901822569136274),(1458,1878069771875745852),(1459,1657393389530579024),(1460,4612203982417885093917),(1461,118761685434451),(1462,1441184319908610073),(1463,752189109372567687),(1464,819754099772031030),(1465,1630361895557636173),(1466,827042477460455760500823244872),(1467,113811668459574),(1468,1932097572630626384),(1469,972895731106177177),(1470,139100435595318),(1471,1441205211099496473),(1472,118761684885575),(1473,104580053358429769665429575),(1474,96218408689799),(1475,8929206035155875692742),(1476,1558361475721682970),(1477,65288746528717261354746001),(1478,932356186829086859),(1479,1121523315976626377),(1480,981904030141407378),(1481,107214665932886),(1482,37783211944481459865616416),(1483,37783211944482009621430304),(1484,1445708812874612768),(1485,117570471193471488694116358),(1486,4206308054402073018419),(1487,1121523315238314134),(1488,127008761258150),(1489,3579064710502537543712),(1490,1040450275608019079),(1491,29319845686869884500394006),(1492,123709085524142),(1493,1013397337870123150),(1494,828762947421692051),(1495,1657393389329047629),(1496,1089990971021205705),(1497,8929264583050610270409),(1498,1040450275608092807),(1499,8929264565456209174663),(1500,37782916796570231252451357),(1501,936862535235526815),(1502,9187505488733838868674),(1503,70730204160228680669446282),(1504,1040450275608289415),(1505,76171514204269013838307544),(1506,11745288327),(1507,1441220604195176480),(1508,1121520016703463627),(1509,616559426170551027394830532640),(1510,6899902026121131114550),(1511,1013430876330262673),(1512,8117409665079062012051),(1513,8117414157133615882380),(1514,128106460790951),(1515,7969961801734012715143),(1516,127005338452137),(1517,7969961822627082592394),(1518,986406526565638286),(1519,968382784086392978),(1520,13356230917374220263498),(1521,38884584370724171464149310769110007942),(1522,8486470663288824971407),(1523,8486470663288824971398),(1524,69521315270132641979064454),(1525,842269348726947979),(1526,100617059156103),(1527,579422437386256546727319519370),(1528,1040432681274695830),(1529,7158124910807975280774),(1530,113812541137055),(1531,936862533691752587),(1532,968376734960574611),(1533,968361341193633816),(1534,1040455773166624934),(1535,69823878766432928203858114),(1536,69823804979453883109982342),(1537,125908511481958),(1538,936862535705018507),(1539,1044962121573064870),(1540,128107534688406),(1541,127008760782983),(1542,972895729025728659),(1543,995413729444282515),(1544,542282723722025335263817941078),(1545,963870386017198219),(1546,113808983597131),(1547,136351656935452),(1548,12987070831177165439005),(1549,127008761045127),(1550,119861130215514),(1551,1504255607157899278),(1552,15571148995),(1553,788217906391621767),(1554,1026919682832433320),(1555,56826413423925238221193362),(1556,810742502202261534),(1557,8523413693231168536710),(1558,1053944579802652841),(1559,87421443252359),(1560,127008760971335),(1561,995415378779332754),(1562,824250002012627091),(1563,968370137823658119),(1564,96217938935951),(1565,1135026963334570077),(1566,8264857502583775559738),(1567,96218408804487),(1568,9150566928848098377817),(1569,12322906976431257542726),(1570,968361891486474387),(1571,76472970819351583693226144),(1572,73450730012249808406995078),(1573,7932924197847889428614),(1574,968374537145409671),(1575,68916704768357243050016915),(1576,9187577554024525258919),(1577,7932924198398517723281),(1578,4624931667823237017415489095368844),(1579,7969961801183921356935),(1580,76170628652458287555674268),(1581,56826413423925238221193367),(1582,842269348727054478),(1583,1135028616763613340),(1584,9298172442926029996188),(1585,1053929182612791326),(1586,65289927304997658451706002),(1587,6457072074813548388382),(1588,8412728724089973784721),(1589,1121530463070388391),(1590,1053944579131539622),(1591,65289410570967669760229521),(1592,8597223194671640666322),(1593,12765628834750780792858),(1594,76472675437228434505547921),(1595,9039918025895102906524),(1596,4908912642396202648349303235002568),(1597,15638143161),(1598,6863008500583537827867),(1599,1121523315976298665),(1600,1013423729169260689),(1601,76473561164692741804105885),(1602,118761685573767),(1603,136355079921832),(1604,4908912641489139218137072927146134),(1605,117112015798416),(1606,9298212923638247186507),(1607,1103483076057931942),(1608,6752183951195412414550),(1609,64986515114354246910296094),(1610,70428415467721786926940354),(1611,66498483964537087903039633),(1612,941344690761965702),(1613,114363102257291),(1614,129203220455454),(1615,128104850071694),(1616,532372856252041408883350126726),(1617,8634058125027780444298),(1618,102816082550923),(1619,896308694488260742),(1620,68917073721255315042222240),(1621,68917073748282960992985282),(1622,716156463526002742),(1623,9187568546825404866761),(1624,1139547609419653304),(1625,1067481767030939814),(1626,37782916841612276182507549),(1627,8486470661086043488339),(1628,69521204589668203077222534),(1629,76472675473257231524511897),(1630,37782879903088682245521440),(1631,824246703410618515),(1632,136355683876942),(1633,1094475325906346131),(1634,69521130766643865874161798),(1635,16242204843),(1636,1117019716348870822),(1637,828762947488833683),(1638,720663362090942603),(1639,824246703410593945),(1640,58639691477383589835980938),(1641,58639654547857848767987850),(1642,932341339932188702),(1643,936862533691826311),(1644,58639691477378641496719494),(1645,1121523862846480534),(1646,4624869764775942602002249773301894),(1647,968375087236645023),(1648,8671005660219421614219),(1649,7637780809464249835658),(1650,3579078221848289452046),(1651,123159664549984),(1652,7600846779573194645648),(1653,128103306305670),(1654,7674777876003038527624),(1655,968375087236792473),(1656,68917073748281861346967709),(1657,8486204904174586142811),(1658,9150625516330956480680),(1659,9150566931049000927325),(1660,9150404784419448447030),(1661,5111783788315420777692592915284168),(1662,842273194265911350),(1663,1094495120471548039),(1664,1012654900665982928595003260938),(1665,1711436585058926621),(1666,102814941265950),(1667,114857140314817161924935740),(1668,6936818042713054355603),(1669,896317493198766215),(1670,614083246406513842272831848534),(1671,133601266450462),(1672,8412710711340798935190),(1673,101167351849095),(1674,136903225057464),(1675,127005875363979),(1676,968375087236792467),(1677,1040432681274720431),(1678,133601266843678),(1679,86869069873182),(1680,8523364137141049614495),(1681,68917073707745065244491800),(1682,716155913233326104),(1683,810742502202212376),(1684,10588701346726209126426),(1685,927840490828922958),(1686,828762948898177171),(1687,981870484633411611),(1688,86446239585456102966550542),(1689,8265123242997524987979),(1690,264946977058585753522872246294),(1691,11745411115),(1692,16242229430),(1693,1008905284121591904),(1694,98967590600848),(1695,8633913992245572386954),(1696,711654509138894875),(1697,6862891406993494630427),(1698,7896044219949998620695),(1699,1035926881885814886),(1700,1094502817254269129),(1701,1094495120404390089),(1702,10551803352778528759833),(1703,1842027227270045730),(1704,62870046285209169762017416),(1705,16242098231),(1706,68917073725761113021481105),(1707,100063209406518),(1708,6936696433977169379421),(1709,8633778838071021232156),(1710,85771571437601),(1711,122408351372412926619615298),(1712,123315045737123898500644930),(1713,6863017558368784269427),(1714,13578388964699202461728),(1715,12766061180315008196639),(1716,8154420235271450837128),(1717,113811198918795),(1718,129206509232267),(1719,8523413693231168536719),(1720,2069018727022511956627962493747206),(1721,113811198886023),(1722,87421711687819),(1723,8928926776787827171359),(1724,1121530462734844057),(1725,227808473021294574721170669599),(1726,1013428677307007121),(1727,68917073725751215135105169),(1728,7158160953350030549130),(1729,932341340804661275),(1730,126456924520550),(1731,117570471175457090184601610),(1732,3579082724900107386912),(1733,810742502202245148),(1734,963141229284086599958348816394),(1735,7708172341677700124820318760296474),(1736,1441184869798641687),(1737,68917073730263064254103705),(1738,309514329630138465305336471574),(1739,5903674260600472608903),(1740,68917073743777711762563266),(1741,12765583798204147130397),(1742,114857251076358489888112700),(1743,616563056637867653262143127709),(1744,75264044999732556069077149),(1745,4624926718783162843926515575586956),(1746,136354878177310),(1747,63145348290970494991996903881989120026),(1748,9298212975316300472413),(1749,2434136767347830231678982132613144),(1750,100066162270238),(1751,133053122068510),(1752,15436529779),(1753,1053965466496508000),(1754,136354073067610),(1755,708177872841491411418101317646),(1756,138555109589116),(1757,128658296430698),(1758,10551974491763392094230),(1759,136351925583930),(1760,86871619936289),(1761,126456052252696),(1762,981883686357368922),(1763,711654513232846881),(1764,9150422813660022513722),(1765,126458468679770),(1766,136353804419100),(1767,86441406101644783734988825),(1768,133055269552158),(1769,571997215223571449766892273814),(1770,136354878406714),(1771,64986588856281901023961222),(1772,1022435325195247754),(1773,11745321099),(1774,16644882576),(1775,16644980966),(1776,16644980880),(1777,127008962789574),(1778,133056343687246),(1779,1040450275608486038),(1780,69823878775441777262977166),(1781,8043618171433854951451),(1782,117658348314654),(1783,15436914809),(1784,128658297241706),(1785,986376289995858059),(1786,824246703410520199),(1787,69823878766430176404488331),(1788,136355146186855),(1789,50780788066544879878111366),(1790,932332544376094859),(1791,67705712670180088998838368),(1792,9297861642867312123931),(1793,8043618171438351753274),(1794,9297870667662847082529),(1795,127005942538415),(1796,138553901154425),(1797,8264843959342521901081),(1798,129204361732238),(1799,6936818042713054355595),(1800,32342344752912629024137242),(1801,32342344752912630836101149),(1802,981871590654828571),(1803,708171221535739103332985470998),(1804,968376736571383955),(1805,936862535235289233),(1806,1094492919300546707),(1807,433331305990408097205903802502),(1808,837753100084658209),(1809,16644882619),(1810,12322906979730530623558),(1811,86871888371745),(1812,8929174493463661822102),(1813,62568368241635472765436038),(1814,67706302984011993777897615),(1815,42041460236456695129922967692427534473),(1816,968376736504135827),(1817,927828391167115297),(1818,1035914782559707169),(1819,5829828728713110102049),(1820,62871558931738411075223692),(1821,1117019163707424865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575820,get4 s2575820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41c5608c15174d 0x245c23684b31602 0x203c0c5804d117e 0x24ba236c8f71136) (w 0x11b42898b018c96 0x38ec16f809d12fa 0x18946ef896d1c46 0x2b9447b89210c3e)) (q (w 0x38f604c897c88db 0x41c4da8b8917cd 0x10ac57d8ba70e4a 0x1ac13e89269c7f) (w 0x112427c83bf078a 0x1e944da8be700de 0x154c5788725020e 0x1304274406b91aa))) (q (q (w 0x2fc1d4839489d3 0x1f2c095820f095e 0x1b7c3d2806f09d2 0x245445e88431276) (w 0x42426244e98966 0xd9437a87170cfa 0x20c25783950732 0x13a44a3896f020e)) (q (w 0x22f4421806b0966 0x2484312804d122a 0x1fb428785110856 0x23540c58e3f0a2a) (w 0x38ec71e880f08da 0x23dc711889b12da 0x2243d2406b95ca 0x19545728e3b00d6)))) (q (q (q (w 0x58418e406b9bbe 0xbec076824905aa 0xadc2308e1d12fe 0x25b46ef846d8262) (w 0x2b9471d806b0e46 0x17c14d886480d7 0x1316572806b00ca 0x120a274c76d1885)) (q (w 0x15ca241c5f70c96 0x34646ef84830ca6 0x384073896d095a 0x1ac262872301d2) (w 0x68c391406b95ca 0x35d439144c5833e 0x1fb43d2880f197e 0x1ac0f681ff03f2))) (q (q (w 0x80c667406b95ca 0xdbc23c8cb88e2f 0x1a4502476d88d2 0x1db63b68be69243) (w 0x19ca4a3c0eb1645 0x3042502c06700be 0x3462572c48f034a 0x8043c044838906)) (q (w 0x30460ff87109647 0xc8a65cc1f9100d 0x1b9c36b834f12b2 0x388e1e78a8e92b3) (w 0xe3271dc24f1ae5 0x31ec17b438d8012 0xbde5fe85f50b36 0x15ba715c0a51c55))))) (q (q (q (q (w 0x18c20e456f8ba6 0x38fe3048b0a8ba7 0x10c40d5845914e5 0x2c1604e8b049c83) (w 0x29e400b8c4f14e5 0x10e43ce81aa94e7 0x390e26780b4989f 0x62722c47f02d1)) (q (w 0x12a2723c013002e 0xc72724c35f06b6 0x8ac59282fb0246 0x392e11b8233044e) (w 0x2fa2726c5070881 0x378c50b4be98262 0x378e1ae8e22942f 0x204c5ed822d17f9))) (q (q (w 0x164417d48138716 0x388e25684af0be6 0x2142727c4570355 0x2674126485197ea) (w 0x3c0708bee849b 0x1d0e134874297df 0x16e2728c57104c1 0x41c3b845b99a6e)) (q (w 0x245c45f83769a6f 0x1062729c4cf099a 0xfdc3b744fb89f6 0x33ec54c4e559382) (w 0x2d7272bc9c319f7 0x7b42b14b5d826a 0x396e10687a49cb3 0x79272ec12515cd)))) (q (q (q (w 0x7ec3c14e5f89fe 0x1d5e09787569cc3 0x398e11382331991 0x2ffa732c3890955) (w 0x28fa498c9311c92 0x192432082fd0bf2 0x19142e785f697ff 0x28b22e7c60908b2)) (q (w 0x28b6121823d0632 0x227227dc4fb0951 0x340e3eb88971a06 0x157a733c4d10abd) (w 0x121c2fb4e698416 0x146c3c14e6b88f6 0x121c5a48b0a9cdb 0x39be26780b508f6))) (q (q (w 0x12a25ebc13517ad 0x69437f4e718752 0x39d663487a69ce7 0x412723c00d1c8d) (w 0x39de0b4816f05aa 0x11840d680651575 0x8340ed81d9095a 0x76632b8563040e)) (q (w 0x31640d6812f181d 0x20d45f98ba883b7 0x20d20efc13503be 0x261425781e9005e) (w 0x76c29a818d03be 0x1e020edc3fb0ab2 0x7ec3eb41df9cc2 0x187443e4abb8f6a)))))) (q (q (q (q (q (w 0x192c5a681da9753 0x31ca0ecc1d90cae 0x222444b81db89d2 0x31cc47c4e79911a) (w 0x12a273dc92911ae 0xecc1d486410bd2 0x39fe5f980d29cfb 0x3a060ee812f026a)) (q (w 0xbc40c861d0e45 0x12b425781eb08c2 0x315c4f64e839d02 0x3a0c62bc13712fe) (w 0x2a2c1168e6a9d07 0x79462c812f026a 0x8dc18c4e858c96 0x17a40178645156e))) (q (q (w 0x12b425781eb08c2 0x3a141058e831d02 0x25da55bc1d918ae 0x89c41a8ac31cfa) (w 0x158c0f2812f026a 0x2adc10385350a72 0x23e241ac1d918ae 0x9a446d4ab79c02)) (q (w 0x284462bc3251587 0x36d40c08c169c03 0xd3c36f86d31c02 0x77452b878d1422) (w 0x2ab432b864b026e 0x32a700c20b03da 0x192c62f8e0113e2 0x3a0651d88f29c03)))) (q (q (q (w 0x3a0427981811ab5 0x1b7c37089b50eea 0x2adc2548449069e 0x190452f85911676) (w 0x97418c82590c16 0xa6c134827313aa 0x32c508800714ee 0x1e0212ccaad0f1a)) (q (w 0x1e2c12c89d58602 0x2ab432986570a1a 0x82c0f6864b18be 0x9660ec88351c02) (w 0x317c12c80990195 0x1902065c8350c96 0x12bc2f483951c46 0x38040658137095a))) (q (q (w 0x317c41a800703b2 0x2a9422040cb8c96 0x192c62f80cb0ac6 0x32e0ec8835155a) (w 0x39ec12cc4f51d01 0x34a53bc7751402 0x32c1038d5b93ce 0x2f6a065c1d9106a)) (q (w 0x8fc69f41d997aa 0x2a2c2fb8e6b0c2a 0xe542308593095a 0xa745ed8c85044e) (w 0x195c3258c5f0ca6 0x15e44e9483581a6 0x199c2388247067a 0x3541118e7b08e3))))) (q (q (q (q (w 0x1dd453b86df0646 0x1aa449d86d51402 0x28444f28d2f1a62 0x194c32b8dbf0bae) (w 0xac25742238c96 0x1fc1114667805e 0x143424788350447 0x34a41ac1ed0196)) (q (w 0x2ffc0ec89d3853a 0x36420ecca1103da 0xf143908ac10dd2 0x235c47c8ab71cf6) (w 0x76440888831252 0x32d20ecc1ed1422 0x202c3e78cb58b8a 0x76269fc8010ffa))) (q (q (w 0x11c20ecc6530c96 0x29dc191822101aa 0x1dd436a8a11064a 0x3646354893b0dbe) (w 0x380669f8d2f1a62 0x2adc73d871b1b6d 0x123c0ec807f1c02 0x7b4329864b0bae)) (q (w 0xe7c3da41d98cae 0x1e3439082150d62 0x1f5c0bd8ad5073f 0x21a44468889112e) (w 0x143441a81d90fee 0x76632b80cb0ca6 0x20d635486d518ad 0x315e13487330a8d)))) (q (q (q (w 0x29dc3708303069d 0x2afc08384ad0892 0xc0e5088d2f106a 0xd3c2248a770dc1) (w 0xc0c10a8a5718ca 0x34bc0f6864b1422 0x1b62181c6531a7e 0x1b665008a7709ea)) (q (w 0x1b4c38f877304b1 0xc0a12cc3250dae 0x123c111800f0a1a 0x192c6dc81ed0a1a) (w 0x2f544b182588447 0x41c25684af0892 0x34bc41a8abf01a6 0x962181ca111a7e))) (q (q (w 0x966224847b18ae 0x1434508830317fd 0x194c11181ed0c96 0x14342478e0100fe) (w 0x7b4329864b0bae 0x43410a87cc8447 0x23e41e28ac10f4e 0x2044441892911ae)) (q (w 0x194c325850d0446 0x5ec1cf422383da 0x225c44e87d71082 0x1fdc434888d1112) (w 0x194c32581d90446 0x20ba0ecc0cb0cae 0x1bdc39888271a6a 0xbea111c1070272))))))) (q (q (q (q (q (q (w 0x12b464885f3190a 0x25fc329848f0446 0x235c69a88f88607 0x12b21cfc8111252) (w 0x364455f810704b2 0x123c5088e0100fe 0x195c32585d70a1a 0xc0c3298d3f1a5e)) (q (w 0xe5212cc50d03da 0x12bc06985f313a2 0xf145608107095a 0x204449488d711f2) (w 0x1434181800704b2 0x192c62f80cb0ca6 0x340a0ecc1d903da 0x1f5c56a89b50ee6))) (q (q (w 0x22344448259912e 0x194c28681d90fee 0x76632580cb0cae 0x2afa181c1f10f05) (w 0xe7c69f8d2f1b22 0x1eec65a87be873f 0x7be69f81ef0f8e 0x41c1cf81f1182d)) (q (w 0x123c28685d70c96 0x39aa41ac6531a7e 0x19042c685cf01c6 0x11ec25684a90cae) (w 0x2adc2748e7a8b9f 0x20d449488d711f2 0x108406586530a1a 0x12a41bc84ad0ac6)))) (q (q (q (w 0x317c23d8b150b9e 0x192c0ec8c5918ee 0x1f5c0bd8e7889d3 0x1fa22e7c7f7111a) (w 0x7bc3ee87e103b6 0xe7c7028d3f1a5e 0x41c2e784e90256 0x11ec25484ad06f2)) (q (w 0x7642b18c590842 0x192c2eb850d091e 0x76606586570ca6 0x23bc4668d35121d) (w 0x21e408687c283b7 0x1e2c52d834e873f 0x62c27a44e9866e 0x20d610987a68b9f))) (q (q (w 0x246c41a8e750ac5 0x258e109878c906b 0x2b5646a8619119d 0x315e4a2871b0b9d) (w 0x2d823cec79d16b5 0x20ec4868927066e 0x1aa41ab83c50eea 0x24364a28c571582)) (q (w 0x1dcc3d083371475 0x12b422485cf136a 0x1e4c3cb890d020e 0x41c5af8ac0921b) (w 0x41c6044b5f895a 0x11242f48c570c82 0x1e4c3cb865316be 0x1e143ce8399121a))))) (q (q (q (q (w 0x14340f685590426 0x156632980cb03b2 0x14d44038c690f09 0x17bc2ca8ddc8f3b) (w 0xecc1d48e7d0952 0xcdc52c44418882 0x62c63989b5121b 0x31a447788cd121e)) (q (w 0x15642b1879d0882 0x76429c85350a1a 0x192c41a86530196 0x3752065c1d90a6a) (w 0x39f425485ef0b2a 0x258c2b183b30752 0x764065889316a2 0x199c1ca40cb8cae))) (q (q (w 0x76609b897d095e 0x27f44da8b831885 0x1d5c4de4441878a 0x23222accd7517ae) (w 0x7e4480479d9c66 0x29660fa87c0906b 0xc043c98e5d0f75 0x1df406986e9069e)) (q (w 0x2d7e43783371b3a 0x5f4599c4411665 0x2d863cb87a10f32 0x20cc398842b1665) (w 0x8146ba8bd7105e 0x24325afcb5f16c2 0x1e5c3d0890d8882 0x2e0e3c9879902fa)))) (q (q (q (w 0x1cc4486c42b1219 0x35d4413882f1066 0x2e0e0f68bd71706 0x89c6ba8b610f25) (w 0x12b42f982fb190a 0x1d5c5c18b5f026e 0x192c2a186530a1a 0x3343624b5f8196)) (q (w 0x251419182c105ca 0x1ba43588685069e 0x62c19b8d9d0efa 0x2d863fe88cb118e) (w 0x200c19b88231685 0x2e0e47589011a66 0x26525ebc71f12b1 0x2bec4cac5c5066e))) (q (q (w 0x41c5b58a7698bf 0x10ac57d8ba70e4e 0x202c479818b066e 0x192c2eb8b6118be) (w 0x200253bc6531706 0x20d44054b6b83f2 0x1e745b5890d106b 0x14345af8b8314ee)) (q (w 0x2042486c0cb0ca6 0x7b40fc87a70ab2 0x235c47c842b1666 0x143448689071252) (w 0x192c06585430ca6 0x24360c78d5a8ab3 0xd3451d4a77904e 0x10ac59984410ee6)))))) (q (q (q (q (q (w 0x22344448897113a 0x14340658559111e 0x32e32b86530c96 0x1b844da87751b1d) (w 0x2cec52f8bc70dbe 0x23543dd8b51060e 0x133c26884cd066e 0x234446b88cd118e)) (q (w 0x31ca220c50d1192 0x27f44da840d0e5a 0x4d43884559878a 0x6040f289e7025e) (w 0x4dc4ac472d82e6 0x1c8438f86e909d2 0xcdc3c4872d18e6 0x2cce04980d289d3))) (q (q (w 0x151c20184e9017e 0x26c45e344e98a1a 0xc1c19b86690a8f 0x2d4472987c30b8a) (w 0x120428684e90a72 0x133426884cf0aaa 0x250c63944e98aae 0xc1c55b834f1287)) (q (w 0x24bc3e68b511422 0x133c28684e91236 0x2cfa274c4cd09a2 0x171418387e10a8e) (w 0x23e447b87bf16a2 0x143427489b191de 0x13a626684d1099e 0xc8c30e80ef0d95)))) (q (q (q (w 0x1b8436986a30db2 0x60430186010dbe 0xc1c3f48a3f178e 0x249c3e38b51066e) (w 0x13a4487892911e6 0x123c26784d1099a 0x32c32585d70a1a 0x337c4eb40ef8ca6)) (q (w 0x1df43748bc705fa 0x1e6410283371476 0x3bc2a189071202 0x194c06584410a1a) (w 0x1fc56140ef8c96 0x350419b8e0110b2 0xcdc5eb44e9878a 0x62c5a18107073e))) (q (q (w 0x13a45a8880703b6 0x35ea0edc3c50a1a 0x20445a88a11060e 0x76c48d892f0f9a) (w 0x14344d8850d078a 0x11b401389ec83b7 0x21f414f80bb0e66 0x34c3d08269020e)) (q (w 0x1fc52f8abf1a9a 0x100c0d487e91b22 0x34bc19b8e01060e 0x249c3e38a8916a2) (w 0x76c487880b1252 0x133c26884cd0aae 0x175c286848f0aaa 0x32c32b86530c96))))) (q (q (q (q (w 0x6a65c18906804f 0x143422080ef004e 0x9e06586530c96 0x2d443dd81fb0fb9) (w 0x232446684d1099a 0x76e0fd87e881df 0x31ca1cfc72d01a5 0x7b41cf84419046)) (q (w 0x7ec3f0439f866e 0x21e21cfc39f0f7e 0x8f418e8cdf0c3a 0x14e45a88e530486) (w 0x7b4240850d073e 0xe7e26784cd09a2 0x1f345a881fb0fdd 0x1334268839f1236))) (q (q (w 0x1f1c5a881da873f 0x1344266839f121e 0x5cc51a80d283b7 0x28ec3b989b518e6) (w 0x23ac4808799066e 0x192c28681db120e 0x9c07781ed0ca6 0x7d43d440ef8196)) (q (w 0x38140f78d3f03b7 0x201c0fa87c283df 0x134426681ef16a2 0x143401380ef0352) (w 0x9e06586530c96 0x29da077c2011b85 0x2fec61781e5031a 0x1e4c1008d750f76)))) (q (q (q (w 0x1dec4d5854f03da 0x6a646b83371b3a 0x3a020f7c9950a9d 0x12cc0f7439f866e) (w 0x24c10280be88db 0x11b623680d30f42 0x10ac2a685590e49 0x2de43bd44e983da)) (q (w 0x15561cf842b0a73 0x30bc0928a430e61 0x8043d087c71aea 0x11b40f6855509d2) (w 0x8143d3446d8966 0x10ac2a687250ab2 0x6a4236892911f2 0x150c25986530a1a))) (q (q (w 0x15242a0840307f6 0x192c01380cb0902 0x235c3ce8b608353 0xcdc067847088db) (w 0x202c41d89450b9e 0x1ac44da877503de 0x1cbc39287270dd2 0x14e451d41ef8a9e)) (q (w 0xce2238c3370856 0x11c441a43398856 0x7be2a4855503de 0x23e440883c50671) (w 0x6a423681ef1252 0x192c2eb850d091e 0x152406584b30ca6 0x10ac2ac4027804e)))))))) (q (q (q (q (q (q (q (w 0x7be5d489268353 0x340c3be86e91591 0x1ed455d87d7060e 0x13442668b511136) (w 0x224c329850d099e 0xce632b864b113a 0x2bac617818d1039 0x3884092878d03ca)) (q (w 0x8143c6446d83da 0x11b42a787250352 0x143419c8543111e 0x225c44680cb0966) (w 0x192c01388890ca6 0x1d0c14d41a98cae 0x2bec069807f0e4a 0x33c444781f9159e))) (q (q (w 0x6a43fb85c504b2 0x224c06584b30a1a 0x22341e2864b113a 0x9c4448653112e) (w 0x7d411140278cae 0x5c00981370ff6 0x32c30e88188197 0x150472984d10f72)) (q (w 0xda472489f3110e 0x341b58013002e 0x192c3298657004e 0x43449f40278a1a) (w 0x2c8c3cc40cb9302 0x88e38d8c728353 0x341a12ccb6b11d5 0x189c439433985fa)))) (q (q (q (w 0x1e2c30e87a488db 0x14ac1bc873e88e3 0x28cc3408c430b66 0x10ac3b9877913fa) (w 0x13a61e28a3b0b8a 0x14e6467862710dd 0x150e48e862710f9 0x31ca071c0e30f21)) (q (w 0x33ba2a6c5c50cc6 0x2d454c45558626 0x1566313878a8aaf 0x18060fc8b1f1685) (w 0x76a1cfc775073d 0x32fc62941db83e2 0x198e02080c28c07 0x298a365c42b118d))) (q (q (w 0x11b447846d9878a 0x7e45718b4288db 0x1d0e31388828e5b 0x158a3bccdf91239) (w 0x25aa3c8c43d042a 0x384c4fb47e98712 0x200a411cc1703de 0x20ee71387e303e2)) (q (w 0x5a242cc0890171 0x245a466c0f7023e 0x189c43a491b9bde 0x1eac0fd87ce927f) (w 0x7c43f741db83b6 0x26560bd80ca92d7 0x74a4d8c2531709 0x112459b42238446))))) (q (q (q (q (w 0x12cc4ebc4ad095e 0x24fe49f88fe93db 0x28fe38e8a6f0db1 0x1d244d5834d15f5) (w 0xa461388290869b 0x290e1c882530b39 0x202a52fc42b081d 0x241a53bc8110db2)) (q (w 0x6544134a999b66 0x187448b4ab78332 0x2b0e13c82289577 0x120623d84811629) (w 0x10f4571c20d0ac5 0x24140fc880e95d7 0x21d40fc87f4963f 0x370452c88029647))) (q (q (w 0x79471681ea94b3 0x2d0e0cc81c0966f 0x1e125afca0905e9 0x397c25643038606) (w 0x2c542408c7896c3 0x188c4954481804e 0x185c4404b798c3a 0x2eca5c1cb7910fe)) (q (w 0x2aaa5c2cb5119e2 0x8a2555c32314ca 0x2ea617d8c4d0262 0xbec17e82a11495) (w 0x120262fc25117e2 0x2d7c2fb4c77952a 0x337e01a8d0a96bf 0x21f2429c9b910a5)))) (q (q (q (w 0x25146a149b9878a 0xf3c4e04cef83a2 0x15c45ed8bfc99e3 0x244c1e783d9177a) (w 0x34a1ecc38b1176 0x15c42df82998532 0xe3401580310b3a 0xe2c5bc800707b2)) (q (w 0xf6616f8d391aa6 0x95c681c0970f45 0x2ef46f483d10ae2 0x2de445d89130992) (w 0xb7c69c8d530716 0x18c57b4d0b87b2 0x204c1ee857104ae 0xe2c68583d91176))) (q (q (w 0x95e16f8d391aa6 0x95c1c58b8d10c5 0xf666a982df1a72 0x1e8a685c6671025) (w 0x22ec4898bbd0866 0x34e412b89c116f2 0x342a69acd5305be 0x95c53d8d3507b2)) (q (w 0xb7c69c8d531176 0x10ac2b1890284af 0x193c49643d98842 0x145429088f51a6b) (w 0x5dc0ba8d8c9a7f 0xbfc0e881d50cf2 0xa4450a417585ca 0x1e40ba834f0662)))))) (q (q (q (q (q (w 0x183430783771366 0x17542e18a69125a 0x1ba435886810eea 0x2bec39787290e4e) (w 0x1fac481842b1a7e 0x82410782151b5e 0x244445d89130f46 0x95c469883f1172)) (q (w 0x19142fc8aff03da 0x135c32485a50b3e 0xb7c69c8b791aa6 0xb9c1728a4a82ef) (w 0x28540bc8d2915ae 0x1e8a307c8990fd6 0x19444964d43841e 0x24926bdcac91a9b))) (q (q (w 0x197432d88f51082 0x1b7c4da8651125a 0x95c469860f1af6 0x8243d14d7b8fd6) (w 0xbf46a18d7b101a 0x5de43181ed02ee 0x5d25aacb55081d 0x34a0bac521135e)) (q (w 0x4943d189af95ce 0x11ec6e94d439aa6 0xa1435e86fe9b1b 0x72e0e181cb01d2) (w 0x37c0af88590dfd 0x704202872e82bf 0x72c28684ff0aa2 0x2f543d1807502be)))) (q (q (q (w 0x354c26b8d7b0c82 0x234c069842b02ee 0xc5c4d982fd04ae 0x36bc48982df16f2) (w 0x198430982df1a86 0x12bc5d286130c8a 0x354c26b8661095a 0x57e16f8b791a72)) (q (w 0xc540b582db0c89 0x2de46a984d702be 0x3624469415f82ee 0x383c44c41cb84ae) (w 0xcc419f83370fd6 0x23d403883c8880b 0x143429085130fd6 0x22640388b428793))) (q (q (w 0xcc419f83370fd6 0x54c4d983c90396 0x244c17e8315062e 0x1bfc0bb8b7905be) (w 0x354c0af8129023e 0x10144e68c5a80e3 0x1fac44c82790332 0x54e198833f066e)) (q (w 0x72a1e4c06f0385 0x22e4488852102ea 0x95c469842b107e 0x1c9c3ba8d0682eb) (w 0x234c069815315f6 0x47c37f807104ae 0x354c26b815f0252 0x2e20e5c2df16f2))))) (q (q (q (q (w 0x1bc04481c302a2 0x144c47a819b0f46 0x5d43f581cb0a1a 0x1bfc03880d302a6) (w 0x135c0af811f0252 0x36bc0bb8b791aa6 0xa7a038c2df1a86 0x1bfc13c8bd50112)) (q (w 0x115430780d30952 0x39341bb8b5108f6 0x2a945e185071522 0x1c4481855f0ac6) (w 0x244c3308d431b5e 0x135c12b82df1176 0x1c60bb8b791aa6 0x158c4e185271761))) (q (q (w 0x54e45d89130abe 0x57e5c7864d0ae1 0x1c449682df1a72 0x2d820bacd5316f2) (w 0x1944307880d024a 0x2de40bb8d5309ae 0x1c449681750a7a 0x13e20bac8bb1226)) (q (w 0x1ac450081d115de 0xf14621870b0e0a 0x226447a83790316 0x354c328864f170e) (w 0x26ca0e5c25711a6 0x244c6418645062a 0xb7c69c8aff1176 0x10165bc8d5309ae)))) (q (q (q (w 0x193430681cb1249 0x10ac328860f080a 0x1c449681531206 0x354c5bc84d702ee) (w 0x183a0e5c25711a6 0x194422a8b59038e 0x1734147828d06ee 0x22ec06981cb0512)) (q (w 0x2abc4d9817502ee 0x34e4038892d15fe 0x2de46a984d705be 0x1c4496815f1226) (w 0x2de46a982df1a72 0x3a402f86fe80e3 0x4945bd81e903ca 0x34e4038880d176a))) (q (q (w 0x2de46a984d705be 0x172c3f5407182ee 0x7e40f889030f46 0x244c0388d431b5e) (w 0x2e12038c2df1176 0x22ec489815f8a52 0x5de10987a282eb 0xb7c69c81750abe)) (q (w 0x72e6a98b79099e 0x24b447a833f1329 0x183c3f586510cba 0x1c43e481f50396) (w 0xe407881488397 0x1bd4345867f0cfa 0x20404184bd0982 0x1a744d5898712a2))))))) (q (q (q (q (q (q (w 0x1b7c37186e71276 0x10ac0fa8301021a 0x12f426086f48513 0xb2c0648a4e851f) (w 0x261c0a680810106 0x154c39786b10d3e 0x22620a6c10d15e2 0xb2e199892d0ca2)) (q (w 0xa3c202c67f0b1e 0x24441448981029a 0x7d4180883f1172 0x240c21580710f92) (w 0xf9412b88d30396 0xa3c202898087cb 0x72c481883f0512 0x95c46980710f92))) (q (q (w 0x2f2a144c9111172 0x10162c78d610b92 0x1a045ba83eb15e5 0x10ac392872913fa) (w 0xfcc5888b7487d7 0x168c1f58afb07d2 0xfae21586fb0e82 0x10ac4c084050595)) (q (w 0x18a40fa83eb0cfe 0x22ec4898bbd107e 0x1f240e589031aa6 0x187412b88d300e2) (w 0x244445c862716f2 0xe406481488597 0x74404080830cfa 0x1b8c49d869d130e)))) (q (q (q (w 0xfac34582cb0dbe 0x18a441f84c10512 0x240c1f281f5021a 0x1c43e483010396) (w 0x189c30e825711a6 0x1ba44c040399172 0xe42a9814d0e5e 0x20fc45c89110856)) (q (w 0x7d4180825711a6 0x72c48180710f92 0xc6201cc2df1b5e 0x1bb43d140c985ae) (w 0x2b2444c87eb0322 0x1c43e48301178e 0x72e374814d8072 0x1fac47a820515d1))) (q (q (w 0x1cba144c5210a26 0x1e8c14485510396 0x234c215807f0072 0x4bc0f441cb84ae) (w 0x8146ba82270513 0x384c1bc87eb0b3a 0x193c52188f51886 0x193444c8571124a)) (q (w 0xb2e21588bb0ca2 0x23d43f58e131131 0x1bfc0d28d750346 0x7a40f38135025e) (w 0x218a16bc64d124a 0xb7c69c8d530596 0x1e8c12b88d30072 0x72e03f81cb125a))))) (q (q (q (q (w 0x310c4928a2310c5 0x12a437f83790b22 0x2a5423d812f11ea 0x157c6348a9f1786) (w 0x2bac0a983d90ac6 0x133c5da87a3041a 0x22ec48981cb1206 0x234c16f8d3916f2)) (q (w 0x72e6a9803904ae 0x1ba403f814d1259 0x54a165c1cb0e16 0xf6616b8903099e) (w 0x240c3f58d3f15f5 0xb2c1ec820d040a 0x95c4698d5316f2 0x27f4392807f0072))) (q (q (w 0x39ca0e5c7a30396 0x27e40f481e7026a 0xf66267855e8597 0x19741f2c2051429) (w 0x34c3d180930596 0xc0401c8d53069e 0x3d2165c0710f92 0x52417482c31a7e)) (q (w 0xe04000801b0042 0xa3c4ed86970d72 0x189c45c891107d2 0x1f2426084bd0c52) (w 0xde4257810700e2 0x154c57d8d530966 0x1b3c03887c90602 0x1b9c4d586e30d3a)))) (q (q (q (w 0x1b7c4fe840d081e 0x72c12b88d30596 0x69455687a28003 0x12a425780e50dfe) (w 0x448184cf176a 0x34e45bc840f06f2 0xe412b88d305be 0x1b7c4fe81cb1aa6)) (q (w 0x133c57140018596 0x10843d1842b1206 0x1646fd401b91a6 0x169c37f8087155a) (w 0x157c54f8bc3025e 0x244c106856302a6 0x2de42678bb500e2 0x354c16f8d390072))) (q (q (w 0x1dfc49640218f46 0xde428984b3170e 0x26ac2078afb0aa6 0x234c36f86e713fa) (w 0x6c00088f50396 0x2de46a982570072 0xf9207ac0211206 0x53449682d70ca2)) (q (w 0xc041a780d30126 0xe401089030f46 0x234c03887c91aa6 0x13042bb414984ae) (w 0x154c1e285130a1e 0x167c2068af315f6 0x3d44fe86811356 0x52436f86e50dce)))))) (q (q (q (q (q (w 0x1f240e588d31172 0x6c00088f500e2 0x2de46a982570072 0x157a000c0211206) (w 0x240c3f584cf02ea 0x40f6820103f6 0x1f2416f8d3916f2 0x2f1a000cd5300e2)) (q (w 0x5b200dc96f127a 0x16a423e823b04ce 0x29e42568d791322 0x29c0958313001e) (w 0x862678667042e 0x303c4d385371641 0x2c644f5813114e6 0x244c04584390dfe))) (q (q (w 0x133c333800110fe 0x3d62938b1880e3 0x2c2c590866b1631 0x29cc4d383730862) (w 0x27437f89eb0262 0x21fc48980710042 0x8626786670002 0x22c038c12b042d)) (q (w 0x841c58d0b095e 0x133c000887f1176 0x4ac21c82168043 0x244c1c5895f083a) (w 0x526010800110fe 0x2c2c23e80710959 0x22ec48984350356 0x524267800110fe)))) (q (q (q (w 0x22ec4898e5680e3 0xe0c27d89a6829b 0x54e2678b19029a 0x5240a9843900e1) (w 0x6aa010c1770042 0x157c2b184351cde 0x22ec48984cf0042 0x1c621c87a28043)) (q (w 0xbf40a4cb4101a5 0x24ec36f8ac902a7 0x1f246bb88f515b2 0x137427087eb14fe) (w 0x15842b18da1125a 0x22ec48980710d0e 0x2d02038c00110fe 0x5b6000887f1176))) (q (q (w 0x72e47a865d1131 0x218a12bcad91b9e 0x5b601088e102da 0xcfc133cd4d1429) (w 0x95c3e442c38fd6 0x1b7c0b6893b0626 0x1c40f6800110fe 0x203401088e511c2)) (q (w 0x54c1a7416d8fd6 0x22ec161816d02a7 0x1c40f6800110fe 0x203401088e511c2) (w 0x2394470807102ee 0x3032010c80d0042 0xa5c37f8ba90262 0x443f88bb00c2))))) (q (q (q (q (w 0x9442678bc100e3 0x5b6000887f01a6 0x5de1868c8f0c89 0xa5c61582750ae1) (w 0xc345a042579362 0x443f80d31176 0x2c6c1888b408587 0x21fc12888bb04ae)) (q (w 0xb0c3d182578002 0x5b6069802102da 0x32541d684fd170d 0x5341b780211176) (w 0x5360b688e1099e 0x534320866b1785 0x5b447084cf1226 0xb0e21e87a2829b))) (q (q (w 0x2c2c23e8c690f45 0x53458c82c3168e 0x244c010816d11c2 0x69c5b140219176) (w 0xe54074803508d2 0x2c2c23e81ab03b2 0x12bc45d8913130a 0x443f8137095a)) (q (w 0x53647084cf0042 0x5342b1820d0f45 0x53601088e1099e 0x840b6c97b10c5) (w 0x345c06941a78f46 0x4b437f814d03b3 0x443f81a70266 0x5b43d140218042)))) (q (q (q (w 0x2154000887f026e 0x3634256414d8042 0x5b609584d10abe 0x5b20d3c0211bc1) (w 0x377c42a81a7042a 0x244c000887f0042 0x377c128886282db 0xb0e010800110fe)) (q (w 0x1fac1a78ac904cd 0xa2c0bc81ca84cf 0x99c36f893b03a6 0x53440681f50fd6) (w 0x536010892b060e 0x377c10981750ac1 0x5340108855034e 0x34a0a6c16d0f92))) (q (q (w 0x31a4263866700e2 0x22ec489807f029a 0xb0c0108855034e 0x8416189d28043) (w 0x97c16885548043 0x53618681770c8a 0x28920b6c2ad1a31 0x19ac0e441758262)) (q (w 0x190454987eb0cda 0x302407480df19ca 0x5d41ca84ad11ea 0x2f6c215813113d6) (w 0x203446986ff04a2 0x24c04b808900e2 0x244c03f80af0cce 0x240c000887f1176))))))))) (q (q (q (q (q (q (q (q (w 0xa1c05e40718042 0xc341898ad11636 0x2f6c09884ad128e 0x443f88bb0dfe) (w 0x5341dd8648815f 0x16c58d80bd061a 0xa7464280af04e6 0x21fc0388a850536)) (q (w 0x124438640718002 0x4e44a040af88de 0x108c2888550817b 0xd1403a8290829b) (w 0x72e09886fe834f 0x2dca145c0890f45 0xa3a148c3ed0b12 0x1c942a882910cfe))) (q (q (w 0x1ab449d87450e0e 0x2bca148c42b0d52 0x1c243a8840b0b0e 0xf0c2db87491466) (w 0x20c5a786f50b8e 0x10ac14881d503a2 0x1922148c4bd0982 0x12cc14888d3102a)) (q (w 0x240c41f88b91222 0x1a4134891f0042 0x12943244291857e 0x1a420f88150587) (w 0xa2c03082490536 0x238409c81310dfe 0x22ec000887f1682 0xc8419b8d348597)))) (q (q (q (w 0x20c00286c90556 0x1ac434288f503aa 0x2bc4397818b0306 0xb2c469842b12a2) (w 0x249458d82bf0522 0x9e413e82731132 0x184124829b04d2 0xa2c026883f1172)) (q (w 0x370409c81310dfe 0x4ac3e480211206 0x2d044708137101a 0x41c45d800110fe) (w 0xaf41688c6a8523 0x2d0414882f505f2 0x3c000887f1176 0x322215fc28b143e))) (q (q (w 0x386417a82ad1a06 0xbe412782bf044e 0x21fc5a088e10522 0x2382165c8bb0002) (w 0xb5e000887f1912 0x154c2108ced0f45 0x23d2174c0211206 0xc840c58a1518aa)) (q (w 0xba43978685064e 0x12cc26b84d30052 0xa1c16b84ad0962 0xb2c14d8a7104d2) (w 0xab406e88991636 0x89c70c894701ce 0x240c48981f9057e 0xbe412782490042))))) (q (q (q (q (w 0x238414882f50542 0x443f88bb1682 0x29454389f48053 0x2b9471e42ad99c6) (w 0x2f9c4a386ff0eda 0x93c014880d055a 0x2d04470829105f2 0xa6000887f1176)) (q (w 0x12b20e5c1390395 0x38a445d8913177a 0x21fc01482ed05d6 0x25c12b42918002) (w 0x443f8029061a 0xa743d1825791c2 0x21fc1758291055b 0x2032148c0290002))) (q (q (w 0x1b4c1918179166e 0x1fac50a8b7f0dbe 0x39c06e82910ad2 0x240c15082ed057a) (w 0xc3458d82fd0042 0xa418987c90622 0xa4644c800110fe 0x21fc17d81cb0559)) (q (w 0x30242d442ad8002 0x28545eb8d9a857f 0x27d42b48d410fd6 0x22ec489839506ee) (w 0x804188830d1636 0x8448183130f92 0xbbc12782511132 0xb2e000887f0052)))) (q (q (q (w 0x1fac0e280710f45 0x26141c188d31c26 0x37c320866b0596 0x2114256844901d2) (w 0xc4c3e48201095e 0x249444c80211206 0xafc32788f50c9a 0xc4412882ef11c2)) (q (w 0x1c6000887f0052 0x19bc133850d1731 0x12cc269863d1906 0x2c6c17e88bb00e2) (w 0x1f241008311061a 0x8448180290626 0x443f825111c2 0x17345de8070838b))) (q (q (w 0x2c6c12888e1038a 0x21fc0148311061a 0x89c48988bb0002 0x22ec14882ad049e) (w 0x1902038c00110fe 0x153c33684b3057e 0xd243f582011a7e 0x26ac188830d1636)) (q (w 0x1f241988b7f0dce 0xbf4000887f0626 0x238401089030052 0x21fc038825105de) (w 0xa1414b80290002 0xc441868b1b00e2 0x1c6000887f0052 0x1c20e2c08f0f45)))))) (q (q (q (q (q (w 0xa2c14d40718ca2 0xc3458d807104e6 0x443f80290622 0x99e0bc81d280e3) (w 0x2c6c148c2730535 0x21fc0148311061a 0x19f2145c28b0002 0x15c33e42cb8212)) (q (w 0x10ac2a8840d1ac2 0x20fc45c89110982 0xa418987c90402 0x84481800110fe) (w 0x2fa202bc071125a 0x144c35988f50b06 0x25442a784271abe 0x74c0ea810b00ae))) (q (q (w 0x95c469880d091e 0x22e448880970126 0x8448182010c5a 0x1b7c4fe893b00fe) (w 0x1bfc06286e71356 0x1f24038892d038a 0x443f80290626 0x342202bc7a30516)) (q (w 0x71437f42578566 0x2264198827104ae 0x2b245e3834f0fd6 0xc3458d82fd00ae) (w 0xc4c3e482010622 0x240c000887f0052 0xa2c038892d0042 0xc3415e82ac80af)))) (q (q (q (w 0x21fc37f824f0052 0x9c414a41c58002 0x2c6c37f824f038a 0x21fc0148311061a) (w 0x71602b828b0002 0xba212bc0570535 0x2fa44f58dd70966 0x25f4406818b11ea)) (q (w 0xab412882ef11c2 0xc8419282a102e6 0x1b7c37386d31356 0xa1c44c8337178e) (w 0x2412b826904e2 0x24b41458057038a 0xc3458d82fd00e2 0xc4c3e482010622))) (q (q (w 0x240c000887f0052 0x27146ef40298042 0x15e000887f0052 0x1c60e4853d1259) (w 0x39c5d08a15066e 0x2d8c2b8832101ba 0x9d414382851132 0x9a445d891304e2)) (q (w 0x94417d82a100ae 0x443f80291bbe 0x154c21588d2838b 0x1f2450584c30716) (w 0x71458d830f04ca 0x1b7c37386d31356 0x24ac42a80211206 0x94417c82fb059e))))) (q (q (q (q (w 0x443f80291bbe 0x15c663899c838b 0xa46ef825105f2 0x1c212bc00110fe) (w 0x2f1c06e80e71742 0x22645b18a150ae2 0x2c6c1388275050e 0x7141a7833104ae)) (q (w 0xbf402b88bb1226 0x94417c82fb059e 0x443f80291bbe 0x203404987a280af) (w 0x240c14e805703f2 0xa46ef82510042 0x72a010c00110fe 0x2154128802100c2))) (q (q (w 0x443f80291bbe 0x1c007813c8003 0x600088628043 0xa60b489370185) (w 0x5a202bc1bd0175 0x3542038c55f143a 0x2bac5a841bd8116 0xc041a741c58abe)) (q (w 0x154c4ff840e8397 0x10ac2a942578856 0xa1e28984f2850b 0x103a145cbbf083d) (w 0x28fc42042ad8e06 0xb5e128859c857b 0x1b62174cc5d03d5 0x1c6c27c430f889a)))) (q (q (q (w 0x440058cdc8777 0xb4c11f85d08787 0x27466243e58632 0x9fe13f8281000e) (w 0x2aa21f4c17309e9 0x1e2218ac317062a 0x1a420343178e9a 0x31a42b0405b80b6)) (q (w 0x84c2af43eb841a 0x2bac62343ed8a76 0x4140b443f3841a 0x14ec103855e820b) (w 0x113672488a4880b 0x1032237cc7908c5 0xeec4b744918ada 0x113c27a44fb8316))) (q (q (w 0x223c3f887e289eb 0x2afc677888c89ff 0x240998b628ad3 0x32e0fa80ca8adb) (w 0x30a2c3c49b03a1 0x34a2c4c03b03da 0x1dc061458f978a 0x1746289854e8b93)) (q (w 0x70a307c0b11b45 0xec4082461381ee 0x208c6da410586de 0x238c314887c8cd7) (w 0x16362c686408cdb 0x11cc43886571aa5 0x1904064864888e7 0x19be2898afa8193))))))) (q (q (q (q (q (q (w 0x1e4215dc0eb0575 0x136c4e1868789be 0x13de28a84f68d17 0x309234bc0950839) (w 0x13e234ec3450686 0x2a542af469f878a 0x10a421286f48d67 0x13de0c084f68853)) (q (w 0x2be235ec3f103c9 0xeae20d841d0756 0x1b3e58c84cf18ed 0x2cc0128163008d) (w 0xef42cd841d04ba 0x16941c285630c92 0x7c43f8402589ba 0x13fc19a8a5c808f))) (q (q (w 0x58e1d884468167 0x21c2c64f1435 0x83c63743bd8c3e 0x13fe14b80d2888f) (w 0xa122cdc42b1111 0x81c55346e39b92 0x109621286f28ddb 0x1542379c1270f79)) (q (w 0xee454146fb9356 0x70237fc16702d6 0x6e402b4703832a 0x6e61de86fc80af) (w 0x6e2384c2f100c1 0x28646c241b98b06 0x8ac17882b50372 0xcac14f41b98566)))) (q (q (q (w 0xcae3108000856b 0x344c17882b501a5 0x20a20dcc1b905da 0xad65a88a0f0426) (w 0xbc60d587f31089 0x6e2386c09b17d5 0x11f423441b98e12 0x6e60dc80d28e13)) (q (w 0x200a38dc4d91961 0x32e447e4741965a 0x5f60be87988eff 0x1e260f680b912f1) (w 0x103a3c8c3bd11fd 0x2d46aa44938926 0x5ec2c387d08f47 0x318a2c3c9b51276))) (q (q (w 0x1dd433485870ca6 0x146c19586df0dc2 0x1fec0a947bd867e 0x205a3e4c48f1396) (w 0x1d7c118881f02a6 0xcf423b85790c0a 0x1a843b981b514d2 0x18a43e4817b0b0e)) (q (w 0xcfc28d861b0c42 0xcf423b87368463 0x1a843b981b514d2 0x2024484817b0b0e) (w 0x188419f8231106e 0x1ef428d861b0c4a 0x11de28989548463 0xcaa2bcc25101a5))))) (q (q (q (q (w 0x52443445878cae 0x189444a88870c52 0x7544cf80d28293 0x9a427f46a18d62) (w 0x1714350874b0b6a 0x1fdc0a483131a8a 0x226c2b588970ace 0x21a431288950c36)) (q (w 0x123c19585870c52 0x84c21c8da08293 0x21a42bc81488b6b 0x161c31288950c52) (w 0x1d3c66b8cd88293 0x123c069825117e2 0x189444a862910d2 0x1fc4ab46a1910e))) (q (q (w 0x3514445829d0a9e 0x1a84069831304a2 0x226c581848f0fee 0x225431488690c36) (w 0x108444785130c4a 0x223c289888b161e 0x1e32350c59f091e 0x225c2e286a10b6a)) (q (w 0x224c44383130ca6 0x263c30d889b0656 0x18a44348625112a 0x18a443488871682) (w 0x9b22dac625112a 0xc34157860b16be 0xc4c27086488d43 0x16d62da80d28e6f)))) (q (q (q (w 0x1d7e6158c0b0539 0x5242da80d304a2 0x161c43488950fae 0x8c43128629091e) (w 0x127c1bd83ca8293 0x1bd433284bb0b5e 0x13e428b85190c0a 0x1d8c00184510b9e)) (q (w 0x2db433f86c50e02 0x28043ba87150dbe 0x2af435486ab1276 0x186c3108629021e) (w 0x2f1a1bdc3370316 0x18a449d86df0d6a 0x189448488370c36 0xf2c4b389448797))) (q (q (w 0xc941bd87c50626 0x20dc2478a2712da 0xcdc0c589091162 0x1b421e5c2a10c4a) (w 0xb0418482ab0d8e 0x251455e8bc70226 0x1b5c36986830dbe 0x186c31086290796)) (q (w 0xe9c37a43098316 0x159433e80370842 0x1464029859f02de 0x1cdc270850d0a2e) (w 0x1f1417e85cf09f2 0x44c24a81170936 0x2af45e38107093a 0x1c7c36f896f128a)))))) (q (q (q (q (q (w 0x1b5c36986d50d06 0x20dc51383090646 0x23fc0c589091162 0xcdc247896d08ee) (w 0xdec19140378c4a 0x2af435486d5064a 0x1f7c01b82110f8a 0x11dc47f8231066e)) (q (w 0x22c441b848f0316 0xde31289091012 0x2944d080e103d1 0x338413e8a0c80a7) (w 0x2945fa813719a6 0x45e0038a048227 0xc26612824918d9 0x18946e580371245))) (q (q (w 0xd6c1ae841e806f 0x107c1fa841c86f7 0x173c2ef8968874f 0x28043ba83230797) (w 0x25bc0c586a90daa 0x164459c44518a26 0x6e60dc82f88937 0xe2c23081310961)) (q (w 0x6e60dc82f2893b 0xe224fc1f9120d 0x131c72940398c46 0x9621a80248977) (w 0x152a08ec30b0239 0x245f4430b831a 0x152e7248bda8a33 0x1fa22c3c36f1cdd)))) (q (q (q (w 0x392458a45af86da 0x177e6108b2a8b6b 0x28a2302c0b51785 0xdbc71f46b58bae) (w 0x1b460728bee8d8f 0x2c32122c2450785 0xed408242218442 0xf0e0528be2820b)) (q (w 0x712240ce490901 0x2d459041c5840a 0x1c5611c8e1e8e03 0x33ea17bc2f715b9) (w 0x25420d4763816a 0x18b403547bd8872 0xdc61b885ae8f93 0xeda1bac3750d8d))) (q (q (w 0xe2c17b43b7861a 0x13a628984e885ef 0x34a2d7c74d01a5 0xe4450b46c7994a) (w 0x383406947e9976a 0x43c3df47eb80fe 0x13cc0b98d58821f 0xeb424d47f389f2)) (q (w 0x20562e28bb88937 0x18943ff481f8856 0xdc44a48239012 0x12e457648298c4a) (w 0x4e409882348973 0x371c70587c0907f 0x1b434786f49083 0x6d40db826b01e6))))) (q (q (q (q (w 0x5140da41b7864a 0x1efc0868872828b 0x1a3e030822a836b 0xc1e3da83071135) (w 0x332234fc18b0d3d 0x15643cf426584ca 0x34c46f581d28ab3 0x218e02f81ae90b3)) (q (w 0x2a21f1c06307c5 0x23e2438c009001e 0x1d0c491487f991a 0x222e500869e8e87) (w 0x22660f681c71075 0x225245cccb301a5 0x1c9a45dc8690c4e 0x1e621cfc551073e))) (q (q (w 0x1d9c20648d3983e 0xcdc06547678b66 0x238e19b84e88197 0x2e523acc75903a5) (w 0x253c46648e5866e 0x240e28988d691eb 0x28443eb833f1139 0x240e48188c69223)) (q (w 0x1922489cd5d0f31 0x25c3c6491f951e 0x154c2138d60924b 0x15411044278a9e) (w 0x88202ac3230642 0xb1a001c6c50006 0x12240b842c78742 0xe8630b880e82e3)))) (q (q (q (w 0x1b163fa86271011 0x10f66d0843d0569 0x2be2496c6570779 0x32046be84db0d0e) (w 0x1c0e07b87029283 0x25563348a650649 0x32a454484390ec9 0x18f42fb4765941e)) (q (w 0x120c4bf82b71c3a 0xadc230849d0ae6 0x3354069448392fe 0x6ac2e989c092af) (w 0x174e1c58b4908f6 0x29f24b3c97f12ad 0x6ac20d841d07ee 0x34a4b4c7fb100e))) (q (q (w 0x120c4ab49879472 0x20242e98d0a9323 0x1fd44f28627099e 0x2a5401386531322) (w 0x25a22e9c8070ff6 0x2a5c5a445878b0e 0x29ec20e8435126e 0x201c2c38da50716)) (q (w 0x259c3fa45878ff6 0x139c3b788090c4e 0x174c1b68435099a 0x32a2273c5870ca6) (w 0x369432486411482 0x352c6a489310f9e 0x148c2948811099a 0x9c2938a950a4a)))))))) (q (q (q (q (q (q (w 0x14343fd880709ce 0x1f3c0ed8ac889cf 0x1cd42128c428a4b 0x13cc11284970896) (w 0x14a440083c50db2 0x27f44da8a330a4a 0x29843be87730dd2 0x190440882fd0bf2)) (q (w 0x138c2d28a030c92 0x175c40287f90732 0x109668e86250a1a 0xf142e288391a1d) (w 0x2d4440088110f9e 0x1fec4038a951386 0x112c26e84248897 0x25040ed44259a3a))) (q (q (w 0x8c406981ed0606 0x2d4440088110f9e 0x1ff40128a951386 0x208c4e589e1084a) (w 0x1fec40384e70ffe 0x10942678dd0884b 0xc4c0e784ae8897 0x34143fb41cf8256)) (q (w 0x26d43ba86951476 0x54c36f86e10da6 0x18146e881cf03b6 0x1434212880d0896) (w 0x1f3c19f8a951002 0x1fec4e1881116a2 0x1094406444b900e 0x118a1d0c44b0742)))) (q (q (q (w 0x11ec54b81ab1382 0x10946d7444b952a 0xc4c6bc43a18742 0xe841de880888c7) (w 0x7c43f243a1884a 0x201a271c3a1092f 0xf142064497892e 0x5bc16a816889cf)) (q (w 0x5ec6a087d68a4b 0x1f943ed89c28a4f 0xe861d081f10a76 0x149e69785271119) (w 0x1efa2c3c1f10fb5 0x18c20345d38602 0x1dbe63e88728d2b 0x270420e80631025))) (q (q (w 0xb1c2a747d7907a 0x1b7c392834f0aa2 0xcd4354893b0d46 0x1ffe32a8026858f) (w 0x1e92402c0091891 0x1102403c7ed040a 0x16ca406c51b0302 0x27421f3c3e707de)) (q (w 0x8a41f7c2b701c2 0x9446ed82971362 0x25d445f88650f4a 0x12b22d9c96d10aa) (w 0x2dfa498c4590996 0x1f024b3c7cb14b6 0x1f8a4b4c7a903fe 0x26464b4820103f6))))) (q (q (q (q (w 0x2a324cacb4b0649 0x2b846fe499d96a2 0x27163438a949363 0x13c22784531ae1) (w 0x102c63984f3003e 0xf144fe89b509ce 0x217c4bd879e803f 0x217e0c584f8809f)) (q (w 0x5a24e5ce3b01a5 0x7d440749cd88f2 0xbdc1c649ff8f96 0x9540038dd9174a) (w 0x24f44a242558df2 0x2434842f7978e 0x1a460158a52871b 0x273237cc82907f9))) (q (q (w 0x2834069482988fe 0x27365c680d2927b 0x280e05a8a9f0ac5 0x158c2af84e3153d) (w 0x134418181ed0d0e 0x4ac271c83b03b6 0x13442b14a0583b6 0x286e04b80d2942b)) (q (w 0x2b4a50ec1f10e21 0x100e2b184db0806 0x3732359c6870d65 0x18a43ea4a1f891e) (w 0x31642438a1f08c6 0x1f6c34581ed09b6 0x20ec18181db092e 0x15d61d18574943f)))) (q (q (q (w 0x34a511c12b17e1 0x9942cb4a259442 0x1f4e04987d284cb 0x157a514c3bf0e59) (w 0x1c8a51cc5611b26 0x251fc135025e 0x293e3118a418caa 0x188c529c6530001)) (q (w 0x18a43f4847294b7 0x1c8a3f4c2df12ee 0x259a52ec18f031a 0x1ba43d28209066a) (w 0x249c1e284f70e42 0x293c6da861d14b6 0x250c3f8420985be 0x265c6dc8a5719ee))) (q (q (w 0x305c10489f70c96 0x1fa4262889b14ba 0x7ac0b981e903da 0x257c46a86230002) (w 0x245c4bb862908e6 0x36d430e8a5b124e 0x2f1a104c2df149e 0x187440344f7935a)) (q (w 0x33dc4a18ac88fd3 0x6043258db914ae 0x188c00087e90362 0x296c4938a4f1b6a) (w 0xb7c3148473024a 0x187444d820903da 0x326c64f8c868fd3 0x1da609a87691802)))))) (q (q (q (q (w 0x1da446a86c70fd1 0x11cc4bb8209147e 0x1b1e30e82df0c52 0x19aa3f4c989142d) (w 0x157c60b89f703fa 0x11cc01389770fd2 0x235431180010c52 0x131430e889b05be)) (q (w 0x1da43638ccd03ce 0x4d40928a3f0f96 0x25dc31484730412 0x187452d82df149e) (w 0x82630e8e5a83fb 0x305c46a81731c21 0x494101895f03d6 0x245c4bb862908e6))) (q (q (w 0x296c4938a4f1b6a 0x8244fb81ed0c3a 0x192c00044c585be 0x226a363c6230cd7) (w 0x171452b8afd0cae 0x1f2c3638db9118a 0xb7c10489f7098a 0x249c52786230002)) (q (w 0x36e2104c61d14b6 0x453184c58c96 0x1da61e282df0c46 0x1c7c6398cf70989) (w 0x29ec46a87690e92 0x4d451f8a5d00ce 0x8240f381e902e6 0x18a423981fd0ace)))) (q (q (q (w 0x36d44bb86230002 0x296c49382df149e 0x203c3d28b330c3a 0x144c3cc41e78c3a) (w 0x168c1b1824709e6 0x1cd435b86ef0e76 0x18745318b67044a 0x7f631186290c4e)) (q (w 0x194c4808da9159d 0x28043a2875103fa 0x5f4469870513fa 0x3143ab84b3099e) (w 0x416f862908e6 0x198420484eb0c46 0x2ae20480ab1872 0x7f62108b1902f9))) (w 0x133c1038e6d13ad 0x82616f862908e6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(1,34458297019150210945146923),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,80274013634694),(13,37782289436121743336136718),(15,562165579976300144974562315531499812175906),(16,963857191877664907),(17,127242025229758921382625287),(18,1121523315909451977),(19,1094496220117393614),(20,37887480772761607317813633261193232520),(27,623991301078203773051583553568),(28,16241639479),(31,65289410570967669760229511),(35,1441184320109928477),(36,114910240563337),(39,1035951620024877158),(41,932341340871843987),(42,94904587999884968685109298),(43,66800826086393288456257672),(45,8707854109071897878667),(48,11745411211),(53,1117019163707097185),(56,557138306314228841378277933192),(62,544755278406032920444406988938),(66,23576488605835282509545478),(72,1040445877024596103),(85,2776659220731428948397722002152134532722515982),(87,34458075608697675058839570),(89,37222156796430232305682874114060296218),(90,16711983320),(94,972895730905047175),(100,9187523502580377649304),(101,4611951761044053114905),(104,777460802746696892727100358698),(105,174),(107,127242468005662085500534803),(109,720663361621237907),(113,102266997989527),(119,1035927980054683681),(122,9335174021314005098704),(124,64383048328715367900954771),(130,517519691585273118271856623762),(135,8043465012764586795031),(137,8670902060383414247575),(139,1035945575932190859),(142,100617461899411),(162,5760432126540293277546574053056535),(164,5829734127279257632800),(165,1139547609419407541),(166,12986944727088460570656),(167,1058460275534569670),(169,11806956645352944926752),(175,599232802892935526924194168989),(177,1008925627570028688),(182,968375087236817043),(184,66801121486515990867157128),(186,972895731307700371),(187,1121515066753458342),(190,123159127916625),(194,122407096840658888262115334),(206,707150362641645626),(211,8707705472140105195665),(212,123155504037921),(213,8412728724089973891266),(218,8043600154838469697559),(219,234988638077703220236388424989183592296724872198045721),(220,102816686727334),(222,62871780292669494613074056),(226,68917073725751215067996305),(229,1441184869798641689),(231,75264229494199290384801945),(236,15503646859),(237,86871888822305),(239,85772108693537),(243,16643448862),(247,136355146809450),(254,9187469458836703805521),(260,2776749058101230115462264247094032849162395662),(271,161631833481222),(272,477436539572674570),(273,264946977058585738679398121486),(274,194621209362531),(275,873790146729820294),(276,873792345753075846),(277,873796743799586950),(278,124804368777350),(280,5829734127279257419805),(281,873791246241448070),(282,873793445264703622),(283,873797843311214726),(290,8412526041763293757582),(291,12470512451469814947858),(294,8929264587446643253417),(298,8523377664983972634759),(299,3579064710502268796942),(300,1008926173902356513),(301,1035927981531652230),(303,109962371203209),(304,9150675058678522634447),(306,1117019716349010086),(307,10551803340134145040398),(310,1121529912375042229),(311,163834346430474),(319,70730646913613845308473515),(320,1053944578930204810),(321,1053944579064422538),(322,1585320401054588960),(323,12765709902292852555850),(324,968361891486392462),(325,8634058125027579117706),(327,123314123386405014953541657),(328,96218878427275),(332,11409866894),(341,11289920813158069854226),(342,1661872248266997774),(346,75264044999728158022541457),(348,837769598330101906),(349,1089987120515678387),(350,37782879907591732116840477),(351,1049465171444301974),(353,9187523502031762817175),(354,75264229494205337832972438),(355,47688082829932397457917331615655370778),(357,1012654900665982928595003195398),(358,128150416794022560659816468),(361,9187577545776375971992),(363,1040455772025577647),(364,544757696257681158551681302668),(372,6899870504772298784910),(376,626472923997202648095602106562),(379,37782289436121743336136726),(385,86871888756769),(387,1116994972370288697),(388,70730573000523566361731244),(389,824246153520504977),(391,13023964324822814253135),(394,9187505471138766872729),(395,113810863284368),(405,1982551),(412,114857140314784724117061689),(414,14020966716625668972576),(422,1634859997224099901),(434,14499591248083033849922),(440,118210990121095),(442,9187573049875746185429),(445,13893132430),(448,12027736550504451858438),(450,139101912785034),(454,8929061901823173116039),(457,65894353330339971014918343),(458,1035941177416278150),(459,8486515704233438339277),(463,4746623626894130250691623292198944),(464,9335065932722649415713),(467,113813212414094),(469,8412710712440176369806),(475,9335174024060367970472),(477,1292583126337929242),(478,1982567),(481,4746653365566915461932288912212102),(483,9187491965288492302489),(484,66496823744058005491163275),(485,517286689366230118061172669833153459150879),(486,827043686533867342118183862342),(492,1121520017039089824),(495,1053955576194228362),(496,1053962173263995018),(497,1053962173398212751),(498,344407132494845897770919681258654033838232),(499,1630361895557537869),(500,1558330689396105298),(501,68917073743775511530954897),(502,1139534415279661201),(503,8966158051953823932563),(504,6715331001493094449206),(505,76472970819351583290286225),(508,7674768884197953249422),(510,14362820694),(513,564568667666206049207160283277),(514,1139534415279677597),(530,1094498419341508638),(531,8276094665860160089353458796740640),(532,15052993570294656000066),(542,75264044999724857205956753),(544,37782879880570134352855066),(545,123159329751184),(546,963872035687309342),(547,65289410557456870878118033),(549,4908915121298927836560800481870018),(550,14497112150),(552,2535585955985303143781221217329166),(554,118211795427475),(561,1121530462734835865),(562,981902380739747986),(563,1089988771796639890),(564,1089990970819895442),(565,1089990970954113170),(566,126458468417626),(567,599232500292505204447992463560),(568,16644489360),(569,14362787926),(570,1013428126947156118),(571,37782510941182860168790047),(576,69521389070625237620080840),(577,8966171580347039801491),(584,24181431311140196295327758),(585,12322825909438941618190),(587,125904685858849),(589,15637995687),(590,8966158069548157690003),(591,1135030259721445407),(604,240186664709775268365698596889),(605,1013429227600052344),(621,8412728728487013326993),(625,968360791773462561),(627,12322906976431257542670),(628,69820078250701754777329724),(630,129204361732262),(632,1121530462130856089),(634,12765664863547799822362),(635,1589839391898402848),(637,27506087995559712257204238),(639,1392806),(643,1135044011537080521),(652,8486488680436113793171),(658,7969808679346279465096),(659,8043618172539943247899),(661,13577366647034503503951),(662,8412710713539151020189),(663,1657452764366463056),(668,126457663111246),(670,9335079443521531822237),(671,2744641),(673,128658296979562),(674,3984965147614998290464),(675,1715940181464776736),(677,972895730300936330),(678,37783211989518006096617498),(682,1121514516997619865),(683,1121530463070650568),(684,15436529808),(692,86446239720617418101612566),(694,8929061901822569209991),(695,76170997641376359534395562),(696,16242262243),(697,15705358563),(698,4427691511732232421410),(699,37480722275694266527842370),(700,15503646887),(703,138554371817644),(707,107212852961311),(708,7674534665130150518817),(710,9187577554025263595719),(711,1237127),(717,927843784329928762),(721,1621361843598311496),(724,128108541313192),(725,136355079848104),(727,13892927647),(729,136353804411000),(730,8486475169637500305608),(732,13356230930567151763530),(740,7674768860558251925640),(741,8412728714190879137937),(743,12765561280206010277919),(744,12987070831177367224352),(745,981868287690743863),(751,8560329705974532849870),(757,57491443542417847953778846112267059206),(758,134704335896755),(768,29319845736435871566487583),(769,7932924198398517813393),(770,9298280542513307295960),(771,23879015370781403396653070),(775,37887399680271670017446015595208384655),(777,66496823744058005826723980),(778,1135043461982617780),(789,15053083658781287170102),(793,4612231007314788188192),(817,7674606730971398152332),(819,118761685377159),(821,2072690),(822,128657223237738),(823,12987070831177367150624),(824,14351864145614343323654),(825,8486466158039661658246),(826,14499438098204019736582),(827,118211594018951),(828,213311967100962),(829,14942159955973048975366),(830,15089733908562725388294),(831,224856839192610),(832,3481969),(833,3514655),(834,3547451),(835,123708548259985),(836,8929061902373466005673),(837,9335079445720152088721),(838,3318029),(839,7158142941151014043782),(840,114363102060679),(841,14462787848422581518390),(842,71334740861516985543000203),(843,936862535235395729),(844,118477903405421912725274630),(846,8412566580757211185309),(847,104576031409769848825667615),(848,9187573047676252905653),(849,3416349),(850,3547421),(851,3121439),(855,1121530462063755417),(856,3547423),(857,564568668072133516712740069521),(858,14362239079),(860,3187015),(861,222108060123170),(862,55012028466727876987764790),(864,14362001441),(866,126456052301854),(867,2072631),(869,981897974974726225),(870,3219811),(871,5050889512644410931744634343850178),(872,70730278001249820706267283),(873,3383611),(874,3416379),(876,13356005718149586182223),(877,3350845),(878,80273610948675),(881,871584747920597216432744775712),(884,3547457),(885,3219787),(886,1013430875927601309),(888,1058448728514674830),(889,824242854582894678),(890,15052993570294320398402),(891,711649014735487006),(892,76170813119897923394715680),(893,1932097572630560800),(894,1035908187906162790),(895,4624936620792319960538468557439124),(896,76171514204267913521299656),(897,56826413324833400894414988),(899,3481935),(900,1103514964244193426),(902,7637794315864481456267),(903,972895730301067417),(904,702641815480746012),(906,52896887902249042893193350),(907,824246153520562329),(908,136903694131257),(909,1139547610023633080),(911,3514715),(913,1116972981198831736),(917,1657384043413250121),(918,29319845736440269612998687),(920,1053922586415644778),(921,557139818393957665187208216715),(923,1121523865665069209),(924,3383655),(927,127006881423459),(928,9298167939323516395550),(929,138553901629564),(930,3416427),(931,2974043),(934,113811198918815),(935,64685206127272410331078795),(939,1094493471136538771),(940,29319698112917294823981070),(941,1089990971155439762),(943,8523413693231168610470),(944,297140974714950986839901093940),(945,76171514204267913856876744),(946,68917073721247615507734673),(947,32644945174223510810738702),(949,1026919683100868776),(950,599232500292500697545736077446),(951,8043618185727237677083),(952,1040449725516660871),(954,3416445),(955,11585118278274758623261),(956,136355147202666),(959,125909115060257),(963,534854176828936409132123234440),(964,8264852991837725589537),(968,133056343834720),(970,16644751504),(974,1008919576832491553),(977,75263934278737916188688529),(983,684627416971264024),(990,1013423729169129617),(996,1035928528602734689),(1000,12765709898993713274909),(1001,716158112390832156),(1003,69823436044572960352682178),(1007,126458199769116),(1013,15772000271),(1017,856711332602670283501880361034),(1023,133605495595214),(1026,8966153565948462940307),(1030,37782879876059936380641309),(1033,69823436044572409723961478),(1034,37782879903082083833348125),(1036,819735405792378934),(1038,837749804301860922),(1039,37782879903081534077534237),(1040,8634058125577939419334),(1041,126458199785502),(1043,927821796849270862),(1044,7859263322892843270280),(1045,1117010367413059752),(1047,981864992377716826),(1049,1008886590141939808),(1050,1053965468711075873),(1052,4612172457219889520669),(1053,123155906789409),(1054,972895730972352647),(1055,7932973750639742083210),(1056,8264852999535111446559),(1058,1139547610359202005),(1060,1135006073687965820),(1062,824246703410585742),(1064,13893132447),(1065,11621863147636018077725),(1066,16644980950),(1067,116009685147786),(1068,86446239720617418101612558),(1069,1058459725174284427),(1070,6715308475241841565725),(1071,12765556771658043711519),(1072,1040449725315375251),(1073,8043618172539877081231),(1075,7674566196924947480715),(1080,927828394523099279),(1087,9298212975317508284491),(1093,126034464707929516676702239),(1100,67707963312575267686416417),(1111,4612167953620262150173),(1116,130307832889510),(1117,126456320933946),(1122,9298276025712023183453),(1126,65289927079803932852248712),(1132,136354073329754),(1133,1392782),(1134,114857140170669537048207420),(1136,16242229462),(1137,69820078250701754777329723),(1138,37783211944481459865608224),(1139,1135026962529263709),(1140,138553901891708),(1146,4624921765511848427887129443590280),(1153,9298140911124588765262),(1158,87971601817739),(1160,138550948626493),(1161,123155772473377),(1165,16644882661),(1167,75264192587205291147804856),(1168,114363102224523),(1170,932347389192298554),(1174,1532007),(1176,1094492921246458006),(1177,1504255607157899334),(1178,126457729900646),(1179,1026942225639678146),(1180,113813011112078),(1181,3383583),(1182,127005875323022),(1183,126458871070816),(1184,564568667629312569306548215953),(1186,10551947470165694996502),(1187,116010826260627),(1188,932357836364963985),(1189,8264979067335235330075),(1190,1094503917571219657),(1191,8412692696941886718105),(1192,1585320401054597151),(1193,8486484160886587252763),(1194,37782916774041237999403034),(1195,113809252540446),(1196,129361814882669232803545114),(1197,9150625517433353994438),(1198,113809252556943),(1199,8523422700980246069390),(1200,8412692695292820635790),(1201,1013412181545558074),(1202,8412670175645416308881),(1204,1008892088638775320),(1205,1134992876326101023),(1206,16644882646),(1207,10551947470165694996494),(1208,100953275899650753730043978),(1209,16644489303),(1210,16644751542),(1211,16644882614),(1212,123155906691105),(1213,1013406134097330321),(1214,968374535870169230),(1215,1094493471136735379),(1216,1441184869798633497),(1217,1103514963975757970),(1218,118211527385238),(1219,113810057846814),(1220,119310837670039),(1221,2629947),(1222,37782510797050629058805791),(1223,1044962122311065775),(1224,123155772538913),(1225,1013424278857834649),(1226,37783211921946417352228890),(1227,1013428124329910414),(1228,968361891486449817),(1229,819742553087795254),(1230,68917073689725718932742301),(1231,11745411087),(1232,932341340871843994),(1233,963850593868234838),(1234,9297875165764312416380),(1235,9187568539678377894089),(1236,64987179116067311202762888),(1237,3514721),(1239,87421443293329),(1240,936862532618076299),(1241,8929251052458102587560),(1242,3383643),(1243,2892123),(1244,8633895931661332865078),(1245,1292566082363932698),(1246,1134987379708313724),(1247,30226724537062932370325538),(1248,1040449725382910154),(1249,9335079445721964413122),(1250,68917073748282959448973457),(1251,138555109851260),(1252,136353267761230),(1253,13893034119),(1254,113813011087499),(1255,138552827887740),(1256,1040432131183337622),(1257,1360014),(1258,83572547854391),(1260,136354475982944),(1261,14315123807345938333762),(1262,136353804664890),(1263,136350045757470),(1264,136353804435486),(1265,123709622239385),(1266,136351656951838),(1267,788217906391629963),(1268,720663361889706131),(1269,986407080079843475),(1270,532359555005559852862892752910),(1271,129205167055014),(1272,788217356300238987),(1273,14430003350),(1274,932341340804694166),(1275,136354475720800),(1276,986406526632845459),(1277,127005875363982),(1278,3383631),(1279,1116979579208007713),(1280,3416411),(1281,75263934278739563174346897),(1282,968374535803076641),(1283,1035945575462789254),(1284,119861331779735),(1285,1044962120432017583),(1286,1040432130981970062),(1287,123708816728209),(1288,138548934582331),(1289,1035930179346415677),(1290,1013428127618302105),(1291,1117019716349272262),(1292,15503745190),(1293,13892722831),(1294,5756041752418271371295),(1295,65894426874091641418031132),(1296,113812004266123),(1297,8523364137141049614489),(1298,13893066891),(1299,15436791990),(1300,61356564428173929672564767),(1301,8486340030308973068315),(1302,136904567079064),(1303,1135030266030686301),(1304,123159598211216),(1305,3383659),(1306,788217906391629969),(1307,968361341596418201),(1308,68917073743772762751893657),(1309,1711436585058926652),(1310,118761685803158),(1311,9150553421901131235448),(1312,1794162),(1313,1040455773166362759),(1314,65289669010057027776749704),(1315,123709354016928),(1316,102816082665614),(1317,2213875032012842336282),(1318,30225580726326077035724806),(1319,1794103),(1320,4612208495364770857040),(1321,1925234),(1322,8265127720761850642528),(1323,136351656902713),(1324,123155906756641),(1325,1925175),(1327,1504255607157866510),(1328,1711436585663029340),(1329,1630371791766306890),(1331,819743653539061814),(1333,1711498158918238268),(1334,1008902534469902432),(1335,3481963),(1336,103915594293390),(1338,13892837519),(1339,896344759403038889784344436766),(1340,1013428127551529110),(1341,1040449725315760270),(1344,118211594215559),(1346,100617059377294),(1348,8412728726839155589314),(1349,873796744135131270),(1351,9187505493132019597506),(1354,8412728729038447247554),(1355,1026942225236975816),(1356,1135035763991093344),(1357,4612208486017445355549),(1358,932356186829086879),(1360,9298280542513307254996),(1361,720663361889640587),(1362,123709555318944),(1364,1026919682631098536),(1365,309521584070553912365539541018),(1367,1139547609419391129),(1368,37782879880570134554337340),(1369,1013405584341549195),(1370,1058466322915647686),(1371,7600900817820719300686),(1372,4206308040108220506130),(1373,16644874295),(1376,27808651491856696322809878),(1377,7158178969948368552070),(1378,3984965147614729855008),(1379,1121520016703504534),(1381,1744450650320982378149293051691014),(1382,114363101986891),(1383,3579082729849184927758),(1386,136354878570574),(1387,10551803340134145040406),(1389,62871522074282909435568268),(1390,1040449725517127830),(1391,12765709902292852490266),(1394,8080642278820653785222),(1395,788217356233130129),(1397,1013428676904345745),(1398,29319698112943136233275424),(1400,29319698112917294823981078),(1401,1657384043480358991),(1402,12987052816778052313120),(1403,111612175433867),(1404,1026942225639629000),(1405,1585320401323024416),(1408,136355750314104),(1410,13892706443),(1411,136353335009462),(1412,118761685926023),(1413,75264635318071910108684488),(1417,927841585306673206),(1419,544757697290793403921059741836),(1420,1121520017039089872),(1422,6715403060186577027126),(1423,1117015863494377505),(1425,1008906382692761633),(1426,7158165463545855164550),(1427,100066229608502),(1428,104576695564622343550132250),(1430,9298140884736309698590),(1431,842273746773524627),(1432,309517351944682983435171766286),(1433,10671497359),(1434,1040449725516931207),(1436,128108541313191),(1437,8043708243427744768027),(1438,579421832554398342737652990090),(1439,14020088505352482938909),(1442,8412683685340961161351),(1444,1040450275608510671),(1446,1269899),(1447,123615100291544634567647238),(1448,8412728729037172129949),(1449,2213861508018545573910),(1450,100953275899579284265820174),(1451,3984965138268276998214),(1453,68917073725758914401157277),(1454,968361891486376071),(1457,8929061901822569136274),(1458,1878069771875745852),(1459,1657393389530579024),(1460,4612203982417885093917),(1461,981871586695659553),(1462,1441184319908610073),(1463,752189109372567687),(1464,819754099772031030),(1467,113811668459574),(1469,972895731106177177),(1470,139100435595318),(1472,118761684885575),(1473,16644980918),(1475,8929206035155875692742),(1476,1558361475721682970),(1477,65288746528717261354746001),(1478,932356186829086859),(1479,1121523315976626377),(1480,981904030141407378),(1481,107214665932886),(1483,37783211944482009621430304),(1485,117570471193471488694116358),(1486,4206308054402073018419),(1487,1121523315238314134),(1488,127008761258150),(1489,3579064710502537543712),(1490,1040450275608019079),(1491,29319845686869884500394006),(1492,532372856547274895651708911754),(1493,1013397337870123150),(1494,828762947421692051),(1495,1657393389329047629),(1496,1089990971021205705),(1497,8929264583050610270409),(1498,1040450275608092807),(1499,8929264565456209174663),(1500,37782916796570231252451357),(1501,936862535235526815),(1502,9187505488733838868674),(1503,70730204160228680669446282),(1504,1040450275608289415),(1506,11745288327),(1507,1441220604195176480),(1508,1121520016703463627),(1509,616559426170551027394830532640),(1510,6899902026121131114550),(1511,1013430876330262673),(1512,8117409665079062012051),(1513,8117414157133615882380),(1515,104881067035472992015745050),(1516,127005338452137),(1518,986406526565638286),(1519,968382784086392978),(1520,13356230917374220263498),(1522,8486470663288824971407),(1523,8486470663288824971398),(1526,100617059156103),(1528,1040432681274695830),(1529,7158124910807975280774),(1530,113812541137055),(1531,936862533691752587),(1532,968376734960574611),(1533,968361341193633816),(1534,1040455773166624934),(1535,75264192533107112520679456),(1536,69823804979453883109982342),(1537,125908511481958),(1538,936862535705018507),(1539,1044962121573064870),(1542,972895729025728659),(1544,5756041752418271895585),(1545,963870386017198219),(1546,113808983597131),(1548,12987070831177165439005),(1549,127008761045127),(1550,119861130215514),(1552,15571148995),(1553,788217906391621767),(1555,56826413423925238221193362),(1556,810742502202261534),(1557,8523413693231168536710),(1558,1053944579802652841),(1559,87421443252359),(1560,127008760971335),(1561,995415378779332754),(1562,824250002012627091),(1563,968370137823658119),(1564,96217938935951),(1565,1135026963334570077),(1566,8264857502583775559738),(1567,96218408804487),(1568,9150566928848098377817),(1569,12322906976431257542726),(1570,968361891486474387),(1573,7932924197847889428614),(1574,968374537145409671),(1575,1013426478418354370),(1576,9187577554024525258919),(1577,7932924198398517723281),(1579,27808651527885493341773846),(1580,76170628652458287555674268),(1581,56826413423925238221193367),(1583,571983612963129055019895357466),(1584,9298172442926029996188),(1586,65289927304997658451706002),(1587,6457072074813548388382),(1588,8412728724089973784721),(1590,1053944579131539622),(1592,8597223194671640666322),(1593,12765628834750780792858),(1594,76472675437228434505547921),(1597,15638143161),(1599,1121523315976298665),(1600,1013423729169260689),(1601,76473561164692741804105885),(1605,117112015798416),(1608,6752183951195412414550),(1609,64986515114354246910296094),(1611,66498483964537087903039633),(1612,941344690761965702),(1613,114363102257291),(1614,129203220455454),(1616,532372856252041408883350126726),(1617,8634058125027780444298),(1618,102816082550923),(1619,896308694488260742),(1620,68917073721255315042222240),(1621,68917073748282960992985282),(1622,716156463526002742),(1623,9187568546825404866761),(1625,1067481767030939814),(1626,4612167953620597694493),(1627,8486470661086043488339),(1629,76472675473257231524511897),(1630,37782879903088682245521440),(1631,824246703410618515),(1632,136355683876942),(1633,1094475325906346131),(1637,828762947488833683),(1639,824246703410593945),(1640,58639691477383589835980938),(1641,58639654547857848767987850),(1642,932341339932188702),(1645,1121523862846480534),(1647,109413756493959),(1648,8671005660219421614219),(1649,7637780809464249835658),(1650,3579078221848289452046),(1651,123159664549984),(1652,7600846779573194645648),(1653,128103306305670),(1654,7674777876003038527624),(1656,8523382168583667310797),(1657,8486204904174586142811),(1658,9150625516330956480680),(1659,9150566931049000927325),(1660,9150404784419448447030),(1662,842273194265911350),(1663,1094495120471548039),(1664,1012654900665982928595003260938),(1669,69823436044572409724002442),(1670,614083246406513842272831848534),(1672,8412710711340798935190),(1674,136903225057464),(1675,127005875363979),(1677,1040432681274720431),(1679,86869069873182),(1680,8523364137141049614495),(1681,68917073707745065244491800),(1682,716155913233326104),(1683,810742502202212376),(1684,10588701346726209126426),(1685,927840490828922958),(1686,828762948898177171),(1689,8265123242997524987979),(1691,1040449725516537879),(1693,1008905284121591904),(1694,98967590600848),(1699,1035926881885814886),(1703,1842027227270045730),(1707,100063209406518),(1709,87971601793163),(1712,123315045737123898500644930),(1713,6863017558368784269427),(1714,13578388964699202461728),(1715,12766061180315008196639),(1716,8154420235271450837128),(1717,113811198918795),(1718,129206509232267),(1719,8523413693231168536719),(1721,113811198886023),(1722,87421711687819),(1726,1013428677307007121),(1727,68917073725751215135105169),(1728,7158160953350030549130),(1729,932341340804661275),(1731,117570471175457090184601610),(1733,810742502202245148),(1738,309514329630138465305336471574),(1739,5903674260600472608903),(1740,68917073743777711762563266),(1741,12765583798204147130397),(1742,114857251076358489888112700),(1743,616563056637867653262143127709),(1744,75264044999732556069077149),(1746,136354878177310),(1747,63145348290970494991996903881989120026),(1748,9298212975316300472413),(1749,2434136767347830231678982132613144),(1750,100066162270238),(1752,15436529779),(1754,136354073067610),(1755,708177872841491411418101317646),(1756,138555109589116),(1757,128658296430698),(1758,10551974491763392094230),(1759,136351925583930),(1760,86871619936289),(1761,126456052252696),(1762,981883686357368922),(1765,126458468679770),(1766,136353804419100),(1770,136354878406714),(1772,1022435325195247754),(1773,11745321099),(1775,16644980966),(1777,75264044999738604926918859),(1778,133056343687246),(1779,1040450275608486038),(1780,69823878775441777262977166),(1782,117658348314654),(1784,128658297241706),(1785,986376289995858059),(1786,824246703410520199),(1787,69823878766430176404488331),(1791,67705712670180088998838368),(1793,8043618171438351753274),(1795,127005942538415),(1796,138553901154425),(1798,129204361732238),(1801,32342344752912630836101149),(1802,981871590654828571),(1803,708171221535739103332985470998),(1804,968376736571383955),(1805,936862535235289233),(1810,12322906979730530623558),(1812,8929174493463661822102),(1813,7637740263871517638790),(1815,42041460236456695129922967692427534473),(1816,968376736504135827),(1818,1035914782559707169),(1819,5829828728713110102049),(1820,62871558931738411075223692),(1821,113811735830663),(1822,7932924206644854997131),(1824,601707776166416069465973735574),(1825,136904567431383),(1826,65289853522512868277403784),(1827,1597584),(1828,14497276099),(1829,74960558977053760920043654),(1831,564568668072129022462250311874),(1832,9150675060328125620431),(1834,70730683838633239379574991),(1836,123709555343393),(1838,968370137823649937),(1840,85771570913305),(1841,74961924229789240857280646),(1842,7969961829224621981831),(1843,1013430876867133593),(1844,1013430876934234265),(1848,972895731106586825),(1851,534854175943384603354314457224),(1855,873778601589293190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x290c14d80990155 0x298c2db856704d2 0x189c47f89011532 0x34c33087050e8a) (w 0x13ac01381fd081a 0x11cc20486230002 0x19bc10482df0c52 0x10344fe872503da)) (q (w 0x4275802703fa 0x18a423984090c46 0x27b456740ab85be 0xb7c31484730a26) (w 0x2ac1ec87988413 0x188c00084eb004e 0xb7c31484730812 0x133c3cc40ab8412))) (q (q (w 0x79c52d80aa8413 0xd8e32587a68157 0x2ae31180010156 0xd8e31183630001) (w 0x7745f086530f41 0x1e6431180010abe 0x103406987050e8a 0x18a4239840903fa)) (q (w 0x1cfc5b343d985be 0x23fc329890114c6 0x189c1ec84cf1312 0x1c143a286230002) (w 0x7f420689fd0ea2 0xb7c31484730812 0x144c0d48afa87b3 0x4941b183d90a92)))) (q (q (q (w 0x10344fe87250156 0x102401381e703fa 0xb7c314847309d6 0x34a2055c6230002) (w 0xe9c1bb41fd866e 0x39544a68af886c7 0x9c1c584170fae 0x1316267856287b3)) (q (w 0x38e32280e30bed 0x13ae22c8609095a 0x16d22dbc0ef11fd 0x19be1b784c908b2) (w 0x72a35bce710b69 0x31a42ac41cb866e 0x22cc52780271632 0x188c00089770cde))) (q (q (w 0x189c485862908e6 0x26bc3cf466f85be 0x23fc71a80ef024a 0xb7c31484730cde) (w 0xb8402a40ef8c4e 0xcdc1a7833d1476 0x11b428986271212 0x1a143ba82df149e)) (q (w 0x2bec39787270dd2 0x19bc47f851301de 0x233c236864b1246 0x188c0008a4f0c4e) (w 0x133c2db40ef85be 0x11cc4bb84d70c4e 0x25122dbc2df0c52 0x1ba40e5466f821a))))) (q (q (q (q (w 0x370c289854f0e5e 0x133c26b85b711fe 0x25dc31484730966 0x1b1c4918a4f08da) (w 0x20820e5c2df0c4e 0x19041b683830766 0x11cc32981cb0aae 0x25dc31180010c52)) (q (w 0x72e0778a4f05be 0x1d5c37e809b1809 0xb7c4b285588767 0x156631388b31216) (w 0x1df43588e351289 0x11b447f851314c2 0x1b1c49182df149e 0x189c40481cb0bf2))) (q (q (w 0x29843538ad68ddf 0x2a9428687e703da 0x20243778d9916b6 0xe0c1bb85590766) (w 0x12b42548b09020e 0x11cc32985e90a86 0x3bc459890b0c52 0x17e431386c71246)) (q (w 0xb7c4bb81cb0c12 0x23fa077c6230002 0x12cc26785b711ca 0x248c0e585f901de) (w 0x25dc527846d0d8e 0xb7c31484730c4e 0x72e0978adc81df 0x1ea21d9c31f1171)))) (q (q (q (w 0x174c18083230302 0x1ba4342834f05c2 0x28bc2a78a110e5e 0x133c259864b05c3) (w 0x11cc0e681e709ae 0x188c00082df0c52 0x8b423081ca8ab3 0x15ec6f480a10136)) (q (w 0xd2c53880d28397 0x40e18f81030392 0x8fc2bf805b11b5 0xb6422181dd0206) (w 0x1cc0c7864b1aea 0x133c09a812f045a 0x9c2ac856b09ae 0xd842bd8bbd0caa))) (q (q (w 0x7340f384c90396 0xb7c314847301de 0x101a02dc6230002 0x7ac22183e30766) (w 0x8b4039818f1aea 0x17bc25883910b26 0x9c2ac856b099e 0xd842bd8bbd0caa)) (q (w 0x7340f384c90396 0xb7c314847301de 0x40e02d86230002 0x1c944fe840f0f25) (w 0x1fc049817d0aa6 0xde42c980d3053a 0x16c08184610962 0x3bc31180010396)))))) (q (q (q (q (q (w 0x79c26484cf0966 0xb7c3148473039a 0x40e5e387a680b7 0x63417043b393aa) (w 0x133c25981eb17ba 0x7340f3864b09ae 0xb7c3148473025e 0xeca1f1c6230002)) (q (w 0x5f42a9872f0dd2 0x2b741f180930767 0x4230812f0c96 0x133c25980ef0c46) (w 0x11cc0e681e709ae 0x37a21f1c2df0c52 0x26f2221cc03014a 0x209c398882f11c6))) (q (q (w 0x192c17083b31aea 0xf8c32a84430ca6 0x188c00086271486 0x135c26784b301de) (w 0x11cc0e681e70992 0x34c02d82df0c52 0x35d465081e880b7 0x1e64170c093040a)) (q (w 0x2a6441c87e30767 0x110c699864b120e 0x195447580d31486 0x3bc31180010c4e) (w 0x133c48088ad0992 0x18a423981cd03ce 0x241a1f1c05b05be 0x8240f345598c96)))) (q (q (q (w 0xb7c3148473039a 0x2d74170420980b6 0x20e43f18209040a 0x72c69985590b8a) (w 0x195447589010992 0x407788ad07c6 0x79c267805b0c46 0xb7c3148473039a)) (q (w 0x188c000865301a6 0x2ac41d98a2e80b7 0x72e19b88eb1192 0xddc0e5838b074d) (w 0x72e47e85591202 0x8261c58c0306c5 0x20543f082e10f2d 0x2ed4226842b09d2))) (q (q (w 0xb7c314847300b6 0x13ca1b1c33701de 0xf1405543b3936e 0x2fcc417807f0126) (w 0x28c410440ab839a 0xb84409809d1936 0x15245da8c3b1206 0x1a9434281b687c7)) (q (w 0x1eec19d8b3f0efa 0x35d472e87dd1676 0x326c465889f02fa 0x108416f862908e6) (w 0x5f461c8bf282fb 0xf8c5e5842d085e 0x113431385c506c6 0x2e3c02d8757176a))))) (q (q (q (q (w 0x3bc32a81cd03ce 0x18a423986230002 0x8220bec54905be 0xa7a0dbcb4908b2) (w 0x91406482730b22 0x12a40718b7b0c16 0x26405a8c7f095a 0xc6416a81c881c7)) (q (w 0x63c0398a3705a6 0x235c3228e130fde 0x38c0db85e9004e 0x5f447c89bd134a) (w 0x19543ab8bb50c4e 0xc7c275837718fe 0x7340f38b8f016a 0x11cc02d844d01de))) (q (q (w 0x188c00082df0c52 0x2bec17e84f680e7 0x6dc2f488d10c8a 0x36a4398809901c6) (w 0x194c31380731252 0x2e3c2268bb50eae 0x188c000831f0caa 0x3bc16f862908e6)) (q (w 0x1ce0e681e700b6 0x5f63cb8cb50f05 0x81c3d087a70f26 0x9c0e58aa507d6) (w 0x194c3138099036e 0x13ac1bb8655176a 0x11345c780b5063e 0x188c000844900e6)))) (q (q (q (w 0x3bc16f862908e6 0x1ce02d81cd03ce 0x2ae39880ab104d 0x1d5c32980731026) (w 0x195402d844d176a 0x11cc311800101de 0x2aa039c2df0c52 0x194c0398b4901c6)) (q (w 0x16c2268bb50eae 0x3bc32a81cd03ce 0x11cc3118001063e 0x12a2039c2df0c52) (w 0x1cc2f785e70b1a 0x3bc0e681e70c96 0x416f862908e6 0x13aa02dc05b0c46))) (q (q (w 0x2eda039c45918e2 0x30ac017803305d2 0x322055c25105ae 0x9e450640e39312) (w 0x72e61f822c836f 0x28d214fc207197d 0x8343c642d3841a 0x120c04e87228633)) (q (w 0x2c7c462822286c7 0x88e47b880f120a 0x33dc1f1c2130ec9 0xcdc11184410f4a) (w 0x226c49788f70316 0x203c32b864b0caa 0x1fc4938917117e 0x88e495836311aa))))))) (q (q (q (q (q (q (w 0x26409b88050e45 0x88e49583630446 0xa6c111808f0f49 0x1b54192826910ca) (w 0x1a7c47b408f8d52 0x2f9c38f844908ba 0x23540698bed12b2 0x88e03f8927101e)) (q (w 0x2a221b1cd6b10c9 0x1ac4828e41180a 0x12b403f8917117e 0x9a41b1442d820e) (w 0x2db436f86d3064a 0x1a6c36481190556 0x22f442180cd000a 0x1602682df091e))) (q (q (w 0x241427c8e411599 0x23dc216806b0892 0xc8c36b871f0caa 0x245c45f8723000a) (w 0x41c00e807f0bae 0x145f68864800b 0x1fc08382230906 0x175c04781d303a2)) (q (w 0x2c02002cddf101e 0x195447b408f866e 0x23c00241198316 0x279a002c80f0232) (w 0xac378408f831e 0xeac2b141198062 0xaae16789d08447 0xd8e20f80690515)))) (q (q (q (w 0x281c33980691945 0xb2e165828e8757 0x53a216c251165d 0x14a42af442f8862) (w 0x1f1430c87ca89d7 0x2a241e889c109ef 0x1eec26787c30f72 0x13de26784f687a3)) (q (w 0x13dc26785d71ca1 0x192c3e645598f76 0x127412a87ae8aff 0x18743d942558f76) (w 0x156400082550b1b 0x13dc4e083d3079e 0x6ac26787cb1512 0x131c3e187b90f76))) (q (q (w 0x1ee43dd81ab07a2 0x212ac4c70f86 0x133c3e583d18c2e 0x195c1e844f78ca6) (w 0x29022acc4cf0f96 0x133c3e585938c2e 0x174e1f187808b6f 0x192c1e845e98f52)) (q (w 0x17a21e8c4cf0f96 0xf443e685c51072 0x1ed42db87bf078a 0x1f1c3dc87c30ab2) (w 0x1f5a12ac25509ee 0xa8468d43d18716 0x34c169878089ef 0x19414d87b08ab3))))) (q (q (q (q (w 0x1ec22accd250ab2 0x15645fd878112f6 0x1ee43e185d28ab3 0x17a629d855e8b6f) (w 0x7b40ed815f0abd 0x156412a87b90f86 0x1441548aca8bdf 0x99c1918325003a)) (q (w 0x1b7c49d86d315ae 0x1ea419a817902a6 0x1ecc3e285ef0b6e 0x1edc3d686230c3e) (w 0x15643d5848f0f72 0x76a028c7b50002 0x15643dc87c30ba6 0x25140fe857e84cf))) (q (q (w 0x1efc3d981070316 0x16de67f8bc1174a 0xddc54a83fb07b1 0x14345ff80730b4a) (w 0x182469143d9866e 0x1443dc87c30c82 0x348a2e9c2550ab6 0xf642ad85d300e6)) (q (w 0x1ee43e1864b0f9a 0x95402882670f6a 0xf662c687ca80e7 0x25fc12880610f5d) (w 0x14413385b707b2 0x9542ac87ab0f6a 0x1eba039c7b100e6 0x2f421c809717ee)))) (q (q (q (w 0x1441ec878112fe 0x2f1a1ecc0d304aa 0x15fc19cc3370672 0xf641ba8d990a1a) (w 0x1ee43e186df0ee6 0x99c02887b504aa 0x359c20d426780e6 0x1ebc32a809d0f7e)) (q (w 0x370c286883d12fe 0x1f0c1ba8d990356 0x1ed42ac87ab0f72 0x34c039825500a2) (w 0x156a133c267136a 0xdd413387ff1a46 0x1ee43e186190f96 0x14403987c504aa))) (q (q (w 0x2d22039c65700a3 0x196c3e342678896 0x99c3dd844107b3 0x9543dc87c31766) (w 0x99e3df850d00a2 0x99c225c3bd0f89 0x34a133c0730f9a 0x1f1c09d81198232)) (q (w 0x1dd436f8a3b02a6 0x3940e886a91276 0xe1c25784a9020e 0x2a540ed83bd0f8a) (w 0x1f0c03982670a52 0x15643d582550f72 0x99e3e6850d00a2 0x34c37885711485)))))) (q (q (q (q (q (w 0x15fe09d86670062 0x1b843ba8a3b07b1 0x12a4072857f02a6 0x14343dc8387095e) (w 0x2a540ed844b0f9a 0x9543dc87c30a52 0x1f2a1ecc0510ab2 0x2e1c1d686171542)) (q (w 0x5ec3d48b510a6a 0x1f0c00083d90f7e 0x15643d582550f72 0x112a133c07304ce) (w 0xcfc3d4807302be 0x1ee43e187cd04ce 0x34a133c0510ca2 0x2dc0ba87af036e))) (q (q (w 0x1ecc5e0878118d2 0x1cc1de80390f8a 0x1ee43e1855b0abe 0x95413380510ab2) (w 0x3845e287ae8073 0x23c51a809303d2 0x14444ed40518f62 0x1444b440738a1e)) (q (w 0x7b40d487c11b82 0xddc1c1869680a3 0x48408241b792ca 0x95632b8000820b) (w 0x12b2133cbe503d5 0x133c2da43bd8bda 0x112e1af836707b3 0x136a2bfc8050001)))) (q (q (q (w 0x13446be86b3004e 0x16de27086b28b1b 0x174e4f08a0513c9 0x111463486090c89) (w 0x1fec270858d0aca 0x10960f684250ba6 0x1f6c2c68a1f0d81 0xc0c0f8849703b6)) (q (w 0x13842db81ed1076 0x7c43ed858d1b9a 0xc0c24b81ed084a 0x1e02212c83b03b6) (w 0xc8a222c78503ea 0xc9224bc18b066e 0x7cc40a4325866e 0x117622e800083e7))) (q (q (w 0x2157c2af0001 0x15ac00045658bee 0x15c62eb85708ad7 0x22c6c5f50001) (w 0x179c00045b78be2 0x11a62eb84688ba7 0x119a22cc4590001 0x175c23544678bae)) (q (w 0x1186230800088d7 0x197a2f3c5f30001 0x182400045ed8bae 0xade15b80008bdf) (w 0x2a822f8c5d71305 0x175c5c345f38bae 0x17de2eb8bb28beb 0x2ec2283c5d70a0d))))) (q (q (q (q (w 0x25fc00046098bae 0x9b613680008c17 0x269a325c5d7195d 0x175c5b146538bae) (w 0x195e2eb87008cab 0x2152302c5d70c09 0x175c4d9465f8bae 0x1a6e2eb88e08d2f)) (q (w 0x982353c5d71bbd 0x175c6f242618bae 0x1b262eb8cc08d67 0x2344c5d70d11) (w 0x175c714437586ea 0x1bbe72080008daf 0x932380c5d70ed9 0x175c5c1424d8bae))) (q (q (w 0x9e01380008e47 0x15b239ac5d70ec5 0x175c237456d8bae 0x1cee2eb879088df) (w 0x1d6a195c5d70655 0x175c384473f8bae 0x1a8635080008e13 0x224ec49d0001)) (q (w 0x1400044838906 0xe362eb838c800b 0x2055c5d70155 0xfbc00047499262) (w 0xaee2eb82ba87df 0x57a3abccc30001 0x1094000415f8bae 0x10964e284da8003)))) (q (q (q (w 0x155409584d70779 0x1f8a1dec3130d5e 0x63413482fd0166 0x5cc0cf8bad187a) (w 0x7a40f5829b03da 0x2ce536812d0012 0x24174803517bd 0x310a174c09f026a)) (q (w 0x15144fe801f073a 0x220c2a885c50e4a 0x21d4437887310fa 0x187c311886b102e) (w 0xe763118254803f 0x67c0d18c4b179a 0x12cc323419f85d2 0x175e62588188aab))) (q (q (w 0x1d6e097819f1639 0xf1434e8cf309e5 0x23c44858923136a 0x187c6dd86b30dbe) (w 0xcbc3288331069e 0xbf413382930892 0x95432d82490a32 0x386421682b3165e)) (q (w 0x7ac4fa81ed0eb6 0xe742eb812f17f2 0x67e652819f05d2 0x60428d833b1b4d) (w 0xace429877684cf 0x25a2174c18f13e1 0x376c51a433b8ab2 0xcec0fd8e610e22)))))))) (q (q (q (q (q (q (q (w 0x4d4092812f03da 0x392430e84ba8677 0x6441982e106d2 0xcec0478bfb0402) (w 0xb860f6812f026a 0xcee0f68c451871 0x134425680e91871 0xcec4898e610ab2)) (q (w 0xb840f281e90126 0x27c411342e183da 0x72219dcc3713e6 0x188c3c540fb81f6) (w 0x1566224869e873b 0x22523adc61f0fcd 0xef46d847638c3e 0x1d9633586510d4e))) (q (q (w 0x1da65e981af038d 0x1fb23b6c92501a5 0x31b23bbc9051b36 0x23da3c0c64d0ca2) (w 0x193c33587838c2e 0x126425883fc8f23 0x1266083844906f2 0x19aa11dc23b076d)) (q (w 0x20fc60643b78c3e 0xa5c0308ba9105e 0xff41c88c7b1152 0xc346e285970c42) (w 0x1b1c439824d0f22 0x19ac2b8859d0ca2 0x193c1db88f10c9a 0x1b1c439857901a6)))) (q (q (q (w 0x1ea632783b711e2 0x23c4363857910e5 0xff23d5c64f076e 0x5dc252832b8656) (w 0x1eac2ce82f91ac6 0x21cc1db88f10f52 0x193c32887910d8e 0x1e46326866b0ae2)) (q (w 0x1ea633586510655 0x2f9c10e809512f9 0x173464180e7186a 0x351c17d86550dae) (w 0xc442b6813706ee 0x36c448588b30476 0x134c33586510c3e 0x1ea426484cf09ae))) (q (q (w 0x173464142fb8c7a 0x173610080508adb 0x34c3cf83bf1291 0x384c28a88cf0e5a) (w 0xc446a3856d0fce 0x23fc1bb8db10476 0x247444a88b31012 0x19ac52c83b71216)) (q (w 0x135c26984b30f22 0x18f432684c9099e 0xbee17d86510f52 0x37fa1dbc5cd1a75) (w 0x6a42e6856d96ba 0x1eae0f6872d988a 0x19ac328823b1ac5 0xbee33582fb1b62))))) (q (q (q (q (w 0x26e23d6c62310d1 0x21bc2158aed0c46 0x29643d589908f5f 0x1eee31188748f57) (w 0x1b1c3d747c78cd6 0x262417c87ab0f8e 0x16745fe8c7b06f2 0x135c26782fb0b2e)) (q (w 0x19ac2b884b30f52 0x21ba17dc7910c9a 0x1af23d4c87d1c4a 0x1af66ba8c2f195a) (w 0x21ca0ebc08303ad 0x26d43e887ab8cba 0x30645cb87250bb6 0x1944441833f0a42))) (q (q (w 0x135c42087d50966 0x133c43a819f0fea 0x21ca19fc0d30e46 0x176e3ea85150c9e) (w 0x5160bc81451b79 0x110c4378e130f21 0x1a941a781450fea 0x36c430f86e90d62)) (q (w 0x1ecc2ed854f0e5e 0x12cc0ff872309ae 0xcfc43487d5066a 0x516326887d06e6) (w 0x110e43a84cf0e45 0x51644180d3028a 0x21b443c8bbd0e45 0x28ec0bf82208bb7)))) (q (q (q (w 0x1a143ba83210646 0x1cbc39385ff0bba 0x7fc2908c19172e 0x1f5419a84b310ee) (w 0x176c0a2833f10d2 0x188423941458886 0x1e2a0a2c14502ff 0xad43c542218d16)) (q (w 0x21e430b888109ba 0xb6215ac14510da 0x1f216cc37707fe 0x131c2428c130c1e) (w 0x2eac0f282d906e6 0x64c29486ed0ac2 0x135c391407d840e 0x34dc40c432182fe))) (q (q (w 0x71c0b9819903a2 0x2f4439f878b00ee 0x1cbc3588db1028a 0x220c3918bbd0ba2) (w 0x21d4259865d10e6 0x71e43c886d056a 0x71c58b80770f15 0x21e44368bbd028a)) (q (w 0x7dc32887230992 0x21d43d9862108e6 0x33f433441c7856a 0x1c9c3ba85130662) (w 0x196c00f43318ba2 0xfdc4e0886f0856 0x2ef419881c7126e 0x220c2898db10e46)))))) (q (q (q (q (q (w 0x7dc31084730ca2 0x197443983210f66 0x21d4259886d10f2 0x39da00fc7f5056a) (w 0xed44d484ab01be 0x10144e185330752 0x1f520e3c125126e 0x21d429d81f783f6)) (q (w 0x21d2190c7b30402 0x21b443c81ff0442 0x212a198c3210443 0x10161f8833f946a) (w 0x365c09081bb088d 0x21e4436853d080a 0x365c04680568377 0x10c0dd8937080a))) (q (q (w 0x2c8c43c886d0a7a 0xcc43ea853b0f16 0x2c8a02bc1ed0642 0x6ee43688790d16) (w 0x2341f886131031 0x2e4058c0b1010e 0x1bc65681e88643 0x266c06080b10642)) (q (w 0x31d465d8b708163 0x2c401d804107e2 0x15e02b81ed0376 0x15e02b82210fa9) (w 0x2c602b81f70f65 0x21d41f682b50cd5 0x2c402b87b30402 0x100c01440578f16)))) (q (q (q (w 0x24dc0ae816102ca 0x2c6436887909b6 0x21c05c8059067d 0x316426d8d69195a) (w 0x21e443684250162 0x1fd402b81fb0f66 0x21d43c581ed03e2 0x212a058c7d503fe)) (q (w 0x2c40ac815d95ce 0x7c43fa81fb0f66 0x1bfa058c7d50f16 0x212a0acc3730912) (w 0x32b442e80650536 0x136c52381590092 0x7b40f887f510da 0x2c443c81ff10ea))) (q (q (w 0x7ec3d9878b0082 0x56c0ae40498faa 0x10940f6804918b2 0x1e2c43681ff10ea) (w 0x1fd40fd87b310f2 0x12602b87d503e2 0x32b440c80db02cd 0x1ecc0f68087011a)) (q (w 0x7c43fa878b03f6 0x15e02480b10faa 0x23649b817118d1 0x15c04684030175) (w 0x1e2c26d80b10092 0x7fc0fd88750f66 0x7b443688790faa 0x12443685ca8093))))) (q (q (q (q (w 0x1af4591405790f2 0x1e2c02b804903da 0x23621e897480af 0x21e443683e303da) (w 0x21d2024c78b0092 0x15c3d980490402 0x2c61098d7e8093 0x23206dca4110e5)) (q (w 0x21e443683e30426 0x1c8c013408d8f16 0x2d94370415992ea 0x586294802682bb) (w 0x59e29b8e4706ed 0x5c63ed81fb0f71 0x23da0ddc2731ad5 0x1b9a0f8c7ed0302))) (q (q (w 0x38dc45641f78df6 0x23d2110c00d0026 0x8046734321802e 0xcfe31086c08663) (w 0xcc629d833100a1 0x14ec198872d14b1 0x7ec3f2433183da 0x7ec3d843ed8f86)) (q (w 0x7b406080930fa6 0xfb41f983b918d2 0x77c4c8817103b6 0x264429983ed1386) (w 0x34a049c33102e2 0x1c40f243318f02 0x97419840718236 0x59c26f80450f0e)))) (q (q (q (w 0x24c0f68d3d047a 0xcfa022c9130a66 0x264c0f68367038e 0x114299824302ce) (w 0x8d2022c0931226 0x412038c23f00e2 0x26414841058012 0xed4082807101a6)) (q (w 0x59c1b384df1326 0x7b4022823f0482 0xc0c48985330126 0x24c34383a0808b) (w 0x11ca022c83b008a 0x21b43108723177a 0x83c3c5407190f2 0xde43d487aa8127))) (q (q (w 0x1714562859f0b2a 0x1c944fe887d0ae2 0x196c024886f050a 0x41632888831b62) (w 0x41404b8de91b61 0x21e425984e50436 0xdcc1b682b510ea 0x514049884b00e2)) (q (w 0x66c40c401f803e 0x12645d14093832e 0xa1439289b509f2 0x46e1e28b7c820b) (w 0x1242898883020a 0x17941378326820b 0x1b0c08285cf18e6 0x42434289b50cf6))))))) (q (q (q (q (q (q (w 0xa14578872f0e4a 0x21bc04180810856 0x21ac40b807f1bd2 0x62c1b988790092) (w 0x5fc26b87b31b62 0x1c43fa801f10d2 0x41625982b510ea 0x21bc3c580971bd1)) (q (w 0x36c408287590856 0x21e402484b30316 0x1c41b982b510ea 0x7c43487f51096) (w 0x33c4589410582fe 0x237429541678842 0x1c9c3ba87290d02 0x17745358406832f))) (q (q (w 0x21dc43e805507aa 0xbf43c58077032e 0x220c5b68337178e 0x51429884d70f66) (w 0x21bc39387750d0a 0x154c39786e919e2 0x124038817f02ce 0x36c415a88750966)) (q (w 0x7c434810510e6 0x7e08288730c9e 0x142c250852f0b29 0x21f42b88a430126) (w 0x1a040a285310cb2 0x212c0b385530e52 0x21d4259804900e2 0xfd43278883056a)))) (q (q (q (w 0x21cc0388db1003e 0x7e391817f020a 0x27c09a8a6703d1 0x1560a2884b003e) (w 0x4160a28a67003d 0x4140478c450bad 0x212c00f814500aa 0x32b41f881ea80ab)) (q (w 0x80c0478c23164e 0xad40a2805509ca 0x7c038837306da 0x1bc42b840559096) (w 0x416462890480e3 0x1c346c0842d1585 0x2fd412889cb141a 0x30aa0a2c17f014a))) (q (q (w 0x51414b827b0ae2 0x9440bf4167813e 0x1c4055416782ce 0x5140b3817f04a2) (w 0x146c27a407181a6 0x1ba43b983388157 0x2a6c39089b519f2 0x242a055c51b0156)) (q (w 0x33d40694145931e 0x189472188de82cf 0x2d20cbcd471236 0x65a0e3ca2d09c2) (w 0x65e120823d0486 0x263c43c81c71575 0x34c2be857b032e 0x71e09c838c832f))))) (q (q (q (q (w 0x397469e41eb80d6 0x90c11e877f076e 0x28b212ec1970482 0x21e205ac0b509ae) (w 0x15ec311861f028a 0x34c33581458afa 0x34c0a28a5284df 0x153c17e85548523)) (q (w 0x1dec37489ab178e 0x144c12e8a3b0efa 0x189446f8a4111de 0x15f42c08d471236) (w 0x212419b819711fa 0x904121823d04de 0x514148890f1126 0x237c05a8916832f))) (q (q (w 0x263c43c86290c3a 0x34c2be857b032e 0x34c0a28254816b 0x84c27540b5816a) (w 0x65e71b8832828b 0x11aa11ec9790116 0x4f2120c2550cba 0x27ea121c0e51396)) (q (w 0x34c41180e519aa 0x9be1d9855084bb 0x22c0698af71719 0x2f437b84a70f0a) (w 0x976072825d0946 0xa4604589650831 0x27442b8229052d 0x128c05e80e506be)))) (q (q (q (w 0xeea15ac41f01a6 0x2fca193c9450316 0x2f41af833195ee 0xad406980e50946) (w 0x8a414b80a68673 0xd7c19c806310ae 0xad425180bd01ca 0x2f41af8e7e80c7)) (q (w 0x3944ae80e50946 0xbbc14c40a780c6 0x1a405380630116 0x1cea053c2b5014e) (w 0x24f459c864700d6 0x11f425180bd0532 0x10e44b2843708b2 0x22c053835f083a))) (q (q (w 0x2d415a806900c6 0x128c05e80a7164a 0x18e12180e506be 0x49c37986250df9) (w 0x8b2031c0e500c6 0x394031859d1396 0x19c0e1406390ae 0xc9c44740a780ba)) (q (w 0x1a46b540bd91d6 0x18c4e680d300c6 0x49e05a829080c7 0x13c40b3c24d02cd) (w 0x33d2121c6590ae2 0x90c503424d849a 0x119c2f8836f08f2 0xcc09e82411482)))))) (q (q (q (q (q (w 0x90e03184a701ca 0x15a2107c20f0791 0x7440b9820f04aa 0xad612a83fc8523) (w 0x27743bb85b3041d 0xd7c27884db11ee 0x2d423e847f0892 0xad45c8861b04aa)) (q (w 0xad6619846b08ca 0x410780651279 0xad439086b10522 0xdbc503808b08fe) (w 0xa46619846b08ca 0x119423e84630f29 0x28c43a780d2856b 0x119414882b506de))) (q (q (w 0x4f412e81070486 0x18c25380e50066 0x8d4119882a8487 0xc4c592425d846e) (w 0x4f4121835f04ba 0x39403184a70066 0x4f60188d7280c7 0x18c072858f0281)) (q (w 0x10841df826e8283 0xac0198691083e 0xd7c4b28e1a8487 0x50422c84a701ca) (w 0x27400c425d816a 0x4a412e80d301ca 0xf7400c426f8282 0x394094826f083e)))) (q (q (q (w 0x97612e8141094e 0x34a137c5130485 0x97409d8291827a 0x90a12ec0e500c6) (w 0x90e4018801165a 0xad62a88c57111d 0xd7c51883d11b61 0x129c12e80630bea)) (q (w 0x207219cc1410946 0x144c62b833f8cb6 0x20cc417864d137a 0x112408381290dee) (w 0x22721c6c14101ca 0x41c193826f0232 0x9bc08c80bc84df 0x188c43940bd820e))) (q (q (w 0x112412180bd0233 0xac20f83bf04ba 0x394031838d0276 0x2f63268141094e) (w 0x50405e8129032d 0x216c05e8a5901ca 0x19640a084a70672 0x90e5fe8db0817b)) (q (w 0x11742b8806310ae 0x129c4e68141017a 0xa2a12ec5030282 0x18c362426f8056) (w 0x11644b287848673 0x128c3eb80b506be 0x5041af8339094e 0x227219cc0631b5a))))) (q (q (q (q (w 0x21a21c6c8f9064e 0xe863118873064e 0xc45108c0104b5 0x96c41d83a084b7) (w 0x107c1df8067041e 0x4ec4108a310116 0x1124083854b0062 0x15c4072833900c6)) (q (w 0x11ec23f8373017a 0x50425184a70bea 0x15c40a0824304ba 0x11b2018c063017a) (w 0x2e32033c8bb18ae 0x13cc121c0d3077e 0x1e5c15a8725136a 0x19c3eb842112ca))) (q (q (w 0x2d41af84590892 0x19ac4b288e680cf 0x1164475846d0fae 0xc4512806706be) (w 0x128c253825d0672 0x2d408380630282 0x90e121832684b7 0x223c289866b1139)) (q (w 0x19c224825b0486 0x97419c8031144a 0x18c0a084a3094e 0x38e41bb4067820e) (w 0x22c09383d300ba 0x22ea02ec0b512ca 0x1744bc408b81de 0x1c09d806703da)))) (q (q (q (w 0x129c03180e506be 0xc60a0803108b2 0x129c072826f0031 0x50401880bd04ba) (w 0x34c04b828a80bb 0x2f412e803100ba 0x62018c141094e 0x176072802b012e)) (q (w 0x1741458e4f0839 0xc40a084a706be 0xcfa02ec0d3016a 0xefc65481ed09f6) (w 0x2ad40a78417105e 0x1fc0a084a70892 0xc402e802b0dee 0x19e05a835f01ca))) (q (q (w 0x10c4209864d0add 0x342c114823500ce 0x128c072835f0056 0x17602e80310282) (w 0x8cc11a82370d2d 0x6ac22c806301ca 0x1741af8031083a 0x19e05a8141094e)) (q (w 0x157c10b86230119 0x116421a8a970872 0x107c05a835f0356 0x1740338129083a) (w 0x50425384a300c6 0x1abc391405d8062 0x116423e855f02ae 0x107421a81ab152e))))))))) (q (q (q (q (q (q (q (q (w 0x4ec069809d171a 0x129c018805d000e 0xd7c03181410946 0x2a72018c0b501ca) (w 0x4d42538bf315ee 0xc4052835f01ca 0x39a409e813e80bb 0xd7c0d5847b08f2)) (q (w 0x2d4072805d0062 0x38ac069405d81a6 0xc4033c0e500c7 0x158454a8b90817b) (w 0x4fc10589930ac6 0x49e05a80e506be 0xc42538bbb01a5 0x1a44093413d80ba))) (q (q (w 0x17602e8031027a 0x3942ad84fd1865 0x49e018805d026e 0x2e4423c84671481) (w 0x17409b80e5024e 0x196423541278062 0x94413f413d94a6 0xc5c0a0c29d0376)) (q (w 0x4f40698bf30482 0x11e423d855f03ba 0x4dc09384390356 0x3941af805d0266) (w 0x1d3202ec0b50062 0x44c12080a50282 0x3941af80a517e6 0x49e01881370266)))) (q (q (q (w 0x11941b7847d0aad 0x34a09ec0e51412 0xbf41794127824e 0x53e03485ae8283) (w 0x19e018813500cd 0xc4033809b11b5 0x4fa033c06700d2 0x49c03380e50522)) (q (w 0xdcc1e7846480cf 0x3941ee8062827f 0x55e01880670242 0x49409f814f07c1) (w 0x55c072803100ce 0x4fc1ed8062827f 0xc407280670242 0x129c54e8c0080cf))) (q (q (w 0x18846d88473026a 0xc452086590ae2 0x34a090c067024e 0x10845e5413f953a) (w 0x144c2e2809b0836 0x19ac43a88831032 0x25cc60e86290cda 0xcc239846b14a6)) (q (w 0x17401880e5094e 0x4845048067024e 0x19e0188067027e 0xc409a846b14a5) (w 0x34a072c3e101ca 0xe9c07285051342 0x2f40508033083e 0xce03381ed0062))))) (q (q (q (q (w 0x6dc54b847f014d 0xe9c0d48991086e 0x304c253841f083a 0x7b4093805d06be) (w 0xc4019809b00ce 0x18a42394033816a 0x1240188033024a 0x2582018c12700ce)) (q (w 0xce05a84a50996 0x17652985730ac9 0xdda033c469004d 0x2d44e1409b816a) (w 0x29e05a894e8143 0x256a05ec0b51511 0x2d44b040e5816a 0x49e05a8b0a8243))) (q (q (w 0x5209fc0b5151d 0x2d40084015816a 0x2e05a800a8023 0x24da0a7c0b51779) (w 0x2d42964157816a 0x6de05a8b5a8357 0x2d120eec0b50a79 0x2d44af420b816a)) (q (w 0x90e05a876a8483 0x344212dc0b518d1 0x2d46cf425d816a 0x9fe05a84da84df) (w 0x172a148c0b51b41 0x2d455442b5816a 0xc5e05a869685e7 0x1bba19cc0b51bed)))) (q (q (q (w 0x2d46f1433f816a 0xe8605a8a9486ef 0xc521d9c0b516a1 0x2d40144315816a) (w 0x91605a82448053 0xfaa0e2c0b50389 0x2d434e43b7816a 0xeee05a868a8773)) (q (w 0x25921e4c0b50d9d 0x2d418443d1816a 0xbc605a82f08613 0x10f21e9c0b5123d) (w 0x2d44a043d5816a 0xf8605a83e287bb 0x3662111c0b50445 0x2d44ce43e3816a))) (q (q (w 0xfb605a8a3887d7 0x57a1f8c0b50849 0x2d4717415f816a 0xb6605a82d887e7) (w 0x2c203ec0b500f9 0x2d419040b1816a 0x2d605a8caa8643 0x379a1fac4d10889)) (q (w 0x53c201cb490062 0xd5c1aa885e880b 0xd5c1aa8286880f 0x13e46c187f8850f) (w 0x104e1ab8355080e 0x1e3a20bc4cf0805 0x10bc05e4419812e 0x6045d587d8883f)))))) (q (q (q (q (q (w 0x13e43fc842582e6 0x10b61ab8355080e 0x298c217c66b1181 0x10d6499889e8863) (w 0x229c5318747050d 0x19ac52088b51182 0x188c1ac835514a6 0x298c52988b4886f)) (q (w 0x108420587050e8a 0xd541a980271632 0x2304201889f06b2 0x18a445184cf0cd6) (w 0x22c430e88bd0c46 0x290421b88ab0c4e 0x144c31944378c46 0x10ac2e684b8887b))) (q (q (w 0x1edc1aa83531156 0x94420c829c8887 0x1894458843710d6 0x106644f884f1146) (w 0x1c7c3ec833512b1 0x104c174817303da 0x221409b8e3d03d2 0x227c52088a704aa)) (q (w 0x104e21b886b0832 0xd641aa84311169 0x1c745378d6d0863 0x221420987f9080e) (w 0x227c52088a704aa 0x294c2414413909e 0x1b7404e841288cb 0x21ac4e5884f08ca)))) (q (q (q (w 0x104e20c889f086e 0x283446082690649 0x1c84342818b0cd6 0x29044538407109e) (w 0x10dc4358255110a 0x228c0138b18864b 0x22c430c8625117a 0x102c4558421064a)) (q (w 0x101c38e87071266 0x2904453835506a6 0x104c2048255110a 0x80c09181e0864b) (w 0x1f644be88a30886 0x280427c8d9b02e6 0xd4c45589330e0a 0x954442835706aa))) (q (q (w 0x1fe42098a41114e 0x78621b886b064a 0x22145208425114d 0x78419287f904aa) (w 0x29bc529843083c3 0xd540f084f90e3a 0x78652088a706ae 0x4cc36e808f1565)) (q (w 0x5cc10381e5197e 0xd5c27c81810fb2 0x1c1450084070ff2 0x104c0f0807f0822) (w 0x2904453835506a6 0x10dc4358255110a 0x22ac143842e811f 0x280452088a7011e))))) (q (q (q (q (w 0x78403f84110e0a 0x23e1aa83530826 0x2a0401a873f095d 0x63c0c686550dba) (w 0x4dc04781930322 0x1e3a01ac43710d6 0x4dc01a81e5040a 0x228a01ac43710d6)) (q (w 0x23c01a81918c42 0x786310808e806b 0x54a101c19f109d 0x221419a89330a7e) (w 0xd541a9889f0406 0x22c40f088a306a2 0xd43ec81ff0c3e 0x23c455843710d6))) (q (q (w 0xce407586dc806b 0x22c401a89cb15ba 0x228c09b808f0c3e 0xd621b886b03c2) (w 0x23a0ffc9d1109d 0x7fc45842038c3e 0x228c09b80350406 0xd621b886b03c2)) (q (w 0x23c0f0c61f1161 0x100c0ab89c083ff 0x1c143a285b88407 0x228c1c5889f1266) (w 0xd641aa83530c42 0x15c416b82511156 0x10dc435808f0b5a 0xb12143c1ff109e)))) (q (q (q (w 0x267c0ea42c59bb2 0x18436e43258d62 0x274208889e8673 0xd4c13e8a0d00fe) (w 0x9f621b886b06aa 0x2ff420182c5180d 0x228c13e843504a2 0x1c2c30b8621117a)) (q (w 0x22ac047835506a6 0x7fc427843710d6 0x267a13ec287116a 0x213c0ff82c584a2) (w 0x90a1abc43710d6 0x2fc4167831109da 0xd5c0ea810713a2 0x7e40478617117a))) (q (q (w 0x94445580350ff2 0x7fc427843710d6 0x9f43588287116a 0x4dc501878e806b) (w 0x133c2af815f140a 0x10dc435808f06a2 0x22f20afc03503da 0x9320ffc08f0c2e)) (q (w 0x1e3a13ec64d0ae2 0x156c2af829d016e 0x15c45d080a105f6 0xd404783510c9a) (w 0x213c21b886b04a2 0x18840af88a2816f 0x1d2c143c6e902a6 0xd441aa88b514c6))))))) (q (q (q (q (q (q (w 0x10dc435808f06b2 0x6460c8808e86af 0x26d4208807f0859 0x227c0a986df13fa) (w 0xd4c0c88bfd02be 0x94401a835106aa 0x57e21b886b109e 0x213c01a8c810f1d)) (q (w 0x1044143870a8323 0x283403f8191113e 0xd4c0af85bd0b76 0x10dc435835106aa) (w 0x1964453884f011e 0x2dc460833706ae 0x23c0f0888503fe 0x133c5e08338816f))) (q (q (w 0x22c445182511c62 0xd4047861f0c42 0x10dc43581ff109e 0x12841c94035816e) (w 0x2040c481d2811f 0xd40848d00816f 0x95432d85708213 0x62612d8b1882bf)) (q (w 0x15720c8c6270091 0x1fc73f41e184b6 0x12c41c1857e83ff 0xf84222428788c2) (w 0x29641a8c1db0673 0x3e622d80f886a7 0x9721aac2050c05 0x74212ec54108f6)))) (q (q (q (w 0x7d43dc43579376 0x5c11043598ff6 0xe4e0c583568443 0xa52203c1f51021) (w 0x124c2a9441184e6 0x34b46b144138e16 0x10965df8a7a8833 0x98620184d704c1)) (q (w 0x844466826302d5 0xd3a131c0f709a2 0x346374868501a2 0x2dea216c4df0765) (w 0x9443ab442f89a2 0x10d61028a348863 0x7de28981f7178d 0xfb221bc4d10959))) (q (q (w 0x14d462743ed885a 0xfb4216c5630abe 0xd433d43ed8422 0x119e01a867c8887) (w 0x1bd2235c03513b5 0xd41b24479806a 0x11ee01a867086cb 0x1d82242c0350ce9)) (q (w 0xd40c24489806a 0x124e01a8b4e830b 0x361a24cc0351ac1 0xd452644a5806a) (w 0x12e601a8b9a8957 0xa3a26dc0350aed 0xd46d5428f806a 0x10a601a842889bf))))) (q (q (q (q (w 0x26fa042c0350109 0xd421344e5806a 0xb1e01a82c6884f 0xb2a039c03500e5) (w 0xc7c1fe4035806a 0x22e16f808a8597 0x1732275c1cd0a4d 0x19c61944ed8a92)) (q (w 0xf2622583c880cf 0x2b7201bc0370595 0xb0a165c4030e7e 0x2ce43538cdb061a) (w 0x35ac13980610612 0x2e3449c8d170ce6 0x290432c83db000e 0xb0e32e8b0501a6))) (q (q (w 0x20ec18183dd03b5 0x36c452043dd83da 0x2741ed8a7b09e3 0x7cc43a43db8586) (w 0x21f443487d51106 0x11cc3108a4083e7 0xb0e06982c307b6 0x7521edc3131c0d)) (q (w 0x1cbc14244f5820e 0x7e440844fb864a 0x187c49144fd920e 0x157412d87a68a0b) (w 0x1f34268896b0766 0x20440f688c3080e 0x204424f837306da 0x7e40588906893f)))) (q (q (q (w 0x1f34053881112d6 0x1e9c461849f080e 0x28e051820a880f 0x101c224810d0719) (w 0x72c25887cd1022 0x290c1c8825309ae 0x220c3a18db9174a 0x2cd2105c009000e)) (q (w 0xa7224fc5730b1a 0x313412785e70cee 0x117443f820a8a43 0x14843a183910962) (w 0x294c5e280a311ae 0x82e13d80d28147 0x34a13dc24f01a5 0x63c488427984f2))) (q (q (w 0x11942bf41a38346 0x93c4f74521825a 0xac12786548a4f 0xa7452985270012) (w 0x19e2127c0d3049e 0x2dbc715452788f6 0x14be0fc87f68a5b 0x1132298c6230091)) (q (w 0x159430a86390c52 0x3084140823f0572 0x2064116866b14a6 0xa06114836b06be) (w 0x41c37983590725 0xae65c98c910dee 0x21b41b5c2d701a5 0xd6c11686230727)))))) (q (q (q (q (q (w 0x294c14145338452 0x8b4299828105ae 0x392140c22906b6 0x1512072c35b06ce) (w 0x134409d42838b8a 0x95229ac9f31c92 0x1bf2140c2810a66 0xf6445f45338c3e)) (q (w 0xd9c31286191346 0x29021b3c6fd06be 0xf6614086fd0c3e 0x14de140892d0df9) (w 0xae433583371379 0x189430f862710da 0x9a429b881d0dfa 0x8a41ec882f0502))) (q (q (w 0x16ac26b8ba48453 0x8a2140c3710252 0x24ec0e84229802e 0xaae1558bf08573) (w 0xd021ecc9fb01a5 0xa3c01a86db045e 0x8be08585130a22 0xe041e086b908d5)) (q (w 0x1c944fe840f081a 0x51c1a7822f0aa2 0x2dc4b781d50216 0x130425e86e90d62) (w 0x2bca0a3c42b19ca 0x144c39e85a309b6 0x139c0a6855106ca 0x51c385872f0eba)))) (q (q (q (w 0x51e21584c1097a 0x5362a889b70bd5 0x35e07880d70d55 0x3c605b810903a1) (w 0x1a62117ce0701a5 0x25140418341890a 0x14921c0c0b712de 0x15b21e0c1290076)) (q (w 0x12ec226440d988a 0x34a1b4c369091e 0x391425644858112 0x135c55744e79cee) (w 0x90401984028a4b 0x1354094803e8067 0x14de1c3809a807f 0x30606083ff0171))) (q (q (w 0x34a29ec1ed03d1 0x4d429e809f813e 0x14f604f81e8826b 0x111400685c90179) (w 0xf601e8ada8a7f 0x26c00583891489 0x2e006807700ea 0x7b42c4856312f1)) (q (w 0x158c52c4389826a 0x4d40f683890a83 0x4d40f685408713 0xecc0df803e8a83) (w 0x2a01fc00d0aba 0xf040b7816901fe 0x4a401f89790076 0x4d40f683890a82))))) (q (q (q (q (w 0x2c2b1883a8017 0x23fa005c13503da 0x14bc447403f9c6a 0x25e401d85c882df) (w 0x7b426880a71076 0x6fe0058135001a 0x7b452c853f0015 0xf409a81bf03b6)) (q (w 0x111426680bd00ee 0x2c0df8a5903b6 0x2e09a800d03da 0xc0c26883b30abd) (w 0x340f6844512f2 0xf600583b5026a 0x29640dfc3e103b5 0x4d4006803d0076))) (q (q (w 0x4d400683508077 0xecc0338e64807b 0x3fc627855f0a52 0x5a4005800d0012) (w 0x7b401e84d10252 0x4a426884e70076 0xec00481ed007a 0xdc4060809a807b)) (q (w 0x4a40b480ff0cce 0x3441d8a590076 0x4d401e81ed12f2 0x7b401780c082d3) (w 0x29640b480a70076 0x4d4006803d12f2 0x296409484b0805f 0x2c7a1b8c135007a)))) (q (q (q (w 0x29640b484d70c32 0x1cfa1c4c135007a 0x2daa1dac66b0c9e 0x159c3b38d33078a) (w 0x1fc01685ab0b32 0x17141a580c10472 0x294c0e1883501fa 0x10840f68469035e)) (q (w 0x135c1d8883b0076 0x132c1e8879d07fe 0xfc003840712f2 0x2c0ab83b50712) (w 0x29c01783710012 0xf452c800d02d2 0x135c58f8593026a 0x4d401e8a5902d2))) (q (q (w 0x1dc2017c255005b 0x1864017803f0e7e 0x4a4004802d0cba 0x29640b484d7163e) (w 0x952016c135007a 0xfc1c884b108d2 0x4a4004865d0c32 0x5a426584d7163e)) (q (w 0x2609a803d14b2 0xb400485930ed1 0x135c0538b1f07fe 0x296441d816902ae) (w 0x3409a800b007a 0x14c2004c1ed000e 0x290430b8b1f077a 0x13440a2400b94b2)))))))) (q (q (q (q (q (q (w 0x1bdc0fa80190072 0x7b4733402d8012 0x4c19c800b0a52 0xfc2016c00b005a) (w 0xbe0ed83030026 0xb40178a1d0ded 0xc0a016c00b0012 0xbe00b81db07e2)) (q (w 0x14a41f083f50abd 0x2c0168017005e 0x1f42af400b83da 0xb6294850b06ba) (w 0x158c291825b03bd 0xbe0b881ed0abe 0x131c05a83b703bd 0x4dc0168171005e))) (q (q (w 0xb60f681e5024a 0xe4017cbfb135d 0x64c38881fb0032 0x27e4004802d034a) (w 0x2b94298402d83da 0xee016845d0012 0x7ec69383f11a79 0x1c4411b82350466)) (q (w 0xf60f689f90012 0xf44cc8df303bd 0xb641f5403d83da 0xf44cc85290dda) (w 0xb41af84570076 0xbc028402d83da 0x2441982010032 0x2c01681ed13f2)))) (q (q (q (w 0xbc0f6890c805f 0x3044419402f8016 0x244c09281e3010e 0x27e4004802f1322) (w 0xbe005802d03da 0x6940c98c1114a9 0x2c4fc802d005e 0x106a005c00903da)) (q (w 0x4944d7402d87a2 0x1032017c9911226 0x34a01dc02f03da 0x7a4622803d9872) (w 0x13b203ec02f03da 0xee01d807d024a 0x2400c81ed1889 0xec03ec1ed121a))) (q (q (w 0x18241d9402f805e 0x2f4216855f004e 0x2d648680188077 0x17c0d680e9085d) (w 0x77c092899703ca 0xbc00581ed00fa 0x314c11b831a80fb 0x20a422d816b0082)) (q (w 0x2412d8b7b08fe 0x134451e81ed1406 0x7b42688563024a 0x185c0b085608183) (w 0x4bc51f81fb0e22 0x133c01c800903da 0x4a64bd80d2824b 0x4960608e59024a))))) (q (q (q (q (w 0xd740f683f90179 0x49404a87bd0ac6 0x7146c5409583da 0x8dc11a823303f6) (w 0x2ccc0f682890012 0x1bf2092c0391c92 0xd6c00b8619142e 0x133c05e84bb06c2)) (q (w 0x30404a843b024a 0xbe03e802f0012 0x3c62982e10091 0x1f401780d303da) (w 0x1f600983e0805f 0x2560008a050a61 0x25203ec02f00fa 0x5d468640c1805e))) (q (q (w 0x123c12d80bd07aa 0x2f621d800903da 0x2f41ac84d11c91 0xf8400b8534817b) (w 0x1f406080bd0012 0x98c64c407d805e 0x240f6811f119a 0x9c2af40bd89a2)) (q (w 0x134400581ed0c46 0x306017807d088a 0x310c382888b0f09 0x11a452987a10f1a) (w 0x12bc25683790892 0x322c06080490256 0x1e5c3c984d1017a 0x2c03e84450606)))) (q (q (q (w 0x13ca03ec421005e 0x1c14500869f0e82 0x11a2060cc43078a 0xdcc1fd83ff0c26) (w 0x3fc1078196824b 0x49404d825d02ea 0x25e441d800903da 0x10fa09aca590256)) (q (w 0x3a40b0c46906e6 0x30441a8a53026a 0x9640b784210cc2 0xd6c1bc879d0016) (w 0x1124017807d0752 0x3a41f941358942 0x5845294169919a 0xd241a3801082c3))) (q (q (w 0xf143828a010fe6 0x1bc0b088351886 0x4d427e8169032e 0x7b422484a11716) (w 0x9644bc883b0842 0xd6c1bc879d0016 0x296409583a90012 0x199209ac02f00fa)) (q (w 0xcdc2e28b670c5e 0x1d443358b1f09fa 0x1c144fe86170eea 0x9640b784211886) (w 0x2c7c1bc879d0016 0x4ac09a84ad09ae 0x586017807d14b2 0x58441a861714a5)))))) (q (q (q (q (w 0x4d425684d7163e 0xbc03e8a590256 0x135c30e8b1e826b 0x3fc107416194b2) (w 0x4d452d804882d3 0x494074846882d7 0x200c0eb84aa824b 0xcdc56f832311f6)) (q (w 0x13bc51d4171878a 0x47c0cb804d02e2 0x28043ba84ad020e 0x1c1422486b10d0a) (w 0x20d462180c10e16 0x13f419b816102d6 0x9640b78a590842 0xbc03e879d0016))) (q (q (w 0x4d4024800906f2 0x4d609a80490d8e 0x2423081d9032d 0x186401f81610092) (w 0x5ae52c84d7163e 0x5c658f8619007d 0x7b4258812502d5 0x296405384cb1076)) (q (w 0x70c4318788824b 0x4940ad811f02aa 0x4d441d800b03da 0x296405383ff02ae) (w 0x12a2092c02f00fa 0x34a0aac62308b2 0x294c41a415780c2 0x70c0b984f9078a)))) (q (q (w 0x7b404480b902a2 0x20ec037879d14b2 0x2ac468f415b92f2 0xa94293416b8e82) (w 0x1a140eb84970546 0x34c0ad87210d62 0x7e40c5883111f6 0x1b1c27e833702d6)) (q (w 0x2c12c85f500ce 0x296438780490f3a 0x5bc0048197009a 0x12a422484af020e) (w 0xbc03e8221024a 0x1c3c0248155026a 0x296409a8221024a 0x33c02f00fa)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,86871888511009),(1,34458297019150210945146923),(2,41210814522697051137196400994398199840),(4,14429511713),(5,120410953170977),(8,98967590600843),(10,98967590600851),(12,80274013634694),(13,37782289436121743336136718),(15,977381185301667894),(16,963857191877664907),(17,127242025229758921382625287),(18,1121523315909451977),(19,995415378846400626),(20,4482892891504940055132043203412104),(22,7822351843439410290830),(23,118209983537185),(24,14161666199),(25,1040449725315358862),(26,16617317561419300461217300369379508230),(27,76170813119897921514856480),(28,123709487775768),(29,557138912068631437175061479581),(30,10671505551),(31,1035951070201561121),(34,9335047883686570516513),(35,1441184320109928477),(36,12214255649),(39,1035951620024877158),(40,123155503128600),(41,932341340871843987),(42,119309226369078),(43,100065826226209),(45,788217349924118560),(46,1099004767009914994),(48,11745411211),(49,932332543839125638),(51,7933041317279408734241),(53,1117019163707097185),(56,1040449174217416819),(57,14315123814493904920648),(62,8302003222001973936161),(66,2877845207782632013830),(69,15436562487),(70,123707273224246),(71,65894464010804413272228039),(72,1040445877024596103),(73,8080493645739030790198),(74,118208104464417),(77,116561924391106),(79,10671480967),(80,1139534415615557826),(81,76170259573439080132739186),(83,977399330331181209),(85,2408728227775945879062373678428570992215564314),(87,34458075608697675058839570),(88,1013428676434567313),(89,8264965599971626868832),(90,5903674262249270280326),(91,10551947481160811274251),(94,557138005152671582097341808673),(96,343041848662144463806124594928179883851835),(100,9187523502580377649304),(101,4611951761044053114905),(104,1072090532096617398152890499104),(105,174),(107,710602367484690443780088840211),(109,100063209275446),(113,616564264862611900152912478359),(114,136354945843395),(119,15435522103),(120,8296213657101981575848109505986585),(122,9335174021314005098704),(124,64987621918987124745617555),(125,66497856869814173953056908),(129,11807051193449007480864),(130,9298276029017134923869),(132,15089589791725851959306),(135,8043465012764586795031),(137,8670902060383414247575),(139,1035945575932190859),(140,119858982183002),(141,9334872206462295826486),(142,100617461899411),(144,977397681265098894),(146,65592158755410912673742881),(147,9187577553475373555912),(148,123705729663121),(154,7933041317280281477153),(158,9187514496482782371991),(159,1121520016837673154),(160,100617260679225),(162,1013430327178403985),(163,1338183563734858697760227699148863162317742094),(164,5829734127279257632800),(165,1139547609419407541),(166,1282428977981034861928598644399261375155879942),(167,1121515618656944322),(169,11806956645352944926752),(171,1360011),(172,1117014218254172342),(174,1445724207648178236),(175,1859771),(176,8265118744349122158625),(177,1008925627570028688),(179,9150625516331157872755),(180,66498779098929819039178891),(182,968375087236817043),(183,1008908581716049953),(184,1117019166458757153),(186,972895731307700371),(187,1121515066753458342),(190,65892213201735360400973883),(191,14362787955),(194,14942272545964605792262),(196,75263934296753965173850257),(200,12214657057),(203,8264852994036614610977),(206,707150362641645626),(207,118210050777247),(209,1134994527674785853),(211,8707705472140105195665),(212,123155504037921),(213,995415927595483293),(218,8043600154838469697559),(219,8302007725051442905245),(220,102816686727334),(221,113811198943371),(222,62871780292669494613074056),(223,68010010327059785514623009),(227,7932937721842857205875),(229,8375610030669062881418),(231,75264229494199290384801945),(237,86871888822305),(238,1139532215182966941),(239,85772108693537),(240,68010194893609404044935313),(243,16643448862),(245,614087780653114179370368262241),(247,136355146809450),(248,9150566931048664883227),(249,5111746643765315411758913308508191),(251,37782510941179011878289440),(254,10588994080701988208666),(255,873778601320824847),(257,8523391175782854901954),(260,571993285735001815661434486886),(261,15772115115),(263,66496713050082214595928203),(271,161631833481222),(272,123158389833761),(273,8302030243050049241230),(274,194621209362531),(275,873790146729820294),(276,107213860454534),(277,873796743799586950),(278,124804368777350),(279,15503655095),(280,5829734127279257419805),(283,873797843311214726),(285,1139547610358931637),(286,67707483562114764608946209),(288,1040449725315334286),(289,98968060395688),(290,810744151738220686),(291,12470512451469814947858),(294,74961924229784845294100595),(295,15772082311),(298,1532018),(299,3579064710502268796942),(300,1008926173902356513),(301,1013426478418247825),(303,109962371203209),(304,8523413693780991352947),(305,68010010214469245141696659),(306,1117019716349010086),(307,940939013525403961419945697309),(310,1121515066753458290),(311,75263934301253165546471581),(316,12550758539),(317,12282290311),(318,76473708716119636024090739),(319,1013430875457790097),(320,8597223188071349166215),(321,37782879934616629288755232),(322,1585320401054588960),(323,8486470658337264525426),(325,8634058125027579117706),(327,15052993577442018426905),(328,9187491972985744785565),(332,11409866894),(335,1013410532143898771),(341,1040432131384664214),(342,1661872248266997774),(343,100617462112370),(345,37782326473739374294351901),(346,1013416579323601041),(347,100617327632498),(348,1860004240370647062),(349,950359589014364275),(350,37782879907591732116840477),(351,1049465171444301974),(353,14698537099),(354,127005875363855),(355,5821299173575732080023232848306202),(357,69823509831548701609443443),(358,128150416794022560659816468),(361,1013406134097363089),(363,1040455772025577647),(372,788217356501565579),(376,76473745605125626037657794),(377,98967590625448),(379,37782289436121743336136726),(381,139104932798630),(385,86871888756769),(387,1116994972370288697),(388,8633913996644156039340),(389,824246153520504977),(391,13023964324822814253135),(394,1121498023584948377),(395,819754099772031091),(396,1013412181545574458),(400,64987289796530653948436616),(402,15975668589028874379286),(403,27506087995559712257204246),(405,14362820723),(408,7490251888470854320262),(413,64986219916900675764797586),(414,14020966716625668972576),(415,68010010394640720778674290),(416,212942008510136900825406062598),(422,1634859997224099901),(424,8302003213752415223841),(425,968380583116996641),(426,968374535870193809),(427,18136064199188913963876374),(428,107212988153889),(433,8634058125027579355278),(434,1769969634775760968),(435,69521536590523082264887430),(436,123709488128120),(437,127008761233591),(442,9187514500331140194418),(443,9187491979034602627275),(445,13893132430),(448,389298149470488493894053819065873750753298),(450,139101912785034),(454,5111707018196975146580953457221654),(457,1040455772025675830),(458,1035941177416278150),(459,8486515704233438339277),(462,12214993011),(463,4746623626894130250691623292198944),(464,1013431426891710658),(467,113813212414094),(469,4746653365566915461945483857084550),(473,1013431425616593053),(475,8302025741648572702865),(476,851283145655648413),(477,1139534413803233425),(478,1121514517198987417),(481,4746653365566915461932288912212102),(483,9187491965288492302489),(484,75264118786712700137881800),(485,517286689366230118061172669833153459150879),(486,827043686533867342118183862342),(488,954878033860771985),(489,9187523507529656582328),(490,9187491965286881665169),(492,15503646862),(493,1121523313090617497),(494,7637825841061336154145),(495,1053955576194228362),(496,1013428126678753425),(497,8302025743848804311234),(498,344407132494845897770919681258654033838232),(499,1630361895557537869),(500,1558330689396105298),(502,1013423728632242329),(503,8523220017003292156018),(504,1013430325701976209),(510,14362820694),(513,127008090284239),(514,9187518998432672481474),(520,788225053686874251),(521,1069686582993754852333218693134),(523,1121523315909517519),(524,6863017558367844589683),(527,71032693914591963844755650),(530,579425761895389517357620773002),(531,1010265462141132823407404638240),(532,1837523629186359375),(536,8523220017003560591474),(538,788217356501598353),(539,1013428127752462486),(542,4612231007314721079328),(544,37782879880570134352855066),(545,1823976541990764550),(546,86871620321313),(547,65289410557456870878118033),(549,9187514500331140137155),(550,14497112150),(552,2535585955985303143781221217329166),(554,118211795427475),(556,118211795902578),(560,118211661160562),(561,1121530462734835865),(562,968387731620257906),(563,1841990940500246534),(564,981901281160478835),(565,1747451636638908488),(566,126458468417626),(567,569518312498392242719450267763),(568,16644489360),(569,14362787926),(570,1013428126947156118),(571,37782510941182860168790047),(572,1837523629186318408),(573,1751918947952836614),(576,69521389070625237620080840),(577,8634044614227690414194),(578,9731956875),(580,36272091640008665385730100),(584,24181431311140196295327758),(585,15089702383366206349318),(587,11585118278274758623263),(588,15053106169082507141192),(589,15637995687),(590,8523364149785433104498),(591,70730536237639808068935794),(594,14351814606019314769930),(604,14351832620417824284678),(610,1121520016703488160),(621,4575283480919710269512),(623,297135835857889432578000748568),(625,968360791773462561),(626,3689785710090689871906),(628,69820078250701754777329724),(629,981886983817388059),(632,15436832950),(634,1288112508703596558),(635,1040432681274695731),(637,433329187750461813825162436630),(638,1135030262003892257),(639,1392806),(642,138553901154419),(643,1135044009322422387),(652,8486488680436113793171),(656,8486470648442263855218),(658,1139547609352282265),(661,13577366647034503503951),(662,512560072930688757814973808778),(664,12214755361),(665,1035908187906162803),(667,8523364152535621886146),(668,126457663111246),(670,87971601760391),(673,128658296979562),(675,1715940181464776736),(677,972895730300936330),(678,37783211989518006096617498),(683,1121530463070650568),(684,104579868404599722252656671),(693,129208120270962),(696,15705333875),(697,15705358563),(698,4427691511732232421410),(700,15503646887),(703,8486470661086043594866),(707,107212852961311),(710,124808731189362),(717,927843784329928762),(724,128108541313192),(727,13892927647),(730,8486475169637500305608),(731,15235178610),(743,12765561280206010277919),(745,16443531378),(751,8560329705974532849870),(756,1139534415279685789),(758,1135035763589070963),(759,136905641074802),(761,9298280537014675341427),(762,8043753311868605218931),(763,8523377665534265466995),(768,29319845736435871566487583),(770,9298280537015010918515),(771,23879015370781403396653070),(772,981902930294153331),(773,972895729294139506),(789,15053083658781287170102),(805,9187519000082476769395),(809,9187460451637516640371),(810,6863013045421294633075),(811,76171514150217021142925427),(815,16644751475),(817,7674606730971398152332),(821,2072690),(823,86441553675610017862246425),(825,8486466158039661658246),(828,213311967100962),(831,224856839192610),(832,3481969),(833,3514655),(834,3547451),(836,6863017558368448749683),(838,3318029),(839,7158142941151014043782),(841,14462787848422581518390),(842,71334740861516985543000203),(845,15436791923),(847,104576031409769848825667615),(848,9187496482082192269426),(849,3416349),(851,16644882547),(856,3547423),(857,126457662562382),(858,14362239079),(859,8486475169637500330190),(861,222108060123170),(864,14362001441),(867,2072631),(868,136353267212366),(869,981897974974726225),(870,3219811),(872,70730278001249820706267283),(873,3383611),(874,3416379),(875,7785363769252576936051),(876,13356005718149586182223),(881,871584747920597216432744775712),(884,3547457),(885,3219787),(891,711649014735487006),(892,76170813119897923394715680),(894,1035908187906162790),(896,569518312461471699435135221875),(897,56826413324833400894414988),(899,3481935),(900,1103501769634365555),(903,972895730301067417),(904,702641815480746012),(906,52896887902249042893193350),(907,824246153520562329),(908,136903694131257),(909,1139547610023633080),(911,3514715),(913,16644489331),(917,1657384043413250121),(920,1053922586415644778),(921,557139818393957665187208216715),(922,76171514150219770190430323),(923,1121523865665069209),(924,3383655),(925,126458870521952),(928,9298167939323516395550),(929,138553901629564),(930,3416427),(932,968391028141899890),(940,29319698112917294823981070),(941,126454307119132),(943,8523413693231168610470),(945,126456320385082),(946,139103657713817),(950,113811936895034),(951,8043618185727237677083),(954,3416445),(956,136355147202666),(960,139099966374054),(961,136354072518746),(968,2072666),(970,16644751504),(977,75263934278737916188688529),(980,827014676003959746272273416246),(982,102266796138554),(989,123157517066336),(996,1035928528602734689),(1007,126458199769116),(1013,15772000271),(1030,37782879876059936380641309),(1034,37782879903082083833348125),(1036,819735405792378934),(1038,837749804301860922),(1039,37782879903081534077534237),(1047,981864992377716826),(1049,1008886590141939808),(1052,4612172457219889520669),(1053,123155906789409),(1055,7932973750639742083210),(1058,1139547610359202005),(1062,824246703410585742),(1064,13893132447),(1068,86446239720617418101612558),(1072,1040449725315375251),(1073,8043618172539877081231),(1075,7674566196924947480715),(1080,927828394523099279),(1087,9298212975317508284491),(1100,67707963312575267686416417),(1111,4612167953620262150173),(1117,126456320933946),(1126,65289927079803932852248712),(1132,136354073329754),(1133,1392782),(1137,69820078250701754777329723),(1138,37783211944481459865608224),(1139,1135026962529263709),(1140,138553901891708),(1153,9298140911124588765262),(1158,87971601817739),(1160,138550948626493),(1161,123155772473377),(1168,114363102224523),(1177,1504255607157899334),(1178,126457729900646),(1181,3383583),(1183,126458871070816),(1186,10551947470165694996502),(1187,116010826260627),(1189,8264979067335235330075),(1192,1585320401054597151),(1193,8486484160886587252763),(1194,37782916774041237999403034),(1195,113809252540446),(1196,129361814882669232803545114),(1198,113809252556943),(1201,1013412181545558074),(1206,16644882646),(1207,10551947470165694996494),(1208,100953275899650753730043978),(1209,16644489303),(1210,16644751542),(1211,16644882614),(1212,123155906691105),(1214,968374535870169230),(1216,1441184869798633497),(1218,118211527385238),(1219,113810057846814),(1220,119310837670039),(1221,2629947),(1222,37782510797050629058805791),(1223,1044962122311065775),(1224,123155772538913),(1226,37783211921946417352228890),(1231,11745411087),(1237,3514721),(1239,87421443293329),(1240,936862532618076299),(1242,3383643),(1246,1134987379708313724),(1248,1040449725382910154),(1251,138555109851260),(1252,136353267761230),(1253,13893034119),(1255,138552827887740),(1256,1040432131183337622),(1257,1360014),(1260,136354475982944),(1262,136353804664890),(1263,136350045757470),(1264,136353804435486),(1265,123709622239385),(1268,720663361889706131),(1269,986407080079843475),(1273,14430003350),(1274,932341340804694166),(1275,136354475720800),(1277,127005875363982),(1278,3383631),(1279,1116979579208007713),(1280,3416411),(1283,1035945575462789254),(1285,1044962120432017583),(1286,1040432130981970062),(1287,123708816728209),(1289,1035930179346415677),(1290,1013428127618302105),(1291,1117019716349272262),(1292,15503745190),(1293,13892722831),(1294,5756041752418271371295),(1297,8523364137141049614489),(1298,13893066891),(1299,15436791990),(1300,61356564428173929672564767),(1301,8486340030308973068315),(1303,1135030266030686301),(1305,3383659),(1309,1711436585058926652),(1312,1794162),(1313,1040455773166362759),(1316,102816082665614),(1317,2213875032012842336282),(1320,4612208495364770857040),(1321,1925234),(1323,136351656902713),(1324,123155906756641),(1325,1925175),(1327,1504255607157866510),(1338,13892837519),(1339,896344759403038889784344436766),(1340,1013428127551529110),(1341,1040449725315760270),(1346,100617059377294),(1349,873796744135131270),(1356,1135035763991093344),(1357,4612208486017445355549),(1361,720663361889640587),(1362,123709555318944),(1365,309521584070553912365539541018),(1371,7600900817820719300686),(1372,4206308040108220506130),(1376,27808651491856696322809878),(1377,7158178969948368552070),(1379,1121520016703504534),(1386,136354878570574),(1394,8080642278820653785222),(1397,1013428676904345745),(1400,29319698112917294823981078),(1401,1657384043480358991),(1402,12987052816778052313120),(1405,1585320401323024416),(1410,13892706443),(1411,136353335009462),(1417,927841585306673206),(1419,544757697290793403921059741836),(1420,1121520017039089872),(1423,1117015863494377505),(1426,7158165463545855164550),(1428,104576695564622343550132250),(1432,309517351944682983435171766286),(1433,10671497359),(1438,579421832554398342737652990090),(1446,1269899),(1449,2213861508018545573910),(1450,100953275899579284265820174),(1451,3984965138268276998214),(1454,968361891486376071),(1459,1657393389530579024),(1460,4612203982417885093917),(1467,113811668459574),(1472,118761684885575),(1476,1558361475721682970),(1477,65288746528717261354746001),(1479,1121523315976626377),(1481,107214665932886),(1486,4206308054402073018419),(1487,1121523315238314134),(1488,127008761258150),(1489,3579064710502537543712),(1490,1040450275608019079),(1491,29319845686869884500394006),(1495,1657393389329047629),(1498,1040450275608092807),(1500,37782916796570231252451357),(1507,1441220604195176480),(1508,1121520016703463627),(1511,1013430876330262673),(1515,104881067035472992015745050),(1516,127005338452137),(1523,8486470663288824971398),(1526,100617059156103),(1528,1040432681274695830),(1534,1040455773166624934),(1546,113808983597131),(1549,127008761045127),(1550,119861130215514),(1555,56826413423925238221193362),(1556,810742502202261534),(1557,8523413693231168536710),(1558,1053944579802652841),(1560,127008760971335),(1562,824250002012627091),(1563,968370137823658119),(1568,9150566928848098377817),(1569,12322906976431257542726),(1570,968361891486474387),(1573,7932924197847889428614),(1574,968374537145409671),(1575,1013426478418354370),(1576,9187577554024525258919),(1581,56826413423925238221193367),(1583,571983612963129055019895357466),(1584,9298172442926029996188),(1586,65289927304997658451706002),(1587,6457072074813548388382),(1590,1053944579131539622),(1597,15638143161),(1599,1121523315976298665),(1600,1013423729169260689),(1601,76473561164692741804105885),(1605,117112015798416),(1608,6752183951195412414550),(1609,64986515114354246910296094),(1611,66498483964537087903039633),(1614,129203220455454),(1619,896308694488260742),(1625,1067481767030939814),(1627,8486470661086043488339),(1630,37782879903088682245521440),(1631,824246703410618515),(1637,828762947488833683),(1639,824246703410593945),(1640,58639691477383589835980938),(1641,58639654547857848767987850),(1645,1121523862846480534),(1647,109413756493959),(1648,8671005660219421614219),(1649,7637780809464249835658),(1652,7600846779573194645648),(1653,128103306305670),(1654,7674777876003038527624),(1674,136903225057464),(1677,1040432681274720431),(1679,86869069873182),(1680,8523364137141049614495),(1685,927840490828922958),(1689,8265123242997524987979),(1693,1008905284121591904),(1699,1035926881885814886),(1703,1842027227270045730),(1707,100063209406518),(1709,87971601793163),(1713,6863017558368784269427),(1714,13578388964699202461728),(1718,129206509232267),(1719,8523413693231168536719),(1722,87421711687819),(1738,309514329630138465305336471574),(1742,114857251076358489888112700),(1746,136354878177310),(1750,100066162270238),(1752,15436529779),(1754,136354073067610),(1755,708177872841491411418101317646),(1756,138555109589116),(1757,128658296430698),(1759,136351925583930),(1765,126458468679770),(1770,136354878406714),(1782,117658348314654),(1784,128658297241706),(1786,824246703410520199),(1793,8043618171438351753274),(1795,127005942538415),(1796,138553901154425),(1798,129204361732238),(1801,32342344752912630836101149),(1802,981871590654828571),(1803,708171221535739103332985470998),(1821,113811735830663),(1822,7932924206644854997131),(1827,1597584),(1828,14497276099),(1829,74960558977053760920043654),(1836,123709555343393),(1841,74961924229789240857280646),(1855,873778601589293190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575820 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x494033811f095d 0x1f41108a59026a 0x4ac3a44067805e 0xfc313861f00ae) (w 0x10cc1e880a70806 0xbc52c89790442 0x4c1f6405780ce 0xc0c05e80090032)) (q (w 0x19c21c802f088a 0xc4254405780ae 0x25e2018ca790706 0x19e0f68445142a) (w 0x219a03ec0571cb1 0x5c2092c197047a 0x12b209ac02f00fa 0x25c05f415588c2))) (q (q (w 0x26c03b81ed01a6 0x19c11084d50996 0x4d4268883b00ae 0xd640df4135805e) (w 0xbc033813514b2 0xd641a8406780ae 0x56e017813594b2 0x12bc1ca83af0185)) (q (w 0x5c6017817082d7 0x1bc0a8c1510185 0x5c4268855c835f 0x19c0ad86a7004e) (w 0x19e02b800b03da 0x16a432483130321 0x7b40de80410086 0xfc4bc883b14b2)))) (q (q (q (w 0x65c08f815482b7 0x135c004802702b6 0x5560f684c514b2 0x20ec32981dd0e69) (w 0x131452c84d70442 0x14c20adc15503da 0xc840b8c7010256 0x56c240836d0086)) (q (w 0x25e441d800902aa 0x7b42628a5909ae 0x55600481708087 0x11545f3844708dd) (w 0x240aa811f01ee 0x296426b89791076 0x26c0748c9682ab 0x47c07b8455095a))) (q (q (w 0x554329812501d3 0x8844bc883b0012 0x13140218a5909ae 0xbc02b806703da) (w 0x7b409241558016 0x3a2092c9791076 0x2fa0adc11f050e 0x1bc107817190c6)) (q (w 0x5ac0f681ae8323 0x65c092806f0322 0x24021815502b6 0x8844bc883b0016) (w 0x15c2628a5909ae 0x10e033802f03da 0x2b4033c9d10a61 0x7b425680eb017e))))) (q (q (q (q (w 0x3c02180570012 0x30a056c02f023e 0x122061c1ed02ca 0x30c0698bf102c2) (w 0xfdc1018027015a 0x2c1d9809b00ee 0x47c00b8057005e 0x111a056c04308aa)) (q (w 0x187402440c389aa 0x34a075c0d307de 0x39c58f80eb00ce 0x3a40e184d109ae) (w 0x30c04d80ad00ee 0x47c00b802f03da 0x19e07b804308aa 0x98c23a8ca71199))) (q (q (w 0x7b4033897909a2 0x138c08f802f0012 0x1952033c02f023e 0x1c3c18986490936) (w 0x73c29840ad8256 0x22450640c38c0a 0xa9c13480d30092 0x2c7c2fd8aab132a)) (q (w 0x9644bc818b0186 0x14340048067032e 0x77427e816f066e 0x2c20180270bee) (w 0x20ec021848f089a 0x36b2061c02f00fa 0x185c58f8605039e 0x9c2fb81dd0186)))) (q (q (q (w 0x123c226800b0806 0xbc03e883b0086 0xc4c0e786488187 0x7b40b881c281cf) (w 0x65c037800b00ae 0x25e441d800900ce 0x3a6061802f00fa 0x1bc02b81ed02a1)) (q (w 0x25e40048067032e 0xbc03e883b01d2 0xa3434a80be81d7 0xe1c04d86630022) (w 0x15c0f680eb095e 0x1bc021848f089a 0x25e40048067032e 0x3a407f80fd0186))) (q (q (w 0x10e017807d1076 0x30c02181711131 0x20ec4bc819700de 0x2c00481ed00fa) (w 0x2e0338057005e 0x240338485032d 0xbc00584d112f2 0x25e40cb806f017e)) (q (w 0x19c00584d11076 0x15c017800903da 0x954005c02f026a 0x3f41a181c0805f) (w 0x135c30b8b1e8087 0x4ac23484ad00af 0x70407f8c270cba 0x1c0c0cb819904ee)))))) (q (q (q (q (q (w 0x7b411f8075068a 0x20ec52c800b0012 0xba033c02f12f2 0x2e2a02bca5900ae) (w 0x25e402b85310256 0x6640218011005e 0x7b40058a591076 0x104014401180ce)) (q (w 0x3dc02181c3002a 0x440cb8195023e 0x2964005800903da 0x19c11089791076) (w 0x5415880f88023 0x3dc22380410136 0x29c1908195023e 0x440378077032e))) (q (q (w 0x20ec4bc822100ce 0x2c00481ed14b2 0xa62c387fa8023 0x7b422a825b0ac5) (w 0xbe268848f089a 0xbc37b80b11439 0x1344004848f089a 0x2f42b1402f8022)) (q (w 0x134401783030032 0x4d4008800903da 0x25432e803a8013 0xd4c2688563154a) (w 0x4c008800b03da 0x67c06940098012 0x2600580090023 0x2074005c05b01a5)))) (q (q (q (w 0x2d746228d751032 0x441aa82050012 0x2441c78b3c805f 0x14c069403b800e) (w 0x117c09784ac8083 0x15e08389588087 0x34a02dc27101a5 0x92406940679a36)) (q (w 0x73423b814880df 0x1f615580d280eb 0x2392048c94b11d5 0x75204ac4b70bf6) (w 0x41c15c40a78d62 0xcd40a98c5f0dbe 0x18a443a40b18fc6 0x1f5440f887c817b))) (q (q (w 0x34a061c86f10d2 0x156425640e998be 0x27da075c05510fa 0x22046dc8337087a) (w 0x223c594889681ef 0x3f60838c5e81f3 0x13da07fc8710ca9 0x1b5417b849705fa)) (q (w 0xcdc07e89450d52 0x47e06980fd8316 0x8b404e83631419 0x2d4a04ece3b05ae) (w 0x272092c4eb1222 0x226a04ec38b093a 0x9f406941358c2e 0x3f430b892e82a3))))) (q (q (q (q (w 0x47c483415581a6 0x1e0c0a8815482b7 0x27ea09ac723026a 0x28320a8c0d3012e) (w 0x93404b85710b7e 0x1e920aac0d31902 0x100c1fe416182a2 0x100c1c5841e82cb)) (q (w 0x4d4004865e82d7 0x5be15a89fe826b 0x1cba0a8c15112f1 0x9920b8c6e3064a) (w 0x6465f889d10b6e 0x4ac0b8419f84a2 0x34c128819f020e 0x5c6444888f13ba))) (q (q (w 0x12440cfc2c501a5 0x249a0d7c18b078a 0x241421581af14a6 0x6bc26d41bd91aa) (w 0x3654287863515e6 0x10ac57d828515ea 0x24ec39286ad0d02 0x19ac48341bf928a)) (q (w 0x6fc4568153066e 0x6f44a2893b0dbe 0x127c34741bf82e2 0x2fc44e88265056e) (w 0x27cc06982510387 0x41c30d83fd14a6 0x6f60b881bd037e 0x54c19b866b11ad)))) (q (q (q (w 0x25ba0dfc8a10dbe 0x6fc49d81c5833e 0x4120b8c171037a 0x62c4fb8ba70cd6) (w 0xe6c14241059b7e 0x26d438387251886 0x1c4c123869f0e3a 0x204252846700e6)) (q (w 0xf1430084910a1e 0x294c08a8111124e 0x24544218881020a 0x27244fb842b12e6) (w 0x11e2082cdbf0316 0x18dc25f8b531a9e 0x2e9c578850f0a22 0x33c05741118316))) (q (q (w 0x1c9434f828515ea 0x2be354893b1402 0x24cc19987070599 0xde406680c70cfe) (w 0x12fc257838108f2 0x12cc31886370986 0x143c08881070c3a 0x31e21586010a22)) (q (w 0xde44da85590961 0x31c1428ba30e4a 0xf143008511015e 0x4440838a5310fa) (w 0x41430e8877102e 0x25d44b98dbf0856 0x2be0b889f71392 0x70a063cc4109f5))))))) (q (q (q (q (q (q (w 0x294c12880c70256 0x41c0c840c79152 0x36d40698251018e 0x2bc46388eb11b2) (w 0x288c18340af826a 0xf8409240c785fa 0x221c33580c70f1a 0x31e0698135015e)) (q (w 0x30b42c684370639 0x2fc415589d104ca 0x446069810584a2 0x294c4ee80c7020e) (w 0x1e9a063c135015e 0x271c0a9891107c2 0x94407e866b1432 0x34c0638135015e))) (q (q (w 0x31c0e2893b0dbe 0x4e4030882e818f 0x294c12881050262 0x2bc06388d901a6) (w 0x11c3f64061826a 0x36e41dd83e114ae 0x25d449d81fd0dbe 0x782023c881117e)) (q (w 0x41c4f182150e92 0x11c33789450f96 0x25d445f88810f4a 0x22bc44140478316) (w 0x187404687d50cd6 0x5646df83c5008e 0x1840f78db51392 0x11e09a80af14a6)))) (q (q (q (w 0x294a030c09d01a5 0x584023409d826a 0x186c03083fc815f 0x11c09a809d015e) (w 0x1094007813a813b 0x25c01d82410066 0x734238800f81a6 0x285c2b58975160e)) (q (w 0x4d44ba8b070806 0x5ba019c09d008e 0x186c4ec8795117e 0x73400080090d82) (w 0xce019813503f2 0xee12880ff13f5 0x11e211851f0aa1 0xc1433f828f084d))) (q (q (w 0x1964019409d808e 0x31e25386d6815f 0x2bc07fc57102cd 0x106459240af8e46) (w 0x7f40e8410584a2 0xcc0578a40824b 0x2be0bc8b528067 0x111208ac11503a9)) (q (w 0x4d60f683ed179e 0x19e20acc1c70f91 0x5860c584b911da 0x1aa0acc15901a5) (w 0xf2c24b416f9396 0x1b8436989b50eea 0x34a0b8c3370dbe 0x171c2ea419183d6))))) (q (q (q (q (w 0x5741a741bd87ce 0x6fe01986a682bb 0x24ba0e1cbed01a5 0x19aa0e2c1bf0cd6) (w 0x119c38941cf837e 0x73c70441d7848e 0x120e2c033038a 0x41c0e84005839a)) (q (w 0x125c1608002839f 0x25141ab86a90daa 0xe0c5833705ee 0x2ae20ecc68312b1) (w 0x125c5e380cd819a 0x1aa449d86d50dbe 0x78e0df8a5283c3 0xcdc21e861911fd))) (q (q (w 0x6160c286ba83cb 0x1f9a0f5c0331ba9 0x20e40f7c79f07c2 0x23c445983c50b8a) (w 0xcc464041f58c32 0x1e7c069895d1c76 0x7940fa8ad50906 0x1430c88b311e2)) (q (w 0x71401981eb0ef2 0xcc4b681bf03c6 0x6fc520803312ee 0x6fe16381d2800b) (w 0xbe415782490485 0x305456041c585ea 0x25b20f1c5131b2a 0x1600280090066)))) (q (q (q (w 0x34a019c00912d9 0x188c02a41e5931e 0x944674803a83d7 0x7d6069839d039a) (w 0x34aa0fcc571131d 0x224256883f0856 0x15c416b89fb018e 0x39240a5864d04a2)) (q (w 0x7d43118b1301a6 0x320a0fdc0050b4e 0x2c46b18cb30c76 0x223c2d2864d04a2) (w 0x52c06985a71a76 0x7ec3dd80911c92 0x15c43af40b1800a 0xcaa0a5c64d04a2))) (q (q (w 0x94417d40b18162 0x2c400281fb81a6 0x7e2058c0b103d6 0x2c605880d30c9a) (w 0x1eec0fcc6231625 0x20fc63640b18162 0x16740638089095a 0x19341288571053a)) (q (w 0x7ec101c0d31c92 0x52e0a580d283f7 0x188c3b741fb83f6 0x114c15480d6840b) (w 0xd423d80f10cfe 0x534288807308f2 0x51c25e80810106 0x46c24840738982)))))) (q (q (q (q (q (w 0xe6c32687a881af 0x143c288870709be 0x3c64a28ba70d5a 0x3142c884111031) (w 0x3c40838341095e 0x35c03f80810106 0x1ecc2928281062e 0x18b4311881700e6)) (q (w 0x46e2d3848f0b06 0x21da0a3c27505e5 0x1934075414d8c46 0x188c3928107136a) (w 0x53408d895115e2 0x7ec3d682050232 0x8e4125878081d7 0x83e0fd87ac8237))) (q (q (w 0xd0425680c50e11 0x2bc2062c48f020e 0x20404180c501e2 0x18b4064814301ae) (w 0x205c4398641091e 0x8140a6811b0c46 0x2c40fd80eb041e 0x21ba058c00503ea)) (q (w 0x7d40fd80b10c46 0x7ec3dd80d3000a 0x7ec0f5800503ea 0x2c6195800503ea) (w 0x240c19b817102a5 0x316450888911ae 0x23aa064c6cb0856 0x1ed206bc88f02b6)))) (q (q (q (w 0x2ebc33f83db051e 0x18b42ba881b1122 0x51a075c81b0b06 0x225c7038297061a) (w 0x9442cf85a716ce 0x27ec03f825681e3 0x3ac0788a0b06f2 0x1a043ba833d01a6)) (q (w 0x1cbc39487270dd2 0x223444e85130aa2 0x46e162875881d7 0x12cc03980e70f99) (w 0x3f448c88470236 0x62c24785830c5a 0x20c0ea40fd81a6 0x4260c384930212))) (q (q (w 0xa3c08481cf18bd 0x23b441680e70f7e 0x254402380d30966 0x1b7c373893b1356) (w 0x22a447c833702a6 0x231a073c0eb01fa 0x39c19540c5818a 0x31606b80c9018a)) (q (w 0x2e22064c6231105 0x15439284ad136a 0x188c1fe8551020e 0x62c23b85131b2a) (w 0x3ae17f816081cf 0x1eb406480e70231 0x2c406287bb03f2 0x47c46b40b1800a))))) (q (q (q (q (w 0x316365859b0856 0x1ba43ba833d0cfd 0x18ac2a8872f0e4e 0x206c44e85130292) (w 0x1431681cd1122 0x24a2064c2df0b06 0x235c52981af023e 0xf32064c0c9023e)) (q (w 0xd941cd83a316ce 0x12e40e840e78dd6 0x12d424a808308d6 0x147407386930826) (w 0x26ac4a88551008e 0x1ba449d89fd0d02 0x54c36f86e50dce 0x23b446388f9066e))) (q (q (w 0x32444688a9105a 0x18b416f80d7018a 0x14058866b0b06 0xb942a38d9c808f) (w 0x62c0fe894514a6 0x10ac48188d7066e 0x31658986cb0b36 0x452064c33d0309)) (q (w 0x294c07c40d78106 0x26d43ba80d70192 0x1c9439386e90d62 0x21a428985510e5e) (w 0x224440d889d1112 0x144c2208d568193 0x62c441886f066e 0x7dc1728d9481cf)))) (q (q (q (w 0xe345c0840a81f3 0x12cc3838a5310fe 0x62c4a28af10d5a 0xde406040fd81f2) (w 0x135c25684af0892 0x294c08689290f9a 0x3e40e680fd020e 0x3e446b80f9139e)) (q (w 0x19ac06280c901ce 0x20c01187548183 0x5841cd83a51aca 0x260417f82e309be) (w 0x11e2011c337178e 0x1a0406b8d650926 0x8c36f86e51276 0x35c075402392a2))) (q (q (w 0x1cbc37486b1178e 0x147c28e81250046 0x294c47985c5073e 0x23b441680050c5a) (w 0xa52011c48f111a 0x17e4134808918a2 0x11840ae898d105e 0x34c3cb82e505ce)) (q (w 0x17145d284ad095e 0x294c0da88f309ae 0x21cc0028023020e 0x23e460e888d066e) (w 0x19ac06280c1118e 0x8e02380050162 0x125a060c1fd1289 0xb941738bc71316)))))))) (q (q (q (q (q (q (q (w 0x24448388750182 0x11c011888f11d6 0x5b2011c0b10cd6 0x4c42bf4047861a) (w 0x137c1cc83948163 0x1412060c035095e 0x26ac02b40c58c9a 0x144c2158afb1b2a)) (q (w 0x62c06280c9866e 0x32da062c6b30ec6 0x26d44a2869f020e 0x21142fa40d79276) (w 0x1cc26f8399072a 0x35c39282850966 0xf14300850f0a22 0x36ec48488370856))) (q (q (w 0x62c247862d0c3e 0xf14289860080e7 0x1cc491842b01cf 0x143b1861f1b76) (w 0x31406981c70d66 0x1ce011869b0046 0x8c039861f11e1 0x1ac45aa81d480e7)) (q (w 0x31639289fd0e5e 0x294a075c47711d1 0x161418740f980e6 0x227428982830aa2) (w 0x22242cd88970cd6 0x1c1c4b840fd912a 0x25141c686ad0892 0x42408380c08213)))) (q (q (q (w 0x35c39282850966 0x28c4238919091e 0x143c28880810106 0x21fc21586010922) (w 0x19ac064818b1252 0x34c07e818b0c5a 0x251406684968183 0x1ba43588685178e)) (q (w 0x240c19b8a3b0efa 0x19ac46888cb11ae 0x30607e82df0182 0x3041fe866b01d5) (w 0x1401180f901fa 0x2a1412240c180e6 0xb2424440c99c1a 0x1b7c3328d65178e))) (q (q (w 0x1ab449d87750d02 0xcdc0ea80c50d52 0x1ce42d8858a819b 0x2d5c3ae875101a2) (w 0x16841be872b043e 0x12e4221846b0d7e 0x137a06bc183030e 0x3143a8810b1aca)) (q (w 0x95c25989fd019a 0x123c041837f14be 0x4ac04e87be818b 0x2d4c49d81d90e4a) (w 0xcdc476882d03a2 0xe6466f8394813b 0x12bc3df84df0626 0x20414284b3006a))))) (q (q (q (q (w 0x7644ac81d31356 0x31406b809d020e 0xe7c2e2851f0a3a 0x123c33588f9066e) (w 0x231c44682df0c5a 0x23c441688ed0d96 0x372c0028a5311e6 0xd601180730182)) (q (w 0x2a1469d830d0389 0x25bc069807f1c1a 0x241c001810703c2 0x142d6861f0cd6) (w 0x8c47f888f05be 0xe01a88eb11f6 0x1aa436a8b9d092d 0xb7c4a282f7064e))) (q (q (w 0x1a7c06781d680e7 0x25bc05b871f0106 0x1cc08381e112b2 0x241c19b84410a2e) (w 0x23ec41882df0cd6 0x34cc47588c9091e 0x20e31283fc8103 0xc480873b0102)) (q (w 0xd444788ff0122 0x8c6d840038046 0x20652980358006 0x14e43a18b1301cd) (w 0x22ec33580ef0a86 0x8c040803508da 0x8c001893f0006 0xab2011c6590007)))) (q (q (q (w 0x263c16b80f106f2 0x193c44e819f01a6 0x222400280230ae2 0x34a01ac0030b36) (w 0xd4520408187b6 0x193c00140358006 0x12b435884f4813b 0x95c20784b30e16)) (q (w 0x31c4cf80b78856 0x15c412882d706f2 0x316063859c8183 0xcac01180c101a5) (w 0x14742ff84e48047 0x167c6ce866516ce 0x1b944c787750d02 0x17140a980d30dc2))) (q (q (w 0x234432788d7066e 0x228446586590ae2 0xd40018023104a 0x6fa011c0031482) (w 0x242441b87e71456 0x13242da4035839a 0x336c12240c188ae 0x142c25182bf04e6)) (q (w 0xf5c32b8a850536 0x2240cd80c10136 0x17fc182815c8113 0x1264056867f0f8a) (w 0x226044839909a6 0x222060c3110d11 0x205465e87e70a1a 0x193c49183370b8a)))))) (q (q (q (q (q (w 0x1bf432c8dbb0f3e 0x14643b18005038e 0x187c41b89090006 0x1a6c06980230856) (w 0x22601186b30046 0x8c044861f1165 0x10a2011c0031482 0x17f42ff8b670cfe)) (q (w 0x2a644c786650b3e 0x20c432c89010ae2 0x1b843ba88c911f6 0xcdc0a986e50d02) (w 0x223c001864f120e 0x1cec0698023115a 0x8e0018a410046 0x27cc72484d70275))) (q (q (w 0x15c2044c00d002e 0x5a41ef40c78cb2 0x12b428586d10276 0x3360d5809b08ae) (w 0x1dd45e387190cc9 0x14ac3ae87530dd2 0x171419b85f30b3e 0x7cc04980cd06e6)) (q (w 0x2e3c521865910fa 0x2c4c3c580d3018e 0x21bc43480551106 0x8c044809d0006) (w 0xcac31181cd000a 0x24e011800309e2 0x24c001ca410005 0x146c2ee82b2813b)))) (q (q (q (w 0x115c29b40c79536 0x822066c4ad095e 0xdec2c184030992 0x270404b8162819f) (w 0x39204bc40314f6 0x6d405340d786c2 0x1d642a9818b0e5e 0x1f6c294850a814f)) (q (w 0x5cc0c581791152 0xa72072c35d06be 0x14e05280530a5a 0x29602a862102c9) (w 0x34a073c22d1cc5 0x94c06940eb84ea 0x26604c80d281e3 0x34a07cc29301a5))) (q (q (w 0x313406940fd97b2 0x42e64080d28213 0x34a086c9f501a5 0x334c069411599a2) (w 0x46e67180d28233 0x34a092cced01a5 0x348406941438786 0x53664980d2828f)) (q (w 0x34a0adca8501a5 0x35b4069415d9492 0x58e38a80d282c3 0x34a0b2ce3d01a5) (w 0x31fc069416999c2 0x5c652180d282db 0x34a0bcc24501a5 0x274406941838772))))) (q (q (q (q (w 0x61e18480d2830b 0x34a089c11301a5 0x306c069419b98ce 0x6ae0e580d2833f) (w 0x34a0d7c2d301a5 0x2b0c06941b5986e 0x71619d80d2837f 0x34a0ddc1bb01a5)) (q (w 0xba406940b38166 0x69e0d380d28397 0x34a0e6c43101a5 0xf7406941cf886a) (w 0x28e05180d283a7 0x34a01dc03b01a5 0x30406940c98192 0x75e67480d28183))) (q (q (w 0x34a082c10501a5 0x25c069405380a6 0x34e0e380d2812f 0x71e00680130451) (w 0x18a40ecc0090d81 0x7ce6d88a5283d7 0x274a063cb69018d 0x6344f441f594ea)) (q (w 0x7e613485ae83ef 0x20fbc1f71225 0x7b42f4855f008a 0x11611185608003) (w 0x194c0a788450135 0x111450781da83f7 0x4fe00084e1027e 0x4fc00084e106b1)))) (q (q (q (w 0x4fe017878c8003 0x4d2102c21307a9 0x274a09ac1ed04de 0x2842ad4209813e) (w 0x223c04987f6841f 0x6860d0810c8427 0x25e202835d012d 0xd841ae81c70b81)) (q (w 0x4d609a81d2838f 0x5c1ae810b0031 0x4d609a800d0026 0x6a20e9c09d111d) (w 0x2ccc0f6803d03ee 0x13243b68120807b 0x36fc0e984030716 0xb7c45d862908e6))) (q (q (w 0xe2c1d380968243 0x2904446409794ea 0x4fc48841d389d2 0x1fdc04b888903a6) (w 0x2274311888f0242 0x36fc52d88970d8e 0xb7c45d862908e6 0x13ac7018440812f)) (q (w 0x296c44b89631222 0x1fda090c88d113a 0x9c2af81210632 0x105c2678a411112) (w 0x22ec6df8473012e 0x188c16f86c70c52 0x64c0e7409783d6 0x4fe26b84028243))))))) (q (q (q (q (q (q (w 0x79a0c9c00f0f09 0x3c3d341cf800a 0x204404e838b1482 0x1e5a0e9c2df14b6) (w 0x108447389c11452 0x3c259807f014e 0xe2c2018a41074e 0x296c04e813f080a)) (q (w 0x22404586c70c46 0x73c16f862908e6 0x64a007c0970016 0x188c52d838b1482) (w 0xb7c31484730116 0x1d0204ec0970016 0x1ff4053ccbd1482 0xcdc0078d1f013a))) (q (q (w 0x22c363862303a6 0x18a423980970016 0x244065400f85be 0x188c09f87c11482) (w 0x1b1c48381cf012e 0x2c07788030006 0xb7c00780bd08e6 0x3e0f580970c46)) (q (w 0xb94191898b0205 0x7443c2408b85ce 0x38543d381fd0116 0x1b1c13f82111222) (w 0x9c267855f0016 0x25c0778a41082e 0xb7c314847306d2 0x73c311800f0c5a)))) (q (q (q (w 0x24ec33787968117 0xe418081030dbe 0x18a42398a410116 0x1b1c311800f05be) (w 0x25c0058785012e 0x2b1c06c8c648123 0x96c2f78459091a 0x9c2ad808b0122)) (q (w 0xda45208417099e 0x2c31480ef08e6 0x188c16f81cf0c5a 0x2e0f5800f012e) (w 0x2c3fa816f1005 0x70c031400f800a 0x72c0868a75031a 0x23fc30c89048117))) (q (q (w 0x2464bb89cb00d6 0x25e0028c9d101d 0x11cc441809510e5 0x154201864d0cb2) (w 0x2c43488751102 0x24404b8a7507b2 0x15c40b38722812b 0x274a04ac091012a)) (q (w 0x1fd42bc8097930e 0x27600280910016 0x19ac52080f710e5 0xf64005809510d2) (w 0x246048809d14ea 0x11c22887eb0029 0x202447886fd066e 0x1be430f88951246))))) (q (q (q (q (w 0x19644e5864d0182 0x1cec6d8809102c2 0x46c18680c8812b 0x25453a8db102c2) (w 0xf4409240958122 0x77403d8b170436 0x7ec1de804b06e6 0x8ec06089cb0ca6)) (q (w 0x1e7a04ec3490c9e 0x145401a807f02c6 0x351c04e82190fce 0x225445988ff1012) (w 0x1e4434d861f0eca 0x36c406089cb0476 0xb43cf40358122 0x27ac264814f079e))) (q (q (w 0x22cc4e582c31cfe 0x1a6c30f89350bda 0x36c404a8091006a 0xf4403c8124805b) (w 0x22c1b9804b043a 0x7ec1de865303d2 0x5e442889cb026e 0x193c0608a750476)) (q (w 0x19cc03488da806b 0x193c01a804b8286 0x39fa01aca751396 0x29d416181190342) (w 0xd42f6806990a2 0x2546d889cb005a 0xd6335802d8122 0x173a03cc02d14a5)))) (q (q (q (w 0x26d4042849701aa 0x1dcc135801d0d0a 0x28ec4aa896f0efa 0x1dbc0f1851303c2) (w 0x21f427885c510e6 0x205c016840900f2 0xcdc3fa887510ee 0x2c43480351106)) (q (w 0x61a00ec00b16ee 0x120c73f80358376 0x272c52086a106f6 0x24401680790ae6) (w 0x19ac52086f9003a 0x120c37c4085805a 0x2c1450d80188117 0x290403c808b012b))) (q (q (w 0x744e5866b010a 0x3443be401d805a 0xcdc2e285130cd2 0x19ac6ab82691106) (w 0x21d452088730b5e 0xb4005886910ee 0x2d340314079803a 0x272c53a846512fa)) (q (w 0x21401a8142810b 0x1a452985730d42 0xb400e80791396 0x2c052401d8122) (w 0xcaa03cc01d005b 0x13fa042c57117fa 0x25400a808b81d6 0x2c14082830d0af2)))))) (q (q (q (q (q (w 0x286406089cb07b2 0x24400e80790af2 0x7403c8579010a 0x10141b680ce80f3) (w 0x27603c866a810b 0x36a05ec00b0f15 0x286c04283fd00ea 0x21d404e8883017a)) (q (w 0x24400e807910da 0x9a406840758016 0x144c51d877d0b5e 0x29044418873066e) (w 0x21f403a87f50cd6 0x21a443b887514a6 0x223203ac0790016 0x1d2042c89d0292))) (q (q (w 0x40a048c01d07b2 0x41c0ea893b0dbe 0xadc033818505fa 0x1fc50d8785012a) (w 0xff44e580850122 0x19ac5298a4100c2 0x7d400e807500f2 0x7600e80750af2)) (q (w 0x1ac40180411065 0x1244e581ed000a 0x322020c01d0016 0x29640cb8a1b023a) (w 0x7a2030c9cb12f2 0x5a4030803d0226 0x74024800903da 0x45c6ad40618016)))) (q (q (q (w 0x7b4020800f00cf 0xfa007c01d0012 0x14a020c0090d6a 0x14e00481ed00ce) (w 0x19e46d83ab0515 0x290435081790376 0x25e450d815b0082 0x18400780530ae6)) (q (w 0x7402489cb0012 0x544024400f8016 0xf44e940418016 0x12400785790082) (w 0x195a007c00b003a 0x76267865302ea 0x93c0b085330d36 0x7cc353864d0cb2))) (q (q (w 0x1a6a01eca53001e 0xefc08540418012 0x13c423688390f16 0x1f5433588830b8a) (w 0x21a443e8db1011a 0x186005800f007a 0x281a035c0350709 0x106c035836d1792)) (q (w 0x3c11d82f1083a 0x1ae1bd803d1396 0x1d6098845f158d 0x122c17582ef01d9) (w 0x141c2d4855707a6 0x140c280855b07c6 0x19cc1cb83770a12 0xb0c4e98e7f00ea))))) (q (q (q (q (w 0x272c1bd806b0bda 0x1ae00780c1007a 0x133c32982f1041d 0x193c34d862d06d2) (w 0x1a6a03cc6a7001e 0x1e42f6809500ea 0x272c00786a700d6 0x3692035c03d00c2)) (q (w 0x24843994075800a 0x39fc1f18c4f0136 0x133c24183750062 0x184035803d1396) (w 0xc61bd800f00ea 0x272c018803500cd 0xf42b98a410d42 0xc6030806b00ea))) (q (q (w 0x8ac11381410035 0x20bc4ab881d137a 0x19ac4e583690906 0x2c1403f8a410c5a) (w 0x1d452080310df2 0x184035866b007a 0xcfc4d8401b801e 0x2144232813700c6)) (q (w 0x6c53a80690096 0x3c03089cb00d6 0x286c022401b807a 0x4d400287850872) (w 0x3c00d81ed00a6 0x113c0c080aa8037 0x193402a88731106 0x5ac1fe8a530cb2)))) (q (q (q (w 0x1f5443688690036 0xc6005800f011a 0x10e41bb83a10ab5 0x8c43c588730216) (w 0xff4016866b1106 0x1fd40028417004a 0x2343ea886d0036 0x6a016c00b001e)) (q (w 0x255201ac00b014a 0x17140c0851b03f2 0x19ac520888310e6 0xc443e802d006a) (w 0x21a404687d5066a 0x1e12016c00f0016 0x3c0028a5302aa 0x43a018c01b005a))) (q (q (w 0x30a201ac1d512de 0x24ec01a803d8116 0xc343c681030dbe 0x2c1408282fd0626) (w 0xf64060807f1436 0x93c018865914a6 0x3c0b583fd0c9a 0x6c01685791432)) (q (w 0xc453a83d88063 0x25a018c02d0036 0xb401ac579000a 0x85c2b140458036) (w 0x414189863f036e 0x79450d8b05082a 0x28642b883d906d6 0xb401889cb0af2))))))))) (q (q (q (q (q (q (q (q (w 0x6c0078045004a 0xc608f8796804b 0xf6450d87850f4e 0x94520866b010a) (w 0x3c022841707fa 0x15e40fa802d0036 0xd2012c01b005a 0x94024800f026a)) (q (w 0x15e40fa801b0016 0x2c00d80250092 0x20cc6ba87e2801f 0xc4c1e3401b8352) (w 0xe00187f4804b 0x2c3fa809310e9 0x19643a0402d801e 0x54c37389ab15f6))) (q (q (w 0x204419b861f1012 0x8c3fd87fd1006 0xb4326800f0426 0x3c0058002806b) (w 0xd601a8a528007 0x277c0b3815907f9 0x2a2c0a64045901e 0x15e406980c5095a)) (q (w 0x8bc0ab863f1bda 0x187c404857903ca 0x200c3fd8571008a 0xb400780350046) (w 0xc0078022805b 0xcdc0534003805a 0x200c405866b1022 0xd400187f70ffa)))) (q (q (q (w 0x1b22001c02d001e 0x12c4259837904ae 0xf6436b807f095a 0x3c0c881370af2) (w 0x8e00187230cbe 0x1f52016c27b0411 0x31c3c583fd005e 0x196444188730c42)) (q (w 0xd600588690c9a 0x384c3ea802f0f15 0x2f401780c2808b 0xc007800b1106) (w 0xbc0228790805f 0xd443e886f10d2 0xcac0058003001e 0xe541b785f2806b))) (q (q (w 0x1163268137095e 0x5cc17e89470389 0x26ac3748959178e 0x11425982850e5e) (w 0x187c44a8923066e 0x2f9c15f86d70d66 0x8c32680c1001e 0xd4001813701a6)) (q (w 0x1f40458242808b 0x3040228579030a 0xd400181370046 0xd543cf40458656) (w 0x12e4788e130eb6 0x4dc28c8ae50389 0x36ec025889480a7 0x1b5c02986b30c3e))))) (q (q (q (q (w 0x34c007804517ce 0x12e01a8003026e 0x794062863f0959 0x4dc0258579028e) (w 0x15c401180350006 0x48c4d74023808a 0x8e011832a806b 0x19542bc80530e01)) (q (w 0x11600780d3026e 0xcac00588750166 0xba011c0030046 0xbe0118a530cd6) (w 0x324422483e902c9 0x12e09b848f17ce 0x2bec39289b5005a 0x222444e888d0a26))) (q (q (w 0x231a016c521001e 0x1c7c4d5804b15f6 0x68c0b98a2f12b2 0x3c64881650396) (w 0x292a025c137091e 0x5cc150833705fa 0x6d408480a3022a 0x19ac016804b000e)) (q (w 0x123c5c985211482 0xb60018023005e 0xf6404f80991921 0xbc09b802d039a) (w 0xb60018023091e 0x220a017c66b1105 0x2904335887311c6 0x21bc529887d144e)))) (q (q (q (w 0x8c007800b10d2 0x16dc6b7404b805a 0x14e2bc83d9030a 0x1e7a030c02314a5) (w 0x10ac5dc87df0242 0x23a444a88cf0b8a 0xff400786251be2 0xc011802d0cd6)) (q (w 0x144c65e406380c2 0x372c44a88cf066e 0x18c3128df111d2 0x19ac1fe800f00c2) (w 0x8aa030c023005a 0xf640c2809f0132 0x30ac0ab81aa80c7 0x2864031813300cf))) (q (q (w 0x12c0308579039a 0x8c001800f005a 0xb404188fe805b 0x1f8c1aa87988097) (w 0x240454c8d331072 0x23ac335890714a6 0x3c447804b1482 0x2c01688750006)) (q (w 0x55c419404b8046 0x7342bc80630266 0xb443a8003115a 0xe02580230016) (w 0xe541d480f50be5 0x2b1c15f84af08ae 0x3cc0d94023899e 0x6f41cc847900da)))))) (q (q (q (q (q (w 0x1a342cf85a90bc6 0x1aec33f86490646 0x1a8c36a87450d02 0x1aa435682fd060a) (w 0x284c3f38e1716a6 0x112c26783e11456 0x242441b88951012 0xb63cf8003001e)) (q (w 0x187c37e891d009a 0xe401181070cb2 0x133c06089eb015a 0x3c3538db101a6) (w 0x284c5eb40238006 0x2c64286853b0b9e 0x116c23783a90be6 0xafc38084af0892))) (q (q (w 0xc267800f158e 0x12e4a988f1112a 0x2472030c0c703dd 0x184491864d005a) (w 0x4ac37e8039009a 0x23c402581070262 0x8c30f8809112a 0x36c406080d30896)) (q (w 0x1a6c3538003001e 0x81c14f80b48047 0x1a6c09b804e805b 0xc005861f10f6) (w 0xe652080238046 0x12e1ba80270311 0x14026c78b144e 0xc005886d0fea)))) (q (q (q (w 0x13e01c8023001e 0xf1438f805700e5 0x1e6c3d0818b0d3e 0x1e4c19b87850f2e) (w 0x1e9c35b84490f1a 0x112c025866b1632 0x294c00784cf004e 0x13c01c80230006)) (q (w 0x15e03a8083009f 0x14027866b006d 0xe402b8809112a 0x4cc29e40378046) (w 0xa7c4868e4b009f 0x6b40da4057840e 0x1862478b931c96 0x15c0308b4d02c9))) (q (q (w 0x25b424785211726 0xdc011800312ee 0x21b402640618072 0x8c00780030016) (w 0xa62026c0610072 0x19463080b904be 0x6bc106803500b2 0x20c37e40658132)) (q (w 0xa7c486804f1896 0x6d46254069840e 0x1f7c13388e880d7 0x1e340358dcb1be2) (w 0x1b8436989b50eea 0xbf40d7834f0dbe 0x19ac4888115035a 0x294c01b803900d2))))) (q (q (q (q (w 0x1ae0018023009a 0x18941fe804b0f19 0xe52025c00f112a 0x4dc58c84af130a) (w 0x233a036c4cf004e 0x23a4039c62502fa 0x19403683fd1be2 0x3c335804b000e)) (q (w 0x134529803700d2 0xc011803900c2 0x23a40948072800f 0x2c409683fd1be2) (w 0x19ac025800700d6 0xe401b800f00d2 0x184011804d14a6 0x5c1b340078006))) (q (q (w 0x1c011c00d0026 0x274a003c003001e 0x1c01bc5791666 0xbec101814a8073) (w 0x3c10289110cd6 0x12e00380030af2 0x39a01dc1d70075 0x4c409c857902ae)) (q (w 0x1fd430b8c9d0222 0xc005880f13c2 0x220a026c007000a 0xcd443e8873101a) (w 0x1f545298a410cd6 0x21a4046886f0e46 0x3a2030c00f0016 0x196409b833503e2)))) (q (q (q (w 0x3fc32f889b0fda 0x13402b80070c2e 0x4dc3ca40658006 0xe403281cd00c6) (w 0x134003800300c2 0x21cc06388828073 0x2c62026c6590c9a 0x2e7c06683a10876)) (q (w 0x1f54026886880c3 0x1b42026c00b011a 0xe8409d8b190876 0xf92030c3f100c2) (w 0x2c6412d871b0c1a 0x31c44183bb0142 0x5c45c7806110e6 0xff4026857102da))) (q (q (w 0xe400780550c42 0x2343ea8869000e 0xaf2026c00b0006 0x19ac3668883044a) (w 0x18b42c1848f0d26 0xba02ac08d0faa 0x21cc02a83fd0462 0x134529887d1482)) (q (w 0x21bc3fa87d50f16 0xe4007800b011a 0xf2017c0070006 0x54c36f893b10b2) (w 0x1fc06082050096 0x15e4267817713a6 0x18841fe8659000e 0xec0018039005e))))))) (q (q (q (q (q (q (w 0x1c0178579001e 0x207405787108077 0x81402584850336 0x4c40eb80390006) (w 0x15c40628ac7020e 0x358c17e89d30076 0xff426780d302ee 0xc01c800f0c42)) (q (w 0xee003802f0af2 0x96c22c85ef0919 0xef41368b190202 0x3c26780270c16) (w 0x8c43e74027840a 0x1fc0ea8db71002 0xff402983d9020e 0x54c36f893b004e))) (q (q (w 0x290400782050096 0x1c01d866b0072 0x2002013c003005e 0x1b7c519803114ee) (w 0x1e3419b879302a6 0x1a4c36687a7044a 0x160c007800b091e 0xe45208a530c5a)) (q (w 0xbc003803b0cd6 0x118c0104031804e 0xac6b780a90ba6 0x9c018805307b2) (w 0x3c01785790076 0x860018039000e 0x20640d281af0f15 0x2ed40058043008a)))) (q (q (q (w 0xff40018039099e 0x9e01080070c42 0x4bc015cb4d0359 0xff409481af040a) (w 0x1b5c563402f8c42 0xbc05e81370af2 0xff40108007004e 0x9e00180390c42)) (q (w 0x83457583a10abd 0x2904070802a805f 0xeda015c129035e 0xbc26c84dd0742) (w 0xe4102802a805f 0xae01380210006 0x220a018c0271481 0x2344378d5702fa))) (q (q (w 0xe6007800b10d2 0x18c099813700cd 0x19ac01c8579039a 0x9c0158031001e) (w 0xe01080070006 0xc1b0835b0725 0x2782001c00b000e 0x1e00280030012)) (q (w 0x1a010c0330005 0xc0248021006e 0x48c03140278016 0x244c0d48cbf0057) (w 0x2c001804903da 0xc60138021000e 0x15c61a802b03bd 0x9c01881ed0af2))))) (q (q (q (q (w 0xc02480070042 0x189401f40078016 0x1e8a010c00303b2 0x1384231827f090e) (w 0x84013c3d503b6 0xc024800703da 0x2a9404d40218016 0x13841898c8b1a2a)) (q (w 0x25e418184450522 0x12400381ed001e 0x82015c00b0006 0x12452c802b0102) (w 0x9c003800b0006 0x12400381ed0056 0x2c92010c00b0006 0x333c4268ccb00be))) (q (q (w 0x80400d40278626 0x1444c881b10616 0x6e0f68df5004e 0x1c5c0c783130229) (w 0x6c48981a9197e 0x6e005804903da 0xc015c62103b1 0x136412d80ba8063)) (q (w 0xce321864519d6 0xcc2f7825b017d 0x2c940438aa300b2 0x9e6fa80271996) (w 0xce2f7863d0f45 0x4a409e82ed00b9 0x2401880270066 0x6c0058049005e)))) (q (q (q (w 0xc0f680070042 0x840058049006e 0xb402440098006 0x7b4027801b0016) (w 0x8400580490012 0x940ef80070006 0x1c010801b0012 0x2c001804903da)) (q (w 0x22dc2e181c6800f 0x1084286854d14a2 0x17e42cf88c31152 0x40a285630abe) (w 0x39427084630e6e 0xa41ac8019000a 0x1240f682210ff6 0x2284443800b0006))) (q (q (w 0x3400b800f0026 0x8c4564001800e 0xd6c1b0836b0402 0x472380350f72) (w 0xc0058049001e 0xe18f8001800e 0x2002c65b0001 0xac400040078cba)) (q (w 0x2e1a180008013 0x2006c20b0001 0xcb4000400f8332 0x5e0ca80008027) (w 0x200cc6510001 0x954000401b865e 0x8e19480008043 0x2012c05b0001)))))) (q (q (q (q (q (w 0xd14000402784f2 0xe001819c8053 0x2016ca250001 0x574000402f98b6) (w 0xce55b80008063 0x201ac1830001 0x6fc00040378372 0x4600880008073)) (q (w 0x201dc0710001 0x57c000403d834e 0x66138000807f 0x10e188806f006d) (w 0x8da022cdb10041 0x82024c00f002e 0xb4592404b8d4e 0xb64e5830d008e))) (q (q (w 0x351c3cf8a1b0061 0x10c34d861f005a 0xbcc1868036805b 0xde021802501f2) (w 0xb6022802d0095 0x1b644da85e109e5 0x32f457d834d0e4a 0x23c449183c50a26)) (q (w 0x6430f86b31b76 0x1cec002802d000e 0x82016c0210082 0x11bc35b40418d36) (w 0x11f409340478c12 0x133c30486b7008e 0x18141d685f4808f 0x11c1e48b1906de)))) (q (q (q (w 0x10544e94047899e 0x192456384a905de 0x1cd42d487091632 0x133c00e8653024e) (w 0x10400c80430042 0x1140258007005a 0x64023869a803b 0xb40258021000e)) (q (w 0x1c8c010401d803a 0x2ff407c8362805b 0x8ba020c00d0716 0xb401f857904ca) (w 0x1040bf402d803a 0x342b8801d000e 0x18e406f82dc8083 0x5fc00484af0962))) (q (q (w 0x15c40b682f30b2a 0xb40118025001a 0x12840764043803a 0x190c32482db0bbe) (w 0xbcc00480430b22 0xb4006857102da 0x5fa021c025003a 0x1c2ca86390bea)) (q (w 0x15c40b682f30c22 0xb4012801d001a 0x16444c48648808b 0x10c06c82dd008a) (w 0x5b417980230012 0xb4012801d0ae2 0x12ba021c00d0082 0x17ca022c59518f6))))) (q (q (q (q (w 0x116c0228591011e 0x152a022c64b01da 0x38a023c59518f6 0x11cc02280470b22) (w 0x10c18a82d50c42 0x1c0048019004e 0x342b8816d05e6 0x1040168025003a)) (q (w 0x21d4141886e8013 0x1434311887d1106 0x64102807701f6 0x342b8816d05e6) (w 0x96012801d005a 0x21cc3ea8b3110dd 0x188c6d6887d1106 0x7e311801e8087))) (q (q (w 0x21d2021c00d0085 0x36b422d886f016e 0x814012809b0c46 0xde403f80a90086) (w 0x16744e98c2b0b3e 0x10400485971742 0x6401380070046 0xb400685710072)) (q (w 0x17642a64009803a 0xaf428d817b0047 0x220c43987d510de 0x67c00e402590fa) (w 0x22006c00d0ae2 0x26009800d0056 0x3616582610275 0x5fc00e801f0805)))) (q (q (q (w 0x7e00f86448027 0x86a000c0350001 0x7040e48401007a 0x135c0a784cf00f6) (w 0x5fc014802d095a 0x6c01782bb01ba 0x3f400080150052 0xc2000c009003a)) (q (w 0x1f544378b3100fe 0xc5c43e888310e6 0x3f400ac6231b5a 0x7400c8001000a) (w 0x600980070012 0x6c16882cf003d 0x24000802d0016 0x188c0128dac8003))) (q (q (w 0x1c00980050002 0x218400640018032 0x142b8800702fe 0x181a005c001003a) (w 0x1cc40ff83c51862 0xc01982270dee 0x5cc00e8017001e 0x142b880fd002a)) (q (w 0x1c005801d0032 0xaf2001c0090002 0x1f54437851b0046 0x36b443e888310e6) (w 0xc02480050c46 0x40b9800b000e 0x3c427f40018032 0xc01580008007)))))))) (q (q (w 0x6010801d0012 0x15e44e9803709fd 0x600e802d0002 0x7400080110075) (w 0xe1ad80018042 0x41b5808901ad 0x2292002c003007e 0x1443680078c52)) (q (w 0xfc001800106d6 0x21b40088006800b 0xfc000800506d6 0x187c01040038006) (w 0x80031166 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h56 h59 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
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
  have u120 := (R u56 Z2859 56)
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575820 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3971,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z796 32),(R u98 Z1948 98),Z2977⟩,⟨⟨Z315,Z4048,Z315,Z315⟩,Z1074,(R u98 Z2154 98),Z3335⟩,⟨⟨(R Z506 u66 66),Z4136,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u32 Z1400 32),(R u125 Z2310 125),Z3670⟩,⟨Z628,Z1770,(R u98 (R u82 Z2587 82) 98),(R Z3895 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3991,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 (R u1 Z836 1) 18),Z2011,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z344,Z4080,Z344,Z344⟩,Z1235,Z2198,Z3451⟩,⟨⟨Z543,Z4156,Z543,Z543⟩,(R (R Z1469 u31 31) u61 61),Z2345,Z3741⟩,⟨Z657,(R u34 Z1810 34),(R u56 Z2653 56),(R Z3913 u8 8)⟩⟩,⟨⟨⟨Z184,Z4012,Z184,Z184⟩,(R u82 Z912 82),(R Z2060 u120 120),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z404 u88 88),Z4101,(R Z404 u88 88),(R Z404 u88 88)⟩,(R u18 Z1290 18),Z2241,Z3521⟩,⟨Z564,(R Z1525 u22 22),Z2376,Z3800⟩,⟨Z718,Z1854,(R Z2749 u119 119),Z3931⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4029 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1000 82),Z2106,Z3177⟩,⟨⟨(R u65 Z443 65),Z4118,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u59 Z1345 59),Z2268,Z3615⟩,⟨Z607,(R u98 (R u65 Z1695 65) 98),(R (R Z2485 u111 111) u128 128),Z3848⟩,⟨(R Z771 u95 95),Z1903,(R u59 Z2926 59),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3975,(R u65 Z25 65),(R u65 Z25 65)⟩,Z808,Z1958,Z2994⟩,⟨⟨Z329,Z4053,Z329,Z329⟩,(R u82 Z1109 82),(R u98 Z2161 98),Z3343⟩,⟨⟨Z513,Z4141,Z513,Z513⟩,(R Z1418 u20 20),(R u125 Z2322 125),Z3686⟩,⟨Z633,Z1781,(R u59 Z2608 59),(R (R Z3900 u8 8) u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3995,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 (R u65 Z862 65) 82),(R u56 Z2017 56),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z348,Z4084,Z348,Z348⟩,Z1254,(R (R Z2217 u111 111) u123 123),Z3462⟩,⟨⟨Z547,Z4161,Z547,Z547⟩,(R u125 Z1482 125),Z2359,Z3761⟩,⟨Z667,(R u98 Z1826 98),(R Z2696 u120 120),Z3918⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4016,(R Z190 u66 66),(R Z190 u66 66)⟩,Z948,Z2064,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4105,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1303 18),Z2252,Z3559⟩,⟨Z586,Z1546,Z2435,Z3808⟩,⟨Z722,Z1868,(R u56 Z2767 56),Z3937⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4034,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1023,Z2115,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4123,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1362 u31 31),Z2275,Z3619⟩,⟨Z613,(R u98 Z1731 98),Z2512,Z3856⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1910 34),(R u125 Z2944 125),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3980,(R u65 Z29 65),(R u65 Z29 65)⟩,Z816,(R (R Z1984 u47 47) u55 55),Z3007⟩,⟨⟨Z333,Z4057,Z333,Z333⟩,(R Z1126 u88 88),(R u59 Z2173 59),Z3385⟩,⟨⟨Z524,Z4147,Z524,Z524⟩,Z1429,Z2331,Z3704⟩,⟨Z647,Z1792,Z2630,(R Z3905 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3999,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2039,(R u59 Z3074 59)⟩,⟨⟨Z383,Z4091,Z383,Z383⟩,Z1267,(R (R Z2222 u111 111) u123 123),Z3467⟩,⟨Z554,Z1500,Z2364,Z3765⟩,⟨Z671,(R u98 Z1836 98),Z2719,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4021 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,Z961,Z2077,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u1 Z423 1),Z4109,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1323 82),Z2256,Z3582⟩,⟨Z593,Z1659,(R (R Z2459 u47 47) u64 64),Z3826⟩,⟨(R (R Z747 u31 31) u47 47),Z1881,(R Z2802 u120 120),Z3942⟩⟩,⟨⟨⟨Z281,Z4039,Z281,Z281⟩,Z1051,(R u34 Z2125 34),Z3317⟩,⟨⟨Z462,Z4127,Z462,Z462⟩,Z1381,Z2294,Z3635⟩,⟨Z617,(R u98 Z1737 98),Z2539,Z3868⟩,⟨(R u32 Z780 32),(R u34 Z1918 34),(R u125 Z2956 125),Z3962⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3984,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z826 u96 96),(R Z2006 u111 111),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z340,Z4062,Z340,Z340⟩,(R (R Z1178 u88 88) u119 119),Z2185,Z3424⟩,⟨⟨Z536,Z4151,Z536,Z536⟩,(R Z1441 u96 96),Z2337,Z3733⟩,⟨Z652,Z1799,(R Z2644 u123 123),(R Z3909 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u20 20),Z4006,(R (R (R Z164 u2 2) u8 8) u20 20),(R (R (R Z164 u2 2) u8 8) u20 20)⟩,(R u82 Z906 82),Z2046,Z3111⟩,⟨⟨(R Z400 u88 88),Z4097,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1282,Z2230,Z3493⟩,⟨Z558,Z1507,Z2370,Z3784⟩,⟨Z701,(R u98 Z1840 98),(R (R Z2726 u55 55) u61 61),Z3927⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4025 u23 23),(R u65 Z225 65),(R u65 Z225 65)⟩,Z967,Z2093,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u65 Z434 65),Z4114,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1331 82),Z2261,Z3596⟩,⟨Z599,(R u34 (R u1 Z1669 1) 34),Z2476,Z3830⟩,⟨Z751,Z1892,(R u59 Z2914 59),Z3947⟩⟩,⟨⟨⟨Z289,Z4043,Z289,Z289⟩,Z1063,(R u98 Z2145 98),Z3323⟩,⟨⟨Z489,Z4132,Z489,Z489⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3644⟩,⟨Z621,Z1746,(R u34 (R u18 Z2561 18) 34),Z3877⟩,⟨(R u32 Z787 32),(R u98 Z1938 98),Z2965,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3972,(R u1 Z12 1),(R u1 Z12 1)⟩,Z804,(R u98 Z1949 98),Z2978⟩,⟨⟨Z318,Z4049,Z318,Z318⟩,Z1075,(R u98 Z2157 98),Z3337⟩,⟨⟨(R Z509 u66 66),Z4138,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1401 32),(R u125 Z2319 125),Z3680⟩,⟨Z630,Z1777,Z2594,(R Z3896 u8 8)⟩⟩,⟨⟨⟨Z113,Z3992,Z113,Z113⟩,(R u18 (R u1 Z838 1) 18),Z2013,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z345,Z4081,Z345,Z345⟩,Z1236,Z2200,Z3452⟩,⟨⟨Z544,Z4157,Z544,Z544⟩,(R (R Z1470 u31 31) u61 61),Z2356,Z3756⟩,⟨Z658,(R u34 Z1813 34),(R Z2671 u20 20),(R Z3915 u8 8)⟩⟩,⟨⟨⟨Z185,Z4013,Z185,Z185⟩,(R u82 Z914 82),(R Z2061 u120 120),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z405 u88 88),Z4102,(R Z405 u88 88),(R Z405 u88 88)⟩,(R u18 Z1296 18),Z2242,Z3524⟩,⟨Z565,Z1532,Z2378,Z3801⟩,⟨Z719,Z1855,Z2753,Z3933⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4031 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1010 82),Z2111,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4119,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u59 Z1350 59),Z2269,Z3616⟩,⟨Z608,(R u34 Z1720 34),(R (R Z2486 u111 111) u128 128),Z3849⟩,⟨(R Z772 u111 111),Z1904,(R u59 Z2927 59),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3976,(R u65 Z26 65),(R u65 Z26 65)⟩,Z810,(R (R Z1979 u47 47) u55 55),Z2995⟩,⟨⟨Z330,Z4054,Z330,Z330⟩,(R u82 Z1119 82),(R u98 Z2163 98),Z3359⟩,⟨⟨Z517,Z4142,Z517,Z517⟩,Z1423,(R Z2324 u111 111),Z3688⟩,⟨Z634,Z1789,(R Z2617 u55 55),(R Z3901 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3996,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R u65 Z864 65) 82),(R u56 Z2019 56),(R u59 Z3042 59)⟩,⟨⟨Z349,Z4085,Z349,Z349⟩,Z1259,(R Z2218 u111 111),Z3463⟩,⟨⟨Z548,Z4165,Z548,Z548⟩,(R u125 Z1491 125),Z2361,Z3762⟩,⟨Z668,(R u98 Z1827 98),(R Z2699 u120 120),Z3919⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4017 u23 23),(R Z191 u66 66),(R Z191 u66 66)⟩,Z950,Z2065,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u1 Z414 1),Z4106,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1305 18),Z2253,Z3560⟩,⟨Z587,(R Z1548 u96 96),Z2446,Z3809⟩,⟨Z723,Z1875,(R Z2778 u22 22),Z3938⟩⟩,⟨⟨⟨Z244,Z4036,Z244,Z244⟩,Z1043,Z2116,(R u125 Z3209 125)⟩,⟨⟨(R u65 Z452 65),Z4124,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1369,Z2276,Z3620⟩,⟨Z614,(R u98 Z1732 98),Z2525,Z3857⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1911 34),(R u125 Z2945 125),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3981 u23 23),(R u65 Z30 65),(R u65 Z30 65)⟩,Z818,Z1988,Z3016⟩,⟨⟨Z334,Z4058,Z334,Z334⟩,Z1167,(R u59 Z2178 59),Z3405⟩,⟨⟨Z525,Z4148,Z525,Z525⟩,Z1430,Z2332,Z3706⟩,⟨Z648,Z1794,Z2636,(R Z3906 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z901 82),Z2041,(R u59 Z3075 59)⟩,⟨⟨Z384,Z4092,Z384,Z384⟩,Z1273,Z2223,Z3488⟩,⟨Z555,(R u32 Z1501 32),Z2367,Z3767⟩,⟨Z692,(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),Z3923⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4022 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,Z962,Z2083,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u1 Z424 1),Z4111,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1325 82),Z2257,Z3589⟩,⟨Z594,(R u34 (R u1 Z1663 1) 34),(R (R Z2460 u47 47) u64 64),Z3827⟩,⟨(R (R Z748 u31 31) u47 47),Z1882,(R Z2805 u120 120),(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z282,Z4040,Z282,Z282⟩,Z1052,(R u34 Z2126 34),Z3318⟩,⟨⟨Z472,Z4128,Z472,Z472⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3639⟩,⟨Z618,(R u98 Z1739 98),(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨Z781,(R u34 Z1922 34),(R u125 Z2957 125),(R Z3963 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3985,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z828 u96 96),(R (R Z2008 u111 111) u119 119),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z341,Z4063,Z341,Z341⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u59 Z2186 59),Z3427⟩,⟨⟨Z539,Z4152,Z539,Z539⟩,(R Z1442 u96 96),Z2339,Z3735⟩,⟨Z653,(R u34 Z1801 34),(R (R Z2645 u119 119) u123 123),(R Z3910 u8 8)⟩⟩,⟨⟨⟨Z172,Z4007,Z172,Z172⟩,(R u82 Z907 82),Z2052,Z3112⟩,⟨⟨Z401,Z4098,Z401,Z401⟩,Z1285,Z2232,Z3495⟩,⟨Z559,Z1510,Z2371,Z3793⟩,⟨Z704,(R u98 Z1841 98),(R u125 Z2743 125),Z3928⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4026 u23 23),(R u65 Z226 65),(R u65 Z226 65)⟩,Z969,Z2094,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u65 Z437 65),Z4115,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1334 82),Z2262,Z3604⟩,⟨Z600,(R u98 (R u65 Z1689 65) 98),(R (R Z2482 u111 111) u128 128),Z3831⟩,⟨Z752,Z1893,(R u59 Z2915 59),Z3948⟩⟩,⟨⟨⟨Z293,Z4044,Z293,Z293⟩,Z1064,(R u98 Z2148 98),Z3325⟩,⟨⟨Z491,Z4133,Z491,Z491⟩,(R (R Z1393 u95 95) u123 123),Z2307,Z3651⟩,⟨Z622,Z1751,(R u98 (R u82 Z2577 82) 98),Z3878⟩,⟨(R u32 Z789 32),(R u98 Z1942 98),Z2966,Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3973,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z805,(R u98 Z1950 98),Z2989⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4051,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,(R u82 Z1107 82),(R u98 Z2158 98),Z3339⟩,⟨⟨(R Z510 u66 66),Z4139,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1406 32),Z2320,Z3682⟩,⟨Z631,Z1778,(R u59 Z2596 59),(R Z3897 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3993,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z840 1) 18),(R u56 Z2014 56),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z346,Z4082,Z346,Z346⟩,Z1247,Z2205,Z3458⟩,⟨⟨Z545,Z4159,Z545,Z545⟩,(R (R Z1471 u31 31) u61 61),Z2357,Z3758⟩,⟨Z659,(R u34 Z1814 34),Z2681,(R Z3916 u8 8)⟩⟩,⟨⟨⟨Z187,Z4014,Z187,Z187⟩,(R u82 (R Z916 u66 66) 82),(R Z2062 u120 120),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z406,Z4103,Z406,Z406⟩,(R u18 Z1299 18),Z2247,Z3553⟩,⟨Z568,Z1534,Z2379,Z3803⟩,⟨Z720,Z1866,(R u56 Z2755 56),Z3934⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4032 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1011 82),Z2112,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4121,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u59 Z1351 59),Z2271,Z3617⟩,⟨Z611,(R u34 (R Z1729 u2 2) 34),(R Z2487 u128 128),Z3852⟩,⟨(R (R Z773 u95 95) u111 111),Z1905,(R u59 Z2928 59),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3978,(R u65 Z27 65),(R u65 Z27 65)⟩,Z812,(R (R Z1982 u47 47) u55 55),Z3003⟩,⟨⟨Z331,Z4055,Z331,Z331⟩,(R u82 Z1120 82),Z2166,Z3378⟩,⟨⟨Z518,Z4143,Z518,Z518⟩,Z1424,Z2329,Z3697⟩,⟨Z645,Z1790,Z2623,(R Z3902 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3997,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z866 65) 82),(R u56 Z2025 56),Z3071⟩,⟨⟨Z352,Z4086,Z352,Z352⟩,Z1264,(R (R Z2219 u111 111) u123 123),Z3464⟩,⟨⟨Z550,Z4166,Z550,Z550⟩,(R u125 Z1493 125),Z2362,Z3763⟩,⟨Z669,(R u98 Z1828 98),Z2700,Z3920⟩⟩,⟨⟨⟨Z194,(R Z4018 u23 23),Z194,Z194⟩,Z952,Z2070,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨(R u1 Z420 1),Z4107,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1311,Z2254,Z3568⟩,⟨Z588,(R u32 (R u24 Z1620 24) 32),(R (R Z2456 u47 47) u64 64),Z3813⟩,⟨Z724,Z1877,Z2799,Z3939⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u22 22),Z4037,(R (R (R Z270 u2 2) u8 8) u22 22),(R (R (R Z270 u2 2) u8 8) u22 22)⟩,(R (R Z1044 u22 22) u23 23),Z2117,(R u125 Z3210 125)⟩,⟨⟨Z455,Z4125,Z455,Z455⟩,Z1370,Z2281,Z3632⟩,⟨Z615,(R u98 Z1735 98),Z2537,Z3861⟩,⟨Z777,(R u34 Z1916 34),Z2948,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3982 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,Z821,Z1991,Z3017⟩,⟨⟨Z335,Z4059,Z335,Z335⟩,(R (R Z1176 u88 88) u95 95),(R u59 Z2180 59),Z3417⟩,⟨⟨Z529,Z4149,Z529,Z529⟩,Z1436,Z2333,Z3719⟩,⟨Z650,Z1795,(R (R Z2641 u119 119) u123 123),(R Z3907 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z902 82),Z2042,(R u59 Z3079 59)⟩,⟨⟨Z386,Z4093,Z386,Z386⟩,Z1274,Z2228,Z3489⟩,⟨Z556,(R u32 Z1503 32),Z2368,Z3773⟩,⟨Z694,(R u98 Z1838 98),(R (R Z2722 u55 55) u61 61),Z3924⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4023 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,Z963,Z2088,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u1 Z426 1),Z4112,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1328 82),Z2258,Z3591⟩,⟨Z595,(R u34 (R u1 Z1666 1) 34),Z2472,Z3828⟩,⟨(R (R Z749 u31 31) u47 47),Z1886,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3944⟩⟩,⟨⟨⟨Z287,Z4041,Z287,Z287⟩,Z1053,(R u34 Z2132 34),Z3319⟩,⟨⟨(R Z484 u2 2),Z4130,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3641⟩,⟨Z619,(R u98 Z1742 98),(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨(R u32 Z783 32),(R u98 Z1932 98),Z2958,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3986,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z829 u96 96),(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z342,Z4064,Z342,Z342⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u59 Z2190 59),Z3434⟩,⟨⟨Z541,Z4153,Z541,Z541⟩,(R Z1446 u96 96),Z2341,Z3738⟩,⟨Z654,(R u34 Z1802 34),(R (R Z2646 u119 119) u123 123),(R Z3911 u8 8)⟩⟩,⟨⟨⟨Z173,Z4008,Z173,Z173⟩,(R u82 Z909 82),Z2055,Z3113⟩,⟨⟨(R Z402 u88 88),Z4099,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1286,Z2236,Z3496⟩,⟨Z560,(R u32 Z1513 32),Z2374,Z3794⟩,⟨Z706,Z1850,(R u125 Z2744 125),Z3929⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4027 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z998 82),Z2102,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u65 Z440 65),Z4116,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1337,Z2266,Z3613⟩,⟨Z601,(R u98 (R u65 Z1692 65) 98),(R Z2483 u111 111),Z3832⟩,⟨Z755,Z1894,(R u59 Z2916 59),Z3949⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4045,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1065,(R u98 Z2151 98),Z3327⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,Z1394,(R u125 Z2308 125),Z3653⟩,⟨Z625,Z1752,(R u98 (R u82 Z2583 82) 98),Z3879⟩,⟨Z790,(R u98 Z1943 98),Z2971,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3974,(R u65 Z24 65),(R u65 Z24 65)⟩,Z807,Z1955,Z2992⟩,⟨⟨Z328,Z4052,Z328,Z328⟩,(R u82 Z1108 82),(R u98 Z2160 98),Z3341⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,(R u32 Z1413 32),(R u125 Z2321 125),Z3684⟩,⟨Z632,Z1780,(R u59 Z2602 59),(R Z3899 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3994,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 (R u65 Z859 65) 82),Z2016,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z347,Z4083,Z347,Z347⟩,Z1248,Z2211,Z3460⟩,⟨⟨Z546,Z4160,Z546,Z546⟩,(R (R Z1473 u31 31) u61 61),Z2358,Z3759⟩,⟨Z660,Z1824,Z2682,(R Z3917 u8 8)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4015,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z938 u20 20) u23 23),(R Z2063 u120 120),(R Z3121 u123 123)⟩,⟨⟨(R u1 Z408 1),Z4104,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1302 18),Z2250,Z3555⟩,⟨Z575,Z1545,Z2380,Z3806⟩,⟨Z721,Z1867,(R u56 Z2756 56),Z3935⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4033 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1012 82),Z2114,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4122,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u59 Z1357 59),Z2273,Z3618⟩,⟨Z612,(R u98 Z1730 98),Z2488,Z3854⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1906 34),(R u125 Z2943 125),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3979,(R u65 Z28 65),(R u65 Z28 65)⟩,Z814,(R (R Z1983 u47 47) u55 55),Z3004⟩,⟨⟨Z332,Z4056,Z332,Z332⟩,(R u82 Z1121 82),Z2170,Z3380⟩,⟨⟨Z519,Z4144,Z519,Z519⟩,Z1428,Z2330,Z3703⟩,⟨Z646,Z1791,Z2624,(R Z3904 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z887 18),(R u56 Z2028 56),(R u59 Z3073 59)⟩,⟨⟨Z381,Z4090,Z381,Z381⟩,Z1265,(R (R Z2221 u111 111) u123 123),Z3465⟩,⟨⟨Z551,Z4167,Z551,Z551⟩,(R Z1494 u95 95),Z2363,Z3764⟩,⟨Z670,(R u98 Z1829 98),Z2710,Z3921⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4020 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,Z960,Z2076,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u1 Z421 1),Z4108,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1316 82),Z2255,Z3572⟩,⟨Z590,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2458 u47 47) u64 64),Z3823⟩,⟨Z726,Z1880,(R Z2801 u120 120),Z3940⟩⟩,⟨⟨⟨Z275,Z4038,Z275,Z275⟩,(R (R Z1046 u22 22) u23 23),(R u34 Z2119 34),(R Z3229 u128 128)⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,Z1375,Z2283,Z3633⟩,⟨Z616,(R u98 Z1736 98),Z2538,Z3866⟩,⟨Z778,(R u34 Z1917 34),(R u125 Z2955 125),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3983,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z824 u96 96),(R (R Z2005 u111 111) u119 119),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z336,Z4060,Z336,Z336⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u59 Z2184 59),Z3420⟩,⟨⟨Z530,Z4150,Z530,Z530⟩,Z1440,Z2335,Z3726⟩,⟨Z651,Z1796,(R (R Z2642 u119 119) u123 123),(R Z3908 u8 8)⟩⟩,⟨⟨⟨Z141,Z4005,Z141,Z141⟩,(R u82 Z903 82),Z2044,(R u59 Z3081 59)⟩,⟨⟨Z388,Z4094,Z388,Z388⟩,Z1277,Z2229,Z3491⟩,⟨Z557,(R u32 Z1504 32),Z2369,Z3774⟩,⟨Z695,(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),Z3926⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4024 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,Z964,Z2091,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z429,Z4113,Z429,Z429⟩,(R u82 Z1329 82),Z2259,Z3595⟩,⟨Z597,(R u34 (R u1 Z1668 1) 34),Z2474,Z3829⟩,⟨(R (R Z750 u31 31) u47 47),Z1887,Z2912,Z3945⟩⟩,⟨⟨⟨Z288,Z4042,Z288,Z288⟩,Z1057,(R u34 Z2137 34),Z3321⟩,⟨⟨Z486,Z4131,Z486,Z486⟩,(R Z1391 u123 123),(R (R Z2300 u47 47) u61 61),Z3642⟩,⟨Z620,(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨Z784,(R u98 Z1936 98),(R Z2962 u123 123),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3990,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R u1 Z833 1) 18),(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z343,Z4079,Z343,Z343⟩,(R (R Z1181 u95 95) u119 119),(R Z2192 u47 47),Z3439⟩,⟨⟨Z542,Z4155,Z542,Z542⟩,Z1447,Z2343,Z3739⟩,⟨Z656,(R u34 Z1803 34),Z2647,(R Z3912 u8 8)⟩⟩,⟨⟨⟨Z176,Z4011,Z176,Z176⟩,(R u82 Z910 82),(R Z2058 u120 120),Z3117⟩,⟨⟨(R Z403 u88 88),Z4100,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1288,Z2240,Z3505⟩,⟨Z562,(R u32 Z1516 32),Z2375,Z3799⟩,⟨Z715,Z1852,Z2745,Z3930⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4028 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z999 82),Z2103,(R u125 Z3175 125)⟩,⟨⟨(R u65 Z441 65),Z4117,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1341,Z2267,Z3614⟩,⟨Z605,(R u98 (R u65 Z1694 65) 98),(R (R Z2484 u111 111) u128 128),Z3847⟩,⟨Z761,Z1901,Z2922,Z3950⟩⟩,⟨⟨⟨Z300,Z4047,Z300,Z300⟩,Z1071,(R u98 Z2152 98),Z3328⟩,⟨⟨Z498,Z4135,Z498,Z498⟩,(R u32 Z1395 32),Z2309,Z3663⟩,⟨Z626,Z1765,(R u98 (R u82 Z2586 82) 98),Z3881⟩,⟨(R u32 Z793 32),(R u98 Z1944 98),Z2972,Z3970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
