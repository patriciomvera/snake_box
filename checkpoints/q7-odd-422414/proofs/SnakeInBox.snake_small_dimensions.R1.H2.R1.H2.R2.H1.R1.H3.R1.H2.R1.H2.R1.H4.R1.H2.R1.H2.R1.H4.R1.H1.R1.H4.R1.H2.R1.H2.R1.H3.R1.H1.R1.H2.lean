import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s1689675 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131951596797976) (lf 90119) (lf 90119)) (lf 335907) (lf 1630279) (lf 15906726115)) (node (node (lf 43431850270731) (lf 15704342563) (lf 43431850270731) (lf 43431850270731)) (lf 7315365933) (lf 15906611405) (lf 66528306077785)) (node (node (lf 47830433718291) (lf 15369502784) (lf 47830433718291) (lf 47830433718291)) (lf 12685058227) (lf 14564368533) (lf 3260709)) (node (node (lf 8043618172539944263826) (lf 15436914790) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 68723570860061) (lf 1585320401323098192) (lf 3457387))) (node (node (node (lf 4764852231) (lf 10469769244) (lf 4764852231) (lf 4764852231)) (lf 100616656707719) (lf 7896134315035445444742) (lf 139104396091627)) (node (node (lf 113810124955783) (lf 119858445107246) (lf 113810124955783) (lf 113810124955783)) (lf 97318524510351) (lf 114363102445710) (lf 2072795)) (node (node (lf 118208171532423) (lf 15435874371) (lf 118208171532423) (lf 118208171532423)) (lf 100617327796375) (lf 118761685926038) (lf 3522881)) (node (node (lf 8117414157133615939724) (lf 16242262122) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905906333) (lf 893029) (lf 3449251))) (node (node (node (lf 900812294115631238) (lf 113260301500446) (lf 900812294115631238) (lf 900812294115631238)) (lf 11342766217) (lf 15638012041) (lf 132506789224625)) (node (node (lf 7674638247921714299016) (lf 119858981978166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849709) (lf 114912858316945) (lf 16980484285)) (node (node (lf 119309428007063) (lf 126457662455886) (lf 119309428007063) (lf 119309428007063)) (lf 136901614297269) (lf 119311441666201) (lf 3359063)) (node (lf 53328528793625) (lf 11732417493144888000542) (lf 127558852821158) (lf 10939924496))) (node (node (node (lf 13624369291) (lf 12482723875) (lf 13624369291) (lf 13624369291)) (lf 96218878664843) (lf 129207314768011) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 12483035194) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11289668610479358230546) (lf 133605361377491) (lf 3358987)) (node (node (lf 50029859659787) (lf 14630518874) (lf 50029859659787) (lf 50029859659787)) (lf 9150449853405299277976) (lf 990912328639266970) (lf 3473761)) (node (lf 88521357598865) (lf 1630403) (lf 132506789404841) (lf 138548129792016)))) (node (node (node (node (lf 1138823) (lf 86871887822876) (lf 1138823) (lf 1138823)) (lf 1482915) (lf 56630687948871) (lf 15772442827)) (node (node (lf 81604190059559036492267526) (lf 1982499) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 11611234445) (lf 1695823) (lf 1693419988130136120)) (node (node (lf 47832447000599) (lf 16241918016) (lf 47832447000599) (lf 47832447000599)) (lf 12416622741) (lf 9003002018649834406036) (lf 3244331)) (node (node (lf 1286173) (lf 16108003440) (lf 1286173) (lf 1286173)) (lf 95507501207548606221221916) (lf 1585320401054597152) (lf 3375473))) (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (lf 127005338427527) (lf 7047028807) (lf 139104396091565)) (node (node (lf 7600842263877932630150) (lf 126455514972206) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 96768768688294) (lf 62127843434573) (lf 1990843)) (node (node (lf 7895918115861830975622) (lf 16107044931) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101167352037526) (lf 53332287348809) (lf 3293509)) (node (node (lf 10551681742394114621454) (lf 136355548954736) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 9298010295745849426076) (lf 1941733) (lf 3219847))) (node (node (node (lf 1812062219) (lf 10604027934) (lf 1812062219) (lf 1812062219)) (lf 15637815465) (lf 58829979623499) (lf 132506990543024)) (node (node (lf 5570207763) (lf 126456051843126) (lf 5570207763) (lf 5570207763)) (lf 106114751783057) (lf 941365585509941392) (lf 3195139)) (node (node (lf 6789122479188201341064) (lf 136353267253326) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 1117012018962530504) (lf 3490135)) (node (lf 18143888220177) (lf 106115557171361) (lf 66528037642343) (lf 105562780467216))) (node (node (node (lf 24740957921293) (lf 1597603) (lf 24740957921293) (lf 24740957921293)) (lf 102816082649227) (lf 8634058123378647646346) (lf 13724918087123332661300)) (node (node (lf 46731190542357) (lf 128655343566906) (lf 46731190542357) (lf 46731190542357)) (lf 102816485367955) (lf 8043744303020015894674) (lf 3522833)) (node (node (lf 102815008792731) (lf 131956025983066) (lf 102815008792731) (lf 102815008792731)) (lf 12685107379) (lf 53332555816989) (lf 3162467)) (node (lf 106113677893777) (lf 827469) (lf 136905372803241) (lf 95667712540696)))) (node (node (node (node (lf 1204363) (lf 100066027552796) (lf 1204363) (lf 1204363)) (lf 1482925) (lf 98531217785703672605851654) (lf 1941613)) (node (node (lf 96216999387271) (lf 16912769148) (lf 96216999387271) (lf 96216999387271)) (lf 15906250925) (lf 1504246261309030414) (lf 136904835801273)) (node (node (lf 100615985504407) (lf 13826023502) (lf 100615985504407) (lf 100615985504407)) (lf 9002857885867424759956) (lf 1540279456911376406) (lf 3162419)) (node (node (lf 85837127663781805736280084) (lf 16644874360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139101174472891) (lf 13060772240729089523746) (lf 3482023))) (node (node (node (lf 11208417415) (lf 10603487262) (lf 11208417415) (lf 11208417415)) (lf 8486322021408760414342) (lf 14027399367) (lf 9298240007367613317292)) (node (node (lf 82209907429036952849072140) (lf 136351119769646) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1450033) (lf 53331750412305) (lf 1135040162709586106)) (node (node (lf 84626873552489231146975240) (lf 16643981379) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 31339772715033) (lf 66526963769429) (lf 3490121)) (node (node (lf 87421577519247) (lf 138555109113976) (lf 87421577519247) (lf 87421577519247)) (lf 532527) (lf 1612345848116297798) (lf 3441021))) (node (node (node (lf 9597722763) (lf 131951999451166) (lf 9597722763) (lf 9597722763)) (lf 1400875) (lf 58829174300683) (lf 16443662547)) (node (node (lf 12013707411) (lf 136351656640566) (lf 12013707411) (lf 12013707411)) (lf 132504104607917) (lf 1728595) (lf 3326211)) (node (node (lf 7969822190145161576584) (lf 14362124374) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184565) (lf 1117012018828214424) (lf 3440987)) (node (lf 53330676293661) (lf 106115490054320) (lf 66527500754985) (lf 119856431841296))) (node (node (node (lf 112710479126669) (lf 14362632278) (lf 112710479126669) (lf 112710479126669)) (lf 6862972516324592599178) (lf 7315496973) (lf 134706483601589)) (node (node (lf 99516339658901) (lf 138550948364346) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 7852433491) (lf 3244315)) (node (node (lf 102814874558603) (lf 827488) (lf 102814874558603) (lf 102814874558603)) (lf 102816351084699) (lf 53332555702301) (lf 3408231)) (node (lf 319523) (lf 1745091) (lf 9150666052578913616040) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 13087506460) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 127008023109831) (lf 59930564993069)) (node (node (lf 96217938911371) (lf 11677491246) (lf 96217938911371) (lf 96217938911371)) (lf 8707709976289488486540) (lf 113813078204559) (lf 1121530463204868280)) (node (node (lf 100615985488019) (lf 786499) (lf 100615985488019) (lf 100615985488019)) (lf 11437233557518980268054) (lf 119311441649815) (lf 3277117)) (node (node (lf 103914654638221) (lf 16242229350) (lf 103914654638221) (lf 103914654638221)) (lf 139101174472885) (lf 8929278099347788546210) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 102265185058846) (lf 22541666230281) (lf 22541666230281)) (lf 7046897705) (lf 14564335817) (lf 1657386792527921200)) (node (node (lf 97316511015049) (lf 12214362166) (lf 97316511015049) (lf 97316511015049)) (lf 62125695639569) (lf 62128917192777) (lf 1711436585663037500)) (node (node (lf 84628054252200188107194376) (lf 119860592590926) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524816023577) (lf 66526963769369) (lf 3440975)) (node (lf 87971601760398) (lf 483359) (lf 128108608643239) (lf 3383707))) (node (node (node (lf 10403045515) (lf 11677319203) (lf 10403045515) (lf 10403045515)) (lf 58827026554891) (lf 129206375243915) (lf 16309313715)) (node (node (lf 14161207443) (lf 13087752250) (lf 14161207443) (lf 14161207443)) (lf 8855234388183685070992) (lf 120410953392339) (lf 3514795)) (node (node (lf 32437539397651) (lf 131955757547606) (lf 32437539397651) (lf 32437539397651)) (lf 136901614182553) (lf 1558296054712582170) (lf 3318163)) (node (lf 53330676293649) (lf 581699) (lf 108807751456828358694338600) (lf 128652524994576))) (node (node (node (lf 918828891648401546) (lf 1876003) (lf 918828891648401546) (lf 918828891648401546)) (lf 8633913991695749628042) (lf 13758980237) (lf 9150688575524852891828)) (node (node (lf 954862087519248530) (lf 117660629778496) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852171315) (lf 16443416787) (lf 3359007)) (node (node (lf 102815008776331) (lf 16107044960) (lf 102815008776331) (lf 102815008776331)) (lf 846779546229620890) (lf 1135028616763703500) (lf 3211625)) (node (lf 1368227) (lf 1745101) (lf 1630362445917470794) (lf 10201333784))))) (node (node (node (node (node (lf 286727) (lf 16241590296) (lf 286727) (lf 286727)) (lf 10773348927599370633250) (lf 47834058006599) (lf 15906726091)) (node (node (lf 43431850270727) (lf 15704809578) (lf 43431850270727) (lf 43431850270727)) (lf 7315234829) (lf 14832738445) (lf 66528306077753)) (node (node (lf 47830836387863) (lf 126456722931776) (lf 47830836387863) (lf 47830836387863)) (lf 12148170901) (lf 16443482325) (lf 3309861)) (node (node (lf 8043618172539944263818) (lf 15704342629) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 68723839311901) (lf 12986944727638820388896) (lf 3506539))) (node (node (node (lf 79187223900077411688054791) (lf 15369207836) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 127005875314855) (lf 8486430125394151096454) (lf 132507057873101)) (node (node (lf 113811198697607) (lf 11677728814) (lf 113811198697607) (lf 113811198697607)) (lf 97318524477583) (lf 113813011087502) (lf 2072763)) (node (node (lf 118209782210711) (lf 15436636262) (lf 118209782210711) (lf 118209782210711)) (lf 828762948696850582) (lf 118761685827734) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 136355146301546) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9298023808194401697964) (lf 958565) (lf 3473785))) (node (node (node (lf 900812294652502150) (lf 117658348077086) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749927) (lf 1663051) (lf 132506990739664)) (node (node (lf 7674638256168252850316) (lf 12214599734) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783081) (lf 132505178595529) (lf 1139544861982818492)) (node (node (lf 101715631349909) (lf 128656685744206) (lf 101715631349909) (lf 101715631349909)) (lf 106115288719529) (lf 136903762043033) (lf 3408215)) (node (lf 35736342749201) (lf 1581121) (lf 127558852591782) (lf 95667175669776))) (node (node (node (lf 13624500363) (lf 12483584058) (lf 13624500363) (lf 13624500363)) (lf 129204361732267) (lf 8634058124478226456770) (lf 68727597867093)) (node (node (lf 1220629) (lf 12483076154) (lf 1220629) (lf 1220629)) (lf 102816619602099) (lf 120410953375891) (lf 3211535)) (node (node (lf 85231410240267290920763402) (lf 15369715802) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1531963) (lf 1810525) (lf 3490145)) (node (lf 106113677910169) (lf 1663171) (lf 136904835915977) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 10469269532) (lf 1204359) (lf 1204359)) (lf 1417385) (lf 47834057990151) (lf 15772442795)) (node (node (lf 87420906365067) (lf 1982627) (lf 87420906365067) (lf 87420906365067)) (lf 15906218155) (lf 44535523139655) (lf 1693419987324829752)) (node (node (lf 87421443301523) (lf 136352327729216) (lf 87421443301523) (lf 87421443301523)) (lf 16443187381) (lf 1761367) (lf 3309867)) (node (node (lf 33537051025429) (lf 1982565) (lf 33537051025429) (lf 33537051025429)) (lf 106115557187765) (lf 12986944727638820388896) (lf 3408241))) (node (node (node (lf 10134610055) (lf 16241623068) (lf 10134610055) (lf 10134610055)) (lf 127005875298439) (lf 7047094345) (lf 132507057627309)) (node (node (lf 1187857) (lf 128654538260526) (lf 1187857) (lf 1187857)) (lf 96768768688270) (lf 53331750412361) (lf 1925339)) (node (node (lf 7896026202252887867526) (lf 16107724912) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 100617260679318) (lf 66526963769431) (lf 3342661)) (node (node (lf 88521357615255) (lf 138554572243056) (lf 88521357615255) (lf 88521357615255)) (lf 9298023808193998979228) (lf 2007269) (lf 3375485))) (node (node (node (lf 2885804043) (lf 15369224222) (lf 2885804043) (lf 2885804043)) (lf 12416524425) (lf 58829040082955) (lf 132506722107568)) (node (node (lf 5570256915) (lf 128655075131446) (lf 5570256915) (lf 5570256915)) (lf 132504104607919) (lf 1080978823360118928) (lf 3227907)) (node (node (lf 7969714099905612644488) (lf 138552290541646) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297257) (lf 977398781112287384) (lf 3539287)) (node (lf 35736342732825) (lf 106115557105825) (lf 62129454243913) (lf 13087408144))) (node (node (node (lf 42333143965709) (lf 13825064995) (lf 42333143965709) (lf 42333143965709)) (lf 129205167055019) (lf 8634058124478159274122) (lf 139104933028083)) (node (node (lf 10182981059645284720658) (lf 131953878499386) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 102816619585683) (lf 8929188018558074372242) (lf 3277077)) (node (node (lf 120407194837147) (lf 16242131034) (lf 120407194837147) (lf 120407194837147)) (lf 103916399583387) (lf 68725718605853) (lf 3309923)) (node (lf 106113677861009) (lf 11953940565911115726914) (lf 9150666052579048063176) (lf 100065759117336)))) (node (node (node (node (lf 1335435) (lf 102265050841116) (lf 1335435) (lf 1335435)) (lf 1876141) (lf 118211393167559) (lf 68727060930667)) (node (node (lf 96217938927759) (lf 100067235512366) (lf 96217938927759) (lf 96217938927759)) (lf 12684992653) (lf 1504245711217672206) (lf 136905574121688)) (node (node (lf 118208171548823) (lf 14362001475) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 1540278906820018198) (lf 3277107)) (node (node (lf 85837127663781805736280076) (lf 16913309820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 103916399665309) (lf 133606435250403) (lf 3506545))) (node (node (node (lf 13355901063) (lf 10940039198) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 14564270279) (lf 1974385)) (node (node (lf 82209907429036952849072136) (lf 138550143057966) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446959) (lf 62127843434513) (lf 2072701)) (node (node (lf 84628054144109948558278664) (lf 16644595832) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 66524279136297) (lf 53332287332377) (lf 3457357)) (node (lf 720663361889681550) (lf 532511) (lf 1612345848116297766) (lf 3473789))) (node (node (node (lf 10403029131) (lf 16241639454) (lf 10403029131) (lf 10403029131)) (lf 58827026571307) (lf 58829979607051) (lf 16443662515)) (node (node (lf 14161191059) (lf 138550679928886) (lf 14161191059) (lf 14161191059)) (lf 106114751733905) (lf 50033618231379) (lf 3350935)) (node (node (lf 7969822190145161560200) (lf 15369683030) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288604825) (lf 1794139) (lf 3473755)) (node (lf 35736342700049) (lf 106115490054304) (lf 66528037642313) (lf 9664462864))) (node (node (node (lf 112711552966797) (lf 14631067738) (lf 112711552966797) (lf 112711552966797)) (lf 8633913991695816810658) (lf 100344827939109294114947084) (lf 139104933028021)) (node (node (lf 117108525703317) (lf 12885450816) (lf 117108525703317) (lf 117108525703317)) (lf 8929043885775664726162) (lf 7852433429) (lf 3277083)) (node (node (lf 120407060603019) (lf 1876064) (lf 120407060603019) (lf 120407060603019)) (lf 12550824107) (lf 68725987057693) (lf 3424615)) (node (lf 352291) (lf 1679561) (lf 1925227) (lf 113259898847256)))) (node (node (node (node (lf 873787397950750854) (lf 113260167282716) (lf 873787397950750854) (lf 873787397950750854)) (lf 100617059377319) (lf 118211393151111) (lf 68727060930637)) (node (node (lf 113810124955787) (lf 13087653934) (lf 113810124955787) (lf 113810124955787)) (lf 1433647) (lf 114363102478534) (lf 136904768684216)) (node (node (lf 118208171532435) (lf 1597536) (lf 118208171532435) (lf 118208171532435)) (lf 101717107957927) (lf 118211661586583) (lf 3162431)) (node (node (lf 6936696433977169445004) (lf 136354877866086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557073053) (lf 1876069) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 105563719991326) (lf 40133852274697) (lf 40133852274697)) (lf 7046766601) (lf 15638077641) (lf 1657386792527724592)) (node (node (lf 114909770817679) (lf 13087719478) (lf 114909770817679) (lf 114909770817679)) (lf 62126769446929) (lf 53331750363153) (lf 1711436585662906428)) (node (node (lf 88520954929289) (lf 13825212494) (lf 88520954929289) (lf 88520954929289)) (lf 66524279021593) (lf 136903762043093) (lf 3457359)) (node (lf 87421510402190) (lf 450607) (lf 128108608413863) (lf 83572547584016))) (node (node (node (lf 11476787339) (lf 11678277678) (lf 11476787339) (lf 11476787339)) (lf 90067113590792198824411146) (lf 129207314800843) (lf 16309182643)) (node (node (lf 12013756563) (lf 113262180548666) (lf 12013756563) (lf 12013756563)) (lf 8855301943827363070096) (lf 133605092925651) (lf 3547567)) (node (node (lf 50029725442067) (lf 16242098262) (lf 50029725442067) (lf 50029725442067)) (lf 7084382990303170461848) (lf 1558295504352788506) (lf 3375457)) (node (lf 88521357631641) (lf 614467) (lf 108807751488355205353373736) (lf 131951059927056))) (node (node (node (lf 918828892453707914) (lf 1876131) (lf 918828892453707914) (lf 918828892453707914)) (lf 1417261) (lf 14832771277) (lf 9298262528114529304756)) (node (node (lf 954862087519273109) (lf 119859653066816) (lf 954862087519273109) (lf 954862087519273109)) (lf 7852204085) (lf 14295916693) (lf 3522847)) (node (node (lf 120407194820747) (lf 1982560) (lf 120407194820747) (lf 120407194820747)) (lf 1548349) (lf 995415378645057692) (lf 3309929)) (node (lf 1400995) (lf 1876173) (lf 1630362445917470762) (lf 15369175064))))) (node (node (node (node (node (lf 548871) (lf 136349643374616) (lf 548871) (lf 548871)) (lf 1384611) (lf 56630151028807) (lf 15906726059)) (node (node (lf 43432789811215) (lf 16107044899) (lf 43432789811215) (lf 43432789811215)) (lf 11879686315) (lf 15906480269) (lf 1693419988130267224)) (node (node (lf 30238247673863) (lf 128655746220096) (lf 30238247673863) (lf 30238247673863)) (lf 16443154611) (lf 14832803989) (lf 3326245)) (node (node (lf 8043618171440365453450) (lf 15705350250) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 68723570810909) (lf 1585320401323098144) (lf 3539307))) (node (node (node (lf 9597689991) (lf 126454307012636) (lf 9597689991) (lf 9597689991)) (lf 100617059360903) (lf 8486466154191170060422) (lf 132507057873069)) (node (node (lf 113811198828687) (lf 11677769774) (lf 113811198828687) (lf 113811198828687)) (lf 96218744414351) (lf 1712209) (lf 1990891)) (node (node (lf 118209782145159) (lf 15704342595) (lf 118209782145159) (lf 118209782145159)) (lf 101167352135846) (lf 118211594469526) (lf 3178821)) (node (node (lf 8117414157133615890572) (lf 138554169589866) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9298023808194401697948) (lf 1876195) (lf 3506553))) (node (node (node (lf 1138699) (lf 119857371365406) (lf 1138699) (lf 1138699)) (lf 12416589993) (lf 50033081294923) (lf 132506990739632)) (node (node (lf 7674638256168252850312) (lf 12214640694) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 132505178595473) (lf 3162371)) (node (node (lf 119309428007061) (lf 131955220676686) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719513) (lf 136903762026649) (lf 3424599)) (node (lf 53328528793617) (lf 11806208974138999439392) (lf 127008761233574) (lf 100065222246416))) (node (node (node (lf 7453250302387237781643) (lf 12885426211) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102815948431499) (lf 8043708269824413548682) (lf 68727597867061)) (node (node (lf 15944596496403) (lf 15369453626) (lf 15944596496403) (lf 15944596496403)) (lf 100617462112403) (lf 133605092909203) (lf 3375377)) (node (node (lf 87421711769747) (lf 126458467762266) (lf 87421711769747) (lf 87421711769747)) (lf 11584825526706189451290) (lf 53332555817045) (lf 3514795)) (node (lf 106113677910161) (lf 1728707) (lf 136904835915945) (lf 86871619387416)))) (node (node (node (node (lf 1335431) (lf 10940022812) (lf 1335431) (lf 1335431)) (lf 1482921) (lf 56630151012359) (lf 15772246187)) (node (node (lf 96216999387275) (lf 16643981347) (lf 96216999387275) (lf 96216999387275)) (lf 12685025453) (lf 1504246261309063238) (lf 136905641238745)) (node (node (lf 100615582834835) (lf 138551351017536) (lf 100615582834835) (lf 100615582834835)) (lf 12685058197) (lf 1540279456911474758) (lf 3326251)) (node (node (lf 85835946946058649289785356) (lf 1982693) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115557187757) (lf 1859683) (lf 3441009))) (node (node (node (lf 11208351879) (lf 136349911810076) (lf 11208351879) (lf 11208351879)) (lf 6715398561535624495238) (lf 7047028745) (lf 9298240007368016167116)) (node (node (lf 26939175854093) (lf 131953073193006) (lf 26939175854093) (lf 26939175854093)) (lf 96768768655502) (lf 62127843434569) (lf 1925307)) (node (node (lf 1253401) (lf 1982531) (lf 1253401) (lf 1253401)) (lf 1515577) (lf 53332287348761) (lf 3260743)) (node (node (lf 88521357615247) (lf 16644980856) (lf 88521357615247) (lf 88521357615247)) (lf 532539) (lf 1892455) (lf 3391869))) (node (node (node (lf 5033287691) (lf 126454441230366) (lf 5033287691) (lf 5033287691)) (lf 15637881001) (lf 58829979639883) (lf 1085497268139327664)) (node (node (lf 10134659219) (lf 131953610063926) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 1080978823360086160) (lf 3260675)) (node (node (lf 7969822190145161576596) (lf 119861129461846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297241) (lf 1117012018962530456) (lf 3359067)) (node (lf 53328528777241) (lf 106115288670369) (lf 62129454243881) (lf 113259361976336))) (node (node (node (lf 86321394720907) (lf 13825761358) (lf 86321394720907) (lf 86321394720907)) (lf 129204361715851) (lf 1679437) (lf 136905641320661)) (node (node (lf 86321931657363) (lf 16241868858) (lf 86321931657363) (lf 86321931657363)) (lf 133603213631667) (lf 8929206032956583854226) (lf 3473689)) (node (node (lf 102814874558611) (lf 136354072559706) (lf 102814874558611) (lf 102814874558611)) (lf 12685107371) (lf 53332555767837) (lf 3342691)) (node (lf 725166411895472272) (lf 1646787) (lf 8855486620552901755048) (lf 102264782405656)))) (node (node (node (node (lf 1597579) (lf 105563585773596) (lf 1597579) (lf 1597579)) (lf 1876149) (lf 127007486189767) (lf 68726792478797)) (node (node (lf 113810124972175) (lf 102266258800686) (lf 113810124972175) (lf 113810124972175)) (lf 15906349229) (lf 114912858300615) (lf 136905574121656)) (node (node (lf 100615582834823) (lf 14362894422) (lf 100615582834823) (lf 100615582834823)) (lf 3825655847) (lf 119311441748167) (lf 3522871)) (node (node (lf 85837127663781805736230924) (lf 128658296356966) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103916399599773) (lf 8634112179769926238370) (lf 3309941))) (node (node (node (lf 13356032135) (lf 95668115193886) (lf 13356032135) (lf 13356032135)) (lf 3825606697) (lf 15638012103) (lf 62129722695729)) (node (node (lf 88520417992845) (lf 102266795671606) (lf 88520417992845) (lf 88520417992845)) (lf 62125695688721) (lf 62128917192781) (lf 68727329366077)) (node (node (lf 84628054252200188107210772) (lf 16913031292) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136281) (lf 66526963769417) (lf 3359055)) (node (lf 87971601793174) (lf 483383) (lf 1612345848116068390) (lf 3506557))) (node (node (node (lf 11476770955) (lf 136350046027806) (lf 11476770955) (lf 11476770955)) (lf 58827831877675) (lf 129206509478091) (lf 134706483585203)) (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (lf 132504104607913) (lf 50033483997203) (lf 3449251)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 1558296054712647754) (lf 3490139)) (node (lf 53328528744465) (lf 106115489988768) (lf 66528037642281) (lf 15369109520))) (node (node (node (lf 774704907479523466) (lf 786467) (lf 774704907479523466) (lf 774704907479523466)) (lf 8633859947400709554314) (lf 14027432139) (lf 136905641074869)) (node (node (lf 810733705035423890) (lf 13087801408) (lf 810733705035423890) (lf 810733705035423890)) (lf 8929061900174174208146) (lf 14564368595) (lf 3326235)) (node (node (lf 102815008776339) (lf 15435874400) (lf 102815008776339) (lf 102815008776339)) (lf 12550824091) (lf 121510733455517) (lf 3457383)) (node (lf 417827) (lf 1745097) (lf 59930565173323) (lf 117657945423896)))) (node (node (node (node (lf 4764803079) (lf 117658213859356) (lf 4764803079) (lf 4764803079)) (lf 96218610196615) (lf 127007486173319) (lf 68727060930605)) (node (node (lf 113811198697611) (lf 113261375242286) (lf 113811198697611) (lf 113811198697611)) (lf 11142049619144025096206) (lf 936862535504150670) (lf 2072819)) (node (node (lf 118209782145171) (lf 1876035) (lf 118209782145171) (lf 118209782145171)) (lf 101717107957911) (lf 118761685926086) (lf 3277119)) (node (node (lf 8117288054694580748428) (lf 138553901154406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472877) (lf 827491) (lf 3408249))) (node (node (node (lf 110511187435657) (lf 10603749406) (lf 110511187435657) (lf 110511187435657)) (lf 11879653543) (lf 14027399305) (lf 1657386792259289136)) (node (node (lf 114910844690577) (lf 113261912113206) (lf 114910844690577) (lf 114910844690577)) (lf 106114751783085) (lf 62128917192721) (lf 1711436585126035516)) (node (node (lf 101715631349911) (lf 13825253454) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719541) (lf 119311441764505) (lf 3490127)) (node (lf 1318945) (lf 450591) (lf 127008828350631) (lf 85771570872336))) (node (node (node (lf 13624270987) (lf 12214255651) (lf 13624270987) (lf 13624270987)) (lf 90068884532267570048622626) (lf 120410416439435) (lf 133605898215603)) (node (node (lf 14161240211) (lf 117660227125306) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 118211795902611) (lf 3383707)) (node (node (lf 50029725442059) (lf 136353804124246) (lf 50029725442059) (lf 50029725442059)) (lf 9150449853405433594024) (lf 14698569883) (lf 3408225)) (node (lf 88521357631633) (lf 680003) (lf 136905372803303) (lf 16241524752))) (node (node (node (lf 918828892453732493) (lf 15435874339) (lf 918828892453732493) (lf 918828892453732493)) (lf 4094009387) (lf 15906513101) (lf 9298276040562678857908)) (node (node (lf 1237015) (lf 12885688384) (lf 1237015) (lf 1237015)) (lf 7852171285) (lf 14832836821) (lf 3178789)) (node (node (lf 120409073901723) (lf 16643981408) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026781) (lf 1135028616763703452) (lf 3359083)) (node (lf 1466531) (lf 1876181) (lf 1630362445917274154) (lf 126454038577176))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138548666662936) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417379) (lf 56630687899719) (lf 130307900137643)) (node (node (lf 43433863553039) (lf 16107462768) (lf 43433863553039) (lf 43433863553039)) (lf 12684992683) (lf 8707854109071898132620) (lf 1693419988130267192)) (node (node (lf 47830433718279) (lf 131954281152576) (lf 47830433718279) (lf 47830433718279)) (lf 12685090997) (lf 16443416725) (lf 3162411)) (node (node (lf 8043618172539877081226) (lf 16107044965) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 68723570745373) (lf 1585320401323032608) (lf 3285391))) (node (node (node (lf 11208302727) (lf 128653330300956) (lf 11208302727) (lf 11208302727)) (lf 127005875364007) (lf 1646665) (lf 130307900154029)) (node (node (lf 7600770206283894702214) (lf 15369355310) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 792729753094504590) (lf 53331750412365) (lf 1990875)) (node (node (lf 6715326495144419672198) (lf 15705071722) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101167352135830) (lf 1777753) (lf 3260741)) (node (node (lf 1302559) (lf 16242311280) (lf 1302559) (lf 1302559)) (lf 9298023808194401632412) (lf 1908965) (lf 3187075))) (node (node (node (lf 5033271307) (lf 10603986974) (lf 5033271307) (lf 5033271307)) (lf 11879653513) (lf 58829174317131) (lf 1085497268139327664)) (node (node (lf 1204243) (lf 15369420854) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 132505178579089) (lf 3187075)) (node (node (lf 119309428072601) (lf 16242032718) (lf 119309428072601) (lf 119309428072601)) (lf 136902151184567) (lf 136903761928345) (lf 3473751)) (node (lf 53330676293663) (lf 106115557171377) (lf 1908841) (lf 102264245534736))) (node (node (node (lf 15944059559947) (lf 12886237248) (lf 15944059559947) (lf 15944059559947)) (lf 129205167038635) (lf 8634004080183119200394) (lf 68727329169461)) (node (node (lf 29139004497941) (lf 126456320278586) (lf 29139004497941) (lf 29139004497941)) (lf 133602945179827) (lf 133605361344659) (lf 3490065)) (node (node (lf 87421711769739) (lf 128657491050586) (lf 87421711769739) (lf 87421711769739)) (lf 103916399648939) (lf 68725987057755) (lf 3539297)) (node (lf 106113677893785) (lf 1859779) (lf 136905372803273) (lf 10939990040)))) (node (node (node (node (lf 1597575) (lf 95667980976156) (lf 1597575) (lf 1597575)) (lf 1876137) (lf 56630687883271) (lf 1062978719843958954)) (node (node (lf 87420906365063) (lf 16644333688) (lf 87420906365063) (lf 87420906365063)) (lf 11879686285) (lf 1504246261309063182) (lf 136905641238713)) (node (node (lf 87421443301511) (lf 13825065027) (lf 87421443301511) (lf 87421443301511)) (lf 16443220149) (lf 1540279456911474710) (lf 3522863)) (node (node (lf 85837127537679366701088780) (lf 16643981413) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 106115557187741) (lf 13060754226330580041762) (lf 3457393))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (lf 8486285992611741450374) (lf 99135754527527676485877768) (lf 9298226494919463764140)) (node (node (lf 26939175837705) (lf 16241770542) (lf 26939175837705) (lf 26939175837705)) (lf 96218677297294) (lf 62128917192783) (lf 1794235)) (node (node (lf 31337759301641) (lf 1982659) (lf 31337759301641) (lf 31337759301641)) (lf 31339772813337) (lf 66526426882073) (lf 3424585)) (node (node (lf 88521357582479) (lf 16913416316) (lf 88521357582479) (lf 88521357582479)) (lf 532535) (lf 57731273482311) (lf 3416479))) (node (node (node (lf 80396297311661228071944203) (lf 128653464518686) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 8560118009301034123400) (lf 50033081278475) (lf 16443662563)) (node (node (lf 10403094675) (lf 16241836086) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 1080978823225868432) (lf 3293443)) (node (node (lf 7969822186296669536392) (lf 14362083414) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703129) (lf 1117012018962432152) (lf 3391835)) (node (lf 53328528777233) (lf 869298094524989600) (lf 66527500755017) (lf 117657408552976))) (node (node (node (lf 95118293082253) (lf 14362001443) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022219) (lf 7315497035) (lf 136905641320629)) (node (node (lf 99516339626131) (lf 136351925076026) (lf 99516339626131) (lf 99516339626131)) (lf 133602945163411) (lf 6241820755) (lf 3522841)) (node (node (lf 120407060603027) (lf 138553095848026) (lf 120407060603027) (lf 120407060603027)) (lf 12685107355) (lf 68725987057741) (lf 3359079)) (node (lf 864779649611399312) (lf 1679555) (lf 9150634525732254580904) (lf 105563317338136)))) (node (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (lf 1026919682631073954) (lf 127008023060679) (lf 68726792478765)) (node (node (lf 113811198713999) (lf 105564793733166) (lf 113811198713999) (lf 113811198713999)) (lf 15906218125) (lf 114912858267791) (lf 136905573990584)) (node (node (lf 118209782161559) (lf 14631329882) (lf 118209782161559) (lf 118209782161559)) (lf 3825655831) (lf 119311441748119) (lf 3522875)) (node (node (lf 103914654638235) (lf 131956831289446) (lf 103914654638235) (lf 103914654638235)) (lf 106115557138589) (lf 8929260084949279064226) (lf 3342709))) (node (node (node (lf 13745036271623) (lf 100066161770526) (lf 13745036271623) (lf 13745036271623)) (lf 7046832169) (lf 13490512009) (lf 1657386792527921232)) (node (node (lf 97316511015053) (lf 105565330604086) (lf 97316511015053) (lf 97316511015053)) (lf 62125695672337) (lf 53331750395921) (lf 1711436585663037532)) (node (node (lf 84628054252200188107210760) (lf 117661569302606) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524279119897) (lf 53332287234073) (lf 3408207)) (node (lf 87971601793166) (lf 483375) (lf 1612345298024710182) (lf 3539325))) (node (node (node (lf 13624254603) (lf 138549069316126) (lf 13624254603) (lf 13624254603)) (lf 58827831894059) (lf 113813212455051) (lf 16309313747)) (node (node (lf 12013723795) (lf 12482797626) (lf 12013723795) (lf 12013723795)) (lf 132504104607889) (lf 50033618214931) (lf 3482023)) (node (node (lf 50029859676187) (lf 128657222615126) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184537) (lf 1558296054712647706) (lf 3539291)) (node (lf 53330676293657) (lf 106115221553312) (lf 62129453998121) (lf 126453501706256))) (node (node (node (lf 918820095555379338) (lf 1335392) (lf 918820095555379338) (lf 918820095555379338)) (lf 8633913990596238000266) (lf 15906480331) (lf 9298276040563618513076)) (node (node (lf 954862087250813074) (lf 113262583201856) (lf 954862087250813074) (lf 954862087250813074)) (lf 1482805) (lf 14832804051) (lf 3522845)) (node (node (lf 120407194820755) (lf 15704342624) (lf 120407194820755) (lf 120407194820755)) (lf 12550758555) (lf 139103053652125) (lf 3506535)) (node (lf 811043) (lf 1876169) (lf 59930564976683) (lf 119856968712216)))) (node (node (node (node (lf 1543626759) (lf 119857237147676) (lf 1543626759) (lf 1543626759)) (lf 127005338443943) (lf 127008023044231) (lf 68726792233005)) (node (node (lf 96217938911367) (lf 117659421818926) (lf 96217938911367) (lf 96217938911367)) (lf 97318524510375) (lf 114363102478478) (lf 2072811)) (node (node (lf 100615985488007) (lf 1876163) (lf 100615985488007) (lf 100615985488007)) (lf 101717107859607) (lf 972895731106496662) (lf 3350935)) (node (node (lf 8117414157133615939732) (lf 131957099724906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472861) (lf 860261) (lf 3424633))) (node (node (node (lf 900803498022609030) (lf 13087522846) (lf 900803498022609030) (lf 900803498022609030)) (lf 12416524455) (lf 15638143177) (lf 132507057856721)) (node (node (lf 6493974569610265067656) (lf 117659958689846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524526737) (lf 132505178595533) (lf 16980549821)) (node (node (lf 119307817394327) (lf 15369617486) (lf 119307817394327) (lf 119307817394327)) (lf 101717107974297) (lf 136903762043081) (lf 3539279)) (node (lf 53328528793629) (lf 385055) (lf 127558852821190) (lf 86871082516496))) (node (node (node (lf 11476885643) (lf 12215148598) (lf 11476885643) (lf 11476885643)) (lf 102816082665643) (lf 129206509461643) (lf 1099011914909499570)) (node (node (lf 14161436819) (lf 119859250413626) (lf 14161436819) (lf 14161436819)) (lf 11289650596080848748562) (lf 133604958691475) (lf 3424519)) (node (node (lf 50031738724379) (lf 138552827412566) (lf 50031738724379) (lf 50031738724379)) (lf 9150418326558640242840) (lf 14698504347) (lf 3440993)) (node (lf 106113677910173) (lf 811075) (lf 132506789404873) (lf 136349106503696))) (node (node (node (lf 1171471) (lf 15436374118) (lf 1171471) (lf 1171471)) (lf 7315267629) (lf 14027432077) (lf 2039929)) (node (node (lf 30238247673875) (lf 12885729344) (lf 30238247673875) (lf 30238247673875)) (lf 12416622771) (lf 16443449557) (lf 3227941)) (node (node (lf 8043492070650799079562) (lf 16912449632) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 68723839311931) (lf 1135028616763637916) (lf 3441003)) (node (lf 1859747) (lf 1026937276964864194) (lf 1630361895557480490) (lf 128653061865496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ce15a82bb112d 0x26cc3e182b30f91 0x26ce257848c8567 0x26d61ec83df0b61) (w 0x7c60f881f70b65 0x127a4dbc43907fd 0x1dba4dcc4a30862 0x1ee437c49bb8f72)) (q (w 0x25d42e4897c937b 0x270629c87fc937f 0x26a44bc85391001 0x25c260849e9387) (w 0x1c8636d8720938b 0x27064cd89c112e9 0x1e324e3c7a10f3d 0x18f44e4c79f0f42))) (q (q (w 0x273621c85509397 0xffa4e7c5930b7d 0xebc44945418a82 0x1e843af49d18762) (w 0x27562c489d38f3e 0x172434249d78d12 0x26f64de875a93b3 0x1e6a4edc7b90f35)) (q (w 0x12f43eb49dd9376 0x12f43df49df932e 0x1dd636b877493c3 0x26da4f1c02b0941) (w 0x279625089b788ea 0x1bea4f3c7b90f11 0x1d9437346fb8db6 0x272e4e589d88dcf)))) (q (q (q (w 0x16224f4c0fd064d 0x225a4f5c4bd03aa 0xef441d49ed876e 0xebc45a49ef916e) (w 0x29441c49f1875a 0xec41d983ad112a 0x27964f284a293e7 0x70e0e381c30fa5)) (q (w 0x27d61d883ad1129 0x1fd42b481db1039 0x161c2958539129a 0x1c424fbc1bd0b12) (w 0x80c16f86fd0f4e 0x1c4609181ba85bf 0x27e621a85bb0bdd 0x27ee25f84570935))) (q (q (w 0x19124fec30b0cf9 0x10a4ffc64b08fa 0x10e42914027804e 0x279c3b74a018862) (w 0x1a2c4e486388edf 0xffa501c6130b92 0x28162188423097e 0x1912503c2ff05e1)) (q (w 0x89c2e04a098bba 0x28361a782169417 0x283e3d687af0eb9 0x44c0da4a118b0e) (w 0x6da509c835113e 0x21c400d4a15814a 0x29445e4915922a 0x26400d4a179126))))) (q (q (q (q (w 0x224c45d885f1433 0x24d450c88b29437 0x1b743d54a199122 0x20ec1cf8856943b) (w 0x28863b28762943f 0xf5a39dc7910e75 0x1d9439e4a2385aa 0x1be650e86f88e7b)) (q (w 0x26f60d489bd0b0d 0x1d3250ec3b51071 0x28963ad874d8f72 0x21ce48b88730035) (w 0x6a513c74d0f55 0x6a514c891126a 0x6a433c8f510ce 0x6a43bc8771236))) (q (q (w 0xea2515c8d910c6 0xf4c1eb8a2d851a 0x28c62c38846945f 0x1c141f586d30e55) (w 0x28d620c849a9467 0x1502506c3531419 0x89c154453d8a7a 0x228405289388a83)) (q (w 0x21dc04d893a946f 0x24ec05288a29473 0x60c00881809477 0x60e43d801a8303) (w 0x1d023a2c7a10e89 0xee441d487b8f72 0x217c00d4a3d875a 0x4440a44a3f9176)))) (q (q (q (w 0x1b6c3874149868a 0x29063a287388e1f 0xcaa521c2610555 0x14ac4684a45844e) (w 0x1d6a523c8c3117e 0x1ebc3d64a4990f6 0x292e12182168f5b 0x155c433817b11f5)) (q (w 0x161a526c4d101ba 0x85a36cc6d90ec6 0x217c449838b0586 0x293e14688b5118e) (w 0x22cc528c2bd042d 0x2832529c9931122 0x22d4463885f071a 0x295e05282aa94ab))) (q (q (w 0x28341dd82bd1129 0x283643188e5116a 0x294e52982c31165 0x21c64a98871042d) (w 0x85a52cc72507d5 0x1a8c448c9931122 0xf524c9c34f06a6 0x28344788217073a)) (q (w 0xd3c1a9886311ca 0x80c369870490c7 0x1c163a085108da7 0x6da52dc3af106d) (w 0x5e444b8a5d8132 0x235445b88670776 0x298608581b494bf 0x235452f8a6382ea)))))) (q (q (q (q (q (w 0x2996335869694bf 0x292a528c2c314a1 0x1a5c34d85ab0cde 0x78c0a44a4b83f2) (w 0x217c531801a8293 0x227242fc8b51176 0xcaa533c09b0132 0x21ca534c1f903fa)) (q (w 0x29ae0be817902ea 0x5e4536c0990375 0xf841f2852494df 0x29ce1dd889694e3) (w 0x29d647b88b7014a 0x29d41d883af142d 0x219c1d78a3e94eb 0x29e60bc817514ef))) (q (q (w 0x29ee47e83af1185 0xf4253ec0a50375 0x283c2c54a7f8596 0x2a0e3dc87349503) (w 0x2a1e2488a858eb6 0x1d0c3a7c7af0e9d 0x22cc16589aa8f5f 0x16d43ba87469513)) (q (w 0xb441ea4a8b8a22 0x7e40fe8324951b 0x2a461f08424951f 0x2252549c3010649) (w 0x20e254ac8350772 0x2a5654a83bf076e 0x294254bc7a10e71 0x294654782271526)))) (q (q (q (w 0xaba547c2270b85 0x10940318a93844e 0x109604e84a1093e 0xdf61bf837d105d) (w 0x24221bfc6a910a5 0xec441a4a998d52 0xefc44b4a9b9076 0x171254dca9b0766)) (q (w 0x242254ec3e107ce 0x17242da4a9f8d4a 0x2a8e42688511543 0x1724551876f0c79) (w 0x6a551c84d10a2 0x6a42dc85b1136 0x2a965388a6994d2 0x21b6488886d0035))) (q (q (w 0x2152553c30301f1 0x9a41554aa39546 0x192a555c09d1553 0x189c3074a05940a) (w 0x15dc1d081a28c4f 0x8be0fc822e8743 0x1924322843b0bdd 0xc1432982f48aef)) (q (w 0x86c16182ac955b 0x169c2d58694955f 0x2ace17583269563 0x10fc3254ab5821a) (w 0x11d42674ab78872 0x2ae625084a30872 0x22c236bc6d70f1d 0x25823c7c89f0a56))))) (q (q (q (q (w 0x2aee410897f0ad6 0x2af62d4847d0c61 0x2afe1fa83f9099d 0x1a2a560c7b90ef9) (w 0x26fc31b89c99392 0x2b1620e84a09587 0x2b1e105821106bd 0x2b2602a805b017d)) (q (w 0x1912565c9e70ef9 0x8441ae4acd8c22 0xc1c1d44acf8416 0x2b4e3cd868a95a3) (w 0x2b2e31d8acb0bf9 0x1e7c35d86d50f61 0x18be2d4862e8dab 0x1b123cec7ad0f39))) (q (q (w 0x1c37e879f8f4e 0x94c12c8ad58406 0x20e404a87c684a7 0x14e43444ad791b6) (w 0x1b1c362800695b3 0x1b1e2188a908d8b 0x1b7636e877d0bf5 0x1af43bec7ad0f15)) (q (w 0x2b7601984a095b7 0x127a56fc17710ed 0x2b8625186c78d8e 0xa1413b4ae388ba) (w 0x2b9e1d483d095cb 0x82c1068ae985aa 0x2bb626183fe95d7 0x2b6236dc6db0e2d)))) (q (q (q (w 0x3f40dd4717866a 0x7fc2d2859695b3 0x2bbe05081b88b2f 0x162c578c9d30d15) (w 0x279e4f3873495e7 0x2bd62e484bd0c79 0x19e24e4c9c90c79 0xb2c428467989fe)) (q (w 0x2be63c8878095ef 0x2bee143828d0555 0x17f257ec23d0555 0x13e4275425784ae) (w 0x2bfe1a183d089d7 0x2bca580c5df0c85 0x1a22581c4bd0b92 0x29442d4b058cc2))) (q (q (w 0x171c3454b078142 0x2c2e30986bc9613 0x2c3605080310375 0x384184850101f5) (w 0x2c3e309863a8a03 0xc9a588c7a10ee5 0x128a589c22f047e 0x16424f4b158832)) (q (w 0xc401a8524962f 0x2c6e052849e9633 0x128a58ec05f0555 0x276c39a4b1f806a) (w 0x192412485ee93b7 0x1a744844b218c86 0x2c9620d85249647 0x19ea593c20b06c1))))))) (q (q (q (q (q (q (w 0x2ca6349869b0616 0x1a22595cb231219 0xa1c1534b2d8a5e 0x2a6654c88d4965f) (w 0x2cc62e386610d25 0x1a4c34b824d0bd9 0x18f43b785b49667 0x2cd6124869a8edf)) (q (w 0x128a59bc26d055d 0x2c4c1954b39814a 0x1fc43f3801a9677 0xf5c18383d48fcf) (w 0x1c3cf87248fe3 0xec01b879f87d6 0x4d409b80e901ca 0xc041e94b3d8392))) (q (q (w 0x816102801a967f 0x2d0634985ab1651 0xcaa5a1c08b036d 0x28cc1014b4585da) (w 0x25340af881c9467 0x16562d28594968f 0x15fa5a4c4330841 0x16222bec57d07f2)) (q (w 0x1d943c9457f897a 0x2d3616482aa9697 0x4da5a7c2e5064d 0x1e7a5a8c0390676) (w 0x170a5a9c445089e 0x14225aac43b0862 0x191228dc51b0a32 0x2a142c04b5785aa)))) (q (q (q (w 0x2d6e257848f16b3 0x10a5aec6130bf1 0xa61258029086e 0x92e2888a490b11) (w 0x1e7a5afc1e707a5 0x1d4a5b0c4d709a6 0x17fc2aa87810f22 0x18ac1ff4781889a)) (q (w 0x1a2a5b1cab70c8a 0x17244eac53913aa 0x2d9e20c852496cb 0x2c5a57ecafd055d) (w 0x28942c24b1780c2 0x7840dc4b698aae 0x2d2e5a5876296d7 0x6ca5b6c16b036d))) (q (q (w 0x12325b7c08b03c2 0x18da5b8c589150a 0x14e42c24b73895e 0x2dde11e822e96eb) (w 0x16c63b585910b61 0x1c123b5c39f07a5 0x1cac1f547058f72 0x2de61de88928e57)) (q (w 0x1a2a5bdc63f0d25 0x1d943a44b7d866a 0x1c5639187148e93 0x2dfe31b8b4b0b01) (w 0x8ba5c0c32d07ad 0x2e0e19283270062 0x2a541de82ed1125 0x2e1e5128586970b))))) (q (q (q (q (w 0x5f441a4b898aae 0x1e9c3924b8b912a 0xca2392c3eb0ed2 0x1d142874b8d848a) (w 0x3641934b8f8ebe 0x2e4e11185c09723 0x1df435b4b958bca 0xd42104b978c6e)) (q (w 0xca25ccc5bf0b82 0xef45c54b9b868e 0x1d642d84b8b876a 0x1c5b086cf0b96) (w 0x144422784d7003e 0x1d044d984910a1a 0x1d943dc87770e6a 0x10242c087630eb6))) (q (q (w 0x90c2f645b1895e 0x1d0633086b68e6b 0x1d8e2888a490b01 0x147429281170aa1) (w 0x1ca639483ea973b 0x161a5cfc9d30d09 0x2145d0c48f150a 0x2a1e54385889747)) (q (w 0x20d23aac7650ea9 0xed444a4b85970a 0x2de65bc8834974b 0x2e9e54d817d13e9) (w 0xf423b9ca970ee5 0x171c3224a9786f6 0x2eae204848c9753 0x225a5d6c4190a39)))) (q (q (q (w 0x2e2c4498347174e 0x2e9e20084909717 0x165a5d7c3470d2d 0x904013459787ce) (w 0x2a9e0688aa6804f 0xbd22cac1ff0b29 0x7e411642f583fa 0x13a61f284e8845b)) (q (w 0x166233dc5ab0cf5 0xf84210459983fe 0xbce0fe82f28843 0x9c2276c3e509d9) (w 0x7ec139427183f6 0x9de0fd827684e7 0x119213ac1fb04e9 0x7e4118446587c6))) (q (q (w 0x27e62d389f88463 0x19da211c3e10845 0x7f417846778b56 0x27f62d589fc85e3) (w 0x9e233ec5ab0cf9 0xf8c234427983f6 0x119e1f1846688d3 0x11aa231c3e308c5)) (q (w 0xf8c4db446b87c6 0x17ae2d385ea936f 0x17c22f6c5a70bd9 0x16a431845f18b4e) (w 0x18b62d4862c8c63 0x281a2f7c5a70bdd 0x7f45564a0783fa 0x2c1e04d8b06955b)))))) (q (q (q (q (q (w 0x19e2275c3e509d5 0x7ec57246798b56 0x2d261f08b4895cb 0x176212ec1f304b9) (w 0x167c2ed45d98b3e 0x19a62d186688bb7 0x96a170c1f505c1 0xf64208425b83e6)) (q (w 0x163e0fb858e8823 0x29522c8c1f70b21 0x1cc1d04a55868a 0xe8604c8b3680e7) (w 0xb7a506c3451419 0xf1c52841f583ea 0x294652f89ee85bf 0x1092431c34510c5))) (q (q (w 0x7cc1294425802a 0x297e1ed8b5284a7 0x28125a9c3dd16c1 0x1b3c0034a0587c2) (w 0x1b4636880068d9f 0x1a364c6c9000d 0x1b3400346cb8d96 0x8e36f8022800f)) (q (w 0x80a027c6e1009d 0x1bfc10146cd8dfa 0x1b8638082028dbf 0xf02101c7030405) (w 0x1c6c1e046fd8e3a 0xfae39383ea8783 0x10ba37fc731085d 0x1ccc239442f8e5e)))) (q (q (q (w 0x8e3d0802288e7 0x11ca217c7a1085d 0x1ee402744738f22 0x1bfe3b286fe809f) (w 0x1bba374c7230dd1 0x1c8c37b46ef8e46 0x1c063d387688def 0xf02381c7a70e0d)) (q (w 0x1ea436443c18f4e 0x1b2e3cc86ca8d93 0x1cb236fc7990dbd 0x1e1c00347078f0e) (w 0x1b863c386e0800f 0x1b3a1f5c78707d5 0x1d6439446cf8eb2 0x1bd638f86f48e37))) (q (q (w 0x1b42386c71f0e19 0x7e400d46d18e3e 0x826104801a83f3 0x6a0ffc1ff0035) (w 0x7f400d41fb83f6 0x81e103801a83fb 0x6a38ec8330035 0x222c00d471f90fe)) (q (w 0x1c9e443801a8e47 0x6a394c80d0035 0x220c00d472d911e 0x6e3e0801a8e5f) (w 0x85a006c00d042d 0x5c10b40138026 0x85e4348216802f 0x16422c7c3df0b1d))))) (q (q (q (q (w 0x16742c7459187be 0x16462ce85908b1f 0x16520c1c91f0305 0x16942cc459587ce) (w 0x1cc612189f88b33 0x85a0ffc3e703fd 0x20fc38e4217923e 0x1c7e491871e8e3b)) (q (w 0x1c9a391c92f0e45 0x206439447279256 0x1cb6499872c8e53 0x6a397c9270e5d) (w 0x24212401b8f96 0x1cce0aa8a4c884b 0x1cda3acc44d1755 0x17bc32547658e9e))) (q (q (w 0x2c8431782910416 0x1e1e1a388928ed3 0x224a3c8c3b5112e 0x2e143ccc3b50246) (w 0x4c00681fc8f43 0x120624086488f4f 0x173e2e785d11465 0x1ea600580d91675)) (q (w 0x11a23dcc517064d 0x126e250849b00ba 0x190c32582910c5d 0x1af451385588f83) (w 0x1f2e1c0856b02be 0x59c0db80510339 0x20ce1cd83d4901b 0x1ae2434c0d909d1)))) (q (q (q (w 0x216a43fc63b0efa 0x220e0098017001a 0xf541a9834f05a2 0x612443c8a707a6) (w 0x464193488b8016 0xd1c48fc2ef111f 0x24ce268850e9247 0x14924fcc23d0649)) (q (w 0xdec1ea4a27883e 0x2c861a287e8949b 0x2d86041840d0921 0x143a5d5c7650aa9) (w 0x1e4a5d8c5570f5e 0xef43c34bb38eaa 0xd441aa88828f0f 0x1e6454a4bb5914e))) (q (q (w 0x22ac35688948f33 0x1aec35b83810c26 0x1e663cc8894976f 0x1e425dcc73b0925) (w 0x12823c8c89513ea 0x2eee02e80091522 0x2ef631b89e70919 0x216a5dfc6250c91)) (q (w 0x22525e0c11f0232 0xb40fc4bc382d2 0x1b5636a8688978b 0x14323bdc71b0ef5) (w 0x17442d4a419482 0x2f2604781b8978f 0x28ca5e5c0d510b5 0x18f25e6c61d0c36)))))))) (q (q (q (q (q (q (q (w 0xcb434183d70562 0xf4c14682d8979f 0x2f3c3454bd187ae 0x1e6c34287890f36) (w 0x5ec0bb885a979f 0xb441c683d497a7 0x2f5e309863697ab 0x155a5ecc6610d2d)) (q (w 0x2d7a5edc1570ad6 0x2a54449838f068a 0x2f760d383bd1536 0x220a5efc6ef1679) (w 0x44c2904883914e 0x2f8e34e88ae97c3 0x134428e4be59166 0x13b25f3c5550802))) (q (q (w 0x2fa6291851d01b2 0x16fa5f5c2d707a9 0x105c2df4bed8b32 0x2fbe1a78882882f) (w 0x2fc6324843b0c89 0x192a5f9c1130a45 0x1a944574bf585ae 0x13400f86d097ef)) (q (w 0x228200fc491091a 0x1a9c457404d8d42 0x22aa5fdc8a117f3 0xe5c0094bfd97ee) (w 0x289e0928a2697ff 0x1612600c4010a45 0x301635d8c03941e 0x1702603caa7029d)))) (q (q (q (w 0x1612604c5c5086a 0xcb45844b8f971e 0x302e20f85229613 0x16fa606c0db064d) (w 0x18443264c0f8802 0x273e4e788a89823 0x2fa2609c6a9115d 0x1f0260ac3f50862)) (q (w 0xc922efc3f30bbe 0x1dec2ec4c1785da 0x30661a383d08ef7 0x161c60dca0f0d79) (w 0xbd260ec5730702 0x307e195832905fe 0x2e9a610c11f0456 0x2e9e0dd852300fe))) (q (q (w 0xffa4dbc4f5136d 0x16fa611c53f0a76 0x178c20b4c258bc6 0x151c2a283fe882f) (w 0x309e1ab83d68a8f 0x1a52614c67b0d2d 0x2ca2615c6730682 0x96a616c3f50876)) (q (w 0xcaa617c6cd0e06 0x2cc431b4c3185d6 0x1eb43b086d70d6e 0xd0434b4b318eba) (w 0x17b4106867a9867 0x1ed425286d8986b 0x16145128558986f 0x30ee252864a9873))))) (q (q (q (q (w 0x2dfa619c66f1865 0x177a61ec4af0c26 0x2d2c2c345df8872 0x31063548894987f) (w 0x273e2008409139d 0xf42392c7250b21 0xbb45c14c43871a 0x311e3098bfc988b)) (q (w 0x31262c887010d99 0x312e40781df1069 0xffa626c2490bd9 0x10642df46238c46) (w 0x31460ea87e8989f 0x278e20d89e30a45 0x314e2f485dd045d 0x315625e81cf0b0d))) (q (q (w 0x28d44f18bc70941 0x2d2c31d49e38832 0x2f1e0e787c2946b 0x10644f180d90a45) (w 0x104c5f449e3975a 0x16c24f4c5787ea 0x316e43d850c98b3 0x161262ec11d16cd)) (q (w 0xe6444149d393a6 0x137c1ff4c5f873a 0x318e1a383d298c3 0x1c6e38d87950cd1) (w 0x14823cac5c70b85 0x190a632c4e5023a 0x12fc576447788ee 0x319e16a888295db)))) (q (q (q (w 0xf52634c4130935 0x77c1ea4c6b852a 0x126c21a87c098db 0x130c1f986a70d4a) (w 0x31c6200851098df 0x16225f7c2cf17dd 0x1622639c6371696 0x13d42764c758a56)) (q (w 0x148c06c8bac98ef 0x3545b34c798832 0x2e7c2c44c7b81ba 0x31f601b8132973f) (w 0x8b220ac4151849 0x2d2c31e4c25847a 0x320625e857f18ff 0x2fca5f7cbef0fd1))) (q (q (w 0x304c44a4bf38a7a 0x321608c81b49907 0x144e2aa87af0a25 0x1a5a643cc5f07a5) (w 0x1a7c4554c898ce6 0x319e1688c669917 0x1a6a646c5dd0b7d 0x183c3584c8f86aa)) (q (w 0x197c0bd806100be 0xfe427a81b70c62 0x44442d854b0116 0x16e411587990232) (w 0xed44498325064e 0xe2c1808895152a 0xa342f6888317a2 0x10fc1eb83d30492)))))) (q (q (q (q (q (w 0x1af2318c68d0d22 0x1d743d68c91988e 0x22b42b38c938b0a 0x12f460e4c958a4e) (w 0x77c3e1880f192f 0x225454a861303ca 0x6f435586af1156 0x2edc0f4880e9933)) (q (w 0x18e425e86b50f86 0xdec1e882b10c7a 0x1b5c3d68c950d6b 0x159c2c287610eba) (w 0x149c4568c991142 0x2ede0de86910b8e 0x32560ef838f1529 0x326e2b98c1b0b09))) (q (q (w 0x228c4598bb70c61 0x310c1c588828c63 0x203c2b98c92976f 0x6f41bd8c93992a) (w 0x92412683d707a2 0x228c45988ad0be2 0x18c6318843f0a4e 0x1a5464ec4ff0cf5)) (q (w 0xef41928892993f 0x15fa5c2c835170a 0x220a51ac4bd146a 0x28d43e182d3059e) (w 0x19bc35288ab0c26 0x22cc45688af0d2a 0x6f41e882b10a4e 0x328631888a307a6)))) (q (q (q (w 0x3012651c30f0d29 0x32544078ca58ae6 0x301264ac37b037a 0x299a602c573039e) (w 0x6dc12588ab139e 0x21fc0b381d50c26 0x44444f885b0fd2 0xca43d080fd023e)) (q (w 0xed4449891f064a 0x3014407838f112a 0xb4c5c287c3097a 0xac41468883047a) (w 0x1a543308c9507ae 0x32841bd8ca3115e 0x149c45188b3115a 0x304c3c846318c62))) (q (q (w 0x184c35688aa8f43 0x1f0c0ea8a3510ff 0x18c63d08630939f 0x175433183871465) (w 0x1adc35e84b50972 0x1b5c3d6863b0c72 0xbdc2c287610eba 0xb3c40788830ae6)) (q (w 0x28d43e182d303d2 0xac442c8899114a 0xf441e98c47037a 0x1e8645885271146) (w 0x224c64ac1110371 0x272e2e489ca9943 0x1f0c0888c511469 0x8f416988930652))))) (q (q (q (q (w 0x225454a8883076a 0xa34158838f072e 0x107458b8bca98a3 0x25425081b70372) (w 0x22a444e87c3106a 0x129425784bd037e 0x18e431d85850b92 0x1ecc3da86d71442)) (q (w 0x314440785730d7a 0xac45fb88ab0c26 0x2f2e1bd852707ae 0xdec5e581bd1925) (w 0x22c429388a30f42 0xb3c3e147a1915a 0x1fa419e89eb1106 0x9141de8bdd1126))) (q (q (w 0x158c0a281a49797 0x12f44f585810fd2 0x220c167828f0f86 0x17ec12a889497bb) (w 0x1c04369858f0d52 0x19943318a590e56 0x1a242ea85d3096a 0x1b5c4e386390c76)) (q (w 0x1d6c3b0875f1582 0x184c42c8899114a 0x310212ac8af1406 0x2f7419e8893076a) (w 0x149c35288ab04aa 0xf5412282b1065a 0x5040dc44b5915e 0x1f0c41a87e9012a)))) (q (q (q (w 0x12f40df81cd113a 0x2fbc3e14141895e 0x9542c281cf039a 0x203c2b986a51156) (w 0xac412288af096a 0x12d6196852707aa 0x220c1da83431125 0xc1c1c7839b112a)) (q (w 0x16140a0858097bb 0x184c35e87b51442 0x15cc45786a51156 0x12d41bd8bdd101e) (w 0x304c54a41418a4e 0x2fbe0a081df096b 0x2d742fd844b04b5 0x1c04381872b0b1e))) (q (q (w 0xe1c1c086cd0da6 0x2f3435286bd1156 0x174c3328663115e 0x1a2c34485c90baa) (w 0x1d7c56087ad138e 0x15cc2c2875b0eba 0x5040de8bef101e 0x149c42c8899114a)) (q (w 0x18d43454141865a 0x15bc35e444b8d7a 0x2f3438c872b0712 0x198c13d86e10da6) (w 0x220c2ea85d30cca 0xcf41a1868b0d12 0x1d7c44987ad138e 0x15fc1dc83bd0eba))))))) (q (q (q (q (q (q (w 0x7a40ef87c3106a 0x216444c88a50312 0xe260de832d0786 0x18c445881410f41) (w 0x50645188b3115a 0x15be33286631799 0x1fa2318c47900f1 0xccc04a87019942)) (q (w 0x2f3444e87c30676 0x1a2c25784b9097a 0x2264452863d0c72 0x1754345823510b2) (w 0x1c6619d868a8667 0x2c8444947a18baa 0x22ba590c3bd0382 0x220c11e8b85970a))) (q (q (w 0xf5c1468a950716 0x174c31e4bef87a6 0xccc2b744b98972 0x22c433286630972) (w 0x1af43308bef0d2e 0x1b5c3d689c70d76 0x22943b0875d0ebe 0xf5c15888591132)) (q (w 0x1c02199c3d306f6 0x203c1da8095039a 0xe2c1cb8895152a 0x22743e182d31106) (w 0x16142c084af097a 0xf4c1eb828d0666 0x3dc27d85608667 0xac42d880d00ba)))) (q (q (q (w 0x224c0da8c850222 0x2a541da8b6d02d6 0x203c1c78397112a 0x158c2b385731142) (w 0x198434b88b08e03 0x1eb431e86bb0d02 0x161c3b0875d0dae 0xb4c0df87c3097a)) (q (w 0xe2c1c78883101e 0xa341588835152a 0x1c04199837b07ae 0x2cd4441480d87a6) (w 0xf5c1468697061e 0x2e45e84b3587a6 0x44c0a881b9048e 0x22c43c785390fd2))) (q (q (w 0x1c04199880d166a 0x2e645683d707a6 0x28d2199c6b50d75 0x12d40f287c3188e) (w 0x6f445683d10562 0x22cc45181410172 0x1ad60af8556896b 0x1eb425a837b1921)) (q (w 0x6f445685850eba 0x22cc45181410172 0x1b5c3d68332896b 0x8ba199c7610eba) (w 0xc9c192812513c6 0x220c29682e3113e 0x1f0c0f582cf0fd2 0x129425784bd113a))))) (q (q (q (q (w 0x92433083330b0e 0x224c34d86970b8e 0x6f441a8a95077a 0x1b5c2e3863c8667) (w 0x12f42c387610d36 0x6f419981e50f86 0xe1435d43338562 0x18ec2ea8681179a)) (q (w 0x1d7436b87ad0c7a 0x1f0c25e85870ec2 0x1fa45af81eb101e 0x22c429885350a72) (w 0x22941e882b10666 0xcce0de88591132 0x2e12406cbd90d75 0x2a545db869b0486))) (q (q (w 0x161c25e87c303ca 0x6f440687b51442 0x203619983cb06f6 0x1eb435d856f0d79) (w 0x2edc2c382330eba 0x78c3e18a95097a 0x14d429c87e903d6 0xdec1e5880d1162)) (q (w 0x226445284b50666 0x2e40de88ad10b2 0xcce45988a30282 0xccc2b38c991141) (w 0x228c45988ad0172 0x273c3f440b98282 0x1e445da8357059e 0x15bc51a43338562)))) (q (q (q (w 0x1e8425c86890f86 0x1fa436b89c7059e 0xd143b0875f1106 0x2c844498585067a) (w 0x216444c88a5077a 0x12d612282b1065a 0x22bc35282551155 0xed45e1880e84ab)) (q (w 0xcf43f48893039a 0xb3c0db8883069e 0x12f444e87c3012a 0x9542c28581095e) (w 0xccc45884b5106a 0xcb41ea82b1048a 0x1e441c68bb48667 0x1eb44e3844a896b))) (q (q (w 0x112e3ae875f04aa 0x25444182930185 0x1f0c3f4889d06a6 0x73425284af106a) (w 0x16142c08b21039e 0x203c25a88b10896 0xdec1e3830717ba 0x68204ac32d0666)) (q (w 0xcce5da8b8b051e 0x68414780b705b1 0x2f2c41a816b16da 0x91419988b104aa) (w 0x228440783d50562 0x158c2b385730e02 0x25619688ad012a 0x7542c3887f1661)))))) (q (q (q (q (q (w 0xb3c3f487c3097a 0x2de3c88bb506ae 0x147c0a584fb01f1 0x5e442d802f004a) (w 0x284c53181b902d2 0xef444a88350226 0xd3c1a28893076a 0x1e3c29c852b0fd2)) (q (w 0xccc40740259162 0x158c2b385731142 0x9425a83d5016e 0x1e42012c8ad012a) (w 0x12f42c38b3110fe 0xef441a81e50f86 0x2560de83471126 0xe2440783811905))) (q (q (w 0x22cc45685850896 0x2de205bc1bd065a 0x22c212ac1e3068a 0x944568095016e) (w 0x22cc45181410172 0x20d43c388b0816f 0x15cc40781df0712 0x2e401288ad016e)) (q (w 0x2de45988a30282 0x224c2b983bd1895 0x14e44588347012a 0x9412a87e9016e) (w 0x228c45988ad0172 0x3640fc40258282 0x59451f40958062 0x1faa05cc059016f)))) (q (q (q (w 0x73c40841138226 0xcce54184908283 0x234452385390225 0xd5e1c086bc8227) (w 0x27921c4c2510555 0x2c9420d852309ea 0x174c2ea8bcc8897 0x2de0b380b6896b)) (q (w 0x271228fc0970555 0x4c51f445588aa 0x1f12380c8c7002e 0xa8c61247878962) (w 0x180c321480d805a 0x20d62b48b688c07 0x233a43fc00d0e01 0x162446149c58d4a))) (q (q (w 0x278e2c685be939f 0xab2509c2cd0555 0xb041554a478c82 0x48408d8a3e9643) (w 0x42c0dd4b318a4a 0x1a9c4674b3582ee 0x2e2e27a84e8970b 0xaba5dbc69d119d)) (q (w 0x232a5e1cafd0462 0x159c2c049c5938a 0xab457282ae9797 0x2f7613b82a897b3) (w 0x2fbe467869d11a5 0x19225fbc2cd0559 0x271c3424c258c0a 0x311e05284a09883))))) (q (q (q (q (w 0x2b4a434c4f510d1 0x11d42344ad390f6 0x314632288cc9897 0x1552648c4b116e1) (w 0x1432649c585144a 0x28fa2adc55b0f5e 0x123a3d7c17902ea 0xfd42a74c99950a)) (q (w 0x10bc3af454d8a9a 0x10be01d81d50b12 0x1c022a7c8c710fd 0x20ca380c39b072e) (w 0xe5c1e94833859e 0xe6c1cb854e90ff 0x1a2c4ee85b49943 0xce4653c5c913bb))) (q (q (w 0x68406781a49953 0x32b612182309957 0x77c2c385731021 0x7941eb4caf837a) (w 0x32ce10f82a89963 0x32d61c6838b0a9d 0x32de3e284b11185 0x224c50b80930f0d)) (q (w 0x32e635488ce8f0f 0x32ee46684b30f89 0xaac25282b1161d 0x22f41db8893093e) (w 0x1f2c3d9844d0dae 0x32f61c086131616 0x32fe06a8b17147d 0x22d44088cbd17dd)))) (q (q (q (w 0x1ebc05b806100be 0x14b43f5810f147e 0x2c2a5f7c1b701aa 0x1aa446988b50702) (w 0x107405b88110d3a 0x110c22688bd0946 0x1d343d68559119e 0x2fbc2c0875b0eba)) (q (w 0x10764e281b702aa 0x2fbe1a783530a9d 0x12a4246846f0c6d 0x26ec3c487770e7a) (w 0x330610c82ae997b 0x2022661c6a710a5 0x2a045854cc58702 0xa3c03a4a81897a))) (q (q (w 0x2cca03ac649090e 0x148a594cb29186a 0x7f261ac51d012a 0x15da663c0d70056) (w 0x1322664c20b0582 0x33363258ccb93fe 0x6ea667c4750991 0x148a668c11b02ee)) (q (w 0x35c0fe4cd398ee 0x335e353897a99ab 0x2f0c118820b04ed 0x2f0c02f8cd997b2) (w 0x312e62584a099b7 0xd1c0f74cdd9672 0x33861e681ee99bf 0x338e157805f17b1))))))))) (q (q (q (q (q (q (q (q (w 0x26de25089b70a45 0x339620d8b251672 0x108a673c4191785 0x14942908ce98866) (w 0x33b6113832899d7 0xaba677c6a712b5 0x2ce2678c1fb03f2 0x33921f1c3e107c6)) (q (w 0x337a672c0a50242 0x51c01485510182 0x2b9419383f908f2 0x12543068cd908d2) (w 0x51c67044798826 0x337e16581ee99b3 0x18c11884191671 0x29415682ab047e))) (q (q (w 0x10640318bc299c3 0x21ca679c4a1093e 0x8b267ac1210236 0x8b62df85c50486) (w 0x25b267bc6bf0751 0x13d42914cf98b92 0x2b7a67dc41b164a 0x2845624adf82f6)) (q (w 0xca419e82f4958b 0x46c0da4cfd8656 0x340620c85c499ff 0x1c8a116c4190459) (w 0xc9a681c09b0142 0x8bc106823f05ea 0x2d2c2c54d05983e 0x2ac44c8458b961e)))) (q (q (q (w 0x1a942cb860e9a0f 0x1c0e38186cc9a13 0x106458a89b716cd 0xf7c2ce8ad4936f) (w 0x342e1688c428b3b 0x343621f84350a45 0x1a9c2ae8b19183d 0xa2c14b80649a1f)) (q (w 0x14840178ce8852f 0xb460f4d118a4a 0xbc2e24d059a0a 0x15442904d13805a) (w 0xfcc5008c689a2b 0x47c08c891498d3 0x24008812a9a2f 0x15cc1c08ada9a33))) (q (q (w 0x255c4af8613161e 0x6ea56dc6ab0d42 0x47c66a4d1b9a2e 0x1ae268ec329064a) (w 0x8f4573479d8f3a 0x47c117820d0416 0x2a42573c327064a 0x2adc31144c38986)) (q (w 0x10d621a8a908c47 0x2a4268fc2990025 0xddc1574d218866 0x2b52692c0351a47) (w 0x642033c06700d2 0x1242034c15b01ca 0x12bc3e64d278812 0x274453988b69a53))))) (q (q (q (q (w 0x29ce2578c7293a3 0x31ce1df83bb106d 0x34ae2578c990b11 0x23f441d81c50f91) (w 0x34be2b985849a5b 0x1a62698c4af091d 0x156234cc4390876 0x34d62b48d33970e)) (q (w 0x1c2e12d86cf0e15 0x2634009800d0e45 0xb0c15e800c9a6f 0xb0c15e87a69a73) (w 0x34f614382769a77 0x7ec1544d3f8552 0x7e410b8013001a 0x28aa6a0c013001a))) (q (q (w 0x350e4728013001a 0x28aa6a0c2171a81 0x26450d8d45876a 0xa6c0da81b7021e) (w 0x43c04f81b89a8f 0x35166a28a3e9a93 0x352e46f83b51181 0x351c6a4817b1a89)) (q (w 0x20de50e88369a9b 0x353450ec17714c1 0x2e961dd8ba49a9b 0x2e9452a83b71125) (w 0x19244664d4f868a 0x123a6a8c4a50966 0x27123b2c5590eca 0xa546a88765089a)))) (q (q (q (w 0x57c14382ab00fe 0x234c50b87c50ad6 0xe741cd8a551022 0xa1c15580930536) (w 0xf541c68d4f068a 0x1134259876494ab 0x354e35288ec9aa3 0x1d942268d5591d2)) (q (w 0xaac04c884a9aaf 0x35226acc2690026 0x356e006884b03c6 0x356c6ac81831a81) (w 0x2d6a6acc54f077a 0x78c5314d5b889a 0xef46ac80171096 0x1645e24d598a9e))) (q (q (w 0x32e25e2c2ab0552 0x357e1bf8d5d877a 0x35641c683d503c6 0x35661a9834f068a) (w 0xd140f18c7304a9 0xe341dd888284ab 0x356412a83d5196a 0x35661a9834f068a)) (q (w 0x35646a7825507a9 0xef41dc88b484ab 0x353c53088369a9f 0x353c41b8a619a8e) (w 0xa1c45d8bc49a8f 0x78c1ea8bef1a8e 0x356412a8d4f106e 0x29546a54d61868a)))))) (q (q (q (q (q (w 0x2fbc6a38d6102ee 0x353c41b81e304aa 0x355a52ac3451ab2 0x24c46d87c70962) (w 0xaac6a5807f014a 0x15cc6a7883702ee 0x298446c8bc502aa 0xf541cd82871026)) (q (w 0x29866a7883703c6 0x29846a3c0171a85 0xed447288e110c6 0x353c41b81e314aa) (w 0xd3c1a28d5904aa 0xaf4449425586a6 0xd141da83b717de 0x2640fe837890c7))) (q (q (w 0x85c6a481b70542 0x35444364a5594c6 0x33c4397807f014a 0x6c394856b0d5a) (w 0x5e40aa8a6b0e4e 0x29546a48a6182d2 0x85c16482cb14c6 0x5c38e4a55857a)) (q (w 0x29544258d390026 0xaf42a78993077a 0xf341a9834f068a 0x9544318a0d078e) (w 0x29566398b789327 0xbce1bc86a905e5 0x2c1c2b58d511139 0x6e452988ab00fe)))) (q (q (q (w 0x203c08786a30d5a 0x5e40b488a110b6 0x2954179815502fa 0x1f0c5318887115a) (w 0x29544418285059e 0x29561dd8cb8910f 0x218c5068993110e 0xd1412a83cd078e)) (q (w 0x20da12ac353069e 0x5c6a048639a9e 0x27bc1d98a5a910f 0x34009871c9327) (w 0x279c24749ef9096 0x279e259844d161e 0x27ba506c37f1071 0x1a1a4f7c84b002e))) (q (q (w 0x28f4506479d8f3a 0x5c4334a5b84aa 0x2de6480800d0026 0xcaa5f7c2c11789) (w 0x2a62639c225022a 0x296c1d98255147a 0xaa418d837894b7 0x184c2e4879c9a83)) (q (w 0x354604f88668f3b 0x23541db82a9112d 0xa1c4848111168a 0x2f126abcb79051a) (w 0x76c44b81b502ca 0x356646a83a5076e 0x1914325847d0c5d 0xe8c1b682a89ac3))))) (q (q (q (q (w 0x27441ae8acf048a 0xd246ab4acf860e 0x1acc52d8255159e 0x1aa46ac4acf860e) (w 0xa1c14681111212 0x2b3c11f8b7906ba 0x95435988f514b6 0x27c57d435d860e)) (q (w 0x2b3c11882a8959f 0x27445bc8287051a 0xc1c1ae834d06b2 0x23ea1acca5b04aa) (w 0x198c3cf435d8d5e 0x1a1c2238451080a 0x271c698849116c2 0x2dcc3c4878d1506))) (q (q (w 0x114625886130b92 0x2b3e22684b11a69 0x95445b83b51531 0x355e17789089a63) (w 0x44419582551a62 0xcaa6accd3114b6 0x2646a84d6381b6 0x98404f81fa9aa3)) (q (w 0x359616082a9055a 0x78440a8c970f91 0x6e430981bd03b6 0x225c6b28d51120e) (w 0x24245a288d5076e 0x6e264bc11111ea 0x35a65f08d67828e 0x2de46ac8c9711f9)))) (q (q (q (w 0x325e698833f0692 0x3542698c25514b6 0x35660da81b901ba 0x1dd447c8c010b69) (w 0x2da43a9852b0d02 0x23f42b5815f0aae 0x6f40ed8147102a 0x23ec1db88971ab2)) (q (w 0x1aa435384d111aa 0x296c088831b0cbe 0x95448486610432 0xed435488d48d03) (w 0x240c4848681116e 0x34c42f9859504aa 0x337456788f68d03 0x20543e488fd11f6))) (q (q (w 0x76c0f0815502fa 0x17cc6a481bb037a 0x2354087809f0012 0x22dc11883b5006a) (w 0x95452d8c0193a2 0x2f826b5cd31047e 0x2b3a674c52519d2 0x1f2447e8d6d82be)) (q (w 0x6f40ed81e1102a 0x13fc020814a9adf 0x197c06789fd07ea 0x6e46ac8d510126) (w 0x225c1128d6f036a 0x242435488d5076e 0x296c088867f047e 0x16546988d6b0636))))))) (q (q (q (q (q (q (w 0x33e35982550be6 0x14ac0a5c9d30d11 0x23f45f0856b11f2 0x6f40ed8147102a) (w 0x35be52d8255065a 0x2bbc6b8c0a5045d 0xb46b84d738372 0x12dc1c28a329ae3)) (q (w 0x1a1c2c386bb0ba2 0x14c44e3875b0f56 0x2da43a8874d0a6a 0x35c40dd81550aae) (w 0x1f2447e84d10ad6 0x76c0f08d6f102a 0x33c47b8d73037a 0x219447f88f3065a))) (q (q (w 0x2de413d8a5b0222 0x34c46b5823f067e 0x33e12a89030d02 0x219c1db8225112d) (w 0x6ec0be817b11aa 0x23e225bc111166a 0x138c60285318a56 0x205447e80e10702)) (q (w 0xde40ed814311aa 0x24c0bb8a1d0f92 0xb411782a51aa2 0xc6c06788fb096e) (w 0x296c3408d6b0222 0x34c411f835904aa 0x50e0e78ace819f 0x33c485834d1801)))) (q (q (q (w 0x95452d8d31047e 0x5d40bc8866819f 0x8a41da8a5086b3 0x235225bc9d1116e) (w 0x8ac44b8359076e 0xd6446a4535844e 0x274445b8229076a 0x11341ae45358a6a)) (q (w 0x161c3ad8a83091e 0x15cc03f8a750962 0x20543e488fd0376 0x76c0f0813d11aa) (w 0x22dc25b83b5037a 0x95452d80cf0a6a 0x12c42268ba086bb 0x225c1db8a98896f))) (q (q (w 0x33c12a835d044e 0xd764f688d4819f 0x171419582ef0b31 0xedc45b88971aa2) (w 0x1082340c8f5076a 0x36c64246879812 0x33c64b47518656 0x2412067ca5b04aa)) (q (w 0x95406789ed953e 0x287611f82a8819f 0x7845e44a51848a 0x2e862b48c3e966b) (w 0x2caa600c9bb0b65 0x29d2067c255019e 0x239a64bc07f096e 0x100420485c7151e))))) (q (q (q (q (w 0x2a0c4e384910d16 0x14ac2c4875b0ebe 0x2f8446d84b111ba 0x1fc05287c711c2) (w 0x6ec0de81e1028e 0x23bc52d832d036a 0x33c4fa83ad069a 0xabc1318bd89a63)) (q (w 0x35be17788ec9ad7 0x35d606783ad05d6 0xcaa520ca410921 0x304c4fa4d759aea) (w 0x12da6bbc0cf0762 0x252c4d28d798ad2 0x251a6bdc96f105e 0x26644d089a708a2))) (q (q (w 0x1146496898b1112 0x25b4496c2bb13cd 0x11444d189491352 0x24b44bc44519af6) (w 0x25fc4bb8a3b12c2 0xa5466487dd08a2 0x2941bc83ab0426 0x76c0f0807f054a)) (q (w 0x1aa40da81bb037a 0xec435186ad0d5e 0x102462d4451818e 0x27dc46e875b0a56) (w 0x24b626884e709ca 0x23b24c5c6291991 0x239c47784b1125a 0x27cc0dd492d875a)))) (q (q (q (w 0x316e0dd8a5a93e7 0x6d4698892d11c1 0x236c62d80930f8e 0x35dc113845113e6) (w 0x9541968d750636 0xcfc06783ad14b6 0x27c0dd4451869a 0x171c547871e925b)) (q (w 0x124434584010812 0x1d6c3af8a83138e 0x21dc258852b0b12 0x6d455281bd122a) (w 0x2c1c436872d0036 0x1fc04f80990126 0xec452d832d0376 0x27ce228834d019e))) (q (q (w 0x1d7c4e387950d15 0x22c4605878f0b12 0x1e3c2048a868f2b 0x22a42918c0b913e) (w 0x1fc016802f0f2a 0xfd435784ec8f2b 0x302c67485230846 0x1fc11788a9168a)) (q (w 0x227445184b1037a 0x6d40f087c3160e 0x15cc35188b29817 0x1ab43548bec98b7) (w 0x10043c7868b0b8e 0x2a0c4e38491174e 0x316c2c3875b0ebe 0x228c25887951816)))))) (q (q (q (q (q (w 0x7840a3880f0f86 0xcb40da81bd03b6 0x22c444d89f50692 0x2c1c44e807f069a) (w 0x33c1d8845114b6 0x51e52d81bb13e6 0x15a464b86ad1195 0x296c1d688b504aa)) (q (w 0x230212ac0cf075e 0x20443e282550d5e 0x6ec0de81db03c2 0x51c45a8a5b036a) (w 0x230c06783ad075e 0x51e06783af028e 0x42c09e8a1b036d 0x296c0a38111021e))) (q (q (w 0x4f606783af0762 0x22d20a3c4d116d1 0xebc1d682559972 0x8fc1534451819e) (w 0x12f44a24795848a 0x15a441749f38962 0x8941574bed8ace 0x237a62dc4511817)) (q (w 0x236c3e38813159e 0x5e40bd8c9791d2 0x5dc64b4ce982aa 0x29aa64bc15502ea) (w 0x21b43948a2b159e 0x33a464b801b0e5e 0x5d443b4c9782aa 0x18f2674c8e102f2)))) (q (q (q (w 0x7642b48d31987e 0x204c46f85c9097a 0x23bc47588e70f8e 0xeb40ba816502ee) (w 0x204c5d088de9aeb 0x7640b3817b0c7a 0x1f1c51585c9097a 0xeb447788eb11ce)) (q (w 0xf8c64b4ba19aea 0x6c67886ad03b2 0x35d45d0817902d2 0xb0415f822719d2) (w 0x316c15582af0562 0xd3409e80cf075a 0x15da62dca5b08a2 0x1dba6bac2130c4a))) (q (q (w 0x23ac2e482bb0966 0x344446e84091aea 0x86411382a311ce 0xeb446d88ef0656) (w 0x23c44c588ea8edf 0x15642da856b0b92 0x1cdc39c874f1622 0x344446e84090926)) (q (w 0x55410c822711ce 0x4f403f82130222 0x236c228834d11de 0x33c1d68a5b014a) (w 0x1dbc474844d0656 0x1f1c46d881311be 0x59406d817701ba 0x24c1a4834d02ea))))) (q (q (q (q (w 0x316c2288111014a 0x296c06783ad027a 0x35d6354892e8edf 0x2643b782071456) (w 0x33c1d68c5b013e 0x289c688476f94b6 0x35a60888d6898b7 0x5a3b7c76f1aed)) (q (w 0x2a926bec17511ca 0x2d144c64d7f813e 0x220c0888225001a 0x5e45348d818762) (w 0x1dbc10b8d7d1a86 0xcfc09e80cf075a 0x296c22881110692 0x7ec6c08d428edf))) (q (q (w 0x17c1d682171afa 0x29a412f8d7694d3 0x114419f83490ede 0x35de52d80cf027a) (w 0x8946c0c09f0559 0x29a41428d7713ea 0x4f4228833f0692 0x35de3b78a5b019e)) (q (w 0x23b44e38b050cbd 0x89c2c285950ebe 0x35ac295856903a2 0x2374477832d19d2) (w 0xd2453489f504c6 0x36c228833f069a 0x237c0b2881301ba 0x17c6bb8a2b02ee)))) (q (q (q (w 0xeb409e8a5b0ede 0xa94195434d819e 0x27d451580db069a 0x114402f8111075a) (w 0x1dbc52d80cf027a 0x97c42d434d9aee 0x29a46bb834d02ea 0xcfc06783b114b6)) (q (w 0x1dbc02f84510692 0x359c61a4349827a 0x7ec1958035005a 0x29c402f817506e2) (w 0x13840c2434d8222 0x27c17a81db1ad2 0xcfc0058c731a92 0xcac1528d6894d3))) (q (q (w 0x29a455280db01ba 0x17c1a4834d13ea 0x4f422881110ede 0x14d2067ca5b019e) (w 0x2cec143828507aa 0x6b415289f504e2 0x48c55280db0656 0x941db88ec827b)) (q (w 0x16ec32286a50d3e 0x2cec142828b0a6a 0x374292827104f2 0x48c55280db0656) (w 0xd2655f8b1a84f3 0xd1c2bb855108f2 0x108c14f81b9047e 0x10cc091832b044e)))))))) (q (q (q (q (q (q (q (w 0x6e40f7828b0426 0x1304611434d8246 0xd340f280c106c2 0x29c410882130512) (w 0xa7c0dc8029047e 0x48c19582270846 0x2d94483434d8866 0x30448584a5098a)) (q (w 0x240c03d8c2311fa 0x79422a87ef1202 0xff42a84455837a 0x7bc1a3833d110e) (w 0x108c1a6827708aa 0xcb413c8227053e 0x10cc0bb816514e2 0x37429280290a42))) (q (q (w 0xcac11f813d0372 0x48c0678aa501b6 0x11566a9827684f3 0x9e41d689f5069a) (w 0x5dc0b280cf027a 0x374292852101b6 0x336209ec123154a 0x32a44758279859a)) (q (w 0x239c6be834111de 0x59406783ad0fda 0x1004293823f0432 0x36c19582270372) (w 0x48c06e85250a42 0x9e613c8520869b 0x242c13c8ca7120d 0xd344818b790682)))) (q (q (q (w 0x8fc10c8165065a 0x149420085210a4e 0x36c195822701ba 0x9e609181b9079a) (w 0xf3413c82bf03dd 0x2a940b280cf0556 0x9e609181b9027a 0xd362bf8d290b11)) (q (w 0x11e645183b719d1 0x1f0c0128acf1915 0x1306450880f113a 0x23ac3b7c2b51469) (w 0x29a626083b70f8e 0xa64325861108f2 0xfe400b84c900ee 0x7941e4855107fa))) (q (q (w 0x16ec1a3833d079a 0x27d459d853518f6 0x33c0dc81bd04f2 0x8fc0bb816502aa) (w 0x10cc29380db0656 0x2a9406e85250a42 0x2a209ec13d0246 0x35c213ccd11044e)) (q (w 0x192c4754b0596ce 0x2a0c24884a5095e 0x2b5c2b485850eb6 0x322e03f881311be) (w 0x1294257864b1159 0x16143ad8a830922 0x2284407889d0ad2 0x322e03f8c8b076e))))) (q (q (q (q (w 0x336640781cd0fd1 0xedc3f681cd1025 0x5c1678c8b19b2 0x2ac293855107fa) (w 0xd1c19e873108f2 0x10cc0bb8165034e 0x9e406784010a42 0x8fc5828d11044e)) (q (w 0x149406d832b027a 0x322e0918aa501ba 0x89c64589f50a69 0x8fc09e8b051a22) (w 0x2a9406d80dd0656 0x14d459d413d8246 0x23f2645c12313ea 0x13440de8527106a))) (q (q (w 0x2de2694c8fb102a 0xafc4858d678682 0x7bc41a80c10a72 0xa4211843111fa) (w 0x205447d8d290a46 0x59c0aa80cf0fde 0x6e40de817b00a6 0x134411f813d00b2)) (q (w 0xc6c645822719d6 0xd046a14d298246 0x14e406088ef057e 0x1fb40de883503de) (w 0x10c46748813019e 0x33c29180290846 0x14c0b3801102aa 0x134411f80590372)))) (q (q (q (w 0xc6c645822719d6 0x34a41d688df0246 0x33a2014c13d02f6 0x237c0148527106a) (w 0x134469483ad1026 0x5ec0b3815519d6 0x4f402c81b9037a 0xc6c64582270246)) (q (w 0x2f1405e81ee8053 0x33c6458029162e 0x59c02f801114e2 0x48c09e80590372) (w 0x106459d40298636 0x2afc00984c917de 0x17c00883fd07f2 0x2c5466584cc9917))) (q (q (w 0x332c155822e9997 0x332e50085230e62 0x280466584f50aa1 0x34a62e48a729997) (w 0x20b441288291036 0x25a469489649ad3 0x35a441a896d1272 0x228441a880e9aef)) (q (w 0x11e43528c97076e 0x13d424e84ed0556 0x440aa85270a2a 0x6e40de817b02ce) (w 0x18411f8ccb09a2 0x33c091805900be 0x23bc29c8834893b 0xedc3f6881311be)))))) (q (q (q (q (q (w 0x11e458a864b0982 0x7940de81551676 0x48c29187310372 0x172425789488983) (w 0x1dd43ad85b50b0e 0x14562ab87530e9a 0x35f641685390fc5 0x1fda28ac5690a29)) (q (w 0x13026c1c96d0a72 0x1344665849d0556 0x59c030805f019e 0xd1c18d823f02f6) (w 0x6e401481e5079a 0x1276091813d00b2 0x48c1138b1b19d5 0x2c543258a688983))) (q (q (w 0x18442608b3b08f2 0xff464580130532 0x149c21987310aa2 0xf2424e85210a4a) (w 0xd1c19e83cd03ca 0x33c11f831b0052 0x18402f815514e2 0x6f40bd805302ce)) (q (w 0x48c09e80590372 0x127656788aa8053 0x2284407889d0f86 0x5543528c97076e) (w 0x29a623c81b9037a 0x29a21aec9f506b9 0xa460f817b02ce 0x6e41ae81e50022)))) (q (q (q (w 0x27d6091813d00b2 0x112433186650b9d 0x1564344868b11e2 0x23ac3a689c70c52) (w 0x1614581875b0ebe 0x14e42b4827b0532 0x1f1c4778d4311d2 0x1fb440988df11ce)) (q (w 0xcb446b88e310c2 0x129460e4a69819e 0x22b43148b171166 0x15a429c86111606) (w 0x1fa43e188a90532 0x220c45888a1101e 0x2c543528a69076e 0x7941e4847913ea))) (q (q (w 0xd741a38343079a 0x17c0aa80cf065a 0x5ec029816700c2 0x307c02c81b9037a) (w 0xcac17f813d0022 0xa415781230052 0xa609e805900be 0x17ba09ec4b316c9)) (q (w 0x139447644799a1a 0x2a940528d1113eb 0xa438881230132 0x2a1e2588a8694d3) (w 0x48c1138d6f0655 0x1bcc0b18b689917 0x113c52f80070aca 0x10342028a83091e))))) (q (q (q (q (w 0x12c42c48a870eb6 0x2a946458a68881b 0x48c01487110132 0x1bce0ef89088acb) (w 0x270c2b48cf90b69 0xd1c3258d7d1382 0x1d6c2c386f303de 0x2e9c39c8a831622)) (q (w 0x1fc06784b1150e 0x31940da81bd0e22 0x864291840109c6 0x48c29080df0656) (w 0x16d43b98ba68de7 0x25f44bc85c90966 0x25d447e83470c96 0x86429184010de6))) (q (q (w 0x48c29080df0656 0x25245b289448de7 0x28ec1a3864b13e6 0x1bcc47b87f31282) (w 0x6f438880cf065a 0x1452379c123036a 0x192c3de87db02be 0x1f443eb81df068e)) (q (w 0x343437987c90fa6 0x89c1518423182a 0x37c200832b0432 0x148c63284d109c6) (w 0xa6c0da81bd0a42 0x26455280a50126 0x14561d681230e22 0x1f44379c15f1069)))) (q (q (q (w 0x1ac23b9c4d109c6 0x119e23389c18ac2 0x13fc27e8a5f8d86 0xbbc145826307f2) (w 0x10cc19582a90aa2 0x5c3b9852504f2 0xd0c1e683c90f7a 0x1f540ef8347067a)) (q (w 0x6f406787c90fa6 0x2a940528093036a 0xeb409187110132 0xa42b285150a4e) (w 0xa2c1318a5e8ee7 0x5c15483f909fa 0xf341e486790aa2 0x23dc49f83470686))) (q (q (w 0x14942008433150e 0xcac17f82ef01be 0x149c0de80cf044e 0x259409e87f68cf3) (w 0x57c4b68a3712d2 0xa643088d771ad2 0xf243258077002e 0x33c19681df067a)) (q (w 0x2adc4834a5f837a 0x23dc481890b027a 0xfcc1fb8a5f0fde 0xcb42a88479139a) (w 0xeb40da81bd019e 0x137427184d10a4e 0x344406f832b047e 0x189a09ec1230e22))))))) (q (q (q (q (q (w 0x1cc69586b10886 0x2de45b183ff120e 0x14fc0f7890111ee 0x4f41a383410d22) (w 0xcac11f82a50546 0x137406f80d30b2e 0x19e468884e309ca 0x6f403f8a71019e)) (q (w 0x24c14d8123036a 0xeb43888099014a 0x12cc56140738a4e 0x192c14c89790c22) (w 0xcac1f982a500ee 0x137406f8551139a 0x33c1968d1108f2 0xd1c4be893b0a4e))) (q (q (w 0xd0c4b9833d002e 0xfe4264864881a7 0x17042a885f1027b 0x98c29285990866) (w 0xaa417780df0516 0x5c06982270656 0xcf41a183cd0792 0x25cc47e81df068e)) (q (w 0x33c28a877300e6 0x29404981b514e2 0xa43888099154a 0x1ce2b283ad0246) (w 0x32cc2e0860b04ed 0xd841058245049a 0x34e113832b05fe 0x1fa445185390de5)))) (q (q (q (w 0xedc45888a1101e 0x159629c8a868a2b 0x236c3e388ef11c2 0x26c28a86278fda) (w 0x37c17a81fd09c2 0x299a33cc4d100fe 0x1fa43e188a30aca 0x2a431383b71162)) (q (w 0x100433c8b3b0832 0x48c53885210a46 0x134428a467980fe 0xedc5838b6709c6) (w 0x145427088ae8de7 0x2a1c200852509a2 0x1f0c067807f113a 0x2d923b9c3b71146))) (q (q (w 0x192c4568a5f897a 0x22a406f8525092e 0x2c1c3798b3b08f2 0x1fa43e188a30ee6) (w 0x33c19683b71162 0x1bce1a183470246 0x37c3b9c4970a49 0x48c04d8aa50c96)) (q (w 0x23a46bc88de94cf 0x341414c862509c2 0x44028805b0026 0x299c05488db1a22) (w 0x11e44738a5f11d6 0x239403f81231676 0x189a533c8ef0f8e 0x29a62928b670802))))) (q (q (q (q (w 0x23c436186a10af5 0x1a243d086610ade 0x1dbc3af8611138e 0x109c55b88eb13d6) (w 0x29a427a855107e6 0x204c47788e114ce 0x21843f688950f8e 0x149c37988d711c6)) (q (w 0xf340f283c90cf2 0x77c1a3833d0686 0x1fc0de807306ba 0xcb40148711036a) (w 0x1712014c123019e 0x289c20f832b0cba 0x2c0918c210456 0x89417f832a80e7))) (q (q (w 0x107e067835d06c2 0x2c6461a84f516c5 0x23940048a71006a 0x10040438a868af7) (w 0x196c592852511b6 0xcac67e8d65112a 0x14e452f88eb0af6 0x7946a188e10f8e)) (q (w 0x11e420f833d079a 0x2c0918a71065a 0x239c47780cf0fda 0x1ce0de802900e6) (w 0x91411f8d8106b9 0x138428a457b8686 0x343c0c2465d89a2 0x19745928c5b0376)))) (q (q (w 0x1cc0ef83cd1b02 0x33f400480cf037a 0x2c091857b083e 0x75452f465d8052) (w 0x1bce1cd8d428cf3 0x2bbc0dc865b18b5 0x2c1958cfd0cba 0x48c014857b083e)) (w 0xcbb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(15,8296332496021207130562548075782162),(17,127242025229758921382625287),(18,1135039060446134318),(19,109962371203209),(20,7932937722942905901190),(38,139099898593326),(39,124824321182498850242396171),(51,16616688715103144019930474951534026758),(52,703177750965524787600633831443),(57,5030569952144383710295755691647034),(58,4888645088677190119349292484395146),(74,950366185211486346),(91,6715331001493094449206),(92,55011991564231430332530742),(103,1515673),(105,41210753581376032558203618723437396106),(137,74960116147105199498666038),(158,72846488454364182435201168),(160,6715317457702084681745),(161,32342344752912628822786065),(163,63774416067403188021755930),(164,7121267458605139001480),(165,36574286124867380446691360),(192,981886983952629915),(193,125903880405126),(225,79169199546399),(248,196819561537571),(250,30225137972940911122120722),(252,873790146729820294),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(257,14905419600110310195234),(258,873791246241448070),(259,873793445264703622),(260,873797843311214726),(267,107214464712872),(278,69823804979453883109982342),(279,1035923583082487942),(280,1035927981128999046),(293,29319698144468883111936022),(297,2170465435547780508135207559380998),(298,12214288438),(299,13355929156954310008879),(301,10994520702001000833034),(302,10994736881380318609451),(312,837765199746654346),(313,1053944579064430763),(314,1053937981860438154),(315,1053944578930204810),(316,35727262202822991638791025948517023878),(331,8744666513181148037259),(345,864786795631353905),(367,69823878667341090608521391),(368,1378133375302656018),(376,837769598330101906),(377,56826413423925238221193362),(378,1089973376486105234),(409,1860030631871299598),(420,72543408422209336036810896),(422,106393072833226210968010784),(427,14020088505352482938909),(428,7084391984856363483200),(430,12886425774),(446,1134992872366907451),(447,12550651934),(452,96768768458795),(464,1058442130840871051),(480,14351855151611644330014),(497,113812541137055),(501,14794739153262386675778),(518,5172944900767301893252730342711791304843795468174866786689038),(520,12027736546106405347334),(522,1121523315976560841),(523,1121523315976626377),(526,21102459474585113467083880620530627877713767694390),(527,614076294787912180517957714055),(528,963883583378350214),(529,1035941177416278150),(530,64685206127272410331078795),(535,257520847869472037016447426577),(538,1049465171377447046),(549,68916704750337343626526855),(552,12416630937),(554,837764100167647290),(561,1053962173398221003),(562,981897982156300426),(563,41875590789771370754909655534960590986),(564,1053962173263995018),(565,1053962173398212746),(569,128452353245149422426865676),(571,1085495067505434827),(572,9150634525731381903510),(576,1085489020191482032),(589,8634058125577939419334),(590,38883448256167698271642876302179123217),(602,20771641885508748347590385332159676450),(603,264948488252807814147404341262),(604,13577348635934058946608),(608,4361238062473204929685562686955654),(609,72846267097940547285344390),(628,981902380739747986),(629,1103514963975757970),(630,1089990970819895442),(640,4401802874728299242425065558687891),(649,27808651550416138681237526),(650,614084152362887196401167982624),(653,73752592532275843088703636),(655,932341891634380945),(664,7896071221203106996288),(666,8523260545002160480320),(670,8412692696941886718105),(672,1040432131049119914),(675,9187505488733100589209),(678,136354006220952),(679,819754099772031030),(685,27506309415048039130251290),(690,299610808873088514496963682318),(695,20771641895413477735266988153133924386),(699,74962293209726508034556072),(701,6863022061967673385095),(702,138553297944732),(703,12987016787981636993041),(709,2535581007247682056356713288040480),(711,23757373539),(712,23757406307),(714,15705358563),(715,16242229475),(716,133056612294850),(718,245127845437653925773738852358),(728,10323037393357976471835523947198791179476658569250),(743,20106703344301110340738612848971055138),(748,13282196222757367775272),(749,13282196226605859799080),(751,9298244509318174679241),(757,1117024664621465800),(758,1080992019110232232),(759,1117020816129196200),(760,1117024664621220008),(769,1085496718383513803),(785,596758736461362113949749231792),(787,5030547669222458912647674226540558),(790,1135039063399416012),(791,1135037413930401964),(792,914325292021031050),(814,74961333753829951737741471),(820,1675405039931916340),(827,1135043461982863540),(828,36574175471427282584936465),(829,1135041812513849524),(830,1135043461982617780),(832,38884604603609522939691566673978458171),(835,69823804974949734867583110),(844,1121530461661241528),(858,12765561280206010277917),(866,14351864145614343323654),(867,69521130766660912129622150),(868,14499438098204019736582),(869,14647012050793696149510),(870,14315123789751604543522),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,37783396497491139636985912),(875,3481969),(876,1932097572630560800),(877,3547451),(878,1860046026913366058),(879,14647165183078376472610),(880,14794739135668052885538),(883,3514641),(884,3547409),(887,3547417),(889,477901983772133113061960728634),(890,3350811),(891,3547421),(892,3121439),(893,3547423),(894,14757683521233254465566),(895,129661131472797063147208712),(896,58337644485413221585436726),(897,11031603344631304355874),(898,1860035030454681622),(899,3285319),(901,1338782648789837784812605715595270),(902,3350827),(903,3547439),(904,968374535870169230),(906,3547447),(907,13872496542762679066649),(908,13872496536165005205529),(909,297140974198442152776033648692),(910,711649014735487006),(911,1035908187906162790),(912,3547457),(913,133050705985670),(914,32040224014504962738946114),(915,1080944184179867760),(916,702641815480746012),(917,15052993570294320398402),(918,1116972981198831736),(919,1053922586415644778),(920,136355079839911),(921,856718285106733703785523937344),(922,8855486620552901755047),(925,3481935),(926,3514703),(928,1711502556964683868),(930,3449175),(932,3514711),(934,3383643),(935,3416411),(936,6752256016487441154195),(938,3514715),(940,100949254004974105169363023),(945,29319845722928921377816598),(946,27808651518889292021841934),(948,5111781311226121239412233716990152),(949,1139516820946157725),(951,34156139337730740969537553),(953,7933045822529712865423),(954,3481959),(957,2434149150677748508063339809095720),(958,3121521),(960,32342381650910976496230442),(963,55011991501149145550733358),(967,9150548926544216793134),(968,1121498574213201966),(970,833262149740863630),(972,968376186144219182),(974,309521584107542001946609549368),(975,2028448957264014187361744988487686),(976,13872496541112807530521),(979,68915929865480813025755282),(980,8486452634045029662867),(982,3416445),(983,6899902026121131114550),(988,8006855317920656318642),(992,9298244509318241714380),(997,4612172457219889520669),(1011,684627416971264024),(1016,106115020226720),(1030,100067437764751),(1049,869289846577012881),(1050,29319808829438021958082586),(1051,102266796490782),(1069,783706608773414958),(1071,450658537199416747288189943862),(1073,12483739806),(1075,864771402066083904),(1076,981904030141407383),(1078,927821796849270862),(1080,963869287847886934),(1081,981864992377716826),(1083,80273610948704),(1085,3383639),(1087,869295895300276381),(1089,810743601982406702),(1091,8412526042313250930856),(1093,8043618171440365387911),(1095,828762948696793235),(1096,1135006073687965820),(1162,963850593868234838),(1167,1094475876803010707),(1169,9187573029531962040467),(1174,788217356300238983),(1177,1540347076943732758),(1221,76473708761179824573505709),(1225,12886392990),(1241,12322934001327489499206),(1242,196819561537603),(1243,8523422700980246069390),(1244,113813011112078),(1245,3383655),(1246,240188175866838093827227697166),(1247,1117019159009239136),(1248,623994928445985477490598428826),(1249,1117024659184681049),(1250,12214681654),(1251,3449209),(1252,36574175475925936020848688),(1253,36574286196931021798768688),(1254,1117012018828288152),(1255,12987327531407586541600),(1256,12886393006),(1257,1697910392007360544),(1258,36573843403003012200005657),(1259,36574286124865180886564896),(1260,13872496542763753201752),(1261,3088719),(1262,36573843430029008950460454),(1263,8855473062466563088465),(1264,5829819707767476854814),(1265,127558852591715),(1266,68916778559838786648817806),(1267,309519165923762284772831928334),(1268,101167352135703),(1269,12987016787981636935697),(1270,12885770304),(1271,810742502202261534),(1272,12483739713),(1273,1080977166776803345),(1274,968389930844839994),(1275,871575682010008341325995057232),(1276,828762948696940713),(1277,1085481323408703627),(1278,1135043461982617785),(1279,132506722082992),(1280,118211527385238),(1281,309521583996834513706558095408),(1282,596757225119620152176533700742),(1283,837771247731761298),(1284,1121528814205984944),(1285,1044962122311065775),(1286,10603675678),(1287,3121505),(1288,1715924790516776992),(1289,1085463728873414798),(1290,932341340871843994),(1291,6715330993791345016878),(1292,76168193357941247314985006),(1293,55011991514685236757053486),(1294,833262699832230057),(1295,6973580914923319853086),(1296,3514721),(1297,1085473625417785504),(1298,2892123),(1299,1040449725516931207),(1300,1134987379708313724),(1301,837749804301860922),(1302,9298010295745849467036),(1303,76169447916704787734986908),(1304,12987219447215552725022),(1305,2028448957264014187371642338213922),(1306,34156139337730741036646417),(1307,8043496567099238236206),(1308,5866722219609308266574),(1309,716150962276384814),(1310,12886196283),(1311,819735405792378934),(1312,26599578134329822517182478),(1313,792729753295634571),(1314,1040432131183337622),(1315,8892380097151891718286),(1316,2892119),(1317,9187573042176412975271),(1318,106114684551229),(1319,58337644485418162743328814),(1320,101716571013289),(1321,9298028306845622304814),(1322,12550848559),(1323,932341891634380959),(1324,14315123807345938333762),(1325,12416434329),(1326,788217906391629963),(1327,299615645461932298936269348881),(1328,39880775124053055675279574069719122045),(1329,842261101920067731),(1330,1139547611231617208),(1333,842260551895662682),(1334,788217356300238987),(1335,842269348257251467),(1336,14430003350),(1337,34156139369260888915304480),(1338,864791194684743758),(1339,864791193812287622),(1340,7084391997501015810182),(1341,12886392928),(1342,932341340804694166),(1343,1085473625686343855),(1344,2535581007247682056356711945732113),(1345,3383631),(1346,2892111),(1347,29319698108434585984573454),(1348,9298028305192797995054),(1349,31435871735624143372337174),(1350,1085473625686253728),(1351,1044962120432017583),(1352,1035945575462789254),(1353,1040432130981970062),(1354,12483674270),(1355,106115221553213),(1356,12885426234),(1357,12886327454),(1358,15503745190),(1359,15772155968),(1360,13208413754460270542886),(1361,5030631862443535406965795980623902),(1362,7932924192900087103622),(1363,116560246309013),(1364,842269899086741643),(1365,932347939015483531),(1366,134702658117778),(1367,869295345141883022),(1368,16711983288),(1369,842274297670189203),(1370,842274297670213779),(1372,8855414550312466382990),(1373,1135026963334561885),(1374,1135039063399211180),(1375,131955691233424),(1376,3383659),(1378,1040445877024710791),(1379,1116994424628682904),(1380,6494024117452704669832),(1381,34156139382762341008801834),(1382,132506721845357),(1383,264948488215860256965732286481),(1384,9298010295746184970396),(1385,1544801199621603384),(1386,2028404384168011861222355525255174),(1387,6862832853051513225232),(1388,87421510336535),(1389,4442377575692263425419231074058269),(1390,936862532081139847),(1391,986375739971518560),(1392,8486466158039661658246),(1393,69521315265629591570571398),(1394,1053944579265749130),(1395,41875347299334766884662372359449338012),(1396,5111763965556690314089785361506460),(1397,76171218835662161023672476),(1398,8892357580805304344770),(1399,932333094467453063),(1400,1589837195895308344),(1401,299612925157454736733382311968),(1402,111225640025575111036108817),(1403,7121240445803803050014),(1404,3481963),(1405,103915594293390),(1406,96218677321870),(1407,869298094457880745),(1408,1085497268072218825),(1409,2454451367624149555046293497446417),(1410,532377693135952029311340560527),(1411,932332543839166510),(1412,1693481565412073560),(1413,14020088508102268911676),(1414,932336942758183047),(1415,13577366650333239574576),(1416,3449191),(1417,69519986937908557633470598),(1418,1040449725315760270),(1419,114363102093451),(1420,118211594215559),(1421,936862535503962271),(1422,792729752087675019),(1423,932356184748441735),(1424,1085463729074946190),(1425,16980115520),(1426,968389382498336903),(1427,9150449853405299318936),(1428,5111783787408652626005325860470984),(1429,12885917760),(1430,13872496542762007986201),(1431,6973661989615506342030),(1432,64987511328610068601061430),(1433,75264635363109006095352008),(1434,716156463458951303),(1435,1058442130840731787),(1436,932356186829086879),(1437,8486326530506415587462),(1438,3122240455364105195389349438561857214248787978),(1439,869295895300432032),(1440,9298280542513307254996),(1441,720663361889640587),(1442,1094477526070509718),(1443,8043744272225300602907),(1444,977398780709625990),(1445,3023201),(1446,869290946759630990),(1447,828762948898046099),(1448,693282995252667918627511648273),(1449,2028466291749516060052333485178886),(1450,127007620407462),(1451,1085497268139204777),(1452,1508759207657799760),(1453,34155733486843123370377230),(1454,13356005721448725102666),(1455,869298094524833945),(1456,12322888955985366491143),(1457,596757225045783636285458874541),(1458,299615645461932312132019552281),(1460,29319845736440270149648410),(1461,716156463458951310),(1462,986376289995956366),(1463,5866758253904959512715),(1464,29319698112943136233275424),(1465,13577312604388730871887),(1466,12987052816778924392473),(1467,1035925232752582790),(1468,864790096045736000),(1469,9187577559523492823249),(1470,13872496536165005320217),(1471,34156139369260889183813712),(1472,106114684551225),(1473,8486331036855090659496),(1474,14698332214),(1475,1562802403186180128),(1476,29319845736436971480547354),(1477,981904030141407378),(1478,824256049930616982),(1479,29319845722928921511723030),(1480,950360688727310483),(1481,1044962122311065769),(1482,1121523315976364201),(1483,37783212016548400826384464),(1484,70126220951341723301773506),(1485,1121502422369616022),(1486,74961333870937287085834423),(1487,36574286156395326617550880),(1488,337599989490859273826873552690632532172848),(1489,240188175867049786649616834577),(1490,12483674167),(1492,132506990280809),(1493,1508756458811572298),(1494,1040450275608510671),(1495,1121530462130938039),(1496,27808651554922487624187926),(1497,3023195),(1498,9187347845151943131182),(1499,16980033590),(1500,1914073277308387342),(1501,69521130771167260804972683),(1502,34156139369251542462447686),(1503,1085496716772638893),(1504,6752292044734167334958),(1505,8486322025257252274310),(1506,7158129430352400441490),(1507,6420115509326666539037),(1508,720663361621205127),(1509,12987070831177367224400),(1510,20771479616325677961960456857401491490),(1511,1020120928945452853645913292880),(1512,72542670448848202592682128),(1513,8080457618041523453998),(1514,1085473625619144864),(1515,13577366650333239771216),(1516,8633913992245169733770),(1517,12765709898993713274909),(1518,70729023428980979902234762),(1519,4828247463051697865716831886419456869456289802),(1520,972895731106177177),(1521,16979968046),(1522,11677958190),(1523,104580053358429769665429575),(1524,8929206035155875692742),(1525,1085473625686147217),(1526,1134992874514653275),(1527,72844938756707061037490322),(1528,132506990485680),(1529,68916704736828746720600217),(1530,1085495067505336465),(1531,1085463728604979342),(1532,14698266670),(1533,11677679662),(1534,11677810734),(1535,68915893012521213693763723),(1536,1860043827621675046),(1537,1715924790516842528),(1538,37783211944479808718872593),(1539,534854176828931903333271257224),(1540,127008761258150),(1541,824254950485901447),(1542,828762947153215635),(1543,127558852821063),(1544,1085495067505197165),(1545,12550783022),(1546,8929206035155875668169),(1547,1094477526137757862),(1548,1121502422705299632),(1549,1589839395187032124),(1550,37782916796570231252451357),(1551,8929061901822569136274),(1552,73148535320217265558929543),(1553,9187505488733838868674),(1554,1085496716772638891),(1555,1121502421899804825),(1556,76171514204260216671240372),(1557,1139547610493149365),(1558,76171514204266814009647305),(1559,2028384577127457100133599765872650),(1560,842273746773524627),(1561,1121529912375042229),(1562,7969961822627082592394),(1563,1715986363503575072),(1564,29319845736440269612777498),(1565,132506721845329),(1566,309519165923820841466545766479),(1567,1661881594988331040),(1568,1896081971361939544),(1569,869297544769175725),(1570,73450729886136926427529384),(1571,936862535235526815),(1572,32040224014487368405155874),(1573,70730204160228680669446282),(1574,1080992019110232241),(1575,1044962122311327951),(1576,8707908137971828523062),(1577,9187564044322335940742),(1578,12987016787981905403921),(1579,8929206035155875651785),(1580,936862535503929483),(1581,64987511364639414771900551),(1582,8523364151436311453843),(1583,9334921799940642766894),(1584,73450656207258018903507091),(1585,1121502422705299616),(1586,1094493471136735379),(1587,8892199937224012578862),(1588,8634058129426230091926),(1589,1067459226371465376),(1590,869298093987979421),(1591,1135040712935071945),(1592,1540340479873966102),(1593,824256600088977543),(1594,12987052816778589241376),(1595,1089990971155439762),(1596,1040450275608486035),(1597,1040449725315375251),(1598,693273019548548698589418889223),(1599,1589832797848731696),(1600,34155991763778151360233489),(1601,11677417518),(1602,824246703410593939),(1603,76471679362595747410477102),(1604,1139547609419415733),(1606,1121528813870399686),(1607,1121523865061171369),(1608,29319698108436787558088721),(1609,29319845736440270149992480),(1610,824246703410585742),(1611,38884097446799227845398842472791490592),(1612,1589814654229102606),(1613,37782916796574629366071325),(1614,1135041812513890484),(1615,76171514204269013099806900),(1616,7121294492848293650486),(1617,1121523863249158325),(1618,37783211944479808718897181),(1619,36574175471422335722389542),(1620,299615645461891774238419107865),(1621,8117414157133615882380),(1622,1049465169229701254),(1623,7139886080352617506213972178239542),(1624,869295894964723857),(1625,1040428282691272873),(1626,7121294495598012334134),(1627,819734302455095350),(1628,12550848566),(1629,8855256889683039871030),(1630,13245271208861257801798),(1631,62871780391747587306209334),(1632,96218677100583),(1633,14698135582),(1634,5829873757557658968094),(1635,873796744135172234),(1636,74962293209726508034547885),(1638,8892375591904674709648),(1639,941365585442832528),(1640,986406526565638286),(1641,73148055835491134084399250),(1642,873796744135131270),(1643,1794144),(1644,6420169582762187407393),(1645,579425458483194356600140841094),(1646,579421832480570821402724253834),(1647,72844311567401956903420048),(1648,4361230627880907853331649226956934),(1649,8633913992245169840270),(1650,8412683685342639022215),(1651,532376786146502467953674535046),(1652,716157561896435770),(1653,8486470663288824971398),(1654,1040432681274695830),(1655,14698594390),(1656,7158124910807975280774),(1657,532377088673105276788441964678),(1658,8043748777478558138458),(1659,9039755878713915703452),(1661,968391031765778567),(1663,968361891486449811),(1664,1040455773166624934),(1665,1089984919948640399),(1666,599232499111764944048062873743),(1667,15369437304),(1668,1062978720112394410),(1669,1085473625619234989),(1670,128107534688406),(1672,8486470663288824971407),(1673,127008760782983),(1674,74961333870937287085457558),(1675,7896030709700805869654),(1676,963870386017198219),(1677,64684283573870651220508758),(1678,7158165463547197513866),(1679,4787213223945863495938016134922379),(1680,1035947225669755014),(1681,842269348727054478),(1682,7342646410684390293639),(1683,12322888959833724805134),(1684,299615645646426783814875996192),(1686,864777999537930273),(1687,12987070831177165439005),(1688,34155991763780352531103776),(1689,29319845736435871566266394),(1690,29319808793404826892607514),(1691,1089970077414260882),(1692,8412584591307564245127),(1693,564559297937638673671957897362),(1694,1053946229137170570),(1695,70729134154481968390389898),(1696,465521978879489530049099808922),(1697,6862999537922155364410),(1698,837769596048064646),(1699,8412553066109837049914),(1700,788217906391621767),(1701,119859251167322),(1702,66195551632447717455945881),(1703,12483739679),(1704,7084337941660231131200),(1705,15772106810),(1706,12483117114),(1707,864791745782767680),(1708,63777921322613899825168448),(1709,279806791223253364956681854990),(1710,12550848543),(1711,12550848670),(1712,9298244509318241452204),(1713,824250001677009043),(1714,72844938756707060769087634),(1715,75262716654001518514864192),(1717,6862977020473640075402),(1718,264948488215860271809340612625),(1720,8486434611399444652175),(1721,69520872336584250657857686),(1722,1597627),(1724,264948488215860256965732212750),(1725,41875428490876227051427729993782927374),(1727,532369531706037468103632347274),(1729,9150566928848098377817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1689675,get4 s1689675 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1689675 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc0ef855d0a29 0x6ec0dc84d1037a 0x1974112802d1632 0x15ec09180cf083e) (w 0xeb45bc40738052 0x27c6b585159a86 0xd1c1a0835d044a 0x24005857b00e6)) (q (w 0xed445b40298052 0x1d6a039c9f111aa 0x2646a2465d8dba 0xf3415646dd813e) (w 0xa436e80730372 0x350c1da854e94cf 0x35140908a6694d3 0x29a415e82a704c2))) (q (q (w 0x1cc1a883550dba 0x446b54a678052 0x166432c80e0956f 0x14ec34885c101f6) (w 0x64005852119d6 0x230c25b87c49587 0x1f1a5b3c8cb117a 0x236c47088e9096e)) (q (w 0x204a5d3cb67076a 0x2042645c8e10ad2 0x322c1da88c30ad2 0x2b0c2718d4b174e) (w 0x2adc03f80a5035a 0xf540de81df03ca 0x33c15e8263050e 0x46c014807306a2)))) (q (q (q (w 0xed44724ab794ce 0xaa2561c0170a9e 0x299c56182bd156e 0xa4039835106aa) (w 0x149c2008a8694cf 0x2e2255bc5210a4a 0x138c6a5815f0ad2 0x230c3c38ab709a2)) (q (w 0x1cc0de81df1022 0xed450b807f0236 0x72455b88c29713 0x6d405c80dd1022) (w 0x24c50b87c51712 0x2c08d82ab00fe 0xaaa665c3b50536 0x1fac665cccb0dba))) (q (q (w 0xed42a782bd019e 0xa4039835106aa 0x6ec2ae818499f3 0x15760fd80311632) (w 0x26dc67ecd6d1179 0x46c66882311a96 0x1f14461855d0016 0x6f40ef81e51022)) (q (w 0x98c14388cb07aa 0xaf467c8261054a 0xed446388bb0a9e 0xa4039835106aa) (w 0x98c64b4cd194ce 0x8c415581bb136e 0x2394005811b1586 0xaac130855c936f))))) (q (q (q (q (w 0x79447089b714d2 0x77c1aa8351037a 0x1cc1e68a6711b2 0x2ada2aeccd10052) (w 0x1b740d788db13ea 0x23842ae807f014a 0x1cc0de81e50f8e 0x33a22aec02919a2)) (q (w 0x204c06e81c9156e 0x46c561839b036a 0x1b741ea88db0f8e 0x27c40680a50126) (w 0x290a406c07300fe 0xc45348d45057a 0x157440681b90236 0x33c5338cd10fda))) (q (q (w 0xa4039835106aa 0x1e441db88b48abb 0x1576014855d174a 0x27ac2228bdf0ecd) (w 0x12cc46185391a6a 0x22e41188b15117a 0x3f4468885d118a 0x20443e281c9119a)) (q (w 0x352c16582c9055e 0x5ec03087950556 0x2dc6a2804500be 0x6dc08d812102aa) (w 0x1fac039832d0372 0xedc449855d019e 0x123a05bc3b50052 0xdc033480d9506)))) (q (q (q (w 0x271c05880b30f42 0x124439f87390dd2 0x2cc429084010a4e 0xac416588cd0966) (w 0x1cc17b830707aa 0x234442e88c51172 0x285c04c807f0aba 0x20440e480dd018e)) (q (w 0x286c08d81b50172 0x1f1406787eb013e 0xedc44980b70126 0x9da39fc029076a) (w 0xf541d48a1d0d3e 0x2e439f835f0586 0x286c04c811b036a 0x2b1c03980b7013e))) (q (q (w 0xedc449855d019e 0x2ada05bc3b50052 0xaaa05cc2ab00fe 0x2e2450d473f813e) (w 0x1f141e6873f0556 0x224c05b807303ca 0x1cfe01483b5076e 0x31424dbc3b51709)) (q (w 0x199435e8611096a 0x217446288b90702 0x33f250ec5c7076a 0x9dc465800919c2) (w 0x13c450e88d30d3e 0x1eb44e3868b0d12 0x20d42c2875d0ebe 0x26dc6a5815f0ad2)))))) (q (q (q (q (q (w 0x77c40883cd158e 0x7943e288c30a72 0x224c05b81bd00e6 0x1fac2ae88d1076e) (w 0xcb401483b5019e 0x8fc11840b78e7e 0x1cfe15582a9013e 0x15dc004860504ed)) (q (w 0x11524dbc23f0462 0x23ac4db82ad0132 0x2b1c19688e714be 0x23bc06787ed11ca) (w 0x171222ac8b5174a 0x189c13b84010c16 0x1fc0528099054a 0x17f430c859c8c4f))) (q (q (w 0x111c07280370bfe 0x2cf409a8b51026e 0x1d9c3ad86ef1582 0x236c07e84b10b12) (w 0x11402f8ce10376 0x204c6a988e904ee 0xbdc18383d503be 0xab411f822906be)) (q (w 0xcb412884550c4e 0x238c46b8ac700e6 0xa445a8ba510c2 0x157447785390156) (w 0x8a606780b70fda 0x2e2223c1051679 0x1b7446d811b13ea 0x2e9411482ab014a)))) (q (q (q (w 0x2e605b8029116a 0x15bc478869d11d9 0x271c25c87170f42 0x28d43b0875f0dae) (w 0xac416588eb13d6 0x238c46b80730172 0xa445a8ba510c2 0x1fb42ae88ef0a72)) (q (w 0x163a05cc0cf016e 0x1232114c6d30eda 0x11342474455889a 0x2dc05c88e08973) (w 0x2e40ea88e08173 0x2e605b80cf0fda 0x46c0908b1d1455 0xb2404981b9036e))) (q (q (w 0x2e9405c87c703ca 0xa403980b7116a 0xaac1b583d4816f 0x6c1d783590592) (w 0x46c09081790f5e 0x2e605b81b9036e 0x6a2aec17519fd 0x163e04f80930132)) (q (w 0x163c0dc81230171 0x219a05cc0b70aba 0x28fc00d83af03ca 0xbfc18383788c33) (w 0x1e5415583cd06b6 0x6ac30c82690c4f 0x2dc06781210246 0x334a4dbc58f0172))))) (q (q (q (q (w 0xabc4facb19006a 0x28760dd817d0d52 0x6ec0bc861906ee 0x2e405b858f136e) (w 0x186611f82ac8173 0x8941958371055d 0x6ec0bc80b9154a 0x2e605b858f136e)) (q (w 0xc1c0f78395002d 0x8fc15283790792 0x14824dbc2eb0656 0x1aa43ee45018a02) (w 0x46c0dd809314cf 0x2e605b80b902ea 0x251a496c1211259 0x25ac415897b1af2))) (q (q (w 0x33c1b98500963b 0x9a449681fb0236 0xd5400b4b89816e 0x232a5d2ca7b12e6) (w 0x2d9a5efc905075e 0x230446988c30ae6 0x2ee43a94c519022 0x33466bd897e9773)) (q (w 0x2e44d0807f1639 0x6f405b86af04d6 0x139408d81bb014a 0x9a449681fb1712) (w 0x19244954b1d816e 0x184435189350c26 0x161c3ad8ac10bfa 0x246c26484b10ad2)))) (q (q (q (w 0xfb40de80ab079a 0x2444226881907de 0x2a9240cc91707c6 0xebc45d89358246) (w 0x64493881910ce 0x94405c892d163a 0x2dc357826b04d2 0x219c1d787ae9033)) (q (w 0xcaa45dc175154a 0x12cc4bc4b1d844a 0x232c56788bc9713 0x338646188111182) (w 0x206605b83771031 0x1c440dd811b14ed 0x33e62b384b694ef 0x234a67ec8fb121a))) (q (q (w 0x23045b38cff8ace 0x29ec53a8cfd075e 0x1fc05586a31862 0x29c40fd8c3117be) (w 0x29dc05281af054a 0x20640b481df125a 0x9ac13480b9037a 0x286a135c0b70d5e)) (q (w 0xa6c04f8d51075e 0x6dc0908a78854b 0x20662ae82a50372 0x286e0918d7f0371) (w 0x29de150836d07a9 0x9a42ae8a1b1032 0x29e41bb81b694f3 0x21da135c0b704d6))))))) (q (q (q (q (q (q (w 0x33c41f186ad192e 0x5a43f387290392 0x6e40db812102f2 0x2e40558363019e) (w 0x298253cc0b70aba 0x29c451483d50596 0x2ac0d886a306de 0x29e404c809f0172)) (q (w 0x85a530c0b70aba 0x32cc0fc8307071a 0x2d9e39f82a907aa 0xac416589e70e4d) (w 0x28a43978cf516ce 0x2e435186ad0d5e 0x294436807f04d6 0x29e404c8a1b013e))) (q (q (w 0x29840da80b70aba 0x286c0bc81b494c3 0x157453088190246 0x1c443134819816e) (w 0x22ea313c1790132 0xc1c1bc81ab143a 0xa943ca835b05fe 0x2dc13588190c4e)) (q (w 0x27c6054795819e 0x189c3ca8123154a 0x33c05b826b1032 0x27c11282a68f2b) (w 0x25da45dc123154a 0x15ac41a8765089a 0x20bc2b38b689437 0x20d440d4a1d9042)))) (q (q (q (w 0xbca530c93b1272 0x6b453cc37905fe 0xf341e488bb0556 0x9ac40c86270f2a) (w 0x25e23cac0cf016e 0x2e944b984b316c6 0x298450e8ab71436 0x14ec2938cd10032)) (q (w 0x2e243b248bb8a42 0x25cc55d844d16c6 0x6455b8977174a 0x1b123b2c5210a76) (w 0xc6450dc6cd020a 0x1c5422982b9070a 0x1d9c69a858b1502 0x9ec2c289f3128a))) (q (q (w 0x308c00b856913fe 0x1fcc51d881b1286 0x1d94435893f127a 0xa6c19688bb07ba) (w 0x334416e80c70032 0x1ab405286a318a2 0x1abc0de81bb00fe 0x86405c80ab03be)) (q (w 0x14942dd85210a4e 0xd7c154811b01be 0xbfc1e6873f1966 0xf241bc82eb019e) (w 0x2dc13581751032 0x286c59e44538f2a 0x2a0437782b9070a 0x27cc4a287670b16))))) (q (q (q (q (w 0x11b44ff827b0b0a 0x308c00b856902ba 0x1fcc51d881b1286 0x21ac49f890f127a) (w 0x31c00c829b065a 0x2943518c5119a2 0x6f40dd807f0d5a 0x2e405581df0d5e)) (q (w 0x14942dd85210a4e 0xd7c154811b01be 0xbfc1e6873f1966 0xf241bc82eb019e) (w 0x2dc13581751032 0x25ea229c4530f2a 0x1fc3548453156e 0x37c05c81bd0376))) (q (q (w 0xf2408d817506f2 0x1e5405b826b1032 0x28dc55b896088a7 0xde435780df08a6) (w 0x9ac05c829b0792 0x6ec03f8819037a 0x1e5408d80b702ea 0x26dc1d788c088a7)) (q (w 0x1cfe067896311f6 0x1fc53a8ab714f5 0x2c13c8c308ecb 0x6f405c80ab0eca) (w 0x29413588190c4e 0x46c05b81750376 0x189e06784530f2a 0x624293840d12e5)))) (q (q (q (w 0x24fc4c083ab0d26 0x166c2d38879123a 0x30c44db82270426 0x19ec528835b06c2) (w 0x13941bc86a3060e 0x189c26880df09ba 0x29422986af0e7e 0x5d408d81bb00fe)) (q (w 0x20640de8795018e 0x33c05c80ab04d6 0x2e605b8363034e 0x9ae63c8691189d) (w 0x121c28084dd07fd 0xeac2be8213052a 0x11ac0ee80b50176 0xde420b826b0152))) (q (q (w 0x5d42ae822f0376 0x1abc351800b0022 0x29c435486ad0b32 0x220a1adc23f06c2) (w 0x7ba1d5cb790762 0x6ec01681f90116 0x29c41b78395036a 0x114e4fa8aa4881b)) (q (w 0xeac206837902f2 0x8fc09180cf06b6 0x1abc05c89d10636 0x114a1adc0b70d52) (w 0xc1c1bc817902ea 0x2dc35786a906b6 0x2e44e8831b0246 0x22c0478aa486b7)))))) (q (q (q (q (q (w 0xda405b408f8246 0x2e44e881230656 0xbc6698c5a8757 0x5e40be8aa50142) (w 0x2dc1ba8710881b 0x2744091835b0656 0x68c0f744538172 0x2a940bc8051036a)) (q (w 0x13ec27b8523005e 0x13b4047812309ea 0x934348836089ef 0x344435685990b82) (w 0x14940178aa50136 0x114c35784f70a42 0xcac61882ff0756 0x29c405b835b168a))) (q (q (w 0x2e44e88123019e 0x16c0178aa486b7 0x2a9458c832a8757 0xeac388817906e2) (w 0x9e21d5c1230a4a 0x6ec11f8b0503ba 0x15741758c310a02 0xeac005801102ea)) (q (w 0x15f424342798246 0x2a423581dd0176 0x105c1ff828904d6 0x844109828b06c2) (w 0x1a8c356859904ea 0x13943d481bb047e 0xbac61884e309ba 0x2c00881750aba)))) (q (q (q (w 0xd6c13c812314e2 0x33c05b80b913a2 0xb41b9832a84d7 0x48c0dd805b154a) (w 0x2dc05c89d106b6 0x2dc1ad837704d6 0x153c1dd8bb484d7 0x9e61aa8351068e)) (q (w 0x13b21adc08718a1 0x37c17943778d52 0x184c3b743ab86f2 0x230c46988cd082f) (w 0x941dd87c51196 0x1ab435189ff08a7 0x2dc29386911846 0x2e413c8213068e))) (q (q (w 0x9ac0f283cd037a 0x1d41ff446b87ca 0x315c24b84991666 0x2a4116867b0afa) (w 0x148c0dd85990d46 0x2c08d84dd09ca 0xbc0dd407587ca 0x7ec09085230933)) (q (w 0x99c145826500ea 0x1d61f282130756 0xeec3e2835b1179 0x203c24e88a284cf) (w 0xd6e3e188a1113a 0xd6c1dd8ce10f89 0x81c20d83ab8d5a 0x6ac0bc81750a46))))) (q (q (q (q (w 0x2dc235807502aa 0x2e413c8351068e 0x9ac1e481e5037a 0x1d605b86af07ca) (w 0x1c8a235c1210931 0x46c09082f304ca 0xf2403a86a90a4a 0x9ac1a3835104f2)) (q (w 0x140224cc0b70172 0xdcc0fd849d8236 0x2d8c229437384ca 0x1484293853b0d22) (w 0x11ac1b982f30236 0x1a8c356849907c2 0xd441a380b7019e 0x6f405c82790426))) (q (q (w 0x9ac1e481e5079a 0x2c941d5437380ea 0x5e40ba8a71040e 0x1abc1b981550356) (w 0x2dc0de81e500ea 0x2e41358279068e 0x148c27a837680eb 0x6e401783738a4a)) (q (w 0xeae357855d0242 0xeac3d783bb10b5 0xf5414282f302f2 0xe341a883470aba) (w 0x9ac05b80b904f2 0x9e40ef807484f3 0x13b468a407584d6 0x251a13cc3f307f2)))) (q (q (q (w 0x124a179c7dd156e 0x25f4226868b13b6 0xbcc4bb893b12c2 0x149c20085c10b8e) (w 0xcb429085251a22 0xbce538859900fe 0x1134229cbab0925 0x25dc49d89611576)) (q (w 0x1ffc2b289a28933 0x251c229844d0fb2 0x25b227bc0cf17da 0x24e43fb87d10aca) (w 0x148c200849909ee 0xbcc26884ed09ea 0x26c18d86a30d5a 0x1aa41bc86af00fe))) (q (q (w 0x2a940bc82650e22 0x2dc0678ac70246 0x7940ef81bd00ea 0x2302179c26b0792) (w 0x4a24cc8a10776 0x258c24c8343067a 0x2e405b86af10e6 0xddc290449984d6)) (q (w 0x4c1fb83fd0aa2 0x48c1a1833d154a 0x146c50288cc86ef 0x234446484a314be) (w 0xeec13387c50fd6 0x13de2be80cf065a 0x944ff862f16ad 0x93411f85c109ee)))))))) (q (q (q (q (q (q (q (w 0x3d41af8677041e 0x17bc27b420f819e 0x8541858309045a 0x99c4dc820f041a) (w 0x6ec3548599115e 0x2e402d826f00c6 0xddc0f283cd037a 0x126406780750aa6)) (q (w 0x5413581df05e6 0x5e453c80b702f2 0xf2424c855306ee 0x2dc135807505e6) (w 0xeec51f420f819e 0xddc107822d90b6 0x1d417984990aa6 0x2dc05c80cf04d6))) (q (q (w 0x228c1dd88c2841f 0x99c351820e84cf 0xbcc24c855306ee 0x1d405c80b7019e) (w 0x31a42a8420f84d6 0x12743578c7909ba 0x5d417586ad1676 0x2954457426f8236)) (q (w 0x6ec05486a904de 0x83c00881750236 0x1d405c80b7019e 0x1d613581e503be) (w 0x83e05c8c13016d 0x25ba137cbb30aad 0xbce5f6881f0ae6 0xbcc04384b71341)))) (q (q (q (w 0x1abc4a387dd12d6 0x1aa40f281bd0d5a 0x2dc13581df041e 0x1c440be84ec84d7) (w 0x9ac59280a119f6 0x2dc1078a550d52 0x1d603a81210016 0x1d4090c6a912f5)) (q (w 0x1d605b86a3016e 0xeaa107c9350459 0x233a116c0b700ea 0x9ae35488af0776) (w 0x83c0bc81b50246 0x1d405b855d045a 0x1ab413a40758172 0x331c1bc420f86f2))) (q (q (w 0x185459e422d836e 0xdde5dc855884eb 0x18f21d5c69511a1 0x2a0c3c984910852) (w 0xec05986e50dce 0xeec3e244998966 0x1aa4401449d8f86 0xe2c1e944dd9a92)) (q (w 0x113c2228b5289ef 0x137626e826a8a03 0x296c1e98a4f07ad 0xa6c1b1851b8fd6) (w 0x159626e899304d6 0xf5c42584f71a71 0x15941de87e514b6 0x137613584dd1326))))) (q (q (q (q (w 0x159652d83d71325 0xb0c15e84f713dd 0x9ac3f28a5b0aca 0xef428d44f79326) (w 0xa6c1b1899309ee 0x26442f44f784d6 0x146c3d781b68a37 0x13743f5836304d6)) (q (w 0x5e40db451b89ee 0x166e16182168acb 0xaf41c5821719e1 0x219c1eb83d30586) (w 0x6ca313c26b0aca 0x114431381750216 0x1cbc4f388728217 0xe4450c86ad0d5e))) (q (q (w 0xb2c39383d300fe 0x21b42c7829b0562 0xf5c0d9c099014a 0x9ac22882a50c4f) (w 0xde2085c10b14c6 0xb0c00b838b05d2 0x2942174c2a1057a 0x73c6bc445186da)) (q (w 0xe3422880168cef 0xba41eb83d5060e 0x2643f387fb02ea 0xebc08587ef04d6) (w 0x114626e84f70a36 0x1f9a348c175036d 0x146c1d7810b0aca 0x1a4422884dd09ee)))) (q (q (q (w 0x1e2085c4f708a2 0x1e60cd819f0906 0x9ac228c2a5036d 0x6cc1e744dd82d2) (w 0x4ac0da41b3813e 0x6dc04f81b300ea 0x9ac0b484dd071e 0x189a0d9c10b025a)) (q (w 0x27c0da812b0172 0x6dc085812d04d6 0x348a228c26b08a2 0x1ebc26ec1b90062) (w 0x137413544f784d6 0xa9427b83af10ce 0xa96228817904d6 0x1ab4397809f09b9))) (q (q (w 0x13de228817904d6 0x146e22684b31595 0x9ac04f84dd08a1 0x1596084824a89bb) (w 0x246c1f18acf1221 0x1a8c50c462799e2 0x1fc052886d13ce 0x6c39381c90c4e)) (q (w 0xa6c15882c90596 0xa940aa810b04d6 0x21cc0d9872909ee 0x11440bc817d09ba) (w 0xe2c52888868217 0xf5c1ea836b071a 0x137408581790306 0x42e1358451054a)))))) (q (q (q (q (q (w 0x16941fb85a71731 0xf5c11f80170462 0x6ce00c800b0716 0xa963e283af0f91) (w 0x24221b5c6910215 0x1aa4228c8cf075e 0xbce1798aba89bb 0x26120d9c1b30551)) (q (w 0x258c49f87d513ce 0xb2c52982e91312 0x6cc03f829b0562 0x64116838d0716) (w 0x294049855d0022 0x1ab426e826b06d6 0x5d40da86a30d5e 0xdac26e8a770216))) (q (q (w 0xd541eb410b84d6 0x198c25a8c7e8367 0x12f46028a3513d6 0x42c1bf422d8392) (w 0x75451a410b9aba 0x24415342e98a72 0x20ea10ec2c5043a 0xdae15882bb07ae)) (q (w 0x137601580310559 0x1a5434b843f0e69 0xfd439a869a89ef 0x189e27b867b09fe) (w 0x132e26583f30999 0x1336421852b13ad 0xc92348c3f90991 0x12bc2c346e5853e)))) (q (q (q (w 0xab402d82768dcf 0x91411f820b14a2 0x1d961c883d08e7f 0x29fa3b7c69d10a5) (w 0xcf454a8a3d0732 0x15623cac839106e 0x1af442b47a9889a 0x1ebe308837b0d82)) (q (w 0xca404e80a319a9 0x7b240cc2ad064a 0x1c7417780e1021a 0x28c242fc09d012e) (w 0x134442f849f094a 0x28840c886b501c6 0x1eac3da86f70e9a 0x154c0c0815f0f6e))) (q (q (w 0x8940de818906c6 0x1a5c2a381ec8f6f 0x198432484bf098a 0x1ebc58586bb10a2) (w 0x113442088190f6e 0xe040c4884b0886 0x1acc2a986b10ad6 0xd8c54a883f0be6)) (q (w 0x28f41a383d707a2 0x129469a88468f5f 0x184430988510c92 0xf5c0de87af0f96) (w 0x1ebe0af8a3d068e 0x20241a981cd0fc9 0xc1c50f839d13de 0x20ec35983d707aa))))) (q (q (q (q (w 0x1ede0d18cc486a7 0xee01d80391465 0x335242fc45b093d 0xab419483250122) (w 0x14ac34d885490f3 0x15403d48bb8a4e 0xe9410883a680f7 0xf5c2ee8ac6874b)) (q (w 0x1aac42743a78c8a 0x1ae42b38613108a 0xbcc2c3490f8d76 0x213c0de81e70d56) (w 0x18dc31e861306d6 0x1ecc3da86d71442 0xdec2e384bd121e 0x215c423868f0cc2))) (q (q (w 0x284435d436b8d7e 0x12940de890f8ae6 0xe6c32483d71012 0x17a44f78295051a) (w 0xdec423836b10a2 0x1afc42b830f0cc2 0x9244f7436b8d1e 0x7ac1eb891d859e)) (q (w 0x1a3c187836b0f7e 0x1afc1bf83a886d7 0x2eb42f6437f861e 0x17b249ac3f509f2) (w 0x194428e8bad0826 0x1b9c42089350cf6 0x82c14a864910a2 0x1294296884306fe)))) (q (q (q (w 0x1ed451085870b0a 0x211c40485730d76 0x24741eb81bd03d2 0x215c187866106f6) (w 0x1f94347868d0d7e 0xd1c621436b86d6 0x24761a3832486ff 0x7e435185151a8a)) (q (w 0x228a49ac21703fa 0x33c0a6478f8f1e 0x23bc29787ec829b 0x924146854e927b) (w 0x1a6c1e983d7061e 0x14b445f80b70d2e 0x264e43185271186 0x234c3c98a21195d))) (q (q (w 0x153c25e86730c7a 0xb0c16582bd119a 0x7943e288c30562 0x1a5c1878cf6936f) (w 0xd8c43188bf016e 0xa1c66549d1876a 0x171c4db83d113a2 0x22fc05b86970d36)) (q (w 0x264c0ef88c30a5a 0x224c1d688b70a4e 0xed41b18863076e 0x234429c88c2816f) (w 0x2de1da87eb016e 0x6e419482a307ad 0x15da45bc1230052 0x1a6a4c9c213052a))))))) (q (q (q (q (q (q (w 0x7e468e49b7868e 0x27bc10b8013002e 0xf5c187828d1a72 0xd1c558869707a6) (w 0x25cc2958d0693a3 0x14ac29787f893b7 0x2014296897c8a5f 0x22dc4ae4a058a5e)) (q (w 0x14e43fa4a1190aa 0x14e43f24a1b929e 0x284450d88b7108e 0xd8c29389d1140a) (w 0xf5a50ec0b70772 0x28741618a318686 0x14b447e4a1d816e 0x4643a84a3791f2))) (q (q (w 0x48c6ac85208ea3 0x287451e87ef146e 0x287605b83ad0a4e 0xc1432a80df05e9) (w 0x293e19082ae8cab 0x10ec2f686410555 0x29566ab832a94a3 0x23da52dc3ad1211)) (q (w 0xeb45914a5f9672 0x5dc0bd81f894c3 0xeb451b87ee94eb 0x242c29c88fc946f) (w 0x148419386550d2e 0x1fbc51b81230052 0xeb41b18527147a 0x77c0c34a37816e)))) (q (q (q (w 0x3745e2805f030a 0x286c4ae418787ca 0x29e61a38a77940a 0x17c0c280db064e) (w 0x6b40d582ab0a42 0x61e0c3852703be 0xf4429c834710a9 0x1f940c08197108e)) (q (w 0x159c1374181830e 0x19cc2e388570c7a 0x12f442a8baf136e 0x27bc42888470a72) (w 0x61e0aa85270fca 0x15a425e8b870d69 0x108a0cbc82d12fa 0x13b41fa8abf1636))) (q (q (w 0x286c29085230cb6 0x2ebc50289c3032e 0x36c0c28aad00c2 0xca41938227044a) (w 0x149c0c381df0356 0xb2c16182b1037a 0x28740c082bd079a 0x28dc1b183b9016e)) (q (w 0x2ebc53b41878156 0xc9c29080db155a 0x30fa137c5270356 0x171c42b863d0ace) (w 0x21545d789b70ce6 0x21444238539097a 0x134413787e513de 0xac40de8527030e))))) (q (q (q (q (w 0xaf41e682cb0586 0xee405b8a1d0302 0x1f7a0c3ca3706c6 0xc9c32a8539175e) (w 0x1efc0d5826f0fa6 0xf340c382c90f76 0xee41b185270302 0x60651b8a1d016e)) (q (w 0x61e3f9852d126d 0xc9a137c3050649 0x2ebc35ac5210caa 0x14b44b6894d068e) (w 0x1fdc0d589610a72 0xd8c2938181108a 0x28dc50e80b70772 0x2a0655289148303))) (q (q (w 0xca405c834712b9 0x5dc0bd8a81044a 0x2d340f64ab78356 0x1c740b9805f00b2) (w 0x2ebc35a8125023a 0x2adc42a8843068e 0x2aee29385390a5a 0x2e41a38a050fe9)) (q (w 0x5ec3f382250652 0x2b2e3f281ab02ee 0x2e41a38a05129d 0x6ac56f82250652) (w 0x6045658abb108e 0x287405b83b906c6 0xee44294181946e 0x2aee1dc8cc2940b)))) (q (q (q (w 0x7e2565c2250251 0x1484194809909c6 0xa45388711125a 0x179c09e40298246) (w 0x2ebc4db86270cf6 0x25dc29687fe827b 0x200c296897a89c7 0xa4353895b159f)) (q (w 0x149c1b180b70302 0x2e453c40299576 0x26406f8aa48173 0x1c444968521064e) (w 0xa5409e492d8246 0xf4444386bf0ca6 0xa8c10d8227060a 0x6ec1948327014a))) (q (q (w 0xea209ecbaf1562 0x34ea53cc3cb165e 0xf4416182bd042e 0xc1417a866b14f2) (w 0x2bec1e84a798642 0x221a55dca4b057a 0x189c1658a7f15f6 0x27cc69a4adf9562)) (q (w 0x253c40e87cf168e 0x1942218acf129a 0x30b40fc807d0942 0x1cd414f83ed07e6) (w 0x8441878a7f07a2 0x10d410d81bd15be 0x89c55d811f136e 0x77c5588a79064a)))))) (q (q (q (q (q (w 0x4f408c81af06c6 0x24b453b8baf03ca 0x2dc50e80b90302 0x2aee2938a370052) (w 0xf4415e80131269 0x2aec3398ab10d7e 0x6bc53c83250436 0xd8c09e8119023e)) (q (w 0x2ebc55881e503be 0x60405c892d14ee 0x149c05b8a37143a 0xaf41ce83d08173) (w 0x1efc25e8d308303 0xf4442882b10592 0xdac3df493594fe 0x221a1b5c587097a))) (q (q (w 0x21442f48649052a 0x28842c384a506d6 0xf2c18786bb0f6a 0x6f42b3893506f6) (w 0xdae2e386611096 0x21e455dc05b0551 0x7b44f7821b155e 0x20fc1e58a1f073a)) (q (w 0xaf44f7483f90ae 0x19cc41f83d10586 0xd1c423836b10ae 0x14e442a8baf136e) (w 0x21143f28527108e 0xc9406b82f486d7 0x86c4f7483f8652 0x89c2bb4879907e)))) (q (q (q (w 0x82c14382950552 0x2b7e04e8840943f 0x28dc01480b906d5 0xeb41dc80b7143a) (w 0x2ebc09186b48053 0x14b4458889f0f22 0x2a543f488a30a72 0x149c05b802906ba)) (q (w 0x220a014c3b706c6 0xf5c146830d048e 0x4440a6815107a6 0x149c1ae889303c6) (w 0xfb402040b7819e 0x34404c809303f2 0x33c0a681510372 0x14ac5f988f88173))) (q (q (w 0x110421b869b1216 0x86c112804107e6 0x23d448085270652 0x14c448542478222) (w 0x13ec2838be10d2e 0x76c123814f154e 0x444193852703c2 0xc9c10d82250172)) (q (w 0x1cc47e81110652 0x34ea05cc0cf0a4e 0x34410b887113b6 0x22dc0a683270606) (w 0xaf416185270222 0x34606781e307ae 0xc3c0a686970225 0x344461854f061a))))) (q (q (q (q (w 0xaf416183d30a4e 0x2e406781e307ae 0xedc1d68363016e 0x215205bc029076a) (w 0x210c220852b136e 0x54c08a81170082 0xb244f7830d029a 0xf4c1eb82c3057a)) (q (w 0x2e62938847019e 0x215429585231085 0x211c2208437136e 0x2a5405c813b0a4e) (w 0xd8c41b83ad1076 0x34601483b9016e 0xca410d82250081 0x7ac067813b01a2))) (q (q (w 0xeb441d8a950172 0x2dc1b188370052 0x148442140d18772 0x141c5d788550a56) (w 0xc9c0a78aa709f6 0x30dc32441138a4e 0xea42b982950d76 0x1dbc1bd830f10ae)) (q (w 0x198440482cb14fe 0x60448788568277 0x19841bd830f13de 0x27bc3398856829b) (w 0xf4449a82bd0ae6 0x19ac1d4414d829a 0x82c161887907a2 0x214425e814d041a)))) (q (q (q (w 0x21542e38baf0276 0x45c421852b1176 0x1efc40480d10226 0x2e40de81eb03ce) (w 0xa40678527108e 0xeb41dc883b106e 0xa61b180b7152a 0x2de1cd839713dd)) (q (w 0xab205cc09d19e5 0x13fc31140d19576 0x44e34d8d610d2a 0x53641f83690649) (w 0x91e12482430559 0x1c440bc81751501 0x2944250436b8246 0x14f466f4437886a))) (q (q (w 0x26e2298c0bd099e 0x34ca2a7c3f308d2 0x2ce42508443094a 0x17a46b04623814a) (w 0x221c12f8d408d6b 0x1e461e88343067a 0x2aa241bc1191565 0x102412548798132)) (q (w 0x149c34d8a76916f 0x5d46ba81f89177 0x152c34948f582f2 0xfdc2d583fd0b4e) (w 0x24d647a81ba921f 0x276e0fc83e310d9 0x167c1ec84030ef5 0x1efc0ec88468ef7))))))))) (q (q (q (q (q (q (q (q (w 0xfe42a541c38386 0x16661f38598943b 0x21a204ac3e50129 0x35746a745178a2e) (w 0x15e02b863090d3 0x345a318c5a70e69 0x70c69647358246 0x14be2978a1a8387)) (q (w 0x2cd23d3c0170f4d 0x84c4c5410f821e 0x1b7636e88629317 0x29a250dc1251639) (w 0x10e460a4a379586 0x2a9e3888d1a94d3 0x30822cec1f70b39 0x168c38d4aa98016))) (q (q (w 0x2e600480b88e37 0x13da385c1f30e15 0x73c6b644f79562 0x1ad610586b49567) (w 0x2d8a3bdc4090ef5 0x16845e64abb8426 0x12d62cf84b49587 0x10ba2b7c5a10add)) (q (w 0x3c225442f8976 0x12ee2cf85ce8897 0x1e9a09dc68f0275 0x14fc62b45a1842e) (w 0xdce35783728a7f 0x33722e7c2131991 0x14dc21747a7814a 0x10de57e8436885f)))) (q (q (q (w 0x102425880870921 0x2c764728d46960b 0x2c8e4318225183d 0xed401481bd139d) (w 0xf4c1618700939f 0x1fac40880cf07ae 0xa42c481d5039e 0x1f1404f8073139e)) (q (w 0x218c1db88930126 0x230c380c3b506c6 0xa9a592c75b076a 0xe7c67f4b2f9a7a) (w 0xb245b683d51182 0x7540e687c51022 0x1f146508140873f 0xf5c1e982c90586))) (q (q (w 0x16241cf87eb019e 0x273c59288c30b02 0x224c03980290eb6 0xed41b18863076e) (w 0xfac2eb86e08283 0x32427880eb0dd6 0xa40af88350322 0x2334462885d1172)) (q (w 0xb0c51b82f70596 0xb243e281cf057a 0xedc449836300e6 0x35346a540c9876a) (w 0x1bdc36b863d0192 0x186c2c487670ec2 0x73c60e85730c3a 0xe6440888d3180a))))) (q (q (q (q (w 0x33c1e9837b1942 0xac44318029025a 0xb2c46682c90f8a 0x224c15e82c3146e) (w 0xd8c03983b5076e 0x3ae11683aa8193 0xc3c1cc881111a6 0x22e41bd83c71942)) (q (w 0x28dc17b88c510ba 0xac43f582bd0586 0x233416487c50052 0x1cc1db88930596) (w 0x2302116c3b506c6 0x1a842b181b9083a 0x23242b788d30d86 0x17242e985d50d12))) (q (q (w 0xc2c1a888bf11a2 0x8b41e9832d00ea 0x1b5c4e3863d0b8e 0x28d43b0875f0c22) (w 0x3243f581d513d6 0xb0c3e288cd146e 0xac416482cb057a 0xedc44980730052)) (q (w 0xd8c431885d1172 0x2bec51b422d876a 0xf541838619073f 0x224c039822d07ae) (w 0x8b61da8363076e 0x1004126823f0b85 0x1d445f84091192 0x2a0c248836310c6)))) (q (q (q (w 0x27121d5c3b50282 0x234c4668c1d0c26 0xa541ce8811074e 0x23241d58a371942) (w 0x1fac45f81d50812 0xf540678075060e 0x1f14248807307ae 0x2a0c03f88930126)) (q (w 0x218c1db8a170282 0xed4461822d06c6 0x11c1418ad4874f 0x2cc05880370476) (w 0x18ec31e82f703aa 0x3244668a370fd6 0xac416582bd0586 0x1d8437486d7074e))) (q (q (w 0x123c06387c50ece 0x285c36e80930e02 0x1cc461822d00fe 0xedc449836310c6) (w 0xed4462885d1172 0x1e2023c1411506 0x441cb80ef02ca 0x20c205849080f3)) (q (w 0x32603f8ad88163 0x352a077ca870496 0x14042ac4141970a 0x8ee1658ccc845b) (w 0x51a1d3c30f110d 0x9b44608b3102be 0x230c0de80290d56 0x218c03981df1022)))))) (q (q (q (q (q (w 0xed41db889306c6 0x5065598140828f 0x15b42b882811465 0x564072818f031a) (w 0x1914123888682b3 0x63657d86c10732 0x7943e281411389 0xed40ef88111186)) (q (w 0xd8c0398863008e 0x51c03182768283 0x8341188419162a 0xab41558afb0752) (w 0x50445e8a1707a2 0x15cc03a83b71126 0x77c40888c311a6 0xd8c0398863008e))) (q (q (w 0x171c0754147876a 0x233451b863d05ee 0xac416582bd0586 0xe0435d8661028e) (w 0x22e401488d30ae6 0x78c3f588c510ba 0x204446181e50f8a 0x1eb43b086d703be)) (q (w 0x1cc02389cf0eba 0xedc4498ce500ea 0x22f41b18863118e 0xed45db83b50282) (w 0x51e1da8bb681d7 0xab42dd80350869 0x188c46682cb0c8a 0x2304465815f0c26)))) (q (q (q (w 0x184446786a70d4a 0x51c4698c1d0ae6 0x204446181bd01d6 0x285c039804703be) (w 0x50445e836310c6 0x11e1da83b71126 0x2b92075c0091115 0x50615780630c1a)) (q (w 0x51e252849f055a 0x63e16482cb1975 0xab2140c4af1185 0x1cc0a388bd031e) (w 0xed41b183b71126 0xa040234147808e 0x79465b4281876a 0xa2c1238a370fe2))) (q (q (w 0x2334324864b0556 0x224c039818f0502 0xed41b18863076e 0x32b20c7c047094a) (w 0x230a140c0350b76 0xeae0f287c5097a 0xf543f8823f073d 0x192c46683ab07ae)) (q (w 0x224c250828100e6 0x22f402384a5076e 0xd8c43183b5031e 0x32fc0db439f828e) (w 0xb2c46683ab0372 0x22f42508035073e 0x218c0398147031e 0xed41db889306c6))))) (q (q (q (q (w 0x230a0a3c047094a 0x218c02381470f0e 0x11e1da83b706c6 0x169c14a88871105) (w 0xd0c0a3c64b0c92 0xedc1eb83d50fe2 0x16120c7c4a5008e 0xe7e3d285731442)) (q (w 0x22c4314868b1166 0xd0c1a3833d1106 0x11c01483b7065a 0xf1e36088b28757) (w 0xeac1e8837b1936 0x6f401488a3101e 0x184432585c703be 0x12941db818f0c92))) (q (q (w 0x86c04c8bdc8757 0xe641e843eb955e 0xfac443841d867a 0x1f821f5c6290c42) (w 0x206a280c94b0962 0x326a2b6c7bd0962 0x14042b685718702 0xa2c13b45d58052)) (q (w 0x181e30380630c33 0x1b760528b1b0556 0x17bc388854b175d 0x9dc1f983f900be) (w 0x21da370c28b0c5e 0xc04370826d111e 0x221c19e83d1061e 0x91c11382250516)))) (q (q (q (w 0x11c1b182ad0556 0x26ec2da46eb8b4e 0x25d424587ab0e03 0x86411387cb0d7a) (w 0x1aac154896105e6 0x20841c08047184a 0x171c324861112fe 0x247a245c4a50c96)) (q (w 0x10244bd894f00ea 0x335c17947878b6a 0x1e1c3b887ad0d7a 0x11c10c822712ea) (w 0x1dc64bf88210702 0x122c3b886190551 0x1bac04f809910ee 0xfac36e85d51276))) (q (q (w 0x171c2d386110756 0x7940ef864b0c92 0x1294023836303c6 0x15c21d5c18f037a) (w 0x34430c448b8052 0x1a9c42245718552 0x161442985670bab 0x215434587a51442)) (q (w 0x2dc1e8832d068e 0x11c01485710436 0x20242e38363152a 0xee430888570916) (w 0x1dc619e83d08dd7 0x1e1e42580b7110e 0x1e1c10d86050551 0x122c40486eb0c4a))))))) (q (q (q (q (q (q (w 0x192c0c781bd008e 0xd8c54a86490c22 0xee41d58857094a 0xd0c19e8886831f) (w 0x1f2e1f9862e8f8b 0xeac1dc818f108d 0x15c410d8886831f 0x63c31486210f2a)) (q (w 0xeac54a884b0c92 0x129402383b906c6 0x5400c8866831f 0x1fae0c78a608757) (w 0x30c1f981e1004d 0x9dc02a862f0182 0x15c404982ab0516 0x1f2425888fc804f))) (q (q (w 0x192436e88f7004e 0xd8c1ae8a3d094a 0x9e0c783ad0fd6 0x1b7647b84b10f91) (w 0xfcc14481dd00f5 0x17bc22080c50182 0x12c43e480930556 0x86c3988c4711ee)) (q (w 0x1b7203dc4a5044e 0x1ec15680a50126 0x26ec20485b480f7 0x11c03d88fc818b) (w 0x63c1b1835d147a 0x4645a7407b875a 0x89413688668dbb 0x1fae6a882ad0556)))) (q (q (q (w 0xc9c10d8bbf0b41 0x4400c86dd1a3a 0x18946b348118232 0x1ec2f486491022) (w 0xd7401387eb1876 0x12940c78a3d1202 0x9e02383ad06c6 0x1ee08c83ad14a9)) (q (w 0x7c2db876d0b21 0x1d8c3ad8a831376 0xeb454f401f8b02 0x20462048a40831f) (w 0x222e32f80dd0375 0x33c1b086450d1e 0x242408c891f05de 0x9dc2ca82110516))) (q (q (w 0xab415582270436 0x441b1835d075a 0x1a3e0c78047147a 0x243447d8bcb11f9) (w 0x1d6c484869d0d4e 0x240c20484911506 0x23dc03f80270052 0xd7451e868f014a)) (q (w 0x3022447c3ad06c6 0xcac21082ef0b32 0x29444782270d02 0xd741d6850b0d1e) (w 0x28f408c800b06c6 0x33aa0c7c18f008e 0x36c11381bb014a 0x1d41938d1d01be))))) (q (q (q (q (w 0x4408c818f11f2 0x11c1d6800b0032 0x63e1b1835d147a 0x23f2340c1bb1479) (w 0x1a846b0468f8496 0x1d642da88fb0b8e 0x14443a3873b0eea 0xa4204868101fa)) (q (w 0x8643f58905004e 0x23e413082271206 0x894433805f0e22 0x354402382ab055a) (w 0x28f41b1835d031e 0x130c59c4681875a 0x1a0447b44c39636 0x17c03187110986))) (q (q (w 0xaac113822510ce 0xd740c78d51055a 0x11c1d68363147a 0x16d42e38d60831f) (w 0x1d1c4b98775031a 0xab410c85110496 0x1a06155826104da 0x35843ad85c70e01)) (q (w 0x254c4a7818d0b12 0x9b415682190d02 0x2532340c2ab04c2 0x253c3e78ab319de) (w 0x1a04204881d12ae 0x9b40c780270052 0x287426446818556 0x15dc3248bf10d2e)))) (q (q (q (w 0xc3c6b086e10e03 0x1a044c08887031a 0xf440de81e503be 0x3f418f811107ae) (w 0x89c0c78aaf06c6 0x9841368047055a 0x2acc4b2418d8556 0x26544ba87d7104a)) (q (w 0x1b8618083268d03 0x1f1444387eb87a2 0x1c440c681ba911f 0x30642bb418d808e) (w 0xaac109828b15f6 0x224e1568227155e 0x6f438f88b710ed 0x6dc55380fd0232))) (q (q (w 0x89c112818d0376 0x9c0238029055a 0x57c2b4822c831b 0x1d342878bfb045b) (w 0x100c205875b10f6 0x228c40780ef0b12 0x6f40f281df0f86 0x227c0dd80fd036e)) (q (w 0xedc0c68859114a 0x1c440c780270052 0x1844380418d808e 0x252c49d881b0916) (w 0x6f40f181e503be 0xf5c1e88399061e 0x224c11387c5110e 0x227449f82ad155e)))))) (q (q (q (q (q (w 0x11c1db8711031a 0x7c4bd418d831e 0xf744cc84091112 0x253c60e895e8e03) (w 0x2da44bd48bf903a 0xfec26447018e02 0x6ac4478c2507ee 0x9dc023818f03ca)) (q (w 0x6e2460c36300be 0x33aa463c3d7063e 0x1d41938aa501be 0x224c46088c69193) (w 0x11c15682ab155e 0x22c2460c18d031e 0x233e19683470d16 0xa1c32283d10b8e))) (q (q (w 0xedc1b182710516 0x9c60c780470052 0x18443148c1d1165 0x2ebc38c88b091a3) (w 0x198407280e700ce 0x15cc60281910326 0xa641bd839d1166 0x13241fc847f0a96)) (q (w 0x19143248bf10b8e 0x21640c7804711a2 0x1bdc3f48899114a 0x2c43af89c70ece) (w 0xa42c4875b1506 0x1f0c44f889d1146 0x1faa23fc027076e 0x19141218883067a)))) (q (q (q (w 0x1884350835a8e33 0x1c643088c1d1166 0x554013804708fe 0x6f41db880f1146) (w 0x6ac0c781e503c6 0x9c602f82708e33 0x1fae1a1833d1105 0x11c38c847f0652)) (q (w 0x7940f1880f02aa 0x271c13881ab031e 0xa40de85890ebe 0x9c61db88a3004e) (w 0x1d7c4e38ba90d15 0x3364458858908ff 0x33c1a387eb052a 0xa41eb83d5065a))) (q (q (w 0xedc0c78027008e 0x2f4c2708b188e33 0x234c352835a91a7 0xca406d830105ea) (w 0x9c403a832707a2 0x1c640de81e50356 0x5540c7804706c6 0x1faa138c3b71146)) (q (w 0x77c1eb83d50736 0x63446082710e33 0x6360c78047076e 0x22c42c488d108fd) (w 0x33c1a387eb19b2 0x9c0238029065a 0x9c61db880f031e 0x7d41b2c5f706c9))))) (q (q (q (q (w 0xcec0af80691a6a 0x1a9c34588ab1142 0x19942e388af0d4a 0x19142458573180a) (w 0x9ec1ce82951166 0xdec452818f076a 0x271c3b386db0dee 0x9c01485890ebe)) (q (w 0x197a0fac3b71162 0x16e4457889f1266 0xc9c19280fd0f32 0xd8c44185770602) (w 0xf4445380470052 0x63c3228661076e 0x8345f183a8876b 0x1d6c43d8363076a))) (q (q (w 0x7d401380290b12 0x78c3f481e50f86 0x9c41e883d7037a 0x63c38c880f1146) (w 0xf1a1dac3b7008e 0xed41e3c611183a 0x271c1e8880f0d0a 0xf5c0de85890ebe)) (q (w 0x9c014871904e2 0x22c4023818f1146 0xedc1e343b5876e 0xbd4005822e878f) (w 0x17de180814d08ff 0x22840af83651a69 0x17dc35286a71156 0x22cc573848b05ba)))) (q (q (q (w 0xed42ee85e918be 0x1b6c1e386450b8e 0x6f41bd85890ece 0x228c13883d707a2) (w 0xa41b18719101e 0xedc023818f004e 0x33c403184c285bb 0xaac44786dd0246)) (q (w 0x89c1f18893155e 0xea410a82ad044a 0x231c1e481df1126 0x16a43224365855a) (w 0xe641b243b58b4e 0xed43e2888707a2 0x63416e8aaf1126 0x6360c7804706c6))) (q (q (w 0x1fc41e881af0dc1 0x63c0c68047067a 0x232450e813c85bb 0x78c0d681af0992) (w 0x89c2f7834707ae 0xa54154864517e2 0x11c1db8147050e 0x24c04c809f014a)) (q (w 0xed416e8887031a 0x19642cc4365831e 0x17142fbc263078f 0x1084113832b0552) (w 0x8ea36dcbf10b9e 0x10244ce423b8bde 0x102440d48a79296 0x1434453848b104a)))))))) (q (q (q (q (w 0xa42c4875b10f6 0x28ec40889749183 0x3ec07084d11182 0x8ec1f683f503f2) (w 0x22fc2b882270636 0x1b6c30883eb0c4a 0x6b40d78075068e 0xf440de81e303be)) (q (w 0xb74443836507aa 0x11c01483b706c6 0x63c1da807f004e 0x24c04c809f014a) (w 0x6bc19440fb831a 0x86c16ec3d70477 0x63402380fb0686 0x9c416e40fb831e))) (q (q (w 0x11c0c78719031a 0x191216ec3b701f6 0xea444182430d82 0xf441db836306cb) (w 0x203c0fa818f04e2 0xf5c0de83d1076e 0x8ba0fac18f04e2 0xd9410582951412)) (q (w 0x1fa43e186e103ea 0xb40f181e5035e 0x9c416e83d707a2 0xd8c07d87191146) (w 0x6340c78047076e 0x1984268865e81f7 0x1d14344850d10a6 0x1ce42ca831b138e)))) (q (q (w 0x15dc24886250ae2 0x9c01485ad0812 0x1fc1a1832d10aa 0xee442587c51126) (w 0x63c1b180fb152a 0x2ec324418d808e 0xa1c14580a707aa 0x7d611382a901a2)) (w 0x224c420818d109a 0x2a541dc884b0f8a 0x11c0c7836301f6 0x31b)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(15,9683596967739802432534322332178104480237915226130),(17,127242025229758921382625287),(18,1135039060446134318),(19,132502962970683),(20,729147),(29,16617053857904990317674203731435069449),(35,1491003),(38,139099898593326),(39,124824321182498850242396171),(43,111611974123661),(51,16616688715103144019930474951534026758),(52,703177750965524787600633831443),(57,12886425782),(58,14429921439),(60,477899565403894972799394144400),(61,7084373974306413240379),(71,7932924197847889485967),(74,116009685147786),(88,12322816898391328563207),(91,7121294485151041167390),(92,7933036814229268979851),(98,15237479035876024115238),(100,87421509361679),(103,1515673),(104,96768768655499),(105,41210753581376032558203618723437396106),(117,981886983818403975),(119,26421530147491132530697548603102330897),(125,132502963609659),(133,12550848672),(135,87421443252359),(137,41875732783974895613087122125630079148),(144,1532000),(157,2776776293984364753174709214336918216406990878),(158,41376602847180367809098174744598069392),(160,7490215860775293337742),(161,32342344752912628822786065),(163,72845455328595368381579310),(164,7121267458605139001480),(165,36574286124867380446691360),(166,8929075413172348158118),(172,1740996507042492823597702309067717653176937703977110364172),(192,1139516820946280621),(193,125903880405126),(195,7896134288640320413774),(198,614091104867072218823157014587),(199,132504037490747),(203,5030423855269815266256870472679441),(217,1121502421899878560),(225,105563720646689),(248,196819561537571),(250,328070587348817246746781772620618632650886),(252,873790146729820294),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(257,14905419600110310195234),(258,873791246241448070),(259,873793445264703622),(260,873797843311214726),(263,56826413405907541311045770),(267,107214464712872),(270,788223404620783751),(276,30831298194872739230449698),(278,3858165048411301542463756833301405698562957318),(279,1035923583082487942),(280,1035927981128999046),(285,6789226069127194730639),(291,128104850071694),(293,29319698144468883111936022),(297,2170465435547780508135207559380998),(298,12214288438),(299,13355929156954310008879),(301,10994520702001000833034),(302,10994736881380318609451),(307,12215238752),(309,12550848686),(311,1103483076057931942),(313,1053944579064430763),(314,209532293924836160822824809563602059799193903767363594),(315,1053944578930204810),(316,614091407541384104182428123282),(320,128106460790951),(331,8744666513181148037259),(338,105565331259408),(345,864786795631353905),(367,69823878667341090608521391),(368,1378133375302656018),(372,36574175493945280184918033),(376,837769598330101906),(377,138553096110173),(378,1089973376486105234),(409,1860030631871299598),(420,72543408422209336036810896),(422,106393072833226210968010784),(425,626450858518135188441434169374),(427,14020088505352482938909),(428,7084391984856363483200),(429,4746623651377719184735276034687002),(430,12886425774),(437,64986662710816038026526806),(441,968382784086392978),(443,27808651514382943346966542),(446,1134992872366907451),(447,9187347846252058771629),(452,96768768458795),(463,13909408034862643019805),(464,1058442130840871051),(466,1135012671898730652),(467,74055119017970746848018600),(469,107215269707840),(474,16175112368),(480,14351855151611644330014),(483,15705333939),(497,113812541137055),(518,4908875494824631247585896018624655),(520,12027736546106405347334),(522,1121523315976560841),(523,309519165923789311318331490321),(526,1139516820879220912),(527,614076294787912180517957714055),(528,963883583378350214),(529,1035941177416278150),(530,64685206127272410331078795),(535,3837359656632313913361),(538,1049465171377447046),(539,576949579437753854169768378502),(547,25577393810342749760629556947743772732714110763015),(549,8412683685340961161351),(552,16241918134),(553,27808651527896491276943374),(554,12322906976431257542726),(561,1053962173398221003),(562,981897982156300426),(563,41875590789771370754909655534960590986),(564,1053962173263995018),(565,968383331963191431),(569,128452353245149422426865676),(571,1085495067505434827),(572,9150634525731381903510),(575,599232499111751435999570624679),(576,1085489020191482032),(581,4612172460517417549853),(588,279798327856874156190974746638),(589,8634058125577939419334),(590,100067236249616),(602,2535600816102142132265419658395682),(603,264948488252807814147404341262),(604,12322906976431257542670),(605,2454431560583041301546289728946210),(608,4361238062473204929685562686955654),(609,596756620066319953411897024646),(613,131955422773392),(614,4340826880808157775752361127706654),(622,96768768532615),(625,1053925882802675799),(628,981902380739747986),(629,1103514963975757970),(630,1089990970819895442),(635,9187577558973266985127),(640,9298086833846011830353),(649,27808651550416138681237526),(650,7084387492802749333650),(651,119861331779735),(653,279807093823638639888784769041),(655,932341891634380945),(663,117657945710681),(664,310373578302517129905776959619067538579612),(666,8523260545002160480320),(670,8412692696941886718105),(671,9187568539678377894089),(672,1040432131049119914),(675,9187505488733100589209),(678,136354006220952),(679,8634058125027780444298),(685,27506309415048039130251290),(686,968376734960574611),(690,240186967199489090454523478041),(694,7600761199081552486428),(695,2535600817311215543840439949131810),(696,8744810635517526139046),(699,74962293209726508034556072),(701,6863022061967673385095),(702,138553297944732),(703,12987016787981636993041),(709,2535581007247682056356713288040480),(711,788217355763310608),(712,23757406307),(714,15705358563),(715,16242229475),(716,16242262243),(717,7195099482442733838508),(718,29922832695026112912244742),(720,1026919683100868776),(728,10323037393357976471835523947198791179476658569250),(743,9150670557827942441133),(746,133601266712606),(748,13282196222757367775272),(749,13282196226605859799080),(751,9298244509318174679241),(757,1117024664621465800),(758,1080992019110232232),(759,1117020816129196200),(760,1117024664621220008),(763,1022415533449257131),(769,1085496718383513803),(771,130305752514731),(780,1067481767030907018),(785,4198949065107823898001154597191706),(787,5111783787408652626005323712725159),(790,1135039063399416012),(791,1135037413930401964),(792,1080992019110232231),(810,134704335896755),(814,1589830049271136298),(820,1675405039931916340),(827,32342344752912628822712334),(828,36574175471427282584936465),(829,1135041812513849524),(830,1135043461982617780),(832,579425459663668866681252995131),(835,69823804974949734867583110),(839,475395574663711342685961060374),(840,959381633421082768),(844,1121530461661241528),(858,9298280541963685331113),(866,14351864145614343323654),(867,69521130766660912129622150),(868,14499438098204019736582),(869,14647012050793696149510),(870,14315123789751604543522),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,37783396497491139636985912),(875,3481969),(876,1932097572630560800),(878,828762948898119827),(879,14647165183078376472610),(882,6789226075725338370219),(883,12987016787981905813536),(884,3547409),(885,41875489377727280878146851553835180064),(887,3547417),(889,477901983772133113061960728634),(890,3350811),(891,3547421),(892,3121439),(893,3547423),(894,14757683521233254465566),(895,129661131472797063147208712),(896,22107776994622749201838622419749009548955734982674),(897,11031603344631304355874),(898,1860035030454681622),(899,3285319),(901,163425616307353245215308726278),(902,3350827),(903,3547439),(904,968374535870169230),(906,3547447),(907,13872496542762679066649),(909,36272091504896278249619508),(910,711649014735487006),(911,1035908187906162790),(912,3547457),(913,133050705985670),(914,32040224014504962738946114),(915,1080944184179867760),(916,702641815480746012),(917,15052993570294320398402),(918,1116972981198831736),(919,1053922586415644778),(920,136355079839911),(921,856718285106733703785523937344),(922,824246153117778006),(925,3481935),(926,3514703),(927,1053944579802652841),(928,1711502556964683868),(930,3449175),(932,3514711),(934,3383643),(935,3416411),(936,824250002012627091),(938,3514715),(940,100949254004974105169363023),(945,29319845722928921377816598),(946,1139516821147680944),(948,5111781311226121239412233716990152),(949,1139516820946157725),(951,16979836958),(952,869298094457921712),(953,7933045822529712865423),(954,3481959),(957,297137346941367964621597106216),(958,3121521),(960,32342381650910976496230442),(963,3914958192758344039183420096749598),(967,1117010367009726510),(968,564558995521747856673916444826),(970,76473450290565818115932190),(972,968376186144219182),(974,309521584107542001946609549368),(975,2028448957264014187361744988487686),(976,13872496541112807530521),(979,70730204160225930347012234),(980,12765628834750780792858),(982,3416445),(983,41375933485565625810315165334358966301),(987,36557583368326274537996544821730697246),(988,8006855317920656318642),(992,9298244509318241714380),(994,68915892994512863035252908),(997,1135037413930377388),(1011,684627416971264024),(1013,7121276478999942758446),(1016,106115020226720),(1030,1860030631871332366),(1036,62569069330520607659778214),(1049,869289846577012881),(1050,29319808829438021958082586),(1051,842274297670262931),(1055,8929061902373466046630),(1069,783706608773414958),(1071,1058466322915647630),(1073,12483739806),(1075,864771402066083904),(1076,1490975),(1078,927821796849270862),(1080,963869287847886934),(1081,981864992377716826),(1083,80273610948704),(1084,842269899086880907),(1085,3383639),(1087,869295895300276381),(1089,810743601982406702),(1091,8412526042313250930856),(1093,604188189753537212344767242382),(1095,564558995337230871942604849302),(1096,1135006073687965820),(1097,72844901899249360240484494),(1107,9298194954321929101383),(1115,255044967790932805512935505942),(1117,1044952773643403353),(1124,569517405434962017293123534982),(1127,930989247039521934250655547438),(1146,842264950210781318),(1159,136904567341208),(1162,963850593868234838),(1166,1121502422369714342),(1167,1094475876803010707),(1169,9187573029531962040467),(1174,65289927187904619036795034),(1178,6899834472126385078406),(1182,9150422813659485626426),(1221,9335169526511208620205),(1225,74962293182682366792278184),(1241,12322934001327489499206),(1242,196819561537603),(1243,1121523865061171383),(1244,113813011112078),(1245,3383655),(1246,240188175866838093827227697166),(1247,1117019159009239136),(1248,623994928445985477490598428826),(1249,1117024659184681049),(1251,3449209),(1252,36574175475925936020848688),(1253,36574286196931021798768688),(1254,1117012018828288152),(1256,616559428679646034277436751902),(1257,1697910392007360544),(1258,36573843403003012200005657),(1259,36574286124865180886564896),(1260,13872496542763753201752),(1261,52896666536813259746492494),(1262,36573843430029008950460454),(1263,8855473062466563088465),(1264,5829819707767476854814),(1265,127558852591715),(1266,68916778559838786648817806),(1267,309519165923762284772831928334),(1268,101167352135703),(1269,12987016787981636935697),(1270,12885770304),(1271,810742502202261534),(1272,12483739713),(1273,1080977166776803345),(1274,73148055835466941607329927),(1275,871575682010008341325995057232),(1276,828762948696940713),(1277,1085481323408703627),(1278,1135043461982617785),(1279,132506722082992),(1280,118211527385238),(1281,309521583996834513706558095408),(1282,16241639483),(1283,837771247731761298),(1284,1121528814205984944),(1285,1044962122311065775),(1286,10603675678),(1287,3121505),(1288,5030515482782581330554167474438174),(1289,1085463728873414798),(1290,932341340871843994),(1292,76168193357941247314985006),(1293,968374537145409671),(1295,614091105678746976315996758189),(1296,3514721),(1297,1085473625417785504),(1298,2892123),(1299,1040449725516931207),(1300,1134987379708313724),(1301,837749804301860922),(1302,9298010295745849467036),(1303,76169447916704787734986908),(1304,869295345208991904),(1306,34156139337730741036646417),(1307,837769598330044584),(1308,5866722219609308266574),(1309,716150962276384814),(1310,12886196283),(1311,819735405792378934),(1313,792729753295634571),(1314,1040432131183337622),(1315,8892380097151891718286),(1316,2892119),(1317,9187573042176412975271),(1318,106114684551229),(1319,6752314571529672384654),(1320,70428415436174596618125454),(1321,9298028306845622304814),(1323,932341891634380959),(1324,14315123807345938333762),(1325,16241918011),(1326,788217906391629963),(1327,61058059665979308698615872),(1328,16980115515),(1329,842261101920067731),(1330,1139547611231617208),(1331,12550537232),(1332,1089990971021205705),(1333,842260551895662682),(1334,788217356300238987),(1335,842269348257251467),(1336,14430003350),(1337,34156139369260888915304480),(1338,8080547694432385982598),(1339,136353804386393),(1340,186346302526411462214923687012726284306531371040522382),(1341,12886392928),(1342,932341340804694166),(1343,1085473625686343855),(1344,6752183951195412414550),(1345,3383631),(1346,2892111),(1347,29319698108434585984573454),(1348,9298028305192797995054),(1349,31435871735624143372337174),(1350,1085473625686253728),(1351,1044962120432017583),(1352,1035945575462789254),(1353,1040432130981970062),(1354,12483674270),(1355,106115221553213),(1356,12885426234),(1357,12886327454),(1358,15503745190),(1359,15772155968),(1360,13208413754460270542886),(1361,5030631862443535406965795980623902),(1362,7932924192900087103622),(1364,8929264565456209174663),(1365,932347939015483531),(1366,134702658117778),(1367,869295345141883022),(1368,16711983288),(1369,32342344752912630836076561),(1370,842274297670213779),(1371,4442325603369693312592603763376214),(1372,8855414550312466382990),(1373,72846340898429289400500397),(1374,1135039063399211180),(1375,131955691233424),(1376,3383659),(1377,2535581007851665260734022372622370),(1378,1040445877024710791),(1379,1116994424628682904),(1380,6494024117452704669832),(1381,529893651627502740749302292626),(1382,132506721845357),(1383,133051108237399),(1384,9298010295746184970396),(1385,1544801199621603384),(1386,2028404384168011861222355525255174),(1387,6862832853051513225232),(1388,87421510336535),(1389,4442377575692263425419231074058269),(1390,936862532081139847),(1391,6457072073163877761054),(1392,8486466158039661658246),(1393,69521315265629591570571398),(1394,1053944579265749130),(1395,41875347299334766884662372359449338012),(1396,5111763965556690314089785361506460),(1397,76171218835662161023672476),(1398,8892357580805304344770),(1399,932333094467453063),(1400,1589837195895308344),(1401,299612925157454736733382311968),(1402,111225640025575111036108817),(1403,7121240445803803050014),(1404,3481963),(1405,103915594293390),(1406,96218677321870),(1407,869298094457880745),(1408,1085497268072218825),(1409,2454451367624149555046293497446417),(1410,100949106403997718168330257),(1411,932332543839166510),(1412,1693481565412073560),(1413,14020088508102268911676),(1414,932336942758183047),(1415,13577366650333239574576),(1416,3449191),(1417,69519986937908557633470598),(1418,1040449725315760270),(1419,114363102093451),(1421,936862535503962271),(1422,837768498281513018),(1423,932356184748441735),(1424,1085463729074946190),(1425,73146875063697291298881671),(1427,9150449853405299318936),(1428,5111783787408652626005325860470984),(1429,12885917760),(1430,13872496542762007986201),(1431,579413066993516285054074077322),(1435,1058442130840731787),(1436,932356186829086879),(1438,3122240455364105195389349438561857214248787978),(1439,869295895300432032),(1440,9298280542513307254996),(1441,720663361889640587),(1442,1094477526070509718),(1443,8043744272225300602907),(1444,977398780709625990),(1445,3023201),(1447,828762948898046099),(1448,693282995252667918627511648273),(1449,2028466291749516060052333485178886),(1450,127007620407462),(1452,1508759207657799760),(1453,34155733486843123370377230),(1454,13356005721448725102666),(1455,869298094524833945),(1456,12322888955985366491143),(1458,299615645461932312132019552281),(1460,29319845736440270149648410),(1461,716156463458951310),(1463,5866758253904959512715),(1464,29319698112943136233275424),(1465,13577312604388730871887),(1466,12987052816778924392473),(1467,1035925232752582790),(1468,864790096045736000),(1469,9187577559523492823249),(1470,13872496536165005320217),(1471,34156139369260889183813712),(1472,106114684551225),(1473,8486331036855090659496),(1477,981904030141407378),(1478,824256049930616982),(1479,29319845722928921511723030),(1480,950360688727310483),(1481,1044962122311065769),(1482,1121523315976364201),(1483,37783212016548400826384464),(1485,1121502422369616022),(1486,74961333870937287085834423),(1487,36574286156395326617550880),(1488,337599989490859273826873552690632532172848),(1489,240188175867049786649616834577),(1491,4746593934772442331368932124131342),(1495,1121530462130938039),(1496,27808651554922487624187926),(1501,69521130771167260804972683),(1502,34156139369251542462447686),(1504,6752292044734167334958),(1505,8486322025257252274310),(1506,7158129430352400441490),(1507,6420115509326666539037),(1508,720663361621205127),(1511,1020120928945452853645913292880),(1512,72542670448848202592682128),(1514,1085473625619144864),(1515,13577366650333239771216),(1516,8633913992245169733770),(1517,12765709898993713274909),(1518,70729023428980979902234762),(1520,972895731106177177),(1522,11677958190),(1523,104580053358429769665429575),(1524,8929206035155875692742),(1525,1085473625686147217),(1526,1134992874514653275),(1527,72844938756707061037490322),(1528,132506990485680),(1530,1085495067505336465),(1531,1085463728604979342),(1532,14698266670),(1534,11677810734),(1535,68915893012521213693763723),(1536,1860043827621675046),(1537,1715924790516842528),(1538,37783211944479808718872593),(1539,534854176828931903333271257224),(1540,127008761258150),(1541,824254950485901447),(1542,828762947153215635),(1543,127558852821063),(1544,1085495067505197165),(1545,12550783022),(1547,1094477526137757862),(1548,1121502422705299632),(1549,1589839395187032124),(1550,37782916796570231252451357),(1551,8929061901822569136274),(1553,9187505488733838868674),(1554,1085496716772638891),(1555,1121502421899804825),(1556,76171514204260216671240372),(1557,1139547610493149365),(1559,2028384577127457100133599765872650),(1560,842273746773524627),(1561,1121529912375042229),(1562,7969961822627082592394),(1564,29319845736440269612777498),(1566,309519165923820841466545766479),(1568,1896081971361939544),(1569,869297544769175725),(1570,73450729886136926427529384),(1571,936862535235526815),(1572,32040224014487368405155874),(1573,70730204160228680669446282),(1574,1080992019110232241),(1577,9187564044322335940742),(1578,12987016787981905403921),(1580,936862535503929483),(1582,8523364151436311453843),(1583,9334921799940642766894),(1584,73450656207258018903507091),(1585,1121502422705299616),(1586,1094493471136735379),(1587,8892199937224012578862),(1588,8634058129426230091926),(1589,1067459226371465376),(1590,869298093987979421),(1591,1135040712935071945),(1592,1540340479873966102),(1593,824256600088977543),(1594,12987052816778589241376),(1595,1089990971155439762),(1597,1040449725315375251),(1598,693273019548548698589418889223),(1599,1589832797848731696),(1600,34155991763778151360233489),(1601,11677417518),(1602,824246703410593939),(1603,76471679362595747410477102),(1604,1139547609419415733),(1605,837755298839748666),(1606,1121528813870399686),(1607,1121523865061171369),(1608,29319698108436787558088721),(1609,29319845736440270149992480),(1610,824246703410585742),(1611,38884097446799227845398842472791490592),(1612,1589814654229102606),(1613,37782916796574629366071325),(1614,1135041812513890484),(1615,76171514204269013099806900),(1617,1121523863249158325),(1618,37783211944479808718897181),(1619,36574175471422335722389542),(1620,299615645461891774238419107865),(1621,8117414157133615882380),(1622,1049465169229701254),(1624,869295894964723857),(1626,7121294495598012334134),(1628,12550848566),(1630,13245271208861257801798),(1632,96218677100583),(1635,873796744135172234),(1639,941365585442832528),(1642,873796744135131270),(1645,579425458483194356600140841094),(1649,8633913992245169840270),(1651,532376786146502467953674535046),(1652,716157561896435770),(1653,8486470663288824971398),(1654,1040432681274695830),(1656,7158124910807975280774),(1658,8043748777478558138458),(1660,309517352166097981353805094926),(1664,1040455773166624934),(1665,1089984919948640399),(1666,599232499111764944048062873743),(1667,15369437304),(1668,1062978720112394410),(1669,1085473625619234989),(1670,128107534688406),(1672,8486470663288824971407),(1673,127008760782983),(1676,963870386017198219),(1678,7158165463547197513866),(1679,4787213223945863495938016134922379),(1680,1035947225669755014),(1681,842269348727054478),(1682,7342646410684390293639),(1683,12322888959833724805134),(1684,299615645646426783814875996192),(1687,12987070831177165439005),(1690,29319808793404826892607514),(1691,1089970077414260882),(1692,8412584591307564245127),(1693,564559297937638673671957897362),(1695,70729134154481968390389898),(1697,6862999537922155364410),(1704,7084337941660231131200),(1705,15772106810),(1706,12483117114),(1709,279806791223253364956681854990),(1711,12550848670),(1712,9298244509318241452204),(1713,824250001677009043),(1714,72844938756707060769087634),(1717,6862977020473640075402),(1720,8486434611399444652175),(1721,69520872336584250657857686),(1729,9150566928848098377817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1689675 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19242cc84970b89 0xcac131828b05de 0x197a138c2270552 0x1334330885309be) (w 0x21544258aed108e 0x1bac42342dd8032 0x6f416e864b06cb 0x16542b883d50636)) (q (w 0x15dc4c58625052a 0x63404e871d04e2 0xd0c19680271086 0xee442587c51126) (w 0x63c1b180fb152a 0x13d461a418d808e 0x15c424b8aed0a4a 0x15dc23c86250c96))) (q (q (w 0x27438e8a7104e2 0xd945fa42dd9096 0x3ec0c783b90176 0x108c2914365837a) (w 0x192c50084c887d7 0x18ac1ea836508f2 0x15dc4c58625052a 0x1f14449818d05ba)) (q (w 0x3ec54a83431096 0xd8c1dc8047031e 0xd0c0c682dd03ea 0xee442587c51126) (w 0x63c1b180fb152a 0x1624423418d808e 0xb7632c8d1283eb 0xaa4195828b0b9e)))) (q (q (q (w 0x63400582251646 0xee442587c51126 0x11c0c780fb152a 0x28840fa418d86c6) (w 0x6f42e3868b0f4a 0xa1c14583d50c8a 0x1f140c6831f0552 0x9c0238029065a)) (q (w 0xd8c54a884b031e 0x63607d83b910aa 0xa5414385410b9d 0x89c10d857683eb) (w 0x29c00c881886cb 0x133606882ad0e3a 0x13342a0c02b0651 0x19241b282ad0176))) (q (q (w 0x18142b844cd9096 0x6341eb84cd0552 0x11c0c780fb152a 0x17ba360c3630772) (w 0x307442346db8f96 0x212c443879510ae 0x20242668611037a 0x7d4360821b0f0e)) (q (w 0x11c1b18a9507a2 0xf5c1dc80fb004e 0x28120c6c18f031a 0x122c42344cd81f6) (w 0xa543c388571012 0x19242f4876f0c22 0x3ec54a83b90c96 0xf5c0de83d106c6))))) (q (q (q (q (w 0x63c023818d068e 0x102456f871c8d83 0x16d4193884305de 0x864112813f0a86) (w 0x2ebc05d82a903da 0x213409d8893050e 0x17a42ee80b713de 0x16243ad89bb0b8e)) (q (w 0xf4436084cd108e 0xee407d8363152a 0xf5c0de80270052 0x63c023818d068e) (w 0x19ac35c88568277 0x191434a86110cc2 0x197c35385168d83 0xc9410c85b30b1a))) (q (q (w 0xc3c1808c33111e 0x177409d884d0422 0x1eb436085c70bd2 0x16243ad875d1376) (w 0x6f41bd84cd108e 0x6341a383d707a2 0x63c07d8a951096 0xa41dc8363004e)) (q (w 0x89c3184027808e 0xc0434a8699064a 0x35c38e40fb861e 0x34419483250a82) (w 0x1ebc422413b855a 0x215c35286a7109e 0x13dc05b866b1012 0xf4409d82270436)))) (q (q (q (w 0xd8c54a8a3d068e 0x63602380270772 0x26450c8c0510ed 0x9457d858f013e) (w 0x6241d483a51246 0x11c01483b706c6 0x19841bd818d004e 0x1ca20c7c30f0cd6)) (q (w 0xea457d809f0132 0x248c1eb81df004a 0x13bc39243a5868e 0x1ae435d86130c36) (w 0x16d42db85cb121a 0x1eb43a28b110a1a 0x102424887370e72 0x12cc03a890311f2))) (q (q (w 0x1f2448f8219044e 0x24c6a882a911ee 0x2bec143807f014a 0x241c1ae88ff0746) (w 0xc3c0c783a511e6 0xedc1b186610cd6 0x9c02383ad0052 0x5a0c7c37b031a)) (q (w 0x354414383410696 0xab415480d11a3a 0xe964808227153a 0x1d6435e846f0b61) (w 0x1d7454187ad1366 0x12bc2b385810eb6 0x1a9c47d44cd8812 0x23cc4328029099a)))))) (q (q (q (q (q (w 0x1682266c3ad11fe 0x354410d830115f6 0x48c48f8329064e 0xeb4480804700ea) (w 0x3212277c36306ba 0xd0427b45b182ca 0x2941568afb0746 0x23e447e84cd11ee)) (q (w 0x240c34e890d09de 0xd8c483835d074a 0x6340238027075a 0x13da1d2c18f06f6) (w 0x8ec15644cd844e 0x1a74012423b899a 0xe941a383d70476 0x11c01383b7031e))) (q (q (w 0x9845bc418f831a 0x89426688670cde 0x354415682ab0436 0x5940dd43a5923e) (w 0x184c1d6848b102a 0xeb448688fd037a 0x98448288670372 0x2de448382ab04c6)) (q (w 0x894335834b0682 0xd8c1ae83a5063e 0x9c0c6818f1832 0x23f2277c047075a) (w 0x1244541875b13d6 0x23dc3e484090966 0x13bc03f80a50126 0x241c01482271206)))) (q (q (q (w 0x1d447c80cf0fde 0x30641b1835d074a 0x11c013818d031e 0xbbc19544ef875a) (w 0x354435cc1190d33 0x163432f46c1855a 0x14342db86e189a2 0x124439c87451622)) (q (w 0x23dc3e484090966 0xa403f80a50126 0x1bae1b1835d075a 0x9842ca888b10cd) (w 0x13bc37582ab04c6 0x23e45bc831b063e 0xe9403a83410696 0x89410c8027120e))) (q (q (w 0x63436082271206 0x63c60c836306ba 0x81a0c6c3ad008e 0xb9c1778b7904c2) (w 0x1024077418f8756 0x6f402f81b6874b 0x3f408c824b10ce 0x23e451e80470052)) (q (w 0x153c54844ef875a 0x18c57046eb8f4e 0x1c960c68a5a8e33 0x13345578afb074d) (w 0xee41b18a950276 0xd1c6838c19004e 0x1dbe33f80470e4a 0x2abc57d83a70475))))) (q (q (q (q (w 0xf5c33f8d071832 0x90c34a43a7868e 0x317c1cc86bf107e 0xd8c3b783a7004a) (w 0x30640c68027076e 0xe9e3928047068e 0x317c35f822309ed 0x2a540d780250652)) (q (w 0x11c1a383b706c6 0xc3c35f8c9c8edf 0x6b40d7823b027a 0xd1c1eb8c1903ca) (w 0x189c1ce89ee827b 0x1334113821b061e 0xe9c3b7813d0276 0xd1c60c8d0707ae))) (q (q (w 0x9c1dc818d0e4a 0x22ba09dc0470cfe 0x85c0fc413d876e 0x8ee2668328831b) (w 0x47c68e857b083d 0x5dc433800f044a 0x28f402383ad02f6 0x2a921d3c36306ba)) (q (w 0x36c1128bc500be 0x1d453883270652 0x17c1d581fc8af7 0x354415682ab044a) (w 0x183423446bf81b6 0xaac23a80610e4b 0x23dc0528c471672 0x26ec2da84010812)))) (q (q (q (w 0x240c2e4868b0f36 0xc9c10c8535065a 0x242c01483a70656 0x241c2bd88f90d7e) (w 0xd8c1ae813b004e 0xe9e1d68047147a 0x219c29ac05f1789 0xe9c08f81190756)) (q (w 0xd8c1ae8a3d008e 0x102452f43a7875a 0x240c2e48a8b0802 0xaac10c822700c6) (w 0x23e46a88867055a 0x3f408f81230232 0xd7451e80470052 0xeb4483890b06c6))) (q (q (w 0x6ec35fc13b004e 0x24223b7ca3d074e 0xeb451e80470d82 0x23f2360c36306ba) (w 0x232447c840901de 0x12cc02380291206 0xd8c1ae8a7d11ee 0x28f40da81bd075a)) (q (w 0x3bc11386c081df 0x24c04f80990f92 0xd741d386bf0ede 0xeb41b18a3d120e) (w 0x1662077c027008e 0x30242f843a78c16 0x17dc3e245f18b82 0xcac1a185f10b4a))))))) (q (q (q (q (q (q (w 0x3bc09d80270652 0x2a3a2fbc2a9008e 0x1a2c28885c70802 0x17ec3bf89c70e8a) (w 0x213c34e88570c26 0x17c4131858d0b32 0x214442a89ef1086 0x4741968343067a)) (q (w 0x33540fd83250232 0x9442fb80fd0056 0x2a7415682a901a2 0x9c02380290772) (w 0xc922fbc0ef0276 0x98c3e28329198e 0xab41f385a50b2a 0x16821f3c0d10552))) (q (q (w 0xfc1e7824f050e 0x24c08881af0bd6 0x335438e818307da 0xc9401580d705ce) (w 0x34415482ad0652 0x27bc04f8182807f 0x60e19e83430f8a 0x2a0c247844d0ba9)) (q (w 0x1724259868b0f36 0x2154426884f1082 0x27c05187bf10a2 0x9c01483b90122) (w 0x1e6a127c07f0276 0x1a2c25984090666 0x163c2e4886d122a 0x1c9c38f83e300ea)))) (q (q (q (w 0x93c0fd872d0e3a 0xa41dc818304c6 0x3bc09d8027008e 0x1eda0c1c32d00fe) (w 0x215c33e879d0a06 0xa2434e8661109e 0x213432f8263050e 0x334428885513de)) (q (w 0xcac08c80d501b2 0xd0c19e818305de 0x9c1dc803f065a 0x34415482ad0276) (w 0x11c07785f707ce 0x366204894e807f 0x1f4c51d84b30922 0xedc1ea81bd069a))) (q (q (w 0x1d4077807f0052 0x1e6c3d28a831442 0xcb401485c90d16 0x27ac4be41839332) (w 0x10242488a830eb6 0x266c4ae87df0966 0xa40c188051292 0x1d4067807f0276)) (q (w 0x25e40de8a868307 0x25644cb840907aa 0x1d40c187db128a 0xa1c5028093014a) (w 0x17dc07780270052 0xfc15482ad00fe 0x1f5433c89728307 0x26244c089910126))))) (q (q (q (q (w 0x60c3e289ef0ff6 0xcb40678343067a 0x4ec01380470772 0x60e15685f701de) (w 0xc0438e81af079d 0xc9441f802b01ae 0xd8c01f81830652 0xab407780470772)) (q (w 0xe944ac403f81a2 0x11c01481ab0246 0x14420c1c4b1037a 0x93e20485c915a6) (w 0x211a1a6c4af116d 0x98c14c43a5895e 0x184c05b806f109e 0xd4c0e688571012))) (q (q (w 0x211c4f585890f7e 0xa41d286370c22 0x28843d186d7075a 0x4ec42a85c90f4a) (w 0x89c426802710a2 0xcf44f780cf0fca 0x11c01f821b01de 0x98c42743e78772)) (q (w 0x25c42b82ab0c26 0x27ac2c487bf06a6 0x9c42883ad0052 0x1b5c31b88470772) (w 0x1f943d28a210f46 0x3bc19e89ef019e 0x1a2c1f388410436 0x213401388510b92)))) (q (q (q (w 0xa4023803f044e 0xd4e1dc813b10aa 0x25c15582890185 0x129442389eb0f7e) (w 0x27bc1f3884106a6 0x3bc067833d0fca 0x1a2c3d28a210436 0x4ec42a85c90052)) (q (w 0x89c426802710a2 0xf5c1dc8047007e 0xd4e0778b8101de 0x271c4ec82fb1891) (w 0x1b7400b42fb8ebe 0x26742e489b087cf 0x4646068c848a07 0x17ae1eb80ee8bab))) (q (q (w 0x1c7c39686790fcd 0x6e402c858f0e4e 0x16443b45f7836a 0x17de2fb81b50372) (w 0x253c49d80c5179d 0x25e44df897512fa 0x1d46b982190052 0x4ec077821b044e)) (q (w 0xfc2f5831f004e 0x2fb2062c353008e 0x21c44a6839d0736 0xe741cd882e8cfb) (w 0x24e444381cd0ace 0x19f4204893f0fe6 0x28842da85810b12 0x1a2c5e787a51376)))))) (q (q (q (q (q (w 0x256233ec3d50b92 0x252235fc9451a4e 0x1afc33e8a111a4e 0x86401483b906c6) (w 0x6d40bb80c51ae6 0x33c19e80750bee 0x86c1128227065a 0x1fc013813b01de)) (q (w 0x11c2f5831f0372 0x2642360c03f06a6 0xe743e289890cfa 0x2a0c3ad858105e6) (w 0x35cc10c80290d82 0x6d40b28177018a 0x33c19e80750bee 0x86c1128227065a))) (q (q (w 0x17ac18f80270276 0xf5401f8353008e 0x1a94380439d81de 0x1f5c0e685691566) (w 0x25044b288250d02 0xa41ce87fd12aa 0x3140638d730432 0x6d40b2817702aa)) (q (w 0xcb406780750bee 0x4ec10d8225044e 0xc7c0dc8093004e 0xd4c023803f0bd6) (w 0x2524257897c818b 0xa4c1ea439d9352 0x1f6c149c0930186 0x251400b89790962)))) (q (q (q (w 0x24ea2f5c4a51312 0xa4c00b40d981b2 0x12bc25e893f0f9a 0x17ac2e489dd01b2) (w 0x89410c80290bee 0x1d419e832d094a 0x89c10d8d73073a 0x11c01f83d7063e)) (q (w 0x4ec0778353018a 0x12bc4ba40d9804e 0x17dc06c85eb1282 0xcf418f8d73019e) (w 0xd4c06283d7065a 0x86c077813b004e 0x11c01f8227044a 0xcb448f897a818b))) (q (q (w 0x18c4ee81f901b3 0x311c58d82ab0802 0x12cc49d8a3b07c6 0x25f44df89750fa6) (w 0x86409d8029076e 0x11c01f8227044a 0x129406280ef03ca 0x5dc2b487d08527)) (q (w 0x4645108a7d0b0a 0x18c2da81f90eee 0x311c58d82ab0802 0x1ef42e480a507c6) (w 0x12bc25e87df0f9a 0x9c014829313be 0x89c11282190276 0x77c0de8047007e))))) (q (q (q (q (w 0x129406280ef03ca 0x269c3e2891e8527 0x5dc548854f04c6 0x1c9c08c8a7d0af6) (w 0x311c58d82ab00c6 0x25e43ed89f3014a 0x9c25282931312 0x11c01f8227044a)) (q (w 0xa4e06280ef03ca 0x34d431184430d8d 0x15ec0bb89690ad2 0x4640528a7d02aa) (w 0x2564204801e86a7 0x34d426884430982 0x2acc0af88350ad2 0x221411282190052))) (q (q (w 0x11c11389971252 0x232403f86be803f 0x7c4b481770376 0x4641a984cb128a) (w 0x265c1128011018e 0x20a4023803f044e 0x2a0c0f287db03be 0x3bc4bc85890eb6)) (q (w 0x3140de8029004e 0x60c0dd43538526 0x13044ac439d94ea 0x7c268844309ae) (w 0x25a40af88351a6a 0xa42658945073a 0x89c4cb81bd044a 0x7e3ed8979008e)))) (q (q (q (w 0x128c4dc87111521 0xaac1cec06300be 0x1c9c00a8099003e 0x894013882906a6) (w 0x77c023803f044e 0xa4c06280ef03ca 0x2a44306854e86a7 0x6ec2bd8ae102ee)) (q (w 0xaac1ce81f90232 0x89411380a507c6 0x1e9a260c047007e 0x5dc57084c10c1a) (w 0x7e408c81bb0af6 0x2941f182ab073a 0x11c01f8227044a 0x46400888c88983))) (q (q (w 0x102406c89dc8bd7 0x26fc4ba893b129e 0x366023802912fa 0x1d6c4dd8aa11331) (w 0x10244a345f78b12 0xa42fb867d9332 0x17ac06c89ad0bef 0x89c1a984c1044a)) (q (w 0x4ec01f8219008e 0x1afe14980c5037a 0x172c11686a712d9 0x10245b0850d0b6a) (w 0x263c4cd89490fbe 0x20d2360c029111a 0x1a9c4b2815f045a 0x21f44a087d70162)))))))) (q (q (q (q (q (q (q (w 0x1a2c2cf85c90ba6 0x1afc48f832d0d82 0x1d3443d8a8303ca 0x1d7c4e3875b1376) (w 0x8942f580d90b12 0x89c07783530982 0x4ec01f8219008e 0xa4c06281bd0052)) (q (w 0xcb448f895a8163 0x1fd44aa895d16ca 0x4ec2f580d90162 0xfc11382250432) (w 0x3bc0f181bd008e 0x13041a98293018a 0x13b453a87108163 0x148c46484f50132))) (q (q (w 0x8940918a7119d6 0x10044ad80d9844e 0x16243ad89bb1542 0x8b602382190052) (w 0x108c53a83f509d9 0x48c67580d90e22 0x21dc4a780150132 0x1c4235fc227044a)) (q (w 0x2642bdc1230af6 0x89c112871f12aa 0x25b2363c047007e 0x2adc380c4d1032e) (w 0x2640918ceb0e22 0x8b4396895d0fbe 0x89409d86bf0d8e 0x6f4023803f044e)))) (q (q (q (w 0x31407781e503be 0x2c426083530526 0x89c10c85f6845b 0x26b44bd85f7808e) (w 0xfc0de813b045a 0x31426083530526 0x1a142788a58845b 0x1e6c36286ff0a1a)) (q (w 0x404083812f0e92 0x27743bb89bb197a 0x10240228aa11516 0x25d43fc893b10ee) (w 0x26fc43a891912e2 0x15bc34e894a8203 0x1a2c2038409046a 0x26d40f8863d0c6e))) (q (q (w 0x4be2e48aa113b2 0xe04602856f0915 0x2484014869d133a 0x100c21741f190fa) (w 0x1f5c3d081f10ba6 0x271c09787fd1282 0x1d843af89bb0dae 0xa408085890eb6)) (q (w 0xd4c14981bd0432 0x79409d822d0162 0x89c07780c503c6 0x11c01f82250982) (w 0x1d344dd86c08203 0x16243ad8a8310f6 0x4ec014810112fa 0x11c01f82270432))))) (q (q (q (q (w 0x31407781e5037a 0x8b426083530526 0x33ac27087008203 0x11c4ae87df0246) (w 0x7c60c08012825f 0x10be04c857b008d 0x164405685f5091d 0x1b4c2ce876d02b2)) (q (w 0x16cc31e840504fe 0x26ec36b8b611542 0xcec19b86f71506 0x2d943b3875b0ec2) (w 0x24dc3e7858914e6 0x21bc48989510fea 0xa4022842f129e 0x172414981e30432))) (q (q (w 0x794260822d025e 0x3140de80ef03be 0x11c01f8225044e 0x2c408086c70276) (w 0x1cd446440ad86a6 0x2c408080ad122a 0x11c01f8227044a 0xb9c0f840ad8982)) (q (w 0x17ac06c882f154a 0x20742b78123064e 0x2a842008409080a 0xcb419d875b1376) (w 0x2d942c48b9f14e6 0x209440d88210b92 0x20b440b880b0fc6 0xd4c26080ad1046)))) (q (q (q (w 0xa40ef81e30526 0x86c10c80ef0276 0x11c01f8227044a 0x27ba056c0c5037a) (w 0x2c60c083d10732 0x8d4196856f10ae 0x2a8431e868b080a 0x1d7c4dd86d7138e)) (q (w 0x2e7c539875b0ec2 0x86c10c80290b12 0x1724418883d037a 0x89c426813b10aa) (w 0x3141d28047007e 0x3bc056802710a2 0x2b442088470772 0x25c25040d98772))) (q (q (w 0x15fc080c4a50f7e 0x1e942008a210b12 0xa41dc868b13ba 0x402097c5c9037a) (w 0x2a842c4857f0802 0x1e6c3d289bb1442 0x3002080c0290772 0x184c30e875b05f6)) (q (w 0xa42b9848b0b0a 0x278431e41598b92 0x1d843f286d703d6 0x5642c287a1046a) (w 0x6f401481010ae6 0x17241dc88491062 0x184c17d4101825e 0x16cc31e8637056e)))))) (q (q (q (q (q (w 0x1d6c3b089bb0dae 0x1f9425e89eb0676 0x20240f481e70f7e 0x212441880290202) (w 0x215c42385c90772 0x864077832d0162 0x4ec42a80c50436 0x214401f8227109a)) (q (w 0xee40568047004e 0x4bc42340b181b2 0x215442680d90162 0x89c06280ad10a2) (w 0x11c1dc803f0432 0x6d201fc13b004e 0x1e8411440ad8222 0x1d7c56089c70bf6))) (q (q (w 0x9407740b18eb6 0xfc1db86b3004e 0x4e40578194804f 0x31634e813c815f) (w 0xfc01388b3007e 0x2043674027876e 0xedc5878bfc807f 0x2f9206cc0270562)) (q (w 0x20c05940ef876e 0x1b5c06c80ee8203 0x36601485810ec2 0xf4a077c1df0ed5) (w 0xb3c62f812f8fd6 0x4ee01281e505a6 0x4f631984bd0f86 0x75412584010b85)))) (q (q (q (w 0x1e64088889f0fd2 0xb6411e832901fa 0x4f431980290fd6 0xd8c54a83ad112e) (w 0xedc3e18047004e 0x33c28380f682b3 0x77c07781a51956 0x1a844508569101e)) (q (w 0xa4401285630d86 0x564108828d051e 0x11c09e80d90276 0x225c1b18a95004e) (w 0x18cc2e383b7075a 0x56611e814c81b3 0x3661db80d91145 0x1a9437782751155))) (q (q (w 0x161464d88af0ece 0x73c02287e90d06 0x2f040888573180a 0xc9c40788b101fa) (w 0xc3c18083970d2a 0x321c1e98a8906f6 0x21641b18a950052 0x1f0c2e38899114a)) (q (w 0x220c02387eb05ae 0x36445682d105aa 0x228c01383ad112e 0xb9c45741f1876e) (w 0x301433083110453 0xb5c3e180290702 0xb5444180470fd6 0x228c06c88ad05a2))))) (q (q (q (q (w 0x77c40780270796 0xeb444b8363152a 0x1a0c09a422d876e 0xc9c37788b101fa) (w 0x38c18187670d2a 0x301411685850cc2 0x31454483810ae6 0x77c0f1880f0fd2)) (q (w 0x2a5401481f1037a 0xb5c3e185c706c6 0xb5444180470fd6 0x225c06c88ad05a2) (w 0xedc4518027075a 0x7c60ef887e81b3 0x15cc2b4804d1511 0xa40e78585009b))) (q (q (w 0x225c16b87c30c66 0x8b61db8027075a 0xac4023813d0c79 0x225c1b18a95004e) (w 0x8d606c83b7075a 0xedc11a822d1159 0x233a116c7890eb6 0xeb444b80470052)) (q (w 0x8b44514275876e 0x2f1a116c3b7101e 0x1e4c51085890276 0xa4456813d046a) (w 0xd8c54a8027008e 0x4ee1db83ad112e 0x225c01388a318ce 0x4f61db880f075a)))) (q (q (q (w 0x128a026c6330099 0xd6c19285bd160e 0x1b7435282e70cbe 0xa45b484d1027a) (w 0x110c16b87c3039e 0x8b43a6815f0ab2 0x228c09d804d1142 0xeb444b8047101e)) (q (w 0xedc0138363152a 0xe046028661115e 0x228c09d82d70f86 0x9c1d68897101e) (w 0xedc5fc8029076e 0x1340628a88809b 0x9c451813b0c66 0xedc40783ad112e))) (q (q (w 0xb4409d88a2809b 0x225c013804d0fd6 0xedc4078047075a 0x1e344e38274809b) (w 0x228c012823501de 0xeb444b8363152a 0xedc456804d01b2 0x1fac0f8888281b3)) (q (w 0x13406c82d105aa 0xd8c54a8027008e 0x1361db83ad112e 0x7c4026822915cd) (w 0xb443f582d51106 0xd8c54a8027008e 0x3141db83ad112e 0x3661728322809b))))))) (q (q (q (q (q (q (w 0x225c02680c50049 0x3472026c3b7075a 0x6e4030811f13b6 0x8940fc40c5836e) (w 0x15a461c40ef9a3a 0x23ec09ec15f0277 0x77440a80ef08ba 0xa436e80c5037a)) (q (w 0x23dc1f18093008e 0xb1415f8b79147a 0x110c1d68027009a 0x8b618f82ae8453) (w 0x2c6c58b806314fa 0xd8c08f841e846b 0x240a13aca3d008e 0xcac0698219194e))) (q (q (w 0xd8c13a88670232 0x28f402680470052 0xeb448580cf065a 0x11c1a082ff046a) (w 0xb1415f8b790126 0x311c20083ad004e 0x33c2069ca3d009a 0x8a213fc119023e)) (q (w 0x1f2447b8b1b01a6 0x34e02683ad147a 0x11743de813d0fa1 0x31407781bd03be) (w 0xaf4023802907ce 0xf8c05287d50586 0x9c16487bf0f9a 0x8a622183b9009a)))) (q (q (q (w 0xf3411a827f0371 0x2941f18b1b0452 0x34c16487bf0f9a 0x11c1dc84bd095e) (w 0x34e252804d004e 0x6e41e683e701dd 0x25cc49d83e304fe 0x23f415e82c31476)) (q (w 0xeb41db87d30966 0x34c0268027008e 0x8a416488fc8453 0x34c0268027075a) (w 0x34c1d688fc8453 0x2a2c4db89be846b 0x10dc4ba82190866 0xabc07e894f084a))) (q (q (w 0x18c53e87111526 0x311c58d8b170802 0xb243e984b31276 0x8a40048099046a) (w 0x13401380470052 0x24ea114c0d3094a 0xc8a11ac7d30966 0x27438e4293867a)) (q (w 0x28c56e42fb8146 0xcee1738852866f 0x8a44234353864e 0x2a8a069c3b901a6) (w 0x17b44db80631982 0x104c20c85190e3a 0xac402383b9023a 0x28f416180d30c66))))) (q (q (q (q (w 0x8a6200804d004e 0xa8c17d82e50649 0xb0c15e89ef067a 0x11c1dc8027009a) (w 0x3c40d2435b947a 0x158c40487e5016e 0x1d8c0de81cf03aa 0x15c11488430496)) (q (w 0xd6c250849f0802 0xa407e8337108e 0x27bc16487bf01a6 0x9c51e82c3057a) (w 0xc9a02bc04d0772 0x2a8a0d2c695060a 0xc9c10c830509ee 0x34c31982b10652))) (q (q (w 0xaf44f7833d19da 0x28f41dc80270586 0x1004114c047009a 0xbea1adc0570942) (w 0x15c1ad82a301b2 0xb0c15e89ef067a 0x11c1dc8027009a 0x2dc1e94057947a)) (q (w 0x16242b481bd1012 0x27bc19e80290b02 0x9c02682c3057a 0x36651e80470772) (w 0x10042048a8f1099 0x144407e822885f7 0x1b5c31e85c705f6 0x3643ad876110f6)))) (q (q (q (w 0xac402380290772 0x366069804d004e 0x33b442684090451 0xb0c15e89ef067a) (w 0x11c1dc8027009a 0x5cc38e4229947a 0x3c40cf810d022a 0x158c40487e5016e)) (q (w 0x1d8c0de81cf03aa 0x1efc02380290496 0xb0c15e89ef0592 0xee4013804d147a) (w 0xcec19240b781fa 0x2dc204884d044e 0x34c06c88450452 0xb0c15e89ef067a))) (q (q (w 0x11c1dc8027009a 0x116430740b7947a 0x165c192884f053e 0x19bc1828c230c26) (w 0x30ac34a89b710ae 0x2a3c42685c910aa 0x1b5c308863d0b8e 0x27ac0ea8761146a)) (q (w 0x45c38e87e5002a 0xac40148125023a 0xb243df884b01a6 0xb0c15e89ef067a) (w 0x28f41dc8027009a 0xcf41a940d9808e 0x13416182bd13de 0x11c51e83b9004e)))))) (q (q (q (q (q (w 0x456173859881e3 0x89c2e08325166e 0x26dc42a85c9109a 0x1b5c03f863d0b8e) (w 0x27ac0ea8761150e 0x1c743f284010a32 0x49408e811701b2 0xa405b884301e2)) (q (w 0xb243df80d30562 0xb0c15e89ef067a 0x11c1dc8027009a 0xb9c19240b7947a) (w 0x210405b884681e3 0x16ca02bc3b900ae 0x21ec4dd850f0dc2 0x36431e88430f12))) (q (q (w 0x2a8c42684010b92 0xc9407e8219044e 0xac401482e7064e 0x27bc19e80d30c66) (w 0x9c02682c3057a 0x211c42a8a3d008e 0x6f41e940b78772 0xcf406980290b12)) (q (w 0x11c16182bd13de 0x9c51e83b9108e 0x272c4264229809a 0x2dc1928661044e) (w 0xa442a8a0505ce 0x27bc19e80d30562 0x9c02682c3057a 0x2de51e80470772)))) (q (q (q (w 0xb9c33784cd0649 0x152c28c80d885f7 0x26dc21c813f108e 0xa7c2668a510cea) (w 0xc9c19282a3044e 0x2dc02b80fb07a6 0xaf44f7833d0c66 0xee4013804d0586)) (q (w 0x8a206cca3d008e 0x1a542e3863d1696 0x2dc07d80d9060a 0xcf406986330562) (w 0x13416182bd13de 0x28f402383b9004e 0x31043c6405780ae 0x26642e489ac816f))) (q (q (w 0x3ee00b8cf081b3 0xb0c10b8d390026 0xa44e54229857a 0xcee06980270562) (w 0xac401480b70c79 0x1c7a05bc0d3004e 0xaf469c8013002e 0x47c19143538586)) (q (w 0xa44e4435b844a 0xe9606980270562 0x2604481833d06a5 0x101619e801686a7) (w 0x3400980170e59 0xaf419e83471322 0x8946b54413848a 0x3544023836310ce))))) (q (q (q (q (w 0x107e02b83ad009a 0xe042b58b0b13d9 0x59c0bd881511f6 0x6ea217c78b0f5a) (w 0x15c0268047045a 0x11642178b2a88b3 0x1341428d51083e 0x914023834116f2)) (q (w 0x10be1d68057004e 0x241468480610375 0xac4530890d161e 0x2a4c20f829101a6) (w 0x2de402682851aa2 0x9c12280470682 0x8b421783ad00ae 0xa1402b804d1aa2))) (q (q (w 0x914023834116f2 0x2432116c027075a 0x1a1c2e2441f961e 0x15c03d822c885f) (w 0x1a7420f407b808e 0x1d6454189090f12 0x34c01382b1075a 0x1baa20fc3ad13da)) (q (w 0x107c47b8459953e 0xd4c0dd817711f6 0x46403d82a3044e 0x23e4116800b0022) (w 0xeb403a84131216 0x15c0268027008e 0x8b608c8c0c80f7 0x107e004845f15c1)))) (q (q (q (w 0x3bc13f822d14f9 0x1682245c3e3014a 0xa4455e8a511856 0x342458d8123064e) (w 0xe7457e845f083e 0x301a148c0a50012 0x7bc55f80410a86 0x6e458b8167017a)) (q (w 0x48c193871118d2 0x294004839d15fa 0x1a6a260c48b0522 0x13405286331572) (w 0x125401380bd00ae 0x2eec219869a89c3 0x31422b84e10936 0xa442608ae1086e))) (q (q (w 0x122c0048011073a 0x11c47b80a507c6 0x15c319804d004e 0x8ea062c3ad1202) (w 0x2c3c07e890d0cd6 0x1d143c489090a22 0x10243ac87391506 0xac402383ad0052)) (q (w 0x34c319804d004e 0x33ac32a84cc8523 0x48c1938329044a 0x18cc026804706c6) (w 0xa444f644c180ae 0x31424484c111f2 0x3161d688fb0b5a 0x9243a28c71151d))))))))) (q (q (q (q (q (q (q (w 0x16642ff818f0efe 0x1224226842f0b1a 0x11c11380270052 0xeb448288f9009a) (w 0x13bc47e429184a2 0x23dc25184c18802 0xe8454980630522 0x3f408f81230132)) (q (w 0x2a7467683251a3a 0x23ec0628903044e 0x34c0268047075a 0x2e5416d40c580ae) (w 0x2a4c05e859904c2 0x2b8458d86a70d56 0x5ec22e8711036e 0x23dc052848b0012))) (q (q (w 0x240c45b88fc8523 0x23e40de83c7085e 0x2438881b701fa 0x2b9402f8329064a) (w 0xa41b182a1053e 0x314148848901a6 0x9c026863300ae 0x16da1e3c3ad008e)) (q (w 0x1dd431d848d0bea 0x14443a386d70e76 0xabc0dd821901fa 0xac4014809902f6) (w 0x15c069804d004e 0x4640dd44e18812 0x7e41518a7509df 0x3ba283c3ab1a3a)))) (q (q (q (w 0x141c286c00b001e 0x2a4c27089028a0f 0x23e43198291078e 0x141c04c817b0e22) (w 0x1340238027018a 0x1aac1d6890500ae 0x1ec1d6890b018a 0x1584241807c818b)) (q (w 0x22dc4bb429180ca 0x3f4069802909c2 0x5ec0db81bd0376 0xf1e02b804d0132) (w 0x2654241c6131469 0xa43eb8975133a 0x1f32270c0270562 0x24ec4a589430906))) (q (q (w 0x120e01382b10052 0x141e40e8adb129d 0x13ac241845d0521 0xabc27084cd078e) (w 0x6f400882c91526 0xaf4683801305f6 0x1a84319807b0586 0x6dc0ef85070d56)) (q (w 0x11c0bd8711018a 0x34c02b804d0132 0x10ba148c0270562 0x10fc2f6854b0692) (w 0xc9453c8baf0d2a 0x1664148829f00c6 0x2416483630d56 0x6ec08887110022))))) (q (q (q (q (w 0x341c00982fb03be 0x6dc03d82c3057a 0x31402b809902f6 0x11c0268633004e) (w 0x22dc57189488523 0x18f42e38a8f1336 0x162420087610dae 0xa444ae897d0496)) (q (w 0x6ec0db80fd037a 0x2404c817b0e22 0x9c15880470052 0xa4602b80d3009a) (w 0xf9c077800f0e59 0x15cc43b43499322 0x1e2c3d683811616 0x1aac514872f161e))) (q (q (w 0x1ca406982b10d42 0x3bc007821703e2 0xa441a48ab107ce 0xaf402b82c300f6) (w 0x11c013804d018a 0x245439a8a708523 0xbec39143c7801e 0xf9c077800f042e)) (q (w 0x18cc02383491562 0xb0c15e807b00ae 0xd26013804d018a 0x26dc34a84ff0a95) (w 0x25ea1f3c1230222 0xf4c51081bd0b12 0x17b431e82df0f26 0xac401483e70b8e)))) (q (q (q (w 0x4c17d805701a6 0xb0c1a482bd1562 0x18cc062807b004e 0x24e21f3c047009a) (w 0x103c30d886b16a6 0x14444cc88a70812 0x34d44a644838a1e 0x110c241881d168e)) (q (w 0xc9414f80651572 0x30ac2198305151e 0x167c2e389b70d2a 0x21ec36b863d0c76) (w 0xa42c4875b0ec2 0x11414880d30562 0xbec09180fd0132 0x1f421380470c66))) (q (q (w 0x7c416483e707e6 0xb0c1a48ab10026 0x9c02682bd00f6 0x15c0d580c5037a) (w 0x11c31982fb12f6 0xd2415e8ab10026 0x1ec013804d0586 0x10fc651407d818a)) (q (w 0xf9c03e89d107a6 0x11c1dc8ab10026 0x31416182bd00f6 0x1f61a48027009a) (w 0xbee32f86a50b29 0x15ac5d884d1135a 0xc041cc815f1362 0xf4c41682df061e)))))) (q (q (q (q (q (w 0x3f403d802903e2 0x48c4ae829112da 0x26440098057008e 0xb0c1a482bd00fa) (w 0xf9e013804d018a 0x18f44a482390ef5 0x1bbc36b8623167a 0x1d9c3b0840108de)) (q (w 0x28d40af85691a6a 0x20b426989eb0496 0x6f40ef819712fa 0x25b4402895d07ce) (w 0x2234498898f0fbe 0x3f4088812300fa 0x34c15880470052 0x9c06282c900ae))) (q (q (w 0xd240228291009a 0x4c17389ac80fb 0xb0c1a482bd1322 0xc9c013804d018a) (w 0x65e03d804700fa 0x2ac426683050025 0x1f41948327032e 0x31415e82c30692)) (q (w 0x134013804700f6 0x36431e407b8c66 0x25ec2c487610dae 0xb9c18083d3037a) (w 0xa419e8ced064e 0x34c01382b1008e 0x1f6026807b0cfe 0x16042b3869d14a5)))) (q (q (q (w 0x18f44b187931442 0x260417a85c90d4e 0xedc1b18ced064e 0x34c15880470052) (w 0x4c4b9801100f6 0x9c16182bd00fa 0xf340dc407d809a 0x13402b809900fa)) (q (w 0x16942d0407d804e 0xd4c113832b0b82 0xcb41d285c70b92 0xaf403d8047075a) (w 0x316013804d0586 0x3bc151822d0375 0x11c10b80c50652 0x13416182bd00ae))) (q (q (w 0x73c2fb40c5804e 0xf1c00d872910ee 0x3bc11282e707c6 0x1b740f88329064e) (w 0x11c03e80c5067a 0xb2403d805701a6 0x23f203ec04d004e 0x28840dc81bd0b12)) (q (w 0xa8c2e4863d0f26 0xa467683291206 0x9c1588047075a 0x1f402b80d3009a) (w 0x89c48140c580f6 0xe9417f85c90656 0xcb4067824506c2 0x11c1d6807d018a))))) (q (q (q (q (w 0x1ec33f804d004e 0x7340cd881480fb 0x23f4200824b037a 0x17c02a8903151e) (w 0xc2415785c70b92 0xd8418f83a5060e 0x9c014832d048a 0x1ec33f80fd01a6)) (q (w 0x1346a881110fde 0x23e408c811f10ce 0x15c023807d0246 0x16642f840c5875a) (w 0x19642e0418f831e 0x63c106824905ea 0xc94319802706c6 0x1ec33f82af018a))) (q (q (w 0x47c43383a11aa2 0x11c02b807d0232 0x1e22062c3ad009a 0x23dc31e84090e0a) (w 0x314481839d0b92 0x9c1588029055e 0x354403d80fd01a6 0x46408f8867009a)) (q (w 0x11c03e812311f2 0x2422062c3ad00ae 0x16cc268858d0cbe 0x1e2443d89bb0a1e) (w 0xcec2e486610c7a 0x86411383211206 0xeb401488f9018a 0x34c02680270562)))) (q (q (q (w 0x1f409180fd00f6 0x25ea062c057008e 0x197c40187dd13d6 0x15c08885b30b1a) (w 0x9c10c80c50592 0x26ec0238321009a 0x143c26887931442 0x1f407e878910f6)) (q (w 0x1ec05b86610052 0x1ff44f58974816f 0x15c08880b70fae 0x9c11380c50592) (w 0x1e4c5108047009a 0x26fa05bc02900fa 0x1f5c3fe818f93d6 0x1e4c51080b70b92))) (q (q (w 0x44403d867f0052 0x89c06282c900ae 0x11c03e804d004e 0x65e34e8998816f) (w 0x134c684846112c9 0x184458784b5132a 0x8b62e4887d1242 0x19fc11681970a05)) (q (w 0x63a0cbc2f70b92 0x65c287887b0eb6 0x1ff438f89810452 0x18f431d85c90fae) (w 0x34c1588029016e 0x44407e807b0cfe 0xb2402b811f0232 0xa7c11382a3018a))))))) (q (q (q (q (q (q (w 0x1f4023804d004e 0x28844f5894e816f 0x25542e4863d0f26 0x89c05b87cf0fea) (w 0x1ec06982b10052 0x11c03e81230222 0x13406282c900ae 0xe744a340b7804e)) (q (w 0x266404c8409055e 0xa44ad85110e46 0x47c08c80fd009a 0x15c023807d0246) (w 0x18f43c4887b016e 0xb9c06980270562 0x1ec1d2832d064a 0x24fa0c7c0b7008e))) (q (q (w 0x26420482af073a 0x21c407789810a22 0xa40c782170b42 0x48c08f811901fa) (w 0xb0c15e805700fa 0x1e2443d804d018a 0x34c01382b10c7a 0x1ec1d2832d064a)) (q (w 0x4a069c0b7008e 0x3bc2d283a1022a 0x18cc0698a9d0be2 0x15c03e81190cfe) (w 0x13406282c3057a 0xe941968325004e 0x34e05b804700f6 0x6f427086a10d01)))) (q (q (q (w 0xe8416481f107a6 0xaf44c080130602 0xd4c19280c50586 0xe744a083ad004e) (w 0x1c7c04c80b7055e 0x13403e8119023e 0x34c2e4804700ae 0x3c42cc40d380f6)) (q (w 0x7fc00983a1067a 0x2dc06985f10b4a 0x47c06282bd0586 0x1ec33f807d0232) (w 0x9c023863300ae 0x2afc2a54057809a 0x10bc5d78b1b00f7 0xb9c2cc8c090be2))) (q (q (w 0xc943888111060a 0xcf4031805f19da 0x2641d08013055e 0x34e203ec2270012) (w 0x262439380ef067a 0x101468e40b78596 0xb0c4c4807d016e 0x2a7416482cb057a)) (q (w 0x464104407d844e 0xbfc1a0832b04ea 0xb045bc80471a3a 0x13402b8907058e) (w 0x2c6a05bc3ad004e 0x3162e0842f0c82 0x2c6c25184a50981 0x1c440318009075a))))) (q (q (q (q (w 0x2dc04c82af00be 0x2a74013805700fa 0x34e0268047044e 0x19045aa8421151d) (w 0x184458040f1844e 0x14443a38af90bf6 0x241c01484010842 0x11c38888f900ae)) (q (w 0x11342ff4115875a 0x1e6c47d8ac1031f 0x2a3c2e3868b0d4e 0xe844828029022a) (w 0x18c062858d04a2 0x3f41a0890b065a 0xcac06980f111ee 0xb1c1608b7905fe))) (q (q (w 0x264157805f0e22 0x89c54e80b70012 0x15c1d6807d120e 0xc940238027009a) (w 0x1c44062859905ce 0xe84157806300be 0x2de405b80090132 0x1f448382c1058e)) (q (w 0x11c1d68227153a 0x1f602b804d004e 0x31632184850f81 0x1d62069c4b1116d) (w 0x1a9448280c5094a 0x1cec34e86a711f6 0x19428885c70e8e 0x86414f80fd1516)))) (q (q (q (w 0xb9c4338325064e 0xb045bc8029123e 0x23dc2048027058e 0x15c483804d0986) (w 0x1c4447c807d1206 0xeb448483ad008e 0x3c62528768818b 0x23ec1fa83f90eb2)) (q (w 0x197c34e86a709d2 0x14443a389090e76 0x16540dd80fd0232 0x10244808029120a) (w 0x1f448184c311ee 0xc2c17f871111f2 0x2de402380c50682 0x15c48382c70582))) (q (q (w 0x4561d68027009a 0x6ec13f831f0741 0xeac02680c5022a 0x180a062c3ad008e) (w 0x171c39d848d094a 0x10242888a8b0e8e 0xe8422f821911ee 0x13402b89070052)) (q (w 0x3f4023871111f2 0x1f448184430376 0x11d423b4115875a 0x24242e386a708c6) (w 0xa424484091516 0x1c4447c8057120e 0xabc10c811501fa 0x1341d5827f00c6)))))) (q (q (q (q (w 0x1f448180c50376 0x1a3a0cbc047075a 0x8b61d68029094a 0x1a741168c6f0849) (w 0x15c48380471212 0x8b61d688f9009a 0x134448486710cbd 0x16243ad887b0a1e)) (q (w 0x311c2528aed11fa 0x6dc0de822d0802 0xabc190819711ee 0x9fc08a80630b2a) (w 0x23e406281bb01fa 0x240402380290e22 0xb1c1608b7900fa 0x9c0268057120e))) (q (q (w 0x34d2062c3ad0756 0x6e447d8815037a 0x9fc47e817702ca 0x110c03084a519e2) (w 0x1340238b39188e 0x3140aa83ad0756 0x7bc298814e822b 0x122c0dc830302ce)) (q (w 0x10403a8123064e 0x125421884bf0986 0xb34480807d008e 0x241c16382c116f2) (w 0xeac013804d00ae 0x45608a80c5075a 0x11640cbc075064d 0x33c413f82e502ee)))) (q (q (q (w 0x11c47b8115162e 0xb1c1608b7900fa 0x9c0268057120e 0x45606283ad0756) (w 0xb9448f830b05f5 0x11c678890901ba 0xb1c1608b7900fa 0x9c0268057120e)) (q (w 0x8b606283ad0756 0x113432f84d10ab5 0x102435289050b2a 0xc9c0cb830b11f2) (w 0x240c023802905ce 0xb1c1608b7900fa 0x9c0268057120e 0x5ec47d8909075a))) (w 0x3140aa83ad045a 0x22d822a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(15,21924821800807189407855961914618279017741503914013),(17,127242025229758921382625287),(18,1135039060446134318),(19,1441851),(20,729147),(29,16617053857904990317674203731435069449),(31,1002755310541218761608228102150),(35,1491003),(38,1425467),(39,124824321182498850242396171),(43,925755),(51,16616688715103144019930474951534026758),(52,703177750965524787600633831443),(57,12886425782),(58,14429921439),(60,477899565403894972799394144400),(61,72543556027690973073178768),(62,15503450171),(71,7932924197847889485967),(74,116009685147786),(86,824246703410593945),(87,3167086949730206889318536343312767618132377617),(88,32245729222523133332246538967623317774013395386393),(91,7158201482997897707579),(92,7933036814229268979851),(98,7084265881317145624635),(100,87421509361679),(103,1515673),(104,96768768655499),(105,255044967790932804960025493521),(108,1117025763930808425),(117,981886983818403975),(119,58639691477383589835980938),(120,5111781311226121239412233448521809),(125,4624869764775942602002249773301894),(128,673463562802440916150167601159),(133,12550848672),(135,87421443252359),(137,41875732783974895613087122125630079148),(138,7084265874719538528315),(144,1532000),(151,58337607596431973335433262),(157,29319808829433623911571482),(158,29319808829433625723535389),(160,7490215860775293337742),(161,32342344752912628822786065),(163,72845455328595368381579310),(164,7121267458605139001480),(165,36574286124867380446691360),(166,8929075413172348158118),(172,73146985784707876111392937),(192,1139516820946280621),(193,39880105735204237681028443589308801041),(195,7896134288640320413774),(198,54408008319316225365721222),(199,13355924648408021327914),(203,968374537145278614),(210,9187523484988258820246),(217,1121502421899878560),(225,105563720646689),(248,869295895300268189),(250,74962292998031483535220909),(252,873790146729820294),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(257,14905419600110310195234),(258,873791246241448070),(259,873793445264703622),(260,873797843311214726),(263,56826413405907541311045770),(267,107214464712872),(270,788223404620783751),(276,8412584591307564245134),(278,7084265879118122369083),(279,1035923583082487942),(280,1035927981128999046),(282,927820695659610193),(285,75264635363083714307678358),(291,128104850071694),(293,29319698144468883111936022),(295,299615645461891783585207615510),(297,2170465435547780508135207559380998),(298,12214288438),(299,13355929156954310008879),(301,10994520702001000833034),(302,10994736881380318609451),(307,12215238752),(309,12550848686),(311,1103483076057931942),(312,40047679122201525321532061597348028559),(313,1053944579064430763),(315,1053944578930204810),(316,614091407541384104182428123282),(319,58639654547857848767987850),(320,128106460790951),(329,7121267470701444776086),(331,8744666513181148037259),(338,105565331259408),(345,864786795631353905),(366,1094501715057696903),(367,69823878667341090608521391),(368,1378133375302656018),(372,36574175493945280184918033),(376,837769598330101906),(377,138553096110173),(378,1089973376486105234),(409,1860030631871299598),(411,936862533691826311),(422,279805582297415733729370046486),(425,69520060747404500412448832),(427,14020088505352482938909),(428,7084391984856363483200),(429,6789226075725204021383),(430,12886425774),(434,614091105974070521880817033383),(437,64986662710816038026526806),(441,968382784086392978),(443,27808651514382943346966542),(446,1134992872366907451),(447,9187347846252058771629),(452,96768768458795),(463,13909408034862643019805),(464,1058442130840871051),(467,16242204843),(469,107215269707840),(474,16175112368),(480,14351855151611644330014),(483,7195054434899507363926),(497,113812541137055),(501,69521204589668203077222534),(518,4908875494824631247585896018624655),(520,12027736546106405347334),(521,7121276479000144109688),(522,1121523315976560841),(523,309519165923789311318331490321),(526,1139516820879220912),(527,8671005660219421343883),(529,1035941177416278150),(535,8523413693231168536710),(538,1049465171377447046),(539,576949579437753854169768378502),(547,25577393810342749760629556947743772732714110763015),(549,8412683685340961161351),(552,16241918134),(553,27808651527896491276943374),(554,12322906976431257542726),(561,1053962173398221003),(562,981897982156300426),(563,41875590789771370754909655534960590986),(564,1053962173263995018),(565,968383331963191431),(569,128452353245149422426865676),(572,9150634525731381903510),(575,599232499111751435999570624679),(576,1085489020191482032),(581,7637780809464249835658),(588,279798327856874156190974746638),(589,8634058125577939419334),(590,100067236249616),(603,264948488252807814147404341262),(604,12322906976431257542670),(605,2454431560583041301546289728946210),(613,131955422773392),(614,75264635363083714307678375),(622,96768768532615),(625,1053925882802675799),(628,981902380739747986),(630,1089990970819895442),(631,824246153319178382),(635,9187577558973266985127),(640,9298086833846011830353),(641,9298276032309361516649),(646,6789226074074862665863),(649,27808651550416138681237526),(650,7084387492802749333650),(651,119861331779735),(653,279807093823638639888784769041),(655,932341891634380945),(663,117657945710681),(666,7158129430351393734795),(670,8412692696941886718105),(671,9187568539678377894089),(672,828762947891355783),(675,9187505488733100589209),(678,136354006220952),(679,8634058125027780444298),(686,968376734960574611),(690,240186967199489090454523478041),(694,7600761199081552486428),(696,8744810635517526139046),(699,74962293209726508034556072),(702,138553297944732),(703,12987016787981636993041),(709,2535581007247682056356713288040480),(711,788217355763310608),(714,15705358563),(715,16242229475),(716,16242262243),(717,7195099482442733838508),(718,29922832695026112912244742),(720,1026919683100868776),(728,824246703410618515),(743,9150670557827942441133),(746,828762947488833683),(748,13282196222757367775272),(749,13282196226605859799080),(751,9298244509318174679241),(758,1080992019110232232),(759,1117020816129196200),(760,9150666051479267508390),(771,130305752514731),(780,1067481767030907018),(787,5111783787408652626005323712725159),(790,1135039063399416012),(791,1135037413930401964),(792,1080992019110232231),(810,134704335896755),(814,1589830049271136298),(820,1675405039931916340),(827,32342344752912628822712334),(828,36574175471427282584936465),(829,1135041812513849524),(830,1089997567485993031),(840,959381633421082768),(844,1094475325906272403),(858,9298280541963685331113),(860,1094475325906346131),(866,14351864145614343323654),(868,14499438098204019736582),(869,14647012050793696149510),(870,14315123789751604543522),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,37783396497491139636985912),(875,3481969),(876,1932097572630560800),(877,623996741945458426917663637672),(879,14647165183078376472610),(882,6789226075725338370219),(883,12987016787981905813536),(884,3547409),(887,3547417),(889,477901983772133113061960728634),(890,3350811),(891,3547421),(892,3121439),(893,3547423),(894,14757683521233254465566),(897,11031603344631304355874),(899,3285319),(901,163425616307353245215308726278),(902,3350827),(903,3547439),(904,968374535870169230),(906,3547447),(907,13872496542762679066649),(908,69521130766643865874161798),(909,36272091504896278249619508),(910,711649014735487006),(911,1035908187906162790),(912,3547457),(913,133050705985670),(914,981896882577301642),(915,1080944184179867760),(916,702641815480746012),(917,15052993570294320398402),(918,1116972981198831736),(919,1053922586415644778),(920,136355079839911),(921,856718285106733703785523937344),(922,824246153117778006),(925,3481935),(926,3514703),(927,1053944579802652841),(928,1711502556964683868),(930,3449175),(934,3383643),(935,3416411),(936,824250002012627091),(938,3514715),(940,100949254004974105169363023),(945,29319845722928921377816598),(946,1139516821147680944),(948,5111781311226121239412233716990152),(952,869298094457921712),(953,7933045822529712865423),(954,3481959),(958,3121521),(960,32342381650910976496230442),(967,1117010367009726510),(968,564558995521747856673916444826),(975,2028448957264014187361744988487686),(976,13872496541112807530521),(979,70730204160225930347012234),(980,12765628834750780792858),(982,3416445),(988,8006855317920656318642),(994,68915892994512863035252908),(1011,684627416971264024),(1016,106115020226720),(1030,1860030631871332366),(1036,62569069330520607659778214),(1049,869289846577012881),(1050,29319808829438021958082586),(1051,842274297670262931),(1055,8929061902373466046630),(1069,783706608773414958),(1071,1058466322915647630),(1073,12483739806),(1075,864771402066083904),(1076,1490975),(1078,927821796849270862),(1081,981864992377716826),(1083,80273610948704),(1084,842269899086880907),(1085,3383639),(1089,810743601982406702),(1091,8412526042313250930856),(1095,564558995337230871942604849302),(1096,1135006073687965820),(1097,72844901899249360240484494),(1107,9298194954321929101383),(1115,255044967790932805512935505942),(1117,1044952773643403353),(1124,569517405434962017293123534982),(1146,842264950210781318),(1159,136904567341208),(1162,963850593868234838),(1166,1121502422369714342),(1167,1094475876803010707),(1174,65289927187904619036795034),(1178,6899834472126385078406),(1182,9150422813659485626426),(1221,9335169526511208620205),(1225,74962293182682366792278184),(1243,1121523865061171383),(1244,113813011112078),(1245,3383655),(1246,240188175866838093827227697166),(1247,1117019159009239136),(1248,623994928445985477490598428826),(1249,1117024659184681049),(1251,3449209),(1254,1117012018828288152),(1257,1697910392007360544),(1258,36573843403003012200005657),(1259,36574286124865180886564896),(1261,52896666536813259746492494),(1265,127558852591715),(1266,68916778559838786648817806),(1267,309519165923762284772831928334),(1268,101167352135703),(1272,12483739713),(1273,1080977166776803345),(1274,73148055835466941607329927),(1275,871575682010008341325995057232),(1276,828762948696940713),(1277,1085481323408703627),(1278,1135043461982617785),(1279,132506722082992),(1280,118211527385238),(1281,309521583996834513706558095408),(1283,837771247731761298),(1284,1121528814205984944),(1285,1044962122311065775),(1286,10603675678),(1287,3121505),(1289,1085463728873414798),(1290,932341340871843994),(1293,968374537145409671),(1295,614091105678746976315996758189),(1296,3514721),(1297,1085473625417785504),(1298,2892123),(1299,1040449725516931207),(1300,1134987379708313724),(1301,837749804301860922),(1302,9298010295745849467036),(1303,76169447916704787734986908),(1304,869295345208991904),(1306,34156139337730741036646417),(1307,837769598330044584),(1308,5866722219609308266574),(1310,12886196283),(1311,819735405792378934),(1313,792729753295634571),(1314,1040432131183337622),(1315,8892380097151891718286),(1316,2892119),(1317,9187573042176412975271),(1318,106114684551229),(1319,6752314571529672384654),(1320,70428415436174596618125454),(1321,9298028306845622304814),(1323,932341891634380959),(1326,788217906391629963),(1329,842261101920067731),(1330,1139547611231617208),(1331,12550537232),(1332,1089990971021205705),(1333,842260551895662682),(1334,788217356300238987),(1335,842269348257251467),(1336,14430003350),(1337,34156139369260888915304480),(1338,8080547694432385982598),(1339,136353804386393),(1341,12886392928),(1342,932341340804694166),(1343,1085473625686343855),(1344,6752183951195412414550),(1345,3383631),(1346,2892111),(1347,29319698108434585984573454),(1349,31435871735624143372337174),(1350,1085473625686253728),(1353,1040432130981970062),(1354,12483674270),(1355,106115221553213),(1356,12885426234),(1357,12886327454),(1358,15503745190),(1362,7932924192900087103622),(1364,8929264565456209174663),(1365,932347939015483531),(1366,134702658117778),(1367,869295345141883022),(1368,16711983288),(1370,842274297670213779),(1372,8855414550312466382990),(1373,72846340898429289400500397),(1375,131955691233424),(1376,3383659),(1377,2535581007851665260734022372622370),(1378,1040445877024710791),(1379,1116994424628682904),(1380,6494024117452704669832),(1381,529893651627502740749302292626),(1382,132506721845357),(1383,133051108237399),(1384,9298010295746184970396),(1386,2028404384168011861222355525255174),(1387,6862832853051513225232),(1388,87421510336535),(1392,8486466158039661658246),(1395,41875347299334766884662372359449338012),(1396,5111763965556690314089785361506460),(1397,76171218835662161023672476),(1398,8892357580805304344770),(1399,932333094467453063),(1400,1589837195895308344),(1401,299612925157454736733382311968),(1402,111225640025575111036108817),(1403,7121240445803803050014),(1404,3481963),(1405,103915594293390),(1406,96218677321870),(1407,869298094457880745),(1409,2454451367624149555046293497446417),(1410,100949106403997718168330257),(1412,1693481565412073560),(1413,14020088508102268911676),(1414,932336942758183047),(1415,13577366650333239574576),(1417,69519986937908557633470598),(1418,1040449725315760270),(1419,114363102093451),(1421,936862535503962271),(1422,837768498281513018),(1423,932356184748441735),(1424,1085463729074946190),(1425,73146875063697291298881671),(1427,9150449853405299318936),(1428,5111783787408652626005325860470984),(1430,13872496542762007986201),(1431,579413066993516285054074077322),(1435,1058442130840731787),(1436,932356186829086879),(1438,3122240455364105195389349438561857214248787978),(1439,869295895300432032),(1440,9298280542513307254996),(1441,720663361889640587),(1442,1094477526070509718),(1444,977398780709625990),(1445,3023201),(1447,828762948898046099),(1448,693282995252667918627511648273),(1449,2028466291749516060052333485178886),(1450,127007620407462),(1452,1508759207657799760),(1453,34155733486843123370377230),(1454,13356005721448725102666),(1455,869298094524833945),(1456,12322888955985366491143),(1458,299615645461932312132019552281),(1460,29319845736440270149648410),(1461,716156463458951310),(1463,5866758253904959512715),(1464,29319698112943136233275424),(1465,13577312604388730871887),(1466,12987052816778924392473),(1467,1035925232752582790),(1468,864790096045736000),(1469,9187577559523492823249),(1470,13872496536165005320217),(1471,34156139369260889183813712),(1473,8486331036855090659496),(1477,981904030141407378),(1478,824256049930616982),(1479,29319845722928921511723030),(1480,950360688727310483),(1481,1044962122311065769),(1482,1121523315976364201),(1483,37783212016548400826384464),(1485,1121502422369616022),(1486,74961333870937287085834423),(1488,337599989490859273826873552690632532172848),(1489,240188175867049786649616834577),(1491,4746593934772442331368932124131342),(1495,1121530462130938039),(1502,34156139369251542462447686),(1505,8486322025257252274310),(1506,7158129430352400441490),(1508,720663361621205127),(1512,72542670448848202592682128),(1514,1085473625619144864),(1515,13577366650333239771216),(1516,8633913992245169733770),(1517,12765709898993713274909),(1518,70729023428980979902234762),(1520,972895731106177177),(1523,104580053358429769665429575),(1524,8929206035155875692742),(1525,1085473625686147217),(1527,72844938756707061037490322),(1528,132506990485680),(1531,1085463728604979342),(1535,68915893012521213693763723),(1537,1715924790516842528),(1541,824254950485901447),(1543,127558852821063),(1544,1085495067505197165),(1545,12550783022),(1547,1094477526137757862),(1548,1121502422705299632),(1549,1589839395187032124),(1550,37782916796570231252451357),(1551,8929061901822569136274),(1553,9187505488733838868674),(1554,1085496716772638891),(1555,1121502421899804825),(1556,76171514204260216671240372),(1557,1139547610493149365),(1559,2028384577127457100133599765872650),(1560,842273746773524627),(1561,1121529912375042229),(1566,309519165923820841466545766479),(1569,869297544769175725),(1570,73450729886136926427529384),(1571,936862535235526815),(1573,70730204160228680669446282),(1574,1080992019110232241),(1577,9187564044322335940742),(1578,12987016787981905403921),(1580,936862535503929483),(1582,8523364151436311453843),(1584,73450656207258018903507091),(1585,1121502422705299616),(1586,1094493471136735379),(1589,1067459226371465376),(1590,869298093987979421),(1591,1135040712935071945),(1593,824256600088977543),(1594,12987052816778589241376),(1595,1089990971155439762),(1597,1040449725315375251),(1598,693273019548548698589418889223),(1599,1589832797848731696),(1600,34155991763778151360233489),(1601,11677417518),(1602,824246703410593939),(1604,1139547609419415733),(1605,837755298839748666),(1606,1121528813870399686),(1607,1121523865061171369),(1608,29319698108436787558088721),(1609,29319845736440270149992480),(1610,824246703410585742),(1611,38884097446799227845398842472791490592),(1612,1589814654229102606),(1613,37782916796574629366071325),(1614,1135041812513890484),(1615,76171514204269013099806900),(1617,1121523863249158325),(1618,37783211944479808718897181),(1620,299615645461891774238419107865),(1622,1049465169229701254),(1624,869295894964723857),(1626,7121294495598012334134),(1628,12550848566),(1639,941365585442832528),(1642,873796744135131270),(1645,579425458483194356600140841094),(1649,8633913992245169840270),(1651,532376786146502467953674535046),(1652,716157561896435770),(1653,8486470663288824971398),(1654,1040432681274695830),(1656,7158124910807975280774),(1658,8043748777478558138458),(1660,309517352166097981353805094926),(1664,1040455773166624934),(1665,1089984919948640399),(1666,599232499111764944048062873743),(1667,15369437304),(1668,1062978720112394410),(1669,1085473625619234989),(1670,128107534688406),(1672,8486470663288824971407),(1673,127008760782983),(1676,963870386017198219),(1678,7158165463547197513866),(1679,4787213223945863495938016134922379),(1680,1035947225669755014),(1681,842269348727054478),(1682,7342646410684390293639),(1683,12322888959833724805134),(1684,299615645646426783814875996192),(1687,12987070831177165439005),(1690,29319808793404826892607514),(1691,1089970077414260882),(1692,8412584591307564245127),(1693,564559297937638673671957897362),(1695,70729134154481968390389898),(1697,6862999537922155364410),(1704,7084337941660231131200),(1705,15772106810),(1706,12483117114),(1709,279806791223253364956681854990),(1711,12550848670),(1712,9298244509318241452204),(1713,824250001677009043),(1714,72844938756707060769087634),(1717,6862977020473640075402),(1720,8486434611399444652175),(1729,9150566928848098377817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1689675 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ccc11cc6610cbd 0x24341c0856b0d76 0x1eb42db858d0d3a 0xc8448487750e9e) (w 0x20543a387430432 0x102428882af11f6 0x23e402f817b02ce 0x8b407e812304fe)) (q (w 0x11c01480c5022a 0xeac026807d1206 0xb9419540c5875a 0x3146a882a30232) (w 0xb1c1608b79008e 0x9c0268057120e 0x89405b40c5875a 0x11c0628009001e))) (q (q (w 0x5ec24540b7809a 0x26240528229067a 0xcf424540c58596 0xb2c4c480a50452) (w 0x11c013804d00ae 0x133413c4115816e 0xc1417384cf03c6 0x2b8409181970372)) (q (w 0x18458b89b9055e 0x454004801100be 0xcf4164807d018a 0xb2c4c480a50452) (w 0x11c013804d00ae 0x4f44b440c5816e 0x25e4414844308ba 0x9fc0de81df15c2)))) (q (q (q (w 0x1c440dd81b7023e 0xa405283e3018a 0xb2c03e8057008e 0x316013804d016e) (w 0x6ec0db818312f1 0x1f44cb82c90fb6 0x2dc16580c5128a 0x45602b8027009a)) (q (w 0xa4a09ec04d0132 0x4640c1c01705ca 0x45404f82a30e4e 0xb0c15e8047027a) (w 0x13405b82cb1312 0x1c9a08ac057004e 0x27c15181b10306 0xb2c4c482c3057a))) (q (q (w 0x1c9c48f89a6827b 0x45409e8229067a 0x13402b82cb1312 0x143405b8047004e) (w 0x11c09e8229067a 0x13405b82cb1312 0x4f608a8057004e 0x25e4258801f0371)) (q (w 0x3144a282c90fb6 0x26402f82af002a 0x45409e81671052 0x9c02680b70596) (w 0x11bc59e401f80ae 0x1aec35e85590d06 0x13344d589a90ad6 0xf4c1bd830f0732))))) (q (q (q (q (w 0x1d0c377874f0f5a 0x10242888a8b0e96 0x48c0d5880112b2 0x86400f80fd0222) (w 0xcf415789691052 0x4c02f817b02ce 0x55409e80450132 0x265c0628945022a)) (q (w 0x22144948989130e 0xb2c15e82c30fb6 0xa403e80b70592 0x15c0268027008e) (w 0x7c57b8a3c803f 0xee4013804d00ae 0x326a013ca0d003f 0x1ab46b040298c22))) (q (q (w 0x14e40a540478486 0x15e4e9868a809b 0xdb4023c0470551 0xe341c8838b002e) (w 0x1f616583b50f22 0xe6c192821b1639 0x7c1e480b7872e 0x12942b18af2818b)) (q (w 0x191432481a30b8e 0xc7c15485710512 0x29fc477832d0f8a 0xb2c1da80c51832) (w 0x6f406680d701aa 0x1fb408e88dd0a5a 0xaa2062c01f021a 0xed43e2831f04c6)))) (q (q (q (w 0x2dc53f41158596 0x35c03e80c5022a 0x23c205bc01f01aa 0x7c30886211936) (w 0x89c45b88e6818b 0x2ec26282ad11b6 0x4f60de801f094a 0x51c64d839911e1)) (q (w 0x86c18f8a7f06f6 0x1924308829b003e 0xdec53f41838596 0x60c2b88115018a) (w 0x204c0f6813d0c92 0xb2c470852d016e 0x1f43f688dd037a 0x43407e80d5023a))) (q (q (w 0x357c431407d803e 0x7d203ec07d016f 0xf5443487c5068e 0x31616583b507ae) (w 0xaa4068825f1455 0xed400f87c5063e 0xcca08ac2cb09ba 0x237409ec75b0812)) (q (w 0x7b42b981170b0e 0x7c40981bd11c2 0x27411388db11ce 0x23c415484a50176) (w 0xe6c0a38a2b00fe 0xe344498181050e 0xa6c00f82110416 0x45453f82cb09ba)))))) (q (q (q (q (q (w 0x60e01380c500fa 0x2eba0d1c4410085 0x131c2f783ff0a76 0x35840d180c10876) (w 0x234155826d00aa 0x13741da812903da 0x344113821b002a 0x14ac01440558596)) (q (w 0x237434b88ef06ca 0x238402a8117027e 0xe5c1cc881311e2 0x34410d8b1d061e) (w 0x6f41da801f1456 0x29fc1bd82cb09ba 0x9c062807d022a 0xd9c19240298306))) (q (q (w 0xe2c443821b0552 0x45453f81830052 0x31403e82cb076a 0x11c65a4029804e) (w 0x33c53f8c430eca 0x218c51f812704d2 0xb2c26e807d0052 0xa601380c5077a)) (q (w 0x1972023c4b113a9 0x12c454385890b5e 0x1f626281ec80ab 0xb2c14d838b028d) (w 0x1894357849a8183 0x17bc39887c507e6 0x19240608c1914fe 0x89c10d82cb076a)))) (q (q (q (w 0x49e1bf888e822b 0x4543c88059014d 0xb2c1da863f0182 0x1c8a060c2250436) (w 0x29c354807d02da 0x29fc3c880cf00b2 0x192c1128027018a 0x86c09383650182)) (q (w 0xaa415583b50052 0x221a03ec2cb016e 0x26b2060c38d0716 0x1d7c4e381158d16) (w 0x60c2c2897a8307 0x171c68682f314ee 0x192c3b486a90d5e 0x2ec31286290c56))) (q (q (w 0xcb406787c503d2 0xd940608a7f00fa 0xaac10d8227024e 0x6f416583b50552) (w 0x2dc0148027018a 0x30410d832280fb 0x97c3e28a7f06ce 0xa416583b500fa)) (q (w 0xed4447407d816e 0x2dc10d80290596 0x2bb400c8a2a824f 0x237420488db013a) (w 0x19845d785450a86 0x26ec3d685b50d76 0x15cc2c3875b0eba 0x86416583b511c2))))) (q (q (q (q (w 0x7c11388e7044a 0x2ec2e381ed094a 0x51c47886451026 0x6040fa82950736) (w 0xdec09382111126 0xb2c14d801f14fe 0x1f401380c5037a 0x7b2093c0b70436)) (q (w 0x40c5454147812e 0x7c3f68409127a 0x40c23c88dc8207 0x40e00f88e70b8e) (w 0x40c32580bb03d9 0x8640a3801f11b6 0x19943814103819e 0x174402a89d704b6))) (q (q (w 0x29c02384b1008a 0x1fc471886111b6 0x15629c801f0f8e 0x23b432f8c6f18c1) (w 0x23b20a3c0190cc2 0x159c46f81838d4e 0x27451581470296 0x7a4470853900aa)) (q (w 0x18ac47485950206 0x23bc47886110c4a 0x9ec449898b0b9e 0x1f141a3831b0fda) (w 0x239c093832d019e 0x7c10d8225044e 0x6f416583b50536 0x2dc0148027018a)))) (q (q (q (w 0xa2c2e7405580fa 0xb2c1da87c504e2 0x7c0518a2b0652 0xb2c06882ad0552) (w 0x2dc02a83288207 0xb7459141278052 0x15dc05d80a70016 0xd0c145832b0c92)) (q (w 0xed408181270f8a 0x2dc0148027018a 0x34415682a900fa 0x1545cd82cb00aa) (w 0xdfa014c029016e 0x354107405585a2 0xefc457407d8022 0x2a5435480c590a6))) (q (q (w 0xb5457f40298052 0x49e29c8c9a8207 0x2da20a3c117064d 0x305a0a5c4d102aa) (w 0x34da0d1cc45047a 0xa620d8c98d002e 0x7fa03bc62d00ee 0x16940068013002e)) (q (w 0x83e11385f083eb 0x7e2116c2e30b41 0xaf4621425b802e 0x9d613e8c2e84e3) (w 0xa261aa82c307a1 0xa46585877d161d 0xa4e1c982e306f1 0xb9616782d30459))))))) (q (q (q (q (q (q (w 0xbee1c7816d06f1 0xc9a185c0330651 0x8860188221045a 0x12f42c38b4b161d) (w 0xcee28c81288667 0x1a6a1a4c02d0a81 0x19ea1b2c43b0872 0xa4a1c0c2ed05c6)) (q (w 0x354193439382e2 0xa421ccc2eb06f2 0x1b6c6b0439d8966 0xeae08e8326874b) (w 0x8b21dec2270649 0xf9e19383290446 0x17a4202cc9f136d 0x1a5464e869a8843))) (q (q (w 0x10c60918cec884b 0x1fec00980170fcd 0x1cba220c7fb001a 0x261400b8013001a) (w 0x5c00681fa88b3 0x113464c858288c3 0x7c44a446f810e 0x120e335869488ef)) (q (w 0x1f1c46d856908dd 0x23a440988e111be 0x7c1dd88b488df 0x12d626383fe890b) (w 0x221a260c0190e45 0x7c47644c3876a 0x138634e86a3098b 0x11da275c087128d)))) (q (q (q (w 0x3443b4485890a 0x1eea283c013002e 0xa2286c1cf039a 0x12e445e450f83be) (w 0x25cc28345319196 0x14ee00f8b1c8a0f 0x73c46d84b108dd 0xf52237c8130f8e)) (q (w 0x13fc4fe454183ca 0x66c03885788a8b 0xecc0134071833e 0x156e1df8026833f) (w 0x15be2d585a70d25 0x16e02d80511a3d 0x123c204844d1329 0x20dc077457b8922))) (q (q (w 0x24c509458390f2 0x16b61088b268b23 0x6da00ec01d15a9 0x9b415545af8126) (w 0x16de2b385868b67 0x326a2e8c1671685 0x177434a45eb839a 0x17de00f88dc8beb)) (q (w 0x1f3a301c1550375 0x1fc1c4462195ea 0xe5c1a78b5e8713 0x19bc1a886968c47) (w 0x16de25e85b68c53 0x29fa31bc35103e1 0x32b231fc30105fe 0x159c35d465d805a))))) (q (q (q (q (w 0x34426e8cd48cd7 0x1a061138ced064a 0x1a0e27b83050c4d 0x3132343c0d117b9) (w 0x1a3e5328483087e 0x19cc2f6843f0d2d 0x9345c946a19856 0xc041838324849b)) (q (w 0x95e22682568603 0x191235fc21b107d 0x12c44a441138226 0x1b062c285870a56) (w 0x2bf2361c4bd1355 0xa3450446c7813a 0x12ac12546db852a 0xaba201c4030a52))) (q (q (w 0x14ac3ef44ab8146 0x31d2294c6c10b0a 0x31d22b6c82d0ada 0x15b42b989b10a02) (w 0x12bc3ed45298a52 0x170a2b6c9f30f9a 0x12c449c45c38bca 0x1b062c285890ace)) (q (w 0x1b7612f82bf0555 0x1b863f783b10fd1 0xb16162821b0559 0x118610b801308c1) (w 0xc92375c2430649 0xec445146ff83f2 0xec4433470191fa 0x2d2c5b9470390b6)))) (q (q (q (w 0x31fc37347058dce 0x159c4b44733895e 0x159c3e847399356 0x88c41f47438fc2) (w 0x168c2cf86848e8f 0x1d262ee869a8b47 0x5fa3a5c22d1705 0x54a3a7c0090016)) (q (w 0x3cc0ce47698082 0x90c41f40f38aea 0x1bfe0fe86fe8aeb 0x51a3b5c2410651) (w 0x1a5a3b6c33f05ce 0x1b2437143818702 0x1b2c37881628dc7 0x1ef2378c0cb0d97))) (q (q (w 0x13023b7c1d103b2 0x43438e44c1801e 0x250c30989448eef 0x3400b87288ef7) (w 0x5c393477d8026 0x35823c3c013001a 0x259a3c6c645052a 0x5423c8c9a50ace)) (q (w 0x19bc34a476b8ed6 0x1e660df88148f2b 0x219a3cdc2950c89 0xa14230479d82e2) (w 0x265458287d88f47 0x239c58287c68f5f 0x1efe1db88ee8f6f 0x1f06106821105b1)))))) (q (q (q (q (q (w 0x923e2c10b0909 0x7043f747cb8052 0x75c3f247cd838e 0x3443947d1838e) (w 0x7b23eac0170026 0x1f5e1e983d105ae 0x25223c3c9890f0d 0x1f523f2c7f30a72)) (q (w 0x14e447747d592c6 0x1f7c29c87ba8fd3 0x16142c387e50962 0x1fce16785408fd7) (w 0x14343f181d50f79 0x201c29c89b08a1b 0x1fa63f487ec8feb 0x14023fec5731059))) (q (q (w 0x14062c485850ace 0x1fd63f585670fe9 0x201e403852d12bd 0x14023fec7fd1361) (w 0x7a40d945018fea 0x305c20241b385a6 0xd0c106823d0492 0x1f9425789c28feb)) (q (w 0x288a3f2c5850b0e 0x162c4d1480f8686 0x1dec4a5458b9352 0x2046180883e8ef7) (w 0x66c0d0850501ed 0x66e68385a081ef 0x6860f482cf079d 0x1d0c3c8841712d1)))) (q (q (q (w 0x1482282c6b30ace 0x360c360479189fe 0x1fac280874312de 0x6861cd81a08a03) (w 0x194432d87b9175d 0x1a542dc865e8ca3 0x147434685be8d83 0x14642dd89b68d1b)) (q (w 0x2474360864f0d1a 0x1712346c651064e 0x14923dcc3210a32 0x1ee419487eb8b76) (w 0x19643298baf0d2a 0xf42328c6510d1a 0x197a346c2d10f36 0x141436147b989fe))) (q (q (w 0x14162c485850e86 0x7fa361c1e91065 0x1dc2412c11d024a 0xe6c5ff4771872e) (w 0xd1c0d284049053 0x251c25887dc905b 0x16646808466905f 0x1ac424a856088cf)) (q (w 0x119c67584790c96 0xff41fc85a105a2 0x1484219855109fa 0x4406d80df0a4a) (w 0x119e60f832b0016 0x1f7224ac01f11dd 0x8343a344fd897a 0x1d1e1c581b08ac3))))) (q (q (q (q (w 0xd1c55880550e95 0xfd421f8c288e97 0x2e0c17184050bda 0xb8c0d84831868e) (w 0x834111814c9067 0x20f61a182d507a2 0x10861a1820d0841 0xf42420c14d1831)) (q (w 0x12c4406484386d2 0x3412d480d8eb6 0x154212dc013042e 0x10ce29085250866) (w 0x239c47586790f8d 0x8f41e8484591de 0x237a424c3251706 0xd1c328484d9916))) (q (q (w 0xb542f08d608ca3 0x10843a545e18416 0x5c0fc891c909f 0x85c2d0800d10ab) (w 0x188e311839b0026 0x215e01985191691 0xf3e0f38829079d 0x20b4187813f18c5)) (q (w 0x17742fa89b7080a 0x2ac43118b5e9053 0x21660868b4e8c47 0x148242dc5dd136d) (w 0x218e08b81470cb6 0x1f063e0830f1831 0x20fa432c3a91831 0x20fa435cab10c4e)))) (q (q (q (w 0x1f1a23fcb8308fe 0x7c473486f803e 0x21f630989a090e3 0x170243fc2b51901) (w 0x1df2442c2230492 0x19b42a5477d9046 0x216c2fa86510bbe 0xff421946518d4a)) (q (w 0xc9c173865b0b42 0x196c3f5466d8246 0x19b419383290d1a 0x1bcc1e9466d8246) (w 0x94a379c1df03e2 0x38c2ff8133006e 0x19c432f85090b1a 0x27ec25183ff0886))) (q (q (w 0x134426b84010136 0x2e3c5a885110dfe 0xb9c19380fd023e 0x1d9c377891f05ee) (w 0x2dd43ad8ac110f6 0x27a45c7425383aa 0x2bb428484d10cb6 0x1a1414a86610c92)) (q (w 0x1a3416885c707a2 0x31bc12980f51a86 0x271c379857d08de 0x7542b38b750ebe) (w 0x23a446f88dd11de 0x235c46c88f10f8e 0x7c47287ed11c6 0x19443368a770a9a)))))))) (q (q (q (q (q (q (q (w 0x156c48f86a70bc2 0xb5429d42538d4a 0x7c41e983d70736 0x82c57445e183be) (w 0x101c0228b528ca3 0x2e3c2888207081e 0x612203c0fd023e 0x35c411781bb0012)) (q (w 0x308c46e84070652 0x1d6c25f861510f6 0x149c2c3846f1936 0x192446f8baf094a) (w 0x218447286a70ca6 0x239c47488d911c6 0xdec40988f10ae6 0x350c16883d1052a))) (q (q (w 0xb9c328891f003e 0xa6c35285e115ce 0xf4414a85770ab6 0x7c4728d4305a2) (w 0x143457382e70ca2 0xa6c48f82530bc2 0x130437f42538ab6 0x144420084a30136)) (q (w 0x13fc28c854a880f 0x17d464685df105a 0x103e2cc885b0bba 0xba2129c2530989) (w 0x14b44ac44c18c26 0x138c4ab45e19002 0xad42b9833289c7 0x1f1c474881311d6)))) (q (q (q (w 0x105a199c01f11e2 0x23c447488eb03aa 0x1a94437801f0fda 0x8f419481231176) (w 0x77c1eb8bd10492 0x105e14d82530ab6 0x19b646e87b711b5 0x19c63f6852d11b9)) (q (w 0x23ac47782b50981 0x13063f687c711d2 0x105c28686a50665 0x1304478425384a6) (w 0x10143e086948667 0x1f8443f89aa882f 0x94e12984c48983 0x6e40b383490dfd))) (q (q (w 0x140c2604685836a 0x47c37f45039356 0x85a342c91f0d0a 0x1a141eb81f105a6) (w 0x6860f281a10ba2 0x1b0427a85e30a95 0x178e1738c330d2a 0x204c47486130bd5)) (q (w 0x7c3f688f111d6 0x1a9409185e314ee 0xc041878ae7064e 0xb3c16b83a905ce) (w 0xa6c1e983d706f6 0x156c12981a103ca 0x178e08f8bc884a7 0x6e2129c2530989))))) (q (q (q (q (w 0x309a047c08f0246 0x102311c623047a 0x28b20a8c1510ed6 0x15246318c270c46) (w 0x2a941f683f102a2 0xca41a486ff05ce 0x6e402c891f064e 0x5460f18111036a)) (q (w 0xfb42b080410291 0x1bfc68282f50606 0x1642ea83270692 0x78c08881b50372) (w 0x1a9c0c2414982a2 0x68648f81a102a3 0x6e402c85d50e45 0x52408781a1036a))) (q (q (w 0x4440da81b900b2 0x156c14d825303c6 0x52600f8a2a821f 0x6862ad81df0b62) (w 0x3dc1cd801f1a85 0xcf40b381b700a2 0x77c2d88343068a 0x23a40ea8cf884a7)) (q (w 0x23c43e388df11b6 0xd14352801f0fda 0x1fc0da816b15de 0x68408f81df0372) (w 0x6862ad810f04a6 0x7c129c8450fd9 0xc0e08c814885eb 0x195c5aa850907fd)))) (q (q (q (w 0x19842e089ff0c96 0x1efc34586890b8e 0x15f42c2875f138e 0xcb435383b505e6) (w 0x29dc1e681a10a1a 0x43c1a283470a9a 0x1af40c5813a8a93 0x237c37787ad026a)) (q (w 0x1d743f688f11026 0x161400f84430ece 0xbcc0098611052e 0x152435383b50aee) (w 0x14341a1833d065a 0xd1453b83cd0342 0xa5e00a810f068e 0xd14352801f0665))) (q (q (w 0xa5c199c10f068e 0x6bc0d580f50606 0x3f40918119063e 0xd140d0833d0ab6) (w 0x30744134297821e 0x1e7a181c8e9134a 0x9642248107085a 0x17ec2fc81350272)) (q (w 0x197c284858d01c6 0x31c1778aed09be 0x28ac46f846f0cc6 0x218446b88d911e2) (w 0xc0c2fb801f0fda 0x192c32284a50c22 0x1a2c34485c70cc2 0x2b044e387bf0b46)))))) (q (q (q (q (q (w 0x1d9c3ad875f0dde 0x143453b854d0b0a 0x38e2be82f3076a 0x149421985bd0f71) (w 0x1394632832b020f 0x1a9c0718aa505de 0x6841a38345065a 0x1a9414b810f079a)) (q (w 0xcac177814881c7 0xd0c14d80e3045e 0x38e1998297021e 0x2bb40dd814b0a11) (w 0x7c46f846f0136 0x1a242e386610c96 0x1d7c4e387bf0d16 0xed4179857d0b0a))) (q (q (w 0x1434196855b0d4e 0x3d400a8297079a 0xcf40d080e30022 0xd1c2a68a770d4a) (w 0x206a071c10f068a 0x52e40f882704ae 0x26944b782571295 0x1d6c560814b06ae)) (q (w 0x38a0a5c75d0f5a 0xccc087855b00ea 0x152432d8a2681c7 0x68400580f5001e) (w 0xcac087833d068a 0x156c071811f0456 0x5440dd40f58666 0x28600580090142)))) (q (q (q (w 0x23743368a850a51 0x30440a54151803e 0x149c26d846f139a 0x140423585230a4a) (w 0x1a9c23c82f3030a 0x143435280a102a2 0x3d417a800b0012 0x156c1e680e3023e)) (q (w 0xd0c1a38345065a 0xf52050c1a1021e 0x14ec071c2d10f36 0x271c3df868b0b8e) (w 0xbcc53b85850ebe 0x31ec00580a881eb 0x6d40dc8059030a 0xa6c35380f50246))) (q (q (w 0xd1c19e832d0ab6 0xd140d0850d0686 0x52e19980a1021e 0x3d628686a701e9) (w 0x546005822f0ea1 0x6d40dc80590309 0xcb407a81230d4e 0x6841a38345067a)) (q (w 0xd0c050814b02a2 0xbd414d855b021e 0xd1c1a2832d0296 0x1b0c29d40a1821e) (w 0x271c34587be81eb 0x192425285810ebe 0xbcc07182950b8e 0xcb453b80f515a2))))) (q (q (q (q (w 0x38a07ac2d717d6 0x1d4400b85250e62 0x3d4091808f09ca 0xcf416b83b50d4e) (w 0x43c1a18347068a 0x5e2ad80a103ca 0x7fc361818d0be1 0xd1c19e85b10ba2)) (q (w 0x3d60f285e30686 0x10a0a5c1771909 0x10e05f80c3087a 0x46418f81ff0be1) (w 0x237c6ad8ad6817f 0x1fc00f88eb11d2 0x2ac0d380bf0372 0x1a9c17981e50bc6))) (q (q (w 0x1a942ad80a101ea 0xd1453b8343002e 0x326a05fc10f068e 0x1fcc0e6861306f6) (w 0x23c4475881311d2 0x17c400f81f50fda 0x2fc04581b9063e 0x7941a2833d14ee)) (q (w 0x1a942ad80a101ea 0x43c1a38343002e 0x31940838750802f 0x48c04782ef09ca) (w 0x43c1a38345002e 0x5e2ad80a103ca 0x14c02182cf0a75 0x5440a4808b036e)))) (q (q (q (w 0x2840f285e3002e 0xd1419e855b0536 0x5e262810f0686 0x81a021c39b1519) (w 0x14e08c831f153a 0xd1c42786ad081d 0x28608c8722811f 0x256c2e38c0f0a21)) (q (w 0x271c3ad887b0d16 0x2fe4d685850ebe 0x256a07ac4eb0fb9 0x18c14e80f5080e) (w 0xde410c82b104a2 0xb8c1c5832507a2 0x1d6c43d87670e1e 0x6ac08c80fd0b0a))) (q (q (w 0x23c53b811f0142 0x1abc0ef82f303c6 0xa6c00b86a9037a 0x1aa441e81b10ab6) (w 0xf9a083c0171a16 0x1aa46858107131a 0x9942304107802e 0xc6c0dd83790152)) (q (w 0x2a61b1842f192e 0xa2c32285c70229 0x43e175817506f2 0x1c8c0bc809b0375) (w 0x6ea054c5990152 0x8ac689832b06ea 0x45408780a8822b 0x2fc1da80fd0362))))))) (q (q (q (q (q (q (w 0xcb419e83c9079a 0x16143af89c7020e 0x78c04781bd14ee 0x1aa43568599107a) (w 0x5c35782f30536 0x10ca05fc55b03be 0xf9c17583fd09da 0x1d43578d0b064e)) (q (w 0x78c04780bf0246 0xa6c00b855b0d52 0x41e33e8510817f 0x255c4a68677126d) (w 0x3d408387cf103a 0x3d62c2875b10f6 0x1bf2083c123032d 0x7c1e0410f803e))) (q (q (w 0x54600a83c68293 0x17420c6c50b06d5 0xd040d2419783ba 0x1f606b807c8343) (w 0x108203cc21100f1 0xed42bb41a589c2 0x95e09188c8840f 0x11a12cc1f304e9)) (q (w 0x47c029404783aa 0x9d61a3840480a7 0x189a14bc01f192d 0x2ac434142d79562) (w 0x44e1da811285eb 0x1e20a8c01902a1 0x20a4427407983be 0x2fa047c347011e)))) (q (q (q (w 0x6c205fc55b03ca 0x2f5441e8303867a 0x1d1c1e943338d52 0x2f54354883d0666) (w 0x20ca05fc017017e 0x342c1e8837905aa 0x358437582068667 0x18bc19983cb06d2)) (q (w 0x3d4570806308ae 0x1ab435782f30142 0x77c0de80bf1a16 0x1aa40478a7703ca) (w 0x3f40f1829b002e 0x156c08f81ab035e 0x81c14581b081eb 0xf341e4831d06f2))) (q (q (w 0x6ac07a8343067a 0x5c354808f017e 0x65207ac55b0536 0xfd4348419581ce) (w 0x12dc58289648667 0x1f743d7808706af 0xd8e179894712b6 0xf441a482d5045d)) (q (w 0xc9c1ba83690376 0xd5c3d7436b8652 0xd5e4ad87dd128e 0xd5a1e0c09b0e45) (w 0xde403f82eb1a06 0x2c7c19543578376 0xdd41b1872308d2 0xd5c0d6817902ea))))) (q (q (q (q (w 0x81c0d8862b0516 0xd0c19e83cd0792 0x16143ad8a8306d6 0x3d435686af05e6) (w 0x1aa404780bf14ee 0x77c0de829b002e 0x23e2ad81e303ca 0x23c091807506d5)) (q (w 0xa6c2ad8017017e 0xe2c16a81b0811f 0x2fe5ea83d307ae 0x1aa405f83430605) (w 0x23e00b808f17aa 0x15740da840d0371 0x3d608f80a0817f 0xb5608f811903f5))) (q (q (w 0xd5e35e887d134d 0xd8e3ef84bd0b15 0x2c3c31e85c91329 0x269c1b1c36309fa) (w 0xd5c1bd83d10562 0x1d843ae86d70f5a 0xbcc53b85850a06 0x1fd4121884086af)) (q (w 0xd5c20b8831041a 0x78c0f281df037a 0xa6c2ad808f0d52 0xd5e00b86af0d5a) (w 0xe2c0a682230361 0x12443bd436b871a 0x18ec2e385bf0802 0x12dc4a243c78c7a)))) (q (q (q (w 0x15b41e387db133e 0x6ec03f83c107fb 0x8ac1cc83790642 0x221416c85f1050a) (w 0x1b5c1b583d10562 0x1d6c3b0896b1506 0x7940de8a770b0a 0x1ab4354859903c6)) (q (w 0xdae0ef86af05e6 0x18e41e0c6130fb1 0x1d8436b89a710fe 0xf02202c5850982) (w 0x18f431c83c1897a 0x161c1e086b6880f 0x1e4c3c58a210f5a 0x17845d78661080e))) (q (q (w 0x6f42028527100e 0x1ab435481e303ca 0x5c35782f3011e 0x4a1e0c55b03be) (w 0xac46218c190716 0x78c48780f50782 0x171c3568599172a 0x1aa41ab836b082e)) (q (w 0x156c0f2808f002e 0x26c1fe43c18536 0x1b5c20389690e4e 0x13043ad87611506) (w 0x126a1fec07f0b0a 0x19ec0c383f9157e 0x149c2f08baf0e66 0x16ec62182b107fa)))))) (q (q (q (q (q (w 0x4541f382e305d6 0xf040dd83270652 0xdac48784170b8e 0x16640f181e5037a) (w 0xa6c04786a90d5a 0x77c00b86af05e6 0xc9a08ac3570ab6 0x156c08a81ab06ea)) (q (w 0xad43ee4115802e 0x1d8436b8363030f 0x29dc4d383578a06 0x1fc128829c86c7) (w 0x5d40c381bb06f2 0xc6c11580a9134e 0xd8c2f88219063e 0x1d9c0d8870f0426))) (q (q (w 0x1abc2cc82f30a0a 0xd1c1e48a770d5a 0x1aa408a8343067a 0x6f40ef81e503c6) (w 0x23c00b855b0536 0x2f441c581588153 0x5c14d83d307ae 0x28208ac0a9011e)) (q (w 0x178c0db81b50116 0x5e40ba87228117 0x61e2f1808b02b3 0x4541e9836f0115) (w 0x22e05480170ab6 0x22a08ac1790e45 0x6d2045c0170d52 0x17c418f822b02b2)))) (q (q (q (w 0xbcc28289a706ae 0x5662cc8a770a1a 0x3dc1ea828f05b1 0xd0c0b4838f0b62) (w 0xa6c0ac8345067a 0xd141a38343011e 0x5c05486af0116 0x5c2ad81870ab6)) (q (w 0x1aa400b86ad0152 0xf1c4a2408b802e 0xac411e8491045e 0xda41b983d10802) (w 0x1d6c3b08a830dae 0x26c2b6807f0b32 0xc9c175834903f2 0x142c0a881230652))) (q (q (w 0x1402054c1e50e22 0x7e404d80a90d5e 0x142c0a887110692 0xca40f181e5037a) (w 0x2a6091832705d6 0x6b40be89f50319 0x1ab405440f78246 0xca419382eb01ee)) (q (w 0x16ec1b940a98246 0xbac054841705ae 0x48c193832905c6 0x156c14d807503ca) (w 0x2fc045808f002e 0x156c0458123002e 0x118200bc0170d52 0x1a8c00b408b8516))))) (q (q (q (q (w 0x23ac51a87c6811f 0x2fe2e48c808153 0x23c26240f7856a 0x1f1c0ea87ec811f) (w 0x61e1698a3082b3 0x5e00b869d011d 0x11e410683430ae9 0x17541a48aa4811f)) (q (w 0x48c0da81b900b2 0xa763098976851f 0x237215ac01712f5 0x15ac4094357927a) (w 0xbac17d436391be 0xdae1a181b085f7 0x21521b7c38d0e8d 0x85c0cd800d0026))) (q (q (w 0x2ac433f838b0fea 0x9d2146c28d068e 0x25921b9c20d0492 0x5c47043c18812) (w 0x7c15a86a9078f 0x101616188ae87fb 0x94203c21b0299 0xff420283d1041a)) (q (w 0xdc453e44058686 0xa7c13482d50646 0xc841bc440d87c6 0x276c49a8179081f) (w 0x10341578399044a 0x6ea206c489014a 0xa8407a832306e2 0x103a150c29f04d2)))) (q (q (q (w 0xabc11289350356 0x21dc03f84b68647 0x27c439886d0e5e 0xe6419180990b1e) (w 0xf340de840d0542 0xa860ef82f3098a 0xde41f782eb03f9 0x2640d6809f00ee)) (q (w 0xc0c262825f0556 0x9420282a107a2 0x1de0ef81e507fa 0xa8617182bd0361) (w 0x15b44de8085128d 0x2b8407e897b0fba 0x1d3c030832700b2 0xe641bc815502fe))) (q (q (w 0xbcc16482a10dca 0x6f400f88ed004e 0x2b2c193417f879a 0x20cc3728399064a) (w 0x23c430988ea8543 0xa8400f80a911d2 0x79c53b82b112f6 0xaf41e682c902fe)) (q (w 0x2a0c2bd40a9837a 0x12bc3ad896b12b6 0x25ec4a38585134e 0x97c155807f012e) (w 0x29dc26282f3037a 0x5fe1a281ed0606 0x1f744d38b031331 0x36606c868a8543))))))))) (q (q (q (q (q (q (q (q (w 0xc8e2bf875f138e 0xa8615087430e72 0x5fc0f489ad12f6 0xf44196834514ee) (w 0x10140de80770152 0x131203bc3fd004a 0x166410780770d5e 0x1de1fe8025080a)) (q (w 0x239c3e380bf11c1 0x2382054c01f11d6 0x2a405fc8dd0a56 0x1ab4262417f803e) (w 0x6c203bc077081b 0x184c64d440f871a 0x23ac47088130a56 0x7c47488dd11e2))) (q (q (w 0x7c1b788ec882f 0x89c180814c8843 0x1dc2028420829b 0xe2c1c6888280ef) (w 0x2a74340440588ee 0x6b41bc4421844e 0xa2c15482ab0636 0xcf410383b5110e)) (q (w 0x10ce0818a7f0596 0x15c4bd443d915e 0x192c35785c705e6 0xed444386dd0176) (w 0x1f5c165832d067a 0xff421e87cb03da 0x29dc03b8103037a 0x22c4219802888d3)))) (q (q (q (w 0x11a603b83fd08d2 0xd140f18a7f0f95 0xde44978bc488d7 0xaa4234831b05f6) (w 0x81c1da88870516 0x1f2c53f82cb067a 0x1dc2358103087a 0x282a21ec4c507fa)) (q (w 0x271c4578a7f1612 0x11a64bd85850ebe 0xaa4237c25f110d 0x29fc11382cb067a) (w 0x11a224dc9911162 0x11a60de81df05e6 0xcf415483b508dd 0x1f2c53f82270596))) (q (q (w 0x1abc2cc849b08d2 0x11ac53b81030d5a 0x11a603b843d07fa 0x19242e28497085d) (w 0x221c14583a71a26 0xcf415482ad076a 0x11dc53f82270596 0xff4081843d08d2)) (q (w 0x101c060410380ee 0x1dc1fe88af076a 0x40c1c583cb0792 0xe961d28206887b) (w 0x238440985eb0fd9 0x1844234c01f11e2 0x29dc1e5837b040e 0x40c1e4843d15d6))))) (q (q (q (q (w 0x101c443446b80ee 0xed423583970736 0x10f423b814d0796 0x1dc08183c907fa) (w 0x40c0f180288207 0xc0c1e9407780ee 0xb0c1b782bd0586 0xf5c1c6836a8207)) (q (w 0x40e08187f107aa 0x920a6c2c30e8d 0x40e1fe80770206 0x7d416f833d07a5) (w 0xaf4161820f0b4a 0x40e08184c483eb 0x4ba181c09d083d 0x1fc4261412f880a))) (q (q (w 0x4be407812f0596 0x2f541ea8a1f08ed 0x40c097821305a2 0x5fa03bc3fd00ee) (w 0x11dc16482b1037a 0x12541fe80770d52 0xc92081c0770d52 0x40c10782270cb2)) (q (w 0x1aa423b83cd0586 0x204a081c3fd00ee 0x17240f4868b073e 0x23ac47088e704a6) (w 0x5fe47781bd11e2 0xcb41a28a77003e 0x1dc08186a907a2 0x236c10d881885a3)))) (q (q (q (w 0xe5c1cd8a73163a 0x23641bd841711c2 0x23a447588f10c26 0x239c1ab85c9003e) (w 0x6f400f88ef11d6 0x1aa423b86a50206 0xb441e4807707fa 0x7c20b88ee86d7)) (q (w 0xb441bd836b03ce 0x6f403b86a90d4a 0x58417e801c83cf 0x4dc3d08b2d0a22) (w 0x271c3a281a9026a 0x1e143bf86fb0dde 0x23a446f86130bf6 0x235c43087ed06ae))) (q (q (w 0x237447888eb11c6 0x31c00f802711de 0x3f426e80530252 0x83c2c686590656) (w 0xcb41a2834304f6 0x1fc340825104ee 0xab454e82a901a2 0x40c0f382270d4e)) (q (w 0x1aa423b86a5037a 0x293200ec07707fa 0x1eb43e38b0b0592 0x16145bf875d097a) (w 0x184c35388df0ace 0x2c72029c6a511d2 0x150440987f10736 0x73401382c9030e)))))) (q (q (q (q (q (w 0x238402981c102b2 0x7423b88e70b92 0x1fb447588f111de 0x1dc354801f06ae) (w 0xa1c58e405387fa 0x1fc41ea82a90686 0x14c0fa82270d02 0x1aa423b801f11b2)) (q (w 0x14e00e83fd00ee 0x89c1ea80d11a7d 0xfd43b4410383ea 0x197c35384e91716) (w 0xb9c186885918e6 0xb2416183d3061e 0xaf429d834507ae 0x14c1a283d70586))) (q (q (w 0x1a9400e81030b2a 0x1dc1fe86a908ee 0x2bac4c983a4803b 0x236a029c2cb14fe) (w 0x2943e388e10cee 0x23a440988df03ca 0x31ac03f801f0052 0x221c103828b0556)) (q (w 0xed4029833d0686 0x90c34341598596 0x10a0b0cd61074a 0xb2c0b081590a1e) (w 0xff435484770d4e 0x10e03b801d0d4a 0x56616a86991ac9 0xab426e82dd0655)))) (q (q (q (w 0x23820c3c2cb044e 0xa202bc8ef00ae 0x2a74068827702b2 0x11dc16582270552) (w 0x1a941fe80430d52 0x58200ec077003a 0xb2c53f80530736 0x10e35286a908ee)) (q (w 0x1aa403bc2b5115d 0x89404c818c8383 0x1d4175832901de 0x142c0a88123020e) (w 0x79e10d81b0831b 0x7d60e0818d0039 0x9ee1f083f11739 0x5c437f80950a9e))) (q (q (w 0xc94151829f06f2 0x20cc50d83270756 0xb0c16483cb03da 0xdb428f81ec812b) (w 0x1abc04a83d1071e 0x5c4391409584e2 0xeac192829f06f2 0xf2c0f688331436)) (q (w 0xb4613882c30592 0x1c9c093c613024d 0x1ca43978a290fce 0x86c153821d011a) (w 0xdec175883306ce 0x1104093877c843b 0x86c22c88910f0e 0x25ec1bd821d064a))))) (q (q (q (q (w 0x1f92093c38f0716 0x268c3fe8b0b141e 0x49c4be89b11352 0xf441bd838f03da) (w 0x7d400e809505a2 0x2560de81c104e2 0x2541e9814d07ad 0x280a04ac1c104e2)) (q (w 0x1e1c22085070a72 0xd4c2098a5308b2 0xa6c1e182b1057a 0x49e1a1833d065a) (w 0x28c154831f1501 0x18b402d414d9556 0x89418f8279014e 0xbec0a682a90d5e))) (q (q (w 0xd0c19e850b03da 0x97c155821307aa 0x15443578be880b7 0x18b41f983f90846) (w 0x25c05a80910532 0x6c412f82ab00b6 0x49c1a1833d07aa 0x2541a1833d081e)) (q (w 0x1aa40fa81c1003a 0xbb403b405b8d5a 0x7402d8345028e 0x24413881e68123) (w 0xbb408b832905c6 0x7402d8345028e 0xaf4161853a80b7 0x25602d84c48123)))) (q (q (q (w 0x11da04bc0751529 0x335205ac01f078e 0xc94194812501a2 0x2382092c8d90436) (w 0x1fb423481278a72 0x1a9c1b1414d803e 0xe6c0a641c18d7a 0xf441bd8125163a)) (q (w 0x23c447486130122 0x7402d80b5003e 0x1f1c17488e0824b 0x184c0a6c2b10592) (w 0x13443a68bda83cf 0x204c0e0865f0f56 0xf441bd8397061e 0x41c46f802703ce))) (q (q (w 0x1fb409282e70d4e 0x23a430980950b2a 0x16c05a801f11e2 0x12f436c4125803a) (w 0x1f1c47087b50ae6 0x7ac1bd88130382 0xf5c1e883cf037a 0x244112821b03fa)) (q (w 0x51c3b6832905de 0x184c05a8125022e 0x239447888d911d2 0x25402d801d003e) (w 0x79e00f88ea824b 0x25a092c05b024a 0xcf402d801d0122 0x1fa40bf4091824a))))))) (q (q (q (q (q (q (w 0x25e1a2832d11c2 0xf541bd839b0381 0x184c0488095012e 0x4941a1833d163a) (w 0x49c345409180b6 0x1fb404887b1138e 0x4941a2832d00b6 0x23a2048c01f0b92)) (q (w 0x24602d8091003e 0x24404bc01f11e1 0x79c02d887100b6 0x16e02d849500b6) (w 0x16e02d86a50129 0xf42048c20d0d7d 0x9204ac39b057a 0x22143404125856a))) (q (q (w 0x89c1078a9d0686 0x16c356859900ee 0x5fe1a18560824f 0x2382093c1270989) (w 0x7c47041c1876e 0x70600b81c083d7 0x17c20fac6a90169 0xc9434086590586)) (q (w 0x4920fec227153a 0xb0c340421383ea 0x344412421d8686 0x7f41958103079a) (w 0x49c2c986590d52 0x89c54e821d041e 0x16e02d801d0426 0x40e10683430ca1)))) (q (q (q (w 0x2f5203bc1f500ed 0xd0c44380c10866 0xed40a88583067a 0x142c03b80290596) (w 0x1862093c05b003a 0x294155805f0c0a 0x27fc50084c914fa 0x48c0f2808f0c96)) (q (w 0x2ec32541518596 0xc7c15581ed011e 0x14c2b8828b068a 0x40c103815102c2) (w 0x23439140538596 0x8941d5814703da 0xaa4155863f067a 0x14c3128605110e))) (q (q (w 0x40c1038151076a 0x7403b81270596 0x13643b9405380b6 0x192c50083ff0992) (w 0xaac18f8a71011e 0x254145862b0ae2 0xed435881610b9e 0xd0c048408f8596)) (q (w 0x18943b888868207 0xed402981e9011e 0x740938103040e 0x14e02d80770596) (w 0x81c0298c6b025d 0xb2c14d81270206 0x197a029c05b00ee 0x28041ff84db0f22))))) (q (q (q (q (w 0xc6c53884790c96 0x173c3158571063e 0x10c2ca81610686 0x7402986a50d52) (w 0x1dc16583b50536 0x48c233404380b6 0xe9c6808d13014e 0x29c2728c5c80a7)) (q (w 0x14c0c3815903f6 0xa1c32483d50176 0x221c045825f04c6 0x874340833d068a) (w 0xaa454e82ad01a2 0xb2c1da8043044e 0x7600e805b00ee 0x34a443640438d46))) (q (q (w 0x1c9c38f872d10ee 0x16e4fc8b8280a7 0x2552021c0430989 0x1f1a03bc52b0c42) (w 0x2fc477408b950e 0x7434e8042811f 0x1b9c51287a8803b 0xeaa021c15f0ad2)) (q (w 0x1d414740bb85d6 0x14e3098052817f 0x49e1f683e504f5 0xeaa097c21b01a1) (w 0x2342d9414785de 0x22bc1d8890882a3 0x1f9a0afc01d02b3 0x20ea0b0c8670672)))) (q (q (q (w 0x1f220c3c7cd0fa2 0xec4481890701ee 0x7d6120822e81ef 0x32120eac1d50f91) (w 0xce440141fd82ea 0xc841ca8378840f 0x21e457e82af05b6 0x7bc0bc809904d2)) (q (w 0x2640bc81bb036e 0x29dc00e82a102c2 0x3620b0c6af02be 0x16143af89c7040e) (w 0x6dc0ee890905e6 0x1abc08a89a714ee 0x57c00e81610126 0x4561d9890881b3))) (q (q (w 0x7406c8161804e 0x1f7419189a681b3 0x5d419681bb0126 0x9c06c88370232) (w 0x57c53b801d022a 0x35440ec858e81b3 0x83e0eb87e6840f 0x81c0db817906b2)) (q (w 0x61c0fe8187037a 0x57c00e80d9037a 0x75c3f640d9898a 0x2c4c5a241fd91aa) (w 0x1aa406c424185da 0x159c35388de84f3 0x1fb419c85c900ae 0x235447888eb11ce)))))) (q (q (q (q (q (w 0x321213dc01d003e 0x9e413d428f83ba 0x7f213cc0d914ee 0x36413c86a9003e) (w 0x6340b040d9803a 0x1aa406c801d02be 0x1fa40fe827a81b3 0x364262801d003e)) (q (w 0x2dbc07b88ae81b3 0x1c0a07bca9b02f2 0x44406780f7106e 0x16438140f79536) (w 0x6f453181b9036a 0x3de54d811101ee 0x44404c89350651 0x14c397415f819e))) (q (q (w 0x9c0af8a290916 0x33c55a89090766 0x57c01340538d5a 0x14c48387270766) (w 0x36407b80cf156a 0x81c0dc4053803a 0x584103c1bd0222 0x3dc02980cf156a)) (q (w 0x1da029c0d9003a 0x1abc5f089f71696 0xacc04d84fb0ada 0x2dbc0dd81db01f2) (w 0x7d40bc876b029e 0xca438182e3045e 0x149c0678ab5064e 0x22b203bca9b0222)))) (q (q (q (w 0x1de03b89070762 0x2ad40c6815f1229 0x14ac03b8161019e 0x14e06c801d00a6) (w 0x1de44089251585 0x14a07bc1171501 0x24c5b540538d52 0x45e02984c481f3)) (q (w 0x53e2b38c030cd5 0x2a63e382bb0151 0x44448f80f9040e 0x235447583b3004e) (w 0x7400f835d019e 0x57e08b805301b2 0x14ac2fb80cf10c5 0x14c08b815f0a4e))) (q (q (w 0x2c4c618405381b2 0x45e351805281b3 0x44441b8a6f1229 0x6342958a77019e) (w 0x217c0b2884c82bf 0x7ec16a827714fa 0xab415782bf00c6 0x2c6c2008ca90432)) (q (w 0x129425788db188e 0x94c02b8b650126 0x172446c87ed0672 0xecc013801f11ce) (w 0x44407c80a880af 0xecc013835d00ae 0x7400f811711aa 0x1f1c15d8ba080af))))) (q (q (q (q (w 0x33c088892d01f2 0x7c29387e9011e 0x204a054c3b3004e 0x744056820702ca) (w 0x2a402b81bd03fa 0xd7446a83b3004e 0x15e00f801d022e 0x7c02b86a311d5)) (q (w 0x5b43ce405380a6 0xd6441d81bf102a 0x2a6088877680af 0x45e0ba81690e51) (w 0x2b45a181d50fdd 0x2a40da41bf837a 0x1fba054c7e70e3a 0x6e440a8111039a))) (q (q (w 0x73602c81bd02ce 0x2a920eac7991075 0x1f8a0fac1770e6a 0x1f9a0fec1670222) (w 0x4b41b040f781ee 0x3dc37f82050412 0x202207bc50b024e 0x4b60ea81d1038e)) (q (w 0x75642981c71211 0x1c72054c1d70151 0x15c0b68205838e 0x814433416d825a) (w 0x219c103820e840b 0x82635489ac840f 0x7448583ad11dd 0x1c42029c0530412)))) (q (q (q (w 0x46453e42098132 0xc240a28360841f 0x319419580e10436 0x47417784e5028e) (w 0x197c34e8544828b 0x94e1d888ae828f 0x29742c8811103dd 0x94a13cc26914de)) (q (w 0x9e600e82790d52 0x1f0c204844d1921 0x1e3c455889f113a 0x2b213dc3b11152) (w 0xe4c0d840ad83b6 0x21e403186c70582 0x9e404d8ae104a6 0x14c00e86a91212))) (q (q (w 0x16a4264864283b7 0x4c1fb83fb0b4e 0x21e41c98afd0582 0x76c13d82690132) (w 0x1aa44848279032e 0x76e3568053003a 0x2bf41c982c10fa9 0x94e134809910f2)) (q (w 0x76c12983b11141 0x14c00e890904f2 0x76e35488530d52 0x13b41fa84f507d5) (w 0x48c04d82411a22 0x214c00887110412 0x4520edc6a903b6 0x76e0ed86a9003a)))))))) (q (q (q (q (q (q (w 0x284a120c06318b1 0xbac06c4253811a 0x7454d87030232 0x20dc39140d983b6) (w 0x6ec04981ef019e 0x45401380a1036a 0x12c42bd4115803a 0x24c4ad89470fba)) (q (w 0x6ec53e8a8300fe 0x9c2c280a10eb6 0x1fc54340a18766 0x6ec3a1894b114e) (w 0x28a408c828f041e 0x454050856712be 0x7448483b3004e 0x24241d9802702be))) (q (q (w 0x3640ed86a3003a 0xde414f83a48143 0xecc5bc86a3060e 0x9c10d80cf0b5a) (w 0x63461882eb0176 0x7405080f7023a 0x1ab402980d903b6 0x286354896b0d52)) (q (w 0x2841ae40bb898a 0xb1c23040d9803a 0xc8415782ad1aca 0x1344330865f05ce) (w 0x1fb45c78339009a 0x4442fb808f01fa 0x9c104809914da 0x235400880150766)))) (q (q (q (w 0x74478856711ca 0x36400f869d0b2a 0x1a9405d80a100a6 0xb1c097404d8176) (w 0x24c204808a811f 0x4640dd88db00fe 0x17dc1d98027041e 0x23544738a2b028a)) (q (w 0x36405d801f003a 0x3da045c0a1009a 0x14ac0454115828a 0x36405d81150bee) (w 0x136050801d009a 0x22e163821b0551 0x284026801f11bd 0x2860d7827e809b))) (q (q (w 0x2e4205dc6af0099 0x2ec26240d981be 0x1f1c07e80d28177 0x13435380ba81a7) (w 0x740bc8a9a809b 0x1c0c0ba8a9a8177 0x13405d804d003a 0x58205dc01d06ba)) (q (w 0x37e026801d02f2 0x37c391817502c1 0x235206fc04d003a 0x131208ac01f033e) (w 0x16457040df81be 0x5ec0fa412f80c2 0x1aa406f41458a16 0x94c097829682bf))))) (q (q (q (q (w 0x454515816700be 0xfe40784161803e 0xcb44fe89d707ea 0x197c19386610b56) (w 0x58406d80d501ba 0x17dc295835d0d3a 0x37c0268053003a 0x41a078c15f0b2a)) (q (w 0x2fbc08a851505ce 0x13407b805f011e 0x37c05d80f1024e 0x2ee00e815f00a6) (w 0x37463281470755 0x13407880bb01b6 0x37c352859501be 0x4440eb86e0809b))) (q (q (w 0x6f454d81bf036a 0x7640eb87ba8177 0x6fc0888b4301bb 0x3c60ea80df837a) (w 0x6f407881b503a9 0x3c600e804d0e46 0x740788c8503a9 0x1c0a078c04d037a)) (q (w 0x6f454d80bb190a 0x37c05488668177 0x6f40d38c85036a 0x5e40e881168153) (w 0x75c0fe405780ae 0x1640e681b903a2 0x37e3918059837a 0x59448481d11055)))) (q (q (q (w 0x3c400e804d01be 0x4b40b8816c81bf 0x7406f81d481ef 0x7405d40df809a) (w 0x15c1ae40bb809a 0x7405d8a9b003a 0x7443944057809a 0x2a402c886702d6)) (q (w 0x81205dc1bd0296 0x358208bc17302de 0xf42f781d50d3a 0x94c0a88ac904c2) (w 0xb340c381bd011e 0x191a093c01d0386 0x15e41f9847b0bde 0xe8c0378295033a))) (q (q (w 0x137c10d833f00e2 0xbbc070832b064e 0x3b4078869d0d52 0xb340938205021a) (w 0x2a40c381c3025a 0x15c02681bd003a 0x73c3e4406f80a6 0x6e4049876f102a)) (q (w 0x16410380d502ca 0x3dc08a4059837a 0x13400e806f00b2 0x71c480405980ae) (w 0xf425a406f9096 0x23456480f30186 0xb3400a825300da 0x139c17780e0807b)))))) (q (q (q (w 0x81408680ed01be 0x15c0de8053007a 0x1bc09681c3030e 0x7402680590176) (w 0x16405d812d022e 0x125201ec01d009a 0x13601e89ad0d52 0x256a02bc5990b89)) (q (w 0x290c00940598d52 0x3a4395406d8452 0x184c03b406f8272 0x6000844680e3) (w 0x4d203bc3831615 0x39c01d40a981ce 0xbc201dc135026e 0x17da05dca07167e))) (q (q (w 0x72c40940c380b2 0x2f9c22a40df8fda 0x3b6406858681c3 0x3743fc81d30fa5) (w 0x3c623d848081bb 0x211a079c29d12f1 0x17a43a540f78772 0x12c45d1410d936e)) (w 0x12404186f0822b 0x1d3424785550f52 0x12c42c3875b1506 0x117889a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,106115153797167),(13,657604719695413264),(14,16644579511),(15,59),(17,127242025229758921382625287),(18,1135039060446134318),(19,1294366),(20,16174817438),(29,209530010094338696736556621852831749666599765115322385),(30,9150620989088540336225),(31,1002755310541218761608228102150),(33,279806791223248854758038175773),(35,36573843403002462444134417),(38,1117019163707097185),(39,124824321182498850242396171),(41,9150666050926625734753),(42,9187564022332975931565),(43,1089999768187879590),(44,14362828886),(45,8486331036855090684078),(51,16616688715103144019930474951534026758),(52,703177750965524787600633831443),(54,68915892971990466314748043),(55,4549733153368333559497584336828786951971872776),(56,579393721486876025016562384936),(57,12886425782),(58,14429921439),(59,114852565058373786924490781),(60,7121258451406152687760),(61,72543556027690973073178768),(62,6936818040514165268627),(69,1085468127255675049),(71,1085468127255666827),(72,8929061902373466005673),(74,869295894897729693),(75,16912957564),(80,58639654547858948816560266),(84,693273020434118520415205924886),(86,824246153520562329),(87,3167086949730206889318536343312767618132377617),(88,32245729222523133332246538967623317774013395386393),(90,106115355828398),(91,1491102),(92,7933036814229268979851),(93,7121280982050149761170),(95,118209782218911),(96,68915893012529460567990440),(97,1753174),(98,16241770654),(100,87421509361679),(103,1515673),(104,96768768655499),(105,30907613902407310180356840959578161184),(108,116010826260627),(110,83572547919905),(111,6862891440529069260833),(112,57495885677360311843117431786327105610),(113,1085495066498539680),(117,981886983818403975),(118,240188175867049786649616719886),(119,58639691477383589835980938),(120,132505983885488),(121,1080992561818869856),(122,1089971725809148042),(123,10603987003),(124,788217356233130129),(125,4624869764775942602002249773301894),(128,673463562802440916150167601159),(129,8929093428670369226921),(131,118209782366367),(133,12550848672),(134,616566985831226315848868618414),(135,1801475038944542750),(137,623997044324478254521815269548),(138,29319845682389374684356625),(139,1193221912967721508610925180425908607009390609),(144,1532000),(146,9298249016213786517678),(151,8486466158036507517062),(157,29319808829433623911571482),(158,13023865234634687766542),(160,7490215860775293337742),(161,32342344752912628822786065),(162,8080642278820653785222),(164,1751935443043467294),(166,3914965620700810976654905863258137),(167,37783211944481459865616416),(172,16241918126),(191,8929264569304701395113),(192,1139516820946280621),(193,14698364986),(198,968376736504209567),(199,13355924648408021327914),(202,703177749821795129833250037772),(203,87421711687819),(205,6789212565475876470904),(207,1294401),(208,1121523862846480534),(209,73450729886136926427553966),(210,9187568552321285021865),(216,133052987965608),(217,1121502421430018193),(224,106115355828271),(243,16107651184),(245,1523808),(248,869295895300268189),(252,873790146729820294),(253,873792345753075846),(255,124804368777350),(257,14905419600110310195234),(260,7932924206644854997131),(265,1135039060446208174),(267,107214464712872),(270,8523269566496677159081),(272,68915671629080378624761991),(276,8412584591307564245134),(278,8412557571359201657000),(279,1035923583082487942),(280,1035927981128999046),(282,927820695659610193),(284,1094498968359288949),(285,75264635363083714307678358),(288,114363102224523),(291,128104850071694),(293,29319698144468883111936022),(294,1040455771153162409),(295,299615645461891783585207615510),(298,12214288438),(299,69521167655635011876503686),(300,247606446115881703097323814922),(301,1026919682631073959),(302,10994736881380318609451),(307,12215238752),(309,12550848686),(311,1103483076057931942),(312,869297544769167533),(313,1053944579064430763),(314,76171514204269011489185972),(315,1053944578930204810),(319,58639654547857848767987850),(320,128106460790951),(324,1121502422705234089),(326,76171513983568989845381297),(328,37783101309053563100954672),(329,6899906541816393212058),(331,4746593926611233867846538387791904),(338,105565331259408),(346,133053860470831),(354,824254950418817166),(363,623997044361407791257462669479),(367,69823878667341090608521391),(368,1378133375302656018),(370,68915893003520062491336849),(377,138553096110173),(378,623997044361407791257462661287),(384,103916131229862),(385,8671005660219421614219),(389,896317493198766215),(409,117112015798416),(411,936862533691826311),(413,65591568229887283272237190),(420,101167351849095),(422,279805582297415733729370046486),(427,9150548933144977547322),(429,6789226075725204021383),(430,12886425774),(433,8043618171438351753274),(434,136903225057464),(441,76171514204247570341306537),(443,27808651514382943346966542),(446,1134992872366907451),(447,9187347846252058771629),(448,623997043402050974995499638963),(452,96768767647759),(457,6899906541816393212043),(460,6936818046012461760659),(462,309519165923766788373264859153),(464,1058442130840871051),(467,16242204843),(469,968375087236792467),(474,16175112368),(478,1040432681274720431),(480,8486484108109022879815),(497,113812541137055),(499,69823878640316744065187990),(510,12953509935),(513,3579060206902842753046),(514,869298643609649198),(518,1982699),(520,12027736546106405347334),(522,1121523315976560841),(526,1139516820879220912),(528,1040432681274704047),(530,9298280542513306992820),(535,8523413693231168536710),(536,8523364137141049614495),(538,1049465171377447046),(539,576949579437753854169768378502),(549,8412683685340961161351),(552,16241918134),(553,27808651527896491276943374),(554,12322906976431257542726),(556,1053941280395296874),(560,1026919682631098536),(561,1053962173398221003),(562,981897982156300426),(569,128452353245149422426865676),(571,12483674158),(575,599232499111769452597506064552),(577,1139547611231748280),(578,12483739822),(581,7637780809464249835658),(588,279798327856874156190974746638),(590,100067236249616),(597,932341341542989959),(603,264948488252807814147404341262),(604,12322906976431257542670),(605,2454431560583041301546289728946210),(610,1982650),(613,131955422773392),(614,75264635363083714307678375),(622,96768768532615),(624,253),(625,1053959970750283865),(630,1089990970819895442),(631,824246153319178382),(635,9187577558973266985127),(643,98967590600800),(649,27808651550416138681237526),(651,119861331779735),(653,279807093823638639888784769041),(663,117657945710681),(664,827014676003959742973000204302),(666,7158129430351393734795),(670,8412692696941886718105),(671,9187568539678377894089),(672,869298093987979409),(675,9187505488733100589209),(685,1294383),(690,240186967199489090454523478041),(694,1080977169931051089),(695,16711983320),(701,827014676888993628745944915982),(712,1085463728873529489),(714,15705358563),(715,16242229475),(716,16242262243),(717,7195099482442733838508),(718,29922832695026112912244742),(720,1026919683100868776),(727,788217906391629969),(731,106390084321065885076029457),(737,1121523314097201318),(748,13282196222757367775272),(749,13282196226605859799080),(751,9298244509318174679241),(757,37782916796574629366046745),(758,1080992019110232232),(762,1121530463808970936),(763,14362820694),(769,87421241901083),(771,130305752514731),(788,1121529912375124149),(791,1135037413930401964),(792,1080992019110232231),(795,1121502422235340957),(799,1085473625216540847),(810,134704335896755),(814,1049465169229701263),(820,1675405039931916340),(821,14020088509750865256508),(824,7896044216647773003834),(827,32342344752912628822712334),(828,36574175471427282584936465),(835,8633913992795529773222),(839,76473745663680668939780273),(848,626472924366146514227314466984),(858,9298280541963685331113),(860,1094475325906346131),(866,14351864145614343323654),(868,14499438098204019736582),(869,1338782645162543749576811622776838),(870,14315123789751604543522),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,37783396497491139636985912),(875,3481969),(877,1121528813870096557),(878,842269349196734606),(879,14647165183078376472610),(881,9998432544218889142278),(883,12987016787981905813536),(884,3547409),(887,3547417),(890,3350811),(891,3547421),(892,3121439),(895,7158165463545855164550),(896,12886327392),(898,34156139369260889183739936),(899,3285319),(901,163425616307353245215308726278),(902,3350827),(904,968374535870169230),(906,3547447),(907,13872496542762679066649),(908,69521130766643865874161798),(909,36272091504896278249619508),(912,3547457),(913,133050705985670),(914,981896882577301642),(915,1080944184179867760),(916,702641815480746012),(917,15052993570294320398402),(919,1053922586415644778),(921,34155991763780352463994912),(925,3481935),(926,3514703),(927,1053944579802652841),(928,1711502556964683868),(932,1121528813870317752),(933,616566985831122729758635704488),(934,3383643),(938,3514715),(940,100949254004974105169363023),(945,29319845722928921377816598),(946,1139516821147680944),(954,3481959),(960,32342381650910976496230442),(966,9298244509318241558704),(970,1121529913448792245),(975,2028448957264014187361744988487686),(977,1026919682966642856),(979,70730204160225930347012234),(980,12765628834750780792858),(982,3416445),(992,616568195125877223662843969680),(994,12215238816),(997,1135013220647682094),(1012,9150422813660022513722),(1016,106115020226720),(1032,8929075414271926919334),(1036,62569069330520607659778214),(1047,1089984369185792081),(1048,41875732786451682312077987517155360936),(1050,29319808829438021958082586),(1055,8929061902373466046630),(1057,869297544769200304),(1060,69520355917831526730317998),(1062,981886983817895994),(1067,119310837670039),(1068,828762948898070675),(1069,9187564043225643098295),(1074,5111783772597318875670584388583580),(1076,1490975),(1077,5111783787408652625982233968566452),(1083,80273610948704),(1084,842269899086880907),(1085,3383639),(1091,8412526042313250930856),(1115,255044967790932805512935505942),(1146,842264950210781318),(1166,1121502422369714342),(1167,1094475876803010707),(1178,6899834472126385078406),(1243,1121523865061171383),(1244,113813011112078),(1247,1117019159009239136),(1248,623994928445985477490598428826),(1251,3449209),(1261,52896666536813259746492494),(1265,127558852591715),(1266,68916778559838786648817806),(1267,309519165923762284772831928334),(1272,12483739713),(1285,1044962122311065775),(1290,932341340871843994),(1296,3514721),(1300,1134987379708313724),(1301,837749804301860922),(1303,76169447916704787734986908),(1306,34156139337730741036646417),(1307,837769598330044584),(1308,5866722219609308266574),(1314,1040432131183337622),(1315,8892380097151891718286),(1316,2892119),(1317,9187573042176412975271),(1319,6752314571529672384654),(1320,70428415436174596618125454),(1323,932341891634380959),(1326,788217906391629963),(1331,12550537232),(1332,1089990971021205705),(1333,842260551895662682),(1334,788217356300238987),(1335,842269348257251467),(1337,34156139369260888915304480),(1338,8080547694432385982598),(1339,136353804386393),(1341,12886392928),(1342,932341340804694166),(1343,1085473625686343855),(1345,3383631),(1349,31435871735624143372337174),(1353,1040432130981970062),(1354,12483674270),(1355,106115221553213),(1356,12885426234),(1357,12886327454),(1358,15503745190),(1364,8929264565456209174663),(1365,932347939015483531),(1366,134702658117778),(1367,869295345141883022),(1368,16711983288),(1370,842274297670213779),(1372,8855414550312466382990),(1373,72846340898429289400500397),(1376,3383659),(1377,2535581007851665260734022372622370),(1378,1040445877024710791),(1379,1116994424628682904),(1382,132506721845357),(1383,133051108237399),(1388,87421510336535),(1392,8486466158039661658246),(1397,76171218835662161023672476),(1398,8892357580805304344770),(1399,932333094467453063),(1400,1589837195895308344),(1404,3481963),(1405,103915594293390),(1406,96218677321870),(1413,14020088508102268911676),(1414,932336942758183047),(1415,13577366650333239574576),(1418,1040449725315760270),(1419,114363102093451),(1421,936862535503962271),(1422,837768498281513018),(1424,1085463729074946190),(1428,5111783787408652626005325860470984),(1431,579413066993516285054074077322),(1435,1058442130840731787),(1436,932356186829086879),(1438,3122240455364105195389349438561857214248787978),(1440,9298280542513307254996),(1448,693282995252667918627511648273),(1452,1508759207657799760),(1453,34155733486843123370377230),(1454,13356005721448725102666),(1456,12322888955985366491143),(1464,29319698112943136233275424),(1467,1035925232752582790),(1469,9187577559523492823249),(1470,13872496536165005320217),(1473,8486331036855090659496),(1478,824256049930616982),(1483,37783212016548400826384464),(1491,4746593934772442331368932124131342),(1495,1121530462130938039),(1502,34156139369251542462447686),(1505,8486322025257252274310),(1512,72542670448848202592682128),(1515,13577366650333239771216),(1516,8633913992245169733770),(1528,132506990485680),(1531,1085463728604979342),(1541,824254950485901447),(1545,12550783022),(1548,1121502422705299632),(1549,1589839395187032124),(1550,37782916796570231252451357),(1553,9187505488733838868674),(1554,1085496716772638891),(1561,1121529912375042229),(1566,309519165923820841466545766479),(1569,869297544769175725),(1571,936862535235526815),(1573,70730204160228680669446282),(1577,9187564044322335940742),(1578,12987016787981905403921),(1585,1121502422705299616),(1590,869298093987979421),(1595,1089990971155439762),(1598,693273019548548698589418889223),(1600,34155991763778151360233489),(1601,11677417518),(1602,824246703410593939),(1604,1139547609419415733),(1607,1121523865061171369),(1609,29319845736440270149992480),(1610,824246703410585742),(1613,37782916796574629366071325),(1614,1135041812513890484),(1615,76171514204269013099806900),(1617,1121523863249158325),(1618,37783211944479808718897181),(1622,1049465169229701254),(1624,869295894964723857),(1628,12550848566),(1639,941365585442832528),(1642,873796744135131270),(1645,579425458483194356600140841094),(1649,8633913992245169840270),(1651,532376786146502467953674535046),(1652,716157561896435770),(1653,8486470663288824971398),(1654,1040432681274695830),(1656,7158124910807975280774),(1658,8043748777478558138458),(1667,15369437304),(1668,1062978720112394410),(1669,1085473625619234989),(1673,127008760782983),(1676,963870386017198219),(1678,7158165463547197513866),(1680,1035947225669755014),(1681,842269348727054478),(1682,7342646410684390293639),(1683,12322888959833724805134),(1687,12987070831177165439005),(1690,29319808793404826892607514),(1692,8412584591307564245127),(1693,564559297937638673671957897362),(1705,15772106810),(1706,12483117114),(1712,9298244509318241452204),(1713,824250001677009043),(1717,6862977020473640075402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1689675 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x452093c21f0b85 0x9143474115838a 0x51e28b8326825b 0x323a0a5c02b1815) (w 0x17a41aa8c9f0bd2 0x66a0a8c4e1041a 0x51c32f415f85ce 0x58601a830a828f)) (q (w 0x221a016c02d0461 0xaaa0b5c35506a2 0x255a0b6c2a90cba 0x1caa0b7c44d0af6) (w 0x1a5a0b8c5330a6e 0x17d20b9c34104de 0x6d20c3c34104de 0x720cec16903ba))) (q (q (w 0x1ab447641bf936e 0x71604c8b208387 0x3ba0e3c0110a69 0x33c0888ab514de) (w 0x73625885868397 0x128a0e8c01f1531 0x292428841d39896 0x3b20eac52d1a5e)) (q (w 0x89c2e240ed8962 0x76e69181ba83af 0x1ab4691803503a5 0x7f603f8b2083eb) (w 0x36009800d01f5 0x9dc004809d0e31 0x67c0e8401384e6 0x3ee0b7848e813b)))) (q (q (q (w 0x5be0f981f70bfd 0x7d20cfc5670b09 0x113408a40a38146 0x245c0218728822b) (w 0x244448d892711b2 0x328a00cc0191256 0xd443ca4043860e 0xaac01682a883eb)) (q (w 0x17d464e8748805b 0x81e5788d2e840b 0x83e25684a90e55 0x1b3210fcb590eb1) (w 0x23aa122c385070e 0x14a129c6a90772 0x14e6768329044a 0xf42137c6a9134d))) (q (q (w 0x2a4a139c399053e 0xa341eb42799a26 0x30213dc34718c6 0x17c528428d8436) (w 0x4a147c0a5162e 0x1c44181843704d2 0xd042458009051e 0xa3e108820d014a)) (q (w 0x241208cad148d 0x46c0ed4299814a 0x311c306843504ee 0x7ec1568641093e) (w 0xa6405283e3195a 0xa040ed827683f7 0x127c62383370c1a 0x157c392429d814a))))) (q (q (q (q (w 0xab41408b0d0946 0x7ec14e84bf0c82 0x133a0fdc0a50532 0x17e449242998872) (w 0x17b214ec3db07be 0x1a5410682a1887e 0x100412542b390d6 0x92442142bb894a)) (q (w 0x492163c9b7063a 0x16841388d0b0d46 0x2ac417182ed058e 0x15c4184125863a) (w 0x4a435186ad0a32 0x342c1728bd1027e 0xbb42d08c4304e2 0xac19082e305d6))) (q (q (w 0xae092831d1562 0x1a8c092c3731085 0xae176802b063a 0xe02163c0990139) (w 0x10942f683f5087e 0xb1a168c2e305da 0x1682015c0990056 0xb8c04582a90582)) (q (w 0xbac17687228117 0x6960d2874a858f 0xb56163811f0139 0x34ec153836707a1) (w 0xbb416a8ab1018a 0x3c19082e305d6 0xb1c18e8349023e 0x22e134808a801f)))) (q (q (q (w 0x31661185470251 0xbb4190808b02b1 0x3c190808b034a 0xc7417182051562) (w 0xec40e8408b85da 0x22e351808a8253 0x69617682b50251 0x26e04d8269055d)) (q (w 0x3c04d81a5115d 0xb420d2c2ed0642 0xc8418e86a3085e 0x3c091808b0012) (w 0x81418e8124840b 0x56435182ed0b32 0xaba092c2ed034a 0xc8409282690132))) (q (q (w 0x293a092c6ad001e 0x3c015800f04d2 0x69627c84ec82b3 0x49454d808b0049) (w 0xb420acc1590d46 0xac54982a70492 0xc7417182ed084a 0x3c134808b0642)) (q (w 0x564092855a801f 0x31dc0d286968057 0x15b411a89788117 0x566351827a824b) (w 0x6961a585e90849 0x69419483e705e9 0xb8c17685a10696 0xd3446e41a58056)))))) (q (q (q (q (q (w 0x81600f88eb11b6 0x4b611e812d107d 0x30ca124c6591489 0xd04173866f028e) (w 0x246898d6a828f 0x75213dc227085e 0x33d453e41d58212 0x106c5e18a6b04d2)) (q (w 0x159215ac0a50832 0x1fdc15a80c30a5a 0x42c0de81e312c2 0x744189801f11be) (w 0x129459c8401075e 0x7c0c142b59636 0x197c47642c78d5e 0xc3c18681530a2e))) (q (q (w 0xc4c00f80bb07a6 0x4ac1d781d1069e 0x2f0c02085bd162a 0xb0c1648229055e) (w 0xcc67881c700be 0xc4c50a81b901aa 0x26e41f183af03a2 0x23941638b39014a)) (q (w 0x4242884041803e 0x7c6a940bb8a5a 0x106405280eb19b6 0x1d6c43d80bb0186) (w 0x77c163884d0b0e 0x1fb40de8b1b094a 0x74402088e103c6 0x2ce41898401075e)))) (q (q (q (w 0xcd459e4153803e 0x235c43088ef0fd2 0x17b216ac7ed11c6 0xb5434d81fb048e) (w 0x204c0f287c71372 0x2f0c03a87670dde 0x30c20c841b014a 0x161c3ad887b0176)) (q (w 0x12940ef82c7109a 0x78c3f681bd1636 0xebc0e8804111c2 0x9c59c83130802) (w 0x7ec56642d5803e 0x112426785fd0596 0x9b447482d508da 0x1464678804504c2))) (q (q (w 0x29f412880fd0236 0x10640a9841b1786 0x21ec56080bb0186 0x23843f685870eb6) (w 0x7940ef81e3109a 0xc4c00f8041037a 0x26e41f183af03a2 0x129459c8401014a)) (q (w 0x9c16382b51636 0x9a46738d188083 0x1aa456740bb8066 0x33c408d80c30496) (w 0xf8c07e80330176 0x78c0de8401014a 0x74401383130216 0x349467840bb875e))))) (q (q (q (q (w 0x2ec0dd8a6f02ea 0x129459c80a507c6 0xf4205dc0271636 0xaac060825f02d6) (w 0x10405d812082a7 0xb2c53484ce8083 0x117422b80b90d52 0xf8c678812b10f2)) (q (w 0x1abc0e940bb814a 0x2ec00480330d5a 0x2ee0f181e5014a 0xab455584dd13b5) (w 0x754415416b814a 0x1e9c2008803135e 0x6f435486a30d5e 0xebc0e881e303be))) (q (q (w 0x30c08580110d5a 0x48405d83130236 0xebc0e883130216 0x5d40518cf08177) (w 0x2ec0dd8a6f02fa 0x2bba051c0a507c6 0x2c3401880eb03be 0x7c22d845f1456)) (q (w 0x134414c851c8177 0x155422b80b90832 0x1d34678812b0462 0x5543ad8a7d161a) (w 0x237c4268d350b0e 0x204c22180a507c6 0x1f1c47588e1097a 0x157c58640b9803e)))) (q (q (q (w 0x78c05c845d1456 0xb0c18981bd03be 0xebc0e882c90596 0xc451540b9803e) (w 0x28540dc806101d7 0x504052801f0172 0x3540dc4061814a 0x237a05cc0a5142a)) (q (w 0x7c0aa81771a6a 0x1c5c34d88ee8257 0x1d7c2e38ab9138e 0x92c2c48c810802) (w 0xc4406186710cc2 0x3f406b811b019a 0xf2c3f6812b14fa 0x73c05c81e3079a))) (q (q (w 0x1e44708813097a 0x8a4158844300c2 0xb2c47580a511ca 0xebc0e882c90f8e) (w 0x3ac5ec4061803e 0x1e600f845b08ba 0x2c3401a855f0f4d 0x74400f80bb1456)) (q (w 0xaac03182ad075e 0x192a01ac0a500c2 0x12f425088eb0502 0x2df447740bb894a) (w 0x19142e38cad0bba 0x1042066c313003e 0xb8401b87130e0e 0xc6433c813705f2))))))) (q (q (q (q (q (q (w 0x3ae00f83350e2e 0x1054349864f074d 0x8fc52588ec8283 0x7c0a082310416) (w 0x10ec07588ef0626 0x23ac55c84cf084e 0x271c23a8607019a 0x1d7c62386ef0e2a)) (q (w 0x92c2c484010ece 0x3f408d80c30ce2 0x1fb405d812b14fa 0x77c0f187c71026) (w 0x2e447081bd03ca 0x86401a800b018e 0x28c03082ad0556 0x7c05280410886))) (q (q (w 0xebc0e88313004e 0x1063548946806b 0xd4030c01f11b6 0x7c1358894806b) (w 0xd601a83bb0626 0x2382051c01f1905 0xd1c00f832706ea 0x47c67440b9803a)) (q (w 0x109205cc01f0172 0xe2c28382430d52 0x741a38391071a 0x2bb427f85f48177) (w 0x88c12082d910b6 0xde442483d104ca 0x246c49d88770176 0xac192815903ca)))) (q (q (q (w 0x7c08f811911c2 0x741a3867f1a0e 0xbac51c40bb8172 0x6ec193834911c2) (w 0x741a380b90176 0x2e60948017003e 0xd601a801f04a9 0x28e05180270172)) (q (w 0x2e61bc8afb05b5 0x2e205dc3710655 0x9a404d8afd0642 0x294537816b02f2) (w 0x13428340b98022 0x7bc1c986a3084a 0x2a4c3548437063e 0x2e450a82c115fa))) (q (q (w 0x5e443c82690136 0x9fc0888123023e 0x9c05283e3006a 0x13fc4f2409b8146) (w 0x1a6c05cc6951a42 0x2a4c21b831f009a 0x48c08f8063055e 0x31e05283e304fe)) (q (w 0x31c59c82bb1635 0x239447085f70ce2 0x48c08880dd0136 0x9c01a801f01fa) (w 0x4ba04dc1d10146 0x33c676848b0012 0x354c5ec40c794fa 0x59c0b28cf1044a))))) (q (q (q (q (w 0x29f41f180c703de 0x31e00f80a50372 0x14f42a184bf00a5 0x1d342ab84d10a42) (w 0x7bc25285870eb6 0x59c58b88df109a 0x1d4225848b028a 0x7c47288e1018e)) (q (w 0x6f453e815507c6 0xd6a029c0a50372 0x89425580cf06e2 0x5d40b48cf103de) (w 0x29f40dc805314de 0x2941f180350136 0xa3a029c0a3004e 0x6fa04dc1a119da))) (q (q (w 0x2941f1828f0172 0xd1c24580091562 0x26e403d40b9803a 0x18c1208173030e) (w 0x44405c8a93044e 0x122c036809b0246 0x2abc00e83471562 0x9c052803500a6)) (q (w 0x2a4c09740538146 0x2f4156405f80be 0x1ee54982270482 0x25d44bc89bf1515) (w 0x1a6c53b804d129e 0xc7c62384011a42 0x10dc2c880bd0432 0x2b840318a57055e)))) (q (q (q (w 0x9fc02f8a1500f6 0x3f408f81230222 0x2c5a02fc0a507c6 0x19c2031c1c7017a) (w 0x237c06d813b020e 0x7e453a8ce91026 0x55400f8225126a 0x26e6b18cf080f7)) (q (w 0x2ec009845b0309 0x1ec04d800b055e 0x29f40dc81bd0886 0x26c20d83e3014a) (w 0x6e40de844300f6 0x2e1f180a514fa 0x2b1452280db19e1 0x2f458d8c470016))) (q (q (w 0x18c0ee80f9057e 0x17c53e80a50372 0x41c570400b87c6 0x7e403d80db0886) (w 0x2c1568227044a 0x6e40de81dd00c6 0x14c02f8a7d01f2 0x28c01383e3014a)) (q (w 0x2ae2005c061006a 0x10da009c13f0676 0x4c0df8b290a7e 0xc411382a30592) (w 0x133433a8013803a 0xf4c1e8801d004a 0x8541c586a90d5e 0x274351831f0052)))))) (q (q (q (q (q (w 0xb5c1138024804f 0x9c35186a9003a 0x27401483bf01aa 0xc7c020800b034e) (w 0x90c1138404804f 0xe2c00e827505ae 0x1a8c01386a906f2 0x69c04e8029077e)) (q (w 0x9e18f83210016 0x2f4120403586da 0x226c03e82d90dfe 0x8f414f8285113a) (w 0x9c01a83d307a2 0xa41df8031063e 0x9e00581a7013a 0x69c04e891d0039))) (q (q (w 0xac00e40358016 0x10600581a7013a 0x9e02080270069 0x171c0de8c8111c1) (w 0x1a543e38c630a4e 0xac4164830102e6 0x206406b8d3b155a 0x23ac47288d9006a)) (q (w 0x2a5400f88db0052 0x27400e8347004e 0x4a01ac00b034e 0x19cc00f88e500f2) (w 0xa7c63186750cde 0x13341878c190546 0x27400e8029068e 0x34840df4013952a)))) (q (q (q (w 0x1284009811d086e 0xa7c1138031093e 0x13341878c190546 0x27400e8029068e) (w 0x14646904013952a 0x4c1b28b291572 0xc3c60c82a30592 0x2394339866f0cea)) (q (w 0x13341138031003e 0xa454a801d068e 0x1be40d44013813a 0xd8c30981570d6e) (w 0x1a9c03f88e911be 0x204c0de8afb0d4a 0xf5c1e888f110d6 0x2c7415e8181012a))) (q (q (w 0x86c26686610026 0x741a38035044e 0x236c01488eb01fa 0x2740138a95003e) (w 0x69c05b800b034e 0x21a400540138016 0xc9c18282d6804f 0xd1c11d8ced0652)) (q (w 0xc635186a9003a 0xc9c138821b0459 0xa401840358652 0x69c04e80270026) (w 0x1a8c3e540318016 0x69c04e83bf0062 0x60443540318016 0xc1410d8653163a))))) (q (q (q (q (w 0x8ec6768329064e 0xc454a801d068e 0x2740148013004e 0x2e00f800b034e) (w 0x4e443821b0d0d 0x211a013c25310a1 0x57c4084031877e 0x79416982cf18c6)) (q (w 0x24741a3867f1962 0xd0c34e80908083 0x247421f863080a7 0x17e173862903ea) (w 0x18619e830107a5 0x21240d1837305a1 0x9d2031c3471832 0xe2c28383250486))) (q (q (w 0x741a3838d06d2 0xac19440798d52 0x1f61a3891d00f7 0x6ea03dc07b0649) (w 0xa404e4091823e 0x26e19f88588053 0x712051c015038d 0x50c00540a584c2)) (q (w 0x2ee33b800a8173 0x2a05ec3770015 0x11c00540c788a6 0x336076800a808f) (w 0x2a06ac51b0015 0x279c00540db8932 0x3ae25b800a81bb 0x2a076c8f50139)))) (q (q (q (w 0x216c08640f9849e 0x3610b800c820f 0x2ca203cc39100f1 0xc000410d8ade) (w 0xe0e4803a8003 0x342432285b90c1d 0xaa43128b2100ba 0xf201dc2c104c6)) (q (w 0xd04350403d8cfe 0x6002800080bb 0x22da002c115022d 0x45e4a1899509c6) (w 0x3ec24883c11299 0x741a3812c81f7 0x120c0bf411b841a 0x4ae00e83470bca))) (q (q (w 0x341c0cd825b0649 0x4b600e83470cfe 0x4b208dc12b0235 0x741a3818100a6) (w 0xb9c42b805680a7 0x12241068c8900ba 0xd1c194891d0016 0x182c5ec4057803a)) (q (w 0x4b2095c14b0b8a 0x741bf8c190716 0x4ee35482d6825f 0x174096818108fd) (w 0x741a3868f0236 0x4b434f805680bb 0x2d202bc181044e 0x14c00e83470eca)))))))) (q (q (q (q (q (q (q (w 0x741a3841d0eca 0x741a3805680a7 0x2d4029805d0236 0x194c5c140538d46) (w 0x14c108820b05ae 0x15e00e834709ee 0x19fc5c1815f05e9 0x176029801d068e)) (q (w 0x83416b86a903d5 0x741a3805700ba 0x15e0298025002e 0xd1c02b8d1d0061) (w 0x9400b891b003a 0x1f40f5405780a6 0x14c0128017003a 0x5c17581ea80bb))) (q (q (w 0xc205ac053004a 0x21dc05a83270232 0x5c02b805d0456 0x14c00e8347004a) (w 0xd24019812a80af 0x33b403e8a9d19aa 0x741a38227077a 0x2ab41598172816b)) (q (w 0x341c35284dd0452 0x15c05a80530cfe 0x247419480d700fa 0x46600e83470692) (w 0xc140b982a10d29 0x14c1a3886b0206 0x1f448e8057016a 0x2cbc60c4103803a)))) (q (q (q (w 0xd2408c8d390237 0x1f41a3867f1a0e 0x15c05a810300be 0x1f408d4119803a) (w 0xaf42cd411b803a 0x29c0f487288257 0x46c0de81af183a 0x12bc309812b07ae)) (q (w 0x28a451587270e5e 0x46435286ff10ee 0xca406b810300be 0x2c244891d00fa) (w 0x2d4029801d068e 0x2a0c07d40a780ae 0x7ac37384af0eb6 0x6bc37f8027023a))) (q (q (w 0x1a9c17983270032 0x4c16b80950ca6 0xf5c097830f037a 0x341c03f82a31832) (w 0x2c24480530cfe 0x29c27b82250436 0x7402b80b5068e 0xaf457d8c188027)) (q (w 0x86c00e805f025a 0x4c02b80b5014e 0x28d4293810c8027 0x1cbc00d83ed0c26) (w 0x7e443b8a290e4e 0x1f1c3388a348033 0x255a00dc613003e 0x4c4d34027822e))))) (q (q (q (q (w 0x9c00d809681af 0x35c4bd84890ada 0x6413983ab0136 0x3f40de82b10592) (w 0x19d41938c6307a2 0x4c16b82f5061e 0xd1c27b800b00a6 0x29c112801d016a)) (q (w 0x1a94206401380ae 0x13da009c0130033 0xc9c1948ceb0caa 0xd1c00584890246) (w 0x6e0098009003a 0x2974013c1c10049 0x4c02981df02ce 0x23a410f88e680af))) (q (q (w 0x1a9446f88dd0ce2 0x78c0f5856d003e 0x6c02b8a2f05e6 0x741a384c500be) (w 0x15e005848900a6 0x7c47386710409 0x297453681e301fa 0x12240298017004a)) (q (w 0x6c009817b0016 0xaca00dc1eb00ae 0x342428e86110e82 0x9b446e84010116) (w 0x23a469384910d4a 0x45454187ad0886 0x159c3ad875d019a 0x741a388df0b6e)))) (q (q (q (w 0x5c01280130022 0x239c02988f111d6 0x60c41c800b010a 0x7ac2b6801f0f8e) (w 0x6e00d800b0912 0x14c01280170061 0x8d40798b9680af 0x1a6c2e3873312fe)) (q (w 0x1abc0f682f3027e 0x4b409783930562 0xd413886ad0436 0x341c02b826904de) (w 0x122400980530cfe 0x13dc33081590016 0x741a3801b00f6 0xde41e5812e806b))) (q (q (w 0x29bc134800f0436 0x5641a3807b00a6 0x3e0098179003a 0xd400787c10275) (w 0xd1c00d807b09ee 0x1e2007c053003a 0x14c0128063002e 0xb24097401b803a)) (q (w 0xd1c03d801b0436 0x1b200dc00f003a 0x13dc10d8035861e 0x4c046867f1a0e) (w 0x741a382c91832 0x9841d44057801e 0x7a402b8301054e 0xb240468c1907ae)))))) (q (q (q (q (q (w 0x4c029801d068e 0x3da02bc01b001e 0x106470801d0082 0x83410581b310c9) (w 0x5c020822f16ee 0x3c00d8057004a 0x4c0048053003a 0xa8c11e8034801f)) (q (w 0x19fc68384f716ee 0x34ec013401b8012 0xf5c00d891d00c2 0x3c0de815918c6) (w 0x741a3867f1a0e 0x4c008801500a6 0x6e07b88e0801f 0x158c00d873303cd))) (q (q (w 0x2cdc0628051090e 0x166430086090742 0x6f442b85c70b8a 0x318c26581730d2a) (w 0xb2469d8aad02be 0x87415882bd05be 0x1f4194805d0842 0x341c0058489123a)) (q (w 0x2400e83470cfe 0x3c0098011002a 0x4411382128023 0x1932007c053001e) (w 0xd942ef862f00b6 0x3c270834707e6 0x48c0184011803a 0x1a5427f80110a96)))) (q (q (q (w 0xa6c0838c53027e 0x56403d86ad0442 0x138402a81a5064e 0xd1c33f8d07001e) (w 0xa3453f4013803a 0x3c33f8d070596 0x5600e834700f6 0x48c3e580170025)) (q (w 0x1a5400884ff0a96 0x540838c53027e 0x88435681a5064e 0x341c03d805502b2) (w 0x7427083470cfe 0x131c6674011801e 0xec324860f08ca 0x4b42f3862504c6))) (q (q (w 0x13840058489084a 0x1a942cb81510d56 0x11dc00782cb0842 0x741a3801107fa) (w 0x36417789c08027 0xa4007401583f2 0x30943178648802f 0x48c2a583f90666)) (q (w 0xc3c19385e7175e 0x2bec230863f0086 0x341c00584890556 0x78c0f28a7f0cfe) (w 0xf5c00b81df15d6 0x441fe84770596 0x3c00e834709c2 0xfbc07880148037))))) (q (q (q (q (w 0x19245f88ccf0992 0x18fc0968013052a 0x6b404c83270652 0x2bac00d8349035e) (w 0xf5c00b81e503be 0xff423b82cb14fe 0xd1c00584890022 0x3e00e800f09c2)) (q (w 0x463f6833911dd 0x1b12009c23d1719 0x3c05b40158042 0xe0c4784017813a) (w 0x17d200dc37d1026 0x1d404e401d8cc2 0x843718088804b 0x1d6c541848f08aa))) (q (q (w 0x34d42c3815d02b6 0x1d453f4027889a 0x7c53387c68053 0x2465680d08063) (w 0xb414382770226 0xb653f82cb0d6a 0x19aa01ac6a90035 0x76c554403b8cc2)) (q (w 0x75c217802f0066 0x32e40394041844e 0x23aa028c1d1075e 0x1aec1968011003a) (w 0x1c843d583c500ee 0x37c0c787851582 0x9a4474881306c6 0xd41588a9304a2)))) (q (q (q (w 0x4440ff80d10132 0x2c00f8553023e 0x89c2cc86b90b1a 0x166412486b3002e) (w 0x164c0e1401d83a2 0x76028801f003a 0xd645786a906b9 0xd200ec129003a)) (q (w 0xb9c52240358252 0x9e4019824d08c2 0x1224217827b02c2 0x169c0eb82270016) (w 0x9421840539416 0x15617f87a2804b 0xcc12682ad148a 0x10bc0b08279005e))) (q (q (w 0x75c50585a7004a 0x14400e8035044e 0x760058489002e 0x2c24480250081) (w 0x159c00288ca805f 0x77453d82a50d5a 0x42c42e88b9037a 0x2c00f80730067)) (q (w 0x6240e883af002e 0x16640174041803a 0x14635686a9005f 0x15e0ff809f17b1) (w 0x20c4758bf70f8d 0x102c2468493041e 0x1ea40b186cb0dea 0x135c3c1873d0eaa))))))) (q (q (q (q (q (q (w 0x9443c0818f09a6 0x15c02280991526 0x113435c80530b1a 0x69c00588e9005e) (w 0x235c4718861044e 0xbe01285f7003e 0xbc476859300a5 0x62400f802500a2)) (q (w 0x10400e8017006a 0x297404f8a2a803b 0x1444704025836e 0x10400e85670e02) (w 0x15200ec017003e 0xab4077832b0026 0x89446c88e5055e 0x59c515811f013e))) (q (q (w 0x4e00b8165003e 0x5c27780911455 0x161a017c013003e 0x159c25881d9027a) (w 0x17dc47080418016 0x24c04f87c704ae 0x122400b802f00fe 0x7c00e88e70016)) (q (w 0x34a017c1d113e2 0x29b40cb81bd0ce2 0x17dc0058a5d015a 0xbc00f88e10412) (w 0x7c47389f10026 0x4e00e81d1002e 0xae015804d12f5 0x19412d83fb08c5)))) (q (q (q (w 0xe540cc82af15fa 0x29b401586ad06f2 0x9a414986a914ba 0x2c24480090132) (w 0x47c391402b82d2 0x11607a8016805f 0x1f3a020c0410fb9 0x159c020895701d6)) (q (w 0x6d403f81bd12f6 0x1ab4022819d0376 0x5c0b4818d0d52 0x74009802b03a2) (w 0xca015c553002e 0x7441d7800b003e 0xce00b80130312 0xcc01586a91331))) (q (q (w 0x2662009c01d0026 0x144a015c6a9003a 0x162019c0c70192 0x1c6a020c017031a) (w 0xf465282f7094e 0x2b3c0d880270806 0xf74269897b1112 0x69c005844d0066)) (q (w 0xe0c00e8129002e 0x3f408f89a103a2 0x1b7416281bd03c2 0x2ac04985af0376) (w 0xbcc35686a9002e 0x10242a980130d66 0x9e005802b0082 0xf635686a91341))))) (q (q (q (q (w 0x20bc0e58acf043d 0x9c01e897b125e 0xbcc3548489002e 0x1042a980130d66) (w 0x4c415800b0056 0x89407640278d52 0x5e41ba802f0656 0x5c354802702ea)) (q (w 0x1b52013c6a908a2 0x23bc008865f0cc2 0x51c17384d106ae 0x1024006803311da) (w 0x2842fb808f014a 0x48c08881ab035e 0x27c400b800b0aa6 0x4600f88d911ca))) (q (q (w 0x28c166829711c1 0x122400b800914da 0x262f9801f0016 0xa0c21584bb0e35) (w 0x1aec27982fd08e2 0x64c3ac85b50d7a 0x1cec3ba87ab0322 0x1d5c3a9874d0dee)) (q (w 0xae00584090f52 0x89412b85f70c06 0x122400b8bd90432 0x7c46b886111ce) (w 0x8e2017c5f30016 0x1eb447686bb05de 0x124c063873709a2 0x95c51585f70812)))) (q (q (q (w 0x24017807f013e 0x239c24480170022 0x7c1b1881313e2 0x1acc013801b0aa6) (w 0x11340de81d10026 0x742f985950016 0x288437388e08013 0x244758b0b0f6a)) (q (w 0x154c00f83630016 0x4c35980270036 0x80a004c1bd03a2 0x172c2e6872b0cce) (w 0x9c0048d548023 0x32140124009803e 0x86403f8ce2804b 0x23a4226802b017a))) (q (q (w 0x940aa88ed0d4a 0x204c46b886101be 0x4c00d855306c6 0x2405f85f70812) (w 0x7444f886b3002e 0x7c00e802711ce 0x26464a40138016 0x7c46c891f01de)) (q (w 0x4c26289f1019e 0x74400b80270012 0x1ab42984009806a 0x2a0c24483bb010e) (w 0x127425885870eb6 0x77c179800b03ca 0x1acc00b82670aa6 0x3c24287c5037a)))))) (q (q (q (q (q (w 0x185423940138012 0x19945a88b3d00ce 0x304a00dc3350d12 0x2400784850026) (w 0x761e580c08027 0x9614386db02d9 0x150410f84b10061 0x23ac2ee802511ce)) (q (w 0x23a400585c7187a 0x28dc15e80c30032 0x4c007835506a2 0x238433885670012) (w 0x5c03a801f019e 0xa2c0fe8ba6804b 0x38c32281bd03ca 0xaf4007800b0912))) (q (q (w 0x2b044f18b5c804f 0x87c200875b11ce 0x23ac25787630b02 0x159c3388025004e) (w 0x1fb451b810911c2 0x1d406783510186 0x22d4009801706aa 0x64474844d001e)) (q (w 0x96004800b003e 0xdec4708c1b18a9 0xd8c65883d10062 0x154c04a82bd1026) (w 0x940048013002e 0x7c00c88e90c26 0xf5c0ef83a8804f 0x5c51b82c30512)))) (q (q (q (w 0x10c1e8402b801e 0x1e4c5108c54805f 0xac41648b0f0062 0x23a400584af005e) (w 0xac31b88130032 0x5c0098025004e 0x238400f80090d66 0xac31b8363003e)) (q (w 0x5c00f8553004e 0x9400980090d66 0xb2c3c68a7e805f 0x7c359802f11d6) (w 0x9400480190026 0x3c2ee802c805f 0x6f438288e0805b 0xdec1ce87c68067))) (q (q (w 0xf5c1e982b10592 0xac31b83630066 0xb44758613004e 0x154c012802f0b8e) (w 0x2435980170016 0x6447488d90026 0x1fa464d4025803e 0x78c1bd88e11026)) (q (w 0xf5c1e881bd03be 0x24013c017003e 0x644748613004a 0x3154470402b803e) (w 0x28840f8881306c6 0x1f1c2598b0f0f26 0xb0c15e82c9163a 0x5c2a9802b0562))))) (q (q (q (q (w 0x6447480130012 0x11a015c00b003e 0x1fb432283350b8e 0x78c3e3861111c2) (w 0xb2c1eb8cb1004e 0x4c00b802b11d6 0x23bc004800f116a 0x732013c01f004a)) (q (w 0x23841b187c71442 0x6f40ef81e50f4a 0x221c2e387f10d16 0x1acc165873f1ac2) (w 0x962015c32d11ca 0xadc15c80b10092 0x315405c8ba71936 0xd8c0f587c7146a))) (q (q (w 0x31b42a081bd1026 0x218414d84890fe2 0xbdc474861311c6 0x3e439f835f060e) (w 0x2c563802b11d6 0x4241ab832d0aa6 0x1d406188b50fda 0x6400f88ef002e)) (q (w 0x2400780cf0026 0x184c0a68027004a 0xd5c3f6802b11d6 0x9c03a80cf158e) (w 0x154c474802511de 0x3c00b800b003e 0x9600c80130012 0x1c2c2aa80cb0ab1)))) (q (q (q (w 0x1e2404180810e9a 0x2c3c06e80d504fa 0x1f4c48c844d0522 0xa6c00f897701e6) (w 0x77c17980190026 0x79431981250aa6 0x94085800b0912 0x243598017001e)) (q (w 0xe42eb806e804f 0x1c3436f81710662 0x1e7a015c59f0e12 0x4e404080ff01d2) (w 0xe42eb80b3026e 0xfa016c59f0002 0x1c400180db01fe 0x80c30d80010016))) (q (q (w 0x20402740038c3a 0x1b3c033844f02ba 0xc074813501fe 0x167c000802d0406) (w 0xac12e86e90eb6 0xb0c15e845905ee 0x209c3ec81e30ffe 0x644658881124a)) (q (w 0x1ccc3b386ef0c36 0x4c14d863b0c3a 0x1d8436b8b0f003e 0x77c17980270b0e) (w 0x49415881bd0aa6 0x2c24481e50c66 0x5c00780250216 0x2682001c0090d66))))))))) (q (q (q (q (q (q (q (w 0x171c19a89a303ea 0x78c3ff88cb0e66 0x1d8436b8b0f08b2 0x77c17980270b0e) (w 0x49415881bd0aa6 0x2c24481e50c66 0x5c00780250216 0xb0c00c82bd0d66)) (q (w 0x268a015c0130012 0x149c29c802f8d36 0x2c3c3ff802b0006 0x161c2e387610dae) (w 0xac41e680270e66 0xbcc0f181bd0032 0x18cc092855303be 0x42c005848903ca))) (q (q (w 0x1acc00b800f004a 0x1d401740038012 0x149c4bb84e30a72 0x8dc1c282588057) (w 0x8402580cb0d96 0xa742fe863b0d7a 0x12e43d4855502de 0x2b0436b87ad08aa)) (q (w 0x1d843ae8a830e9a 0xa6c0d3801f0eb6 0x77c17980190026 0x79431981250aa6) (w 0x3c012810b0912 0x167c00486b3002e 0xbe309800b089a 0x2be425c83890bf9)))) (q (q (q (w 0x18cc09280130e76 0x1134001848903ca 0x42c00b800b0c26 0xce004800f004a) (w 0x1b1408280370261 0x32c0ae818b048a 0x1ecc3d485550d7a 0xae401986ed0ea6)) (q (w 0x230c43a8919004e 0xbc37387d31042 0x171c015844d0c26 0x6f400c800b0b3e) (w 0x77c17981e303ca 0x5c00780250216 0xd62a980090d66 0x8402580cb0e15))) (q (q (w 0x12e43d485550bfa 0x2a0c3a68ac1056e 0x1e241ec87d3004e 0x184c5eb8bbd0e0a) (w 0x4c14d801f089a 0x154c0ef82f3037a 0x12240f28633024a 0x3c012810b0016)) (q (w 0xf600486b3002e 0x1eb41c2803b0d2d 0x1d43ae89a300e2 0x14cc29b87050572) (w 0x138c62a87330a72 0xf441389770fb2 0x7940de80190016 0x42c0ef82f303c6))))) (q (q (q (q (w 0x1acc00b800f004a 0xee29385530012 0xcc3d98a970d79 0xd4015832d0c26) (w 0x78c00c803b0b8e 0x9408581df05e6 0x243598017001e 0xf201ac0030aa6)) (q (w 0x1fe43ff8587005e 0xbcc0f181bd0032 0x18cc092855303be 0x42c005848903ca) (w 0x1acc00b800f004a 0x41463e403b8012 0x62c122803f8d8a 0x1af411b80cb02ba))) (q (q (w 0x246401387a90aaa 0x1f4c41088c310ea 0x1b9c37687530f66 0x1134309802f0066) (w 0xbcc0f281bd0016 0x3c012810b03be 0x154c00486b3002e 0x9e2cf803b006a)) (q (w 0x324c065815d0029 0x2c69a8b7116b6 0x1cac2e98668802b 0xbe3cb859f09e2) (w 0x20d40ad818b007d 0x54222844f005e 0xe1411b86cd0da6 0x326c51a86b7070e)))) (q (q (q (w 0x12243198125037a 0x167c01d80350016 0x1bbc49288811196 0x31543ae87ad0ece) (w 0x25dc0f287d9104e 0x77c1798019004e 0x5c00780250216 0x562a980090d66)) (q (w 0x1762017c0370201 0x4e40088665085a 0x91419780e7029e 0x1b3c36887790d9a) (w 0x462cf86c90d8a 0x4cc26a842d1585 0x39407f8557070a 0xd40de815b00d2))) (q (q (w 0x249444088cb0076 0x1d343b386f70dde 0x1f644138c550eb6 0x64013897703ca) (w 0x9408581df05e6 0x243598017001e 0x34d2019c0150aa6 0xfe005844f02ba)) (q (w 0x232c01a80330021 0x187437789251102 0x5431a802f0c36 0xbcc62a87670dd2) (w 0xfc01d87d90aa6 0x77c013882712ee 0x79431981250032 0x1acc00b800b0912)))))) (q (q (q (q (q (w 0x3c012810b037a 0xcc401640118012 0x5430d86350022 0x31543b386e90dde) (w 0x249441389770fb2 0x6401388cb1102 0x154c0ef82f3037a 0x12240f28633024a)) (q (w 0x3c012810b0016 0xd400486b3002e 0x39c05740118076 0x3fc36286cd048a) (w 0x49a000c001167a 0x2d8401189950802 0x1a436280370106 0x9c41bd838b08b2))) (q (q (w 0xcd436689a307a2 0xcb418a8317065e 0x1bbc37b8a830002 0x1d7c30e861b0572) (w 0xfc39987670eb6 0x25dc3ec8c5514e6 0x22044928983104e 0xd4008803d1196)) (q (w 0x18cc09280030076 0x64009800b0912 0x77c17981e5037a 0x5c00780250216) (w 0x62a980090d66 0x29fc4d186b50039 0xb2c4c2832d066a 0x30c00e80288007)))) (q (q (q (w 0x2cf44d181090d6a 0x267c1658003008e 0x7944c189850fb2 0x4600b800f0216) (w 0x167412382f70019 0x17f40c78d610c2e 0xed4155825104be 0x4c00486b30596)) (q (w 0x2c22680250032 0x2b6419780a8801b 0x9142f586170d9a 0x56c362800d130e) (w 0x1ea403f802102aa 0xfc00884550972 0xbcc00c80130016 0x154c359801703be))) (q (q (w 0x2a0c3b386ef0002 0x67c3ad8ac10e9a 0x3c012810b037a 0x79401840158012) (w 0x5c00780250216 0x1a400640238012 0x91422a807f0042 0x231446688cb0a62)) (q (w 0x2a0c56080150292 0x67c3b3875b0dee 0xa6c1e181a70912 0x77c17980190026) (w 0x42a986b3002e 0x2c01184b1007e 0x3c012810b037a 0x1134070400d8012))))) (q (q (q (q (w 0x17a400e8a7e802b 0x2614015899f1346 0x14b40618075002a 0x78c00585270a72) (w 0x161c3ad874d1506 0x56007810b037a 0x1b1436682450329 0x11cc0ad80210c3e)) (q (w 0x1ac69a8b71019a 0xfc00683e9088a 0x161c3b386f70ec2 0x8c2588015037a) (w 0x77c17980010016 0x942a9800f0216 0x5c00480130032 0x63c440400d8d66))) (q (q (w 0x2492013c1f303ee 0x34014c3d908aa 0x1d6c5418ac1004e 0x2c01184b10b0e) (w 0x77c17981bd0032 0x5c00780250216 0x362a980090d66 0x205c3de8005104d)) (q (w 0xcc409b40059016 0x56c003810f15b2 0x1ea403f802102aa 0x69c00584550972) (w 0x1fc0a940078402 0x11c22289a3019a 0x267c00180110596 0xf0c00388cb130a)))) (q (q (q (w 0xe410082330536 0x7c0f28005007e 0x1d3454187670dde 0x2c25885870eb6) (w 0x154c00b81df05e6 0xa4007810b037a 0x161c00a875b1506 0x14011800d0962)) (q (w 0x64009800b003e 0x77c17981e5037a 0x5c00780250216 0x42a980090d66) (w 0x81a001c0250242 0x201419680750a5e 0x91c00e815314fe 0x1fc155825f1ac2))) (q (q (w 0x20043f180bb0596 0x1fe43fd87ff0f76 0x6f400c80130006 0x42c0f181e503be) (w 0x1acc00b800f004a 0x2dea001c0010012 0x13241af86610872 0x84410582710d6e)) (q (w 0x192c6b0861108fa 0x3600786b30c8a 0x6c2ed8039000d 0x10a43648ad90ef2) (w 0x1fc041815502b6 0x2ec05c8455002a 0x267c4668801089a 0x4c14d83c31252))))))) (q (q (q (w 0xc2cf800103c6 0x1d9c3778761007e 0x1d7c4e3874d1506 0x161c3ad8ac1004e) (w 0x79400280230962 0x5c0ef82f3003e 0x42c0de85530d66 0x64004800f004a)) (q (w 0xb2c00640058016 0x161c3ae87ad000a 0x2c24480230962 0x7940de80190026) (w 0x42c0ef82f303c6 0x1acc00b800f004a 0xc2e385530012 0x2aec5a0835e800b))) (q (q (w 0xccc108820b04e2 0xb2c3258d610d52 0x171c002891b12f2 0x7940f180010006) (w 0x4c00c80250216 0x5c2448009001e 0x25ac4d786b30016 0x7c47686af0d46)) (w 0x9447840018d52 0xb1c270801f11be 0x2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h55 h57 h112 h125
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u95 := (R u31 Z1553 31)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1689675 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3936,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z885 18),Z1746,(R u125 Z2731 125)⟩,⟨⟨Z304,Z4007,Z304,Z304⟩,(R u18 Z1094 18),(R u98 Z1948 98),Z3085⟩,⟨⟨Z516,Z4072,Z516,Z516⟩,(R u82 Z1319 82),(R u98 Z2158 98),Z3493⟩,⟨⟨Z667,Z4142,Z667,Z667⟩,Z1510,(R (R Z2456 u47 47) u64 64),Z3806⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3952 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,Z951,Z1794,Z2781⟩,⟨⟨Z344,Z4024,Z344,Z344⟩,Z1158,(R (R Z2009 u111 111) u119 119),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z556,Z4091,Z556,Z556⟩,Z1381,(R (R Z2219 u111 111) u123 123),Z3619⟩,⟨⟨Z721,(R Z4159 u57 57),Z721,Z721⟩,Z1546,(R u34 (R u18 Z2560 18) 34),Z3861⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3969,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z999 82),(R u98 Z1841 98),Z2904⟩,⟨⟨Z402,Z4040,Z402,Z402⟩,Z1212,Z2041,(R u125 Z3212 125)⟩,⟨⟨Z601,Z4108,Z601,Z601⟩,Z1424,Z2258,Z3716⟩,⟨Z784,(R u31 Z1574 31),(R (R Z2642 u119 119) u123 123),Z3899⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3985,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1052,Z1898,Z2965⟩,⟨⟨Z455,(R Z4056 u112 112),Z455,Z455⟩,(R Z1260 u57 57),Z2102,Z3361⟩,⟨⟨Z633,(R Z4124 u112 112),Z633,Z633⟩,Z1446,(R Z2324 u111 111),Z3761⟩,⟨Z808,(R u98 (R u65 Z1689 65) 98),Z2680,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3940,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z903 82),Z1763,(R u125 Z2743 125)⟩,⟨⟨Z321,(R Z4011 u57 57),Z321,Z321⟩,(R u82 Z1108 82),Z1958,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z522,(R Z4076 u57 57),Z522,Z522⟩,(R u82 Z1328 82),Z2166,Z3521⟩,⟨⟨Z671,Z4146,Z671,Z671⟩,Z1521,(R (R Z2460 u47 47) u64 64),Z3826⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3957,(R u65 Z118 65),(R u65 Z118 65)⟩,Z962,(R u34 Z1802 34),Z2794⟩,⟨⟨Z349,Z4028,Z349,Z349⟩,(R (R Z1177 u95 95) u119 119),Z2014,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z560,Z4095,Z560,Z560⟩,(R (R Z1392 u95 95) u123 123),Z2228,Z3639⟩,⟨⟨(R Z746 u47 47),Z4163,(R Z746 u47 47),(R Z746 u47 47)⟩,Z1551,(R u98 (R u82 Z2586 82) 98),Z3868⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3973,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1009 82),Z1860,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z415 1),Z4044,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1216,(R Z2059 u112 112),Z3319⟩,⟨⟨Z612,Z4112,Z612,Z612⟩,Z1428,(R Z2270 u112 112),Z3722⟩,⟨Z788,Z1644,Z2652,Z3903⟩⟩,⟨⟨⟨Z261,Z3992,Z261,Z261⟩,Z1063,Z1903,(R Z2989 u57 57)⟩,⟨⟨Z472,Z4060,Z472,Z472⟩,Z1267,Z2112,Z3399⟩,⟨⟨Z647,Z4129,Z647,Z647⟩,(R u125 Z1480 125),Z2333,Z3765⟩,⟨Z817,(R u34 Z1724 34),Z2691,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3944,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z910 82),Z1769,Z2753⟩,⟨⟨Z332,Z4016,Z332,Z332⟩,(R u82 Z1115 82),(R (R Z1983 u47 47) u55 55),Z3117⟩,⟨⟨Z544,Z4080,Z544,Z544⟩,Z1337,(R (R Z2195 u47 47) u59 59),Z3553⟩,⟨⟨Z694,Z4150,Z694,Z694⟩,Z1530,(R Z2513 u57 57),Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3961,(R u65 Z128 65),(R u65 Z128 65)⟩,Z967,(R u98 Z1826 98),Z2805⟩,⟨⟨Z377,Z4032,Z377,Z377⟩,Z1182,Z2020,(R u125 Z3175 125)⟩,⟨⟨Z586,Z4099,Z586,Z586⟩,Z1402,Z2235,Z3658⟩,⟨⟨Z761,Z4167,Z761,Z761⟩,(R u63 (R u31 Z1562 31) 63),(R (R Z2615 u55 55) u59 59),Z3876⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3977,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1023,Z1868,(R u125 Z2944 125)⟩,⟨⟨(R u65 Z440 65),Z4048,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1223,Z2064,Z3327⟩,⟨⟨Z616,Z4116,Z616,Z616⟩,Z1433,(R Z2275 u112 112),Z3737⟩,⟨Z793,(R (R Z1654 u95 95) u128 128),Z2656,Z3908⟩⟩,⟨⟨⟨Z288,Z3996,Z288,Z288⟩,Z1070,(R u34 Z1924 34),Z3001⟩,⟨⟨Z497,Z4064,Z497,Z497⟩,Z1282,(R u34 Z2125 34),Z3445⟩,⟨⟨Z652,(R Z4133 u112 112),Z652,Z652⟩,Z1490,Z2344,Z3786⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1732 98),Z2699,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3948,(R u65 Z32 65),(R u65 Z32 65)⟩,Z917,Z1789,Z2763⟩,⟨⟨Z340,Z4020,Z340,Z340⟩,Z1126,Z1997,(R Z3121 u123 123)⟩,⟨⟨Z550,(R Z4085 u112 112),Z550,Z550⟩,(R Z1365 u59 59),Z2205,Z3602⟩,⟨⟨Z711,(R Z4155 u57 57),Z711,Z711⟩,Z1539,Z2539,Z3854⟩⟩,⟨⟨⟨Z158,Z3965,Z158,Z158⟩,(R u18 Z985 18),(R u98 Z1836 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z385,Z4036,Z385,Z385⟩,Z1201,Z2028,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z591,Z4104,Z591,Z591⟩,Z1413,Z2242,Z3683⟩,⟨(R (R Z775 u95 95) u111 111),(R u63 (R u31 Z1569 31) 63),Z2624,Z3881⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3981,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1039,Z1888,(R u125 Z2956 125)⟩,⟨⟨(R u65 Z447 65),Z4052,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1231,Z2091,Z3337⟩,⟨⟨Z624,Z4120,Z624,Z624⟩,Z1440,(R (R Z2300 u47 47) u61 61),Z3756⟩,⟨Z797,(R u34 (R u1 Z1663 1) 34),Z2671,Z3913⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4002,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1075,(R u98 Z1938 98),Z3015⟩,⟨⟨(R Z510 u66 66),Z4068,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1297 18),(R u98 Z2151 98),Z3460⟩,⟨⟨Z658,(R Z4137 u112 112),Z658,Z658⟩,(R Z1494 u95 95),(R Z2376 u112 112),Z3794⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),(R Z3931 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3937 u57 57),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 (R Z900 u2 2) 18),Z1751,(R u125 Z2734 125)⟩,⟨⟨Z307,Z4008,Z307,Z307⟩,(R u18 Z1095 18),(R u98 Z1949 98),Z3086⟩,⟨⟨Z519,Z4073,Z519,Z519⟩,(R u82 Z1322 82),(R u98 Z2160 98),Z3495⟩,⟨⟨Z668,Z4143,Z668,Z668⟩,Z1516,(R Z2457 u47 47),Z3808⟩⟩,⟨⟨⟨Z113,Z3954,Z113,Z113⟩,Z952,Z1795,Z2782⟩,⟨⟨Z345,(R Z4025 u112 112),Z345,Z345⟩,Z1161,(R (R Z2010 u111 111) u119 119),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z557,Z4092,Z557,Z557⟩,(R Z1388 u95 95),(R (R Z2221 u111 111) u123 123),Z3620⟩,⟨⟨Z722,Z4160,Z722,Z722⟩,Z1548,(R u34 (R u18 Z2561 18) 34),Z3862⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3970,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1000 82),Z1852,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z403,(R Z4041 u112 112),Z403,Z403⟩,Z1213,Z2043,(R Z3229 u128 128)⟩,⟨⟨Z603,Z4109,Z603,Z603⟩,Z1425,Z2259,Z3718⟩,⟨Z785,Z1606,(R (R Z2645 u119 119) u123 123),Z3900⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3986,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1053,Z1899,Z2977⟩,⟨⟨Z459,Z4057,Z459,Z459⟩,Z1262,Z2103,Z3384⟩,⟨⟨Z639,Z4126,Z639,Z639⟩,Z1447,Z2329,Z3762⟩,⟨Z809,(R u98 (R u65 Z1692 65) 98),Z2681,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3941,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z906 82),Z1764,(R u125 Z2744 125)⟩,⟨⟨Z328,(R Z4012 u57 57),Z328,Z328⟩,(R u82 Z1109 82),Z1959,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z539,Z4077,Z539,Z539⟩,(R u82 Z1329 82),Z2170,Z3524⟩,⟨⟨Z677,(R Z4147 u57 57),Z677,Z677⟩,Z1527,(R Z2461 u64 64),Z3827⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3958 u57 57),(R u65 Z125 65),(R u65 Z125 65)⟩,Z963,(R u34 Z1811 34),Z2795⟩,⟨⟨Z353,Z4029,Z353,Z353⟩,(R (R Z1179 u95 95) u119 119),Z2016,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z562,Z4096,Z562,Z562⟩,(R (R Z1393 u95 95) u123 123),Z2229,Z3641⟩,⟨⟨Z751,Z4164,Z751,Z751⟩,Z1552,(R u98 (R u82 Z2587 82) 98),Z3873⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3974,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1010 82),Z1862,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4045,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1217,(R Z2061 u112 112),Z3321⟩,⟨⟨Z613,Z4113,Z613,Z613⟩,Z1429,(R Z2271 u112 112),Z3724⟩,⟨Z789,Z1646,Z2653,Z3905⟩⟩,⟨⟨⟨Z262,Z3993,Z262,Z262⟩,Z1064,Z1904,Z2992⟩,⟨⟨(R Z483 u2 2),Z4061,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1273,Z2114,Z3417⟩,⟨⟨Z648,(R Z4130 u57 57),Z648,Z648⟩,Z1481,Z2339,Z3773⟩,⟨Z820,(R u34 (R Z1729 u2 2) 34),Z2694,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3945,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z912 82),Z1777,Z2755⟩,⟨⟨Z334,Z4017,Z334,Z334⟩,(R u82 Z1119 82),(R (R Z1984 u47 47) u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z545,Z4081,Z545,Z545⟩,Z1341,(R (R Z2196 u47 47) u59 59),Z3559⟩,⟨⟨Z695,Z4152,Z695,Z695⟩,Z1532,Z2525,Z3831⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3962,(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,(R u98 Z1827 98),Z2859⟩,⟨⟨Z378,Z4033,Z378,Z378⟩,Z1191,Z2021,Z3177⟩,⟨⟨Z587,Z4100,Z587,Z587⟩,Z1403,Z2236,Z3675⟩,⟨(R Z771 u95 95),(R u63 (R u31 Z1563 31) 63),(R (R Z2616 u55 55) u59 59),Z3877⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3978 u57 57),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1027,Z1872,(R u125 Z2945 125)⟩,⟨⟨(R u65 Z441 65),Z4049,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1225,Z2065,Z3328⟩,⟨⟨Z617,Z4117,Z617,Z617⟩,Z1437,Z2276,Z3738⟩,⟨Z794,(R (R Z1655 u95 95) u128 128),Z2664,(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z293,Z3998,Z293,Z293⟩,Z1071,Z1929,Z3004⟩,⟨⟨Z498,Z4065,Z498,Z498⟩,Z1285,(R u34 Z2137 34),Z3446⟩,⟨⟨Z653,(R Z4134 u112 112),Z653,Z653⟩,(R u125 Z1491 125),Z2345,Z3787⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),Z2700,Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3949,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z948,Z1790,Z2767⟩,⟨⟨Z341,Z4021,Z341,Z341⟩,Z1129,(R (R Z2005 u111 111) u119 119),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z551,(R Z4086 u112 112),Z551,Z551⟩,Z1369,Z2211,Z3606⟩,⟨⟨Z718,Z4156,Z718,Z718⟩,Z1540,Z2541,Z3858⟩⟩,⟨⟨⟨Z159,Z3966,Z159,Z159⟩,(R u18 Z986 18),(R u98 Z1837 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z388,Z4037,Z388,Z388⟩,Z1202,Z2029,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z596,(R Z4105 u112 112),Z596,Z596⟩,Z1414,Z2252,Z3684⟩,⟨(R (R Z776 u95 95) u111 111),(R u63 (R u31 Z1571 31) 63),Z2630,Z3895⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3982,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1044,Z1892,(R u125 Z2957 125)⟩,⟨⟨(R u65 Z449 65),Z4053,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1234,Z2093,Z3339⟩,⟨⟨Z625,(R Z4121 u57 57),Z625,Z625⟩,Z1441,(R (R Z2302 u47 47) u61 61),Z3758⟩,⟨Z804,(R u34 (R u1 Z1666 1) 34),Z2673,Z3914⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4004,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1076,(R u98 Z1942 98),Z3016⟩,⟨⟨(R Z511 u66 66),Z4069,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u18 Z1303 18),(R u98 Z2152 98),Z3467⟩,⟨⟨Z659,(R (R Z4138 u57 57) u112 112),Z659,Z659⟩,Z1500,(R Z2377 u112 112),Z3799⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3938,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z901 82),Z1752,(R u125 Z2735 125)⟩,⟨⟨Z309,Z4009,Z309,Z309⟩,(R u82 Z1103 82),(R u98 Z1950 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z520,Z4074,Z520,Z520⟩,(R u82 Z1323 82),(R u98 Z2161 98),Z3496⟩,⟨⟨Z669,Z4144,Z669,Z669⟩,Z1519,(R (R Z2458 u47 47) u64 64),Z3809⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3955,(R u65 Z115 65),(R u65 Z115 65)⟩,Z960,Z1796,Z2783⟩,⟨⟨Z346,Z4026,Z346,Z346⟩,Z1167,Z2011,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z558,Z4093,Z558,Z558⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2222 u111 111) u123 123),Z3632⟩,⟨⟨Z723,Z4161,Z723,Z723⟩,Z1549,(R u98 (R u82 Z2577 82) 98),Z3863⟩⟩,⟨⟨⟨Z194,Z3971,Z194,Z194⟩,(R u82 Z1007 82),Z1854,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z404,Z4042,Z404,Z404⟩,Z1214,Z2047,Z3317⟩,⟨⟨Z607,Z4110,Z607,Z607⟩,Z1426,Z2265,Z3719⟩,⟨Z786,(R Z1632 u64 64),(R (R Z2646 u119 119) u123 123),Z3901⟩⟩,⟨⟨⟨Z244,Z3987,Z244,Z244⟩,Z1057,Z1900,Z2978⟩,⟨⟨Z460,Z4058,Z460,Z460⟩,Z1264,Z2106,Z3392⟩,⟨⟨Z645,Z4127,Z645,Z645⟩,(R Z1472 u61 61),Z2330,Z3763⟩,⟨Z811,(R u98 (R u65 Z1694 65) 98),Z2682,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3942,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z907 82),Z1765,(R u125 Z2746 125)⟩,⟨⟨Z329,Z4013,Z329,Z329⟩,(R u82 Z1113 82),(R (R Z1979 u47 47) u55 55),Z3111⟩,⟨⟨Z541,Z4078,Z541,Z541⟩,(R u82 Z1331 82),(R (R Z2191 u47 47) u59 59),Z3525⟩,⟨⟨Z692,(R Z4148 u57 57),Z692,Z692⟩,Z1528,Z2488,Z3828⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3959,(R u65 Z126 65),(R u65 Z126 65)⟩,Z964,(R u34 Z1815 34),Z2800⟩,⟨⟨Z356,Z4030,Z356,Z356⟩,(R (R Z1180 u95 95) u119 119),Z2017,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z565,(R Z4097 u57 57),Z565,Z565⟩,Z1394,Z2230,Z3647⟩,⟨⟨Z752,(R Z4165 u57 57),Z752,Z752⟩,(R u63 (R u31 Z1557 31) 63),Z2594,Z3874⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3975,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1011 82),Z1866,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4046,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,(R Z2062 u112 112),Z3323⟩,⟨⟨Z614,Z4114,Z614,Z614⟩,Z1430,(R Z2272 u112 112),Z3733⟩,⟨Z790,Z1649,Z2654,Z3906⟩⟩,⟨⟨⟨Z275,Z3994,Z275,Z275⟩,Z1065,Z1905,Z2994⟩,⟨⟨Z486,(R Z4062 u57 57),Z486,Z486⟩,Z1274,Z2115,Z3436⟩,⟨⟨Z650,Z4131,Z650,Z650⟩,(R u125 Z1482 125),Z2342,Z3774⟩,⟨(R Z825 u112 112),(R u98 Z1730 98),Z2696,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3946,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z914 82),Z1778,Z2761⟩,⟨⟨Z335,Z4018,Z335,Z335⟩,(R u82 Z1120 82),Z1985,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z546,Z4082,Z546,Z546⟩,(R u31 Z1346 31),Z2198,Z3579⟩,⟨⟨Z697,Z4153,Z697,Z697⟩,Z1534,Z2537,Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3963,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z981 18),(R u98 Z1828 98),Z2872⟩,⟨⟨Z381,Z4034,Z381,Z381⟩,Z1192,Z2025,Z3195⟩,⟨⟨Z588,Z4102,Z588,Z588⟩,Z1404,Z2240,Z3680⟩,⟨(R (R Z773 u95 95) u111 111),(R u63 (R u31 Z1566 31) 63),(R (R Z2619 u55 55) u59 59),Z3878⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3979,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1032,Z1881,Z2948⟩,⟨⟨(R u65 Z443 65),Z4050,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1226,Z2071,Z3333⟩,⟨⟨Z618,Z4118,Z618,Z618⟩,Z1438,(R (R Z2297 u47 47) u61 61),Z3739⟩,⟨Z795,(R (R Z1656 u95 95) u128 128),Z2665,Z3911⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z3999 u112 112),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1072,(R u98 Z1932 98),Z3007⟩,⟨⟨(R Z506 u66 66),Z4066,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1286,(R u98 Z2145 98),Z3449⟩,⟨⟨Z656,(R Z4135 u112 112),Z656,Z656⟩,(R u125 Z1492 125),Z2362,Z3789⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),Z2706,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3950,(R u1 Z92 1),(R u1 Z92 1)⟩,Z949,Z1791,Z2768⟩,⟨⟨Z342,Z4022,Z342,Z342⟩,(R Z1152 u55 55),(R Z2006 u111 111),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z554,Z4088,Z554,Z554⟩,Z1370,(R (R Z2217 u111 111) u123 123),Z3610⟩,⟨⟨Z719,Z4157,Z719,Z719⟩,Z1541,(R u34 (R u18 Z2551 18) 34),Z3859⟩⟩,⟨⟨⟨Z185,Z3967,Z185,Z185⟩,(R u82 Z997 82),(R u98 Z1838 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z399,Z4038,Z399,Z399⟩,Z1210,Z2031,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z597,Z4106,Z597,Z597⟩,Z1421,Z2253,Z3686⟩,⟨Z777,(R u63 (R u31 Z1572 31) 63),Z2636,Z3896⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3983,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1045,Z1893,Z2958⟩,⟨⟨(R u65 Z450 65),Z4054,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1235,Z2094,Z3341⟩,⟨⟨Z627,Z4122,Z627,Z627⟩,Z1442,(R u125 Z2321 125),Z3759⟩,⟨Z805,(R u34 (R u1 Z1668 1) 34),Z2678,(R Z3915 u57 57)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4005,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1081 18),(R u98 Z1943 98),Z3017⟩,⟨⟨Z512,(R Z4070 u112 112),Z512,Z512⟩,(R u18 Z1308 18),(R u98 Z2154 98),Z3488⟩,⟨⟨Z660,(R Z4139 u112 112),Z660,Z660⟩,Z1503,(R Z2378 u112 112),Z3801⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3939,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z902 82),Z1754,Z2736⟩,⟨⟨Z310,Z4010,Z310,Z310⟩,(R u82 Z1107 82),Z1955,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z521,Z4075,Z521,Z521⟩,(R u82 Z1325 82),(R u98 Z2163 98),Z3517⟩,⟨⟨Z670,Z4145,Z670,Z670⟩,Z1520,(R (R Z2459 u47 47) u64 64),Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3956,(R u65 Z117 65),(R u65 Z117 65)⟩,Z961,Z1799,Z2789⟩,⟨⟨Z348,Z4027,Z348,Z348⟩,(R Z1176 u95 95),Z2013,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z559,Z4094,Z559,Z559⟩,(R (R Z1390 u95 95) u123 123),Z2223,Z3637⟩,⟨⟨Z724,(R Z4162 u57 57),Z724,Z724⟩,Z1550,(R u98 (R u82 Z2583 82) 98),Z3866⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3972 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1008 82),Z1855,(R Z2908 u119 119)⟩,⟨⟨Z406,Z4043,Z406,Z406⟩,Z1215,Z2053,Z3318⟩,⟨⟨Z610,(R Z4111 u57 57),Z610,Z610⟩,Z1427,Z2269,Z3721⟩,⟨Z787,Z1643,Z2647,Z3902⟩⟩,⟨⟨⟨Z249,Z3988,Z249,Z249⟩,Z1058,Z1901,Z2984⟩,⟨⟨Z471,Z4059,Z471,Z471⟩,Z1265,Z2109,Z3397⟩,⟨⟨Z646,Z4128,Z646,Z646⟩,Z1478,Z2332,Z3764⟩,⟨Z815,(R u98 (R u65 Z1695 65) 98),Z2690,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3943,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z909 82),Z1766,(R Z2749 u119 119)⟩,⟨⟨Z331,Z4014,Z331,Z331⟩,(R u82 Z1114 82),(R (R Z1982 u47 47) u55 55),Z3112⟩,⟨⟨Z543,Z4079,Z543,Z543⟩,(R u82 Z1332 82),(R (R Z2193 u47 47) u59 59),Z3543⟩,⟨⟨Z693,Z4149,Z693,Z693⟩,Z1529,(R Z2512 u57 57),Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3960,(R u65 Z127 65),(R u65 Z127 65)⟩,Z966,Z1824,Z2804⟩,⟨⟨Z365,(R Z4031 u57 57),Z365,Z365⟩,(R (R Z1181 u95 95) u119 119),Z2019,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z573,(R Z4098 u57 57),Z573,Z573⟩,Z1397,Z2233,Z3654⟩,⟨⟨Z755,(R Z4166 u57 57),Z755,Z755⟩,(R u63 (R u31 Z1560 31) 63),Z2597,Z3875⟩⟩,⟨⟨⟨Z218,Z3976,Z218,Z218⟩,Z1021,Z1867,(R u125 Z2943 125)⟩,⟨⟨(R u65 Z437 65),(R Z4047 u57 57),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,(R Z2063 u112 112),Z3325⟩,⟨⟨Z615,(R Z4115 u112 112),Z615,Z615⟩,Z1432,(R Z2274 u112 112),Z3735⟩,⟨Z792,(R Z1653 u95 95),Z2655,Z3907⟩⟩,⟨⟨⟨Z287,Z3995,Z287,Z287⟩,Z1069,(R u34 Z1911 34),Z2995⟩,⟨⟨Z491,Z4063,Z491,Z491⟩,Z1277,(R u34 Z2122 34),Z3439⟩,⟨⟨Z651,Z4132,Z651,Z651⟩,(R u125 Z1483 125),Z2343,Z3784⟩,⟨(R Z829 u112 112),(R u98 Z1731 98),Z2697,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R Z916 u66 66) 82),Z1780,Z2762⟩,⟨⟨Z336,Z4019,Z336,Z336⟩,(R u82 Z1121 82),Z1991,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z548,Z4084,Z548,Z548⟩,(R u31 Z1347 31),Z2200,Z3596⟩,⟨⟨Z700,Z4154,Z700,Z700⟩,Z1538,Z2538,Z3849⟩⟩,⟨⟨⟨Z146,Z3964,Z146,Z146⟩,(R u18 Z983 18),(R u98 Z1829 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z382,Z4035,Z382,Z382⟩,Z1198,Z2026,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z590,Z4103,Z590,Z590⟩,Z1410,Z2241,Z3682⟩,⟨(R (R Z774 u95 95) u111 111),(R u63 (R u31 Z1568 31) 63),(R (R Z2620 u55 55) u59 59),Z3879⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3980,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1038,Z1882,(R u125 Z2955 125)⟩,⟨⟨(R u65 Z446 65),Z4051,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1228,Z2077,Z3335⟩,⟨⟨Z622,Z4119,Z622,Z622⟩,Z1439,(R (R Z2299 u47 47) u61 61),Z3741⟩,⟨Z796,(R (R Z1657 u95 95) u128 128),Z2666,Z3912⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4000 u112 112),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1074,(R u98 Z1937 98),Z3013⟩,⟨⟨(R Z509 u66 66),Z4067,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1288,(R u98 Z2148 98),Z3458⟩,⟨⟨Z657,(R Z4136 u112 112),Z657,Z657⟩,(R u125 Z1493 125),Z2375,Z3791⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1737 98),Z2710,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3951,(R u1 Z99 1),(R u1 Z99 1)⟩,Z950,Z1792,Z2773⟩,⟨⟨Z343,Z4023,Z343,Z343⟩,Z1156,(R (R Z2008 u111 111) u119 119),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z555,Z4090,Z555,Z555⟩,Z1375,(R Z2218 u111 111),Z3613⟩,⟨⟨Z720,Z4158,Z720,Z720⟩,Z1542,(R u34 (R u18 Z2557 18) 34),Z3860⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3968,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z998 82),(R u98 Z1839 98),Z2897⟩,⟨⟨Z400,Z4039,Z400,Z400⟩,Z1211,Z2040,(R u125 Z3210 125)⟩,⟨⟨Z598,Z4107,Z598,Z598⟩,Z1423,Z2257,Z3688⟩,⟨Z781,(R u63 (R u31 Z1573 31) 63),(R (R Z2641 u119 119) u123 123),Z3897⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3984,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1051,Z1894,(R Z2962 u123 123)⟩,⟨⟨(R u65 Z452 65),Z4055,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1259 u57 57),Z2100,Z3343⟩,⟨⟨Z628,Z4123,Z628,Z628⟩,Z1444,(R u125 Z2322 125),Z3760⟩,⟨Z806,(R u34 (R u1 Z1669 1) 34),Z2679,Z3916⟩⟩,⟨⟨⟨Z300,Z4006,Z300,Z300⟩,(R u18 Z1089 18),(R u98 Z1944 98),Z3071⟩,⟨⟨Z515,Z4071,Z515,Z515⟩,(R u82 Z1316 82),(R u98 Z2157 98),Z3491⟩,⟨⟨Z666,(R Z4140 u112 112),Z666,Z666⟩,Z1504,(R Z2379 u112 112),Z3805⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R Z1745 u66 66) 98),(R (R Z2726 u55 55) u61 61),Z3935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
