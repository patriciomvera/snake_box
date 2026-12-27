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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 128657491050586) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 434217) (lf 132505178595533) (lf 3277107)) (node (lf 43433863553039) (lf 1466419) (lf 53332287234073) (lf 3391869)) (node (lf 87421443301523) (lf 1414163272303001626) (lf 136905372803303) (lf 10603577374)) (node (lf 51131384569877) (lf 7896134315035445444742) (lf 139104933028053) (lf 16241836086))) (node (node (node (lf 10134560903) (lf 1982565) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 133605361361107) (lf 3522881)) (node (lf 97316511015049) (lf 7852204085) (lf 1558296054712647706) (lf 9664462864)) (node (lf 6715326495144419672198) (lf 106115557138589) (lf 1062978719843958954) (lf 376867)) (node (lf 1288047087694594070) (lf 14027399305) (lf 136905573990584) (lf 113262583201856))) (node (node (node (lf 110511187435657) (lf 138555109113976) (lf 110511187435657) (lf 110511187435657)) (lf 129204227498123) (lf 14832804051) (lf 3424599)) (node (lf 3422724115) (lf 101717107957927) (lf 1135028616763703500) (lf 10201096216)) (node (lf 101715094446217) (lf 106115490054304) (lf 876647) (lf 15704809578)) (node (lf 35736342749209) (lf 8634058123378647646346) (lf 1711436585126035516) (lf 1876163))) (node (node (lf 15944059559947) (lf 3288719375) (lf 119311441748167) (lf 3309929)) (node (lf 99516339626131) (lf 136901614297269) (lf 1908965) (lf 10469359644)) (node (lf 87421711769739) (lf 1745097) (lf 16443662563) (lf 15435874350)) (node (lf 106113677910173) (lf 1695823) (lf 3424537) (lf 131955220676686)))) (node (node (node (node (lf 1597575) (lf 138553095848026) (lf 1597575) (lf 1597575)) (lf 1482915) (lf 132505178595473) (lf 3424567)) (node (lf 87420906365063) (lf 100617462112403) (lf 136903762043081) (lf 83572547584016)) (node (lf 100615985504407) (lf 846779546229620890) (lf 136904835915945) (lf 13087522846)) (node (lf 86322065875085) (lf 7047028807) (lf 9298276040563618513076) (lf 113262180548666))) (node (node (node (lf 11208351879) (lf 128658296356966) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 133605092909203) (lf 3293509)) (node (lf 114910844559501) (lf 12148170901) (lf 14698569931) (lf 131951059927056)) (node (lf 1253401) (lf 139101174472861) (lf 139104396091627) (lf 12886237248)) (node (lf 88521357582479) (lf 8560262142083443769480) (lf 2072795) (lf 126456722931776))) (node (node (lf 2885787659) (lf 7315365933) (lf 16443449557) (lf 3440987)) (node (lf 10403094675) (lf 101167352135846) (lf 1585320401323098192) (lf 119856968712216)) (node (lf 7969714099905612644488) (lf 581699) (lf 843823) (lf 16644333688)) (node (lf 53330676293663) (lf 5436448781) (lf 3260675) (lf 16107724912))) (node (node (lf 86321394720907) (lf 35737416622121) (lf 118761685926086) (lf 3482023)) (node (lf 117110136348821) (lf 136901614297257) (lf 57731273252903) (lf 13087506460)) (node (lf 120407060603019) (lf 1026937276964864194) (lf 16309313747) (lf 16643981358)) (node (lf 88521223381137) (lf 113813078204559) (lf 3490077) (lf 119861129461846)))) (node (node (node (node (lf 1335443) (lf 16107044960) (lf 1335443) (lf 1335443)) (lf 1482925) (lf 1080978823225868432) (lf 3391803)) (node (lf 113810124955783) (lf 6863008549520194945170) (lf 136903761928345) (lf 9664053264)) (node (lf 118209782161559) (lf 68723570860085) (lf 9150634525732254580904) (lf 10603986974)) (node (lf 103914386137229) (lf 7047028745) (lf 1693419988130267224) (lf 15369453626))) (node (node (node (lf 13356032135) (lf 131957099724906) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 6241820755) (lf 3162443)) (node (lf 7674566190327676371080) (lf 16443187381) (lf 53332555817037) (lf 85772107743256)) (node (lf 84122774184073) (lf 1581121) (lf 139104396091565) (lf 14362001443)) (node (lf 87971601793166) (lf 120410416455883) (lf 1990843) (lf 138551351017536))) (node (node (lf 10403029131) (lf 12685025453) (lf 16443416725) (lf 3408225)) (node (lf 14161207443) (lf 1515577) (lf 133606435250403) (lf 126454038577176)) (node (lf 7969822190145161560200) (lf 1663171) (lf 132507057856721) (lf 12885426222)) (node (lf 53328528777233) (lf 15906480331) (lf 3514795) (lf 16913031292))) (node (node (lf 112710479093899) (lf 132504104607917) (lf 118211594469526) (lf 3375481)) (node (lf 1237015) (lf 136901614280857) (lf 127008828350631) (lf 10469769244)) (node (lf 102815008776331) (lf 118211393167559) (lf 2007157) (lf 13087719478)) (node (lf 725166411895472272) (lf 113813011087502) (lf 3440927) (lf 128657222615126)))) (node (node (node (node (lf 4764803079) (lf 15436914790) (lf 4764803079) (lf 4764803079)) (lf 1368103) (lf 12470386349580669698066) (lf 3375425)) (node (lf 1187857) (lf 1482805) (lf 1117012018962432152) (lf 13087408144)) (node (lf 100615985488007) (lf 68723839311901) (lf 7181262891) (lf 131951999451166)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 136905641238745) (lf 16241868858))) (node (node (node (lf 84122371432583) (lf 16242311280) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 7852499029) (lf 3162451)) (node (lf 7674638256168252833928) (lf 9002857885867424759956) (lf 68725987057693) (lf 10200924184)) (node (lf 119307817394327) (lf 106115557171361) (lf 925803) (lf 1335397)) (node (lf 18144022470673) (lf 120410416439435) (lf 1135040162709586106) (lf 14362894422))) (node (node (lf 13624270987) (lf 15906349229) (lf 12617969311018801217558) (lf 3514795)) (node (lf 7748434236364146507923) (lf 35737953443865) (lf 860261) (lf 136349643374616)) (node (lf 50031738724379) (lf 1646787) (lf 132506990739632) (lf 14362001454)) (node (lf 53330676293657) (lf 15906611405) (lf 3178773) (lf 13825253454))) (node (node (lf 918828892453707914) (lf 132503030800529) (lf 66526963769431) (lf 3506553)) (node (lf 47830836387863) (lf 136901614182553) (lf 127008761233574) (lf 16241623068)) (node (lf 8043618171440365453450) (lf 127008023109831) (lf 13724936101521842143284) (lf 15369420854)) (node (lf 1368227) (lf 53331750395921) (lf 3195173) (lf 138552827412566))))) (node (node (node (node (node (lf 1138823) (lf 131956025983066) (lf 1138823) (lf 1138823)) (lf 10773348927599370633250) (lf 114912858316945) (lf 3309875)) (node (lf 43433863667727) (lf 11289650596080848748562) (lf 66526963769369) (lf 3416479)) (node (lf 100615582834835) (lf 1414163272302936090) (lf 132506789404873) (lf 100066161770526)) (node (lf 85837127663781805736280084) (lf 8486430125394151096454) (lf 139104933028021) (lf 138550679928886))) (node (node (node (lf 11208302727) (lf 1982693) (lf 11208302727) (lf 11208302727)) (lf 819747502366670982) (lf 133604958691475) (lf 3547567)) (node (lf 97317584773263) (lf 7852236853) (lf 1558296054712582170) (lf 15369109520)) (node (lf 7895918115861830975622) (lf 139101174472885) (lf 1941613) (lf 1335342)) (node (lf 1288047087694594062) (lf 15638143177) (lf 136904768684216) (lf 119859653066816))) (node (node (lf 900812294115631238) (lf 1053944578930204834) (lf 16443416787) (lf 3539287)) (node (lf 5570224147) (lf 101717107957911) (lf 1135028616763703452) (lf 13087473688)) (node (lf 119309428007061) (lf 106115489988768) (lf 876623) (lf 16107462768)) (node (lf 53328528793625) (lf 5436448843) (lf 16980549821) (lf 15436636262))) (node (node (lf 24740957921293) (lf 3154468879) (lf 119311441748119) (lf 3244397)) (node (lf 99516339658901) (lf 106115288719529) (lf 1941733) (lf 100066027552796)) (node (lf 102815008792731) (lf 1876169) (lf 16443662547) (lf 15704342574)) (node (lf 88521357598865) (lf 114912858300615) (lf 3490073) (lf 16242032718)))) (node (node (node (node (lf 1204363) (lf 1876064) (lf 1204363) (lf 1204363)) (lf 1417385) (lf 132505178579089) (lf 3506487)) (node (lf 113809185431687) (lf 133602945179827) (lf 119311441666201) (lf 85771570872336)) (node (lf 118208171548823) (lf 1548349) (lf 136905372803273) (lf 113260301500446)) (node (lf 103914386186389) (lf 5973352521) (lf 9298262528114529304756) (lf 117660227125306))) (node (node (node (lf 13355835527) (lf 131956831289446) (lf 13355835527) (lf 13355835527)) (lf 12416524455) (lf 8043744303020015894674) (lf 3342661)) (node (lf 114910844559497) (lf 16443154611) (lf 990912328639266970) (lf 16241524752)) (node (lf 84628054252200188107210772) (lf 139100905906333) (lf 132507057873101) (lf 1597603)) (node (lf 720663361889681550) (lf 1663051) (lf 2072763) (lf 128655746220096))) (node (node (lf 1812062219) (lf 7315234829) (lf 14564368533) (lf 3490139)) (node (lf 12013707411) (lf 101167352135830) (lf 1585320401323098144) (lf 10201333784)) (node (lf 7969822190145161576596) (lf 614467) (lf 647215) (lf 16912769148)) (node (lf 35736342732825) (lf 7315496973) (lf 3293443) (lf 1982531))) (node (node (lf 95117487743115) (lf 35737416622097) (lf 972895731106496662) (lf 3309941)) (node (lf 810733705035423890) (lf 136901614297241) (lf 128108608643271) (lf 113260167282716)) (node (lf 120409073885339) (lf 1630279) (lf 16309313715) (lf 16912449582)) (node (lf 106113677893785) (lf 114363102478534) (lf 3522845) (lf 14362083414)))) (node (node (node (node (lf 1597587) (lf 1982560) (lf 1597587) (lf 1597587)) (lf 1876141) (lf 1728595) (lf 3506491)) (node (lf 711647915559436422) (lf 8929043885775664726162) (lf 1117012018962530504) (lf 100065222246416)) (node (lf 100615985488019) (lf 68723570860077) (lf 9150666052578913616040) (lf 15369224222)) (node (lf 6936696433977169445004) (lf 99135754527527676485877768) (lf 1693419988130136120) (lf 126456320278586))) (node (node (node (lf 40133315338247) (lf 16242262122) (lf 40133315338247) (lf 40133315338247)) (lf 11879653513) (lf 7852433491) (lf 3293515)) (node (lf 7674638247921714299016) (lf 12685058197) (lf 68725987057755) (lf 86871619387416)) (node (lf 101715094462613) (lf 1441187618913452064) (lf 132507057627309) (lf 14362632278)) (node (lf 87971601760398) (lf 129206509478091) (lf 1925339) (lf 13825065027))) (node (node (lf 13624254603) (lf 11879686285) (lf 9003002018649834406036) (lf 3440993)) (node (lf 12013756563) (lf 35737953558553) (lf 8634112179769926238370) (lf 128653061865496)) (node (lf 1269787) (lf 1728707) (lf 132507057660081) (lf 548910)) (node (lf 53330676293661) (lf 13758980237) (lf 3547567) (lf 117661569302606))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 1777753) (lf 3408249)) (node (lf 17044108140563) (lf 106115288604825) (lf 127558852821190) (lf 15369207836)) (node (lf 120407194820747) (lf 127007486189767) (lf 68727597867093) (lf 113261912113206)) (node (lf 864779649745617040) (lf 1712209) (lf 3490079) (lf 131955757547606)))) (node (node (node (node (lf 1543626759) (lf 15704342629) (lf 1543626759) (lf 1543626759)) (lf 30239724199943) (lf 120410953392339) (lf 3408193)) (node (lf 82209907429036952849072136) (lf 3825639475) (lf 1117012018828214424) (lf 113259361976336)) (node (lf 118208171532423) (lf 106115557187765) (lf 15906726115) (lf 16241639454)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 136904835801273) (lf 136351925076026))) (node (node (node (lf 92919001325703) (lf 136355548954736) (lf 92919001325703) (lf 92919001325703)) (lf 15637749897) (lf 6241820693) (lf 3293523)) (node (lf 1204243) (lf 1499191) (lf 139103053766813) (lf 100065759117336)) (node (lf 101715094462601) (lf 106115288670369) (lf 925799) (lf 1876131)) (node (lf 35736342749213) (lf 129206509461643) (lf 1711436585663037532) (lf 14631329882))) (node (node (lf 13624369291) (lf 15906218125) (lf 1540279456911474710) (lf 3539297)) (node (lf 1220629) (lf 66524816023577) (lf 893029) (lf 138548666662936)) (node (lf 50029859659787) (lf 1679555) (lf 132506990543024) (lf 14630469678)) (node (lf 53330676293649) (lf 14832738445) (lf 3277077) (lf 15369617486))) (node (node (lf 1171471) (lf 132504104607889) (lf 53332287348761) (lf 3187075)) (node (lf 47832447000599) (lf 9150418326558640242840) (lf 1908841) (lf 136349911810076)) (node (lf 8043618172539877081226) (lf 118211393151111) (lf 139104933028083) (lf 126456051843126)) (node (lf 1400995) (lf 53331750363153) (lf 3227941) (lf 14630518874))))) (node (node (node (node (node (lf 1204359) (lf 16242131034) (lf 1204359) (lf 1204359)) (lf 1384611) (lf 132505178595529) (lf 3326259)) (node (lf 87420906365067) (lf 11289668610479358230546) (lf 136903762043093) (lf 3441021)) (node (lf 118207768879251) (lf 1414162721943142426) (lf 132506789404841) (lf 102265185058846)) (node (lf 85837127663781805736280076) (lf 8486466154191170060422) (lf 136905641074869) (lf 105565599039546))) (node (node (node (lf 13355786375) (lf 16644874360) (lf 13355786375) (lf 13355786375)) (lf 1035920284480454790) (lf 133605361377491) (lf 3178821)) (node (lf 114910844559503) (lf 12416622771) (lf 1558295504352788506) (lf 126453501706256)) (node (lf 7896026202252887867526) (lf 106115557073053) (lf 68727060930667) (lf 12215148598)) (node (lf 1288047087694561294) (lf 14564270217) (lf 2072819) (lf 12885688384))) (node (node (lf 900812294652502150) (lf 3020251149) (lf 14295916693) (lf 3359067)) (node (lf 3422773267) (lf 101717107859607) (lf 1135028616763637916) (lf 113259898847256)) (node (lf 119309428072601) (lf 106115221553312) (lf 876591) (lf 1982499)) (node (lf 35736342749201) (lf 7315497035) (lf 3162371) (lf 15704342595))) (node (node (lf 42333143965709) (lf 1450033) (lf 119311441649815) (lf 3309933)) (node (lf 117108525703317) (lf 106115288719513) (lf 2007269) (lf 102265050841116)) (node (lf 120407194837147) (lf 1745101) (lf 16443662515) (lf 16107044910)) (node (lf 106113677910169) (lf 114912858300559) (lf 3522841) (lf 136353267253326)))) (node (node (node (node (lf 1335435) (lf 15435874400) (lf 1335435) (lf 1335435)) (lf 1482921) (lf 132505178546321) (lf 3522871)) (node (lf 113810124972175) (lf 133603213631667) (lf 136903762043033) (lf 86871082516496)) (node (lf 100615582834823) (lf 35738222026781) (lf 136905372803241) (lf 117658348077086)) (node (lf 103914386186381) (lf 7047094345) (lf 9298276040562678857908) (lf 119859250413626))) (node (node (node (lf 11208417415) (lf 16242229350) (lf 11208417415) (lf 11208417415)) (lf 11342766217) (lf 8929206032956583854226) (lf 3162439)) (node (lf 114910844690577) (lf 12685090997) (lf 1810525) (lf 136349106503696)) (node (lf 84628054252200188107210760) (lf 9298023808194401697964) (lf 132507057873069) (lf 13825064995)) (node (lf 720663361889681550) (lf 58829979639883) (lf 1990891) (lf 131954281152576))) (node (node (lf 5033385995) (lf 11879686315) (lf 16443482325) (lf 3318163)) (node (lf 10403111059) (lf 101167352037526) (lf 1585320401323032608) (lf 10201374744)) (node (lf 7969822186296669536392) (lf 680003) (lf 1974385) (lf 12214255662)) (node (lf 53328528777241) (lf 14027432139) (lf 3326211) (lf 1982659))) (node (node (lf 112709673787531) (lf 62126769446959) (lf 118761685926038) (lf 3342709)) (node (lf 954862087250813074) (lf 106115288703129) (lf 128108608643239) (lf 117658213859356)) (node (lf 102815008776339) (lf 47833655336967) (lf 16309182643) (lf 102266795671606)) (node (lf 106113677893777) (lf 114363102478478) (lf 3359007) (lf 14362124374)))) (node (node (node (node (lf 873787397950750854) (lf 16643981408) (lf 873787397950750854) (lf 873787397950750854)) (lf 1876149) (lf 50033618231379) (lf 3522875)) (node (lf 927820697673220230) (lf 8929061900174174208146) (lf 977398781112287384) (lf 102264245534736)) (node (lf 118208171532435) (lf 68723570860061) (lf 7315742795) (lf 126454441230366)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 1693419987324829752) (lf 128655343566906))) (node (node (node (lf 22541666230281) (lf 136355146301546) (lf 22541666230281) (lf 22541666230281)) (lf 15637815465) (lf 5704933397) (lf 3342667)) (node (lf 7674638256168252850316) (lf 16443220149) (lf 53332555816989) (lf 10200834072)) (node (lf 119307280507029) (lf 1441187618913386528) (lf 9298240007368016167084) (lf 14631067738)) (node (lf 87421510402190) (lf 113813212455051) (lf 1925307) (lf 13826023502))) (node (node (lf 10403045515) (lf 15906250925) (lf 1761367) (lf 3473761)) (node (lf 14161240211) (lf 66524816023607) (lf 8929260084949279064226) (lf 131951596797976)) (node (lf 32437673631771) (lf 1859779) (lf 132506789224625) (lf 1597486)) (node (lf 35736342700049) (lf 14832771277) (lf 3244301) (lf 119860592590926))) (node (node (lf 112710479126669) (lf 106114751733905) (lf 53332287348821) (lf 3424633)) (node (lf 17044108140551) (lf 136902151184553) (lf 127558852821158) (lf 128653330300956)) (node (lf 8043618172539944263826) (lf 127008023060679) (lf 68727597867061) (lf 119858981978166)) (node (lf 864779649611399312) (lf 62128917192783) (lf 3522847) (lf 16242098262)))) (node (node (node (node (lf 2617368583) (lf 15705350250) (lf 2617368583) (lf 2617368583)) (lf 100616656707719) (lf 133605092925651) (lf 3440961)) (node (lf 79724190736521) (lf 3557187605) (lf 1794139) (lf 117657408552976)) (node (lf 118209782210711) (lf 106115557187757) (lf 15906726091) (lf 136350046027806)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 136905574121688) (lf 138550948364346))) (node (node (node (lf 110511187370119) (lf 16644980856) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 7852433429) (lf 3359063)) (node (lf 1543675923) (lf 1396146674501828630) (lf 139103053717661) (lf 102264782405656)) (node (lf 119307280507017) (lf 869298094524989600) (lf 925775) (lf 15436374118)) (node (lf 53328528793629) (lf 8043708269824413548682) (lf 1711436585663037500) (lf 1597536))) (node (node (lf 13624500363) (lf 8707709976289488486540) (lf 1540279456911376406) (lf 3178857)) (node (lf 10182981059645553156114) (lf 66524279021593) (lf 958565) (lf 86871887822876)) (node (lf 50031738740763) (lf 1745091) (lf 132506722107568) (lf 786478)) (node (lf 88521357631641) (lf 15906480269) (lf 3326229) (lf 126457662455886))) (node (node (lf 17043571204107) (lf 864788446778294416) (lf 66526426882073) (lf 3219847)) (node (lf 47830836371463) (lf 9150449853405299277976) (lf 66527500509225) (lf 138548935098396)) (node (lf 1286173) (lf 127007486173319) (lf 136905641320661) (lf 128655075131446)) (node (lf 1466531) (lf 62128917192721) (lf 3260709) (lf 15369715802))))) (node (node (node (node (node (lf 1335431) (lf 136354072559706) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 114912858284177) (lf 3359031)) (node (lf 113809185431691) (lf 102816619602099) (lf 119311441764505) (lf 3383707)) (node (lf 87421443301511) (lf 12685107379) (lf 136904835915977) (lf 105563719991326)) (node (lf 103914654638235) (lf 5436416071) (lf 9298276040563618513108) (lf 13087752250))) (node (node (node (lf 10134610055) (lf 16913309820) (lf 10134610055) (lf 10134610055)) (lf 7046832169) (lf 120410953375891) (lf 3227973)) (node (lf 97316510998665) (lf 12685058227) (lf 14832853203) (lf 128652524994576)) (node (lf 7896026205551422750854) (lf 139101174472877) (lf 110016382146554406048989228) (lf 12483584058)) (node (lf 1288046537603203086) (lf 15638012041) (lf 2072811) (lf 15369502784))) (node (node (lf 1006739467) (lf 7315234859) (lf 14832836821) (lf 3391835)) (node (lf 5570453523) (lf 100617327796375) (lf 53332555800657) (lf 117657945423896)) (node (lf 6789122479188201341064) (lf 1597507) (lf 843855) (lf 1982627)) (node (lf 53328528793617) (lf 6241787981) (lf 3227907) (lf 15705071722))) (node (node (lf 9887797121270329483274) (lf 35737416622125) (lf 118211661586583) (lf 3285391)) (node (lf 117110136316053) (lf 136902151184567) (lf 1892455) (lf 105563585773596)) (node (lf 120407060603027) (lf 1876181) (lf 134706483585203) (lf 1982510)) (node (lf 106113677910161) (lf 114912858267791) (lf 3391773) (lf 138552290541646)))) (node (node (node (node (lf 1597579) (lf 15704342624) (lf 1597579) (lf 1597579)) (lf 1876137) (lf 941365585509941392) (lf 3359035)) (node (lf 113810124955787) (lf 133602945163411) (lf 136903762026649) (lf 10939924496)) (node (lf 118207768879239) (lf 68723839311931) (lf 8855486620552901755048) (lf 119857371365406)) (node (lf 103914654638221) (lf 5436416009) (lf 2039929) (lf 12483035194))) (node (node (node (lf 13355901063) (lf 138553901154406) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 8929206034056095482002) (lf 3457353)) (node (lf 6493974569610265067656) (lf 12416622741) (lf 53332555817045) (lf 138548129792016)) (node (lf 84628054252200188107194376) (lf 9298010295745849426076) (lf 139104396091597) (lf 13825761358)) (node (lf 87971601793174) (lf 99740291179273090748661770) (lf 1990875) (lf 16241918016))) (node (node (lf 9597722763) (lf 15906218155) (lf 14832803989) (lf 3375457)) (node (lf 12013723795) (lf 100617260679318) (lf 1585320401054597152) (lf 15369175064)) (node (lf 7969822190145161576584) (lf 1630403) (lf 7584194641) (lf 12482723886)) (node (lf 35736342732817) (lf 14832738507) (lf 3449251) (lf 16644595832))) (node (node (lf 95118293049483) (lf 106114751766673) (lf 118761685827734) (lf 3252619)) (node (lf 954862087519248530) (lf 136902151184565) (lf 128108608413863) (lf 119857237147676)) (node (lf 120407194820755) (lf 98531217785703672605851654) (lf 1099011914909499570) (lf 105565330604086)) (node (lf 106113677861009) (lf 114363102445710) (lf 3408159) (lf 15369683030)))) (node (node (node (node (lf 1006706695) (lf 16912449632) (lf 1006706695) (lf 1006706695)) (lf 1026919682631073954) (lf 50033618214931) (lf 3350935)) (node (lf 927828394254614662) (lf 8929061901273685835922) (lf 1117012018962530456) (lf 105562780467216)) (node (lf 118209782145171) (lf 68723839311925) (lf 7315742763) (lf 128653464518686)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 13872496542763149099064) (lf 131953878499386))) (node (node (node (lf 40133852274697) (lf 138554169589866) (lf 40133852274697) (lf 40133852274697)) (lf 12416524425) (lf 7852466261) (lf 3244369)) (node (lf 7674638256168252850312) (lf 16443154581) (lf 68725718605853) (lf 10939990040)) (node (lf 101715631349911) (lf 1441187618644951072) (lf 9298226494919463764140) (lf 1335392)) (node (lf 1318945) (lf 129207314800843) (lf 1794235) (lf 14362001475))) (node (node (lf 11476787339) (lf 12684992653) (lf 1540279456911474758) (lf 3490145)) (node (lf 14161436819) (lf 66524279136281) (lf 8929278099347788546210) (lf 16241590296)) (node (lf 50029859676187) (lf 11953940565911115726914) (lf 132506990739664) (lf 13825065006)) (node (lf 53328528744465) (lf 15906513101) (lf 3522833) (lf 13825212494))) (node (node (lf 112711552966797) (lf 132504104607913) (lf 53332287348809) (lf 3449251)) (node (lf 30238650343447) (lf 136902151184537) (lf 127558852591782) (lf 131951865233436)) (node (lf 8043618172539944263818) (lf 118210990497927) (lf 13724918087123332661300) (lf 12214599734)) (node (lf 417827) (lf 53331750412305) (lf 3178789) (lf 136353804124246)))) (node (node (node (node (lf 9597689991) (lf 16108003440) (lf 9597689991) (lf 9597689991)) (lf 127005875314855) (lf 118211795902611) (lf 3506497)) (node (lf 97316511015053) (lf 7852171315) (lf 1558296054712647754) (lf 119856431841296)) (node (lf 118209782145159) (lf 106115557187741) (lf 15772442827) (lf 138549069316126)) (node (lf 17044242358287) (lf 15638077641) (lf 136905574121656) (lf 13087801408))) (node (node (node (lf 92919001391241) (lf 16913416316) (lf 92919001391241) (lf 92919001391241)) (lf 58827831894059) (lf 14564368595) (lf 3408215)) (node (lf 1812111379) (lf 1396146674501730326) (lf 139103053652125) (lf 105563317338136)) (node (lf 119309428007063) (lf 106115490054320) (lf 925743) (lf 15704342563)) (node (lf 18144022437905) (lf 8634004080183119200394) (lf 1711436585662906428) (lf 1597541))) (node (node (lf 7453250302387237781643) (lf 3288719403) (lf 1540278906820018198) (lf 3211625)) (node (lf 86321931657363) (lf 106115288719541) (lf 1876195) (lf 10940022812)) (node (lf 87421711769747) (lf 1679561) (lf 1085497268139327664) (lf 1876014)) (node (lf 88521357631633) (lf 8707854109071898132620) (lf 3375385) (lf 128656685744206))) (node (node (lf 25840603766799) (lf 1080961228892078224) (lf 53332287332377) (lf 3375485)) (node (lf 47832447049751) (lf 1414163272303001642) (lf 108807456308923179341512744) (lf 10940039198)) (node (lf 33537319477275) (lf 127008023044231) (lf 136905641320629) (lf 131953610063926)) (node (lf 1859747) (lf 101553901283135817486237712) (lf 3162419) (lf 126458467762266))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb2421c39d06d1 0xe541f6484587e6 0x14fc3b0484787e2 0x15243b248499056) (w 0x17b2424c8490a76 0x212e30c85ed8d0e 0x1b52426c6870c31 0x213e41d88110906)) (q (w 0xfb2428c15d0341 0x174c31048538806 0x187a42ac3370c43 0x215e2f983370ba2) (w 0x126a42cc6770ce9 0x122c1b4485b873a 0x19d433b865290bb 0x217e2f6864e8ceb))) (q (q (w 0x1a1c3074861834a 0x144a431c64f0c1f 0x9c1f74865845e 0x21a61e6884290cf) (w 0x101c1b4486b87de 0xed41b444038806 0x17d62e985f490db 0x11ba437c0ff10a1)) (q (w 0x15044154871821e 0x5740d1482b8a72 0x21ae43583f090e7 0x21d60e481c50d41) (w 0x17dc2ffc67b0bfd 0x14422fbc2030506 0xfaa43bc39909de 0x21ee2008879876a)))) (q (q (q (w 0x16f2158c2b10b19 0x1562188c5750622 0x11ba2dec55d07ae 0xda243ec395073a) (w 0x21fe1ca83830802 0x22060e180f70349 0x1862441c2a50521 0x14a42ab48858c1e)) (q (w 0x22262808558910f 0x212e19a884b0349 0x1942445c2ed042d 0x6ca446c6810d06) (w 0x42c0d7488f8216 0x52448c7010eb2 0x195a449c7b90e66 0x225630f86578cb2))) (q (q (w 0x182244bc2770689 0x217c26645cf8b9e 0x1a04341861a8c13 0x191634386448c37) (w 0x174430948998c9e 0x184634186109137 0x52325c89b0c95 0x5239ac7bb0e6a)) (q (w 0x5244dc74b0fa2 0x52394c79f0e52 0x5239bc7370f7a 0xcba393c7870e4e) (w 0xd041a2879f84a2 0x227e1bc83ea913b 0x2172445c2f31115 0x23c3eb485d890e))))) (q (q (q (q (w 0x2c0ba48a18e6e 0x1cec00a417582ee 0x181a39dc36902ef 0xa0418046078d0e) (w 0x190633b86409147 0x229e22e88a58be2 0x17c2343c6870c79 0x1c9400a45cf8b9e)) (q (w 0x4240a348a98ee2 0x1a1c32748ab85ca 0x1a063418680915b 0x18f22e8c5d10be5) (w 0x23c0d845f3909a 0x222a426c1710c7b 0x1db43bc8725063a 0x1fbc39982168e4b))) (q (q (w 0x22be31283568e67 0x1d2e413874b042d 0x209e29f854909fd 0x5b4458c101035d) (w 0x22d62bd85a09167 0xcd2455c1e51155 0x23c39448b7912a 0x7e40fe82ce9173)) (q (w 0x22e645c87a09177 0x22f61a7835308e1 0x167245fc6830c8d 0x9c41a148c18af6) (w 0x231602c80929187 0xe12463c3ef07d6 0x229c0d248c9869e 0x1c6429c87169197)))) (q (q (q (w 0xc3c18686fc919b 0x23462d887ae919f 0x234e37083190ed5 0x23563a8854b0f41) (w 0x235e1a7835509f1 0x5242bc8570349 0x5246cc7230eaa 0x5245dc8bd1176)) (q (w 0x3ba397c7b50e5e 0x14cc2ab40ef8552 0x89243fc36910fe 0xe7c288422583f2) (w 0x20c246dc55b0ab2 0xa5229dc5410a76 0x167a46ec2ab0aca 0x157246fc4e109ca))) (q (q (w 0x1d92470c39d0746 0x1d8a3b2c8310a8a 0x1d963b2853f0a72 0x238e3ac84790ed1) (w 0x1d74472c545101d 0x205c25b87fa91cf 0xd9420848e98de2 0xdf41f748eb86c2)) (q (w 0xc5411f830291db 0x23c6135833691df 0x15742ac83d70a6d 0x6ba479c20f0472) (w 0x106c23548f583ba 0x23e6118827c91ef 0xcba1d4c2390751 0x45400a48fb855a)))))) (q (q (q (q (q (w 0xfcc1f748fd8236 0x14de271853691ff 0x164a2e2c67b0b89 0xb543d549018906) (w 0xe544644903906a 0x241e01783ee920b 0x24161f8890507d9 0x1d42442c8850605)) (q (w 0xda216ac74d05aa 0x174c30a4909880a 0x185616b89008ba7 0x13560ff84df09a9) (w 0x6ca480c60f0cfd 0xedc1f8490b8122 0x156c1cf840e876f 0x19d42ca490d8ab2))) (q (q (w 0x243e06881ae8ceb 0x4c42e810508d5 0x244613a80ae88d7 0x155a489c5030aad) (w 0x19ec31c49158a46 0x19ec31846398c4a 0x245e04888d88c63 0x170248cc219057d)) (q (w 0x8ac16545258a4a 0xde41f8491b844a 0x247e02a83ec923b 0x11c2490c3150dcd) (w 0xda2491c02d0062 0xdc41f54925888e 0x1e8404888b8924f 0x24a61cb846c9173)))) (q (q (q (w 0x155c2ad82350a21 0x24b61bd84709257 0x1e12497c09107e1 0x8d42d148d191a2) (w 0x246e48d82ce9263 0x1ade36186b70029 0x1b0e1a282ad0685 0xd5c00085c50c49)) (q (w 0x189615383408b8b 0xbea102c2050029 0x24ce1a183410462 0x134a49ac0850361) (w 0x22dc26544d389be 0x130c1b284c4916f 0x131602d83f08987 0x21c249bc08f0365))) (q (q (w 0x24a4238487190ba 0xbc1bc81269253 0x24ee42f84ca9273 0xb2a49ec0f90341) (w 0x1a0c2f7493f8512 0xd416e812c9283 0xe7c1ca84f685bb 0xaf42e781a4872b)) (q (w 0x251618c83329287 0x251e233846508a5 0x1124a4c2770ab1 0x8dc4a5c0250736) (w 0x2536280855c846f 0x11744a7c8ad099d 0x254e0f5834092a3 0x2144323c9410c8d))))) (q (q (q (q (w 0xda24a0c15d0946 0x255647085590a66 0x255e2d985ad0859 0x6824acc85f099d) (w 0x11ec453495b82aa 0x112453c93d01f2 0x257605c80b5003e 0x128a4afc37908e1)) (q (w 0xa446349618966 0x16c48f496387de 0x128444c84ca923f 0x173430b863492cb) (w 0x6aa2e6c001075e 0x69231ac08503c6 0x6824b3c45b114a 0x584370496992b2))) (q (q (w 0x25ae0e181cd0e02 0x25b610f850509e9 0xd124b7c4830995 0x70c35c497184ea) (w 0x25d618f895292e7 0xd5a073c0e70299 0xe40a3462b8c56 0x25e609d80ae92ef)) (q (w 0xccc4bdc61b0b81 0xd124bec30f03b2 0x18844a2488b9116 0x188c306497f8cb6) (w 0x26061f983ea8c1b 0x260e1f6802b07d5 0x1c024c2c3150601 0xe124c3c691011a)))) (q (q (q (w 0x68a1c2c3eb1306 0xb4112485f90be 0x1b824c4c2c90596 0xc2c0a9817f032e) (w 0x3fc0d0417f836e 0x18a4326866a9317 0x222a4c6c3570af2 0x1d4434886b904f6)) (q (w 0x6dc0e481c70386 0xb22445c75f0e46 0x8ac2d1498f85c6 0xd5a4c8c50909ea) (w 0xc41c046278c4e 0x13e21c0c4f309ea 0x219427c499386fa 0x14042ce486589e6))) (q (q (w 0x265e01483ee932b 0x4144b9c9730e01 0x1d54391801511fa 0x23f60ae83048e47) (w 0x1d424ccc3b30709 0x8bc28748d391a6 0x117445684c89337 0x18a63148356933b)) (q (w 0x261e0e481db130d 0x1a421abc63906ad 0x7240e3875104f6 0x267e24785a08c73) (w 0x57426588630601 0x132a431c30f0392 0x5fc2df497f92fe 0x192434284cb12c2))))))) (q (q (q (q (q (q (w 0x15620bfc4b30ca6 0xcdc2ca826509f6 0x1a163a882d503b6 0x133a4d0c2d70d71) (w 0xde423449a387e6 0x269e48085be934b 0x16824d4c5010aad 0xd5426a49ab85ce)) (q (w 0x3be06580ee89ab 0xa52269c1ff09a5 0x7e4111429583fa 0x161e27285868447) (w 0x162a215c3530855 0x7fc26b458b89ca 0xa4e0fe829289af 0x90a216c3530859))) (q (q (w 0xd441de424383f6 0x10be1a9842e877b 0x21da14bc1fd052d 0xd3c1c1487789c2) (w 0x162627285888707 0xac2148c1fd0521 0x13942c642b189ca 0xf061a883c08b1b)) (q (w 0x21a21dfc351077d 0x1384287486986a2 0x144e27085128a1f 0x144229ac4e30a69) (w 0x7f4441451189c2 0x23760fe88dc9107 0x255a48bc08f122d 0x136427f495786a6)))) (q (q (q (w 0x15e626e857889ff 0x15da1d7c34b075d 0x7dc142457789ba 0xa0e0fb8282850b) (w 0x1062293c4db0a4d 0xd241b74419869a 0x1c96172872486df 0x17da413c4d9104d)) (q (w 0xd2c2e645f783ee 0x21fe109887e8b9b 0x22e5c5cb0001 0x172400045c78b8e) (w 0x17262fc82028003 0x80a2fcc5fb0405 0x18bc1c942038bfa 0x179e34185e68727))) (q (q (w 0xe4a2f0c6770bc1 0x19642f143938cd2 0x17a632c85e88bc7 0x17922ebc6230bad) (w 0x188c2f545e58c46 0x17ee33d862c8bd7 0x171a2e4c67d0b91 0x19bc2fc45c78cde)) (q (w 0x17f633786268bf3 0x80a000c6670001 0x193431942038cce 0x189e326863a8c47) (w 0x18a22e5c64d0b95 0x185c2ee46298c9a 0x181630b86048bbb 0x520fcc1f90029))))) (q (q (q (q (w 0x7fc00a42098412 0x7ee0fd801483ff 0x520fec1fd0029 0x1ce400a4207840e) (w 0x18b637f80148c2f 0x52317c73d0029 0x1d0c00a46338e8e 0x193636f80148c77)) (q (w 0x5232cc7490029 0x1a3c00a46678e82 0x1e0038216802b 0x85a006c00d042d) (w 0x1cac10b40118022 0x5de3e08176842f 0x135a269c35509a5 0x8bc43b44d789be))) (q (q (w 0x7fe1aa81fe8cd3 0x85a30bc7bf0c2d 0x1c2431642178f82 0x18be3e1862e8c5b) (w 0x18ea319c7cd0c65 0x1ba4326463b8f92 0x19663e786588c9b 0x52333c7c70ccd)) (q (w 0x70c45340158d32 0x19de1a7887e8cdf 0x157233dc36b07d5 0x14dc12a820b0a22) (w 0x2612341c92b0cfb 0x1c0fe468f82b2 0x189c3014699801a 0xb2a313c2830832)))) (q (q (q (w 0x172c30146df88c6 0x180e1da88d88b97 0x1c04374c1571315 0x1641e046ff8dc2) (w 0x1ce61f783eb0e57 0x155c2ae82550a6d 0x1d062be89948e7b 0x5840d8804f0329)) (q (w 0x46408981fe8e87 0x1d2619283428e8f 0x10aa3dfc97b0669 0x1c46c47c381a2) (w 0x21de00687cf8022 0xd0c17982ed04e2 0x13da43fc75f0682 0x5e2453c4fb0432))) (q (q (w 0x44c165497b800a 0x9943df4985851e 0x14042ab855d0a46 0x262e1bf84708f7f) (w 0x1d7c17782f510ed 0xc46483ee935b 0x18a433049af80b2 0x3e40df89668cc3)) (q (w 0x18a4332496788fa 0x197c27f49b18a4e 0x16446c45c98b92 0x26ce04481b28cbf) (w 0x1f3a4dac1190365 0xd0413882770642 0x9fa3e7c75f068a 0x26de1a2834104a2)))))) (q (q (q (q (q (w 0x16824dcc52d0ab1 0x12dc25049bb8ae2 0x1d7c43b49bd82ae 0x10624dfc25110ef) (w 0xccc3a8435786ae 0x2706085846c8833 0x12f625e84bf06d1 0x1c0225fc2f310ed)) (q (w 0x76419949c38366 0x271e2d28766938b 0x11bc23480d10859 0x198e33185269393) (w 0x272e1ba850309e5 0x16442dd84fb1229 0x7740f288d2922b 0x273613d834291a7))) (q (q (w 0x15624e7c5ad0ec5 0x273a4e8c55b073e 0x15724e7c7670a86 0x16b43b349d384f6) (w 0x1ae407c870093ab 0x275e1a0895303c2 0x27663ad85af0ecd 0x324edc28b10ed)) (q (w 0x43c4b949dd8642 0x262a391c7230236 0x22342654973823e 0x3be077814c9317) (w 0x277e27c839909e9 0x6821bfc37f08dd 0x41446c49e18c12 0x34c16549e3821e)))) (q (q (q (w 0x279e18585be93cb 0x27a61b083751391 0x27ae1af85030e79 0x245634088591229) (w 0xcca4f6c28d0591 0x9ec1a249ef85a2 0x1a4435c82f713e3 0x74c0e881cd0ea2)) (q (w 0x15c42cf49f3836e 0x1a0419985bf05a2 0x133432d86510c42 0x1efe28087bf07e6) (w 0x1ae404281d70d21 0x6bc44881b10e46 0x22460db87590e02 0x17024fac2e7067d))) (q (q (w 0x12e418a84cd111a 0x13cc0188222911b 0xa9414a49f789ea 0x8844fcc2cf059a) (w 0x10fc43449fb8232 0x27f6285836890d3 0x27fe244848506d1 0xdfa500c50709e5)) (q (w 0x123c1b44a03823e 0xbdc1a24a058922 0x111c1ea8842940f 0x282618783329087) (w 0xc3c19a4a0b8ea2 0x70c07c8950941b 0x284617085a0941f 0x14342ac82310b45))))) (q (q (q (q (w 0xc3c45b4a138a52 0x18e41f9855a916f 0x284250ac4cb0992 0xc3c3df4a118afe) (w 0x27ae1ce89ea942f 0x168250cc53310ed 0x1cc0574a1b85d6 0x287e0cf84a0943b)) (q (w 0x6c233dc3ab0cf5 0x127a510c08d03be 0x1a1c32284570cf6 0x288e0af89168cf7) (w 0x13ca295c52b06d1 0x1c8c0d94a2586f2 0x2244348896b011a 0x6dc0e181d70e02))) (q (q (w 0x15043b0472388aa 0xdec433846e9123 0x25ae04383f090cf 0x2362513c44306d1) (w 0xeba514c08b010e 0xfba318c8af0c62 0xde444f88670cbe 0x1bfe0f286fe8cbf)) (q (w 0x245a457c87f12a6 0x3442374a2b8202 0x197e4d283790cbe 0x245632889150ca5) (w 0x27261b083711391 0x17da516c05707d9 0xeac1f6429b8536 0x28be0f683408bef)))) (q (q (q (w 0x15da518c2e70681 0x1d92519c6290cd6 0xf3c49249d593aa 0x28de2d68764946b) (w 0x28ca453c8a70b29 0xfb2151c2a3086e 0x45c23644378776 0xa8c2dd4a338852)) (q (w 0xecc42942a38b82 0x28e61e8855690a7 0x28ee2008501113e 0x1ec04788730e01) (w 0x21fa51ec3b507da 0x1254165830b0272 0x15c42be85650b7e 0x285c3a882e70b3e))) (q (q (w 0x1d7426586510d02 0x15043b14a3f8a02 0x28ec520c7610b5a 0x1d5c3af875513fe) (w 0x246427b4a43939e 0x11742cf836b05a2 0x1ae424a80fb0afa 0x15c44f349198eb2)) (q (w 0x246417b859f115e 0x17d430686870d02 0x193c32887510e9a 0x132c50b8a3f0cb6) (w 0x1d3c28087590eba 0x22be2d7875b0b62 0xd9434884090e79 0x1d7435c849503ae)))))))) (q (q (q (q (q (q (q (w 0x1d444d687ce9233 0x1c041f6808f130e 0x155c31c825507a2 0x123c1b484010b7a) (w 0x6dc4f986e11232 0x1d542d689eb115e 0x290c4e787570ebe 0x14043ae87670ed6)) (q (w 0x40435c48af93aa 0xfaa48cc1d7122e 0x100448449ad8766 0x1d9c4578a409213) (w 0x1014285873c915f 0x101449349e786d2 0x27ce214846c924f 0x28624ccc35f1331))) (q (q (w 0x157439e857f0462 0x14044ca85a30aae 0x28662d687631122 0x10044f387411121) (w 0x22bc2d687631432 0x273c3ab875f0eaa 0x2862457c9d50ece 0x29024f3c76908e6)) (q (w 0x100420283690e82 0x1d54457847313ce 0x273c3ab87670ebe 0x15723b4c9d50ed2) (w 0x16943b448af8462 0xa427c47698ece 0x257c214856911b2 0xde4435887b13c6)))) (q (q (q (w 0x22441b2875f0eaa 0x27541af83650936 0x1da42c789cf0eae 0x22463b385ad0ec6) (w 0xde444f872b07dd 0x16b44488a410e57 0x273c3ab87670b5e 0xb5c45382be9123)) (q (w 0x2144380811d0e9a 0x29041bc895f01e2 0x16c42d7874f0eb6 0x216439189cf0eae) (w 0x1ae420e85f50c1a 0x21741b4865b0ca6 0xfcc20084050992 0x1d743af87551122))) (q (q (w 0x273c3ab89d50ece 0x124a391c4730ed2 0xfba448c35f06ca 0x21441b587011456) (w 0x1f3a453c0f108ba 0x1b8438081dd0e86 0x1d3416a868f01fe 0xb44453845d059a)) (q (w 0x174c34388590b2a 0x196c32786530bea 0x229e4e787570996 0x21dc48f806f0329) (w 0x278e147828b11b2 0x1c040d98a23035d 0x3c44f1874d01fe 0x1a1c347845d0dc2))))) (q (q (q (q (w 0x24e24f3c2810c1e 0x1a3c37089e30e86 0x117446c86430ba6 0xdf41b580f1019e) (w 0x27c402149398502 0x24e4166814705aa 0x279c338859505a2 0x15bc14088a7036e)) (q (w 0xdac1be84eb0cd2 0x1cf427d85050e72 0x1dac2c789cf0eae 0x1d6c2d8874f0b5a) (w 0x16c0d848a78b5e 0x245c46c893987e2 0x214438081070202 0x1d424f1c0f10272))) (q (q (w 0x7740f5870110c6 0x10c34781470dc2 0xb3416582210502 0x13ec282859505a2) (w 0xb441728a0a90c7 0x218c279856b0596 0x16bc3ad85b10e9e 0xd140f586fe90c7)) (q (w 0x15542ca868505a2 0x1bfe3a684fb0aa2 0x51c13b80230085 0xb4416a81e5068a) (w 0x1b8428a888c93cf 0x54c0af8a0b8946 0x28660d981af122e 0x286446981e50831)))) (q (q (q (w 0x13dc437870113ce 0x278c431874d0dfe 0x16c43a789eb0ed6 0x16b43b185af0eb6) (w 0x273c3ab84090d22 0x196c2e985f50c42 0x194c42c864f0c8a 0x106623983f30992)) (q (w 0x180418283110505 0x128c00085190a2a 0x21cc0ae80fd00fa 0x54c45182ca8003) (w 0x28640da814511a6 0x1d4c15d80010e02 0x1dac4e787570e42 0x191432d85d30bea))) (q (q (w 0x132432886810c9e 0x1a1203ec0f108e6 0x234c0f285c10a46 0x1d3443787011432) (w 0x115c07880c300fa 0x10641b583e7133a 0x1d6c2d8874f0ed6 0x1a442d687630b5e)) (q (w 0x18844e787570812 0x1914343865b0bea 0x216432886810c9e 0x11cc1f984c90ca6) (w 0xab419284be80fb 0x1d443a1887f0f9e 0x7440ed87010dc2 0x1a4403e81b7038e)))))) (q (q (q (q (q (w 0x10fc22588a70812 0x124c24c8449088e 0x1d742d68a4113d6 0x273c3ab89d50ece) (w 0x1c8c448875908e6 0xbfa03ec7690b1e 0xc3c07ec5c10a2e 0x197c20e8908828b)) (q (w 0xc463af8755134a 0x290220cc3710e71 0xc464e787570622 0x1f3a25fc3d10cf9) (w 0x2834168875103c2 0x13ec13286e10b2a 0x155c2ad870102b2 0xeac1e888730946))) (q (q (w 0x28f41f783eb00f6 0x21fa28bc9cf0eae 0xc2c04986b903ca 0x1d342e083ed01f6) (w 0x274c167852307a2 0x15bc27584f10aae 0x1c0228cc0f106fa 0x3ec43786b911ea)) (q (w 0x34c347874d0dc2 0x16c43a78281051e 0x180607885af0eb6 0x1d442de82651419) (w 0x18042b7851909d6 0xdac1be845d11b2 0x273c3ab8a3d0a2e 0x16bc3ad85b10e9e)))) (q (q (q (w 0xa4419089d68a2f 0x51416686e10ea2 0xa0430080f10d1e 0x16542b7845d05a2) (w 0x13ec275866906d6 0x15c428b873d0e72 0x1a1c322868110b2 0x245431085f50ba6)) (q (w 0x196c32786510ca6 0x163c4e787570996 0x16c43a7876b0ec6 0x64a28bc5af0eb6) (w 0x21dc48b832101c2 0x141413887010dc2 0x156c0a9815d02b2 0xf4c3a884a30aae))) (q (q (w 0xfac4c383ab07a2 0x1c02070c1b707de 0x247c2de81af0c72 0x6dc2b7851909d6) (w 0xa9c14843d381e2 0xd04166800b0a33 0x19a42ca82d10f9e 0x88a300c58f09f6)) (q (w 0x13d413b825513b6 0x1b8430085bd0aae 0xf4c140856b0d1e 0x16bc3ad85b10e9e) (w 0x1a0432d85d3036e 0x15c432988590ca2 0xf4e078837d122a 0x1d444c381c91385))))) (q (q (q (q (w 0xdac22e80f107a6 0x1d3c4e7875701c2 0x6dc2d7875b0b62 0xf4e32786450d0e) (w 0x1a3c16a86010dc1 0xb4414080f1059a 0xdac2ca856f08ba 0x1ce427d84eb0cd2)) (q (w 0x21642b883d30e7a 0x194c48a85d30d0e 0x273c3ab865b0c9e 0x16c43a7876b0b1e) (w 0x145c0db85af0eb6 0x7443e786e087a7 0x9ec2ca869105a2 0x155c2ad885909f6))) (q (q (w 0x261c1e886490ea2 0xfbc1f5887b01c2 0x3860db858f11c6 0x163415882b50681) (w 0x6bc0af86e08c03 0x1c041f681d1122e 0x274c31c83d10d22 0x18e60db85bd0aae)) (q (w 0x192644585331429 0xf44348891907d9 0x18e62ab89d30c72 0xd041a282a7137d) (w 0x14cc138855a8cbf 0x15bc32f82a510ee 0x180431c850509d6 0x180a300c365036e)))) (q (q (q (w 0x1ae41f681b30202 0x18043a881d9130e 0x3841be86490e02 0x16c43a7858f11c6) (w 0x18060db85af0eb6 0x1a040bf85150b75 0x11442c8867310b2 0xd0a0bfc571089a)) (q (w 0x21dc138855b04b2 0x6c2152c65f054a 0x1c041e08515923e 0x1d444c381c907da) (w 0x13ac0bf856f054a 0x1cf439c84fb0a0a 0x6dc1e9860106d2 0x1d5c3af87550a2e))) (q (q (w 0x163c4718759139e 0x1d6c3b585ad0ec6 0x38439c42a58b5e 0x243c48b40e18eb6) (w 0x54c0ae83ed0e02 0x22fc24f84a10756 0x3841b584570c7e 0x19ec32784cb036e)) (q (w 0x1d3c3ad82a50826 0x273c3ab85b10b5e 0x16b42c788e30eb2 0xa9651c873c81c3) (w 0xe141e9c4bf1255 0x1d5c3af875501c2 0x3862d6858f139e 0xcfc140830b01f9))))))) (q (q (q (q (q (q (w 0x16540bf82d10ade 0x174c27984fb0aaa 0x216432886810cb6 0x13242a087610ca6) (w 0x1d6c2d8874f07e6 0x1bfc4d040fd8b5e 0x165416882c90e9a 0x238c3ac84fb09da)) (q (w 0x30c4b2417f8b1e 0x21bc0ae88510002 0x21dc16f89848003 0x15644a482710446) (w 0x115e0f083428187 0x14dc44682590dc2 0xfcc3b585230aa6 0xa40618916897f))) (q (q (w 0x6c40f086e08187 0xf04251805b02b2 0x12fc06183f10756 0x3f42b5817f09ee) (w 0x1d543af840106d2 0x1d8432988590c42 0x1d6c00087010a82 0x1a042d8874f0b5e)) (q (w 0x174c32786450ca2 0xfcc264865b0bea 0x1d5c07084090d22 0x238c2d68763139e) (w 0x1c843b587590b1e 0x42416540c38ea6 0xb4416d82d50d72 0xc3c0a283330502)))) (q (q (q (w 0xeac1f840fd8ea2 0x104c211849f122e 0x1d7c20083690186 0x438080fd0eaa) (w 0x17d432285af0eb6 0x273c3ab84090d22 0x1d3c3a987210eb2 0x193c32886810b62)) (q (w 0x132432d86210ba6 0x163c47180e107e6 0x30e3b585ad0ec6 0x6d40f081531415) (w 0xf9c22e80f10366 0x1c0407e80c306d6 0x1d6439087530002 0x273c3ab84090d22))) (q (q (w 0x196c2e985f50c42 0x1d8c32786450d0e 0x1944340876b0b5a 0x238c07083f30992) (w 0x1d6c2d8874f0b1e 0x14144a440018b5e 0xc94190853710ee 0x1ae43a886e110fe)) (q (w 0x6dc0eb81db03a2 0x102434884010002 0x15043b089cf0eae 0x62d6876301c2) (w 0x16b439c83990e79 0x30e202835f0b5e 0x1d7403e83110002 0x273c3ab89d50ece))))) (q (q (q (q (w 0x63b385a50ed2 0x23fa03ec5011449 0x28402140e186d6 0x516110899281fb) (w 0x5fe110837d09ed 0x1d743b584b313b1 0x10fc21640018002 0xc46242842c85ab)) (q (w 0xde423780d11349 0x354066895e897f 0x13cc1d188648a2f 0x142417c85a28aa7) (w 0x18061b98a0085f3 0x180e28482e90b3d 0x6ba000c9c70001 0xc840c946398226))) (q (q (w 0x192e32583028c93 0x155a32fc0f71285 0x13e2339c36907b2 0x1404279467b92c6) (w 0x1a1617a85a28cfb 0x167c348c4490b15 0x1bfe15a859e8dc3 0x6ca380c1090365)) (q (w 0x5642504721811a 0x1ce64dd85be8e47 0x1d0e01680d103f1 0x22da3a7c37b08dd) (w 0x57c45447518966 0x1d5625c897e8ea7 0x21aa3adc3150b81 0x24b41bd846f087e)))) (q (q (q (w 0x1d4e0b087528ebb 0xc5c19982a10b7d 0xc3c4428a0c8543 0x4400688a8862f) (w 0x1e023afc0070ef2 0x14fc3a647618b5a 0x13cc2d784d68ec7 0x16bc3c047698a02)) (q (w 0x10fc215476b8eea 0x1d863b0877c8f9f 0x1d82431c0f91195 0x1f0a3b0c7730a86) (w 0xf341e047c3887e 0x132c44c849e90ef 0x125c1b0849890f7 0x12663bc875e892f))) (q (q (w 0x1d223afc2f30689 0xc841a0487f84de 0xc941908498910b 0x664064819c9117) (w 0x8ec1d3895c9123 0xc6c24c48998172 0x56447748a3863a 0xbb41798498914f)) (q (w 0x232e0ab81a2916f 0x1c6a469c1d10db9 0x240429248d98b5e 0x12aa292c31511de) (w 0xfac1f8884300aa 0x1d0c23748e38772 0xb5423748f588d2 0x23fe06781fc85ab)))))) (q (q (q (q (q (w 0x11ba43bc87707dd 0xe0a434c3ef10d2 0x2406238846d072e 0x24e2487c5ad1009) (w 0x8bc1114915811e 0x11ba111c4f309f2 0x245e1bd892d087e 0x23b248cc0911369)) (q (w 0x4540d749398122 0x25261d184f69287 0x88a4aec37909f1 0xa54165497f86f2) (w 0x27e4112820d0456 0x243e4878800930f 0x10424c9c8df1049 0x289440c499d87aa))) (q (q (w 0x26924d0c4df09c2 0x21a44af49b58ad2 0x13da434c379123a 0xe6423749bb86f2) (w 0x175403349bf8746 0x96c02f40678b8e 0xa44fc424f849e 0xac27c45c7930e)) (q (w 0x35c23645d58052 0x271e24d846c9387 0x10661af887d0831 0x4924e7c26b1419) (w 0x13d2092c0030016 0xdcc4a449d58a02 0x275e0b081b09293 0x1a322abc50b0aad)))) (q (q (q (w 0x1a6a040c0810106 0x206040870b00fe 0x1e9438381c70d2d 0x1c2c0aa86ea93b3) (w 0x1c31949db8f12 0x1c9a4f1c823001a 0x279e3c8800d000e 0x279a500c16f1161)) (q (w 0x16c414949e78022 0x3431642938612 0x1c4c0088713000e 0x15741eb85368613) (w 0x34c31c43d78ab2 0x134427c4713859e 0x283626884f49417 0x10aa50ac1e31365))) (q (q (w 0xff43f044418882 0x12d437e4a1987ee 0x10fc24d4a238966 0x201c24186c89457) (w 0x26fe4df85109473 0xefe1df84ab0b71 0x250a51ec15f1285 0x22445d416d82da)) (q (w 0x7d24a1c11d010a 0x130c1ef41f58336 0xd9421689c6947f 0x12e440449c786be) (w 0x1b5a511ca230dde 0x8cc0a34a418906 0x23a651188e89487 0x266a511c2f50689))))) (q (q (q (q (w 0x29162cf85a10746 0x11241b0899b0b45 0x13324cdca450b16 0x14344574a4787ea) (w 0x29261d684a2915f 0x2152525c40d06d1 0xe8c289485584ca 0x1c5a2cdc59b0472)) (q (w 0x16b44664a4d8b66 0x293e17382c8919b 0x144a528c03111e9 0xb9c2d14a53873e) (w 0x11e423e86ca94ab 0x1b6423d881494af 0x120c36346d994ae 0x44c38946c78fd6))) (q (q (w 0x159c06b82948e27 0x5cc0fc45678556 0x1b1c3fb416f82de 0x22ec44946c78db2) (w 0x203c23d86d28fd7 0x1b5c23d88128fef 0x296600681f894af 0xb3416480cf0529)) (q (w 0x29762d6871a94b7 0x297e19283210611 0xc1e52d83070591 0x168a530c50d07ad) (w 0x1b1a1ccc4690732 0x1672531c4730b46 0x13941b384e1092a 0xe6c021459d86c6)))) (q (q (q (w 0x11bc0a7803114cb 0x1a340ed871094cf 0x9d424c487590ea 0x38c0a84a6984de) (w 0x29b650282f114d7 0x29be08081071151 0x1d0a26bc35509ad 0x118c3e1474386a6)) (q (w 0x22de17288b68f87 0x28d243ac87513b1 0x42453749d986a2 0x1a660088698946b) (w 0x2852202c4050aad 0x12241cc4557820e 0x21c600488708733 0x27ea1abc34d06ad))) (q (q (w 0x11ec50749fb800a 0xd2e1a58630941f 0x2982318c8df1489 0x8545364a158416) (w 0x25561098954948b 0x1d72471c00f11c5 0x85c34c475d8012 0x298624489c88d33)) (q (w 0x1bf640b81bd0df9 0x25ea3c8c79113cd 0xfdc357497b8006 0xb7c19f49e78fce) (w 0x29be089893e94db 0x29c614a80050449 0x1562539c2a7060e 0xb3253ac4e109c6))))))))) (q (q (q (q (q (q (q (q (w 0x57c31c4a77804e 0x44c14782ce94f3 0x3410b81f894f7 0x29fe0e686e694fb) (w 0x144e27a89df0a25 0x279608989e50c71 0x2212540c109035d 0xaac165488583c2)) (q (w 0x4432c4a838b3e 0x2094542c007001a 0xc1dd8904950f 0x2a2e25987b09513) (w 0x1e2546c40903e1 0x16d426b43dd87ba 0x2a4608882ca951f 0x278a549c02f0245))) (q (q (w 0x2a5e4118a958022 0x1c006801103fd 0xa1c34c4a9989be 0x2a7600881f89537) (w 0x61254fc03107dd 0xd0a026c04d00c2 0x2a3c27c4aa183da 0x22f41cb89249547)) (q (w 0x29da552c46d08e2 0xe742d14a778052 0x45c165439d873e 0xb3410f8a9a873f) (w 0x1b8452a4a9b8596 0x1c5a553c50d0dc3 0x168a554c71b0b5a 0xbd4284859f0d22)))) (q (q (q (w 0x2ab617a859e9557 0x167c55682ef1531 0x2abe2d686d6955b 0x46435b4ab18da6) (w 0x4435b4ab38226 0x1b3c00386cf001a 0x3400386668d9f 0x7ea55ac81d0022)) (q (w 0x1cba0fdc011000e 0x1f6c008800d000e 0x2ae613b833e956f 0x2aee2a485451051) (w 0x5543774abd8002 0x2b060d18873157f 0x1404561c5a71579 0x14044fb4ac58b3e))) (q (q (w 0x15ec2c18a9493ef 0x9c455c8ac509ca 0x16944f1457b867e 0x264c55cc011152b) (w 0x15ec19183270b1e 0x14342e1859e8647 0x2afa191c3230af6 0x4c319432782ba)) (q (w 0x138c2988ab88af7 0x138e19182f505de 0xc8c17782f51529 0x442d288228a63) (w 0xc8c17a82ef0a62 0x20b42a088328a63 0x156428085a70b87 0x138c29885a504e2))))) (q (q (q (q (w 0x14c62a4882c89c7 0x2a563b6823f0ef9 0x1cda55cc5011575 0x2afe0068011000e) (w 0x2b160e881cd0d11 0x2942563c4831079 0x1b72528c0030012 0x1b92564c15902ba)) (q (w 0x3e43c54acb82ae 0x1a82566c6bd0e0a 0x2ad20dfc1bf0386 0x3400a4acf8a8a) (w 0x2afe4058abe95a3 0x3400880070c5d 0x15144194ad39032 0xd04539898895ab))) (q (q (w 0x2b662d38ad495af 0x2b760008adb8b4a 0x256fc5450f29 0x10242ae4ae195aa) (w 0x291c041886095c7 0x2b960f38342948f 0x1a12573c4490561 0x1d426045098a12)) (q (w 0x19b2260c1970326 0xa7c14185770c0a 0x15de2a287de8507 0x192c25146058a96) (w 0x1a1625681988cdb 0x5743efc07f0345 0x2bae08682cc95d3 0x23b2458c15f1161)))) (q (q (q (w 0x12cc26648ed8116 0x24d60b0893495db 0x167a577c3b907d9 0x17e43314af18a02) (w 0x198e0aa86ec8bf3 0x1cca579c5b30fd1 0xbb44a94af5864a 0xad41974af78642)) (q (w 0x2bd61908af495f3 0x2bb257dc5ad0fe1 0xe2c2e243fd87fa 0x11c21e80bd0036) (w 0x132c26685bf0792 0x6140c181a30342 0x17a42e886570cfe 0x12e418086130c1e))) (q (q (w 0x278200dc31502aa 0x64a023c15d0966 0x12d4391430184a6 0x211c4ce83ec8717) (w 0x17a60f2875e8793 0x15143f885ad0fe9 0x22642af47598eb2 0x211e2a28afa8abf)) (q (w 0x16fa44cc27b15c5 0x14a42ad499d8966 0x157429989fc95db 0x102c52545338ab6) (w 0xbfa299c53313fb 0x31414d4a4b847e 0x266a14dc30305fe 0x157217fc6310556)))))) (q (q (q (q (q (w 0x168a206c503081a 0x124617585070922 0x140e15382ad0591 0x2ba2283c08310e5) (w 0x19a318c4b31276 0x3d41e580490496 0x61418185c101e6 0x17ac2e9868112b6)) (q (w 0xc5432d86510bea 0x14ec414404982aa 0x150c3f140679056 0x3d62e5828481e7) (w 0x199a125c861099d 0x2b8a29dc62f0a82 0xd3422f45418a0a 0x31407a43498692))) (q (q (w 0x1fc42540c583ee 0x964128888881eb 0x3d613580f483ef 0x1c6a2a1c5391005) (w 0xe9c02145cb919a 0x1a6c1fa86a8874f 0x151c40c48039432 0x13843e087db0702)) (q (w 0x1f521c0c4df06c6 0x132c26784b307ee 0x111c1d184948f83 0x15721d1c5a10b3e) (w 0x1f6e204850d04f2 0x206607c80830349 0x4414c54b0fc5 0x85c00681fa9057)))) (q (q (q (w 0x1ba425a893a83f7 0x152c29f87e08dd3 0x212e0fc82c88fc3 0x233635784b30d3d) (w 0x1864181825f0669 0x28662f785ed0c22 0xc5a57ec21f14b5 0x2864439826104c6)) (q (w 0x1642130c30f02ba 0x1a9a18bc4dd09b2 0x14042d145918a8a 0xd541a784f29433) (w 0x2c0601f80ae95ff 0x2b46003801115a1 0x2c0e001800502f5 0x2c1642484d10ec9))) (q (q (w 0x51a583c15d0ed9 0x7f44254b0981c6 0x2c2e11682cc9097 0x12c42fe863707fd) (w 0x11742658431070e 0x193c18b834908b6 0x17c42f688590c82 0x57423c885112d2)) (q (w 0x9e613c8540862f 0xd260e981db0d15 0x5221c3c0090af5 0x6aa1ffc447089e) (w 0x19320d5c1070112 0x10c600680070022 0x52a2a0c1610c69 0x18ea2bdc48f01ca))))) (q (q (q (q (w 0x17f600680070022 0xf5a31ac1d30dd5 0x200231bc55904b2 0x53a586c8370966) (w 0x15fc2cf4b0b9616 0x2c460de86e6961f 0x156247ec23f11f9 0x9340fd4b1384b2)) (q (w 0x20c4271883483f7 0x2ba4353424d906e 0x1a6a58ac7950e2e 0x2b0258bc70b15d2) (w 0x1c3c3778083037a 0x2a6258cc78d0faa 0x18244654b1b84e2 0x71c3454609896a))) (q (q (w 0x7bc1a14b1d837a 0x1bec4538806963f 0x2c863cd88351082 0x1bec38e815511dd) (w 0x2c6238ec79b1082 0x1bf438f4b239196 0x4440778a908dfb 0x834108827e81df)) (q (w 0x2c9e0f789f0964b 0x234e58e88d30d19 0x2ca63c480830e09 0x2b04591cb230dc9) (w 0x2cb60dc86f09657 0x2002331c6630f15 0x6f43744b15962a 0x18c60e386308dd3)))) (q (q (q (w 0x16fc06084350505 0x1a040c1868f137a 0x17bc2f38611117e 0xc5403f81b91196) (w 0x7240e186be8307 0x7240ec86b28373 0x1af428386b28507 0x1cd22dfc6c50d92)) (q (w 0x179e008800d000e 0x232e0e181bd0d61 0x232c35981cd0db9 0xcfc13d81f09197) (w 0x33c54949bd8682 0x17f640f85fc9527 0x207e40c83f512b1 0x2cbe36284830fc9))) (q (q (w 0x1e6a2f3c7fd0bcd 0x16fc28387fd8906 0x1a222dfca39165e 0x2cbc1fb86ad0906) (w 0x1a2a598c4cb099a 0x1a2e56286b103ae 0x2b160d2807f0d29 0x2cce36d84831081)) (q (w 0x2c8e3828b291645 0x1f9a3fec7fd0d79 0x1a22594c6eb0972 0x24f60ae8ae9127a) (w 0x115449e8acd1589 0x132c25989e6927b 0x1cb40244ac5899e 0x17d428386eb0fce))))))) (q (q (q (q (q (q (w 0x12cc5994acd8cb6 0x11ec3fc4b359662 0x2cd45624b378db6 0x1a743ef870c966b) (w 0x1f7e546855a8e1b 0x2a3613a81ed1445 0x9d459cc1ed0689 0x8d44f686e09677)) (q (w 0x27b6171820d0452 0x213a59ec2ff0599 0x132c2668b2f07ea 0x71c0eb86b2909f) (w 0x1a340e186888d67 0x7343754b3f8d66 0x73437b4b418d8a 0xe7448946f78daa))) (q (q (w 0x11242dd84950a46 0x140457885a30ae2 0x66422780ec9687 0x24ec4284b458326) (w 0x16bc3f1493b8966 0xb2c1108122968f 0x18125a4c9890592 0xc945504b4b8b66)) (q (w 0x2d1c40c88d89543 0x1a6240cc65b0bea 0x9bc19e49939326 0xc8454b4b4783da) (w 0x218c1b5867a969b 0x27c233dc6a700fe 0x19ec55d486383da 0x27c62a285b309ae)))) (q (q (q (w 0x16cc37a4b4f90c6 0x29325a7cb4f0a8a 0xfcc5a78a4d8a8a 0x2d3e2d784b91696) (w 0x2d3c5a8c5b30ec9 0x2d4e20486a6969f 0x16cc1f785450eca 0x6941b5807b00fe)) (q (w 0x196c2fa80f9141e 0x2d3c5268a0f899e 0x2a8455a4a4d9696 0x9ec2d98b4f8dea) (w 0x2d442d7854513e2 0xb7c25c8a0f07e6 0x27c646c8b4b149a 0x27c64f881c311b1))) (q (q (w 0x20664f888190995 0x283e1db8b5307dd 0xdac50783b70ec9 0x193c343854508ba) (w 0x69403d807f0996 0x132c32d85f501f2 0x206646c881913e2 0x297c34689cd0b95)) (q (w 0x6dc46586b30386 0x20fa2e5c1291032 0x152c3f3468d8b5e 0x172e2e5868c8d67) (w 0x1a3619283210bcd 0x20663c4893b0fa9 0x242424a837312c5 0x295415585850592))))) (q (q (q (q (w 0x2bc428088630dc2 0x7b44e6437385ce 0x12cc2a2890e91b3 0x200c125490f8b96) (w 0xca4517424b8102 0x1f8c40f883893e3 0xc8c2d2847b0386 0x1acc2a58818903f)) (q (w 0x11ec0e185cb141f 0xb9c40f8a2f81f2 0x20dc4c58b42903f 0x11542a28765161a) (w 0x16942d685cb1576 0xb9c23d81c30252 0x2d2400983729317 0x1b8415a82ab137a))) (q (q (w 0xb9c46f8af10a02 0x1154094853f1072 0x262c298898b103e 0x207e2d3876486e7) (w 0xc8e17383730646 0x20d43ca8631062d 0x151429f88371002 0x28bc1f085ad06e7)) (q (w 0x3e423d81c30b96 0x1a7a4c5c5a50646 0xdac1f78409127a 0x69422e807b00fe) (w 0x196c32785f50d0e 0x132c487883e927b 0x3e40e18129127a 0x28bc23d85cb1316)))) (q (q (q (w 0x14fc4c588388b97 0x262c41445cb8b96 0x19ec04c8316921f 0x2aec40088350f2a) (w 0x15141f985a709ae 0x4a42a6893d099e 0xf8407c847b0386 0x243c40f83178b52)) (q (w 0xc8e191898b0b96 0x16d441945cb8b62 0xc8c2e5867b8a8a 0xb2454984f88647) (w 0x212410f84d1059a 0xb8c094876508aa 0x28541b944d18646 0x152c26882770b5a))) (q (q (w 0x3e423d81c30b5e 0x2bf426a40f98646 0x25b42984373841a 0x135629f883889a3) (w 0x3e41b9c37309a2 0x169407cc32305c6 0x13462d386048647 0xc8c26884e3062d)) (q (w 0x3e607c881f01f2 0x3e607c867b0b62 0x6c19f83250dd9 0x1edc3f6878b04e2) (w 0xc5e39987f90e62 0xb3423880311201 0x172e2a287f08647 0x6940d0808313b5)))))) (q (q (q (q (q (w 0xcfc13a81f0903f 0x82c106832f0682 0x22fc5248afa921f 0x57425985070bde) (w 0x1fa43fc878b0fa6 0x167c244850e8a0f 0x2c62244c2e71356 0x196c2fa8b2310a2)) (q (w 0xcfc129819a8a1f 0x12cc4a0493d864a 0x25b62f3874b0f22 0x143e474850f109d) (w 0x19145958a1f1631 0x213c32d864f0bea 0x28e24c5c8e90a1e 0x17b432784cf166a))) (q (q (w 0x7b404088030346 0x200e0cd819d02a6 0x1ff459980471471 0x2ad41d6896c937b) (w 0x25021d6c5e7156e 0x1f0434f496d8756 0x193c2678ac513ce 0x28e43e049db8bda)) (q (w 0x2cc459a88cd1012 0x193c4b78b208f83 0x23a42f785ed0c22 0x2c640ae89649013) (w 0x23a440485bf1646 0x25922dfc1c30252 0x2a1c259815d0906 0x70c2f3874b0f22)))) (q (q (q (w 0xc9419d830092cb 0x20443087c08603 0x1f9c597881890c3 0x3c44b7c54b1033) (w 0xc945a349e78596 0x15b436f89aa943f 0x13b42b745638ac6 0x166427946df8b3e)) (q (w 0x13bc52a44f388d2 0x1b7c2b084f308ca 0x13ce2b182cb149e 0x1666163846509f1) (w 0xb3436fc4ef08e1 0x15944d5859f0b32 0x13ce2b184f30ad6 0x16660e1812913cd))) (q (q (w 0x218c04188090349 0xb1c43088190a26 0x279e0e1812901e2 0x28be1388b13067d) (w 0x200e192806f1005 0x2c8c58c807f1599 0x213c524c34d1656 0x200c474898b1012)) (q (w 0x112c2238699145e 0xdd4277849b06ce 0xb34238846d1176 0x15ac2b6897313ce) (w 0x13cc2cc828b051e 0x3e42d785070252 0x13e22ccc5ad0386 0x16f2401c2c508ce))))) (q (q (q (q (w 0x126c1b4846f09de 0x262e10989cb04e2 0x259440182cf0fc2 0xd4c209841d0ad2) (w 0x3e42d785070252 0x166417382df0386 0x69455088089007 0x20641d6826f0106)) (q (w 0xeb60e1812910c2 0x126c4f3c4490add 0x11c4236837509e2 0x141c0948803059e) (w 0xeb407881c301f2 0x16b42cc82df05ce 0x217c3e043758b5e 0x66c0f681530102))) (q (q (w 0x200e192806f0686 0x20242df8a490995 0x1a64138880311d2 0x22ec239844b088e) (w 0x25cc236849b09c2 0xb0428989df09ea 0xdd4147856b0ada 0xb7c17383ad01e2)) (q (w 0x16bc28381290b32 0xb062d681c301f2 0xd1c3dd8acd0f0d 0x7c426580990a66) (w 0xd1419f832511d2 0x12241388473090a 0xa2c2b289931356 0x163c17388df1312)))) (q (q (q (w 0x3e42d785070252 0xc8a1a3c2c10386 0xa2c2b683ad01e2 0x3e42d785071312) (w 0xd1c16085ad0386 0xc0447087e086eb 0x16fc4b280ed0936 0x2c0c4918413083a)) (q (w 0xb3c48d800514a2 0x70c07c85070252 0xb7c1d680f10582 0x16bc2d6834706ea) (w 0x2c641a68acc8603 0x17d447485bf1646 0x96c12c865b0336 0x103c46d84cf0132))) (q (q (w 0x70c341827107e6 0x112c22386990fc2 0x2c0c24d836706ca 0x11b4480837708e6) (w 0x3c4180856d08e2 0xd1c1ba82df075a 0x141c09485ad0582 0xb060e180f90b5e)) (q (w 0x13cc4878b3b10c1 0xb8c10f82cd01e2 0x8bc2b3859e8603 0xd1e16582cd0646) (w 0x92c1a6c2771429 0xe641c1846908e6 0x3c408f85ad0ac6 0xb8c4878a8d068e)))))))) (q (q (q (q (q (q (q (w 0x2ce448743478602 0x15b4191437584ea 0xdd443080f10596 0xb041718301068e) (w 0x3e40e181290a0e 0x12041ab42c18b5e 0x128426580c708fe 0x184445f864f11fa)) (q (w 0x11c2f785ed0786 0x12cc0e188511282 0xff434e430182ba 0x184c3f98a1f0cae) (w 0x6c47e83170dda 0xb2c140828b0d32 0x16b43f8830101e2 0x1edc3f687ef0f16))) (q (q (w 0x70c3f487f90e62 0x1a5447e86a6868f 0x1f7a1abc07f0d3e 0x27d41a2832504b2) (w 0x1a642b2848904e2 0x237c27989890516 0x242407482b88707 0x155451283550ac2)) (q (w 0x2892074c321067e 0xe6613885551532 0x1a343a580470f21 0x3a41cc833f064a) (w 0x25b434a40e987e6 0x1ec03f83f10d3e 0x70c4748809034a 0x289442d89b48733)))) (q (q (q (w 0xe640748a5311d6 0x139c1bc89631342 0x70c09489890592 0x16b407c85af068e) (w 0x257455d40e98582 0xff6163856b075b 0xd1c1c185ad01d2 0x4a42d782c101f2)) (q (w 0xf442ad40e981e2 0x102413d872b113e 0x11fe1908a7c8707 0x120650f81ed0682) (w 0xff44c483830ec9 0xb041a385ad01d2 0x257a074c0f90b5e 0x15b449643fd8ada))) (q (q (w 0xb2c16683fd044a 0x16bc07c834701d2 0xc043f840e98582 0x1fa43fc87ed0f16) (w 0x25a40a9819a868f 0x111c1f9832500de 0x126c46383990896 0x11cc2cd89490706)) (q (w 0x15a40ff8a99134a 0x4a41bc895d09ee 0xb1417382df0386 0xd1c08b811f01d2) (w 0x16bc16085ad01e2 0x84c484439981f2 0xd4c209841d12ca 0x1be037819a89c3))))) (q (q (q (q (w 0x2aea283c1ed10fd 0x1bb21ccc5ad0732 0x132c34e80490a0e 0x1ccc36384b30c62) (w 0x1fe439887b70f16 0x1260e181290fd2 0xe0c2708963059d 0x16b44af83fd06f2)) (q (w 0xdec270896287fb 0x1386167891b125a 0x17d42e983570345 0x133c127865b02a6) (w 0xfcc1f383e311b6 0xd9434c873d04e2 0x11cc45d849b06ce 0x15b4238846d125a))) (q (q (w 0x22642708281051e 0x4a406183fd137e 0xe6416085ad0386 0x3a416f82e70092) (w 0x11ba074c0f90b5e 0x8de0228237074a 0x3a62d680e90ec9 0x93e2d6834d0ec9)) (q (w 0x1c9c44d83010e69 0x1aba180c6170cce 0x1fc34f8695008e 0x133c32d85f5034a) (w 0xfcc1f1846908e6 0x11cc4d1434d87a6 0x1e321abc469118e 0x2c34525879d0966)))) (q (q (q (w 0x132c2e08b328733 0xf9c2ad85230732 0x1844340864f06ae 0x1ec0d285ef0bda) (w 0xa042b6834d00be 0x61c1178505131e 0xcfc1eb830b031e 0x83c13b80c3068a)) (q (w 0x90c1718375121e 0x1a520c3c20b0b5a 0x68403f869f02ba 0x61c3b2418f834a) (w 0x47c08b824f0602 0x3e40e180f1068e 0x3a416085ad0b5e 0xf5c3b241878252))) (q (q (w 0x61c166822f0452 0x3a4171820b0b5a 0xfac3e940e98b62 0x1fcc53183f509de) (w 0x193c1d58b430996 0x17bc2f689410d02 0x11c42884b307e6 0x61e3fc878b0fd2)) (q (w 0x140452a8473141d 0x7c41908a6c8487 0x93e10889b704fe 0x90e0e182430fc1) (w 0x28ec52a835513fd 0x227a03ec50100fa 0x1cd41a8804707e6 0x9fe39381f91136)))))) (q (q (q (q (q (w 0x3407683d51279 0x93c20888eb03e2 0x24740438055136e 0x1f413f83bb113e) (w 0x61c1cf824314c2 0x3e40e181290b66 0x262452788df01d2 0x119452a407d85ce)) (q (w 0x238a076c5010cfa 0x162c0fc89ab08c6 0x93c20888eb06b6 0x61e01682e7118e) (w 0x193425c81550a49 0x1c9c44d863b0cce 0xee4043891c8487 0xde40c384810486))) (q (q (w 0x18042e5839f01da 0x1f426b85b90c0a 0x4a45278989005a 0x237c07880e901f2) (w 0x18c4579407d85ce 0x6c37681ed0d3a 0x1cc43db87ed0f16 0x7b451f40ed8ff2)) (q (w 0x146c127806d015a 0x2bc410489ff0a3e 0xb9c46f88d709f2 0x6920c3c5b31356) (w 0x1554463808113b6 0x16cc0c3848904f6 0x3c4076811f08ca 0x26ac23982e70b3e)))) (q (q (q (w 0x119427c8aba830f 0x26ac0c384d70b96 0xa9c15589f51462 0xa0406782c7052a) (w 0x3e40e1812900fa 0x24ec3f4407d81d2 0x1fe43c586c70b66 0x90e56384ca830f)) (q (w 0x23a40d285ed0c9e 0x218440c88630106 0x2562160c1c30252 0x1ec1f981a5137a) (w 0xeec180c91d113e 0x26242d9896f04fe 0x61c08f81170592 0x70c07c80f100fa))) (q (q (w 0x141c54b427f8252 0xd1c4748242868f 0x20c0d285ed0c9e 0x70c09488611032) (w 0x257428f83008487 0x12cc2f343018b66 0x251c28886770e96 0xfcc25688c706e2)) (q (w 0x4ac26784cb01b6 0x17c42f685e10c9e 0x14b449540db81e2 0x27244128a8507e6) (w 0x4a42398483137a 0x36c0c7434d8386 0x249a06dc0f10386 0x29d446d85110a3a))))) (q (q (q (q (w 0xd3406d827b1132 0x4a42d982430602 0x36e2c480f10386 0xd1e287834710c1) (w 0x16cc1a383011091 0xb4416f82c501b6 0x4a40c3811f04fe 0x3c407480f90386)) (q (w 0xc944ee40db80fa 0xd1e38e883484ff 0xd143ef832508fd 0x231c2aa8551067e) (w 0x45c1bc8a251342 0x135c07c81290fea 0x45e273802d01d2 0x96429b83b107d5))) (q (q (w 0x22642ad833f09de 0x181408b840904f6 0x20e21a6c0e90b72 0x213c2678b2907ea) (w 0xd5640f85ed0c9e 0xb244c4834d0ec9 0x36c302434d81b6 0x135c4ae87f486af)) (q (w 0x3e41ab83999576 0xd3416280e901b6 0x251c295892a81b7 0xfcc463834f06e2) (w 0x2b1c26584cf095a 0x63c18085ed0c9e 0x4a413d85b30582 0x143a160c0f10386)))) (q (q (q (w 0xc060e181290b66 0xfb41a883bb03f9 0x2b405181ed0602 0x61c08f82c1049e) (w 0x3c407c81c30252 0xaa4155821500fa 0xb1c281834114da 0xb0c07480cf052a)) (q (w 0xfdc2c840a381b6 0x193c2bb8ac7099e 0x70c04081a50bda 0x9ec1cc80e901e2) (w 0xb1c2818a6d01f2 0x20607480cf052a 0x17bc2418611068d 0x70c094881f06aa))) (q (q (w 0x93c2e581ed075a 0xd0405184d70102 0xb0c16382950a06 0x3c403e80db019e) (w 0x1f607480f90252 0xa9c53985010dc1 0xc44191408185ce 0x11cc01880ed12c6)) (q (w 0x26ac57889870aaa 0x1a6415582891506 0x27d4518827104f6 0xb3446f85b30102) (w 0x28e17382cb0502 0x11c41d1844d0b15 0x34c06580d7127a 0x1b844c9829509de))))))) (q (q (q (q (q (q (w 0x163c4db824f03e2 0xb3416588df05fe 0x255c23840db85ce 0x13bc23980ed090a) (w 0xa245418a311356 0xa0416682a70556 0x1bb20c3c2e70596 0x1edc3f6878b0036)) (q (w 0x35c23887f90e62 0x264c14a84ef143e 0xbfc06d81870dc2 0xb3446f858f0146) (w 0x28e17382cb0502 0x61e1738a830dc1 0x27d451880ad07bd 0x1b410882a70a6a))) (q (q (w 0x129c4ff82950fd6 0x11c423780d70952 0x16e417382cb117a 0x36c11084ef0b96) (w 0x28c0c38ab905fe 0xb9c46f82cb059a 0x1e2458b87d48147 0x1f0432d85f50a96)) (q (w 0x8460e1812901b7 0xb52076c6c701d9 0xd04076895f06f2 0xb2c14082a70512) (w 0xc5c06b895e849f 0xb2c140824f052a 0x245c484424f8b66 0xa544b180ed042a)))) (q (q (q (w 0x1400480310682 0x844127822514e6 0x70c07c80e90146 0xb3416582810252) (w 0x11c2076c5b300fa 0xc5c51780d70cd2 0x29d41538699052a 0x28c076827b067e)) (q (w 0x4a40e180f901d2 0x1f41658281059a 0x2892108c60501db 0x1fac1dc889f0aaa) (w 0x171c3ae424f8442 0x29b42e5824f044a 0x135c10a82a70512 0x109c4af8224849f))) (q (q (w 0x93c14a8317000a 0xb2c14082cd0b72 0x3a403e80ed0422 0xc12076c1c301f2) (w 0x174c5958b23033e 0x148432d823d0bea 0x90c1de84cf0a0e 0x257c1f9840f09d6)) (q (w 0x14b446d855b0ab2 0xd9c1b2869904e2 0x11b41cb84730936 0x2c06b828108e2) (w 0x16cc02489f9059e 0x1f405180ed05be 0x3e409481c301d2 0x11bc21f8908833f))))) (q (q (q (q (w 0x257c1bc89a112c6 0x10b2108c8bd09ce 0x8940028923122e 0x148206dc0db0422) (w 0xce427680af00b2 0x904296825d0ab2 0x9ec53a800d00d6 0xda420f847080d7)) (q (w 0x156c2ac840b0cd2 0x1ac0fc80110a5a 0xb7c110840d046e 0x1ae13d8a75117a) (w 0x89446d852d000d 0x36c13d8a7500d6 0x28c2d98049033e 0x70c07c80e900fa))) (q (q (w 0x1ae07682df0252 0x36e26b895d077d 0x15742dc83e30955 0x9c406d8901137e) (w 0x111c1b383650d32 0x11c423683970936 0x1400580d301ae 0x157206dc9f9059e)) (q (w 0x106c207847109de 0x2a5c138898b06ca 0x272c45e81290422 0x223437c419f89ae) (w 0xfcc2918799107e 0x11c427789d30ab2 0x2a5c4c585070836 0x9ec45e84d70252)))) (q (q (q (w 0xb7c06d85b9033e 0x10fc4aa419f8252 0xc4491827108de 0x67c11289bf152e) (w 0x1ac3fa80db117a 0x1f405180ed05be 0x4a40e180f901d2 0x1244af87e080d7)) (q (w 0xa2406b88490b66 0x1f405189f9059e 0x4a40e180f901d2 0x14fc3f9404980d6) (w 0x67e03587e081db 0x10fc28f885b113d 0xde44d0846f0aa6 0x139c076819f12be))) (q (q (w 0x3e4074807d0146 0x28e03581290386 0x132c26783f51651 0x11bc21f8956833f) (w 0x1401887f51246 0x1f402480a3044a 0x20d2024c0f901d2 0x1243b2407d8a8a)) (q (w 0x20c3f1404980d6 0x1ae32d85f5034a 0x27e42e38a9f130d 0x28e1068afc8107) (w 0x12417180e906e5 0x84416281168093 0x18143f8895d0706 0x16d426b85b70a8a)))))) (q (q (q (q (w 0x45e02480e901f2 0x2aea11bc5b50c09 0x12408b823d8b6a 0x9062da8764822f) (w 0x262208bc049022e 0x90e17388df167a 0xcfc106821f060d 0x2a9a127c2e304ee)) (q (w 0xc1a144c2e3041a 0x7c411b8ae3045e 0x9dc19f8345063e 0x67a0f8c2e3041a) (w 0xcfc18f883900d6 0x3b2035c24b04ea 0x3c426b806b12ba 0x82c10f8a9b0b6a))) (q (q (w 0x27d2035c2e3041e 0x8344f6899b060e 0x2122076c2e3041e 0x45c0f880f900d6) (w 0x4a40e180e90092 0x12cc2db8a3880d7 0x11ba07ccb33148e 0xa24563419f86f2)) (q (w 0x7c608b806b01d2 0x3e43f28a8f12b9 0x2a6c363883b01e2 0x82c239821f0a12) (w 0x20f207cc2e3041e 0x45c0f880f901da 0x3a4024806b0906 0x246a024c1c30252)))) (w 0x2a72035c699000e 0x3a60068217000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,46),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,20771215915279992755492794126762762269),(35,309514329630138465305336471574),(36,623980117222848017455126929433),(38,703177750375228977241928114187),(51,16108044518),(53,69521647167396488500543638),(55,66497856833785376934101131),(62,136355146301487),(64,41875732786451983178455814771676962984),(65,599232499923529776281624428690),(81,8929264565456276480169),(97,1135040712935071945),(98,19949416080169151672434694),(109,188591443229079287221741646450544765492350494811816086),(112,113808983597127),(115,65289853400927223210492040),(116,1026919682631073959),(119,534855084556336815274632355976),(121,16242032747),(122,19647258389713345988182033),(126,7379494858986439647366),(146,963870386017198219),(162,1040455772629557383),(182,968376734960574611),(183,8080547694432385982598),(186,981886983952629915),(187,125903880405126),(191,1044962121035997319),(193,170161123746613011926532778396934891323409),(195,76171514204269011489185942),(199,708167595791243854139286085654),(207,1040450275608486038),(213,5903674260600472608903),(220,864774697848676383),(223,79167052046361),(250,4462605538603907146411177665495180),(251,1121528813870096557),(252,873790146729820294),(253,1026919682966642856),(254,873796743799586950),(255,124804368777350),(257,14794739135668052885538),(258,873791246241448070),(259,873793445264703622),(260,873797843311214726),(264,596756922334668325974015393936),(267,107214464712872),(273,1040455772025569414),(274,126455112851590),(286,15436570671),(288,1966267),(289,5111783787408652625986082192031894),(294,8633945489401927565418),(295,8929309626192165789865),(304,37782289463144991374442527),(316,1085494517682217105),(319,8412584596254762442891),(321,711652310518341665),(322,1378133375302656018),(324,76171514204273959291510953),(328,837769598330101906),(329,56826413423925238221193362),(330,1089973376486105234),(331,1089973376620322962),(333,6368924221690545855929420603539496),(336,114859759342597481028821024),(337,63140865398122214537117884574230708290),(338,9298244509318241714379),(344,1135043461982617785),(366,693282995252667918627511648273),(380,1121523315305160857),(388,810742502202261534),(403,981870484633411611),(420,702640713217089569),(421,262473514573395310948597170186),(439,12027736546106405347334),(442,623980117333645615077564547217),(447,1040450275608019079),(448,15369683150),(449,596757829619378413292070903953),(450,69521130771167260737863874),(451,16241942666),(453,12765583798204147130397),(457,128452205653182433972502536),(458,127007620407462),(462,136903225057464),(467,1049431081818857606),(468,65289669010057027776749704),(471,12175328513094859710474),(475,1058466322848465038),(480,1053962173263995018),(484,8855432564711244300430),(491,9298244509318241452204),(494,1067447680156934282),(511,8154420235271450837128),(513,8412670175645416308881),(514,1121528814205788361),(524,8634058129426230091926),(533,981902380739747986),(535,1089990970954113170),(536,8412526040113757782044),(539,1058460275534053515),(544,995415378779332754),(555,869298093987979421),(565,68916704763853643288092819),(584,1121523314298642585),(587,136354006220952),(588,819754099772031030),(606,9335079443521531822237),(607,1040450275608486035),(608,5111707026057354508643886771110033),(609,138553297944732),(610,932353984919879819),(616,16980230191),(617,15705358563),(618,16242311215),(619,16242262243),(625,139104932995265),(633,75264598429080213343633591),(639,13282160193960348811304),(641,103916131229862),(643,106114483200145),(650,7674777867757640859787),(651,1040449725315375251),(652,851282596369686674),(658,309519165923766777377276010522),(659,13429734148749316948012),(664,16242229295),(665,616566985757421325704538464401),(669,1053968766440915078),(672,5866771764703841624203),(673,131956025942106),(683,87421443252359),(687,596758433233548811791408177292),(700,1675407238955171892),(701,75263491412736369298186390),(707,1135043461982863572),(708,1135043461982863540),(709,1135041812513849524),(710,1135043461982617780),(718,136904567341208),(734,132506722082992),(737,16242262246),(738,2028448957264014187361744988487686),(739,73148498426729117535846543),(740,2271889873848535090615370251567138),(741,128657222451247),(742,262466865186225991416331452422),(743,2547999),(744,3514655),(745,3547451),(746,127008760782983),(747,3547409),(750,3350805),(752,3449113),(753,3514649),(754,3547417),(755,981883686357368922),(756,869291496448450713),(757,3547421),(758,3383583),(761,2810177),(762,3547423),(763,114363101986891),(764,2271899778577775211286597128749090),(765,3187015),(766,1080962878159519856),(767,3186995),(768,1121523315976560841),(769,1121530463137489065),(770,15705161775),(771,3383607),(772,29319808793381737081315342),(774,3547447),(775,3383611),(776,3416379),(778,13872496542762679066649),(781,3121473),(784,3547457),(785,3318091),(786,869295895300432032),(787,25995004548547369836634130),(788,14942313105852063088706),(789,15052993570294320398402),(790,711649014735487006),(791,1035908187906162790),(792,309514329630174494103362068497),(793,133050705985670),(794,7600761173241754034209),(795,9298244509318241558704),(796,824246703410593939),(797,1080944184179867760),(798,932333094467485835),(800,3449175),(802,3383643),(803,2842911),(804,58337349238422802915295372),(805,1562782060006162458),(806,702641815480746012),(811,3514721),(812,1116972981198831736),(815,16926990841650492131713038),(816,13318999627365622546498),(817,7896044218846057586715),(819,1053922586415644778),(820,136355079839911),(822,27808651491857247890653210),(823,3579060201952221806617),(825,596757225045801650684908077250),(826,1589837195895308344),(829,16241877039),(830,1121528813870399686),(832,3416445),(834,6936696433977169379421),(835,3383639),(837,702645114417979425),(838,8043649714780571410522),(839,11585118278274758623261),(840,1135041812513890484),(844,1026919683100868776),(857,138552290541615),(859,684627416971264024),(865,106115020226720),(867,136353804386393),(871,810742502202212376),(876,136349643120727),(879,8597223188074167853206),(884,29319808829440772280672285),(891,8855139800492855271457),(894,1134993977985957921),(895,1121523863249158325),(896,824246703410585742),(902,708166385832406592823859871770),(905,824250002012627091),(912,932333094467453073),(913,12765561280206010277917),(914,7121294494496553648182),(915,837749804301860922),(916,864771402066083904),(919,927821796849270862),(921,963869287847886934),(922,981864992377716826),(923,80273610948704),(924,114857140314817161924935740),(925,64080595611984007657504902),(928,9187573055923462799573),(929,116009685147786),(931,1022417731398590602),(932,869291496716894365),(933,1135006073687965820),(935,972895730904776839),(936,309514329630174497402702397472),(937,6715331001493094449206),(938,37782510927659966457446429),(940,1753174),(941,14020088505352482938909),(943,869291496448458905),(944,13825916982),(945,12214738998),(946,1966314),(948,75264524655623515225505986),(949,12214550582),(968,837768498281513018),(975,9298010295745849467036),(991,5050916748228279694518374927663136),(992,7140032177226632345236223594078240),(993,119861331779735),(999,981904030141407378),(1005,1121528812259319953),(1008,16107814959),(1019,1053925882802675799),(1022,9150422813660022513722),(1043,1621353595046060072),(1044,16242032687),(1045,1982670),(1057,1026942225639678146),(1058,113813010628689),(1059,133605024776239),(1060,1966310),(1061,7158165463545855164550),(1062,932347937941610635),(1064,10551947470165694996502),(1065,1058459725644046478),(1066,1950155949793017888),(1067,19647110820264355939139598),(1068,3449209),(1070,8412692696941886718105),(1073,1085473625417687185),(1074,74962256293719262832951494),(1075,972895730972352647),(1076,8523422700980246069390),(1077,68916778559838786648817806),(1078,68916594069877852527411339),(1079,86441553801713007995387935),(1080,8412683683694915035271),(1081,10551947470165694996494),(1082,105563720646689),(1083,70730204160228680669446282),(1084,936862535705477259),(1085,29319845736440270149992480),(1086,118211527385238),(1088,10551974489564368805902),(1089,837771247731761298),(1090,869295895300268189),(1091,1139543212648366288),(1092,1121528814205984944),(1093,7121294492848293650486),(1094,37782916796570231252451357),(1095,968361891486441614),(1096,8117414157133615882380),(1097,963850593868234838),(1098,2892097),(1099,1085473625417785504),(1100,1085495067438227601),(1101,1134987379708313724),(1102,76169447916704787734986908),(1103,1040449725382910154),(1104,5866722219609308266574),(1105,7121294495598012334134),(1106,2810143),(1107,94905289007702009469853725),(1108,819735405792378934),(1109,7121267458605139001480),(1110,2892119),(1111,1121528812326559913),(1112,720663362091032723),(1113,842261101920067731),(1114,1139547611231617208),(1115,869296444452053046),(1116,7084265876919165763648),(1117,7932924192900087103622),(1118,14430003350),(1119,3416411),(1120,1139547611231748312),(1121,1085473625686253728),(1122,914317595439652998),(1124,1035945575462789254),(1125,711654513232846881),(1126,9298140877039728304144),(1127,1134992872366907451),(1128,12885426234),(1129,711654512695975969),(1130,13825998912),(1132,1085473625686122641),(1133,74962293209726508034556072),(1134,134702658117778),(1135,16711983288),(1138,15704260655),(1139,1917024),(1140,138553096110173),(1141,131955691233424),(1142,1040445877024596103),(1143,94905289007684416478355482),(1144,11806208971939372072977),(1145,76171219020309195453202601),(1146,7969961822627082592394),(1147,8080646800016091431062),(1148,864792845160382608),(1149,9298010295746184970396),(1151,873796744135131270),(1153,9150639008432972570679),(1154,8486466158039661658246),(1155,936862532081139847),(1156,8892357580805304344770),(1157,932333094467453063),(1158,8892393606303452627088),(1160,58336906516558436010918024),(1161,1085497268072218825),(1162,932353985255563403),(1164,932345738918355079),(1166,1040449725315760270),(1167,114363102093451),(1168,7084252354570109820987),(1170,8412710712439907877058),(1171,1085485721589465289),(1172,118211594494102),(1175,932356186828955783),(1176,1121515066820534441),(1177,74960522106096258303393944),(1178,720663362090967179),(1179,932333094467453067),(1180,1040445877024710791),(1183,828762948898046099),(1184,27808651491856696322809878),(1185,7932924197847889485967),(1186,11806479192865420607517),(1189,109412682498185),(1190,1121528813870252208),(1191,1544788004408262688),(1192,29319698144468883111936022),(1193,869298094524833945),(1195,129206845071506),(1197,10551803340134145040406),(1198,1040455773166624934),(1199,1040449725517127830),(1200,12765709902292852490266),(1201,7674777888648898789520),(1203,36573216146123571549315086),(1204,29319698112917294823981078),(1205,932356186828841099),(1208,869295894494970001),(1209,1040449725516931207),(1210,869297544769020057),(1211,55616491349509745386070151),(1212,458091013175300982749267083404),(1213,981886983818403975),(1214,309517654397557380915957006361),(1215,8523413693780991590534),(1216,113813011087441),(1217,114363102478471),(1218,1094475876803010707),(1219,73148498426729117535846534),(1220,1035929081647349928),(1221,2765620475205551789467375985902285994918609046),(1222,307044494512725194975226642484),(1224,1121523315976634537),(1225,6789212565475876470904),(1226,1121530463808970968),(1227,936862535235461255),(1228,71032878368518053767520450),(1229,5111783787408652626005323712725159),(1230,14020088509750865256508),(1231,1121530461929537689),(1232,125908511481958),(1234,1040450275608510671),(1235,1418702609883824188),(1236,1121528814205984976),(1237,1121530462130938039),(1238,1058460275534569670),(1239,69521130771167260804972683),(1240,2271899778577775247328590166507564),(1241,720663361621205127),(1243,8855306451275012636816),(1244,1085496718383251629),(1245,1044962121573064870),(1248,972895731106177177),(1249,972895729025728659),(1250,11806353092076122865689),(1251,614091407541384104182428123282),(1253,1085494518957662409),(1254,1085473625686147217),(1255,96718677547955175890878481),(1256,132506990485680),(1258,1121528813870399654),(1259,720663362090942603),(1260,1026942225639629000),(1264,29319845686869884500394006),(1265,1089970077414260882),(1266,828762947488833683),(1267,8966135552649935339698),(1268,8929264583050610270409),(1269,9298244509318174679241),(1271,1441253589946695712),(1272,1139516820946133137),(1273,1094493471136465043),(1274,1121502422705299632),(1275,9187564043226314096808),(1276,8929061901822569136274),(1277,8929264565456209174663),(1278,8892357580805304238225),(1279,9187505488733838868674),(1280,986376289995923603),(1281,1040450275608289415),(1282,9187505488733100589209),(1283,1121502421899804825),(1284,11806479192865622130720),(1285,1094503917571063974),(1286,1094503917638443174),(1288,1121529912375042229),(1289,9335174030111171870889),(1290,9298280541963685331113),(1291,5050916748228279694518374927654944),(1292,1121528813870317752),(1293,1121530462130856089),(1294,53199119357155448965939336),(1295,869295894763380881),(1296,932332544577454225),(1297,1121502421899878560),(1299,9039931532844889342146),(1300,932325396946477102),(1301,1117012018761105560),(1302,936862535503929483),(1303,1085495066498629805),(1304,1121502422705299616),(1305,1094493471136735379),(1306,716156463526002742),(1307,1990896),(1309,9187564043225576104141),(1310,968361891486474387),(1312,1089954680828338265),(1313,55617118610871343442477204),(1314,616555801939071663091001532552),(1319,1121502422369714342),(1322,1121523865061171383),(1323,133051108237399),(1324,564559297457987292910505312390),(1325,8929061902373466046630),(1326,15771877406),(1327,7121294485151041167390),(1330,896308694488260742),(1331,4381532844222440085561630317002896),(1332,7121262966551994310710),(1333,65288783476248604570755208),(1335,828762948898119827),(1336,73148498426727470214742183),(1338,16175112368),(1339,101167351849095),(1340,824246703410618515),(1341,1094475325906346131),(1343,7084252339176946802713),(1344,824246703410593945),(1347,1116991675178483832),(1348,8671005660219421343883),(1349,9298023757610624966720),(1350,1121502421430018193),(1352,968375087236792473),(1354,8633913996085943459883),(1355,133052987965608),(1356,124806650757288),(1361,1089998116705755302),(1362,8412710711340798935190),(1364,10604068894),(1365,76171514204268461733347497),(1366,9187577554575019221164),(1367,15771828248),(1368,10201415704),(1369,6752224486891466080280),(1370,1053941280395296874),(1371,927840490828922958),(1373,15705358383),(1374,1917158),(1375,98967590600800),(1376,86446239585456102966550542),(1377,2072806),(1380,711654509138894875),(1381,6862891406993494630427),(1383,1053941280395296815),(1384,8412526040113757683728),(1385,1035926881885814886),(1386,16242262063),(1387,599232499370032877378651619488),(1388,16980525103),(1389,2072623),(1390,253),(1391,128655343173679),(1392,1982698),(1394,869298093987979409),(1395,1135043461982658745),(1396,86441553675605619815735313),(1397,828762947891437703),(1398,1139543212648169648),(1399,986402681496125579),(1400,1121530463808970936),(1402,7896075762190894997590),(1403,106115020071065),(1404,9298262498974652268700),(1407,15571148995),(1408,53198971783200660266270860),(1409,981886983952621703),(1410,16309420259),(1411,6863008500583537827867),(1412,55617266144289887205113992),(1413,65288783485260751829147798),(1414,9298212975316300472413),(1415,1121529913448792245),(1416,7084252339176946802719),(1417,1085495066230128813),(1418,5801348568476083368658189708288032),(1421,8892353066758370107560),(1422,702640713216827423),(1423,869298093987930257),(1424,6369300612288459218998474782474287),(1426,131953543487632),(1427,1085473625417654417),(1430,702614320642777105),(1435,9298122867041077305433),(1439,711652313672720417),(1440,7600761203479598972961),(1442,465519862336850895076083253388),(1446,8929093430318898413725),(1447,579414275697974966949033885724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126a024cadb0091 0x3b62368471072e 0x247407cc35110d5 0x7b40cb411786f2) (w 0x83e17384f283e3 0x9dc10fc50507ad 0x151438b422f8416 0x124125c5ad046f)) (q (w 0x1c52024c0490e36 0xc9455a42c18a92 0x440fc8a4e858f 0x3410b8699000e) (w 0x232a16acaf7064a 0x1a241ba86cf0642 0x6dc1a0834504a2 0x1a8c57b8ad085ff))) (q (q (w 0x1a9a180c1c7163a 0x20dc4008631164e 0x1d942d786d30f2a 0xc1602485ad0a8a) (w 0xc1e0f5827f0679 0x1c32188c32f0679 0x3e41f843178cc6 0x254c1928a9681f3)) (q (w 0x55c3c6432395ee 0x1fc0d18ac10dca 0x132c32d85f50d56 0x1b5c051832311d2) (w 0x68e02483050b66 0x2c7418083250681 0x1b5c59381a3036e 0x68e18280a30092)))) (q (q (q (w 0x135219ccaf7152d 0x2b520d1c3050346 0x1b4a0d1c1a3060a 0xb544a943058a8a) (w 0x40c49f433f91be 0xd362808a54868f 0x444548856d08d9 0x172c23c807c86ab)) (q (w 0x1242d6830506aa 0xd560d18473069a 0x11e457a811114cd 0x254c52d8325150e) (w 0xd5e23981eb15ee 0x1bec40381550305 0x556420879b0d5a 0x1ecc3ec872d0035))) (q (q (w 0xa043f386eb0f12 0x44454882cd0422 0x152c0aa84790fea 0x2c9c1ab88e911a6) (w 0x12415d85b30dae 0x28c0d18473069a 0x12436b418386aa 0x106c077421186aa)) (q (w 0x280c4e5846d0086 0x184447740ef8222 0x1fe4331878b0bde 0x11e418b87f10dda) (w 0xc8c46980ef00fa 0x135c2dc8211164e 0xd341aa80a30306 0x2aba077c1a308e6))))) (q (q (q (q (w 0xcfc1ab41838092 0x84450f83388423 0x27d2108c5ad0146 0x1f8218bcb25056a) (w 0x162c27788eb12c6 0x29542d6831714b6 0x68c07784730b42 0x28c41288af886ab)) (q (w 0x16841aa81ef140e 0x68c0c1821108e6 0x10c073829486ab 0x11b44f480d712ae) (w 0x1fd40888a911406 0x16cc474815508f2 0x28c10884730576 0xd542d681a30306))) (q (q (w 0x1f9421b865881cf 0x2843fa854b08f2 0x2a4411081510156 0xd1c15385030566) (w 0xd041a28251065e 0x39c0f7821108e6 0x68c0c185ad06aa 0x39c077876481cf)) (q (w 0x1554041882a81cf 0xaac4d5859f0272 0x28c41388993068e 0xa244c4808113ea) (w 0x296a040c58f0b5a 0x26aa041c8df1336 0xc5c12189b70272 0x2042d68083041a)))) (q (q (q (w 0x28c2040c0e70306 0x287c0f686cf0642 0x2624140801b0d62 0x1af436d82ff06ea) (w 0x26436686b50d82 0xcbc15389888037 0x28c413a826f05aa 0x20400d81ef140e)) (q (w 0x6e073804911be 0x124040c5490da1 0xd1413b83228107 0x18c43ff40ef83d6) (w 0x15243c9882f0d4a 0xc406b89868273 0x2a44237846d059a 0x11cc23c87f50222))) (q (q (w 0x3bc47481550272 0x20c15d85ad0b66 0x89200dc0e70036 0x6c42440838062) (w 0x9d4188401b81ce 0x296a077c20d0416 0x2bdc4b8898914e2 0x3bc56b413983de)) (q (w 0x60c0f785ad0272 0x2aea00dc01b01ce 0x92c00dc01b01ce 0xc1200dc01b0e36) (w 0x12400d82e50b5a 0x12400d82e50dae 0x10c2024c5a50037 0x214437740e784ea)))))) (q (q (q (q (q (w 0x2b6400d40ef92b6 0x16c456a401b8092 0x6e00d80498b6a 0xd1418d831d01cd) (w 0x39e4ba86f30682 0x83c4f5857d0929 0x4e62d6834d15e2 0x15b434c836701d9)) (q (w 0x55608e82cb0516 0xb34517856d0dbd 0x55608e81550596 0x22141a08545058d) (w 0x16b4117801b03c2 0xdc1fd809a8307 0xf2c4d8826304be 0x170420a8303048a))) (q (q (w 0xc543918159030a 0x17ac2e986450d02 0x1bd435388010bae 0x1e5441b87c51036) (w 0x196c32786510da6 0x23a42658545108e 0x16bc2a681830d16 0x16b411781550d8e)) (q (w 0x16b455d81390036 0xd0419289e28137 0x4e60f08a79110a 0xe5c489851b0cf9) (w 0x112408e8495073a 0xd342808af1030e 0xd441dd884a82ab 0x23c1c3884a8307)))) (q (q (q (w 0x60c22e836b07e2 0xfb20c3c0f10226 0x18cc007808f1212 0x237410a82a908a6) (w 0x16cc2178183052a 0x68e5378a968307 0x9c429689090ab5 0x16240d184530426)) (q (w 0x4c53780cb01ae 0x1fd40c382cb0306 0x132c414864f0d0e 0x93c4fd86c7092e) (w 0x5542d984c311d2 0x35c4ab40cb8036 0xde44af846f087e 0x32c08e82cb1052))) (q (q (w 0x26c12781390d16 0x32e04d8ad50036 0x26e065809b0a61 0x28da065c7f70fe1) (w 0x58431e40d78136 0x1af423d878a8273 0x26c06b84d482ab 0x58453b884a8137)) (q (w 0x212a06bc1af0366 0x35e4c280d70232 0xd144428275042d 0x79c50f893501ae) (w 0xd1413d8a3681af 0x60e00d809b03ce 0x2140c3c1730361 0x7b608c89b28347))))) (q (q (q (q (w 0xd14107c27b09a9 0x6c04d818303ce 0x250c08e81b28137 0xcfc1148a068307) (w 0x53c58580428423 0x281c108879e842b 0xd7410a84931462 0x212c14588bb06b2)) (q (w 0x261416582cd14ee 0x4240d781b300aa 0x10c455421183ca 0xa5415483590146) (w 0xb2c53b884b0b8e 0x6bc0d9805513ca 0x28e10881e50212 0x261406b85af02f1))) (q (q (w 0x1544f2863281af 0x155c06b81af0366 0x6bc0d980550146 0x6c04d81e50212) (w 0x28e2a286668137 0x78453c80d78b5a 0xe0400642118036 0x23c0278b45064a)) (q (w 0x5840d781b1023a 0x29e417182e505be 0x16b4302404f83c2 0x4640f0890b042b) (w 0x6c04d804f0422 0x35e08980d6809f 0x15a41ca845306d1 0x15c427a85bd0aba)))) (q (q (q (w 0x2c842ca859309f6 0x196c32985d310b2 0x29d447484c30996 0x13c34582d10b5e) (w 0xb9c24b86c70676 0x8462d6809b05ca 0x28dc00785ad1576 0x44c16280eb01ae)) (q (w 0x13c16f801b023a 0x1bd206bc09b05ca 0x15143ca8837111a 0x15742ac83f30a46) (w 0x2164590859509f6 0x132c32d86530ba6 0x23a434586c70487 0x3b427889e6848b))) (q (q (w 0x10a451982cf08e2 0x16bc12288bb051e 0x13c17382e505a2 0x16b406b809b0676) (w 0xb3c14780a2848b 0xb8c2d68245044a 0x28e51b80d70136 0xb442d788e90485)) (q (w 0x16b4027833b0d16 0x26c17282e70d8e 0x9162a586ea8487 0x1a04122875b0d65) (w 0xd944c542458ca2 0x27442ac840f09da 0x23a412285230ab6 0x93e04788688497))))))) (q (q (q (q (q (q (w 0x15b4207836501d9 0x148c167855b13a2 0xb9c17282450496 0x9162d788e90676) (w 0xb9434584cb15be 0x16bc47485ad001e 0xb7c171800d009e 0x26c19d8a75049e)) (q (w 0x6c06b80a30486 0x1f0412287fc8497 0x29d4006824f0496 0xb9c16f801b0b5e) (w 0xb94027868b05c6 0x3c06b809b0676 0x16b455d82430146 0x15b44b940a3946e))) (q (q (w 0x1407580090422 0x26c16f82e5009e 0x28c08c8221059e 0x2aea051ca370036) (w 0x28e05180d78b5a 0x3ae1388b130685 0x2c842ca84fb159e 0x196c32985d310b2)) (q (w 0x84647486c70996 0x5e428b80050129 0x4740d781b300aa 0x6c2d685af0422) (w 0xb8c17382df05a2 0x26c172804f0d16 0x22ea121ca370146 0x91602a80950a2e)))) (q (q (q (w 0x16b434585af0421 0x1411287128423 0x6cc02a81788497 0x84408e85af035e) (w 0xb9c17282df05a2 0x28c121824b009e 0x212400d809b05c6 0x15145a7404f8486)) (q (w 0x2c82051c27b02fa 0x194c2e988590b2a 0x156c1f984c90cb6 0x23a4075825909f6) (w 0xb4436380a311f6 0x3aa051c27b139a 0x1c4c00884710cd2 0x28c08e81830852))) (q (q (w 0x9ec2d68a750b5e 0xb8c17382e505be 0x6c02781e70136 0x2d41d08044809f) (w 0x13c51b4045815e 0x28e2d98ad4809f 0x165427d89b9152d 0x132c3298859107a)) (q (w 0x1b1c05188e90b72 0x78419d82e305be 0xb9c02781b70036 0x5e604d82d105ca) (w 0x257c25580590129 0x60e1b2841b154a 0x3b44c5842714b1 0x36c0b781b50306))))) (q (q (q (q (w 0x22f44fd85b309ae 0x189c34740db823a 0x1e642b985750716 0x165c37c8805107e) (w 0x191441e865310b2 0x133432d85d30c9e 0x13ec41e8a4111d2 0x14b42ad855907e6)) (q (w 0x2ee53a80bb0022 0x34127852d1219 0x2ec4fc81f9138e 0x47445e80db0b72) (w 0xaec53a817908aa 0xb9c17282df05a2 0x26c19d81b705c6 0x6c02789fb03c2))) (q (q (w 0x2aec05dc04f09aa 0x36c296806a81b7 0x5e408e8a7511b6 0x6c19d82e305be) (w 0x212404d82e70176 0xc94461406b8176 0x36e0b081ae8177 0xb8c16f80bb152d)) (q (w 0x13ec0758a9681db 0x194c42c883d0b2a 0x1b1c05188e90996 0x1a2c03582e305be) (w 0xb4417282e7009e 0x9140d9416f8136 0x5ba0bcc11d035e 0x27ec0bc809b01da)))) (q (q (q (w 0x135400d806b009e 0x1ac0764179809e 0x5be0b7809b009e 0x47412585c70365) (w 0x60c0b788488307 0xb8c00d806b02f2 0x20a2035c04f0136 0x23ec12b8045011a)) (q (w 0x26c17182e501da 0x79c4e681ed009e 0x3b6035827b0036 0x44c0d9808d0fc1) (w 0x6c03580ed03ce 0x1141378a9681db 0x18cc04281b100a2 0x1ac0f381ed01da))) (q (q (w 0x13c00d82df05c6 0x116024809b05ca 0x30a024c25b07b9 0x424559404f8b4a) (w 0x26e0ef893480d7 0x2aaa061c35b1331 0x136c4d840ed841a 0x5e626d85f882df)) (q (w 0x39a07ac1c501e9 0x84c29940e783de 0x8460f2888e8307 0x1d520c1c2730305) (w 0x6f4304421383a6 0x91613b8a968487 0x112125c1710c65 0x9d454b424f95b2)))))) (q (q (q (q (q (w 0x1142d2824e84b7 0x239a127c813008b 0x16c434a42638b5a 0xa0604d873684e7) (w 0xcf2144c321157d 0x11413142a78642 0x1c42022c001049e 0x93e46986a1165a)) (q (w 0x204a154c4b30995 0x24c1f8426384c6 0x241a7800f06a2 0x2a1c23c8abe8127) (w 0x9d419e42bb8e66 0x6e41418706858b 0xb560eb8696858f 0x1c0216fc1df0c71))) (q (q (w 0x21c54442e3811a 0xb9e043843685cb 0x51a16ac2d50d7d 0x1c1a17fc0df03d2) (w 0x42435843059622 0x10cc1a5431182c2 0x64a18bc4a30942 0x72436e431b83d2)) (q (w 0x1c2a182c30503a6 0x18b218ec7a10392 0x2b9a191c7290392 0x2a02197c56f0b4a) (w 0x16c42e1433b83ba 0x174516433f8b6a 0xd1e298800080bb 0xd1e1a385ad1579)))) (q (q (q (w 0x21a5c3ab1301 0xe6c0a6434d8a92 0xc341814355872e 0xd5e48483ea861b) (w 0x23221adc8550cb5 0x764344435586aa 0x1024173435d83b6 0xd9e2a4862e85cf)) (q (w 0x74434b43738002 0xfba1a4c3490dce 0xd441f5437580b2 0xd3c2344351869e) (w 0x42417e438186a6 0x7e40fe884b059e 0x21920fec209040a 0x5dc0fe8359069e))) (q (q (w 0x23c21b417783fe 0x23d40ff895c859f 0xeec1a7c379097e 0x26ca1acc867113e) (w 0x4544f943878236 0xe7e083890a8733 0x140427a82291429 0x189414843a193ee)) (q (w 0xf041f842919106 0x1b8c292877e8747 0x11ba1d6c7830efa 0x1282015c02b004e) (w 0x85400043bd82ba 0xefe3028000842b 0x2cfc36581bf0e21 0xf2e1808abe837f))))) (q (q (q (q (w 0x1f5a1e9c2610001 0x7243d5431d863a 0x150c40043d7901e 0x1e840ed869a87bb) (w 0x76c35343df8fae 0xf9e1eb871687c7 0x21fac5450001 0xc5433643f7847e)) (q (w 0x76436943fd82b2 0xf8c407440b8f56 0x1b2c0ea86a087c7 0x174c14d41d586ba) (w 0xd7616887388537 0xef60ae864b0779 0x288a206c09b0ccd 0x21c2207c2f51262))) (q (q (w 0x102c407441186ee 0x1bc40dd87108817 0x5220ddc3050f4a 0x1e92182c0df020a) (w 0x1e8216ac1d505aa 0x82c10f44158c6a 0x106e0998192843f 0x1c0a20ac4150fad)) (q (w 0xb2a20fc7770392 0x138c41f42cb8f86 0xb2e165856e884f 0x117a1fec4b707f9) (w 0x2144565442d914a 0x1fc0d2442f8342 0x10ce1d8889e8863 0xd3a21bc4b3107d)))) (q (q (q (w 0x1a40ca44538056 0x11fe44a84ce88e3 0x2a8a240c5b31009 0x1d3a1bec22106fa) (w 0x142c513411f823e 0x48a244c5a30b42 0x171224bc0030016 0x157205fc43b017e)) (q (w 0x16044ca44a78a16 0x26a412a894c8957 0x11fe23f88f084ab 0x18ca25bc5a7107d) (w 0x155c25fc1af02be 0x21431944c38a82 0x130c35544db8112 0x1b5c0e986f903b6))) (q (q (w 0x6dc0e4871b03b2 0x41c04d86328987 0x1be435584c30202 0x74c0ed871b0dae) (w 0x20aa261c1c903b2 0x13860db89d7011e 0x13ae08381010c65 0xc840c68911152d)) (q (w 0x14fc3b344ed864a 0x2734278c83909df 0x18cc0d8802109da 0x130c3d781b709b6) (w 0x13ac36b81d70d56 0x152c3b344f389c2 0x334510882a89eb 0x1b5c0eb86ab09e6)))))))) (q (q (q (q (q (q (q (w 0x2c9a270c4e109d6 0x13c4279c27b12f2 0x13ac04281b100a2 0x7340e886d70d56) (w 0x1ebc0db84e10df2 0x287c12d44e18986 0x4c409980e3015e 0x83e10787ae8263)) (q (w 0x2bc01f813b060d 0x1a402a8767041e 0x1aac36b87af1046 0x96e1768a96841f) (w 0x210c137827502a2 0x4c405880af033a 0x5ea183c7cd1046 0x161a073c49d01ce))) (q (q (w 0xa5c15c844913e2 0x544073880502d6 0x9d454b82ed148a 0x1d403984ed0f9a) (w 0x96a073c6f90312 0x39c19e816b85e6 0x84276830700e6 0x83c3198027021a)) (q (w 0x1aac36b87af019a 0x5ac1a240218df2 0x1302107c07301cf 0xa5a12dc6f913e2) (w 0x161c15c80cf0b6e 0x7c4223825b0976 0xc845228a6b0036 0x29c3b38a9701c6)))) (q (q (q (w 0x1d40b5820f04ea 0x6e37c87cd00e6 0xc8454b82751601 0x6c0988193064a) (w 0x210c0a8401b8df2 0x38c3244131832a 0x39c04f8275152e 0xc9420d8a1e81cf)) (q (w 0x8400d80e700e6 0x6f436b86ab0df2 0x138438d81c3038e 0x6e26187af036e) (w 0x20e4203853d0fc5 0x2e41ea89fd06d2 0x6640c9844f0282 0x9bc0398325143e))) (q (q (w 0x2a5a010c7cd1046 0x840b580e312e2 0x64c01f8b4c81cf 0x840b580e7028e) (w 0x7c61628a9681cf 0x83e0b580e30322 0xfc05382a7152d 0x5ac073820f028e)) (q (w 0x6f435586f90042 0x6dc0d7871b038e 0x8600d84c30f5e 0x5ac0a3803f0671) (w 0x62c07181f081cf 0x2e2073c16b01ce 0x39a0c5c1491086 0x6f435586f90a0e))))) (q (q (q (q (w 0x130c3d781b7038e 0x20aa073c0210036 0x1540af86330122 0x23441541f18366) (w 0x7c437c81d10d56 0x84073871b0366 0x6ca010c01b036e 0x1be40d7815f09b6)) (q (w 0x75c0e6871b0d56 0x6c01086d70386 0x2a40ce401b836e 0x39e2da87988043) (w 0x7c603481610329 0x6ba00dc01b1025 0x109c41e420f83ca 0xa5e43b83f084b7))) (q (q (w 0xa9e08d81150e51 0x12920d3c42d034d 0x83434842b98c8e 0x2cc0298048858b) (w 0x26a4061404987da 0x2ce202890906d2 0x2bfa061c8af0b45 0x91c18143078a02)) (q (w 0xe043dc42478492 0x264450984d68493 0x21ca19cc50d1182 0x1d5a202c15d0572) (w 0x180439d440789a2 0x4400680070a5e 0x242412a89a91532 0xce42728583080e)))) (q (q (q (w 0x2654255850115fe 0x101e0478aee8673 0x1e3219cc3391585 0x156a077c0ef085e) (w 0x2bdc149441b8812 0xa162ff82848527 0x2c3a156c2ad0dfd 0x12d425142ef85de)) (q (w 0x89e11385c8884f 0x10be57886911431 0xd0c1a0823103f5 0x8c60ac842683f7) (w 0x2762213c753035d 0xe5e1f683ef072e 0x27820dcc1b90f49 0xd2e0ae89410696))) (q (q (w 0x2492122c2710489 0x12760a3814b074a 0x10c2010c0ad0041 0x7040dc40ad838a) (w 0x6e616386cb0e22 0x71619a861b1339 0xcfa163c47b0d11 0xa1c14685ab085e)) (q (w 0x1672120c2410586 0x1ed2143c8df05d6 0x15fc578428d86a2 0xb2c50842c385c2) (w 0xa2e170828b0afe 0x1172165c3070f91 0x10be23d833f81f6 0xf361f883cd07dd)))))) (q (q (q (q (q (w 0x1c82218c53f0001 0x152440641e783ce 0x89404189968947 0x90612082cc8107) (w 0x21d40eb806b1215 0x12ae0db80030d2e 0xb2225dc4790995 0x87404142418482)) (q (w 0x9d4179833c8983 0x57c16f44c383de 0xc46188806a85bf 0x22c20f8c1df03e1) (w 0xe0447a44d183ba 0xd7e1af841089c3 0xe164d783510709 0x12221acc38106b1))) (q (q (w 0x1364113438186a6 0x10461838768844f 0xd7a18bc4dd062d 0x33c4e1435f86c6) (w 0xbcc1768006819f 0x1226274836e86c7 0x7ee57b81eb03f5 0xde4001811709c1)) (q (w 0x13664bf895d0baa 0x157a26ec1590de1 0x1a1212bc25704b2 0x127e252849f02a6) (w 0x80a270c54b0001 0x1b22101c2690542 0x133423d8b370966 0xaa2272c455099e)))) (q (q (q (w 0x1440ce44e98cea 0x10a0bac17b02ea 0x13b60a6814b03de 0x1632281c05502f5) (w 0x41417f45058892 0xc1642e83048a0f 0x233c37283190f39 0x5d60ba81968a13)) (q (w 0x19720f6c1df03d9 0x275c394450f8bf6 0x14461f08a791172 0x1442289c5450f55) (w 0x1b9c43a81b70956 0x12ae3d2869703a2 0x144622388430ce5 0x1bc43d281cf0d41))) (q (q (w 0x7c0d941cf8692 0x249a00fc1b7020e 0xd261b8890906ea 0xabe0a782af0291) (w 0x1e340ab8ac90dc9 0xca44994157864e 0x2c1c3ba4327808a 0xdbc2fd85d886eb)) (q (w 0x10d414e803701ba 0x31c2f0812b025a 0x11f40d289670be2 0x642f0812c806f) (w 0x197c0d280370be2 0x6616b847d01ee 0xd3a01bc4730551 0x219c44f83ef00b2))))) (q (q (q (q (w 0xc3c2d286ae80b3 0x31e13980450d2e 0x9ce1b48909094d 0xa7620e848708d9) (w 0x1afa1b7c22f1635 0x10d635886cb03a6 0xd5a253c38f017d 0xde442e84870766)) (q (w 0x269c18143b3833e 0x8ee11d83a68a2f 0x6e21d3c2eb15d5 0x147602281b71232) (w 0x14862d680450f5d 0x148400080450a25 0x8f42d8837c8a43 0xf3c4c1423d8002))) (q (q (w 0x11441b4437d87aa 0x28140a6839d0b42 0x2404183cd050e 0x88401482eb021a) (w 0xe9c0118031043a 0xa6280817e8047 0x14fc2a487970f26 0xa458281448063)) (q (w 0x241a014c02909e2 0x35c4fc4145804e 0x1401482e90106 0x160a28001047a) (w 0x51400284c10599 0x152441740058052 0x1c5413087fe8107 0x133c168835a81af)))) (q (q (q (w 0x202c46f8a750a3a 0x11cc4ff848d0f4e 0xfcc0228009023e 0x2020a6c0050802) (w 0x128c040c75908f6 0x169c4e7882e82ff 0xc42a48abb0d4a 0x133c32d86210812)) (q (w 0x428e817f0946 0x53411e85210046 0x212400283f30052 0xf640cc40058052) (w 0x17a011c07704ba 0x247c1da806d00ba 0x7641884029810e 0x44c08c864c8063))) (q (q (w 0x17e44a8a0880bb 0x2752036c10b041d 0xda20a6c0e91532 0x1434061417f879a) (w 0x83e07b88508187 0x7fc08ac11512bd 0x45c048808f0ad2 0x26840bf411789be)) (q (w 0xc94008417f86f2 0x11ec43d421d8642 0x6d40f0897a8443 0x28f20dac11b0366) (w 0x120c274425d83c2 0x1d9a166c6d7050f 0x8cc1a243118cf6 0x52c1d2804306b7))))))) (q (q (q (q (q (q (w 0x92c0d8439d828e 0x92e45984db0aae 0x7bc36b82d70599 0x2a5c41e883f0d86) (w 0x253427d85290a5a 0x226420d840904f2 0x20cc41c882d04f6 0x1e042a2853f0a92)) (q (w 0x1f8c0f7c01b008a 0x9e640288130ece 0x18c4374801904b5 0x1143c08a570cde) (w 0x14fc41c854902ba 0x1b5c40981c700fe 0x96e21b834a8033 0x643fa83790b4e))) (q (q (w 0x1143c086d701ee 0x15244168ad50fc6 0x96a00cc813038e 0xde41d985a701e2) (w 0x5ba12dc7cd1046 0x11dc23a82a3048e 0xaa402384bb0786 0x20843e584b312c2)) (q (w 0x1fd407f84b702ba 0x20e4416801904b6 0x22fc340864f15aa 0x151429f85490c22) (w 0x71c57485ef0bda 0x1d9c38d82790d56 0xc443cc80450f02 0x663f18813100a)))) (q (q (q (w 0x2ab20b7cad90ecd 0x2cc13882450b0a 0x14044fb851b1112 0x1143e6882301da) (w 0x122428784fe8167 0xafc143821b0712 0x3ec16b82dd085e 0x196c30685e508f2)) (q (w 0x12cc25d864f0d0e 0x13f41b6839281db 0x17340bc83fb0066 0x1840318417062e) (w 0x8c41c5818500ca 0x2bdc37c81590eb6 0x195423c87450532 0x193c322865b0bd6))) (q (q (w 0x12ec3288681133a 0x9141a240338966 0x20e41a0830b0066 0x165427d80ea8067) (w 0x79401982d102d6 0x194c42c80ed0dae 0x2cc41e84790976 0x20cc41c882d0d56)) (q (w 0x151429f854903de 0x11540b7883f0966 0x1e6402287810ece 0x6c40988050622) (w 0x6d2019c7e30032 0x10fc08a40618122 0xd5c04784530c66 0x1844bf851f123a))))) (q (q (q (q (w 0x20cc41c882d06f2 0x1fd42a2853f0a92 0x208c3f180190066 0xc4402287670f9a) (w 0x2b542d987670a96 0x28c3b340198ece 0x18cc0b9863c8067 0x2b52031c39f1402)) (q (w 0x14fc41c840915da 0x2b6441f40658ece 0x1fd2051c7670966 0xb3c49c80b3869e) (w 0x132c38d847314ae 0x20b42f68657041e 0x152430c861f1066 0x1d9c3e683370a8a))) (q (q (w 0x1b5c169880503b2 0x106a075c0190f5e 0x19441f897d0a46 0x20e420480eb04ca) (w 0x1ebc3b382d30a7e 0xcc40280a30032 0x1963b388290dae 0x11cc52b83590fe9)) (q (w 0x19433d87988147 0x2f406e40658ece 0xe442b9812d025e 0x164c2ed8945044e) (w 0xa8410182db050e 0x2bb44a6883f107a 0x20843a2826504ce 0x139c2a688050ece)))) (q (q (q (w 0x1a0432d85e50c42 0x132c32988590ca2 0x3ae00c87af03b2 0x148c2b885bb107d) (w 0x14044d48af1110e 0xcdc16882db107a 0x1944310868101d6 0x1ebc0ec84cb0cb6)) (q (w 0x12cc25b40eb8032 0x1d9c56a880501d6 0x13543b384090a62 0x90414a40eb8ece) (w 0x168411280cf0556 0x14c2067ca191312 0x33c1708a9704aa 0x13bc41c84090186))) (q (q (w 0x120c3fa883d023e 0x1d9c075847314ae 0x1943c080330dae 0x9f2032c7671052) (w 0x2bc450c8887058a 0x20f44a6850104aa 0x643d782d105b6 0x152441685451066)) (q (w 0xb1450c40c38ece 0x221c47c827d15e2 0x33e4a6850104aa 0x165421c8661104d) (w 0x132c067883d0b26 0x187430f88590cae 0xfec05180c311e2 0x20843e583f307f2)))))) (q (q (q (q (q (w 0x643d786d703b2 0x13bc41c80650d56 0x152441685451066 0x120c23f40c38ece) (w 0x1202075c1d905b6 0x45641f84cd0966 0xb4457884491431 0x5ae32d862111e2)) (q (w 0x33c48485a7022a 0x20b406180eb107a 0x208c2a285491066 0x1b5c0ec87670f9a) (w 0x19435580190f5e 0x30e3f184ef1072 0x19ac06e82130af1 0x164c31586290bba))) (q (q (w 0x4bc41e843b017a 0x28c06784cb025a 0x1f2c1f983f907f6 0x216401a82011042) (w 0x187c32b861d0bc2 0x152441688f115aa 0xb640ec86ab0fc6 0x13bc41c84f50186)) (q (w 0x1ebc3b386d700ca 0xce408a40358032 0x3ac267883d08e6 0x187c32b8ad5006a) (w 0x13d406182d911e2 0x19435584ef1072 0x643d7876703b2 0x9843cc40358dae)))) (q (q (q (w 0x1962d385b5107e 0x120201ac0351025 0x204c23c801b0552 0x6c03287668147) (w 0x201457080190f5e 0x5bc41f40658066 0x26c27584be817b 0x1c6c01a855703c6)) (q (w 0xc3c07340c380ca 0x18a067c0190f5e 0x12e440286f903ba 0x187c32b84cd0966) (w 0x1aac13580cf066a 0x20cc41c87e30812 0x1d9c2a2853f0a96 0x1ebc00d8813006a))) (q (q (w 0xfcc032871b0032 0x23c0794063817a 0x7740d781b109d6 0x1e6437c883302c6) (w 0x1ebc1878319019e 0x19438d80350032 0x20f405180b2819f 0x1f8c4ca82cf1272)) (q (w 0x20e42b88473105a 0x71415485490a96 0x204c3e688050a7e 0x195c03180650e36) (w 0x33c19a8ad50c3e 0x1d9c00c87af0036 0x9ac56a85b30037 0x1ebc3b380c30d56))))) (q (q (q (q (w 0x2342fb40a38032 0x152c12f87e307fa 0x1aac0f1824b0f32 0xcc402801b04d6) (w 0x1ebc3b380a30df2 0x19438d80350032 0xcfa00cc0bd00c6 0x384267401b88fa)) (q (w 0x17b4320864f08ba 0x16b400c40338be2 0x18e0fb832c806b 0x62032c5b10031) (w 0xd841a440a38b5e 0x2f61cc80188167 0x30e187835d1411 0x62067c2150031))) (q (q (w 0x57c51040e1883a 0x102417388ed0d6e 0x1b5436886c50da6 0x14fc2a4854b0a8a) (w 0x282c00c40e78d72 0xcc4073843481d7 0x39e0ea86cb0506 0x3ce1f880350781)) (q (w 0x45635c854b0d89 0x135a097cadd106d 0x11428083a105de 0x5ce2be801882df) (w 0x1afa0bcc8b50031 0xc04184418581ce 0x7162128018836b 0x620eac56f0031)))) (q (q (q (w 0x108400c41e38ad2 0x7de211801883df 0x62100c4290031 0x1d0400c4203851e) (w 0x84e4c28018841f 0x62027c04f0031 0x283400c4215865e 0x89616180188437)) (q (w 0x62113c28b0031 0x45c00c40c7818e 0x90614e8018822f 0x73a00cca7b0031) (w 0x6cc0d7808d02be 0x82c4794245836e 0x72c0ec86f08417 0x89426982268397))) (q (q (w 0x22440bd8198844b 0x20541c586fa82f7 0x39e0ec80e6844f 0x1c5a125c3870501) (w 0x109a12dc6f5037a 0x98604d8557146a 0x68e50081a31151 0x1aec3b782f70681)) (q (w 0x2b9213cc1c30392 0x1c0c3b78a8d1116 0x28d213ec1c303b2 0x1a451a42818136) (w 0x1dfa0d6c1ad0162 0x1d82141c27b0ec6 0xa2e218877f0812 0x1d34147c0350759))))))))) (q (q (q (q (q (q (q (q (w 0x1c9412c81590ab6 0x12e41a28ae5116e 0x155c0d187750eee 0xa2c56e8783036e) (w 0x56414742598dc6 0x1d341a088a30eda 0x9ec1378275116e 0x1b8c3bb84b904b2)) (q (w 0x6dc2ab81a30eea 0x1dda0accadd0f06 0x1b8c0ac86bb039a 0x1a4c0e8877682b3) (w 0x1dda0acc6e302b2 0x1b8c0ac8703037a 0xd94227849c82b3 0x1dbc0e987768347))) (q (q (w 0x29a20acc6e302b2 0x28d420f876f15ee 0x6f60ac81b7028e 0x6b412cc41f0edd) (w 0x6f4071818914d2 0x6dc05880b700d2 0x6ac20f41ad82b2 0x37c19e88a90ede)) (q (w 0x1a40db81910312 0xd143b7419182b2 0x51c51a81bd883e 0x56403481b70322) (w 0xc8453440a98152 0x107c0f88a348517 0x210c010828b0ede 0x1dc43bc8151028e)))) (q (q (q (w 0x107a010c159036e 0xa563b7828f84c2 0x2bc01080e314d2 0x5640db81ad0152) (w 0x21404488a88043 0x29406f81bd035b 0x2960db81590042 0x15406680271151)) (q (w 0x2940988147037b 0x6dc3b887790152 0xc6a052c02102b2 0x5640db80b90516) (w 0x2a404f83448153 0x22a4066841f0ede 0x51c01380a5146a 0x33a04fc021036e))) (q (q (w 0x27e010809f010e 0x2e2054ca6904b1 0x27c05281b70322 0x56407180a8814b) (w 0x27c06f81ad014a 0x672010c1590042 0xbcc534888b0316 0x6dc3b8877905da)) (q (w 0x27e0a1813f02b2 0x2960ac81b7051d 0x6dc13040a98ede 0x1cc04f40b982b2) (w 0x840ac80a9116e 0x6240d588a8813f 0x6dc51a814901be 0x107c0ac8069013e))))) (q (q (q (q (w 0x56403988b70ede 0xa0420f40a98042 0x6f40c940cd82b2 0xbcc534888b015e) (w 0x4cc0ac81b705da 0x624066876e8313 0x2c7a054c0a90042 0xbcc53480cd9116)) (q (w 0x2a415780a50ede 0x5640db8021013e 0x22a402b80228043 0x64c07280df06d2) (w 0x5640db87710ef2 0x107c04680ce8047 0x8c44580578ede 0xc8402b402382b2))) (q (q (w 0x8c24c80e30636 0x3343b7402382b2 0x5640118753083e 0x28401f80390082) (w 0xa52011c021013a 0xfc0ac81b71116 0x4ec1a040578042 0x6dc05c841f0ede)) (q (w 0x2c7a04ec02100ae 0x29645b809f84de 0x29427681a30925 0x2960db87710ef2) (w 0xda420183cf07d9 0xe405280cf0482 0x1c0c13c8023007e 0x1dbc02b81b70eee)))) (q (q (q (w 0x1043bc80b9083e 0x8e04e87710042 0x38c0a08a690679 0xcf201fc159036e) (w 0x67403980a7116e 0x107c3b7803f0046 0x6dc01080570172 0x18f4454402182b2)) (q (w 0x13440db839f0ea6 0x1a4c3bb81c70e06 0x863b081590042 0x151c105821b0ef5) (w 0x22643b9822b15ba 0xd1411c87630efe 0x29a413e89331116 0x5640db81d70d26))) (q (q (w 0x1aec3bb81d90ede 0xc8422b40238042 0x7640e1876f0e06 0x8c01086bb02b2) (w 0x75c14186928047 0x8435d81d90ede 0x201a010c7770046 0x13743fd4023844e)) (q (w 0x3c19187bc807f 0x4c18240578012 0xbb4179800c813b 0x1cdc0e38014814b) (w 0x72c53f87a48153 0x76c39440b9830a 0x51a066c0150e6e 0xb1c350403b8076)))))) (q (q (q (q (q (w 0x6262f988f082b3 0x62e28489210f61 0x64601a83f51039 0x1cda0d1c31f0685) (w 0x21d404381ab8646 0x6f61fa8aa8835b 0x644059886d06ad 0x72e01a87648167)) (q (w 0x82e0c8835306ae 0x200437a824311cd 0x384105422787ea 0x90e0ae82b88417) (w 0x96634f8695031e 0xeec317426180ca 0x234213cc5491576 0x1a5c03f87a3080a))) (q (q (w 0xd3c1dc83ab0826 0x6f4022887504f2 0x118c08f835301a2 0x127c113427d8416) (w 0x22fc1fa880103e6 0x1fc07a85ef0616 0x9f413083f3015a 0xd3c1dc83bb00a6)) (q (w 0xeac209835304f2 0x82c1f7804510ea 0x6f4231811f0222 0x214203fc0f101a2) (w 0x1fc00040ad8486 0x82c231811f118a 0x3841e8827280ff 0x994136863b0ab6)))) (q (q (q (w 0x1ec1f28a2910ae 0x100a0f9c19106a6 0x89e1a983ef01c2 0xbf40e081f30322) (w 0x81439482090d6e 0x114068835301e2 0x444231811f037a 0x446168807f0416)) (q (w 0x2b63d180ad0f09 0x1fe03f8087044d 0x1fa043c1910222 0x47c043884b0322) (w 0x1fe068835308c6 0x48c01383b71579 0x14ea043c07f01a2 0x344043810d0b66))) (q (q (w 0x35c2d38082810f 0x42a48abb0f26 0x3442908123047a 0xdca041c07f010e) (w 0x20e0688083021a 0x10ac1b280eb0745 0xe540f78368810f 0x9c1a98145079a)) (q (w 0x7fc01380870322 0x1fc068808309f2 0x43439b40838e86 0x148404181c90372) (w 0x20e0de804501a2 0x1141dc81ad07e1 0x13140ca40878006 0xc0d6887500d2))))) (q (q (q (q (w 0x35e02281bb036e 0x436029805b0329 0x1104215844501ad 0x8fc1864087810e) (w 0x1e8c400878d0dde 0x17bc30888bf094a 0x2b206bc0ef02ae 0x7a4185825901ea)) (q (w 0x406b810d0336 0xeac1dd805300b6 0x21c022841301e2 0x111422081bd092e) (w 0x1fc04180650856 0xfd43ca40ad81a2 0x1eac4e7812e81af 0x17b430c800107ea))) (q (q (w 0x574063830281eb 0x3d4353869f047e 0x1140c785ef0c22 0xd44b580d70002) (w 0x21c0788065015a 0x3440de807f0106 0x7a4238407f8146 0x20c03280ee8107)) (q (w 0xf5a041c1a102a6 0x17d4041803507ea 0x1114022845f0c86 0x10ac3ac841306d6) (w 0x10b40c740838882 0xdac20987590002 0x20c032804510ea 0x48c0de80f10146)))) (q (q (q (w 0x1fc23380d1005e 0x6ec01980ee8107 0x5d439b82bb00f6 0x212c1968137034e) (w 0x1c9c56e815d1436 0x1cd4222844300ca 0x3c43e784410856 0xdac0de80450826)) (q (w 0x119c44982050246 0xd4c0418209040e 0xce068807f005e 0x16cc043c3f50ccd) (w 0x1fc01780830066 0x12a41f8403381a2 0x3440938027005e 0x14243c2407f8066))) (q (q (w 0x253c22d40838316 0x20d44078479015b 0xbc00180f2818f 0xd940198127004e) (w 0xce068807f0856 0x65203fc47910f5 0x2a431640ef83d6 0x3d60e2803281e7)) (q (w 0x5fa086c027052d 0x139c3a18453072a 0xd4c233846300b2 0x38405981ca80b3) (w 0x2ce1a9803308ce 0x119c068810d0a75 0x2cc02c803501ea 0x1d62019c03301c2))))))) (q (q (q (q (q (q (w 0x116202cc033023a 0xb22059c4cf115a 0x77c02e40f585a2 0x99400a8181016e) (w 0xcdc4e288f10256 0x18842f2864f0996 0xfa422c86430d0e 0x104c078836b1296)) (q (w 0x11ec00082050212 0x23fc07a81d900b2 0x1d0c035852106a6 0x17606880330232) (w 0x1d1c02e84f904f1 0xcc08c87430002 0x62422c405d81a2 0xfac046836b002a))) (q (q (w 0x104c078805d07da 0x76402c847b0002 0x14841a988ff01ea 0xcc08c874300d6) (w 0x1884478405d81a2 0x102426780150cb6 0x76407a805d07e6 0x148447f800108f6)) (q (w 0x3441a9874300d6 0x72c02c80330232 0x1b1c4ca808080bb 0x2424267843f0886) (w 0x6440ed835307e6 0x5542638a1680d7 0x139459b83850d8e 0xdac56e836108b2)))) (q (q (q (w 0x1ac20383ef0856 0x186430f86870cae 0x76c032808f0826 0x14c22281f48103) (w 0xfb421584410362 0x3d60478407123e 0x104c1c086d908b5 0x193c343819105a2)) (q (w 0x2424200806b087e 0xcdc19a830b01ea 0x2640ed826b0102 0x1ae0c8804506a6) (w 0x102416a81590159 0x2332040c41307e6 0x193c26588e91442 0x265436c84590d0e))) (q (q (w 0xd8422181b7070a 0x10ac0d8836b15ba 0x101c48f83ef0f86 0x34420980f10102) (w 0x16408e8109008a 0xcc02e808f0396 0x3c403580008103 0x1740e580590212)) (q (w 0x2040688033023a 0x2b74545822080d7 0x104c1d583b90f46 0xdac05940ad808a) (w 0x2b41f683f107e6 0x1ac16a86bf08f6 0x17404780810132 0x424022841301e2))))) (q (q (q (q (w 0x202ec0590066 0xb6c321862111e2 0x265436c881508b2 0x2424350843f0886) (w 0x3c41f689050812 0x72c02c841306a6 0x1143d283e11142 0x46402e81090d96)) (q (w 0x6440688033023a 0x1cdc1dd88e680d7 0xcc08c80d100ba 0x1ac20482d48103) (w 0x1141b5808107da 0x17445081cb0212 0xf8401980d10232 0x2654251800080d7))) (q (q (w 0x190c3108a088103 0x1b6440a845b05b6 0x110c56e88170102 0x245448481b7087e) (w 0x1943c7806b07de 0x22843d286cb0e6e 0x46402c81cb00ba 0x3c41f080450212)) (q (w 0xcc068841306a6 0x9e400040598322 0x1ae25483c080bb 0x10aa040c34f06e5) (w 0x1aa04cc3650762 0x49404c806b806a 0x1e6a056c05901a2 0x25fc03340238046)))) (q (q (q (w 0xd4c0d483ef1212 0x119c019811b00b2 0xd3c29d40678322 0xcc08d80d106a6) (w 0x19c48a40b388c6 0x2b423381e30166 0x19e05680e10066 0x118c03383bb0101)) (q (w 0x3441a980ad0236 0x12d403f40678066 0x83c40086f5106a 0x1743b288e707ea) (w 0xeac20981b103ba 0x10ac3e18759020e 0x2641e0805b011e 0x34401980670216))) (q (q (w 0x88a02ec4a9006a 0x19e02c83f1004e 0xdac233845f0eb1 0x211203fc41301e2) (w 0x83c33380c7011e 0x2c32040c76507ea 0x2b74474409995ba 0x1e3c01f80ad8942)) (q (w 0x3c4040403f8ff6 0x1f0c02e80330826 0x10ac1b088c90eb2 0xbc23380d10146) (w 0x23c0ff4081806a 0x34403383f1004e 0xd9c019805d0102 0xfc2013c00101a2)))))) (q (q (q (q (q (w 0xcc02e8081011e 0x19c497802680cf 0x9e040805d0066 0x21a02ec0350ccd) (w 0x1aa033c0d1006a 0x24401783f1079a 0x2452033c03300ce 0x6dc02c812508ce)) (q (w 0x1660198067004e 0xf72035c1b71229 0x7c40d88153015a 0x1322040c08f0812) (w 0xfc474802308f2 0x83c0328add13ae 0x22fc327808111d6 0x232431f8687006a))) (q (q (w 0xd84222806b00fe 0x104c3e1842b0882 0x23c00181b701a2 0x164085875900ce) (w 0x8e1f980270066 0x23c01381b7030d 0x8c28a403f8066 0xcc033808f007e)) (q (w 0xa4a011c027036e 0x9e0c8831f03f6 0x644232848701f1 0x9c402a83c88067) (w 0x94c1378193033a 0x254c1a18133014a 0x75201fc19103d6 0xa4402cc03509a6)))) (q (q (q (w 0x163418f8067808a 0x103c119815101ca 0xc94052800d068a 0x7ac57b803f0652) (w 0x49c01189a50242 0xfe0c880450006 0xda422680e501dd 0x9c234837100ce)) (q (w 0x6444d281eb008a 0x14c1da805b001e 0x49c011803f0242 0x21e2013c0450006) (w 0x1c400781eb0262 0x154019403f8322 0x4fc09e885d007e 0x3c0138465026a))) (q (q (w 0x1140018121024e 0x9fa001c0cf0322 0xbcc44b40278322 0x43c270872e8067) (w 0x2ec1b1403f8006 0x7ac022803f024e 0x1524569403f8322 0x3a454c812712ba)) (q (w 0x6441768045000e 0x7ac01f80010176 0x14e0c88368807f 0x11aa02dc19110b9) (w 0x64400840678322 0x360c8800c8023 0x27fa003c191000d 0x644421406b8322))))) (q (q (q (q (w 0x1fe0c88a0480e3 0x2422040c1910979 0x6444ec40878322 0x2ce0c88396815b) (w 0x3a2063c1910805 0x64426c40d18322 0x3a60c8836281c3 0x532077c1910a21)) (q (w 0x64410e40f58322 0x2760c8809c81f3 0xa1a052c1910149 0x1a9c41a883703ae) (w 0xfd447386d31002 0x4ac253812c8213 0x5bc1b7410d878e 0x67a088c3a11112))) (q (q (w 0x1ac011c9a50046 0x1f1208cca3b00d7 0x30a08ec3f5006a 0x1c444f4037806e) (w 0x26c39440c38046 0x12208fc2df03da 0x5cc24a4049811a 0x15e00980568243)) (q (w 0x2632091c6810b75 0x49608e84b1095e 0x49e38f81c3102d 0x682097c47b099d) (w 0x28f2098c2bd0b9e 0xe340924135836e 0x165426582a9053e 0x17b442c864f0b26)))) (q (q (q (w 0x6844b481310be2 0x31608e80c4826f 0x43205fc11d017d 0x2c001410d823a) (w 0x2e022811e8007 0x5ba08ec36f09a5 0x1140fe411f89c6 0x5160228176827b)) (q (w 0x9bc3a580e91611 0xe403a80af04ea 0x71c0e486af0f62 0x1c7c0db88170dfa) (w 0x1f4444d835f00a6 0x53609386db0482 0x3e40a8c2750ebd 0x2ca0abc0df033a))) (q (q (w 0x1d40ab80cf07aa 0x71c0e486af0f62 0x11b402988170dfa 0x1f440a682011252) (w 0x1b6c120871f036e 0xd344174127824e 0x53610080cf12be 0x1abc04586b30001)) (q (w 0x53444d8817038e 0x6ca093c71f024e 0x584041414d836e 0x91c2e0415782e2) (w 0x12c405f41598626 0x132c267838f002e 0x178c32b812d0256 0xaf4098804b0c16)))))))) (q (q (q (q (q (q (w 0x12e07b81c30cbe 0x133c00b815b0219 0x4b40d088810996 0x70c2f185d10cae) (w 0xa142ec401781ee 0x4ac060843d01ba 0x31205fc29f0386 0x684440815b003a)) (q (w 0xa7c05f85df0bda 0x19e43058615057e 0x70c07b804b002e 0xd430240178906) (w 0x8e4115821a803b 0x12e022812905f6 0x87a05fc2f501e9 0xca405f82fb0096))) (q (q (w 0x2ec46c88630d86 0x12e022812904f6 0x72a016c02d01d5 0x63405a404b8096) (w 0x23640468a210812 0x12c42487dd04f6 0x12e00085490a96 0x214c05a825700f1)) (q (w 0x102413d89cd05ce 0x2d0437b86f5011a 0x73409481b70096 0x429f854b07ea) (w 0x6c2025c1c3037a 0xb9c49c872902be 0x102c3d4808d0812 0x12c46a80b90f5a)))) (q (q (q (w 0xfd40ec8129036e 0x6f400085490a7e 0xd4353404b8386 0x12e0eb83f50096) (w 0xd436984d10ccd 0xfd40db81390096 0x1b4c01686d080f3 0x1e41cf890b005e)) (q (w 0x6dc00083f50a92 0x9dc2f4402d8096 0x1f8405d8af7156e 0xb408a80010a96) (w 0x6d2016c04b036e 0x6dc05d8af70066 0x71c38c402f837e 0xb401784310d52))) (q (q (w 0xd41fa86a6805b 0xfd401a86f48067 0xb6016803303a2 0xe7c00a81010489) (w 0x73c43a81b70272 0x614000854b0d36 0x1ca200ac02d0096 0x235449b839f048a)) (q (w 0x2352019c875036e 0x41c08087290272 0x73c00a81db0066 0x6dc016818510ea) (w 0xcac0ce40158096 0xe4157403380e6 0xfd45584079821e 0x28f412540b58096))))) (q (q (q (q (w 0xcf450f8288817f 0x2d605a88e68183 0x15243eb89bb1019 0xd405a40c58a96) (w 0x287c57b8216816b 0x22f422a8249027e 0x22f4124813f12e2 0x54405a40dd88aa)) (q (w 0x21f439d40eb836e 0x2dc05280e900ea 0x5040998a1d015e 0x2be19e817501ca) (w 0xce06f80330021 0x1a40298371012d 0x140c237819900ea 0x3940a181330056))) (q (q (w 0xbb40198175015e 0x1d2a019c329067a 0xcf40cc82ed00e6 0xc84192874a812f) (w 0x1540828126816f 0x224405741078a06 0xbb43a5810700e6 0xcc05b833d012e)) (q (w 0x6dc05a80dd01d6 0x224402a80ae8067 0x25e039819902f6 0x1a3419e82ed0bce) (w 0x2afc1928096815f 0x2bc25980c105da 0x6dc05a80dd0066 0x2d2019c4ad01d6)))) (q (q (q (w 0x28c0194097963e 0x17f429c805c8067 0xfe1a28007007e 0xef401a83f71569) (w 0x14140ea405d8f22 0x174209846d091a 0x1a3428c8a99007e 0xc9452f802701f2)) (q (w 0x25c18583290642 0x1140db80330146 0x2c7a019c0eb016a 0xce05a8033063e) (w 0x33a01fc10f12ed 0x29c05588910166 0x414283814b0142 0x247c067409781c6))) (q (q (w 0x52c0c9819d00e2 0x25c104800300d2 0xfe17680e3007e 0x37401f8035159d) (w 0x9bc07581b7016a 0x145a01fc0330002 0xd42b88ab5047e 0x12cc02e841303aa)) (q (w 0x2afc05185e702ba 0x146405b87911532 0xca41908a5f01f2 0x401f830b063e) (w 0x114075803304de 0xfd412d880e8067 0x1c22019c033006a 0x2400780130152)))))) (q (q (q (q (q (w 0x93c57b80b4801f 0xec00340138066 0x3ca01dc10f01d2 0x93c05a81050006) (w 0xf2c52f40038066 0xfe127832505e6 0xec58182530345 0x51c119833c80bb)) (q (w 0x2994033406985e6 0x1a40088077013a 0x17400180f301aa 0x6dc0cb819d00a2) (w 0x4c019824f016a 0x19e00a80c480bb 0x17407c82f306b5 0x6dc05a8033049e))) (q (q (w 0x9c052835a80d3 0xc9401d806901e6 0x4c019824f00ba 0x51a013c1b7016a) (w 0xec0018027007e 0x2d40db805d064a 0x9e0098033049e 0x93c0b4816701e5)) (q (w 0xc01f839c80bb 0x2d40db83250076 0x1a60098033049e 0xf401288f700a5) (w 0xec03b805b0292 0x65c0ce805d021e 0x2d40db802700d2 0x4c019800f049e)))) (q (q (q (w 0x122c1cd846e804b 0x8b40338000804f 0x2d411d80270086 0x162013c0030066) (w 0xfac079846101a6 0x2b403880c3123e 0xbdc24580810562 0x16c1ed819307fe)) (q (w 0x93c012800f0292 0xc0138147007e 0x6dc05a80330026 0xbc55f4027819e) (w 0x11ba017c24f04e2 0x43c1bd837d00b6 0x2d40128027019e 0xba007c033001e))) (q (q (w 0x34079402584ee 0x943af8027800e 0x2d400780df036e 0x1d240098033049e) (w 0x93c0098025036e 0x43c00140258066 0xc944a94003816a 0x4c00780df004e)) (q (w 0x4e05a8033049e 0xd1411a822900cd 0x6dc00980010066 0x9e019802c8027) (w 0x39429c8957101d 0x37c013846d1022 0x50c019824f004a 0xc05a800f0026))))) (q (q (w 0x17a41798a428007 0x72007c0c90022 0x4e000888f011a 0x4085890b0039) (w 0x3c0168736803b 0x4c036888f00aa 0x2d4001801d0216 0x45c04a400f836e)) (q (w 0x1234282821500b2 0x80406980bd113a 0x3c103816d09a2 0x223c02a8013003a) (w 0x90456e806d036e 0x2d4001810b117a 0x1f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46),(1,118210453291041),(2,136903090692231),(3,98967590600839),(5,824246153520488512),(6,98967590600843),(7,118210453471265),(8,98967590600851),(10,9664471073),(11,164713282907300581937537245383196120678425),(12,100616455315603),(13,12618117929805699014681),(15,716156462586454049),(16,12214255649),(17,127008090284239),(20,936862535705043083),(21,118761685377159),(24,453134114898949621847144275996),(26,235),(27,517287690242628605853346771535619414253600),(34,1581239),(35,309514329630138465305336471574),(36,586846450401634978491085758600),(37,6509830169),(38,703177750375228977241928114187),(39,16174932169),(41,116561924391106),(43,107215269904417),(45,977399330331181209),(47,13023964301730452537376),(48,65894390201300223350005895),(49,623997044324473749823011897524),(50,187),(53,9187518998432672481474),(54,968380033428308121),(55,66497856833785376934101131),(60,65289927174381174294454407),(62,136355146301487),(63,1121515617918664857),(65,1135012671697158205),(67,1085484072456282306),(73,113812540997776),(76,1053962166686457949),(77,87421711687819),(79,869298093786603665),(81,219),(90,1245217),(92,105563586494497),(93,1085473624679514269),(95,7932820615057198162016),(99,954878033860771985),(101,1053959970750283865),(102,7084207329024163233825),(103,206),(104,98967590600871),(107,15704997946),(109,720663362091008139),(112,8523413693781327339702),(115,83569393803297),(118,11419330889195640156312102913899290736802249515025),(119,8892375600152152965314),(122,9187564043223227007144),(126,7379494858986439647366),(132,623996741834705860345375555640),(136,623997044324496290913711562934),(139,69823841881953629843873951),(140,9187564043225576104130),(142,76171219020332286338302129),(143,9187564044875917172917),(144,9187582049927437025432),(145,1878069771875745884),(146,307044494512783751117506412596),(151,12986944724889504055321),(154,968361341596360737),(155,164713282907300591004480892491815419330582),(156,932333094467510411),(158,74960558977053760920043654),(162,614090803557945502307043065990),(166,87421241901089),(168,869287647553724561),(170,7896044216647773003834),(171,9298023791699646570557),(172,114859537981668596111482906),(181,7160307157074907765876198968918033),(185,16712114389),(188,139104932790456),(193,9187564032778806075537),(207,1040450275608486038),(213,7084261373319203307553),(220,105563720712225),(221,105563720744993),(229,240),(231,105563586428961),(243,932351236409311377),(251,14295916691),(252,873790146729820294),(255,124804368777350),(257,12282388627),(263,1121528813870317781),(264,968380033428299918),(265,101167351980179),(274,9187564044875044675765),(279,9298244509318174482601),(280,12765583798203610259485),(283,128653464035358),(290,7637816825065451446305),(294,8633945489401927565418),(298,1121528813870252205),(301,8633787881006215995425),(302,968380033428332691),(305,96),(326,13960241230),(333,8782530964525094636379143506575400),(338,9298244509318241714379),(339,7932964730244871307328),(340,12987070831177367224352),(342,136904768463029),(352,126454440779806),(357,136904701403248),(362,105563317993505),(369,7637776293219164954769),(370,8671005660219421368459),(380,1121523315305160857),(383,55616380669045303061651592),(387,136905372786883),(398,927847086958428193),(403,76473708544979550105477272),(413,824246153520562329),(419,230),(424,13960339651),(426,569517102945257196904988704902),(442,8043618185727237677083),(447,1040450275608019079),(449,596757829619378413292070903953),(463,932333094467477639),(464,76171514199766513923932342),(468,65289669010057027776749704),(471,12175328513094859710474),(479,1917134),(486,113813212414094),(489,4612095881731566207007),(495,927847086018904097),(497,1053921484755968033),(499,1053947876525031457),(506,107),(517,1053947876122378273),(518,70728027219216661935603818),(519,1121515067424448672),(520,9187564044875917385926),(522,927847086824210465),(524,8634058129426230091926),(525,1085497266461343889),(537,8523382168583667310797),(555,869298093987979421),(584,1121523314298642585),(597,7637816838259187646497),(609,869298093518168209),(616,87421711753363),(624,79),(625,139104932995265),(626,871585958027008451779867836448),(633,596745435509996935711961497740),(649,128655745876015),(659,13429734148749316948012),(683,87421443252359),(701,75263491412736369298186390),(745,3547451),(757,3547421),(758,3383583),(762,3547423),(769,1121530463137489065),(770,15705161775),(771,3383607),(774,3547447),(775,3383611),(778,13872496542762679066649),(784,3547457),(785,3318091),(792,309514329630174494103362068497),(795,9298244509318241558704),(802,3383643),(811,3514721),(819,1053922586415644778),(832,3416445),(835,3383639),(865,106115020226720),(896,824246703410585742),(912,932333094467453073),(915,837749804301860922),(916,864771402066083904),(923,80273610948704),(936,309514329630174497402702397472),(940,1753174),(941,14020088505352482938909),(946,1966314),(949,12214550582),(991,5050916748228279694518374927663136),(1005,1121528812259319953),(1062,932347937941610635),(1068,3449209),(1079,86441553801713007995387935),(1082,105563720646689),(1094,37782916796570231252451357),(1095,968361891486441614),(1100,1085495067438227601),(1107,94905289007702009469853725),(1113,842261101920067731),(1116,7084265876919165763648),(1132,1085473625686122641),(1138,15704260655),(1139,1917024),(1144,11806208971939372072977),(1153,9150639008432972570679),(1162,932353985255563403),(1164,932345738918355079),(1190,1121528813870252208),(1192,29319698144468883111936022),(1199,1040449725517127830),(1231,1121530461929537689),(1238,1058460275534569670),(1245,1044962121573064870),(1248,972895731106177177),(1258,1121528813870399654),(1269,9298244509318174679241),(1271,1441253589946695712),(1280,986376289995923603),(1283,1121502421899804825),(1291,5050916748228279694518374927654944),(1292,1121528813870317752),(1296,932332544577454225),(1301,1117012018761105560),(1326,15771877406),(1340,824246703410618515),(1354,8633913996085943459883),(1370,1053941280395296874),(1373,15705358383),(1374,1917158),(1390,253),(1400,1121530463808970936),(1414,9298212975316300472413),(1418,5801348568476083368658189708288032),(1427,1085473625417654417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x51c245801f01f9 0x1b0c1a082b30296 0xc08581b7111e 0x3c05a82ed041a) (w 0x2442a583de8007 0x6cc00180890002 0xea2007c11b036e 0x1cc029800706ee)) (q (w 0x2c2003c00900ea 0x21d40db80390056 0xc0dc800f0006 0xc0dc4013801e) (w 0x394003401d801e 0xe403c814f0292 0x4c00e810f10ea 0x6ec0078003036e))) (q (q (w 0xc72003c00f0006 0x2c4045801389c2 0x16c03a81b70072 0xc43a81bb0012) (w 0xc0dc800f000e 0xc43a4007801e 0xe40dc401d801e 0x760078003003a)) (q (w 0x52407280c7019d 0x6e400e81b7021e 0xc00788750376 0x4a00ec0070012) (w 0x1c43a8487018e 0x3c0dc8009003a 0x152c20a40078006 0xc0e78001011a)))) (q (q (q (w 0x2e408581b70366 0x39c15340098006 0x3e04d80030216 0x33c007808d0299) (w 0x240db80bf0012 0x1c09a80cc801f 0x42c0db80db0006 0x24007800305aa)) (q (w 0xd41fa83e6800f 0x1032001c003000e 0x199a003c1af0202 0x155c003816102be) (w 0x102c1f181d30dea 0x1e0db87ab07ce 0xc8419281511569 0x1d92004c007036e))) (q (q (w 0x240db833d04f6 0x27c55a400f800e 0x24261800f05da 0x12c3694009800e) (w 0x1d92004c0150012 0x6c40d9805109e6 0x1c12d81b7010a 0x73436981d10d4e)) (q (w 0xefa007c0090dea 0x3c333810103ce 0x1a9c0e686d30aae 0x1bd412d800703a2) (w 0x4ec02440078012 0x2c9c204841b03ce 0x43b2860504f6 0x155c268840c8013))))) (q (q (q (q (w 0x11743f840098012 0x6cc108836b01e2 0xe7c333808f122a 0x193c34380010c0a) (w 0x1c05188010552 0x188c332400f83ca 0x1341e283af0a4e 0xc543ad823102b2)) (q (w 0x13440d786f502a6 0x1a9c00380010a96 0x280440081010012 0x174c322868103ca) (w 0x196c32786510bd6 0x28044008b0d0552 0x794003854d001e 0x263b28add106e))) (q (q (w 0x168420782b51569 0x354333400f8682 0x2704036837f00aa 0x4e0f2888f0216) (w 0x281c1a08251001d 0x1fc423c883505ee 0x2af423981e50026 0xe7c1df40098012)) (q (w 0x21341df400f83ca 0x1e5400788b30cce 0x2002004c1e50012 0x18c441b400f8146) (w 0x11cc3538add0002 0x2438b80230706 0x1d941df8abd1002 0x4e03287950146)))) (q (q (q (w 0x17b432780990995 0x1c032879510de 0x1143be80130fe2 0x5640080090e2e) (w 0x11c2f7854f0245 0x1e5200ec0ff10de 0x20c441b801d00ca 0x26450c81790ae2)) (q (w 0x11e441a82f70b42 0x1df4003801508e6 0x1fc40048717008a 0x28c55e88010026) (w 0xfcc21980988013 0x17b432784cb099e 0x45c38b80f7034a 0x12141e680e100f6))) (q (q (w 0x8c1bc806b08e6 0x1143be80070f8e 0x455d80090da6 0x115c2fa8b148027) (w 0x1bd432d836b0822 0xfcc446812f12a2 0x148c032894d0f2a 0x93408e88990c6e)) (q (w 0xe8408f85010222 0x1d9455d853f09c6 0x32c2c78001000e 0x1b4c00987f101f6) (w 0x1814022877d0012 0x8bc55a40138002 0xc9c3b28abb0176 0x24009800103c2)))))) (q (q (q (q (q (w 0x5c0ae8136802b 0x1cfc00a871701ee 0x1df416b80071036 0x4c41a8483008a) (w 0x3c37a80090da6 0x13ec4dd87f0802b 0x20dc353810901da 0x152c10c8add11b2)) (q (w 0x152455d853f0c0a 0x1c30382bf0eca 0x4c41a82d70002 0x1143be80090da6) (w 0x200437a80150642 0xe4409240178146 0xaa426586150b2a 0x177c3278671025a))) (q (q (w 0x206c0518801002e 0x1143be82d7000e 0x1b4c00988350906 0x5600a82990012) (w 0x59433380610c09 0x7840d7816102c6 0x3dc3f8871704ba 0x1bd400a80f101f6)) (q (w 0x1b4c02280010efa 0x106451540158012 0x2aec302819f12be 0x1fc407880130002) (w 0x1df400486d301f6 0x27ac24d4017808a 0x67c4af85a9087e 0x43b28abb0c0a)))) (q (q (q (w 0x1fc40788013002e 0x1b4c022877d01f6 0x12d400740178012 0xdac00d4015802a) (w 0x13ec4dd84f70fe2 0x216415f85950432 0x193c329860d0d0e 0x132c55d86050cb6)) (q (w 0x120c16b8001002a 0x1b4c0098835002e 0x1c022877d0012 0x4e02f82a88013) (w 0x563d583d3106d 0x5e1a884090125 0x5200dc03501ad 0x2b7401a801b07ea))) (q (q (w 0xd41fa88008037 0x724131401b8036 0xd4289401b8036 0x1d6200dc0010036) (w 0x7623984790046 0x267a00dc0a30035 0xc1c08c401f82e6 0xfd400388e68047)) (q (w 0xfd4004880e800f 0x142c0294009806a 0x9e01a8006804b 0x195c30c867f006d) (w 0x168a015c6130c1e 0x9603f801f004a 0x3d2016c4b3142d 0x1fc50c82f905e2))))) (q (q (q (q (w 0x4c007402f860e 0x20dc41a8903003a 0x181447287ab0f2a 0x2b7401a80010a8a) (w 0x9e01383470012 0x21c272848f041d 0xce2a682cb07e6 0xde0ff81f913a9)) (q (w 0x1e5441b802d001d 0x151447280070f56 0x2b7401a80090002 0x1e1a381cb004e) (w 0x2007c02d0ed5 0x15243bd40278582 0x1cdc08982448073 0x297201dc1b71232))) (q (q (w 0x411b80090036 0xa6a00dc0090036 0x196c133826904be 0x132c18787510026) (w 0x1e544008b0d106e 0x7428980071036 0x2b742a280090002 0x28c1a380350002)) (q (w 0xd400088e500fa 0x2c38080b88027 0x2e0db84ab011a 0x6dc0e782e30171) (w 0x4f4204828c803b 0x29e409c80cd028a 0x6dc48c83e1003a 0xd1c00d80130042)))) (q (q (q (w 0xc0a009c0070012 0x1dd41ba84b30056 0x2b743c180a3061e 0x843b680090ede) (w 0xd40008a950026 0x1c3818777000e 0x31c4d680528037 0x37c2bd804106aa)) (q (w 0xb940d5810305fe 0x6ec00181b7000a 0x6e4175887500ae 0x151400a88008007) (w 0x28c0048add01ae 0xfb200ac001006a 0x54013402b854a 0x1c3c016871e804f))) (q (q (w 0x1c4401380a315ba 0x2400a87050e0e 0x6aa00ac1cb0026 0x89401481830022) (w 0xc0518025003e 0x6e41758017000a 0xe43a87db0812 0xadc03a82ad0339)) (q (w 0x2bc4077802f01ea 0x140412a84911432 0xbac20487db0006 0x240dc81bb10ea) (w 0x4c0e580170036 0xe2001c015036e 0x1ddc56e8783001e 0x1c004876f0eda))))))) (q (q (q (q (w 0x3e00981cb0002 0x229c373816100dd 0x180c22385d3001a 0x5cc107844b0cb6) (w 0x1ec418380870066 0x22e401580a30f46 0xf843c287ab0e52 0x18c28080050002)) (q (w 0x28c1128add0012 0x1d6400780350006 0x4c0e583470046 0x28640908af0801b) (w 0x196c31088f105a2 0xcec34a81550996 0x1efc04181571442 0x1e743c687270966))) (q (q (w 0x2b7400280010012 0xc007804f0146 0x4c0e583470046 0xc1c01b4011801a) (w 0xcc0b586ae802b 0x5e1838409010e 0xc3c578862113dd 0xcc00b81730cb6)) (q (w 0x54047802b010e 0x14000800d0022 0xc0518add006a 0x1d641838501001e) (w 0x4c0e583470046 0x1e8c45386e6800b 0xccc3c287ab0f62 0x18842e9815f0106)))) (q (q (w 0x83c225865b01b2 0x954043803303ee 0x80c16882e901a2 0x1408982130032) (w 0xd1c18380230eb2 0x2456e80a3044a 0x3c00181cb0002 0xd447280350026)) (q (w 0xc451040018002 0x4e4066803b0e42 0x74005817d14f2 0x401081b71232) (w 0x33c00380090006 0xca 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h87 h112 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4128,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z891 18),Z2040,Z3559⟩,⟨Z310,Z1235,Z2241,Z3874⟩,⟨Z539,(R (R Z1470 u31 31) u61 61),Z2678,(R Z3963 u87 87)⟩,⟨Z690,Z1794,Z3003,(R Z4047 u57 57)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4147 u57 57),(R u65 Z116 65),(R u65 Z116 65)⟩,Z963,Z2096,Z3619⟩,⟨Z385,(R u18 Z1303 18),(R (R Z2299 u47 47) u61 61),(R Z3909 u112 112)⟩,⟨Z559,Z1538,(R Z2749 u119 119),(R Z3981 u87 87)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1838 98),(R (R Z3120 u123 123) u128 128),Z4067⟩⟩,⟨⟨⟨Z185,Z4167,Z185,Z185⟩,Z1059,(R u98 Z2148 98),Z3719⟩,⟨(R u1 Z414 1),Z1369,(R Z2376 u112 112),Z3926⟩,⟨Z605,(R (R Z1655 u95 95) u128 128),(R u63 (R u55 Z2817 55) 63),Z4008⟩,⟨Z783,Z1903,(R (R Z3201 u61 61) u64 64),Z4090⟩⟩,⟨⟨Z249,(R u55 Z1139 55),Z2198,Z3799⟩,⟨Z491,Z1424,(R u98 (R u82 Z2583 82) 98),(R Z3943 u87 87)⟩,⟨Z646,(R u98 Z1736 98),(R u125 Z2943 125),(R Z4028 u87 87)⟩,⟨Z806,Z1958,Z3434,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4132,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z903 82),Z2047,Z3575⟩,⟨Z331,Z1264,Z2257,Z3895⟩,⟨Z544,(R Z1494 u95 95),Z2682,Z3968⟩,⟨Z702,(R u34 Z1802 34),Z3013,Z4053⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4153,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),Z2106,Z3639⟩,⟨Z395,(R u82 Z1322 82),(R u125 Z2319 125),Z3914⟩,⟨Z565,Z1542,Z2781,Z3988⟩,⟨Z755,Z1850,(R u127 (R u125 Z3153 125) 127),Z4073⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1094 18),(R u98 Z2157 98),Z3737⟩,⟨(R u65 Z437 65),(R (R Z1389 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3930⟩,⟨Z613,(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2824 55) 63),Z4014⟩,⟨Z787,(R u34 Z1918 34),Z3323,Z4096⟩⟩,⟨⟨Z275,Z1187,(R (R Z2217 u111 111) u123 123),Z3830⟩,⟨Z504,Z1429,Z2604,Z3948⟩,⟨Z653,(R u98 (R Z1745 u66 66) 98),(R u125 Z2955 125),(R Z4032 u87 87)⟩,⟨Z814,Z1997,Z3456,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4137 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z910 82),(R Z2063 u112 112),Z3591⟩,⟨Z344,Z1282,Z2269,(R Z3900 u87 87)⟩,⟨Z548,Z1507,Z2697,(R Z3972 u112 112)⟩,⟨Z714,(R u34 Z1815 34),(R (R Z3092 u59 59) u64 64),Z4058⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),(R u34 Z2122 34),Z3661⟩,⟨Z401,(R u82 Z1329 82),Z2331,Z3918⟩,⟨Z593,Z1606,Z2794,Z3995⟩,⟨(R (R Z774 u95 95) u111 111),Z1880,(R u127 (R u125 Z3163 125) 127),Z4078⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1113 82),(R u98 Z2163 98),Z3759⟩,⟨(R u65 Z447 65),Z1394,Z2525,Z3934⟩,⟨Z617,(R u98 (R u65 Z1692 65) 98),Z2897,(R Z4019 u87 87)⟩,⟨Z792,(R u98 Z1937 98),Z3337,Z4102⟩⟩,⟨⟨Z282,Z1223,(R (R Z2222 u111 111) u123 123),Z3858⟩,⟨Z512,Z1436,Z2636,(R Z3952 u112 112)⟩,⟨Z658,Z1777,Z2965,Z4037⟩,⟨(R Z825 u112 112),(R (R Z2010 u111 111) u119 119),Z3463,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4142,(R u1 Z92 1),(R u1 Z92 1)⟩,Z917,(R Z2088 u57 57),Z3614⟩,⟨Z353,Z1288,(R Z2274 u112 112),Z3905⟩,⟨Z555,Z1516,(R u55 Z2716 55),Z3977⟩,⟨Z721,(R u98 Z1828 98),Z3111,(R Z4062 u57 57)⟩⟩,⟨⟨⟨Z172,(R Z4162 u57 57),Z172,Z172⟩,(R u82 Z1011 82),(R u34 Z2134 34),Z3697⟩,⟨Z405,Z1337,Z2345,(R Z3922 u87 87)⟩,⟨Z598,Z1644,(R u63 (R u55 Z2808 55) 63),Z4003⟩,⟨Z779,Z1893,(R u125 Z3175 125),Z4082⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1120 82),(R Z2192 u47 47),Z3763⟩,⟨Z455,Z1411,(R u34 (R u18 Z2557 18) 34),Z3938⟩,⟨Z628,(R u98 Z1730 98),(R (R Z2907 u119 119) u128 128),(R Z4023 u87 87)⟩,⟨Z796,(R u98 Z1948 98),Z3412,Z4106⟩⟩,⟨⟨(R Z298 u66 66),Z1227,Z2229,Z3863⟩,⟨Z519,Z1440,(R (R Z2646 u119 119) u123 123),(R Z3958 u57 57)⟩,⟨Z669,Z1789,(R Z2990 u57 57),Z4043⟩,⟨(R u82 (R u65 Z859 65) 82),Z2026,Z3489,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4129,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R Z900 u2 2) 18),Z2041,Z3560⟩,⟨Z320,(R Z1259 u57 57),Z2242,Z3875⟩,⟨Z541,(R (R Z1471 u31 31) u61 61),Z2679,Z3964⟩,⟨Z694,Z1795,Z3004,Z4049⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4148 u57 57),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z964 u87 87),Z2100,Z3620⟩,⟨Z387,(R u18 Z1306 18),(R (R Z2300 u47 47) u61 61),Z3911⟩,⟨Z560,Z1539,Z2753,(R Z3982 u87 87)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1839 98),(R (R Z3122 u123 123) u128 128),Z4069⟩⟩,⟨⟨(R Z190 u66 66),(R Z1071 u87 87),(R u98 Z2151 98),Z3724⟩,⟨(R u1 Z421 1),Z1370,(R Z2378 u112 112),Z3927⟩,⟨Z607,(R (R Z1656 u95 95) u128 128),(R u63 (R u55 Z2820 55) 63),Z4010⟩,⟨Z784,(R u34 Z1906 34),(R u125 Z3210 125),Z4092⟩⟩,⟨⟨Z261,(R u55 Z1145 55),Z2200,Z3813⟩,⟨Z497,Z1425,(R u98 (R u82 Z2586 82) 98),Z3944⟩,⟨Z647,(R u98 Z1737 98),(R u125 Z2944 125),(R Z4029 u87 87)⟩,⟨Z808,Z1985,Z3437,(R Z4111 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4134 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z906 82),Z2053,Z3578⟩,⟨Z333,Z1265,Z2258,Z3896⟩,⟨Z545,Z1500,Z2690,Z3969⟩,⟨Z703,(R u34 Z1810 34),Z3016,Z4054⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z998 82),Z2112,Z3641⟩,⟨Z398,(R u82 Z1323 82),(R Z2324 u111 111),(R Z3915 u57 57)⟩,⟨Z588,Z1546,Z2782,Z3992⟩,⟨(R Z771 u95 95),Z1852,(R u127 (R u125 Z3154 125) 127),Z4074⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1095 18),(R u98 Z2158 98),Z3739⟩,⟨(R u65 Z440 65),(R (R Z1390 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),(R Z3931 u112 112)⟩,⟨Z614,(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2826 55) 63),Z4016⟩,⟨Z789,(R u34 Z1924 34),Z3325,(R Z4097 u57 57)⟩⟩,⟨⟨Z276,Z1190,(R Z2218 u111 111),Z3848⟩,⟨(R Z506 u66 66),Z1430,Z2623,Z3949⟩,⟨Z654,Z1746,(R u125 Z2956 125),(R Z4033 u87 87)⟩,⟨Z815,(R (R Z2005 u111 111) u119 119),Z3458,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4138 u57 57) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z912 82),Z2064,Z3595⟩,⟨(R Z347 u87 87),Z1285,(R Z2270 u112 112),Z3901⟩,⟨Z550,Z1509,Z2699,Z3974⟩,⟨Z718,Z1824,(R (R Z3094 u59 59) u64 64),Z4059⟩⟩,⟨⟨⟨Z148,(R Z4159 u57 57),Z148,Z148⟩,(R u82 Z1008 82),(R u34 Z2125 34),Z3668⟩,⟨Z402,(R u82 Z1331 82),Z2332,Z3919⟩,⟨Z594,(R (R Z1629 u31 31) u64 64),Z2795,Z3996⟩,⟨(R (R Z775 u95 95) u111 111),Z1881,(R u127 (R u125 Z3164 125) 127),Z4079⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1114 82),Z2166,Z3760⟩,⟨(R u65 Z449 65),Z1400,Z2537,Z3935⟩,⟨Z618,(R u98 (R u65 Z1694 65) 98),Z2901,(R Z4020 u87 87)⟩,⟨Z793,(R u98 Z1938 98),Z3339,Z4103⟩⟩,⟨⟨Z287,Z1224,Z2223,Z3859⟩,⟨Z513,Z1437,(R (R Z2641 u119 119) u123 123),Z3954⟩,⟨Z659,Z1778,Z2977,Z4038⟩,⟨(R Z828 u112 112),Z2011,Z3465,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4143,(R u1 Z99 1),(R u1 Z99 1)⟩,Z934,Z2091,Z3615⟩,⟨Z378,(R u18 Z1290 18),(R Z2275 u112 112),Z3906⟩,⟨Z556,Z1527,(R u125 Z2731 125),(R Z3978 u57 57)⟩,⟨Z722,(R u98 Z1829 98),Z3117,Z4063⟩⟩,⟨⟨⟨Z175,Z4163,Z175,Z175⟩,(R u82 Z1012 82),(R u34 Z2135 34),Z3704⟩,⟨Z406,Z1341,Z2365,Z3923⟩,⟨Z599,Z1649,(R u63 (R u55 Z2811 55) 63),Z4004⟩,⟨Z780,Z1894,(R (R Z3198 u61 61) u64 64),Z4084⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1121 82),(R (R Z2193 u47 47) u59 59),Z3764⟩,⟨Z459,Z1413,(R u34 (R u18 Z2560 18) 34),Z3939⟩,⟨Z633,(R u98 Z1731 98),(R (R Z2909 u119 119) u128 128),(R Z4024 u87 87)⟩,⟨Z797,(R u98 Z1949 98),Z3417,Z4107⟩⟩,⟨⟨Z300,Z1228,Z2230,Z3866⟩,⟨Z522,Z1444,Z2647,Z3959⟩,⟨Z670,Z1790,Z2992,Z4044⟩,⟨(R u82 (R u65 Z862 65) 82),Z2029,Z3491,(R Z4124 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4130 u57 57),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z901 82),Z2043,Z3561⟩,⟨Z328,(R Z1260 u57 57),Z2252,Z3876⟩,⟨Z542,(R (R Z1473 u31 31) u61 61),Z2680,Z3965⟩,⟨Z695,Z1796,Z3007,Z4050⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4150,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z966 u87 87),Z2102,Z3632⟩,⟨Z389,(R u82 Z1316 82),(R (R Z2302 u47 47) u61 61),Z3912⟩,⟨Z562,Z1540,Z2755,Z3984⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1840 98),(R u127 (R u125 Z3151 125) 127),(R Z4070 u112 112)⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1082 18),(R u98 Z2152 98),Z3733⟩,⟨(R u1 Z423 1),Z1375,(R Z2379 u112 112),Z3928⟩,⟨Z610,(R (R Z1657 u95 95) u128 128),(R u63 (R u55 Z2821 55) 63),(R Z4011 u57 57)⟩,⟨Z785,(R u34 Z1911 34),Z3317,Z4093⟩⟩,⟨⟨Z262,Z1182,Z2205,Z3816⟩,⟨Z498,Z1426,(R u98 (R u82 Z2587 82) 98),Z3945⟩,⟨Z648,(R u98 Z1739 98),(R u125 Z2945 125),(R Z4030 u87 87)⟩,⟨Z809,Z1988,Z3439,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4135 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z907 82),Z2056,Z3579⟩,⟨Z335,Z1274,Z2259,Z3897⟩,⟨Z546,Z1503,Z2691,Z3970⟩,⟨Z705,(R u34 Z1811 34),Z3017,Z4055⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4155 u57 57),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z999 82),Z2115,Z3642⟩,⟨Z399,(R u82 Z1325 82),Z2329,Z3916⟩,⟨Z590,Z1548,Z2783,Z3993⟩,⟨(R Z772 u111 111),Z1866,(R u127 (R u125 Z3161 125) 127),Z4075⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1103 82),(R u98 Z2160 98),Z3756⟩,⟨(R u65 Z443 65),(R (R Z1392 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3932⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),Z2859,(R Z4017 u87 87)⟩,⟨Z790,(R u98 Z1932 98),Z3327,(R Z4098 u57 57)⟩⟩,⟨⟨Z277,Z1191,(R (R Z2219 u111 111) u123 123),Z3849⟩,⟨(R Z509 u66 66),Z1432,Z2624,Z3950⟩,⟨Z656,Z1755,(R u125 Z2957 125),Z4034⟩,⟨Z817,(R (R Z2008 u111 111) u119 119),Z3460,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4139 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z914 82),Z2065,Z3596⟩,⟨(R Z349 u87 87),Z1286,(R Z2271 u112 112),Z3902⟩,⟨Z551,Z1510,(R u55 Z2703 55),Z3975⟩,⟨Z719,(R u98 Z1826 98),(R (R Z3096 u59 59) u64 64),Z4060⟩⟩,⟨⟨⟨Z158,Z4160,Z158,Z158⟩,(R u82 Z1009 82),(R u34 Z2126 34),Z3670⟩,⟨Z403,(R u82 Z1332 82),Z2333,Z3920⟩,⟨Z595,(R (R Z1630 u31 31) u64 64),Z2801,Z3998⟩,⟨(R (R Z776 u95 95) u111 111),Z1882,(R u127 (R u125 Z3165 125) 127),Z4080⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1115 82),Z2170,Z3761⟩,⟨(R u65 Z450 65),Z1401,Z2538,Z3936⟩,⟨Z621,(R u98 (R u65 Z1695 65) 98),Z2904,(R Z4021 u87 87)⟩,⟨Z794,(R u98 Z1942 98),Z3375,Z4104⟩⟩,⟨⟨Z288,Z1225,Z2224,Z3860⟩,⟨Z517,Z1438,(R (R Z2642 u119 119) u123 123),Z3956⟩,⟨Z667,Z1780,Z2978,Z4040⟩,⟨(R Z829 u112 112),Z2019,Z3467,(R Z4121 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4144,(R u1 Z100 1),(R u1 Z100 1)⟩,Z951,Z2093,Z3616⟩,⟨Z380,(R u18 Z1296 18),Z2276,Z3907⟩,⟨Z557,Z1528,(R u125 Z2734 125),Z3979⟩,⟨Z723,(R u98 Z1836 98),(R (R Z3118 u123 123) u128 128),Z4064⟩⟩,⟨⟨⟨Z176,(R Z4165 u57 57),Z176,Z176⟩,Z1023,(R u34 Z2137 34),Z3716⟩,⟨(R u1 Z408 1),(R (R Z1364 u31 31) u59 59),Z2374,Z3924⟩,⟨Z600,(R Z1653 u95 95),(R u63 (R u55 Z2814 55) 63),Z4006⟩,⟨Z781,Z1900,(R (R Z3199 u61 61) u64 64),(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),Z1126,(R (R Z2195 u47 47) u59 59),Z3793⟩,⟨(R Z484 u2 2),Z1414,(R u34 (R u18 Z2561 18) 34),Z3940⟩,⟨Z634,(R u98 Z1732 98),(R (R Z2910 u119 119) u128 128),(R (R Z4025 u87 87) u112 112)⟩,⟨Z804,(R u98 Z1950 98),Z3420,Z4108⟩⟩,⟨⟨Z302,(R Z1229 u87 87),Z2233,Z3868⟩,⟨Z530,Z1446,Z2667,Z3960⟩,⟨Z671,Z1791,Z2994,Z4045⟩,⟨(R u82 (R u65 Z864 65) 82),Z2031,Z3493,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4131,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z902 82),Z2044,Z3572⟩,⟨Z330,Z1262,Z2253,Z3881⟩,⟨Z543,(R u125 Z1480 125),Z2681,Z3966⟩,⟨Z700,(R u34 Z1800 34),Z3012,Z4052⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4152,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z983 18),Z2103,Z3635⟩,⟨Z391,(R u82 Z1319 82),(R u125 Z2308 125),Z3913⟩,⟨Z564,Z1541,Z2776,Z3986⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1841 98),(R u127 (R u125 Z3152 125) 127),Z4072⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1083 18),(R u98 Z2154 98),Z3735⟩,⟨(R u1 Z426 1),Z1381,Z2446,Z3929⟩,⟨Z612,Z1659,(R u63 (R u55 Z2823 55) 63),(R Z4012 u57 57)⟩,⟨Z786,(R u34 Z1916 34),Z3321,Z4094⟩⟩,⟨⟨(R Z270 u2 2),Z1184,Z2211,Z3823⟩,⟨Z501,Z1427,Z2594,Z3946⟩,⟨Z651,(R u98 Z1742 98),Z2948,(R (R Z4031 u57 57) u87 87)⟩,⟨Z811,Z1991,Z3452,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4136 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z909 82),(R Z2059 u112 112),Z3589⟩,⟨Z341,Z1277,Z2265,Z3899⟩,⟨Z547,Z1504,Z2696,Z3971⟩,⟨Z711,(R u34 Z1812 34),Z3071,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4157,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),Z2116,Z3656⟩,⟨Z400,(R u82 Z1328 82),Z2330,Z3917⟩,⟨Z591,Z1551,Z2793,Z3994⟩,⟨(R (R Z773 u95 95) u111 111),Z1875,(R u127 (R u125 Z3162 125) 127),(R Z4076 u57 57)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1109 82),(R u98 Z2161 98),Z3758⟩,⟨(R u65 Z446 65),(R (R Z1393 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3933⟩,⟨Z616,(R u98 (R u65 Z1689 65) 98),(R u55 Z2862 55),(R Z4018 u87 87)⟩,⟨Z791,(R u98 Z1936 98),Z3333,Z4100⟩⟩,⟨⟨Z281,Z1222,(R (R Z2221 u111 111) u123 123),Z3854⟩,⟨(R Z510 u66 66),Z1433,Z2630,Z3951⟩,⟨Z657,Z1769,(R Z2962 u123 123),Z4035⟩,⟨Z820,(R (R Z2009 u111 111) u119 119),Z3462,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4140 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R Z916 u66 66) 82),Z2077,Z3613⟩,⟨(R Z352 u87 87),Z1287,(R Z2272 u112 112),Z3903⟩,⟨Z554,Z1513,(R u55 Z2704 55),Z3976⟩,⟨Z720,(R u98 Z1827 98),(R Z3097 u64 64),Z4061⟩⟩,⟨⟨⟨Z159,Z4161,Z159,Z159⟩,(R u82 Z1010 82),(R u34 Z2131 34),Z3691⟩,⟨Z404,(R u82 Z1334 82),Z2339,Z3921⟩,⟨Z597,(R (R Z1631 u31 31) u64 64),Z2804,(R Z4000 u112 112)⟩,⟨Z777,Z1892,(R u127 (R u125 Z3166 125) 127),Z4081⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1119 82),(R (R Z2191 u47 47) u59 59),Z3762⟩,⟨(R u65 Z452 65),Z1404,Z2539,(R Z3937 u57 57)⟩,⟨Z622,(R u34 (R Z1729 u2 2) 34),(R (R Z2906 u119 119) u128 128),(R Z4022 u87 87)⟩,⟨Z795,(R u98 Z1943 98),Z3399,(R Z4105 u112 112)⟩⟩,⟨⟨Z293,Z1226,Z2228,Z3861⟩,⟨Z518,Z1439,(R (R Z2645 u119 119) u123 123),Z3957⟩,⟨Z668,Z1781,(R Z2989 u57 57),(R Z4041 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2020,Z3488,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4146,(R u65 Z115 65),(R u65 Z115 65)⟩,Z952,Z2094,Z3618⟩,⟨Z382,(R u18 Z1297 18),(R (R Z2297 u47 47) u61 61),Z3908⟩,⟨Z558,Z1529,(R u125 Z2743 125),Z3980⟩,⟨Z735,(R u98 Z1837 98),(R (R Z3119 u123 123) u128 128),Z4066⟩⟩,⟨⟨⟨Z184,(R Z4166 u57 57),Z184,Z184⟩,Z1038,(R u98 Z2145 98),Z3718⟩,⟨(R u1 Z411 1),(R (R Z1366 u31 31) u59 59),Z2375,Z3925⟩,⟨Z601,(R (R Z1654 u95 95) u128 128),(R u63 (R u55 Z2815 55) 63),Z4007⟩,⟨Z782,Z1901,(R (R Z3200 u61 61) u64 64),Z4089⟩⟩,⟨⟨Z244,(R u55 Z1133 55),(R (R Z2196 u47 47) u59 59),Z3794⟩,⟨Z486,Z1421,(R u98 (R u82 Z2577 82) 98),Z3942⟩,⟨Z645,(R u98 Z1735 98),(R Z2911 u128 128),(R Z4027 u87 87)⟩,⟨Z805,Z1955,Z3432,Z4109⟩⟩,⟨⟨Z308,(R Z1231 u87 87),Z2236,Z3873⟩,⟨Z531,(R (R Z1469 u31 31) u61 61),Z2670,Z3962⟩,⟨Z674,Z1792,Z2995,Z4046⟩,⟨(R u82 (R u65 Z866 65) 82),Z2034,Z3553,Z4127⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
