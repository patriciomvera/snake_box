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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 16241524752) (lf 155659) (lf 155659)) (lf 87421510402190) (lf 106115288670369) (lf 66527500754985)) (node (node (lf 95118293082253) (lf 1335363) (lf 95118293082253) (lf 95118293082253)) (lf 8486322021408760414342) (lf 129207314800843) (lf 132506722107568)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 12470386349580669698066) (lf 3227907)) (node (node (lf 7969822190145161576584) (lf 1982565) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719541) (lf 136903761928345) (lf 3342667))) (node (node (node (lf 4764917767) (lf 126454038577176) (lf 4764917767) (lf 4764917767)) (lf 53330676293661) (lf 1646787) (lf 7181262891)) (node (node (lf 10671497359) (lf 1982627) (lf 10671497359) (lf 10671497359)) (lf 12550774955) (lf 15906480331) (lf 136905641320629)) (node (node (lf 47832447000599) (lf 16107724912) (lf 47832447000599) (lf 47832447000599)) (lf 133603213631667) (lf 6241853525) (lf 3522841)) (node (node (lf 120407194837147) (lf 136355548954736) (lf 120407194837147) (lf 120407194837147)) (lf 7084382990303170461848) (lf 53332555817045) (lf 3408225))) (node (node (node (lf 92919001325703) (lf 10469769244) (lf 92919001325703) (lf 92919001325703)) (lf 864779649745649808) (lf 127008023060679) (lf 139104396091627)) (node (node (lf 79724190736521) (lf 128655075131446) (lf 79724190736521) (lf 79724190736521)) (lf 11611234445) (lf 114912858300559) (lf 136905641238713)) (node (node (lf 118208171532435) (lf 138552290541646) (lf 118208171532435) (lf 118208171532435)) (lf 12685090997) (lf 1761367) (lf 3244331)) (node (lf 8043618171440365453450) (lf 35738222026797) (lf 1135028616763637916) (lf 3342709))) (node (node (node (lf 10403029131) (lf 117658348077086) (lf 10403029131) (lf 10403029131)) (lf 1482921) (lf 15638012103) (lf 843855)) (node (node (lf 1204243) (lf 131953878499386) (lf 1204243) (lf 1204243)) (lf 11812520078) (lf 53331750363153) (lf 1794235)) (node (node (lf 101715094462613) (lf 131956025983066) (lf 101715094462613) (lf 101715094462613)) (lf 101167352135830) (lf 53332287348821) (lf 3522875)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 1908965) (lf 85771570872336)))) (node (node (node (node (lf 1335431) (lf 86871619387416) (lf 1335431) (lf 1335431)) (lf 35736342749213) (lf 106115489988768) (lf 132506789404841)) (node (node (lf 918828892453707914) (lf 14362632278) (lf 918828892453707914) (lf 918828892453707914)) (lf 12416524455) (lf 8043708269824413548682) (lf 134706483716307)) (node (node (lf 99516071190675) (lf 14362894422) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607889) (lf 118211795902611) (lf 3326211)) (node (node (lf 50029859676187) (lf 16912449637) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719513) (lf 1794139) (lf 3342675))) (node (node (node (lf 11208302727) (lf 136349643374616) (lf 11208302727) (lf 11208302727)) (lf 53330676293649) (lf 1745097) (lf 15906726091)) (node (node (lf 113810124955787) (lf 16912769148) (lf 113810124955787) (lf 113810124955787)) (lf 15772115115) (lf 14027432077) (lf 139104933028021)) (node (node (lf 47830836371463) (lf 16644595832) (lf 47830836371463) (lf 47830836371463)) (lf 8929061900174174208146) (lf 7852433429) (lf 3522845)) (node (node (lf 120407060603019) (lf 138555109113976) (lf 120407060603019) (lf 120407060603019)) (lf 1531963) (lf 68725718605909) (lf 3539297))) (node (node (node (lf 900812294115631238) (lf 128653330300956) (lf 900812294115631238) (lf 900812294115631238)) (lf 417827) (lf 127007486173319) (lf 139104396091565)) (node (node (lf 114909770817679) (lf 138550679928886) (lf 114909770817679) (lf 114909770817679)) (lf 15906250925) (lf 114363102478478) (lf 136905573990584)) (node (node (lf 118209782210711) (lf 15369683030) (lf 118209782210711) (lf 118209782210711)) (lf 16443220149) (lf 1540279456911376406) (lf 3277107)) (node (lf 85837127663781805736280084) (lf 68723570860061) (lf 1585320401323098144) (lf 3449251))) (node (node (node (lf 11476787339) (lf 126454441230366) (lf 11476787339) (lf 11476787339)) (lf 1876149) (lf 14027399305) (lf 7584194609)) (node (node (lf 3422740499) (lf 12885450816) (lf 3422740499) (lf 3422740499)) (lf 35737416572945) (lf 114912858316945) (lf 1711436585663037532)) (node (node (lf 119307817394327) (lf 1876064) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558581) (lf 66526426882073) (lf 3440961)) (node (lf 1288047087694594070) (lf 9298023808194401697964) (lf 7047274567) (lf 102264245534736)))) (node (node (node (node (lf 1597579) (lf 105563317338136) (lf 1597579) (lf 1597579)) (lf 53328528793625) (lf 614467) (lf 136905372803241)) (node (node (lf 43431850270727) (lf 1335392) (lf 43431850270727) (lf 43431850270727)) (lf 11879653513) (lf 5436448843) (lf 1099011914909499570)) (node (node (lf 117108525703317) (lf 1597536) (lf 117108525703317) (lf 117108525703317)) (lf 11289650596080848748562) (lf 120410953375891) (lf 3547567)) (node (node (lf 32437673615371) (lf 16242229350) (lf 32437673615371) (lf 32437673615371)) (lf 136901614297241) (lf 1558296054712647706) (lf 3490135))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (lf 88521357598865) (lf 1876181) (lf 15772442795)) (node (node (lf 13892706439) (lf 13087719478) (lf 13892706439) (lf 13892706439)) (lf 3288703019) (lf 8707854109071898132620) (lf 9298262528114529304756)) (node (node (lf 118207768879251) (lf 119860592590926) (lf 118207768879251) (lf 118207768879251)) (lf 7852171315) (lf 14295916693) (lf 3490079)) (node (lf 102815008776331) (lf 1414163272302936090) (lf 68725987057741) (lf 3244397))) (node (node (node (lf 2885787659) (lf 138548935098396) (lf 2885787659) (lf 2885787659)) (lf 1859747) (lf 8486466154191170060422) (lf 8855504637150434525356)) (node (node (lf 114910844559497) (lf 113262180548666) (lf 114910844559497) (lf 114910844559497)) (lf 8707709976289488486540) (lf 53331750412365) (lf 2072811)) (node (node (lf 7896026202252887867526) (lf 16242098262) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396146674501828630) (lf 119311441649815) (lf 3408183)) (node (lf 103914386186381) (lf 106115557187765) (lf 133606435250403) (lf 3219847))) (node (node (node (lf 13624500363) (lf 136350046027806) (lf 13624500363) (lf 13624500363)) (lf 11342766215) (lf 8560262142083443769480) (lf 132507057856721)) (node (node (lf 10403094675) (lf 119859653066816) (lf 10403094675) (lf 10403094675)) (lf 16174686381) (lf 132505178579089) (lf 16980549869)) (node (node (lf 101715094446217) (lf 1982560) (lf 101715094446217) (lf 101715094446217)) (lf 66524279136281) (lf 53332287234073) (lf 3547567)) (node (lf 88521357615255) (lf 1441187618913452080) (lf 127008828350631) (lf 113259361976336)))) (node (node (node (node (lf 1006706695) (lf 117657945423896) (lf 1006706695) (lf 1006706695)) (lf 35736342732825) (lf 1728707) (lf 1925227)) (node (node (lf 113809185431691) (lf 15704809578) (lf 113809185431691) (lf 113809185431691)) (lf 1400875) (lf 5436448781) (lf 13724918087123332661300)) (node (node (lf 17044108140563) (lf 15436636262) (lf 17044108140563) (lf 17044108140563)) (lf 133602945179827) (lf 8929206032956583854226) (lf 3178773)) (node (node (lf 85232590957988797898440714) (lf 16242262122) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 106115288604825) (lf 14698569883) (lf 3490139))) (node (node (node (lf 7305658333200028598407) (lf 13087506460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106113677893785) (lf 98531217785703672605851654) (lf 68727060930667)) (node (node (lf 44533509398541) (lf 12214599734) (lf 44533509398541) (lf 44533509398541)) (lf 7315267629) (lf 5436465167) (lf 1693419988130267224)) (node (node (lf 100615582834823) (lf 128656685744206) (lf 100615582834823) (lf 100615582834823)) (lf 12416622771) (lf 16443482325) (lf 3227941)) (node (lf 120409073868939) (lf 12550824107) (lf 139103053717661) (lf 3285391))) (node (node (node (lf 2885902347) (lf 105563719991326) (lf 2885902347) (lf 2885902347)) (lf 1384611) (lf 7047094345) (lf 925799)) (node (node (lf 7674638247921714299016) (lf 12483076154) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11476983951) (lf 62127843434513) (lf 1990875)) (node (node (lf 48932092846101) (lf 14630559834) (lf 48932092846101) (lf 48932092846101)) (lf 101717107859607) (lf 118761685926038) (lf 3277113)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 860261) (lf 3506557))) (node (node (node (lf 9887797121270329483274) (lf 12482723875) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12282290311) (lf 99740291179273090748661770) (lf 132506990739664)) (node (node (lf 12013756563) (lf 128655746220096) (lf 12013756563) (lf 12013756563)) (lf 12953460881) (lf 1080978823360086160) (lf 139104664395965)) (node (node (lf 6789122479188201341064) (lf 15704342629) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023593) (lf 136903762043081) (lf 3293509)) (node (lf 720663361889681550) (lf 11806208974138999439392) (lf 127558852591782) (lf 15369109520))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136349106503696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1318945) (lf 869298094524989600) (lf 108807456308923179341512744)) (node (node (lf 112710479126669) (lf 1597603) (lf 112710479126669) (lf 112710479126669)) (lf 3825606697) (lf 120410416439435) (lf 1085497268139327664)) (node (node (lf 10182981059645284720658) (lf 13825065027) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 132503030833297) (lf 12470404363979179180050) (lf 3260675)) (node (node (lf 7969822190145161560200) (lf 1982693) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974297) (lf 1117012018962530504) (lf 3244369))) (node (node (node (lf 4765048839) (lf 128653061865496) (lf 4765048839) (lf 4765048839)) (lf 35736342700049) (lf 1679555) (lf 13355929156955920744490)) (node (node (lf 113810124972175) (lf 16643981347) (lf 113810124972175) (lf 113810124972175)) (lf 11611234443) (lf 13758980237) (lf 139104664576181)) (node (node (lf 30238650327059) (lf 1982531) (lf 30238650327059) (lf 30238650327059)) (lf 133602945163411) (lf 7852466261) (lf 3244315)) (node (node (lf 102814874558611) (lf 138554572243056) (lf 102814874558611) (lf 102814874558611)) (lf 9150449853405433594024) (lf 53332555817037) (lf 3440993))) (node (node (node (lf 110511187370119) (lf 10469810204) (lf 110511187370119) (lf 110511187370119)) (lf 864779649745617040) (lf 118210990497927) (lf 132507057873101)) (node (node (lf 97316511015053) (lf 131953610063926) (lf 97316511015053) (lf 97316511015053)) (lf 15906218155) (lf 114912858267791) (lf 136905641107641)) (node (node (lf 118209782145171) (lf 119861129461846) (lf 118209782145171) (lf 118209782145171)) (lf 12416622741) (lf 1540279456911474758) (lf 3309867)) (node (lf 8043618172539877081226) (lf 35738222026781) (lf 1135028616360984732) (lf 3252619))) (node (node (node (lf 11476770955) (lf 119857371365406) (lf 11476770955) (lf 11476770955)) (lf 1876137) (lf 13490512009) (lf 1648379043383132238)) (node (node (lf 1812111379) (lf 16241868858) (lf 1812111379) (lf 1812111379)) (lf 11409866894) (lf 62128917192721) (lf 1135040162709586106)) (node (node (lf 119307280507029) (lf 16242131034) (lf 119307280507029) (lf 119307280507029)) (lf 101167352037526) (lf 53332287348809) (lf 3350935)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 1941733) (lf 86871082516496)))) (node (node (node (node (lf 1597575) (lf 10939990040) (lf 1597575) (lf 1597575)) (lf 53328528793629) (lf 106115221553312) (lf 136904835915977)) (node (node (lf 1171471) (lf 14630469667) (lf 1171471) (lf 1171471)) (lf 11342766217) (lf 8634004080183119200394) (lf 16309313747)) (node (node (lf 99516339626131) (lf 14630469699) (lf 99516339626131) (lf 99516339626131)) (lf 8855301943827363070096) (lf 133605361361107) (lf 3350935)) (node (node (lf 50031738724379) (lf 16913309820) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184567) (lf 51133398212635) (lf 3359063))) (node (node (node (lf 13355786375) (lf 138548666662936) (lf 13355786375) (lf 13355786375)) (lf 88521357631641) (lf 1876169) (lf 15906726059)) (node (node (lf 13892706443) (lf 102266795671606) (lf 13892706443) (lf 13892706443)) (lf 15771984011) (lf 15906611405) (lf 136905641074869)) (node (node (lf 47832447049751) (lf 16912449603) (lf 47832447049751) (lf 47832447049751)) (lf 8929061901273685835922) (lf 14564368595) (lf 3359007)) (node (lf 120409073885339) (lf 33539064487963) (lf 68725718605901) (lf 3211625))) (node (node (node (lf 900812294652502150) (lf 131951865233436) (lf 900812294652502150) (lf 900812294652502150)) (lf 1368227) (lf 127008023044231) (lf 132507057627309)) (node (node (lf 114910844559503) (lf 105565599039546) (lf 114910844559503) (lf 114910844559503)) (lf 12684992653) (lf 114363102445710) (lf 1121530463204868280)) (node (node (lf 118209782145159) (lf 126458199326806) (lf 118209782145159) (lf 118209782145159)) (lf 9002857885867424759956) (lf 1540278906820018198) (lf 3309875)) (node (lf 85837127663781805736280076) (lf 68723839311925) (lf 1585320401323032608) (lf 3506553))) (node (node (node (lf 13624270987) (lf 128653464518686) (lf 13624270987) (lf 13624270987)) (lf 1026919682631073954) (lf 15638143177) (lf 7584161873)) (node (node (lf 5570224147) (lf 13087801408) (lf 5570224147) (lf 5570224147)) (lf 62126769446929) (lf 132505178595529) (lf 1711436585663037500)) (node (node (lf 101715094462601) (lf 15435874400) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558569) (lf 66526963769429) (lf 3473729)) (node (lf 1288047087694594062) (lf 9298010295745849426076) (lf 128108608643271) (lf 105562780467216)))) (node (node (node (node (lf 1335443) (lf 10201096216) (lf 1335443) (lf 1335443)) (lf 35736342749201) (lf 680003) (lf 8855486620552901755048)) (node (node (lf 43432789811215) (lf 1335397) (lf 43432789811215) (lf 43432789811215)) (lf 15637815465) (lf 7315497035) (lf 2007157)) (node (node (lf 117110136316053) (lf 1597541) (lf 117110136316053) (lf 117110136316053)) (lf 11289668610479358230546) (lf 133605092909203) (lf 3383707)) (node (node (lf 50029859659787) (lf 136354877866086) (lf 50029859659787) (lf 50029859659787)) (lf 106115288703129) (lf 1558296054712582170) (lf 3539287))) (node (node (node (lf 11208417415) (lf 102265050841116) (lf 11208417415) (lf 11208417415)) (lf 106113677910169) (lf 1026937276964864194) (lf 15772246187)) (node (node (lf 13892837519) (lf 113261912113206) (lf 13892837519) (lf 13892837519)) (lf 3020251149) (lf 1695823) (lf 9298276040562678857908)) (node (node (lf 87421443301511) (lf 13825212494) (lf 87421443301511) (lf 87421443301511)) (lf 3825639445) (lf 14832836821) (lf 3522847)) (node (lf 120407194820747) (lf 1414162721943142426) (lf 68725987057693) (lf 3309933))) (node (node (node (lf 1812062219) (lf 10940039198) (lf 1812062219) (lf 1812062219)) (lf 434217) (lf 5436416071) (lf 9298226494919463764140)) (node (node (lf 114910844690577) (lf 117660227125306) (lf 114910844690577) (lf 114910844690577)) (lf 11879669927) (lf 53331750412361) (lf 2072795)) (node (node (lf 7896026205551422750854) (lf 136353804124246) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146674501730326) (lf 118211661586583) (lf 3424567)) (node (lf 121506572230797) (lf 106115557187757) (lf 8634112179769926238370) (lf 3375485))) (node (node (node (lf 7453250302387237781643) (lf 138549069316126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15503532199) (lf 1663051) (lf 132507057856689)) (node (node (lf 10403111059) (lf 12885688384) (lf 10403111059) (lf 10403111059)) (lf 12953460905) (lf 132505178546321) (lf 16980549821)) (node (node (lf 119307280490633) (lf 16643981408) (lf 119307280490633) (lf 119307280490633)) (lf 35737953542169) (lf 66526963769369) (lf 3178821)) (node (lf 88521357615247) (lf 1441187618913452064) (lf 127558852821190) (lf 117657408552976)))) (node (node (node (node (lf 2617319431) (lf 119856968712216) (lf 2617319431) (lf 2617319431)) (lf 53328528777241) (lf 1859779) (lf 7315742795)) (node (node (lf 87420906365063) (lf 16107044899) (lf 87420906365063) (lf 87420906365063)) (lf 58827831877675) (lf 7315496973) (lf 13724936101521842143284)) (node (node (lf 30238650343447) (lf 15704342595) (lf 30238650343447) (lf 30238650343447)) (lf 102816485367955) (lf 1744981) (lf 3277077)) (node (node (lf 87421711769747) (lf 136355146301546) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184553) (lf 14698504347) (lf 3539291))) (node (node (node (lf 13745036271623) (lf 113260167282716) (lf 13745036271623) (lf 13745036271623)) (lf 106113677893777) (lf 118211393167559) (lf 68726792478797)) (node (node (lf 44533509398537) (lf 12214640694) (lf 44533509398537) (lf 44533509398537)) (lf 7315365933) (lf 5302214671) (lf 1693419988130267192)) (node (node (lf 118207768879239) (lf 131955220676686) (lf 118207768879239) (lf 118207768879239)) (lf 12685058227) (lf 14832803989) (lf 3260709)) (node (lf 6862900449933387776138) (lf 846779546229620890) (lf 139103053652125) (lf 3342703))) (node (node (node (lf 5033385995) (lf 10603749406) (lf 5033385995) (lf 5033385995)) (lf 1417379) (lf 5436416009) (lf 925775)) (node (node (lf 7674638256168252850316) (lf 15369453626) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 96768433111182) (lf 62128917192781) (lf 1990843)) (node (node (lf 84628054252200188107210772) (lf 15369715802) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 100617327796375) (lf 118761685827734) (lf 3359035)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 893029) (lf 3539325))) (node (node (node (lf 86321394720907) (lf 12483584058) (lf 86321394720907) (lf 86321394720907)) (lf 15503646887) (lf 120410416455883) (lf 132506990739632)) (node (node (lf 14161240211) (lf 131954281152576) (lf 14161240211) (lf 14161240211)) (lf 16174817457) (lf 1080978823225868432) (lf 1139544861982818492)) (node (node (lf 7969714099905612644488) (lf 15705350250) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023577) (lf 119311441666201) (lf 3342661)) (node (lf 87971601793174) (lf 106115557171377) (lf 127008761233574) (lf 126453501706256))))) (node (node (node (node (node (lf 1138823) (lf 138548129792016) (lf 1138823) (lf 1138823)) (lf 18144022470681) (lf 106115490054320) (lf 136905372803303)) (node (node (lf 112711552966797) (lf 13825761358) (lf 112711552966797) (lf 112711552966797)) (lf 7046832169) (lf 129206509461643) (lf 16443662547)) (node (node (lf 10182981059645553156114) (lf 13826023502) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 106114751733905) (lf 120410953392339) (lf 3285391)) (node (node (lf 1269787) (lf 16643981413) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 977398781112287384) (lf 3162451))) (node (node (node (lf 9597689991) (lf 131951596797976) (lf 9597689991) (lf 9597689991)) (lf 53328528744465) (lf 1745091) (lf 15906726115)) (node (node (lf 13892722831) (lf 16644333688) (lf 13892722831) (lf 13892722831)) (lf 15772000427) (lf 14832771277) (lf 134706483601589)) (node (node (lf 47830836371475) (lf 1982659) (lf 47830836371475) (lf 47830836371475)) (lf 6863008549520194945170) (lf 5973385237) (lf 3391773)) (node (node (lf 120407060603027) (lf 16644980856) (lf 120407060603027) (lf 120407060603027)) (lf 9150418326558640242840) (lf 68725987057755) (lf 3490145))) (node (node (node (lf 92919001391241) (lf 15369207836) (lf 92919001391241) (lf 92919001391241)) (lf 864779649611399312) (lf 127008023109831) (lf 132507057873069)) (node (node (lf 97316511015049) (lf 16241836086) (lf 97316511015049) (lf 97316511015049)) (lf 12685025453) (lf 114363102478534) (lf 136905574121688)) (node (node (lf 100615985488007) (lf 14362083414) (lf 100615985488007) (lf 100615985488007)) (lf 16443187381) (lf 12617969311018801217558) (lf 3326251)) (node (lf 1286173) (lf 68723839311931) (lf 53332555800657) (lf 3375481))) (node (node (node (lf 13624254603) (lf 10603986974) (lf 13624254603) (lf 13624254603)) (lf 1482925) (lf 14564335817) (lf 1974385)) (node (node (lf 3422724115) (lf 136351925076026) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 101553901283135817486237712) (lf 2072701)) (node (node (lf 88520954929289) (lf 136354072559706) (lf 88520954929289) (lf 88520954929289)) (lf 100617260679318) (lf 66526963769431) (lf 3375425)) (node (lf 1302559) (lf 139100905906333) (lf 2007269) (lf 10939924496)))) (node (node (node (node (lf 1204363) (lf 100065759117336) (lf 1204363) (lf 1204363)) (lf 18144022437905) (lf 1597507) (lf 136904835915945)) (node (node (lf 17043571204107) (lf 14631067738) (lf 17043571204107) (lf 17043571204107)) (lf 15637749927) (lf 8634058123378647646346) (lf 16309313715)) (node (node (lf 117108525670547) (lf 14631329882) (lf 117108525670547) (lf 117108525670547)) (lf 1466419) (lf 133604958691475) (lf 3449251)) (node (node (lf 32437673615379) (lf 128658296356966) (lf 32437673615379) (lf 32437673615379)) (lf 101717107875993) (lf 1558296054712647754) (lf 3408215))) (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (lf 88521357631633) (lf 1745101) (lf 130307900137643)) (node (node (lf 10671480967) (lf 105565330604086) (lf 10671480967) (lf 10671480967)) (lf 8633913990596238000266) (lf 14832738445) (lf 139104664330421)) (node (node (lf 87421443301523) (lf 16913031292) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 14832804051) (lf 3408159)) (node (lf 102815008776339) (lf 1414163272303001642) (lf 68725718605853) (lf 3309929))) (node (node (node (lf 1138699) (lf 16241623068) (lf 1138699) (lf 1138699)) (lf 1400995) (lf 7896134315035445444742) (lf 9298240007368016167116)) (node (node (lf 97316510998665) (lf 12482797626) (lf 97316510998665) (lf 97316510998665)) (lf 15906349229) (lf 113813011087502) (lf 136904768684216)) (node (node (lf 6715326495144419672198) (lf 128657222615126) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 119311441748167) (lf 3326259)) (node (lf 86322065875085) (lf 68723839311917) (lf 1585320401054597152) (lf 3539321))) (node (node (node (lf 11476885643) (lf 131951999451166) (lf 11476885643) (lf 11476885643)) (lf 1368103) (lf 14564270217) (lf 7584161841)) (node (node (lf 3422773267) (lf 113262583201856) (lf 3422773267) (lf 3422773267)) (lf 12953460909) (lf 114912858284177) (lf 1711436585662906428)) (node (node (lf 119307280507017) (lf 15704342624) (lf 119307280507017) (lf 119307280507017)) (lf 35737953558553) (lf 53332287332377) (lf 3506497)) (node (lf 1288047087694561294) (lf 1581121) (lf 128108608643239) (lf 9664225296)))) (node (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (lf 53328528793617) (lf 1630403) (lf 9150634525732254580904)) (node (node (lf 87420906365067) (lf 1876131) (lf 87420906365067) (lf 87420906365067)) (lf 15637881001) (lf 6241787981) (lf 68727597867093)) (node (node (lf 954862087250813074) (lf 1876163) (lf 954862087250813074) (lf 954862087250813074)) (lf 102816619602099) (lf 133605361344659) (lf 3326221)) (node (node (lf 50031738740763) (lf 138553901154406) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184565) (lf 1558295504352788506) (lf 3359067))) (node (node (node (lf 13355901063) (lf 105563585773596) (lf 13355901063) (lf 13355901063)) (lf 106113677910161) (lf 1630279) (lf 1062978719843958954)) (node (node (lf 7600770206283894702214) (lf 117659958689846) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 7315234859) (lf 5436465227) (lf 2039929)) (node (node (lf 100615985504407) (lf 15369617486) (lf 100615985504407) (lf 100615985504407)) (lf 7852204085) (lf 16443449557) (lf 3178789)) (node (lf 120409073901723) (lf 12685107379) (lf 121510733455517) (lf 3342701))) (node (node (node (lf 2885804043) (lf 100066161770526) (lf 2885804043) (lf 2885804043)) (lf 434221) (lf 7047028807) (lf 9298240007367613317292)) (node (node (lf 6493974569610265067656) (lf 119859250413626) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879669903) (lf 62128917192783) (lf 2072763)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (lf 101717107957927) (lf 118761685926086) (lf 3506487)) (node (lf 121508719730843) (lf 106115557187741) (lf 8929260084949279064226) (lf 3391869))) (node (node (node (lf 15944059559947) (lf 12214255651) (lf 15944059559947) (lf 15944059559947)) (lf 100616656707719) (lf 58829979623499) (lf 132507057660081)) (node (node (lf 12013723795) (lf 15369502784) (lf 12013723795) (lf 12013723795)) (lf 11879653521) (lf 941365585509941392) (lf 16980484317)) (node (node (lf 119309428007061) (lf 16912449632) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023605) (lf 136903762043093) (lf 3195205)) (node (lf 88521357582479) (lf 1441187618913386528) (lf 127558852821158) (lf 119856431841296)))) (node (node (node (node (lf 2617368583) (lf 10201333784) (lf 2617368583) (lf 2617368583)) (lf 35736342732817) (lf 598083) (lf 7315742763)) (node (node (lf 9731956871) (lf 16107462768) (lf 9731956871) (lf 9731956871)) (lf 58827831861259) (lf 14027432139) (lf 139104933028083)) (node (node (lf 47830836387863) (lf 15705071722) (lf 47830836387863) (lf 47830836387863)) (lf 133602810945683) (lf 5973385299) (lf 3375385)) (node (node (lf 87421711769739) (lf 138554169589866) (lf 87421711769739) (lf 87421711769739)) (lf 136902151184537) (lf 990912328639266970) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 117658213859356) (lf 40133852274697) (lf 40133852274697)) (lf 106113677861009) (lf 127007486189767) (lf 68726792478765)) (node (node (lf 82209907429036952849072140) (lf 15369420854) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686315) (lf 5302181903) (lf 1693419988130136120)) (node (node (lf 118209782161559) (lf 16242032718) (lf 118209782161559) (lf 118209782161559)) (lf 12148170901) (lf 16443416725) (lf 3309861)) (node (lf 8043618172539944263826) (lf 1548349) (lf 1135028616763703500) (lf 3482023))) (node (node (node (lf 5033517067) (lf 13087522846) (lf 5033517067) (lf 5033517067)) (lf 1482915) (lf 14027399367) (lf 876647)) (node (node (lf 7674638256168252850312) (lf 126456320278586) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11812552870) (lf 53331750395921) (lf 1925339)) (node (node (lf 84628054252200188107210760) (lf 126458467762266) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 828762948696850582) (lf 118211594469526) (lf 3391803)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 958565) (lf 3383707))) (node (node (node (lf 95118293049483) (lf 12886237248) (lf 95118293049483) (lf 95118293049483)) (lf 15503515783) (lf 129206509478091) (lf 1085497268139327664)) (node (node (lf 14161436819) (lf 16241918016) (lf 14161436819) (lf 14161436819)) (lf 16174686353) (lf 1728595) (lf 3162371)) (node (node (lf 7969822190145161576596) (lf 16107044965) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279021593) (lf 136903762043033) (lf 3162439)) (node (lf 87971601793166) (lf 106115557171361) (lf 1908841) (lf 128652524994576))))) (node (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (lf 18144022470673) (lf 106115490054304) (lf 132506789404873)) (node (node (lf 918828891648401546) (lf 14362001443) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879653543) (lf 129207314768011) (lf 16443662515)) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 133605092925651) (lf 3293443)) (node (node (lf 32437673631771) (lf 16644874360) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719529) (lf 1117012018828214424) (lf 3277139))) (node (node (node (lf 10134560903) (lf 16241590296) (lf 10134560903) (lf 10134560903)) (lf 53330676293657) (lf 1679561) (lf 130307900334251)) (node (node (lf 10671480971) (lf 16912449571) (lf 10671480971) (lf 10671480971)) (lf 12550758539) (lf 15906513101) (lf 139104933028053)) (node (node (lf 30238650327047) (lf 16643981379) (lf 30238650327047) (lf 30238650327047)) (lf 8929043885775664726162) (lf 6241820693) (lf 3490077)) (node (node (lf 102814874558603) (lf 16913416316) (lf 102814874558603) (lf 102814874558603)) (lf 9150449853405299277976) (lf 53332555816989) (lf 3514795))) (node (node (node (lf 110511187435657) (lf 126454307012636) (lf 110511187435657) (lf 110511187435657)) (lf 352291) (lf 118211393151111) (lf 139104396091597)) (node (node (lf 97317584773263) (lf 136351656640566) (lf 97317584773263) (lf 97317584773263)) (lf 11879686285) (lf 936862535504150670) (lf 136905574121656)) (node (node (lf 118208171532423) (lf 14362124374) (lf 118208171532423) (lf 118208171532423)) (lf 12685058197) (lf 1540279456911474710) (lf 3162419)) (node (lf 51129237069845) (lf 68723570860085) (lf 1585320401323098192) (lf 3424633))) (node (node (node (lf 10403045515) (lf 15369224222) (lf 10403045515) (lf 10403045515)) (lf 1876141) (lf 15638077641) (lf 7584194641)) (node (node (lf 5570207763) (lf 138550948364346) (lf 5570207763) (lf 5570207763)) (lf 35737416605713) (lf 132505178595533) (lf 68727329235005)) (node (node (lf 101715631349911) (lf 138553095848026) (lf 101715631349911) (lf 101715631349911)) (lf 1515577) (lf 53332287348761) (lf 3408193)) (node (lf 17044242358287) (lf 7084401006900703232156) (lf 1892455) (lf 100065222246416)))) (node (node (node (node (lf 1335435) (lf 102264782405656) (lf 1335435) (lf 1335435)) (lf 35736342749209) (lf 581699) (lf 136905372803273)) (node (node (lf 17043571204103) (lf 786467) (lf 17043571204103) (lf 17043571204103)) (lf 12416589993) (lf 1679437) (lf 16309182643)) (node (node (lf 99516339658901) (lf 786499) (lf 99516339658901) (lf 99516339658901)) (lf 32439284441139) (lf 133605361377491) (lf 3514795)) (node (node (lf 50029859659795) (lf 131956831289446) (lf 50029859659795) (lf 50029859659795)) (lf 136901614297257) (lf 12765561280206010400794) (lf 3424599))) (node (node (node (lf 11208351879) (lf 10940022812) (lf 11208351879) (lf 11208351879)) (lf 106113677910173) (lf 1876173) (lf 15772442827)) (node (node (lf 113810124955783) (lf 12214362166) (lf 113810124955783) (lf 113810124955783)) (lf 1417261) (lf 15906480269) (lf 9298276040563618513108)) (node (node (lf 100615582834835) (lf 117661569302606) (lf 100615582834835) (lf 100615582834835)) (lf 3825639475) (lf 16443416787) (lf 3440927)) (node (lf 120407194820755) (lf 1414163272303001626) (lf 68725987057749) (lf 3359083))) (node (node (node (lf 1812045835) (lf 136349911810076) (lf 1812045835) (lf 1812045835)) (lf 1466531) (lf 8486430125394151096454) (lf 9298240007368016167084)) (node (node (lf 114910844559501) (lf 13087752250) (lf 114910844559501) (lf 114910844559501)) (lf 15906218125) (lf 1712209) (lf 2072819)) (node (node (lf 7895918115861830975622) (lf 131955757547606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772796951) (lf 119311441748119) (lf 3359031)) (node (lf 103914386186389) (lf 68723839311901) (lf 1859683) (lf 3187075))) (node (node (node (lf 13624369291) (lf 16241639454) (lf 13624369291) (lf 13624369291)) (lf 12282306727) (lf 15638012041) (lf 7583965233)) (node (node (lf 5570256915) (lf 117660629778496) (lf 5570256915) (lf 5570256915)) (lf 11879686289) (lf 132505178595473) (lf 1711436585126035516)) (node (node (lf 119309428007063) (lf 16107044960) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023607) (lf 66526963769417) (lf 3522881)) (node (lf 1288046537603203086) (lf 35738222010417) (lf 128108608413863) (lf 13087408144)))) (node (node (node (node (lf 873787397950750854) (lf 113259898847256) (lf 873787397950750854) (lf 873787397950750854)) (lf 53330676293663) (lf 1663171) (lf 9150666052578913616040)) (node (node (lf 9731956875) (lf 15436374118) (lf 9731956875) (lf 9731956875)) (lf 15637749897) (lf 7315529805) (lf 68727597867061)) (node (node (lf 1237015) (lf 15435874371) (lf 1237015) (lf 1237015)) (lf 100617462112403) (lf 8043744303020015894674) (lf 3457297)) (node (node (lf 50031738707979) (lf 131957099724906) (lf 50031738707979) (lf 50031738707979)) (lf 136901614280857) (lf 14698569931) (lf 3391835))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 13356032135) (lf 13356032135)) (lf 88521223381137) (lf 56630687948871) (lf 1941613)) (node (node (lf 1187857) (lf 119858981978166) (lf 1187857) (lf 1187857)) (lf 3288702989) (lf 5436465223) (lf 66528305946681)) (node (node (lf 118208171548823) (lf 126457662455886) (lf 118208171548823) (lf 118208171548823)) (lf 7852236853) (lf 14564368533) (lf 3195173)) (node (lf 120409073868947) (lf 12685107371) (lf 121510733389981) (lf 3162479))) (node (node (node (lf 5033287691) (lf 102265185058846) (lf 5033287691) (lf 5033287691)) (lf 10773348927599370633250) (lf 5973352521) (lf 925803)) (node (node (lf 7674566190327676371080) (lf 12483035194) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879637135) (lf 53331750412305) (lf 1990891)) (node (node (lf 48932092846103) (lf 14630518874) (lf 48932092846103) (lf 48932092846103)) (lf 101717107957911) (lf 972895731106496662) (lf 3522871)) (node (lf 103914386137229) (lf 139101174472891) (lf 8929278099347788546210) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 12215148598) (lf 42333143965709) (lf 42333143965709)) (lf 127005875314855) (lf 58829979639883) (lf 132506789224625)) (node (node (lf 14161207443) (lf 126456722931776) (lf 14161207443) (lf 14161207443)) (lf 16174686377) (lf 1080978823360118928) (lf 16980484285)) (node (node (lf 119309428072601) (lf 15436914790) (lf 119309428072601) (lf 119309428072601)) (lf 35737953443865) (lf 119311441764505) (lf 3227973)) (node (lf 720663361889681550) (lf 1441187618644951072) (lf 1044962122311188646) (lf 9664462864)))) (node (node (node (node (lf 4764852231) (lf 15369175064) (lf 4764852231) (lf 4764852231)) (lf 53328528777233) (lf 11953940565911115726914) (lf 59930564976683)) (node (node (lf 113809185431687) (lf 1982499) (lf 113809185431687) (lf 113809185431687)) (lf 10994736873683535806474) (lf 14832738507) (lf 136905641320661)) (node (node (lf 30238247673863) (lf 16107044931) (lf 30238247673863) (lf 30238247673863)) (lf 102816619585683) (lf 6241820755) (lf 3490073)) (node (node (lf 102815008792731) (lf 16242311280) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 1810525) (lf 3375457))) (node (node (node (lf 84122371432583) (lf 119857237147676) (lf 84122371432583) (lf 84122371432583)) (lf 725166411895472272) (lf 113812943986823) (lf 110016382146554406048989228)) (node (node (lf 82209907429036952849072136) (lf 126456051843126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992683) (lf 114912858300615) (lf 1693419987324829752)) (node (node (lf 100615985488019) (lf 136353267253326) (lf 100615985488019) (lf 100615985488019)) (lf 16443154611) (lf 9003002018649834406036) (lf 3326245)) (node (lf 8043618172539944263818) (lf 35738222026805) (lf 1135028616763703452) (lf 3309941))) (node (node (node (lf 9597722763) (lf 113260301500446) (lf 9597722763) (lf 9597722763)) (lf 1417385) (lf 14564270279) (lf 876623)) (node (node (lf 7674638256168252833928) (lf 128655343566906) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11812552846) (lf 62128917192777) (lf 1925307)) (node (node (lf 84122774184073) (lf 128657491050586) (lf 84122774184073) (lf 84122774184073)) (lf 101167352135846) (lf 1777753) (lf 3506491)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 1876195) (lf 83572547584016))) (node (node (node (lf 112710479093899) (lf 548899) (lf 112710479093899) (lf 112710479093899)) (lf 127005875298439) (lf 113813212455051) (lf 132506990543024)) (node (node (lf 7748434236364146507923) (lf 136352327729216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 50033618231379) (lf 3187075)) (node (node (lf 7969822186296669536392) (lf 16108003440) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94300641405253634983526424) (lf 136903762026649) (lf 3162443)) (node (lf 87971601760398) (lf 106115557105825) (lf 66527500755017) (lf 131951059927056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26ae32c865b126d 0x13224d6c4650865 0x1caa4d7c4cd08ba 0x26c63b2872b8fba) (w 0x15cc41049b383d2 0x26de3ee8764936b 0x26844b785731049 0x26ee0ca81e89373)) (q (w 0x26f605284e90991 0xfdc3b7c7110edd 0x264c4da896a937f 0xfdc387876c936b) (w 0x1f243e349c18e62 0x1aec4e2c7691387 0x11942c346bb87ee 0x27262e885f2938f))) (q (q (w 0x1e8a4e5c57b0865 0x17343e3c7c70f92 0x65446e49cd8d7a 0x1cac3cf49cf92ba) (w 0x274e3ee87c493a3 0x1d6a4eac7dd0f3d 0x275e3cf875b8fba 0x276643684e30fc5)) (q (w 0xd824e9c9d30e9d 0xa3430b49db86ce 0x277e01684ca93bb 0x132c4f0c49d1359) (w 0x13a4276843293c7 0x279e23f843293cb 0xb8a399c7110e65 0x169c42549e98552)))) (q (q (q (w 0x4ac4dd49eb92c2 0x212a4f7c21713db 0x4ec2ad49f18786 0x195c32e898e93e7) (w 0x27de0ca81ea93eb 0x278c26649f9842e 0x85c10987f693c7 0x1d1e3e7874693f7)) (q (w 0x27f612b83110e6a 0x18524ffc1490401 0x1312500c4610bde 0xf141f84a0388fe) (w 0x281e1a286b2940b 0x282634b83c70dd5 0x282e34084a70cf5 0x156a506c0290095))) (q (q (w 0x10ca507c45d08ca 0x284622e844f09ce 0x284e108811b03d9 0x1d9250ac3390649) (w 0x181433d4a178eb6 0x286e13d85f49433 0x28761fa89b103d9 0x287e3ea87d70f41)) (q (w 0x24ba510c13703fd 0x7ec0fe81370166 0x289605981fc9447 0x289e4848889002d) (w 0x2cc4594a29814e 0x28b61c681789457 0x1db43d2c7a70f49 0x102a518c5cb145f))))) (q (q (q (q (w 0x1c343a94a33860e 0x1d4e4e885ca8e1b 0x28d63ea87d70ecd 0x1e7c51bc7dd0f29) (w 0x28ee387875e9473 0x1cb43aec7d70eb9 0x28ee51d8798947b 0x2236486888d002d)) (q (w 0xfd251fca370fa5 0x24b400b4a419462 0x21f400b4a439152 0x244400b487d91d6) (w 0x21ec00b4a459122 0x66c0ce887b919e 0x1c6c3dc873a948f 0xfaa081c10304ae))) (q (q (w 0x1c6e203840b058a 0x1cfc20f870b0ef5 0x292e22284c49493 0xb724e5c5771395) (w 0x2a44994a4d84f6 0x340de4a4f948a 0x540dd41bd837e 0x225400b41bb8022)) (q (w 0x1f743a741bf8866 0x29461a98765112b 0xd4c529c70f0ea9 0x1f243c74a558e62) (w 0x15243e4c72f0f1f 0x1e2e3ee878a94af 0x1c343974a598f8a 0x22c443b801694b7)))) (q (q (q (w 0x297615182de90ef 0x254a52fc2ed0811 0x298647788b506de 0x231a531c27b06c9) (w 0x299645c88b50aca 0x1f52533c78b0f3d 0x1c3c39847d58fae 0x1cc62be86c88e1f)) (q (w 0x22e4479836f12e5 0x29ae05481fc94d3 0xb7a536c2ed04d5 0x1c143a44a6f8166) (w 0x9aa382c73b0626 0x107a444c9491112 0x22a41354a718ee6 0xf7c20448a99316))) (q (q (w 0x21b432d885e9317 0x95c385873e94e7 0x107c199877b0e17 0x29d605381fc8e7f) (w 0x6b453bc12d03f5 0x29ee34e86c894f3 0xfd2536c2f314d9 0x93c1b24a7d945e)) (q (w 0x29c1004a7f8496 0x1572541c1b11503 0x802542c4150832 0xbec2024a878166) (w 0x2a2e05988169513 0x1e34546c7d70f2d 0x2a4617d89a2951f 0x252a549c69d0d89)))))) (q (q (q (q (q (w 0x17e254ac94f0c0a 0x262a54bc2730c12 0x25a44ba826b14da 0xc0420448919122) (w 0xd7a54cc3df1317 0x114254dc24b049e 0xcec1af4a9d882a 0x2a8652b81ec953f)) (q (w 0x2a6c13d8a9f14d9 0x21b432b886a94db 0x2a7e13d85f89537 0x1c4551c27b05c5) (w 0x2ac26584c908a2 0x21a4330885e954b 0x217c32f886a954f 0xf141e188509553))) (q (q (w 0x21341e188e29557 0x2abe36d886e955b 0x17ea558c6db11f9 0x23f2559c4150836) (w 0x27040f64ab58dae 0x2a1453f80169383 0x24bc330894a94ff 0x24144428016956f)) (q (w 0x2ae62db81da910b 0x2ac55dc2a705bd 0x15dc2848558957b 0x19ec2338614957f) (w 0x19644cb4ac18cfe 0x1a1c1944ac38cba 0xbcc1704ac5867e 0x17943634ac784de)))) (q (q (q (w 0xc7c1b04ac98bc2 0x119423586809597 0x119424e84fa959b 0x255a567c4cb099a) (w 0x2b4642089750b5a 0x2b4e275860708e1 0x19562f184a70ca9 0x2b56214842d09f5)) (q (w 0x132a3d7c7dd0f5d 0x9941d247dd8892 0x1a406a4ad784be 0x129c3294ad980c6) (w 0x98c14a86810cf6 0x2b7611581fa95b7 0xfca56fc5050aad 0xa542384ae1946a))) (q (q (w 0x2b8e1a083ea88e3 0x194a572c4cf0995 0x8bc0fd4ae78bc6 0xfcc50b83ae95d3) (w 0x2bb63e786fc95d7 0x19fa577c5730d79 0x11b40244af185ca 0x266c1b788f895e7)) (q (w 0x1bfc37e800295eb 0x1bfe22e8a9c8dfb 0x1afa57bc0350995 0x13224e9c35313a6) (w 0xab237fc4cd0dfe 0xdbc4144af9857a 0x285c1d84afb86da 0xc1c1f58404942f))))) (q (q (q (q (w 0x2bfe12f826115fb 0x10ca580c36d1155 0x1c443b04b0389d6 0x1d861b88aee8e23) (w 0x1752577c1170401 0x7fa2eac2510bbe 0x8cc40e4b05815e 0x25cc1a68a6906e2)) (q (w 0x2c2624084cc960f 0x13d2585c3f711e5 0x2c3633d867f08ce 0x2162587c7c70d7d) (w 0xdbc4944b1186de 0x4c42ab4b1391d6 0xb7a2abc0151396 0xb1416f4b158592))) (q (q (w 0xa1c16f4b17857e 0x2c6e1c384049633 0x19e258ec30501a9 0x1f3c3c24b1f8c0e) (w 0x1dfa590c7730f0b 0x17f435f477f8f9e 0x2c9613683529647 0x23c4593c6d911f9)) (q (w 0x2cae1b888fe9653 0x2cb605780330401 0x1322597c4450999 0xf2441a4b3180ce) (w 0x2cd629984329667 0x2cde2528a0f0ab2 0x131259cc0b30991 0x117c2ac4b3b8876)))) (q (q (q (w 0x2cfe132830a967b 0x19e433f82930c29 0x14d423684329683 0x2d16223855c9687) (w 0x1ac25a3c63715e1 0x2d2636286cd068a 0x1b1436482950c25 0x2d3614986cc9697)) (q (w 0x13325a7c2ab05c5 0x202c00b4b518166 0xd04204480b902a 0x1f4c3774b538816) (w 0x2bb43b947138e26 0x101a3b9c41f0006 0xf740ec4aed8676 0x96400b407d80fa))) (q (q (w 0x101c14783a484b3 0x2540fe4b558812 0x2926524825696af 0x2d664a1818b1079) (w 0x11322e9c5df0ba5 0x29f42e44b5b88be 0x16fc21685c094fb 0x170627185cc8b7f)) (q (w 0x27ca5aec06f0999 0x120426249f39396 0x1b1414a86c896bf 0x2cf659e855c96c3) (w 0x1722382c70504ad 0x2d960f48b6393a2 0x17525b3c11d03d1 0xc5c1b04b698be2))))))) (q (q (q (q (q (q (w 0x2db63eb872c96d7 0x84c1d78a3d03d5 0x11742fc4b6f878a 0x28f41d84b7188ce) (w 0x2dd60c38b6716e7 0x2dde1a88a5b03d9 0x194a5bcc3cf07e5 0x1c4c3ca46538956)) (q (w 0x154429f47138b1a 0xc1c33d4b7b8aa6 0x2dfe302868096fb 0x15245c0ca670b99) (w 0x2e1611c84069707 0x26ec3cbcb6d0f2d 0x194a5b6c1950b26 0x2e1e34086790592))) (q (q (w 0x9cc00b82a304d5 0x192c2194b8984fa 0x14625c5cacd0cf6 0x17325c6c6dd0dae) (w 0x2e460f58b8f93a2 0x7a25c9c09309ae 0x159c52b4b95830e 0x15725cbcb67023a)) (q (w 0x16942c94b99888a 0x2c6658c82e29737 0x1722598c06f1661 0x1e025cec5911472) (w 0xc23c87090ec6 0x2e8611881fe973f 0x7da5d1c1a103f9 0x1e425d2c0950462)))) (q (q (q (w 0x296c1a8479194a6 0x151c3e481ec94a7 0x2e9e5c781e88f93 0x4ac5d4ca5703d1) (w 0x2eb6182840a9757 0x2e125d7c3e1080d 0x1dec20f4bb187aa 0x2ece0b580d48ef7)) (q (w 0x1bba3a7c9d50e9d 0x133c2e549d5946a 0x2ed6264879f146b 0x2de2338c6710d89) (w 0x1d5a5dbc7a90ede 0xd42ac47578ee2 0x133c2624bb98aaa 0x132401884c49777))) (q (q (w 0x2efe1e483ae977b 0x2f065dc844f0aa9 0x11462628bbd08a1 0x2f0e2e589d103d5) (w 0x1efa5e2c12b03d1 0x107c34d87790f3a 0x2f261478362978f 0x1b325e5c0f706c1)) (q (w 0x2f3630685f50512 0x107a5e7c2770be9 0xdc22647778eee 0x17ea5e8c5f30bea) (w 0x1b124eec5f313ba 0xa343094bd38c0a 0x2f5e0ca859297ab 0x2f662a48a670b8d))))) (q (q (q (q (w 0x15542ae813d0b0d 0x1de63bc841e97b7 0x1b22590cb21083d 0x1e9c3cc4bdd8afe) (w 0x1e564db87948f33 0x17224dbc12b06a1 0x17f433d4bb7976e 0x2f86222855497bf)) (q (w 0x7aa5f1c6050cf1 0xdb41fb4be58126 0x2fa61c586c897cf 0x28322eac41b0ba9) (w 0x10545b44a0d8516 0x174e12885d296d3 0x1aba194c24f0651 0x106428b46af8bca))) (q (q (w 0x1ac62f286b08a2f 0x11322ebc2510bad 0x93c193444d882a 0x146620c8518864f) (w 0x1222156c24d0559 0x92c1404489882e 0xcae127832a8503 0x113a500c5e11401)) (q (w 0x93c192444f882a 0x281e2f28a06864b 0x1232359c5e50d65 0x178c328448d882e) (w 0x122e20b848a8ca3 0x184a4f0c41713c1 0x178430b46138bc2 0x19362f1864c8c2f)))) (q (q (q (w 0x1852327c5e30c9d 0x93c50a46158bc2 0x2b161278ac4942b 0x2be25a1c5e51685) (w 0x10545ad4af9849a 0x2e3620c8b8c96b7 0x180a14fc247053d 0x177434d46038bb2)) (q (w 0x11e620884788d37 0xc4a34cc5dd0d31 0x92418843138492 0x18fe2ed863e8623) (w 0x1402281c4130a05 0x103c21c45018826 0x2afe0988abe8873 0x2d3a569c43d15a5))) (q (q (w 0x10545084beb814e 0x27f612489fc9423 0x2cda536c3fb14d9 0x9345c44b37950a) (w 0x2e7e2088b9e9713 0xa552c0111549 0x1c2400147078e0e 0x1c0638080028e13)) (q (w 0x95a001c7030005 0x1cdc12b47038e6a 0x1cde39c82568e6b 0x95a39cc73b04ad) (w 0x1dd420f42578e7a 0x1cee3dd8662883f 0x1c92331c7b70cc5 0x1ef438b47258fae)))))) (q (q (q (q (q (w 0x1c7e3d3871e8e2f 0x1c82393c7a70e4d 0x1dc439447218ee2 0x1cf63e7877c8e53) (w 0x1cd2331c7cf0cc5 0x1f4420f47358fa2 0x1c063e18700883f 0x1dda39bc7c30e6d)) (q (w 0x1ee400147718f86 0x1ce63dc87388007 0x1de2383c79d0e0d 0x1d8c38a47758f3a) (w 0x1d163b187448e2b 0x1c223a6c7630e99 0x92c00b47098ec6 0x97612e80168497))) (q (q (w 0x5a128c251002d 0x93c00b424d849a 0x96e12d8016849f 0x5a3b1c881002d) (w 0x214c00b47779126 0x1df644b80168ef3 0x5a3cec8a1002d 0x20bc00b47a7913a)) (q (w 0x1ee645280168f6f 0x5a3ddc899002d 0x2413540178fca 0x3e007826a8013) (w 0x9aa009c01304d5 0x106c2e9426b9106 0x175e2ef85d68ba7 0x9423dec28d1401)))) (q (q (q (w 0x10343b142518836 0x1dde48987768ec7 0x1de2135c91504d5 0x24643be477990ba) (w 0x1e76492879c8efb 0x1eda3d3c9210f4d 0x24a43dc47b79072 0x1eee48e87ba8f73)) (q (w 0x2a9200bc7ef002d 0x8145ba47c3800a 0x1f4610a8b928f9f 0x1a023ebc211172d) (w 0x2b9c164825f0c2a 0x62c5df47e59682 0x214e1ab8a14905f 0x93a440c031089d))) (q (q (w 0xfca441c00f0012 0x12ac33f48938786 0x292244cc401112f 0x1d2a2ffc5ff0c02) (w 0x6245e246018e0e 0x2276035848c8e97 0x2b9a450c4cb098a 0x229633c86810592)) (q (w 0x164a489c3cd0e15 0x16b40c586ef147e 0x1a7c5e949158792 0x7f402f81da9253) (w 0xf742044a01833a 0x2a964ea83f49493 0x1afa5bac0f70a2d 0x17f44e2c3f7138a))))) (q (q (q (q (w 0x2e4e33f867905ca 0x17e214dc29b13f9 0x2e5e21a85fd04da 0xd825dfc0070381) (w 0x2e1a5f6c323027e 0xc344ed4bef8c0a 0x18dc1728aa497e3 0x2a9630286790d02)) (q (w 0xb9437786370cfd 0x2fd651b859097e7 0x1ac0028a9d0995 0x2fe6228848d17ef) (w 0x1eca5fdc02f0495 0xaec5fec63f0eea 0x1eae3d5860297ff 0x26c0ff47358e6a))) (q (q (w 0x300e0a281fe9803 0x301618083d30811 0x1b22603c4fd0ab1 0x88453e4c098d26) (w 0x2c8659085009817 0x10ca606c1370ab1 0x7fa2dcc5b90b76 0x14622ddc55b1102)) (q (w 0x22062ad855501ee 0x17ca3d8c7b10c7d 0x1022607c4410c0e 0x11042f94c118612) (w 0x19fc233867a9827 0x1afc19a869a982b 0x1e1c281469b8d72 0x305e1ec800e8f0f)))) (q (q (q (w 0x172260cc4a301ad 0x28bc2e44c1b943e 0x11842fa4c1d87e6 0xf0c6054c1f8bf6) (w 0x308e1a486b29843 0x7a2225c44b0ab5 0x3e41b04c258ea6 0x30a631b8682984f)) (q (w 0x30ae21386071149 0xfca616c32106bd 0x16d42194c2f86ce 0xc242054c318b6e) (w 0xd9c34986c69867 0x1dbc3ea83f30dda 0x133c2e587a90f42 0x1d0414f4aa5954a))) (q (q (w 0x18145524c358e6e 0x30de1c58404954b 0x172c50fca1f0ddd 0x30ee2d983c91873) (w 0xd941b183390651 0x30fe0a2827f187b 0x10ca4f0c52b13c1 0x15d42194c418c1e)) (q (w 0x182c2f94c438af2 0x182e3058c12988b 0x304e2d785610b8d 0x16062c0857f0865) (w 0x26b2623c39d0815 0x1b324d6c533094a 0xf141f94c49873a 0x31361e283f49897)))))))) (q (q (q (q (q (q (q (w 0x313e35483850d8d 0x3146108811d1705 0x1ac2629c3850d91 0xe3c3664c558692) (w 0x19ec14786cc98af 0x60262cc6410c22 0x9843584c5b808a 0xf1453e4c5d8c26)) (q (w 0x3186267868098bf 0x1bb2629c6a118a5 0xf145524ae195c2 0x30ae2328c2a98c7) (w 0x352632c11b03d1 0xf4c2024c678102 0x182e2e8860a98d3 0x31ae051822d03f9))) (q (q (w 0x17ca636c6430865 0x277c2ad4c6f888a 0x14bc21949df888e 0x150c010843898e3) (w 0x10ec44040218a8e 0x1a426444398852 0x1afc33683f69103 0x31ce0a18b988cdb)) (q (w 0x7b23e3c7c70b91 0xcbc4fe4c758256 0x31e623984c898ef 0x101a63dc23b080d) (w 0x1efc34c4c7d8716 0x127c59a4c7f8eea 0xcdc2918c7e9903 0x320e23084c4866f)))) (q (q (q (w 0x1562642c4850991 0x1ba2643c5130286 0x19e219bc6ef066e 0x139c3028a4b0942) (w 0x2c0e2738b029913 0x10cc275860f1149 0x2cee2758b3a9917 0x1a02646c5130ab1)) (q (w 0x22742654c8f851e 0x160a44ec4451496 0x7f2648c427085a 0xc42649c4cd00de) (w 0x186c3a483b31412 0x2342c980030c42 0xece4fb81950252 0xeb2614cc290ddd))) (q (q (w 0x32561e286ef0c3a 0x313264bc43b1141 0xcec1924c9985ca 0x192c180867e9937) (w 0x327e1668408993b 0x1022650cb3103f9 0x11cc2664ca3845e 0x329e3048b7c994b)) (q (w 0x1b5c45084611149 0x32a627584270db2 0x6542c9879703dd 0x32b633386ee9957) (w 0x31ba657c7750f7d 0x10d45724cb18c0a 0x32ce062804895cb 0x9fe13f84490bf1))))) (q (q (q (q (w 0x11142ad80f717c1 0x3ec0798b98996b 0x17cc23589dc996f 0xe7e1cf86cc9973) (w 0x7e221ec43d1889 0x4fc0fd4c458336 0x32f61ec81d89977 0x32fe2c68a8f0a95)) (q (w 0x2db251dca3b0761 0x46c5bb4cc18236 0x33163ab83529987 0x1ac2663c39b0d99) (w 0x332e3638cc98a6a 0x7fa666c3490d8d 0x128c0434ccf8146 0x33460c585908947))) (q (q (w 0x92a604cc090dd9 0x156a669c03301ee 0x197c4594cd5888e 0x121c2418cd79182) (w 0x317e2d28c5e890f 0x149419980e70205 0x164414182b702b2 0xfcc1fa81cb0392)) (q (w 0x1e7c3b78729146e 0x1cfa073c3c30f52 0xa0c15b84990a4a 0x21da081c1cb0392) (w 0x16cc5db41598336 0xcce1bd88c6856f 0x313224cc06d0499 0xb82292c5a51462)))) (q (q (q (w 0x13a4246473f85f2 0xf243774bb7899a 0x156c29589e299b3 0x56266dcb45088e) (w 0x27546264159833a 0xfe61bd83f899bb 0x30762b9837b1839 0xdd61ba83cb07e5)) (q (w 0xf2c1f983350dd9 0xf1450b8c4c99bf 0x63c0c9870699c3 0x172c51c858e99c7) (w 0x33962d38c208b1f 0xdce1df837307e5 0x21da1dfc47d1379 0x11f645e8013001e))) (q (q (w 0x22fc4e4c9c91189 0x197c460845f0cc2 0x11ac4e44ce788d6 0x22824e4c8bf08be) (w 0x27242eb8ce98db2 0x11ac21388b10be6 0x339c459846508be 0x18a433c49c9917e)) (q (w 0x119422f846b098a 0x19644618ce71166 0x18a64e4865d1182 0x230c34082d70bf1) (w 0x230432e88bf0cae 0x230432f88b30996 0x339e2168ce89393 0x2e4c1bc829b19c1)))))) (q (q (q (q (q (w 0x2dbc109867f05ca 0x1b6c46488ab032a 0x11f4456832d0d9e 0x22dc33f82f105f6) (w 0x339c219847b0942 0x181430488c7118a 0x21dc3f380e11392 0x28ac05880a510aa)) (q (w 0x1314265806b0116 0x157c45d88bd1162 0x22fc32b88c30c52 0x230432f88b30cba) (w 0x27262d38b9c8537 0x23125b7c00908f9 0xa6e14d8ce78dae 0x1f42674c09d05c1))) (q (q (w 0xbf416f47d1832a 0x33b633a82de99d7 0x133416f80710919 0x27dc2f9808b0cee) (w 0x1b5436788ab0bae 0x139c32e88bf1162 0x17343d487330b12 0x157c27787e7042a)) (q (w 0x22cc32b88c31172 0x133c67388c10cbe 0x22c6524cef8536 0x1b6c45589f717ae) (w 0x230432f88b3118a 0x17b433b82e0994b 0x33ce17882de99e3 0x33bc46485a51949)))) (q (q (q (w 0x1ea4399879f146e 0x1f9c10a84cf0b9a 0x195c46188b909de 0x230432f88b30536) (w 0xfe2652c55f19ce 0x784463876f077a 0x91462188ad0f52 0xb9417d85cd101a)) (q (w 0xb7c101816902a2 0x1c403281fd0402 0x1234002800d00de 0x329442a8a2b16a2) (w 0x26b4267855f0b12 0x10cc29b88b909de 0x22cc32b88c309ce 0xa6c67388c10cbe))) (q (q (w 0xa6e45888bd0c52 0xfe60d7812d0401 0x18142f986d90bad 0x33be36c88c4994b) (w 0xa6e14d8cf5916e 0x22b267bc0ab0999 0xb9417d85b31842 0xb7c41888ab1192)) (q (w 0x1b40d481b90da6 0x22e4219852b0b3a 0x26b4314855f09ce 0x22c445e80ab0992) (w 0x195c36e88c08373 0x145a0dcc1b91186 0x17444624c218a56 0x1b4458a865499f3))))) (q (q (q (q (w 0x23041558cf90c6a 0x230c32c8657117e 0x14944554b158156 0x231437d86db1192) (w 0x1ea43b783f5077a 0x19d445682290b9a 0x133c16f82e505f6 0x20342bf88c699f3)) (q (w 0x3ac62882150766 0x1f54100854310aa 0x1ccc388878b146e 0x1ea43cf87a1022e) (w 0x23242d285c717b2 0x10d42af8875115e 0x22ac46088b70536 0xece36788c481d7))) (q (q (w 0xaac153806d01d6 0x157c22288b519f2 0x133c45b80ab0536 0x13bc3f388b9135a) (w 0x18a427384330a6a 0xb8a43ac8b1117a 0xaac67dcb190502 0x21d445f865d1182)) (q (w 0x2ac00284c9162a 0x173c31141b98372 0x17bc1d988a48b9f 0x197446188bf05c6) (w 0x121403888c10cae 0x2ac0dc84bf08fe 0x339c46041b98536 0x21d602b8b9e8c47)))) (q (q (q (w 0x2c563778b4707e9 0x2d1e1708af905c5 0x160a5cfc2d70be9 0x26b421984ab17c6) (w 0x18a445e88b10a66 0x22fc22286571186 0xa6c67388c10cba 0x22fc2228c9099fb)) (q (w 0xa6c67388c10cba 0x340615682dc99ff 0x169446486490daa 0x341636788c89a07) (w 0x1e843ea8b15118a 0x1a042f78d030b92 0x6e42af83f505ca 0x197445f86571186))) (q (q (w 0x22dc14d8ce71182 0x16946824b1599de 0x1db43d285c9118a 0xfd458a8af09a0b) (w 0x230c2af88b91a0a 0x22dc67388c10cae 0x1b541564af199de 0xb741618ae7162b)) (q (w 0xbec340867f0bde 0x232464a88aa9a0b 0x1a4436786db061a 0x1e8438887d5118a) (w 0x17ac68185c90f52 0x6e42af86810bde 0x197445f86571186 0x22dc14d8ce71182))))))) (q (q (q (q (q (q (w 0x3256295853519de 0x1b3c26485d7173d 0x3254178867315ce 0x18a42198cef091a) (w 0x341445688b1117a 0x195c461865d117e 0xa6c0dc8ce71182 0xd2c18e88c4973f)) (q (w 0x1824178836708fa 0x2e7c33c867f1726 0x157c57888b9077a 0x14d429b844910ee) (w 0x22c445e86290866 0x197445f8d05115a 0x339c46086571186 0x22e2578c29b0372))) (q (q (w 0x34144568af1042e 0x33fc2468b3910aa 0x195c46181b90536 0x339c460865d117e) (w 0x1a42578c8c719de 0x2be407c82e10be2 0x231436d8cf901d6 0x21dc22288b50abe)) (q (w 0x6e432e88bf0892 0x133c67e8cef116e 0x1f9c45c829b0986 0x10cc295853509de) (w 0x230432b88c309ce 0x22c445e862919ce 0x8a45cf40eb8766 0x22b45f186471172)))) (q (q (q (w 0x1a0417e87e705f6 0x2bc432e88bf0c0a 0x230432b88c301d6 0x68c0f043b399ce) (w 0xf3c08488ab1062 0x2a942c28c63077a 0x21dc22286290b4a 0x33f467788b70372)) (q (w 0xa6c22482f708fa 0x12bc21688c905e2 0x128459c88550426 0x1f9c5f183b3114a) (w 0x1a0417d88ad05fa 0x2bc432e88bf0c0a 0x230432b88c301d6 0x47455040eb99ce))) (q (q (w 0x3ae07588b88373 0x17d2109c2fd05c1 0x197c311429b84e6 0x3ae07583b39166) (w 0x19fa23ec62b0cfd 0x2cc26544af8c86 0x190e2958b748c53 0x1632550c49d0919)) (q (w 0x1a6a578c5c91472 0x22f45b7469b995e 0x2dd61cc840a96df 0x29225c9c393080d) (w 0xf642034b9f85fe 0x32be05282e0992b 0x339e1ee83d916dd 0x33be0ef80f103c5))))) (q (q (q (q (w 0x156a67cc28d0501 0xb7267ec1ff0062 0xb1433f4cff84e6 0x77416580869a07) (w 0xe645b742cb83b6 0x6240f54d058726 0x342610f882c9a0f 0x342e223809f098d)) (q (w 0x3436223809f0995 0x13344d680670b39 0x2d2a687c483098a 0x156a5a4cb4918ba) (w 0x274a5a5c55519a6 0x17cc2fd85fd04da 0x97c1788ac098bb 0x344e24e84f49a23))) (q (q (w 0x93a528ca5107ed 0x97c1564d1581ea 0x345e5a38cfb0502 0x345a2cdc59b16a1) (w 0x132a68bccfb00da 0x34665a88aa19542 0x2d1a68dc4010489 0x156a68ec2e300da)) (q (w 0x2d444f0c4cb13c2 0x113a68fc447168a 0x34862ae855908be 0xb8a691c27b06c5) (w 0x2d42692c24d0496 0x347a693c415082e 0x346a68fc0b3028e 0xbec1224d1b82ee)))) (q (q (q (w 0xa042228b509a53 0xb8416f828900e2 0x1c467d4d2b8166 0x34b626584c9088a) (w 0x324a528c36d14a1 0x1b5c4b64c938152 0xf0c10e83f49a5f 0x2d14295855a9a63)) (q (w 0x2bc6014b45888e 0x34ce05787dc9807 0x202a69ac14103f5 0x17ea69bc8190282) (w 0x2b244c34d39888a 0x1b5c2ea86349a77 0x34fe25284fa9a7b 0x177c2f08c6f12ed))) (q (q (w 0x2cbc4f08b989a83 0x15344f149e1888a 0xc046344d438a56 0x17e622285f89a8b) (w 0x156a6a3c4830f39 0x31526a4c46b08c2 0xc42fd46f98df2 0x138c4cf4c55805e)) (q (w 0x51409f8a269a97 0x1400681509a9b 0x31e62678c789a9f 0xd8c1af81451a29) (w 0x229423084ca9aa3 0x18142fa4d5389d6 0xc3c1e383ac9aab 0x31b65668c6c878f)))))) (q (q (q (q (q (w 0x2a726abc49f0919 0x117c54e4d5988c2 0x35760ce81fc9ab7 0x151a1f3c6d507cd) (w 0x8543f54d5f8256 0x20ea6b0c8f310b2 0x358e468885f030e 0x2dda6b2c5b30b91)) (q (w 0x1c1c3a14b778256 0x200417c88fc8e0f 0x3c004879c8e87 0xbb40044d679306) (w 0xbb44414d6985e6 0xafc1564d6b85e6 0x93416e4d6d85ba 0x92c135800f0012))) (q (q (w 0x21ea6b7c00f0012 0x35c646d800f0012 0x7fa6b7c26b1add 0x35d60998d73815a) (w 0x238a6bbc1af14ed 0x2fea6bcc8df0dae 0x2fee16f82dd00ce 0xc9a6b8c0131ae1)) (q (w 0x35ba193c3bb0db6 0x3c3bc4d6f8026 0x219c00988670012 0x3c009887c9af7) (w 0x2fea6bec8f50012 0x2b443e4d7f85e2 0x1a042538ae69b03 0x2b412e4d838cf6)))) (q (q (q (w 0x29c6c04d85814e 0xa8c056824c9b03 0x361e17882dd05c2 0x21f26c4c7c70d79) (w 0x11326c5c1ad0362 0x17442fd4d8d983e 0x36462e885f49b1f 0x364e147828905b9)) (q (w 0x17ea6cac2311801 0x14b428b4d97886a 0x366e021817a9b33 0x367617182a5168d) (w 0x8026cfc6491a21 0x138c49d4da1815a 0x169c4284da389ae 0x9e41714da58b4a))) (q (q (w 0x346e17e8d1a9b4f 0x36a64b285731035 0x1b8a6a4cd490c29 0x122e2458dab8b3a) (w 0x20ca6d6c4c30ab9 0x34d26d7c8d70b4e 0x144c6904db18336 0x34d60d68d349b67)) (q (w 0x2b405080a7002d 0x36de0a38da09b6b 0x226dcc27906c9 0x259a6ddc3950736) (w 0x36966d2883f0b66 0x2226dec573104d 0x36fe06a80dd0952 0x21a6e0c29102f1))))) (q (q (q (q (w 0x370e0ec81dd095a 0x2b426e2c03303fd 0xe6c2054ad19b4a 0x371e13e82e09b4b) (w 0xb82138c27119d1 0x21a26e4c02d0066 0x2f526e5c65d04f6 0x373636386c908d6)) (q (w 0x14d42148bd50d99 0x13e26e7cdcd0d62 0x13d227bc4f7084e 0xb4c1af44f9885a) (w 0xb8403482ac9ba3 0xa3c144825f1b26 0x374e023817a9b27 0x323a6eac3d70809))) (q (q (w 0x1a9c5b04c8f8c22 0x3766367886e9baf 0x10ca6edc4770b25 0xb944df4ddd89e6) (w 0x377e2d28862937f 0x70a306c60d0be9 0x12042644de180de 0x3796101840a9bc7)) (q (w 0x21a26f3c6d71535 0x21ac6f386050cba 0xe2c6344de98dae 0x2a7424f88a09bd7) (w 0xf9437d4ded88a2 0xe2c1af4def8b72 0x37ce01b8b4a9be3 0x2b026fac4670c2d)))) (q (q (q (w 0xb726fbc267059a 0xe2c3664df9857e 0x15942b4881c9bf7 0x20a42b389729bfb) (w 0x15cc40c48299bfa 0x19dc16f4dfd928a 0x92a6ffc4670c26 0x254a700c1af0366)) (q (w 0xd7a6fec8291bfa 0x29fc5134e03867e 0x38160a1877894ff 0x381e2aa84611781) (w 0x38264b685671045 0x382e413856712e1 0x383617683df0809 0xca2707c06905b9))) (q (q (w 0xca61b1835f01ea 0x2b02708c6d710dd 0xafc16682dd04f6 0xf646bd4e1384be) (w 0x2ac6964e1587ba 0x383e70782e09a5b 0x360c363853518d9 0xed41af4c6d8d9a)) (q (w 0xa341704e178652 0x37fc2654e198526 0x109c6a94d599ab2 0x109c24689ae9aa7) (w 0x38763088d829c37 0x2b2a70fc20518c9 0x29c55d4acb827e 0x17842c286c49577))))))))) (q (q (q (q (q (q (q (q (w 0x388621585e50862 0x388e1258d271109 0x122712c7450f01 0x8a44324e2788c6) (w 0x2dba4fdc9fb0fc6 0x60a714c2ff060a 0x1a4c1a54e2b821e 0xebc3768101061a)) (q (w 0x1c943ae87d50392 0x8845204e2d8792 0xe5c7154a418786 0x4cc43b4e2b8b02) (w 0x10b42c24e2f825a 0x106c2eb4e31884e 0x334e20c8cd28baf 0x1be2321c54f0c85))) (q (q (w 0x19425146f98a72 0x194e2f186528947 0x35325eac5e117a9 0xe246824d4d8292) (w 0x27ee4fd8d609a0b 0x38ba640c4171901 0x4c4414d61826a 0x36560998d949107)) (q (w 0x36e26cfc2671b3d 0x2c4f94db98296 0x2c862098b2093e7 0x31fa61fc007187d) (w 0x159c6284c7f8bba 0x34ae0028d2a98a3 0x350a696c0051a59 0x2b246e64d438832)))) (q (q (q (w 0x37be1338dee9b9b 0x38aa70ec25f1c39 0x99c5c54e2b84d2 0x343e0088d0e9717) (w 0x17fa66dc00b19b5 0x9ac44145ff8bb2 0x15e62bc84389107 0x3072688c2671a21)) (q (w 0x2cc68c4c1d844e 0x356658c8d589a33 0x1942073c18b01cd 0x236c6b846518586) (w 0x38be13c8c3c9ae3 0xf64085819b1b85 0x3334203410b801a 0x145df4dc3872a))) (q (q (w 0x38ce56b8404977f 0x38d601b85ef19f1 0x38de1c083db0809 0x135c4024e399ade) (w 0x135c41d4e3b9282 0xb0c1564e3d8fc2 0x390631680711c7f 0x390e16e8e0f1c7d)) (q (w 0x1012722c6d910c5 0xe046b74e478702 0x109c5734e49870e 0x4400a887c9c97) (w 0x393e5c188f29c9b 0x39462f085e30cf5 0x10de4a084371329 0x1a42729c6f70cf5))))) (q (q (q (q (w 0x156a72ac69309fa 0x17344324e57889e 0x396e3468c549cb3 0x185272ec02d06c5) (w 0x66c65d4e4b9c96 0x398613d8dcc9cbf 0x4fc731c32306c9 0x35f4151825a9ccb)) (q (w 0x393672683190646 0x1bfa733ce1b1539 0x39841b14e6980e2 0x39b610d88349cd7) (w 0x175a737c06d17f5 0x307c30b4e718c62 0x10d454f46178bea 0x39144374c1f8bfa))) (q (q (w 0x39ce05284ca9c8b 0x2fa73ac13503f5 0x8bc5d740918122 0x32561178c94975f) (w 0x35466a882790495 0x39de09f81451a49 0x13663fb84d91265 0x39e605880ab0ef1)) (q (w 0xd7a57bc0b115ed 0x4c6924e7b862e 0x9ac6b4800f1cfb 0x1ee26b4c2ed05e6) (w 0x261c004800f0026 0x36366c685fa930f 0x1bfa613c13f184d 0x2a1a73fc005090a)))) (q (q (q (w 0x2cc6a88e77184e 0x35345424c279a4e 0x1612740c00b144e 0x19dc59c4e8395aa) (w 0x1f92742c5f51b1a 0x1a9434847e5899e 0x3a262d289009d0f 0xb723e3c7c70d7d)) (q (w 0x9bc1af4e8b854a 0x3a3e237804a9d1b 0x132a748c4ef047d 0x35ba749c2e10f7a) (w 0x238a74ac3d307a2 0x37aa74bc8d50db2 0xc1c58d4deb8602 0x3a6609e83609637))) (q (q (w 0x260c74dc0131acd 0x3c00982509d3b 0x185a74fc5df0012 0xc544414ea184f6) (w 0x3a96009824a9d47 0x31a2753c26b001e 0x14bc3584c6985da 0x21342d689629d53)) (q (w 0x184c2338c829d57 0x16c03a81ca9907 0xf540d183ba80eb 0x3abe01a83629d5b) (w 0xcc13a8ea306c1 0x3ace2a8814e9d63 0x3972702cdb91c09 0xc543584e5d805e)))))) (q (q (q (q (q (w 0x3cc1b04eb58642 0x360a75bc31f0776 0x50c1b04e4b9c96 0x3aee13d835e9d73) (w 0xd841b182771d45 0x3afe6658dfa9d7b 0xbcc67f4ec18c22 0x21bc36b886a9d87)) (q (w 0x1b1c66486cc9d8b 0x15a409089d29d8f 0xe6c36349d386e2 0x3b2e0a48d229d93) (w 0xb845a380711d09 0x9ec6c680b31546 0x3a7a61fc5d7187e 0x3a163638ec9072a))) (q (q (w 0x3b261c2838f1d3d 0x34de2a081471a6d 0x3a4a545c65b1515 0x4c4054ecd8166) (w 0x207c004881f001e 0x3c00487ba903f 0x932767c97b0026 0x2212768c0130012)) (q (w 0x24d4009800f0012 0x3b4e0c3883e926b 0x359a76ac1eb13ee 0x3b5e0098d678d9e) (w 0xf6c1ef86b51a76 0x1bcc3634ed99512 0x3b6676c8a890c22 0x255a34ec69d0d8d)))) (q (q (q (w 0x10ca76dc93308ee 0x6547694edd89e2 0x3b7e23b8b6c9da7 0x3b5e2f186491dad) (w 0x3b8676c839b072a 0x3b641ca839b1acd 0x4c36789829acf 0x3b641cd83951ace)) (q (w 0x3b667288d6e9acf 0x96c771c2811c1d 0x264432e89989dcb 0x1814774c6d11dcf) (w 0x359c36783010cf6 0x46c40c4d679dc2 0xd1474d4ee18256 0x19ec37d83010bca))) (q (q (w 0x223274dc6cf16fa 0x243db8a450b4e 0x2132775c00f0026 0x245224eed8b4e) (w 0x1f7a777c00f0026 0x21a778c21f0436 0x3bce0f181dd00c2 0x3bd641385731349)) (q (w 0x24f44c88c6f12a1 0xd4c32f865d0242 0x1d5c4628999104e 0xd9c2eb85cd0f52) (w 0x2c6f94ef78406 0x3bd477b4df3800a 0xab416f4ef584da 0x25c277bc005005e))))) (q (q (q (q (w 0x390c6b783931dea 0x39262f18e491b26 0x3bd60c581951059 0x22d277cc1891065) (w 0x3b86770880d023a 0x1a0420484cf1c91 0x359c74d864905f6 0x392636786d50da2)) (q (w 0x1fda74dc3fb1ca5 0x5a77dc20d0422 0x15cc2e34efd801e 0x3bbe4b48eee9dff) (w 0x3c00980090ef9 0xbec33d4f0192ee 0x1bd674d8e490dea 0xbec37a8e530809))) (q (q (w 0x392627786808deb 0x394e00880150385 0x387a74dc12b06a5 0x8d42044f03830e) (w 0x3c1e29a8a069e0b 0x3c261b6820f07e5 0x7740ec80830b79 0x1a643a687c09e17)) (q (w 0x1b123a6c3310622 0x23e23e0c5e50bc2 0x2812786c99d140a 0xbe420449d593aa) (w 0x2aec5658d509e1f 0x3c460508cea9597 0x36a51dca3b0b25 0x1dd2167c2cf0592)))) (q (q (q (w 0xf2c4894f138b5e 0x244e0ce8a268797 0x244c0fe4f159aea 0x3c6619a8c7e9e2f) (w 0x3c6e2d885af0ef5 0xd8a789c5b11e25 0x67c6354f1d8272 0x29de0cd8a769e3f)) (q (w 0x7f2790c09f0fb9 0xaac16f4f238142 0x3c9e2d285ca9e4b 0x3c6a794c0ab05bd) (w 0x2c45a34f2b8e12 0x3cbe0ce8b569e5b 0x1c2c3c182e909c9 0x18ec2b7877b0ee2))) (q (q (w 0x172434b86950572 0x1f5457086ef0b96 0xfcc3b687a50ece 0x1dc624184c889cb) (w 0x1b1a3c1c1910df9 0x9cc3064f318c0a 0x1cde39b87b08c1b 0x1ec650c82c31b05)) (q (w 0x3cce2f3894f152a 0x251279ac2e51409 0x16a42804f37842e 0x1c242c985950f12) (w 0x48c09380550c42 0x28dc4dd89f70762 0x1560ca872b0eb6 0x360c366869f1715))))))) (q (q (q (q (q (q (w 0x29841728a951e62 0x1d941f983f506ce 0x253c4a58f3700aa 0x221c48386570cba) (w 0xf1437288b51212 0x1b5c4a1894d11de 0x234c4a888610db2 0x2d641158a228a03)) (q (w 0x133c59c45a9830a 0x1e945cd85cb08e6 0x16a41d7875f0f32 0x20f23c4c9430b4a) (w 0x88c10e881914ee 0x2b405387f3144e 0x289a511c2030142 0x4b46224b8b80da))) (q (q (w 0xb9479982de988b 0xb7c6e48b8a9e6f 0x19744a54b8b81e6 0xec279cc6d7129a) (w 0x2a946fe861d0b52 0x25142d285c90dde 0x253c32f8943078a 0x1f543b2875b0cae)) (q (w 0x16a63b687a50ece 0xfcc1fa8f3714c1 0x197c49780b30b52 0x23bc1e286e50cae) (w 0x187c2c945a9929a 0x1b642d4461f8dde 0x20f22d4cf390dae 0x88c10e88191e2a)))) (q (q (q (w 0x80c0ff81fd01e6 0x195c4a74a619446 0x2e2c53087f305fa 0x80c51181ff03fa) (w 0x23bc36b894d0b52 0x1e22280c50111a6 0x16a64a58ab70cc2 0x2c82280c50112a1)) (q (w 0x172c248851d08ae 0x1e7c5cd85910b92 0x1cb439580e1151a 0x2ac05889f7144e) (w 0x16940ca89470116 0x10241c98d688f13 0x3b840458239170a 0x25264a489bb13ee))) (q (q (w 0x102c1ee83991111 0x22c1704a238812 0xf641c98b8494c3 0x288e11c8a231717) (w 0x1a02789cf1304ad 0xb7c2678f331d26 0x1b942d287890b96 0x19744a5865f125e)) (q (w 0x253432b894f05f6 0x154749c79f128a 0x1564a68887120e 0x20f44a4872b1d25) (w 0x22d402a83bd0792 0x234c36c86d71286 0x2b8a02ac8610a02 0x1024511840b162e))))) (q (q (q (q (w 0xbcc1768888916b 0xb6a4a4ca231716 0x1544a84a2384da 0x20f44a4881880ab) (w 0x25324a4c20b0422 0x3a4e49786d70cbe 0x7be1d88a3d03dd 0x140443089491289)) (q (w 0x1b5c4a6405580aa 0xe5436449498cae 0x25244a74f158d42 0x3c9a799c50105f6) (w 0xe5464a4f3789c6 0x3cce7998950992b 0x8cc45a80b31d25 0xe9432e8a94916b))) (q (q (w 0xb0c544894d0cf6 0x253c44482bf054a 0x3a4e22e844c952b 0xab42f7807116a1) (w 0x9cc54a82651b06 0x252c05982df05c2 0x253432f865d125e 0x252445a86d7129e)) (q (w 0x15428086e512a2 0x49c37e40559e66 0x6542d28c248a03 0xcec19c8a88916b) (w 0x1543678954952b 0x3cce16381d880ab 0x11be23784690d01 0x334279cc02f19f1)))) (q (q (q (w 0x1544a84f3b8b4e 0x3cf6367895080ab 0x7ec0fe812d1451 0x31146ba8f169453) (w 0x29c0cd8a269e2f 0x8ac6ba8f171452 0x26bc69f84c89453 0x28d651a867e935f)) (q (w 0x244a69fc23316e9 0x1fcc6358d950336 0x89c114883d1032 0x12ac21947f38442) (w 0x3922489c67f159a 0x6343c14f178612 0x14060918500831b 0x1bb23c1c395080d))) (q (q (w 0x28dc5cd4f3f8b4a 0x3d0e3538b029e83 0x21827a2c6410cfd 0x14cc4894f479dc2) (w 0x139430f8ce09227 0x197c32b85a5032a 0x1b5c36c894d1286 0x28dc4438947120e)) (q (w 0xfcc3b387d50eca 0x251446983c5042e 0xb9414c8ce089cb 0x13962728952910f) (w 0xec4377861d1299 0x1d9c3ad87d50dae 0x2d641108b790eca 0x307440c8a29107a)))))) (q (q (q (q (q (w 0xf144a289430b4a 0x21844a986d911a6 0x13964a8895509ca 0x9ec551888705c1) (w 0x24bc4a581950f12 0x1b6432f865d1286 0x85c46986d7129a 0x21843c4c94500aa)) (q (w 0x80c2d4488792aa 0x29c10081ff0366 0x25144848d511a46 0xd8418688d3078a) (w 0x221c5f68055026a 0x20641b3895500aa 0x25444a984e506f6 0x252c3f98c6289cb))) (q (q (w 0x251432f865d125e 0x253c36b85a5129a 0x218436c89491286 0x25544a288d30f12) (w 0x187c1d844e589ca 0x1e2623b8bd68b53 0x19fc340864b1881 0x20662788ddc8fe7)) (q (w 0x3b463b48878fe6 0x36a497c3b1075a 0x372468a49478102 0x9ec691835f1c1e) (w 0x373419f8dce9293 0x23bc27289509297 0x254e7078d0089cb 0x289a272cf3d09c9)))) (q (q (q (w 0xa545e74a29825e 0xcec1a0835e96b3 0x2f3e13783288677 0x2632620cc6d0cf5) (w 0x24f2636c9f51586 0x20c263bc9990cbe 0x18041894d0186de 0x26a42d289648c03)) (q (w 0xfcc37386bc9b9b 0x19743dd4ddd8f8a 0x1c8c0cc477d8efa 0x2c417041998e02) (w 0x103c209854a8e47 0x92407686009e7b 0x9260588dc681db 0xdac300c2e907ed))) (q (q (w 0x4ac5298bc49e93 0x3d2e0558b1894a7 0x2aa27a6c06303c1 0x1b5c4244f4f8dae) (w 0xb341628a189ea3 0x3d565b18c749ea7 0x25827abc0b105c5 0x195c49d4f598cae)) (q (w 0x379c4374f5b8cbe 0x1fc426a87fe9bcf 0x6245b24da39b46 0x169426b893096cb) (w 0x16127aec5c90b9a 0x1b24363853308d6 0x3d8617782de9ebf 0xcce57d83331019))))) (q (q (q (q (w 0x2cae57d8b2b1021 0x150477081211011 0x3d9632f88229ec7 0x3d9e17a826f05c1) (w 0x3b46135800f1da1 0x3da635483970d91 0x1d2e3a585a716c5 0x2d927b5c6490cfd)) (q (w 0xdbc3f34b658b4e 0x92c1af4f6d9006 0x20142d287f49edf 0x377e6ef88729ee3) (w 0x3d562af8f5501d5 0x3dce498818b1075 0x1ae27bac2770651 0x1b3235cc5dd0bb2))) (q (q (w 0x4ac45b4f778c0a 0x125c5ff49439286 0x17ca5ffc6e90dda 0x251a7bcc41b082a) (w 0x169452149478606 0x3df602280d49ef7 0x3bf600480131df9 0x70a7bfc5b31099)) (q (w 0x251a7c0c005000e 0x6544554f8389de 0x3e1e04181da9f0b 0x37827c4c6a70d91) (w 0x76a7c5c4b119de 0x5e22dac5b50222 0xa341944f8d821e 0x3dbe1278f6e9f1f)))) (q (q (q (w 0x3a6262dc38d18b5 0x35a7c8c3830632 0x3ad43644f9380f6 0x3e2e7c581de9d6b) (w 0x3e5641d84771091 0x3e5e11082290fc1 0x1b227ccc12f0ef1 0x1afa7cdc3970d42)) (q (w 0x5ea7cec36f0aca 0x7da7cfc5330a76 0x24ea7d0c1330136 0x213a31cc9390c72) (w 0xdbc49f4d019a02 0x4c3db4fa39166 0x2e927d2c00f0012 0x4c3d34ba5833a))) (q (q (w 0x20ea7d3c00f0012 0xb346c14fa98442 0x16944af4fab8cf6 0x1a843634fad933a) (w 0x3ec610588349f5f 0x19ea7d9c5a71069 0x69c43e4fb5859a 0x3ee615e8ed09f6f)) (q (w 0x266a7ddc20b1065 0x3ef64ce89971ace 0x3efe2d387531a0d 0x3f0610582150fc1) (w 0x12c27e1c23d0811 0x2e4a7e2c0d1019a 0x8f46194b9387b6 0x3f0468487e29f8f)))))))) (q (q (q (q (q (q (q (w 0x3f261058b949a13 0x1d2a7e5c2071081 0x85445a474b8416 0x209411388fa9f9b) (w 0x85c10888109f9f 0x85c11388089fa3 0x3c004888c9fa7 0x82c4034fd58026)) (q (w 0x86c4164fd78422 0x3e9a7ebcfd71012 0x15cc49f4fa792fe 0x6544724fd9902e) (w 0x256c7ea4fdb92ca 0x3f762b988e49fab 0x135c40185730fbd 0x3f7e2e485cb1fb2))) (q (q (w 0x3bf27f0c2ff1e09 0x8943f04fe38ff2 0x3f82778cef1100e 0x15cc4d443df87be) (w 0x3f744074fe59056 0x205c6b18b669fbb 0x3f9e2d9884e9ac7 0x3fa641d85b31281)) (q (w 0x17342e485a51c75 0x268c2d9884a9fd7 0x3f7c2d28fe49fdb 0x20ac2b389549fdf) (w 0x3f9e7f389a89fe3 0x19fa7f7cfef1fd5 0x8ec6d24ff39d22 0x30b475f4ff5860a)))) (q (q (q (w 0xe1c13082870526 0x8541128808985b 0x1f8c10887de9d7f 0xe1c5194ebf9d7e) (w 0x205c10d883a9fef 0x209410d884a9ff3 0x3ff619d83289ff7 0x18e64a086390ddd)) (q (w 0x7640ef853b0229 0x16945b189ba9fff 0x400e36c893ca003 0x100a802cd3b1105) (w 0x3a72803c23b05fe 0x8ec619500987b2 0xf741ec8fd49867 0x23448008930a017))) (q (q (w 0x403611d8c10a003 0x156263dc3e118f5 0x36a47ae500f8a6a 0x3f7c7f78f7112ce) (w 0x25047ec90009ebb 0x40061ee90069fdf 0x401e1808fb50809 0x292c808c4a10cfd)) (q (w 0x22d44ce5013913a 0x16f280ac8df12be 0x8ec5cf5017894a 0x40662168586973f) (w 0x406e0a1814b04a1 0x305a80ec3d91c8d 0x135c400501f87ba 0x34e42455021927a))))) (q (q (q (q (w 0x12fc2ce448b8bae 0x34846a486810dc6 0x10b444183010916 0x117c2c385330862) (w 0x3e407e855d0ab2 0x30f41b28007001a 0x122e2f786808863 0x3a727bac2611ee9)) (q (w 0x17842f9502387a2 0x98413b8e16a04b 0x409e1c38307080a 0x3b061c382611d81) (w 0x3a92814c4450ab5 0x3a96007826b0012 0x15642ae845f0b0d 0x40ae20b89e288bf))) (q (q (w 0x2352816c445165e 0x18246c14daf9b5e 0x40c612f8307205f 0x40ce33f84a11141) (w 0x40d6009824b1be1 0x2d6e01a855116b5 0x3f043fc8b8b1df9 0x407c2014efd842a)) (q (w 0x40ac2664fc18472 0x40de5c58e9ca057 0x15625b5c12f16d5 0x40e609e8e990d1e) (w 0x373e5648dcf0651 0x20fa81dc3051f49 0x17d281ecb951376 0x2eb213bc2770526)))) (q (q (q (w 0x21147d2503f847a 0xf441e9903a9f4b 0x2ec442284070816 0x2bf612f8afc908b) (w 0x2ec620b84831edd 0x38ee71d85b31c79 0x253a71ec68d04ed 0x253281dc8250ace)) (q (w 0x6745354e099c12 0x203c2b388d2a083 0x201c2b3883ca087 0x411e0d981fca08b) (w 0x129c1675049812a 0x3002167c64f0c9a 0x30ec424464d828a 0xc047da8408a097))) (q (q (w 0x413603381c09f6b 0x12a827c1af1975 0x11a606a80db08d2 0x262a828c79f1eb9) (w 0x6740fd498b87ba 0xd64559825aa0a7 0x2a41005055827e 0xa5e14b8e8ea0af)) (q (w 0x39e2654c6cf1951 0x4dc69b4e798166 0x3a3e1a68f629a6f 0x3112740c0111d01) (w 0x8b47974c458456 0x42e132810a9e5f 0x3b02702c1491c09 0x39445604ec19ace)))))) (q (q (q (q (q (w 0x2ff62ed8bfc9583 0x211239bc5db0e6d 0x51482a4845847a 0x1fce13387f29ec7) (w 0x3b92443c267110d 0x2b244a54ee584be 0x31067288c409297 0x3a0234dc6b90d35)) (q (w 0x8bc0854e81802a 0x27561e289d48217 0x221a489ce511225 0x82c5b243038606) (w 0xade11082b6910f 0x3a725b2c20b1f7d 0x38ec2e44fbf8702 0x10a427c4e3b8b9a))) (q (q (w 0x51409f824c89f3 0x41660d6879ca0ab 0x272282dc2c31da1 0xc1474e49c98316) (w 0x9841c38f8ea0bb 0x4745ca4f8f9a92 0x2fd60c28bf4a0bf 0x3ab2830cf2f1489)) (q (w 0x81c6834ead863e 0x341e1c38e9c840f 0x100a811c3d32045 0x3c81a506387b2) (w 0x30b413590050012 0xe2c56486b507a2 0x9bc70b4c2d858a 0xbcc2028261206b)))) (q (q (q (w 0x3a846365065870e 0x2642833d0650bae 0x235a834c99f0cb2 0x24ea469c8d30aca) (w 0x41ae4d5898f0cc2 0x29cc3d487331da9 0x2b441018da30b96 0x25bc32d8932a0db)) (q (w 0x2ac5c288e320da 0x39ec0fa8251029e 0x100474f8d231cba 0xb7404580c705da) (w 0x185c36e86311546 0x419c83486df04f6 0xcec70b4e7ba0ca 0xff4834906584f6))) (q (q (w 0x2acc4a44e7b9cf6 0x7cc1dd506784f6 0xb0c16e82df06aa 0xe045608e511ade) (w 0x41b658d8a8905f6 0x41be4cd865d1325 0x21aa838c3891511 0x19744ca4dcb9b96)) (q (w 0x19147735073933a 0xe045608e511ade 0x39ec58d8a8905f6 0x17ec2618d8ca0eb) (w 0xb0c7388c550cfe 0xb741708e511ade 0x2a2413d82fb0702 0x363673d8b1b20ea))))) (q (q (q (q (w 0x39ec72890351d29 0x36341e883ff07fa 0x41de097879ca0eb 0x3362725ce4b1581) (w 0x234441d8fe90faa 0x264471d86610f42 0x25ac33089329c77 0x38ec33089409fd3)) (q (w 0x2cc71dcfe91322 0x8d431b862b05be 0x7b455350798406 0xfaa83dc7db0e66) (w 0x1bba83ec2cd0676 0x6e44104f7f9efe 0x173425c84b70cc2 0x1f6439987a51ac6))) (q (q (w 0x2a9c55b8f7f0fb6 0x21043e788d6956f 0x2adc4a2881d10ca 0xb7c14c862d0dfe) (w 0x2adc7f44d638c6e 0x18dc1018d63014a 0x2d7c21b4ab7847e 0x1f5c4b384cf086a)) (q (w 0x4740c38887174e 0x2144439882b11ce 0x9e455b897512aa 0xb34725907920fa) (w 0xffc1de82031582 0xff483a8aff1bfa 0x35ba21bce7b1b1a 0x10dc1ec83dd206a)))) (q (q (q (w 0xff483283ff1ca2 0x41da21bce7b1b1a 0xb84707835d1cba 0xb7c31686fe910f) (w 0x2ac5b5879c8c5b 0x221c13c8e3b0c5a 0xb341f58e4b0c6e 0x7ba316d0651582)) (q (w 0x1de443d87b7030e 0x22c72e8117025e 0xb84707835d0532 0x1220f7c3bd05ba) (w 0x2ac83d435d88de 0x15944d487b90dde 0x2b44045895112e2 0x4bc31586dd05be))) (q (q (w 0x9e41ae817f022e 0xd1c316855f03de 0xb341f58e4b152a 0x8e457f8ac10c6e) (w 0x419421b823d0466 0xef41fe83ff20ea 0x7be73d82031b1a 0x10de04986610ff5)) (q (w 0xbb41798fbf080d 0x341a237c2f32046 0x2d4c204840b07a6 0x3efa237c1ef08de) (w 0x101a316c2ed05e6 0x177c74f8a6d0702 0x177e17682f31d42 0x34243fb8fcb10c9))))))) (q (q (q (q (q (q (w 0x2ade2ef9068910f 0xfac15f8a4d20d1 0x2ade55b8b530812 0x2adc3169009080d) (w 0x341a316c2ed05e6 0x2d4c204840b07ba 0x7bc2378ab70c5a 0x18b60558e7e88df)) (q (w 0x3fdc17d8b531db1 0xc047098408956f 0x7bc2378ab704ce 0x11be36b8c6c83df) (w 0x1a341af4b5f83de 0x2d7c7508d0784f6 0x358e0f7840105e6 0x36364ba856512a9))) (q (q (w 0x294709c4e30ff9 0x195c49c896d202a 0x16942e44e3b8cb6 0x268c4b789611cf7) (w 0x1cac3cf8dfd1c76 0x22c1018a9b03da 0x1a341b281171ec6 0xab41c483871d42)) (q (w 0x2acc16e8e0f1292 0x2d7c13d86d905c2 0x7bc36d86d71ac6 0x297e1ee8a5e96bf) (w 0x9ec2048e0f1ad9 0x2d7c2378d638bbe 0x2d7e0f786db0dae 0x2a2457f8df71c95)))) (q (q (q (w 0xa344a94d6d85f6 0x38ee6c18e4b1bef 0x3b6646f865d11b9 0x3d8e423865d1091) (w 0x17246e580b31fd1 0x1f6439987a51daa 0x37f45688cd90fb6 0x3dfe7b190730116)) (q (w 0x3efe4ae865d12bd 0x17fa7bfc2031efd 0x243c447896b0b56 0x133c27e85cd0b22) (w 0x1a4c34a86810d22 0x282435f86bd0bfa 0x16ac73d89728b57 0x2a343ea89c30f3e))) (q (q (w 0x654396872f0e56 0x8bc6e58dfd13ee 0xd5476c8fbf1efe 0x1024544820306ce) (w 0xb7c04582cd20e6 0x344431b82c31c86 0xbec36c8e3b055e 0x2d7c36b85d30db6)) (q (w 0x398c6c345ab83de 0x396c1b245ffa0aa 0xbec13d82e11b92 0x23943e388d68d2b) (w 0x1e940f68e588f8f 0x223e3e687cb0e66 0x259443888b51351 0x1f1c44786bf12e6))))) (q (q (q (q (w 0x45c07981e10b3e 0x2c0c1b28dfd021a 0x93405a83231fe6 0x80c06485ff0d2a) (w 0xd9c15f82c10812 0xab404585fd099e 0xb8433d867f1292 0x390c16e8ab31c1e)) (q (w 0x1b6c17d827b1ca2 0x2d7c36b85ab0db2 0xf7471d410d83de 0x1b6c17d8a891ada) (w 0xbec83345ab8dae 0x2d7c08683890b56 0x814420410d83de 0x10542128bda83df))) (q (q (w 0xb741ac8a7e8f8f 0x1a42447cabd0162 0xa641d84a09861a 0x1b5c8344abd85be) (w 0x9845e74b5f98da 0xf741768404979f 0xe1c13b894897b7 0x175c13d8ea11566)) (q (w 0x3dd26e5cb5f0dbe 0x28f41d74e59870e 0x20ec7b98b950792 0x196c539894111a2) (w 0x45c68a830d0156 0x3b2c691835f1cba 0x1b7455182dd0802 0x2acc75085d70c62)))) (q (q (q (w 0x3964101810d04f6 0x372e4cf8b5f1b96 0x39661e48187075d 0x252434682f30c2d) (w 0x185e13d8ab306be 0x383c346901b06c9 0x185c1c384011d42 0x2d7c0868dcb04f6)) (q (w 0xedc15f8ae29b97 0x177c205840905ba 0x372e5af8dcb04f6 0x396e1c382f31291) (w 0x398e4b8865b1fdd 0x3b2e6d18195174d 0x23844b789b912c2 0x406c0558e111cc6))) (q (q (w 0x8bc11c8d23022e 0x177c20082f90406 0x1b7c36e8aa305ba 0x3a846e585d70c62) (w 0x43413d8ab31cb6 0x383c80d45df96be 0x185c1b28d630802 0x177c2e8868d0db6)) (q (w 0x9ec5598e5b1d42 0x18522efcb5f021a 0x392c370864b192e 0x185e7488ff30d02) (w 0x2bf6130838715f9 0x35bc74a906d1809 0x3a045658381070e 0xd82565c2fb1ca2)))))) (q (q (q (q (q (w 0x4f41c49071076a 0x185c0528ac6992f 0x150456586df05f6 0x197432f89368c2f) (w 0x24e4330898c9ac7 0x8fc30b8d639ac6 0x150456586df192e 0x3a3230bc5df021a)) (q (w 0xed61fe8e95076a 0x223c05a81a70775 0xb7c756827906aa 0x185c82d823b05ba) (w 0x2c6c5448e471582 0x2b2c17d8e51076a 0xed608685410bbe 0x177c1da8c05156d))) (q (q (w 0x1b43158e3e876b 0x13d454380b305be 0x3e3c3408a0b141e 0x185e17d8149046a) (w 0x8fc7c780c90d01 0xb0c1c4835905be 0x185c71d8d6d1c86 0x223e17d8afd1582)) (q (w 0x3a6411f80970f39 0x2a541c082791d72 0x18ac6b782dd05be 0x185c728888f0c8a) (w 0xed417d8afd1582 0x36b230bc5df021a 0x283c21984f50a0a 0xd645428f8f0d02)))) (q (q (q (w 0xb0c3258e4305be 0x1b8c71d8d1117b6 0x2f3a282c2fb1ca2 0x40746b7488f870e) (w 0x185c11d85050c8a 0xed44478ac11ca2 0x14162ef82fb021a 0x2b042828c9f156d)) (q (w 0x177c17d83b5111e 0x141c8078690876b 0x35243408a0f0866 0x390c1ac8355150a) (w 0x38ec1c38d110c96 0x1b5c36d85ab0ba6 0xbec728810d076a 0x52421843558bbe))) (q (q (w 0x39c469c8c55016a 0xed62898c72870f 0x1a542ff824d016a 0x19fc20480c9070e) (w 0x416c15082a5057e 0x25241c083891ade 0x2acc1708e0f1cb6 0x39441aa827b05ba)) (q (w 0x43608685df05f6 0x19644b543558daa 0x1b44636438192de 0x15947774387821a) (w 0x25ba218c889130e 0x14164d0894f0aca 0x102a2d5c8d311c9 0x1b3c74e45df85e6))))) (q (q (q (q (w 0x185e1368b468bff 0x192e77a8ed310c5 0x38dc367888f1add 0xe1c17d8d9f1ca2) (w 0x3a821aac10d06aa 0x1b3c36a85d7111e 0xe1e08683550da2 0xd9407e84f908bd)) (q (w 0x324261844d0286 0x3dac018825b0712 0x383c17083291532 0x38dc6b78ab30bf6) (w 0x178430382fb04f6 0x1b5437a90270bae 0xd5436883870d9e 0x10d4628410d821a))) (q (q (w 0xe1e182840286ab 0xe2621084190f8d 0x7f222fcd851ab9 0x1c416f46959c02) (w 0x3cdc4e889f68deb 0x22261378e0e8f8f 0x3c92447c3231d71 0xb042344949812e)) (q (w 0x3f4c42c498785be 0x8943f54a0b9fa2 0x36041148db4941f 0x2ade113880a9533) (w 0x2b2e4658227101d 0x80c09a8a9903fd 0x2c6e09e8a7e95fb 0x3cfa5d0c0a11741)))) (q (q (q (w 0x30f260dc5a51836 0x349261ec36501fa 0x2841224c559a4e 0x20d40d18fb698e7) (w 0x325e6c588590416 0x3e62514c13d1451 0x2646424c9f826a 0x283e5078810990b)) (q (w 0x34461018e7516ae 0x3526083823702f1 0x202c3bc8c9f03f5 0x15942ac84e49adb) (w 0x86c4084d8b8abe 0x6740ff8835026a 0x21626cfc0670406 0x28a44054dad9f62))) (q (q (w 0x4d44034a2981e6 0x26ec6d44dcb833a 0x45c09e88091fba 0x2c6e58d880a9b53) (w 0x19b271bc23703b1 0x1ea43d1876f1386 0x19bc33589c48cdb 0xe9a336c66d0b9a)) (q (w 0x3dbc12c825d02aa 0x27162a083891636 0x20b258dcfb311e1 0x36b66d68221042e) (w 0x38ee437821711f9 0x38fe476821710bd 0x398e47b821710d1 0x5e26b6c2271ad9)))))))))) (q (q (q (q (q (q (w 0x1de2579c17d15e6 0x325c0d18e75842e 0x39d443e41a39b5a 0x21f457e8ab6992f) (w 0x2af63888abc956f 0x272c2198c870871 0x266a21ccabf002a 0x11fc5da4afd8dae)) (q (w 0x10ec2c88433146e 0x15642ad84fd0a0e 0x39d605389fe976b 0xe9a740c13f150d) (w 0x3fc137834302ea 0x144c4478c8706ca 0x3c1a1d3c1430646 0x395a746c6910d9e))) (q (q (w 0x146628c84290a56 0x3b9a72bc6d5134d 0x23e274cc6df0db6 0x3b9a750c8f70cba) (w 0x1c44404ead8dbe 0x3c1e04b8cea9103 0x36a2792c04501b1 0x14646904da98292)) (q (w 0x18061bc86008a33 0x24f2690c24303b9 0x3cfe31689910cc2 0x2ac2648ced0c69) (w 0x7b2676c2ab090a 0x1ea47f78733086e 0x36f421bcfeb154e 0x33b428c8117027a)))) (q (q (q (w 0x1b447838f3f1cea 0x2d7c2ea8ee70556 0x30d26dec00d1d32 0xae449782470c3a) (w 0x1bbc1ba86b906f2 0x1c443ea89c307e6 0x1e8c62f83c50ede 0x172475087a90f42)) (q (w 0x3dd68398f3f8b4a 0x3dd27bfc34d0aca 0x19744114f75809a 0x2ac5da4f8f936a) (w 0x21a449b8195176b 0x4432e865f12ee 0x6545da8938926f 0x26344bd886b0cc2))) (q (q (w 0x16947c7813d126e 0x15cc2af8e750022 0x3dfc2728f7520e6 0x134086834d1db2) (w 0x1b5c6de8e990d9e 0xbdc44449379b7a 0x10bc2508b409113 0x25de45084c5084e)) (q (w 0x21d25a0c4731775 0x27dc5eb86ef0926 0x28dc3ea89bb0252 0x1e7c3d0886f0e66) (w 0x24f42e48e810f52 0x269c33085a5078a 0x238c47e8991113e 0x18642b2879d01c2))))) (q (q (q (q (w 0x3a6449b84e51dce 0x4a677386d1021a 0x2afc21c8b03095d 0xb9460e893d104e) (w 0x317c1e286610b4a 0x26444c18ee7134e 0xe2408688e311fa 0x27145af8e991dd2)) (q (w 0x10e6094810d126e 0x1d9c17887d51851 0xf141c183f31d3a 0x269c4138a110b4a) (w 0x2d7c08688fd1306 0x50c2af855b0ae6 0x1ef44718ee906ce 0x3f461e8eb904de))) (q (q (w 0x157c6c5855b0a12 0x4a44e281430872 0x4a649b8e99021a 0x1df221cc6d71db1) (w 0x11cc37f44af8dae 0x28dc4fb8bd70116 0x1ea43cf88590e66 0x169447685c91d02)) (q (w 0x142647b89010cc2 0x65c60d8e551739 0x41cc7bf8fad078a 0x197436b88758ba6) (w 0x12bc191850909ca 0x1b3c74c89370872 0xec2508c10d0252 0x21d43888197053a)))) (q (q (q (w 0x172436b87a91efe 0x28444ca85a5078a 0x139425783230a12 0x4a421c86cf021a) (w 0x27120cbce99126e 0x15940cb429d874e 0x24dc094829d09ca 0xb72094ce99021a)) (q (w 0x258a0cbc2f704de 0x1b5c7df429d8252 0x39da094c129053a 0x3c94413429d83ea) (w 0x3f45e543a79002 0x4a436e8ee681fb 0x1312094c1290db2 0x1cac82844399606))) (q (q (w 0x142628c8da9027a 0x27f243ac4cf1661 0xcbc14189378562 0x23dc62f8994865f) (w 0xb94471893d0cc2 0x19c4b18e7f05be 0x3ab40948ee700da 0x10dc4b14a11821a)) (q (w 0x146408b8149027a 0x3ab45088f0719da 0x3b9c5af806d001a 0x142221bc1290baa) (w 0x15cc2728f0719da 0x3403684370aca 0x3b9c2ea8129021a 0x24da21bcead16be)))))) (q (q (q (q (w 0xfcc1d783b106f2 0x1a5c3d4876f0e22 0x169460d85c90bba 0x23f44d38c5f078a) (w 0x258c070818511c6 0x3ab421b879d069a 0x2712284c129021a 0x13945148d8b01f6)) (q (w 0x10dc28485650ae6 0x10de7568129021a 0x10da284c9d70761 0x21aa21bcee70dba) (w 0x3bca28cc8690cba 0x26fc3d449378486 0x10de7748436937f 0x275e03780670dfd))) (q (q (w 0x358a508c6db086d 0x1f92257c4af13ae 0x281c4e68429085a 0xd8434985e506ce) (w 0x3e407980fb0d22 0x13942b286cf095e 0x10dc0948b5f021a 0x3b62257ca110ba6)) (q (w 0x1347df90731e7e 0x22a47c88fe4809b 0x358c43a85248fcb 0x1f947df8ed91d42) (w 0xb7c6bf82e5009a 0x2714033806d1112 0x12bc1c48129069a 0x28445af84370d9e)))) (w 0x4d821a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,846849518089030855946956030024),(38,41210814522697957831507076467802251296),(42,117660227911766),(58,703177750375228977241928114187),(62,58337054090517623562469515),(72,673463562802440916150167601159),(115,58654213782778251633642296189116481565),(117,14564114486),(118,19949416080169151672434694),(126,116010826260627),(129,212523165492200682788326650029407069528578917757329434),(133,7121258451406152687760),(134,16644579511),(148,614087779472378416523222196256),(172,6715331001493094449206),(198,117570471193471488694116358),(203,132503433461929),(204,1825580289944514897476308764278790),(209,475425498197522270584937652257),(220,26599578080260235488075790),(221,878304192523108507),(222,981886983952629915),(223,64080595611984007657504902),(247,702614320642777113),(259,10551947454772330766350),(265,132502292406414),(292,127007485984903),(293,873790146729820294),(294,873792345753075846),(295,873796743799586950),(296,124804368777350),(299,14905419600110310195234),(300,873791246241448070),(301,873793445264703622),(302,873797843311214726),(309,107214464712872),(312,96768365830279),(315,1040455771018895529),(319,1044962121035997319),(320,1035927981128999046),(331,128103306305670),(333,127558852821161),(334,7158160947852472410250),(335,1342130966025822218),(342,1053944578930204810),(347,4612122915974116999197),(357,544755278406032920444406988938),(359,76171182140358783877128334),(385,9187564032778806075537),(392,1378131176279400466),(393,1378133375302656018),(402,837769598330101906),(403,56826413423925238221193362),(404,8929061902373466046630),(405,1089973376620322962),(407,30225248662412552969740306),(409,1116992773347090489),(411,63140865398122214537117884574230708290),(413,103916131229862),(426,7342241038334381252633),(430,8892123369431062618246),(441,11806208973589042167833),(442,11806479223652350337056),(448,16108011616),(451,7121289990348245041297),(463,1121523865060974745),(467,599225849650759114125769637904),(473,13825916982),(474,8966158069548157690003),(479,129206509478033),(483,11585118260682304167978),(485,123617277192009961460531234),(495,1139516820207952017),(499,9334917296341418082460),(508,986375739837407374),(527,14499591248083033849922),(536,9150548929847785488473),(539,614091407983961807728637911072),(540,72846193301955953345216706),(542,1121523315976560841),(549,1040450275608019079),(550,963883583378350214),(551,1035941177416278150),(552,69521130771167260737863874),(559,58639580693327559921909899),(564,435805674616520401644369838214),(567,16309420262),(568,65289669010057027776749704),(572,12175328513094859710474),(574,1085496716772638891),(579,986399931039309878),(580,981897982156300426),(581,8892371089404491858087),(582,1053962173263995018),(588,873792346357121158),(593,111611974123661),(599,5030617007165130481644703551594528),(620,927820695659610193),(626,117660630597718),(635,131955422773392),(636,117112015798416),(640,117570471175457090184601610),(641,1522266157712302098),(642,1117024663345430617),(644,1589803657770385434),(651,981902380739747986),(652,128658296782878),(658,309514329630138468605683433504),(683,68916704763853643288092819),(700,9187568539678377894089),(704,9187505488733100589209),(711,240188176272891670371462545434),(717,986402131136471195),(724,63145348290970494991996903881989120026),(725,1117010367815032890),(730,66196547657538609962229900),(732,9335079443521531822237),(733,569517707998561919609278292118),(735,138553297944732),(736,12987016787981636993041),(743,13356465085861937627178),(745,15705358563),(746,16242229475),(747,16242262243),(751,106115221495968),(764,1044962121573064870),(767,139100301918376),(768,11806461178465904492561),(769,13282160193960348811304),(773,9187573052624927908041),(774,136904701657257),(777,1080992019110232232),(778,1117020816129196200),(779,1053944576916668455),(783,7708172341677700124820318760296474),(785,12214681654),(788,114363102445727),(790,1058472370632253579),(796,940910601039015841510602686524),(799,13429734148749316948012),(801,119861331779735),(805,981871590654828571),(806,824246703410520199),(807,1135039063399415980),(808,1080994218401956011),(809,1135037413930541228),(810,1135039063399211180),(817,1751961834812653646),(822,36574175444400737622622240),(824,9187577559523492823249),(842,66195846712790655993757830),(844,1675405039931916340),(845,7626493056676614216185157385781314),(846,1139547611231748280),(855,1135043461982863572),(856,1135041812513849524),(857,1135043461982617780),(860,206716307021912),(861,36574286156377732283760672),(890,111612242542731),(892,134706416558269),(894,14351864145614343323654),(895,8486466158039661658246),(896,14647012050793696149510),(897,14315123789751604543522),(898,247605539200151558541587791890),(899,11031450212346624032774),(900,15089733908562725388294),(901,15089887040847405711394),(902,3449143),(903,3514655),(904,3547451),(905,37782916774058281973399612),(906,3350797),(907,3481873),(909,76169447916704787734986908),(911,3514649),(912,3547417),(913,113811265994887),(914,3416349),(915,3514653),(916,3547421),(917,3383583),(920,1121530462063755417),(921,3547423),(922,2271889873848535090615370251567138),(923,277331515939561726010775109666),(924,14794739135668052885538),(925,1837530227732693070),(926,3187015),(927,106114013339790),(929,133052785754128),(930,3350827),(931,3186995),(933,29319808829440772280672285),(934,4427745545029807398930),(935,2892087),(937,1292586425543950368),(939,3547447),(941,3383611),(942,3416379),(944,13872496542762679066649),(945,80273610948675),(951,3547457),(952,986402681496125579),(953,2028448957264014187361744988487686),(954,14942313105852063088706),(955,80273610948709),(956,711649014735487006),(957,15052993570294320398402),(958,1053968766440915078),(959,3187019),(961,1121502422705283232),(962,3187027),(963,1801489334609272850),(964,104576031414278396255363103),(965,3383639),(967,3449175),(968,2810167),(970,2842945),(971,2842911),(972,3514715),(974,133050705985670),(978,3514721),(979,1080944184179867760),(981,14462751814677760114728),(983,3383659),(984,623997044324487282614945054891),(987,702641815480746012),(988,1116972981198831736),(989,1053922586415644778),(990,136355079839911),(992,16711983320),(993,7896143326083057901707),(995,2535581004225145997741678519263246),(996,26599578134303431016497166),(999,26296350451642499535708185),(1000,29319808829436374502596625),(1002,3416445),(1003,3579060201952221806617),(1006,1040445877024571527),(1017,75264524556531677361733805),(1029,684627416971264024),(1036,8892357580805304238225),(1039,810742502202212376),(1044,136349643120727),(1047,11585118278274758623261),(1058,7121285486747543805980),(1065,837771247530205330),(1083,819735405792378934),(1085,837749804301860922),(1086,864771402066083904),(1088,114363102224523),(1089,1026919683100868776),(1090,927821796849270862),(1091,86871888756769),(1092,132503433453707),(1094,981864992377716826),(1095,1094492919300546707),(1096,7121253952754528780384),(1097,11806208973589243494429),(1098,3383607),(1099,1085489020191482032),(1100,72845935029523422786298017),(1102,70730683825120790760251596),(1104,8634058125577939419334),(1106,9298244509318241714380),(1108,1135006073687965820),(1114,309514329630138465305336471574),(1129,963872582959571002),(1161,8892326058356624605360),(1162,4612172457219889520669),(1172,9187573055923462799573),(1175,6368924221690545855929420603539496),(1178,927840490828922958),(1179,36557907971070132391120708948521549968),(1185,8043744286519219970071),(1187,72845455256526777952116878),(1188,129204428611723),(1189,623997044361407791257462661287),(1193,1053944579198648486),(1211,614091105900292572028834799814),(1219,435807186068978857755702050950),(1221,1085473624679514269),(1237,15436726385),(1238,1026942225639678146),(1239,8855432564711244300430),(1240,2629919),(1241,1445673074652561430),(1242,1117019161626460249),(1243,11437373169657520209951),(1244,1117024659184681049),(1245,10551947470165694996502),(1246,113813212446865),(1247,1589867979603378208),(1248,19647110820264355939139598),(1249,3449209),(1251,1117012018828288152),(1252,29319808829438023770046493),(1253,8412692696941886718105),(1255,8486484160886587252763),(1256,2892063),(1257,4464580488031405129753),(1258,37782916774043986778587184),(1259,8486466158036507517062),(1260,8855148803293056737310),(1261,100617260548153),(1262,74962256293719262832951494),(1263,972895730972352647),(1264,8523422700980246069390),(1265,68916778559838786648817806),(1266,8412670175645416308881),(1267,68916594069877852527411339),(1268,129205166981262),(1269,8855419025868775497821),(1270,86441553801713007995387935),(1271,708131022280062442320593084447),(1272,8855139778499468304443),(1273,8412683683694915035271),(1274,16108011627),(1275,10551947470165694996494),(1276,86441775180659589822799886),(1277,105563720646689),(1278,30225137972940911122120722),(1279,968374535870169230),(1280,8117288055794293702795),(1281,936862535705477259),(1282,11806479192865622130736),(1283,1135043461982617785),(1284,1099011914909499443),(1285,864778000075071521),(1286,109962371203209),(1287,7084234350619175419937),(1289,10551974489564368805902),(1290,837771247731761298),(1291,1445688469694529562),(1292,1121528814205984944),(1293,127558852821175),(1294,19647258394216945615552526),(1295,1589839395187032124),(1296,968361891486441614),(1297,96768432914471),(1298,113810192195738),(1299,963850593868234838),(1301,819742552953045046),(1302,55314591967526261657600136),(1303,2892097),(1304,1445708812874547232),(1305,1085473625417785504),(1306,106394364519677170971017248),(1307,3383643),(1308,2892123),(1309,27808651491857247890653210),(1310,2580767),(1311,3121499),(1312,29319845686888028321480733),(1313,1134987379708313724),(1314,80273610948704),(1315,6862904954082770862138),(1316,869291496716894365),(1317,1040449725382910154),(1318,127005875372202),(1319,5866722219609308266574),(1320,19647073926779507122053142),(1321,26296202859679909463449626),(1322,1292563883072208918),(1323,1292581477405999126),(1324,3088727),(1325,2547999),(1326,96768634241163),(1327,106114483224733),(1328,11812519951),(1329,127005875388566),(1330,1117010367546597430),(1331,2892119),(1332,1116998272918749241),(1333,932333094467485835),(1334,8523422688884410474673),(1335,113811266027679),(1336,14315123807345938333762),(1337,131955221053470),(1338,87971601793163),(1339,720663362091032723),(1340,842261101920067731),(1341,1139547611231617208),(1342,29319845722916825407553568),(1343,6752183951195412414550),(1344,87421510402187),(1345,102815008735371),(1346,14430003350),(1347,113810125045910),(1348,132504104698040),(1349,716155913233113112),(1350,3416411),(1351,2842967),(1352,1135013220848730224),(1353,1139547611231748312),(1354,132504104640691),(1355,132506654916777),(1356,7084265876919165919265),(1357,131957100101662),(1358,1035945575462789254),(1359,127558852591799),(1360,70730204160228680669446282),(1361,127005875323022),(1362,5050916748228279694518374927663136),(1363,126457662914590),(1364,128656686170142),(1365,1134992872366907451),(1366,1089973374874558525),(1367,12550651934),(1368,12886433856),(1369,15503745190),(1370,15772155968),(1371,475424289308555611706535714849),(1372,66196252509633430609363084),(1373,102816149659787),(1374,15975673079436241494042),(1375,118211795427475),(1376,9150670557827942449320),(1377,16108044391),(1378,134702658117778),(1379,106115154387086),(1380,16711983288),(1381,7084387477404552478753),(1382,132505715417264),(1383,8855414550312466382990),(1384,138553096110173),(1385,8892371093803075444872),(1386,131955691233424),(1387,1116994424628682904),(1388,6494024117452704669832),(1389,76171219020309195453202601),(1390,716158662750707862),(1391,8080646800016091431062),(1392,37783211921949166198521888),(1393,9298010295746184970396),(1394,113808983597127),(1395,1135037413930401964),(1396,869282149794267286),(1397,19647258443769736931311642),(1398,869295895300432032),(1399,87421510336535),(1400,29319845736440270149992480),(1401,455612715245090992391564951686),(1402,9150639008432972570679),(1403,114363102060679),(1404,1053944579265749130),(1405,1116976274834137143),(1406,136355750281322),(1407,76171218835662161023672476),(1408,6863008486290155315225),(1409,8892357580805304344770),(1410,932333094467453063),(1411,9150310227517561577527),(1412,1058466322848465038),(1413,11806780951082884792352),(1414,8892393606303452627088),(1415,1589837195895308344),(1416,7084261359569871495198),(1417,1116999922856960055),(1418,1139539360129310858),(1419,12684992654),(1420,11409891470),(1421,8043645193034236928064),(1422,58336906516558436010918024),(1423,1085497268072218825),(1424,30226318708694410943070226),(1425,1693481561116835896),(1426,1396207697464320022),(1427,14698414144),(1428,12885639232),(1429,1116998270905163831),(1430,932336942758183047),(1431,1040449725315760270),(1432,114363102093451),(1433,7084252354570109820987),(1434,8412710712439907877058),(1435,8412710711340798976150),(1436,114363102478495),(1437,1085485721589465289),(1438,118211594494102),(1439,8855301946026721869968),(1440,113812741693515),(1441,1103501219409182857),(1442,968391031765778567),(1443,1053944578527314058),(1444,5111783787408652626005325860470984),(1445,7969961822627082592394),(1446,1121515066820534441),(1447,129203757498507),(1448,113813011087519),(1449,106115020226720),(1450,74960522106096258303393944),(1451,720663361889640587),(1452,1040455771153162409),(1453,119310837670039),(1454,932353984919879819),(1455,1966310),(1456,136905573990569),(1457,1292586425544015904),(1458,3579078221848289452046),(1459,10551929440923711389721),(1460,133056142303399),(1461,828762948898070675),(1462,27808651491856696322809878),(1463,819754099772031030),(1464,127007620407462),(1465,1292566082363932698),(1466,869291496448458905),(1467,26296202859679909463449614),(1468,11806479192865420607517),(1469,73752592532275843088703636),(1470,1085497268139204777),(1471,1121528813870252208),(1472,1544788004408262688),(1473,29319698144468883111936022),(1474,869298094524833945),(1475,76171219020335037466517712),(1476,69823878671839741628178578),(1477,106115020071065),(1478,129206845071506),(1479,1292586425275514912),(1480,29319698112917294823981070),(1481,1139516820744831129),(1482,10551803340134145040406),(1483,127000640020519),(1484,1040449725517127830),(1485,12765709902292852490266),(1486,29319845736440270149648410),(1487,106114483200145),(1488,87421443293329),(1489,986376289995956366),(1490,5866771764703841624203),(1491,29319698112917294823981078),(1492,26599578080260235488083990),(1493,26599578080272879938953242),(1494,869295894494970001),(1495,1139516820946149533),(1496,66196326490279354777616518),(1497,458091013175300982749267083404),(1499,579421832554398342737652990090),(1500,118761685926023),(1502,114363102478471),(1503,981886983818403975),(1504,69521204589670402503540930),(1505,29319845686869884500393998),(1506,10551929453568162258970),(1507,307044494512725194975226642484),(1508,824256049930616982),(1510,1121523315976634537),(1511,1089973376754573481),(1512,70126220951341723301773506),(1513,1121530463808970968),(1514,1080992019110232231),(1515,12765561280205473407007),(1516,29319845722928921377816598),(1517,106115221528733),(1518,1121530461929537689),(1519,132506990280809),(1520,1040450275608510671),(1521,1121528814205984976),(1522,10551893412126692425745),(1523,11806208971389683367961),(1524,1121530462130938039),(1525,129203757637771),(1526,1094475876803010707),(1527,623997044324487282064988283088),(1528,100615380738099),(1529,114856845130850747745271857),(1530,1860071864429928530),(1531,69521130771167260804972683),(1532,4746653365566915466453483746033858),(1533,873795096142897298),(1534,277331515939597768003812868140),(1535,517249969260297448407461202620828797698114),(1536,720663361621205127),(1537,932345738918355079),(1538,1085473625619144864),(1539,118761685434451),(1540,114857140314817161924935740),(1541,29319845722916825407553565),(1542,972895731106177177),(1543,1085494518957662409),(1544,1085473625686147217),(1545,12987070831177098764368),(1546,132506990485680),(1547,68915893012521213693763723),(1548,62871706699349633019265160),(1550,4464548965583463874585),(1551,127005874790471),(1552,981904030141407378),(1553,1135043461982617789),(1554,29319845686869884500394006),(1555,932346290217672842),(1557,9298244509318174679241),(1558,76171513983568989845381297),(1559,1441253589946695712),(1560,8412710713539151020189),(1561,1085473625417687185),(1562,262473513392650549699564290058),(1563,1121502422705299632),(1564,37782916796576829731733536),(1565,37782916796570231252451357),(1566,8929174493463661822102),(1567,599235825428872510129172832415),(1568,623997044324478254521815269548),(1569,9187505488733838868674),(1570,716158662683549838),(1571,1121502421899804825),(1572,1121523865061171353),(1573,11806479192865622130720),(1574,11806479192865622065184),(1575,1139547610493149365),(1576,3579060207452397232153),(1577,1121529912375042229),(1578,7637668199130385694854),(1579,1121523865061089449),(1580,9335174030111171870889),(1581,65288746528717261354746001),(1582,571996609764109550677930729494),(1583,309514329630174497402702397472),(1584,132506721845329),(1585,5050916748228279694518374927654944),(1586,10551785325735635533849),(1587,53199119357155448965939336),(1588,106115422945453),(1589,932332544577454225),(1590,16108044518),(1591,1044962122311327951),(1592,9039931532844889342146),(1593,7084274891266119106703),(1594,10551929453568162258958),(1595,16242262222),(1596,113808983597131),(1597,1139516820946133137),(1598,1121502422705299616),(1599,36272091504896278249619508),(1600,1026942225639629000),(1601,8855486620551492485288),(1602,1058460275534078091),(1603,1094493471136735379),(1604,9187564043225576104141),(1605,5111783787106199801156788100366530),(1606,1094493471136465043),(1607,1121528812326559913),(1608,136354006221005),(1609,932353985255563403),(1610,1121502422235340957),(1611,58034269170230913495998497),(1612,11806713413031996907552),(1613,851282596369686674),(1614,1085481873164476589),(1615,6752197464743073595422),(1616,7674777867757640859787),(1617,869298093987979421),(1618,75264524655623515225505986),(1619,1085497268072095913),(1620,133606837706953),(1621,27808651491856696255627278),(1622,14020088508101262188604),(1623,113811265994897),(1624,9187564043226314367183),(1625,7379494858986439647366),(1626,1040450275608486035),(1627,1040449725315375251),(1628,74962256293719262833090758),(1629,824246703410593939),(1630,58337349238422802915295372),(1631,27808651550416138681237526),(1632,227808473021290068920909422617),(1633,16926990841650492131713038),(1634,1950089428668301334),(1635,1121523865061171369),(1636,1135041812513890484),(1637,76171514204269013099806900),(1638,1121523863249158325),(1639,932333094467453073),(1640,12765561280206010277917),(1641,116009685147786),(1642,972895730904776839),(1643,128656686366774),(1644,14020088505352482938909),(1645,8412683685340961161351),(1646,309517654212968340240143351840),(1647,114859759342597481028821024),(1648,37781330205425513064038426),(1649,122407096840658888262115334),(1650,29319808829428677921341469),(1651,7121294492848293650486),(1652,96768164503687),(1653,132502560841870),(1655,8117414157133615882380),(1656,8892380109250009637006),(1657,132502762373262),(1658,12214550582),(1659,113813011087499),(1660,1049465169229701254),(1661,1035927981263011974),(1662,7969961801734012715143),(1663,127005405561001),(1664,9150404801458388541468),(1665,1085497266528559277),(1666,869296444452053046),(1667,1094501718279258295),(1668,711654512695975969),(1669,7933036814230610911367),(1670,968388282986668167),(1671,68916852369334729495330955),(1672,475424289308591641050827194401),(1673,941365585442832528),(1674,873796744135131270),(1675,70730646787499309766131846),(1676,8634058125027579256970),(1677,8892308026363848433820),(1678,1053944578527420558),(1679,1026938926433296519),(1680,4462605538603796479458634070392976),(1681,127005942538390),(1682,873778601589293190),(1683,13893132447),(1684,8892127869183204720784),(1685,64987400589598832328958091),(1686,968388282986971275),(1687,16308322400),(1688,11806208973588706598929),(1689,1040445877024710791),(1690,968376734960574611),(1691,968361341193633816),(1692,1040455773166624934),(1693,15369437304),(1694,1062978720112394410),(1695,869291496448450713),(1696,125908511481958),(1697,8412692696942356586638),(1698,1085473625619234989),(1699,8929210533806894891142),(1700,55616380669045303061651592),(1701,1090003057729216529),(1702,824246153117778006),(1703,963870386017198219),(1704,7158165463546727645322),(1705,9298244509316563935374),(1706,1121528813870399654),(1707,1053963823470960778),(1708,70428415458710186940809350),(1709,1035947225669755014),(1710,720663362090942603),(1711,12617969311018801094687),(1712,716156463526002742),(1713,15705358542),(1714,12987070831177165439005),(1715,139104932995265),(1716,1026926829993599118),(1717,68915929924028158407221394),(1718,30409335970446197844160376722505867294),(1719,1026919682899542184),(1720,837768498281513018),(1721,87971601760391),(1722,87971601784967),(1723,986376289995923603),(1724,12483117114),(1725,810742502202261534),(1726,864790096045736000),(1728,864778549428609088),(1729,9298244509318241452204),(1730,873797844183695503),(1731,8892204436974610931858),(1732,36574286124867380446691360),(1734,1135024762164027481),(1735,1094503917571063974),(1736,1094503917638443174),(1737,128655344214185),(1738,87421443252359),(1739,127008760971335),(1740,995415378779332754),(1741,65289410570967669760229511),(1742,837764649587949706),(1743,475424289308596144650454564897),(1744,87421510402183),(1745,1080977169931051089),(1746,1121502421899878560),(1747,100616723611783),(1749,623994928445985477490598428826),(1750,864778000343506977),(1751,981886983817895994),(1752,968361891486474387),(1753,73450730012249808406995078),(1754,87420973473808),(1755,118208171556999),(1756,118209782366343),(1757,9187505475537685807239),(1759,435806883542358030672054009992),(1760,55617118610871343442477204),(1761,1121523863517569184),(1762,752189109372567687),(1763,127005405331591),(1764,11812397191),(1765,55314223010125689078906904),(1766,9298276025712023183453),(1767,5111783787408652625982233968566452),(1768,828762948696940715),(1769,65289410570967669760229521),(1770,1139516821147680944),(1771,1139547609419653289),(1772,16979836958),(1773,12765628834750780792858),(1774,8357145076113027251948350610014240),(1775,9298140884736309698590),(1776,8043694749126906568850),(1777,1058466322915647630),(1778,106115221553185),(1779,16107421726),(1780,1121529913515687966),(1781,9187564022332975931565),(1782,38884584378153020884084269259488247942),(1783,76473561164692741804105885),(1784,1121502422369714342),(1785,118761685573767),(1786,1117024664621293736),(1787,8634125667475641434281),(1788,103915661402278),(1789,1121523865061171383),(1790,136353804386393),(1791,8597218681173321253006),(1792,8080547694432385982598),(1793,1103483076057931942),(1794,7932924208293585436702),(1795,70428415467721786926940354),(1796,1053959970750283865),(1797,133051108237399),(1798,139101174431917),(1799,11812520075),(1800,15771877406),(1801,8633724806971932811345),(1802,7121294485151041167390),(1803,8929075413172348158118),(1804,15637749902),(1805,8634058125027780444298),(1806,9298280541963685331113),(1807,10551785325185745502233),(1808,136904567341208),(1809,6161928673233353097294),(1810,2711851),(1811,896308694488260742),(1812,7121262966551994310710),(1813,616555801939071663091001532552),(1814,69289822828910869351608530264234631194),(1815,8929061901821495361671),(1816,119311374590104),(1817,74960522106096258035064984),(1818,128106460790951),(1819,56825306493165181198278796),(1820,76472970675218252064719016),(1821,1089976673543921697),(1822,8966158051954092548265),(1823,7600923336364719194145),(1824,130305752514731),(1825,1067481767030948006),(1826,10603937822),(1827,869298094457921712),(1828,1085495067438088337),(1829,623996742093032377854448730280),(1830,601696894284350885131875041344),(1831,475395574663711342685961060374),(1832,16175112368),(1833,981891933634019483),(1835,16241877116),(1836,11585118260681968443421),(1837,1040438179503988905),(1838,101167351849095),(1839,824246703410618515),(1840,9187577558970179969191),(1841,8486367051903113371681),(1842,1094475325906346131),(1843,4746653365566915461945481910894726),(1844,69521130766643865874161798),(1845,9187577558970179969174),(1846,7084252339176946802713),(1847,873795095136190603),(1848,16242204843),(1849,114363102445713),(1851,7158160946752423837834),(1852,113809252540446),(1853,12987070831177367224352),(1854,564559297457987292908827525254),(1855,8671005660219421343883),(1857,72543556027690973073178768),(1858,9187577554575019221164),(1859,8966135550450710519986),(1860,9298023757610624966720),(1861,129204428841126),(1862,74962366951659658565591218),(1863,711652309847171095),(1864,72845492303137862524829848),(1865,963885233048445062),(1866,8412584596256037666984),(1867,12482986042),(1869,11437373169657520111647),(1870,133052987965608),(1871,124806650757288),(1872,128658297061440),(1873,8412557571359201657000),(1874,1026919682631073959),(1875,8412526040113757872262),(1876,1135041812513841332),(1877,1089990967061094493),(1879,896317493198766215),(1880,68915671629080378624761991),(1881,65591568229887283272237190),(1882,623997043402050974995499638963),(1883,6936818046012461760659),(1884,968375087236792467),(1885,127005942538418),(1886,69823878640316744065187990),(1887,711652313672720417),(1888,9187568552321285021865),(1889,127006546411689),(1890,10604068894),(1891,9298280542513306992820),(1892,1121521114201645228),(1893,39881018406481879554240489490697412630),(1894,9150634513636217192607),(1895,1053941280395296874),(1896,1026919682631098536),(1897,981870484633411611),(1898,86446239585456102966550542),(1899,1139543212782157992),(1900,128658297012282),(1901,981897975645864011),(1902,72846193301957052722593937),(1903,264946977058585753522872246294),(1904,963870386016215063),(1905,8486322025806873845894),(1906,69520392784293677667336326),(1907,16242262246),(1908,16980525286),(1909,68916815309192502525001821),(1910,1089956878240948315),(1911,98967590600800),(1912,702645114417979425),(1913,544755279439118145865691332752),(1914,711654509138894875),(1915,8633913992795328405639),(1916,6862891406993494630427),(1917,79167052046361),(1918,477896845173195353846318374943),(1919,12987052816778924785689),(1920,1035926881885814886),(1921,10551803352778528759833),(1922,869298093987979409),(1923,132502560841867),(1924,11806208974138932191257),(1925,5111707026057354508643886771110033),(1926,792357796103220073476047437872),(1927,106115489857681),(1928,132502560956561),(1929,20771215915288153484462606280588328994),(1930,1121529912375124149),(1931,1085495067438227601),(1932,36272091504896278249619513),(1933,123315045737123898500644930),(1934,828762947891437703),(1935,932347937874485393),(1936,1040445877024596103),(1937,87971601793169),(1939,12987070831177367158816),(1940,113811266027659),(1941,20771215915288153484462596383238602758),(1942,8634008573884658434183),(1943,87421711687819),(1944,1121530463808970936),(1945,56826044448500371395133588),(1946,11806713413031996907576),(1947,106390084321065885076029457),(1948,1049465169229701263),(1949,12765583798204147130397),(1950,188022327369750),(1952,15237573608169932406810),(1953,626472924550663518751311913154),(1954,1139543212648169648),(1955,7896026205551489368087),(1956,11806208971389213605905),(1957,113810863366283),(1958,66497856824778177679360139),(1959,133604488495134),(1960,133601132625948),(1961,1121528813870096557),(1962,537320986753730234229943689230),(1963,113810863341703),(1964,131956025942106),(1965,16107815019),(1966,7140032177226632345236223594078240),(1967,9187577548526832779416),(1968,95119165497486),(1969,128658296766492),(1970,128653061644312),(1971,100616656527502),(1972,1139547609419391129),(1973,1139543210835968173),(1974,9150404794861318774800),(1975,7158165463545855164550),(1976,9298140877039728304144),(1977,8043708243427744768027),(1979,1121528813870317752),(1980,15571148995),(1981,76167713706561583562072155),(1982,53198971783200660266270860),(1984,981886983952621703),(1985,72845418363038630533013646),(1986,6863008500583537827867),(1987,66498483964537087903039633),(1988,1139547609419653304),(1989,321263112565330333312722423503567937839244),(1990,55617266144289887205113992),(1992,1094492919233421465),(1993,62870046285209169762017416),(1994,8634004053787322966044),(1995,702640713217089569),(1997,1121529912375025817),(1998,113643491624268673533354039),(1999,8154420235271450837128),(2000,5903674260600472608903),(2001,9150512902143969075257),(2002,810742502202245148),(2003,1080962878159519856),(2004,7600761173241754034209),(2005,9298244509318241558704),(2006,9298212975316300472413),(2007,1121529913448792245),(2010,1085495066498539680),(2012,1026919682966642856),(2013,6862891410292029530143),(2014,8633945489401927565418),(2015,128658297274458),(2016,564558995374124356240726499467),(2017,869298093987930257),(2018,71334740848004539675189385),(2019,1085473625417654417),(2020,10551974491763392094230),(2022,309514329630138465305269288977),(2023,8855301930079440609313),(2024,864774697848676383),(2025,711652310518341665),(2026,981883686357368922),(2027,711654513232846881),(2028,9150512885652569923662),(2029,9150566947541339070491),(2030,9150422813660022513722),(2031,871584748658467005220858331168),(2032,869298093786652817),(2033,810742502202146832),(2035,9298275991627162722397),(2036,15436726368),(2038,9298239962829606887517),(2039,343045836346250684676050210574561551048726),(2040,9298122867041077305433),(2041,596758433196655324194147631256),(2042,1121502421430018193),(2044,7600761203479598972961),(2045,8855139800492855271457),(2046,8929075414271926919334),(2047,465519862336850895076083253388),(2048,869295894763380881),(2049,14698528846),(2050,6789212565475876470904),(2051,1085495066498629805),(2052,8929093430318898413725),(2053,8043649714780571410522),(2054,1085473625686122641),(2056,1085481873164558512),(2057,596757829619378413292138127536),(2059,1135028616763703505),(2060,1117012018358452376),(2063,8412584596254762442891),(2064,1089984369185792081),(2065,1089977225380847784),(2066,127008962789574),(2068,1040450275608486038),(2069,8412692695292820635790),(2070,69823878775441777262977166),(2071,76171219020334484220641449),(2072,9298244509318174482601),(2073,596757829139718026981033951408),(2075,8929093420972781052057),(2076,8966090515552203628697),(2077,8855401009271242760281),(2078,86446239585456102966550550),(2079,869295894494912657),(2080,932333094467510411),(2081,7896044216647773003834),(2082,7895909108658951888924),(2083,986376289995833483),(2084,986376289995858059),(2085,4746470122329664754961400484814880),(2086,8043618171440365453455),(2087,986388934446801043),(2089,720663362091008139),(2090,7158160953350030549130),(2091,932332544376094859),(2092,8929066392227318677638),(2093,1067478468093370536),(2094,8929093425371431665809),(2095,86441406101644783734988825),(2096,5866771760855215292512),(2097,7121271974300937879709),(2099,127005942538416),(2100,16242311398),(2101,16108011726),(2103,136355147202680),(2105,138554170458236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x321c1c4ce8d1d71 0x12bc02680f901f6 0x1b642e984370252 0x13621b86d7086e) (w 0x4a611482270fbd 0x80c688813516ae 0x38ea257ce3b086f 0x1e7410184af03f6)) (q (w 0x38ea257c10d009a 0x80c08684af1976 0x35b443e44af809a 0x79465d81fb086e) (w 0x85c6be44378406 0x8841138dca8fcb 0x80c0338d9f03fe 0x21324e2c79d10eb))) (q (q (w 0x27140cd88fd0442 0x2716257810d009a 0x68e6d681a70345 0x13408689c51c75) (w 0x68411087b6938b 0x413c21b887510fa 0x69464b49cd8406 0x1b3c6c14a118352)) (q (w 0xa8c02386151c76 0x2224783894915b2 0x27ec17e8a0b0406 0x185433e4a29821a) (w 0x76c2de8427094a 0x3c2c1f48081059a 0xd84286826f0706 0x1b6c19180ff06ca)))) (q (q (q (w 0x4bc08384af0d9e 0x36b417e8a29192e 0x43421b8a0b13f6 0x10de5af804d0406) (w 0x3e5c41a821f0fd5 0x66c0ff80a1095f 0x80c43a8ab701e6 0x28a67378c9690eb)) (q (w 0x33aa55bc0471539 0x198415288ed014a 0x3e0a5abcd7d1d42 0x85c6bd8aa7014a) (w 0xd84137838316ae 0x28a407c80f306ca 0x398c0d182fd1ca6 0x21d450589fb1b5a))) (q (q (w 0x134101810d086e 0x85c47a41a396be 0x11c76e443790ce 0x25c56c85b501b6) (w 0xbf40088f0700f6 0x145419180fe8b6b 0x325c0978107138a 0x282c1018b5f0b6a)) (q (w 0x273421b8dad13f6 0x2844086804d0346 0x1340d189cd1b5a 0x68e4d2804d821a) (w 0x1344c9865d15f9 0x2fc41d741a38346 0x14563b6875f07e6 0x3cb22daca171a61))))) (q (q (q (q (w 0x175c2fd486784f2 0x271636d895090eb 0x132a4e6c0b318a9 0x29740074a1180d6) (w 0xc647434a179ad2 0x297636989a69453 0x2b6620a84170989 0x2bf620c84150aa9)) (q (w 0x2d5e2f085e30cf1 0x32e25dac6530cfd 0x94469c4bbba04a 0x2f2e2228cb51696) (w 0x3d1a5f8c1670299 0x30a61a98c1b9d1e 0x2f2a62ac1171731 0x32d64ef8a4b090a))) (q (q (w 0x300265cc36f1189 0x5046464c01828e 0x2c160998b04991b 0x1b141b3869315c1) (w 0x2bb41924cbb8d9a 0x14e43484a15942a 0x271402a4aed8a5a 0x6b40d887a680ab)) (q (w 0x33b624684cc938b 0x213a67ec14719f9 0x2cac4564d118792 0x34541288aec9657) (w 0x3d6c32d89969a63 0x1d6c3b283f29adb 0x38d45a54d7f8762 0x362e721867e9697)))) (q (q (q (w 0x367e018802d0ab5 0x1a142ad8bf10d91 0x1b3c5f78bc1089e 0xd925f8cb570dae) (w 0x15642ad868f0f7a 0x221476f888c9b53 0x45c0a587790f76 0x1a3c6f983649b7b)) (q (w 0x15046de855914fe 0x164253fcc870dae 0x36f64dd8797032a 0xbc463f832d1269) (w 0xb9462f85710ada 0x12ac1b3867f15c2 0x16f4364848f094a 0x1844703852d0d0a))) (q (q (w 0x307449f8cbb18c6 0x24c44768817078a 0x1b3c2cf89331206 0x372e1e28c1c9977) (w 0x25b447c899b1046 0x394e0a48da89c77 0x1b5c72ac65f1c75 0x156c6cf844e9ceb)) (q (w 0x358a740c14913fe 0x2d5c73a8e8797de 0x8ac65d86d70b3e 0x80c36785bf045e) (w 0x3ab627c90169d33 0x1b3c2df822d1d32 0x7ec27e8bf49d33 0xfcc09b8c0d0eca)))))) (q (q (q (q (q (w 0x8a41e28fa31976 0x24cc49887f111da 0x1eea5face990b3e 0x144c6cf819d0cbe) (w 0x4dc60681ff03f6 0x3cd433f4edd8dae 0x1c4c3cd86370ede 0x2812389c3c50b1a)) (q (w 0xf143b287d317e6 0x3b7676e8e5497e7 0x16fc2cf8e5317ea 0x1b5c5ab8b871d32) (w 0x334c5a34bf58d9e 0x117e6c2845f03fe 0xd940ce8df30495 0x16ea6c2c1491d02))) (q (q (w 0x117c6c283a1026e 0x144c34786850d92 0x2fbc308860f1c0e 0x3a642df86db17ea) (w 0x1b5c3678b57170e 0x194c17d867e88bf 0x16fc22f85bb9316 0x117e36b86cf1d32)) (q (w 0x307469b8ba1102d 0x24cc476893f078a 0x3cbc36b8edd0d1f 0x262c1848bb497eb) (w 0x1c4e23b8712976b 0x117c5da8e8717e9 0x16fc36b859f16ae 0x34c222fce990d9e)))) (q (q (q (w 0x14b479785590282 0x117c25285bd09f2 0x1b3c2df8e9919fa 0x2fd632f899c88bf) (w 0x1b5c22f8cfd9282 0x18845eb445f8d9e 0x3e8c5f98d7f146e 0xf1449881951272)) (q (w 0x34c65ab859f1d0e 0x4f481c83911b51 0x217c69888ec9b0b 0x2f943958bf29a63) (w 0x266c3fe819506de 0x197c43588c111f2 0x394e32f895e97e7 0x367c5a34bf397e6))) (q (q (w 0x144c5f880051be6 0x2fcc5f7860f1c0e 0x2d5c5c38d851a62 0x80c36d86d70b3e) (w 0x37ce22f82430d9e 0x36f45f784fd1c0d 0x36f6498859f1fde 0x22cc3428be90219)) (q (w 0x36f408b811b0ab2 0x1b6c499885f102e 0x1b3c5ab8b8708be 0x33044324dbd8dae) (w 0x22e44b6881d1db6 0x1ff40ca8be49983 0x1ea4399865f10d6 0x33067298cc11fbe))))) (q (q (q (q (w 0x1a142de88990d91 0x2e1c5f78e070a5a 0x226636b86cf16ae 0x36f444c810d1981) (w 0x167c1018df30472 0x1b3c756845f0b7e 0x3a1c5f948998dae 0x3ab45ab859f1a62)) (q (w 0x372c4044bf393f6 0x3306432885910e2 0x1fca6decd851ce9 0x3c29687f385e2) (w 0x2fbc3088c531c0e 0x29fc6c28cbb1b7a 0x117c2cf89fb17e6 0x1b3c7568b57170e))) (q (q (w 0x3bec4324bf38dae 0x3bba6decebf103a 0x16ec5f94df39dfa 0x1b3c75685bf1132) (w 0x1b5c3678cfd0dae 0x367c1568cea8b77 0x14b45f88303000a 0x2fbc3078e070a26)) (q (w 0x1b6c2cf82371caa 0x117c69885bb0b7e 0x1b5c3678b57170e 0x19c14b80d69133) (w 0xd047858f810386 0x1b2425683a10686 0x144c29686850b7a 0x39545f786111c0e)))) (q (q (q (w 0x16ec2df86db0b3e 0x2d5c5c3845f1a62 0xa5e44c86d70d9e 0x3c1c17e8b4b05b9) (w 0xf141b78d7f0532 0x197c46088f91336 0x1b5c7a78e53032a 0x3b3c3898fd49133)) (q (w 0x1b241b383971afa 0x13f429686850606 0x22645f786111c0e 0x2d5c5c38d31052e) (w 0x16ec22f86d70b3e 0x22d449842978d9e 0x22d44b646859266 0x3d3c3428e531dbe))) (q (q (w 0x16f42968559022e 0x167c14b84cf094a 0xa5e367845f0dae 0x23e2342ce3f1265) (w 0x197c389c96d042e 0x226634286d71e9e 0xc0a14bc45f052e 0x381c6bd8b4b8a5a)) (q (w 0x33045f7861118a6 0x2d5c5c38d850b3e 0x206a5f8c6d70d9e 0x255c4b288f11b96) (w 0x36a471d81171dbe 0x3a5f9cd850dae 0x18446298e071696 0x29fc65d8bf317de))))))) (q (q (q (q (q (q (w 0x2d5c5c38d850b3e 0xa5c5f886d70d9e 0x207253fc45f0b76 0x29fc50588f3041e) (w 0x2d5c5c38d8517e2 0x16ec22f86d70d9e 0x1a1465d4a7f852e 0x4f45e98e3b0cbe)) (q (w 0x14b429c85591782 0x29fc25284f30b7a 0x1b5c367859f052e 0x6fa14bc5bb08be) (w 0x305444184a515da 0x4c0048e9f001e 0x194c6c18295176a 0x30cc11d8e5116a6))) (q (q (w 0x1b5c3678309173e 0x16f417e889689e7 0x15642e5852d099e 0x2db451b81170f3e) (w 0x240423b821717ae 0x21cc4ce894112ce 0x16ec279829712ea 0x16fc36b859f08be)) (q (w 0x3d6c49c42978d9e 0x13ce7ac895e88bf 0x24cc47682290fe1 0x29fe32b896c8b77) (w 0x195c47d4aed92de 0x2e1e11487fc9697 0x1b5c22fcd6d08bd 0x1c4e389886a976b)))) (q (q (q (w 0x29d214bc2971769 0x2f064428bb5833a 0x237a3c1c3d90f05 0x2fc64688bef8cbe) (w 0xa5e36d86d7052e 0x2fce697865f1265 0x216265dc65f12d9 0x81641a8811040a)) (q (w 0x28ea660c20f100d 0x11de23b818b0792 0x3cbc40b857d0d1d 0x23b462f85bb044e) (w 0x1b3c2af89411262 0x197c47c468f85ca 0x1ea43b78c4d1a5f 0x34c62af859f0b92))) (q (q (w 0x7fc0fd819b1531 0x208a6bfc203026e 0x161a6c2c8f9044e 0x16fc6988d7f1d0e) (w 0x16f4252842f084e 0xb943478bf50a66 0x16fc36b859f1226 0xa5c29985bd094a)) (q (w 0x2f02217c6cf17e6 0x34dc6ca81fb0336 0x16ec1138f2f102e 0x1f643d285c90406) (w 0x250447683c50c72 0x1b5c2cf842f1ada 0x2fcc14b85bf0abe 0x1a1462f442f8d9e))))) (q (q (q (q (w 0x16ee4a0893111da 0x23c447c878910b1 0x1e7c3b78a37189a 0x1b5c44c85c90f52) (w 0x1b3c2af82e50b76 0x244c17285bb17ea 0x12942af86d70b3e 0x2fcc14b85330b7a)) (q (w 0x1b5c22f842f0d9e 0x129417d8912885f 0xa5c29986cf0b7a 0xa5e36b845f085e) (w 0xa5c46886d717dd 0xdc462e42978db6 0x109421185bc885f 0x26ca14bc6cf052e))) (q (q (w 0x16f22ddcf090236 0x25b22dec4270852 0x1a845e94639970e 0x207411187f68d1f) (w 0xc1c6d241298252 0x1e2669788ec8447 0x22664af865f1261 0x19fc30886451af5)) (q (w 0xd9c60449138d02 0x225e25288969367 0x2e1e476866111ed 0x1eea5e0c61118ad) (w 0x3d44294bef9e5e 0xe6c5a68da490a7 0x2fce1048cc0969b 0x27ca2efc3990bbd)))) (q (q (q (w 0x36144b64bf58886 0x210410488649813 0x24ca104cdad11e6 0x29540f44c579976) (w 0x41c098817a94ab 0x4a450788f298bb 0x80c7878dbc941f 0x330677a83ae9977)) (q (w 0x23b2698c23b1e1d 0x27c447d4d379f52 0x202410c882c93e3 0x40ba102c20517e6) (w 0x9f46744bf384be 0x35fe0b081d899d3 0x25ba69bcd371265 0x21526c2c84b0442))) (q (q (w 0x8026d2c8b9042e 0xd82639c1fb18e6 0x197c4cd4da98c86 0x12d45e14dad927e) (w 0x12e42e544bb8976 0x28dc399879f03d6 0x12ee25d85930f36 0xd4c172808b1445)) (q (w 0x1ccc3ab83f703da 0x50c1264a238ede 0x2baa5e1c3651b72 0x348c1b28367061a) (w 0xb46d34aeb84f6 0x36e654685929b4f 0x390a6e5c73303d1 0x331a703c26d0c8a)))))) (q (q (q (q (q (w 0x18441cd8ccb0c22 0x2152663cd6704c2 0x401260dcee11836 0x36a43484ccb8632) (w 0x38ee01b8eae9b53 0x37b422880051aad 0x28ee0c58a3a9aaf 0x211a6f6c02f0501)) (q (w 0x208446e88690f9e 0x1cb454685908f9f 0xe6c1ca8d6e9c7f 0xb7479c82de8737) (w 0x7a44dd8ef89ca7 0x39d623d8a4a9cab 0x76a740cd9f1795 0x15c43bd4e8780f6))) (q (q (w 0x1b4c4b14e998ada 0x258c1168ba29d5b 0x3abe2d985a5109a 0x312a76dc5b312e1) (w 0x313276ec9f71362 0x380c3644ee18eca 0x1b744b14e03870a 0x351a77dc18b1df3)) (q (w 0x33523eec4c90fba 0x183c6384cd58296 0x7aa638c6cd0d92 0x4643844d47830e) (w 0x2f3e1478bce9e13 0x2002792c7a50b99 0x1c45974f3585fa 0x14006814e9e73)))) (q (q (q (w 0x147c07787729e7f 0x149c071877281df 0x14462888b988a3f 0x2dfa293c6a717a5) (w 0x26923b9cbe30592 0x191450c4f47954a 0x3d6e81489509eb3 0x7a27bac6d1134d)) (q (w 0x38e08c815b01c6 0x4660fd819b0f39 0x1e725d2cba51b2a 0x20027bfc09b012a) (w 0x8844268229174a 0x85c4378227104e 0x3cbc3ce4ba58406 0x20045d2812d0266))) (q (q (w 0x8a44378827109a 0x2e9610b82270442 0x1e727c7c2031769 0x26427ccc133025a) (w 0x267c32c86d110ea 0x3abc4d383e11822 0x209c11288010406 0x78c0678f2090eb)) (q (w 0x2d5432c83431322 0x2ebc1ef8dbb0812 0xf7e608899f1306 0x3bfc2398f410f3d) (w 0x264479084cf099a 0x2ebe32d893d0cb2 0x3fd47f08c951d39 0xf7c4d38baf134a))))) (q (q (q (q (w 0x30444cf865b127a 0x2e8c0c28963104e 0x2c7474e43df83fa 0x2c761ee83d903a2) (w 0xf7c0e982f901a9 0x9c01a8875163a 0x1e740fe81450066 0x2e9447e82031efe)) (q (w 0x3e6441382251002 0x3cc79141d39f1e 0x209c112880103a6 0x74e1018f8f1f32) (w 0xf7e1848bb31f8d 0x7f403682f905bd 0x209c4008f99012a 0x74c426821b043e))) (q (q (w 0x74e5d288fd0406 0x1d0c06a816b0815 0x417243ac80111fa 0x58408780d52002) (w 0x19c43a4ba382be 0x21d6400882700f6 0x60c5d7c3931d39 0x78c4d682ff060a)) (q (w 0x260c5d180d701aa 0x21140e14bb3924a 0x31ec35748458b12 0x6ac195834b0a6a) (w 0x38ac0c1884512c6 0x24941828e9d0726 0x7340418081163a 0xe645d741ab909a)))) (q (q (q (w 0x2040d584030657 0x4e40138b1d1766 0x3cc43a879d005a 0x2134400882711fa) (w 0x6ae195840a804f 0x1abe42682f90102 0xf6474e83051ef9 0x1abc5d181d907ba)) (q (w 0x26b40c146af909a 0x43c65e484583b6 0x6ac06183051d3a 0xf746bf90008357) (w 0x9c35781ab0102 0x82c4138801109a 0x74c4378211042a 0x9e5d288fd0406))) (q (q (w 0x13b40d5c65b1279 0x129440c8433133e 0x76429d817101be 0x2041ee900103be) (w 0x74e492898305fe 0xcac0878bad1d39 0x11480444ed83a6 0xcac276817903b2)) (q (w 0xe1c74e44ed83a6 0xcac08781d7070f 0x3348318e9c8d5f 0x13b43578179008a) (w 0x200442681d30656 0x7ec43782150416 0x9c5d288fd0406 0x5e4022903683a7)))))))) (q (q (q (q (q (q (q (w 0x43c1c344ed8656 0xe1e19584ed039e 0x13b60bd89ad01bd 0x20044268b9f070d) (w 0x23f410182150416 0xe1e0e98027174a 0x19c0cd80ad0f39 0x196c4cf46af83fe)) (q (w 0x87c5d0880090eb 0xe1c43786af109a 0x74e013820303a6 0x7ec0cd8f7f03fd) (w 0x86c4378801109a 0x74c4138211044a 0x78a013c203004e 0x37ec08641d3819e))) (q (q (w 0x1abe36f88e2870f 0x258a58ec0a719e5 0x2647c94ba3832a 0x2ebe0068e6e974b) (w 0x2ece03d819d03b5 0x3a72013c02712e1 0x11b40254c118706 0x31ee11981fa8097)) (q (w 0x3256397870d1d35 0x27a265ec5a50b19 0x2ac1274d7f84f2 0x13326fdcf571b77) (w 0x299c2a44e2b9542 0x3abe13d85fa9cdf 0x21f277fc0d309f5 0x16527a0c1470282)))) (q (q (q (w 0x2473e4f7d8f2e 0xa946794e7d801e 0x220458a4f7f9cfa 0x140558e68962b) (w 0x183c5fc4e69855a 0x19fc5bf86810c8e 0x355a5fccad91e8a 0x19cc36086fb0da2)) (q (w 0x2fe456c860f0c0a 0x355e1728a6e97f3 0x1ca647cc8f0d99 0x120c59888810156) (w 0x3e4e3028f7880e7 0xaee15d82b50761 0x2422199c3331655 0x1b4448e490995fa))) (q (q (w 0x2f3462c85d69657 0x27da5e6c6111526 0x1bea62cc1951efa 0xbc450c4fa98ce2) (w 0x1aa45e689350c92 0x10f40df464997a6 0x4c00780090c8e 0x2c0c3b98be31d3e)) (q (w 0x2f342f286a90c92 0x2f4c29386051ef2 0x19e437886c4837f 0x10f43088ed6887b) (w 0x10f430885fe8a4f 0x17fc178867e8bff 0x19cc6c545278a4e 0x184414086d50c82))))) (q (q (q (q (w 0x149c35486c9070a 0x22c5a345ff887a 0x1d943958ed51a5a 0x81476c8ea107ee) (w 0x2cc5a342059bb2 0xb942dc82051a5a 0x17fc33f86fb0da2 0x18445fc89df0502)) (q (w 0x1b4c1c283671ed2 0x149c35486c90682 0x1b545ab843d0c1e 0x10f60548770840b) (w 0x81656c81bf0409 0x149e48c865d1655 0x1e942ffc5cb12e1 0xfcc47e46498eda))) (q (q (w 0x133c36786490de3 0xef410284ef13f6 0x2cae1f28e9c8ee3 0xf9c1338f891605) (w 0xd9c53d85271656 0xf9e0df82050ee2 0x23cc46b88931081 0x1bc455688fc8ee3)) (q (w 0x1b54364864906ce 0x99c58186cf0d4e 0x149c27789fb099e 0xf0c6178a7a8c93) (w 0x1dbc36a8d711d3a 0x3bbc7d285cb0f52 0x27ec26786491afa 0x1a9c7d4464989de)))) (q (q (q (w 0x1a9e2758b030b72 0x149c1f386490f82 0x2c0a1f3c1bf040a 0x149c1f382631bae) (w 0x23521f3c1bf040a 0xd0436446499caa 0x40f432446f18d52 0x1ea439986d50c93)) (q (w 0x306a595c4cf0b96 0x25c259bc117166e 0xe5c1c28b371656 0x1b4c7d486c90a5a) (w 0x2c0c37886cf0d4e 0xf9c13486a91bb2 0x6fc29384ef13f6 0x17947a143e7840a))) (q (q (w 0xb1472986c48a5b 0x3b3a2f2ceeb057e 0x17941f28f010cba 0x1b4c1a08b610da2) (w 0x149c2968fa90d92 0xfcc58d45e58b3e 0x22c58b46a78ee2 0x218a378c72b1daa)) (q (w 0x1bc441688650b4e 0xf946d786a70eca 0x1b4c36786d51d3a 0x13bc4fd85e51782) (w 0x1b241a08367077a 0x167c293852d1f52 0x8140df83e70f82 0x149e32e896c87cf)))))) (q (q (q (q (q (w 0x38d42f2c0051c55 0x1b1433b82e119f2 0x1b440598d270a5a 0x9140ff46a78da6) (w 0x35bc1ac8def0de3 0x13ac27780b305c2 0x19dc3388bc10f82 0x1b241c883850d8a)) (q (w 0x543be46718d4e 0x19c4353c00b0022 0x1a9c29646718da2 0x8141f386d10ce2) (w 0x1b3c49e41bf837e 0x83c2dd41bf837e 0x2f4422e85f2840b 0x14b67d188ec87cf))) (q (q (w 0xa7a2ddc3711645 0x3d82338c4791c4a 0x83c5b346a7854a 0x9bc70780b48ee3) (w 0x62470f47c1958e 0x2c8e277867e9637 0x2cae33b85ed05b9 0x2cde04e803f01b9)) (q (w 0xc9a5b0cb751d29 0x4e45164b679716 0x1d1c1894a2d8082 0x1d1e30486808627) (w 0x3eba5e6c3411999 0xc42264bd1872a 0xb7c6f682dc8063 0x2fe627185ca889b)))) (q (q (q (w 0x3d5a617c5a70b25 0x130c2fb4ccd84fa 0x1cd26d7c2e10d02 0x11740184735850a) (w 0x9cc3a382e10bee 0x1ef417040318c12 0x1aea3dec0b31a32 0x19fc33c82e50bfa)) (q (w 0x3cc46648f768d77 0x14fe2df853e9993 0x164a2dfc2d70995 0x35926ebc6ef0c36) (w 0xe4c5444dd9961e 0x15842b1877a9bdb 0x101c1478fb88ef7 0xf0c2da4def8812))) (q (q (w 0x16d60c58c2e8787 0x29c2617c15903f5 0x164270fc4dd09c2 0x16b44244c07980e) (w 0xdbc4654e25933a 0x6244244ed791ca 0x21bc0138c749dd7 0x6544704f01918a)) (q (w 0x3f444794f4392c2 0x2cbc33b86f49ec3 0x29c0a48d2d18de 0x31f4616840a8deb) (w 0x28f472c4c2d8716 0x33fe17b8cfe9cb3 0x37fa7b4c26f1d29 0x3e260598b3100da))))) (q (q (q (q (w 0x18b46ac82a71cd1 0x309c0028f8913fe 0x99413080b3070a 0x1d942e68b0a9f13) (w 0x2c2e3aa88950f4a 0x3e8e0368d4f150d 0x184a232c46509f5 0x373c363826108d6)) (q (w 0x12f625e854889f7 0x6545b68b411849 0x3ea64f089509683 0x3dda7d7c1170116) (w 0xdbc41389a50b02 0x24944c1836706da 0x45c0958fa89f63 0x195c4cc4fb39306))) (q (q (w 0x306624e8c189f6f 0x151a6e9c2371ba5 0x46c4e04fc794ce 0x2cc7804fcb86da) (w 0xdb41078cc29fa3 0x5f42368b349fab 0x34c0e94b3582f2 0x3f7e21a8b8283a7)) (q (w 0xc8476382931c1d 0x3f861ad8357062a 0x2ac66486df08bd 0x10a42358eb49993) (w 0xc541908ec70c26 0x220a7f2c3571d6b 0x3f9416e82f11592 0xc541908fe11992)))) (q (q (q (w 0x3326153835b06ae 0xb747f0c2f11105 0x1e720cbc315032e 0xb8a18fc31f0642) (w 0x84441043b98772 0x3d827f2c86912d6 0x282c40e8865041e 0x1f7e2b387de9417)) (q (w 0xd5c72e835b0771 0xa9c0cb431f863e 0x310c2c0814e832f 0xd5c56481969ec3) (w 0x26420cbc35b063e 0xa9c1714feb8cc2 0x40ec4b74fef8152 0xb6c1498eb49fef))) (q (q (w 0xc847638cc91546 0x65c1ad8357062a 0x21920cbc31f054e 0x10dc4b442db9bbe) (w 0x368c26c896e863f 0x10de36a8c2c86af 0x131a26cc5511539 0x1b540cb4c2d8952)) (q (w 0xe3c3088ec6832f 0xd8c75e894a9993 0xc84441838f1992 0x388218ac197062a) (w 0x3942190cac90722 0x1d4c0f64cc985f6 0x2d3c055808b1b46 0x3886119840a9bbf))))))) (q (q (q (q (q (q (w 0x255c82f8a3d1981 0x20744a2884110ca 0x1a84798494591ae 0x36a46294a3d870a) (w 0x314e1c283190d42 0x2482660c2f90815 0x4842a449219f26 0x7fa75ac5671b53)) (q (w 0x3af60598a2501e6 0x2a8a804ce350d01 0x52473b862d0556 0x278a316c0b31a4e) (w 0x39de3638d5b0a6a 0xe1a807c00513ad 0x2cc6938f891cee 0xe2c61380051592))) (q (q (w 0x2ebc5124c27821a 0x39de693823505f2 0x275e0368aa313ad 0x40565d780d31661) (w 0x3ace0b48eb3159d 0xe1c5a485791ab1 0x9ec16b82f91d66 0x3a8a2bcc10d0066)) (q (w 0xd8c1b08c6904de 0x3834343894a9693 0x348c137833f200a 0x1ad41b183611cd6) (w 0x26aa4a5c10d0716 0x4341c582ed20ce 0x9ec4d54e6b9276 0x3b2c49949ab9276)))) (q (q (q (w 0x2a8c49881f510be 0x17ec2eb8e710dba 0x1b1c101846b0c26 0xcfc63e855f16b6) (w 0x35ac665833b1c06 0x2b2435a82f905e6 0x3d448281170716 0x24c2738c10d1be2)) (q (w 0x24cc6d188b50db2 0xfac11d822f10be 0x1b3c10188d11282 0x102c202833b1ffa) (w 0x234473589ab1ce2 0x252c08b810d0716 0x35bc13789529357 0x381670288609b47))) (q (q (w 0x4341c5906708dd 0x1bcc1a48dce88df 0x10142378ffd1cc2 0x11be086838b20ce) (w 0x278a379c149184d 0x356420b83871ab6 0x4341c58ac90dfe 0x15e45d88c8293c7)) (q (w 0x278c75c8eb3070e 0xd243558c7d0de6 0x398416982d71b9e 0x2b24019835b04f6) (w 0xbcc17c810d0716 0x934741888086b7 0xb8c5678035088a 0xb46dd438782d2))))) (q (q (q (q (w 0x13ec2358ab3070e 0x31f4701833f0d8e 0x37c47fe832901ea 0xbe4086838b06b6) (w 0xd4059814e86b7 0x2acc2fd8d39070e 0x313c0b4846b0c26 0xca407a8c7d1c06)) (q (w 0x4341c58df11ffa 0x35a207ac6d10bae 0x3d473082d70d52 0x4341c58ac906b6) (w 0x35a207ac2f305f2 0x37c473082d70d42 0xbcc17680f51996 0x1ad44a589ab08de))) (q (q (w 0x3d6086838b1592 0xca620a84170999 0xd6e266849d0995 0x333a1c3ce591729) (w 0x11ac5ea446f846a 0xc6478a8bd11be2 0x127636b893c88d7 0x19fc04584cf16c9)) (q (w 0x2f6c1668b171076 0x24c43718c531ade 0x30dc6b389331ca2 0xe2c833849d0ba6) (w 0x400c07a82fb021a 0x354415f8b1c89f7 0x1b646298bed1ade 0x174c27d885f127a)))) (q (q (q (w 0x30dc4828e51093a 0x43417d838b20ce 0x1844620449d81ea 0xe2c6b3849d04be) (w 0x241407a82fb021a 0x13ee1c5810c893b 0x8fa309ce0d1c71 0x5a426c8e911ce6)) (q (w 0xd843078f8917d2 0x2f341a483d904f2 0x102c544833b152a 0x43417d84fb20ce) (w 0x22345b287b689b3 0x24440dd885d0b3a 0x16042e18419002a 0x45c5a041bb8afe))) (q (q (w 0xd844678911121a 0x37a434f86871606 0x5fa2e1c6e315a2 0x109429e8bfb01e6) (w 0x3aa435886f90b3a 0x6ec5f485c30db2 0x139c26084c31a7a 0x19fc7f9835d099e)) (q (w 0x22c05280ab0162 0xafc58b82cd14de 0x13646b78bdb200e 0x2a247288613021a) (w 0x13ec205820320ce 0x1b5c70b41bb85f6 0x98412f826f1b46 0x13ec5448e510376)))))) (q (q (q (q (q (w 0x3d607a849d05f6 0x15e449e41bb8daa 0x1b8475b83bb03e2 0x391c23586ab05a6) (w 0x9e413d8ea707a2 0xc541af826f1cc2 0x2b2421b8c691692 0x3d40dd810d0716)) (q (w 0x65e0cb83628377 0x3d218ac38b1be2 0xf44544435d8db6 0x3ac41ae8ec11d4e) (w 0xe2c56483151bd6 0x3d608681bb01ea 0x141c5818a110871 0x17220ddc44517c2))) (q (q (w 0x15942e6435d8aca 0x65e0cb835e87a3 0x416a212c6110d01 0xe6420144378bc6) (w 0x41243dd446b860a 0x35b224ecd771b2a 0x4e464f44c18966 0x13ee6b381be89b3)) (q (w 0x2daa235c23d08d5 0x445d7453d8706 0x16761518b1c8af3 0x29da2e1c22d1765) (w 0x16b423b46138456 0x1a1e2138bf488ef 0x3812355c20f1f95 0x2b6422846b19a9a)))) (q (q (q (w 0x32d2379cbf708a3 0x3de41f346f995fa 0x9ae1358e7c87cf 0x31c2123c2471869) (w 0x176439a494b8832 0x1cd603389d68bb3 0x3ba4d5c0112029 0xbdc01840ef8826)) (q (w 0x275e7c98ca48063 0x18d24c3c25f130d 0x1ac69e867b0bda 0xa9416e864519e6) (w 0xaa416f49e385e2 0x13635a804c95b3 0x1cd2215c42b0d0d 0xbbc4c34687800a))) (q (q (w 0x1f0617987c08e6b 0x1520ddc0110375 0xe4c0044987978a 0x18146204b1d8732) (w 0x2d260998da09683 0x36220d0c1a115b9 0x2c4442a4add8aca 0x29861728a609623)) (q (w 0x2dae5c582391bdd 0x2102344c6890aa9 0x2c5c2044baf8316 0x3a941af4bb185da) (w 0xe2c35a8d3b200a 0x18c45a34bb3821a 0x397401a8da70bf6 0x348c18a8ab31a2a))))) (q (q (q (q (w 0x4341c5827b1d76 0xc5607a84b320d6 0x18c607a84b320d5 0x21b25e8c65b12dd) (w 0x167c5e8865b1bbe 0x2d3c7b0805f0962 0x175c312862f17d6 0x380c1018b5b0bf6)) (q (w 0x35ac6658c7d09ee 0x396c1768a6d05f2 0x37c41b1811720ce 0x1ad469d80f50966) (w 0x44002810d0716 0xc563188315001a 0xc52312c6e112ad 0x2a2218ac63104f6))) (q (q (w 0x1ad469d82fb1ed2 0x4341c58197062a 0x18be7a98b40832f 0x18d424484f11a25) (w 0x191415289e30cfe 0x12cc7638bb30c1e 0x331c36e8d6701ea 0xbec83386d70baa)) (q (w 0x1226086838b062a 0x92c07e83231b55 0x3d42598fe881fb 0xe2c18a82fb20ce) (w 0x12246b1424b821a 0x419c07a84b304ca 0xc54086838b05f6 0x290c6b287b68c63)))) (q (q (q (w 0x25546b2883c8c8b 0x1cac3cf86451d72 0x80c6b386b103da 0x92c18a82fb0816) (w 0xd8408b8e5d0116 0x3faa322c10d0716 0x16142168ae70dae 0x32433f86450a82)) (q (w 0x157c0b4823f012e 0xd241b0860f17d2 0x3d41f58a95179a 0x102c54490671ace) (w 0x4341c5819705f6 0x2eca322c631062a 0x191461983d90f82 0x2a2407a84b31cba))) (q (q (w 0x18c4086838b062a 0x310c27880d88c8b 0x3660088f3f00c6 0x1ea4399864910dd) (w 0x1b5c36e8ad10b92 0x12c11f80d9055a 0x2fa408b855f02d2 0x2a541ec834906c2)) (q (w 0xb7c56382791da2 0x34ec318864505c2 0x80c5448d670d6a 0xc540cb82fb0816) (w 0x12e125810d0716 0x13e423e8ae70cfd 0x2fa40a48585085a 0x2f341a483610c1e))))))))) (q (q (q (q (q (q (q (q (w 0xb7c58b8ed1152a 0x1ad469d80f50966 0x2bfc11982351512 0xbec205804b045e) (w 0x4341c58d67032e 0x225c07e40d9862a 0x305468984f50846 0x2ecc24482cd0cfe)) (q (w 0x29c1b08363152a 0x36472e81f503e6 0x12c11a822f15fe 0x65c17d8a890816) (w 0x359c1c580f50966 0x18ba025c10d062a 0x3d844a540d99f26 0x206a07ac00d0022))) (q (q (w 0x172c2b38ff10b4a 0x235a07ec5410b9a 0x50c12d410d9596 0x7bc40e41978296) (w 0x197c77541ef9fae 0x12ea0f9c8990976 0x2c3c73d424b8312 0x16443cb81ea862b)) (q (w 0x6f403081e28717 0x8f402441bd8386 0x297a211c17f02fa 0x149442c447d8472) (w 0x1226431885710e6 0x217c498819511a1 0x3b4c5b98ed489e3 0xa1e1438bc88b0b)))) (q (q (q (w 0x2952317c0670385 0x3405a46318236 0x77c1044645800e 0x2c4443846b18406) (w 0x1f0676b88aa8f2f 0x230c47d836f1341 0x217e22e84f4907b 0x312a4aac5350d65)) (q (w 0x46c45a49e386de 0x21b417587e294db 0x3172244c48910b2 0x16944a04ac79396) (w 0x20cc1e788e69597 0x9f45a34b119556 0x17c31781e09683 0x6f60de81dc80bf))) (q (q (w 0x3f82565cacb1261 0x19844c94b4f85ee 0x37ec1714993927e 0x36f45c5888696b7) (w 0x2f261e28cdc9767 0x4bc68a82ab16b5 0x2d6e6918ebb04f6 0x310c3d483331989)) (q (w 0x9b42d281bb0b96 0x1bd417188f10bae 0x22b443e80710906 0x51c4ff8141165e) (w 0x2cc47a88eb026e 0x14fa0ddca87022e 0x1a94089822b02d2 0x2a8c47e826b1a9e))))) (q (q (q (q (w 0x167403884fd1632 0x23d4239848d0b1a 0x23fa089c5890166 0x157c2b288fd1252) (w 0x44c26684350a92 0x172c3cf878b146e 0x1b9410180b30b4a 0x3dda089c8ef022e)) (q (w 0x159440888ff02ce 0xd4a29fc55f0ace 0x185e19986e10c2e 0xfe65a483f910f9) (w 0x22b41fc89d70c2d 0x1d5c5a88483053a 0x17345c187a9086a 0x23bc08988f10a7e))) (q (q (w 0x23ec58184e70376 0x2a1c08b8ea10cae 0x2cc26788f511d6 0x172a089c2030c32) (w 0x196447b41bb8a12 0x5a451243f991f6 0x3aac4d34509950e 0x139402580548a7f)) (q (w 0x23cc10e87f689cb 0x7fa10ec4af1082 0x12be1018133004a 0x185e10185df13f5) (w 0x1c0a212c2f70849 0xa0c3778cdf0572 0x91a47bc3f507e6 0xebc1d680590562)))) (q (q (q (w 0x27f4000824680b3 0x619a85dd125e 0x91e404837b10e1 0x2cea081c4570205) (w 0xac621d8b031422 0x35ea19ac6171b79 0x1a4230bc2ef05ea 0x321c191888f0d86)) (q (w 0x144c1da85d30712 0x237a1c4cc870646 0x1aea361c8e10cae 0xd0c0bd46bb86de) (w 0x197c424488f8302 0x62477a883293af 0x2cee76988d51423 0x20ea5a4ce3f03d1))) (q (q (w 0xc1c3a34bcd93ae 0x2f4603584b08e8f 0x20225eacf85116d 0x39ea5f4c8710ad2) (w 0x21046038bed8abe 0x20fc367885115a2 0x1e7c3968a8d0db2 0x4ac02a8bf58e56)) (q (w 0x3b5459d834d022e 0x80c36d88330db2 0x133c6964bf7905a 0x210476f8c251076) (w 0x4ec09e87b715a2 0x1b3c10181170262 0x20cc36b8849107e 0x1b6436d882d1676)))))) (q (q (q (q (q (w 0x1b6476a8b3b17ea 0x20b410186db1066 0xec4568861e827b 0x21445fac835078a) (w 0x1b5c424883f0d9e 0x1f54546875d1676 0x20cc36c8ed50e5a 0xcda60ac82d0db6)) (q (w 0x11d430d835d09c2 0x1f846558c251cf6 0x305411e8ad11082 0x210c41b883117ee) (w 0x212441f86cf10a2 0x1cb43ea8b3b0dae 0x1b6476a872b0f3e 0x139441682031066))) (q (q (w 0x4f642686db027a 0x1f5409e804b17e9 0x3b54396875d151a 0x20fc36788510406) (w 0x2cec41986d71092 0x213436c86db105a 0x132c0358bca827b 0x20d223ac9df1496)) (q (w 0xdc41bd88310096 0x210e36c82968fc3 0x277e4b982291005 0x201a59dc0071b65) (w 0xbec5bf47e18fc2 0x28642538b7e97eb 0x141c2bb855897ef 0x20741108810982b)))) (q (q (q (w 0xb347774807900e 0xdc2f24c278682 0x179605982e319f6 0x126261ac45b0a3d) (w 0x3c8c7888d75025a 0xe0c6be44999742 0x7ec0cd887c986f 0x31761c88f1c989f)) (q (w 0x2f2c222848519ed 0x31f60568dc698e3 0x1ec08a834703bd 0x300c5054c83801a) (w 0x23f2643c04b0406 0x329636b8c9f8096 0x32ae025886710f9 0x32aa65ac3831f71))) (q (q (w 0x2c46bf4ca5994a 0x12c5588ca49957 0x208c32e88209563 0x25443b88826994b) (w 0x300c4fd4cc590de 0x150a663c04b0406 0xee41b24ccb8aca 0x9e46558e2b006a)) (q (w 0xee637080050162 0x32ae4378ba712e1 0x333e436821712dd 0xee46ce83210011) (w 0xc860588279000a 0x2b445888a7d1289 0x1f3c32c8ff699bb 0x1f3e2728b1119ba))))) (q (q (q (q (w 0x3ffc2518c2d010d 0x2c241f48f810f9e 0x38ec34e8243061a 0x3d9c13f8d5106be) (w 0xa4c14782f7179e 0x2ac4005804b0642 0xee45a38d9d000e 0xb947ab8299000a)) (q (w 0x321c058827905c2 0x34c06781d8810f 0xb84025830b15ee 0xd8c19d82610162) (w 0x9e41c2835f067a 0x84c7af8d208643 0xcec6ce804b0642 0x3e041af833d067e))) (q (q (w 0x9e45a38e3b1612 0x21c1c28d510162 0xee400280070016 0x410c1c388088643) (w 0x25147f890450ace 0x2ac41908b1119ba 0x321c17082e509ca 0x45c003800b1aa2)) (q (w 0x2c241af830d06c6 0x2d1c04383851c76 0x2c400282790772 0xee40588b470da2) (w 0x9e462e800504f2 0x129424f8bbc810f 0x312c4d889ba8643 0xd7e0038e2e867b)))) (q (q (q (w 0x21c0a580b119b5 0xd9c4df438796ae 0x2b247288c870b9a 0x310c2be88f512d2) (w 0x12c0058cd50abe 0x21c1c384e7099e 0xe406884ca870f 0x33540a58447159e)) (q (w 0x2c413c82e1010e 0x30646854087870e 0x111c00589f313ca 0x193418f803f013e) (w 0x4e45a282030096 0x52e1c18f8c81a3 0x4440bd853303a5 0x20416280d713ca))) (q (q (w 0x10fc2c144a398ce 0x28b462d80390222 0x52c251800904ea 0x3446018209063e) (w 0x80c663809f007e 0x4e4043804b0016 0x27e58189768073 0x21416884ab03bd)) (q (w 0x52e002886681a3 0x383a01cc039190d 0xab4620800519f2 0xbec70e844d057e) (w 0x199c2e542759512 0x98459f42d18dde 0xa2c0268280863f 0x29441d443f8052))))))) (q (q (q (q (q (q (w 0x1e2c3b78ddc8947 0x195c7a844ab8f26 0x19bc61c464d909a 0x2540fc46698cd2) (w 0x28bc625466f833a 0x386437a8df48f9f 0x31ea433cc6f1a5a 0xbac47c4945826e)) (q (w 0x1a2460749778ffa 0x182c452843308ba 0x24a45e98a930866 0x3e4c7288bf71886) (w 0x3a7c6aa445d8c0a 0x19dc2df460b9d4a 0x16fe2228c6f1a72 0x1a42344c35b0865))) (q (q (w 0x1a7c2ac86c910a6 0x13ec2e98c8b0a0e 0x323a429c4b31886 0x46c4dd46118c22) (w 0xc961928690937f 0x17ae2f5868b0ab9 0x1a22337c22d0cdd 0x3572344c4451a82)) (q (w 0xf7400949f3845e 0xa9c5514a2d87b2 0x9ec559829d03ea 0x2b262b38af0853b) (w 0x2b40998bbf03ed 0x2cfe1ff8e9495e3 0x7fc100822f177d 0x8bc6d84b45828e)))) (q (q (q (w 0xafc7a98e5296af 0x2f3e3028274977b 0x217a01dc03b0121 0x1b6c2eb85f30986) (w 0x3014679844d0192 0x360c253825f0542 0x246025867b0d02 0x2d43228067064d)) (q (w 0xb746798233005e 0x9941508c0507a6 0x37b46b7402f8096 0x2a22193ce51167e) (w 0x40c414a8e53076e 0x24402583b7864e 0x2d84204402f805e 0xbe728802f07a7))) (q (q (w 0x38741ce8d45064d 0x231a193ce5107a6 0x22e44188a651bb2 0x1cbc3868aaf1d36) (w 0x40a436d80551e02 0x59c0bb826d0116 0xb746798e5306ce 0x17f402582a118d2)) (q (w 0x8e411982030122 0x1b941938e5107a6 0x12c1e9802f076e 0xbe37280911ca2) (w 0x209c18ac5730629 0x111416c8e2a864f 0xc9c4d243b79a72 0xd9c193c6db12e2))))) (q (q (q (q (w 0x17f411f83d51512 0x1b94101802f0122 0x1ef436d8c76805f 0x1624048802f1576) (w 0xa841cd402f8dca 0x181459f844d1512 0x3944025802f1c3a 0x35ba017c6e50122)) (q (w 0x102c5a98c05052a 0xe6c19346459ca2 0x8f410185fd1ca2 0x2443228367005e) (w 0x181472943278dca 0x12c19382a115ae 0x244322802f047a 0x2946b1423d8dca))) (q (q (w 0x2a2459f90311c32 0x244322802f047a 0x383a017ce510dca 0xafc1568e4b051a) (w 0x2d9441d40919ca6 0x16245548c5703e6 0x28220f9cf290b3a 0x1f844e4882f09fa)) (q (w 0x1e8c38889c30d7e 0x8f62e58dad0f52 0x22e440e89d312e5 0x22ac4e9880e851b) (w 0x37f4146823d1b5a 0x1acc371855b00aa 0x1ef40fa84f9138e 0x9b459585fd0466)))) (q (q (q (w 0x2b4404580c903e6 0xb7471a82030b12 0xafc166867f099e 0x2441328bdb162e) (w 0x1b945448fab0096 0x215a0f9c02f0816 0xec211ec8d716ca 0x1ea4435861d0e22)) (q (w 0xa362e58b651876 0x161439686211b71 0x21944b6832793ee 0x4f411e8ef5051a) (w 0x133c06481f3047e 0xb34568808b0cfe 0xef42c48bdb162e 0xbc544840b0406))) (q (q (w 0x1624193413d8dca 0xab40388cf683e7 0x22c17082df1c6a 0x21944b68c5703e6) (w 0x16243728ad1077a 0x22c14641f39dea 0x187c14c884905be 0x1c4451b87d50762)) (q (w 0x172c3d4879f0f42 0x2b441de8ef503e6 0x152146c5890dca 0x22c08b812b13c2) (w 0x8f45088c2511a2 0x235c41988570496 0x1b94568828d1156 0x45c211423d8b12)))))) (q (q (q (q (q (w 0x39ec72a880f0abe 0x235c41988571636 0x21aa125c04b1156 0xb7c04589f70c42) (w 0x7cc1d88b9b0532 0x28dc3d2824b1dea 0x1f4c3ec87330e22 0x3bdc31b86ef0fb6)) (q (w 0x8f42678d8b0cfe 0x181c2058203077a 0x35bc1ec8ad1068e 0x2448188e51027a) (w 0x2a24025802f1f56 0x3b320f9c5890dca 0x8f62e58f5d099e 0x15e47d1886720ad))) (q (q (w 0x2cc53787bd19e2 0x62c4eb8f728497 0x1a444cc428d8b12 0xa6430f84fd1656) (w 0x92c14683b10b22 0x1f5437786370cfe 0x1e7c3d08711146e 0x1b94568823d0f52)) (q (w 0x92c766423d8b12 0xa361b88dd88497 0x23944198fdd101e 0x92c62b823d1156) (w 0xd240f982350466 0x4f46b78a9507b2 0x12c2c480912062 0x80c1de802f1ca2)))) (q (q (q (w 0x2a247d585fd0816 0x1477140918dca 0x18145de844d055a 0x2a247d580911c3a) (w 0x246017804b0dca 0x38ac09ec6051ac5 0xa8c2c48e3505b2 0xe6c02586051ca6)) (q (w 0x7820f9c0911ca2 0x13e427a8115112e 0x2b43918f81047e 0xc9211ec0c9000e) (w 0x22e211fc419002a 0xc345bb88ab116a 0x15460d86910a32 0x3b9458188530a1a))) (q (q (w 0x2d427386e3047e 0xbc02585890dca 0x39441cd839d06ce 0x80c2e98091072a) (w 0x2d6064808b099e 0x8f405a80b31ac5 0x37bc33f81f3168e 0x2ef415182c30582)) (q (w 0xe6c36083951ca6 0x1624302860f073a 0x2440178e510096 0x78403182de8123) (w 0x17e006857900be 0x63205ac6571335 0x3260f681e9011e 0x30047978db10f39))))) (q (q (q (q (w 0x7ce36e853e831b 0x22c5318fb31189 0x1cac0f481eb022e 0xfd432d8765127a) (w 0x29c3ce423d91fa 0xa44205423f815a 0x5f423680490497 0x15946b2432582f2)) (q (w 0xe56224879c864f 0x1732236c3711349 0xaec5fe44f59c16 0x12442b18561066e) (w 0x2e6c73d88b506ba 0x6544c089230b4a 0xfbe1f7892e89f3 0x172c2c2c5a51df1))) (q (q (w 0x1b0609d90288c43 0x31c208ccf990231 0x157c2b289510d82 0x2ed408c46c1924a) (w 0x39ba08cc22b1aea 0x258c68c8e7b086a 0x31dc371c6e11cae 0x1c8e08b80270dbe)) (q (w 0x1c8a3dec6df18ed 0x3e640a389511c16 0xb841098d288e47 0x45c01386e28fc3) (w 0x5044a88e0b0dbe 0x31dc391879d1f32 0x3ddc4d246e38dbe 0xd9c1b781690e47)))) (q (q (q (w 0xbec1a98d4f11fa 0x267c3ab88c50dea 0x3b9c32b87a9053a 0x26644d389631cf6) (w 0x1b7c36a86e10bae 0x1ef47948fef04da 0x1c8a3dec2a7022e 0x25446a7856502ce)) (q (w 0x195c14e899f0dea 0x26642eb855f1dce 0x29c0fe87bd0dbe 0x31dc01386e30362) (w 0x16fc0a9429d8dbe 0x3b9c32b8aa3133e 0x3ca405589990bae 0x1b7c153800d000a))) (q (q (w 0xa9e36f8c77053a 0x1ea2371c3f511f9 0x23141ae836f1446 0x209c098812f12a2) (w 0x169455289a5183a 0x408c4d3896311fa 0xeec36a86e1077a 0x1e7468a8cff01e6)) (q (w 0x3b9c32b8ccd133e 0x266408b892518ee 0x9cc17b8dae8777 0xbec01746098c12) (w 0x22c21a8e2a805f 0x1ccc3c581ed0a92 0x15941ae87a90f3e 0x35541698d828e47)))))))) (q (q (q (q (q (q (w 0x254439189a50c0a 0x1b844b183b70b4a 0x195c4cf86d5134e 0x175c08b8c771dce) (w 0x21bc1dd82a11332 0xa761538027053a 0x267a153c2fd133d 0x195c57b85f70cee)) (q (w 0x26642eb8c771dce 0xeee6e48033006a 0xa764b886df0539 0x13323dec37106a5) (w 0xd40d5882f8c66 0x214e01682e3005a 0x214c0a68beb0f39 0x33ec2428b2e90a7))) (q (q (w 0x54411f82ab0356 0x214c019814d0f3a 0x214e0f6886e8357 0xc34531811720aa) (w 0x1d94395875b075a 0xd9c045829907e6 0x419c17082dd1c1e 0x17562ea892504f6)) (q (w 0x214e08b8f9910a5 0x3a7432b8609133d 0xa842eb899918ee 0xbc474e485f8552) (w 0x31dc32b899f0c12 0x172a433c5d71332 0x24f425c89710b66 0x1e945ca8d471f66)))) (q (q (q (w 0xec4462875f0e1e 0xb7c170829904f6 0x225e0c383c90406 0x22468683a70501) (w 0xb8405b83bf09de 0xe9e16f82a50556 0x9021dfccdb0501 0xe9c1df828915fe)) (q (w 0xd347818bc512a2 0x267c77382e11306 0x2644330893d0cb2 0x1c3c5ca8117112e) (w 0xb7c14c83b10ebe 0x238c4d383c9030e 0xe9e437884d0406 0x3a741f9831713b5))) (q (q (w 0x9e413788fd0f3a 0x45c1d388c50096 0xa943878765172a 0x3b9c3af875b0556) (w 0xb7c17082990762 0x225c0c383c90406 0x238c4d3884d10de 0xbec17e824084df)) (q (w 0xc5e4c88659133e 0x8f45f28f35133d 0x23147d9830d127a 0x1d6c5518b95075e) (w 0x33843b282990e56 0x61c1e483ed07ea 0x7cc716423d85ca 0x24f47d98b950e5a))))) (q (q (q (q (w 0x267c32b865b1332 0x35a420083ff118a 0x8f447e804b05f6 0x80c4c1826f062e) (w 0x21344378187134e 0x2fe44b8423d91c6 0x80c32b899903e6 0x18fc3a287b484df)) (q (w 0x1dc30e8317853e 0x72c37782b300a2 0x20041378edb074f 0x1e7c3ea8725014a) (w 0x1cb43ae83b10e56 0x22c6a383c9030e 0x9be10189a7109a 0x1e431f87150f69))) (q (q (w 0xe9c15980510936 0x197c0f981cb0dde 0x9bc49e8c770cb6 0x1d741d887d50e4a) (w 0x269c1e481870e5a 0x21bc101808b1a8e 0x1e6471823d109a 0x8f64268edb134d)) (q (w 0x1c94137c7d5074d 0xb7c17283f50ece 0x2e42ff43bf8532 0x1d7c39387a50396) (w 0xf241df83b10786 0x13247208b228173 0x2cc67582fd09de 0xdbc2b282b6877f)))) (q (q (q (w 0x318c09b89a512a2 0x21341018971048a 0x3b9c13d88c507da 0x62c54389630dba) (w 0xefc40080b9030a 0x238c4268203047a 0x267c03c80b3134e 0x133c2d98a408173)) (q (w 0x1b745a3888112e2 0xa641e1818b12c6 0x84c17182e51002 0x269c47180b905c2) (w 0x267c03c80b3109a 0x286423683528173 0x30ec3d486370eae 0x132a1dfc9a70b96))) (q (q (w 0x4847d443c38916 0xf0c26783bf022e 0x9b402588c51306 0x2cb21ffc2fb05c2) (w 0x19ec1d88cf9030a 0x30ec3d486370e22 0x132a200c3c90b96 0xffc20084cf2012)) (q (w 0x25c44138299047a 0xbec11982df05c2 0x238c05c88fd0096 0x2cc42689a70406) (w 0x1b8a05cc99f00f2 0x17fa1ffc2e505f6 0x164c3338a370f3e 0x258c29f818b122a)))))) (q (q (q (q (q (w 0x80c26484731bc6 0x213432b89990166 0x1dc3384401934e 0xec42c982b300a2) (w 0x1c943ae8a8d0396 0x80c3d085fe80a3 0x1dc0288ef880ef 0x266477d84b30406)) (q (w 0x133c069880103e6 0xf2432b89990802 0x1da0e5c9a7109a 0x1d6c3ae87d3195a) (w 0x3bec7db40778762 0xa644b885b300ee 0x2cc05c81cb05be 0x269c471884d0792))) (q (q (w 0x95463f407780f2 0x1344291857317fa 0x359437686ef09a6 0x16cc3cf87d30b96) (w 0x269460e88fc8173 0x133c8108be3046a 0x1afc17d8bde8397 0xdc460e857311fa)) (q (w 0x3cc468d8bd283e7 0x270c0f989a51432 0x18dc0e585cb0f46 0x80c37686ef0d26) (w 0x72e42689710b66 0x15cc17e8b7f1349 0x172c6b284cf2042 0x23140e587d90f4a)))) (q (q (q (w 0x1f84330899104f6 0x16cc49e8203133e 0x7ce413884d12e2 0x2de2159c36f07dd) (w 0x26943ad82b30eda 0xb7c4c8829918c6 0xba4330879f0f4a 0x29042e582e505ce)) (q (w 0x8c447e88012042 0x196c4cf81f30466 0x80c4c089710b66 0x7ce49e884d0792) (w 0x209a159c5691b51 0x12c11988c50396 0x72e49e865b133e 0x18041b789fd00b1))) (q (q (w 0x3d1c17389810d2e 0x72c47e8a4107e6 0x1dbc38887d50dda 0x19843d487a11322) (w 0x200481080e10b96 0x196c050823f133e 0x18644b881f30b66 0x1e403b893d18ee)) (q (w 0x80c471884d0792 0x65477c4059934e 0x1c1a0e5c8e300f3 0xebc15d829f01d2) (w 0xaac3ce41f38762 0xb9437e82df01c2 0x1d6c3b283f511ee 0x22c046808f03e6))))) (q (q (w 0x14541af870f03d6 0x2604491889f022e 0x269c377861911c6 0xfd4174800086bf) (w 0x1d941d782bb07e6 0x7a4396872b0eba 0x1bb430c88e306be 0x646289a70dde)) (q (w 0xb9417d8ce111f9 0x15cc37385c88577 0x269441389710ec2 0x2a24462839b0656) (w 0xef41e288fd0096 0x1d744e1879f0762 0x260c396872f0e56 0x6bf)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34713474109936340190453949707524874800039073103889),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,846849518089030855946956030024),(19,1982497),(23,8892384591956231037019),(24,8892371099301103386793),(28,113811735502881),(29,673463562802440916150704545799),(37,1581239),(38,1035928528602734689),(40,567608602161276519391595796357003050434577),(42,14362787926),(44,1135040159487893660),(47,4462669911486872422471648838582411),(57,986402681496109195),(58,703177750375228977241928114187),(59,9298248998071374717084),(60,1090000306399600667),(62,58337054090517623562469515),(67,136903090692231),(72,616566985978876829631471657051),(79,41210956509472332145473198879034360002),(90,136355146301553),(92,560806112145033075314837071622208150020121),(100,7890565457472423925014783756255249),(104,507612242114560930430376452250),(108,76171514199764861837574320),(113,708186330525489717430808944659),(115,58654213782778251633642296189116481565),(117,14564114486),(118,19949416080169151672434694),(119,2028471242300489109506482273075206),(122,41377109994084422874921574358238453894),(126,871585958027008451779867836448),(129,25942769225122153660669548427196984680334556897306),(133,7121258451406152687760),(134,864793393237540897),(137,34730280324086523291973469425296482368),(140,133051578556569),(148,83572547919905),(158,1121528814071783630),(165,1053956124741918855),(172,6715331001493094449206),(198,8929192493566909456529),(203,7932973750639742083210),(204,1825580289944514897476308764278790),(208,986375740105891990),(209,1117019163707097185),(213,73148682876138413758759025),(220,26599578080260235488075790),(221,240188175866964210011030683674),(222,4462669911486872350414054800654482),(223,9335174030109896605774),(229,1090000314922426395),(233,66498631664601462463430801),(247,711654513232322591),(249,427412765734240123797093719597010387025926),(258,2398346975798534291481),(259,10551947454772330766350),(260,105563720744993),(265,132502292406414),(270,105563586428961),(273,1121528811319795872),(286,138554706722909),(287,133051578466447),(291,9150296712868308394014),(292,127007485984903),(293,869295894494969993),(294,873792345753075846),(295,873796743799586950),(296,124804368777350),(299,14905419600110310195234),(300,873791246241448070),(301,873793445264703622),(302,873797843311214726),(309,1026919682631073934),(311,567638178153554248403163312619507417301009),(312,96768365830279),(314,41875732783973988844782311921958715574),(315,1040455771018895529),(319,1044962121035997319),(320,1035927981128999046),(323,100617193595030),(326,2535600813381616239697596120277017),(331,1094496220117393614),(333,127558852821161),(334,16241877143),(335,1342130966025822218),(339,133052786417776),(342,1053944578930204810),(344,596756015640326154993389813899),(345,12618117929805699014681),(347,4612122915974116999197),(349,599235823325466218943966609434),(357,544755278406032920444406988938),(359,76171182140358783877128334),(360,940940819941210074808477777952),(365,1135026963468754974),(385,9187564032778806075537),(392,1378131176279400466),(393,1751932144374407186),(394,309521583664748077784295014425),(395,33853944816841030470295562),(399,1080969475833340048),(400,121509928083591),(402,477900471655506295856448012422),(403,106390084357094681826557981),(404,13893132430),(405,1089977225112289433),(407,30225248662412552969740306),(409,1116998272919207993),(410,92919336927265),(411,63140865398122214537117884574230708290),(413,103916131229862),(414,309512515282083774287235506198),(426,7342241038334381252633),(427,131955220938833),(429,113813212414094),(430,12987052816778924843040),(431,47690963288648238662525953455352447002),(441,11806208973589042167833),(442,11806479223652350337056),(448,16108011616),(451,1121528812259434631),(452,8966171580347039801491),(453,27808651527870649867649038),(458,8929264577002154901642),(461,9187505475537685840044),(463,1121523865060974745),(467,517276387849255355810583870719605722005521),(473,13825916982),(474,8966158069548157690003),(475,579425762190550937734506438794),(476,113812004331655),(477,133056611672199),(479,1544936613108132205362451473118216862767634811118348869654),(481,72846303964405995347959950),(483,11585118260682304167978),(485,123617277192009961460531234),(488,12987052816778589241376),(489,8412584595155787710617),(495,596745435509996935711961497740),(499,8560329705974331482318),(508,131956831944768),(511,11807006210786966601760),(527,14499591248083033849922),(529,4381495708741934918596408827347078),(530,136905372598441),(533,118210990121095),(535,571996609764109550677863374870),(536,9150548929847785488473),(539,130304208887976),(540,72846193301955953345216706),(542,986402681496264843),(543,1035919732711039073),(549,1040450275608019079),(550,1035927981665894568),(551,1035941177416278150),(552,8486466158589753508040),(558,9187573055923462791344),(559,16108044494),(562,1080983221607956624),(564,435805674616520401644369838214),(565,869298093518168209),(567,932351236409311377),(568,65289669010057027776749704),(570,69823436044572960352682178),(571,37782879876059936313393181),(572,12175328513094859710474),(574,106114483200153),(579,986399931039309878),(580,343044507118220237439298888728319677956126),(581,8892371089404491858087),(582,1053962173263995018),(588,8892204429827315540113),(590,70730240842023453326450794),(593,702641266060017692),(597,849264650346164774728439889952),(599,716156462586454049),(605,29319845736435318991872026),(606,12617969311018599497743),(608,16108044367),(620,824242854582894622),(626,14362820694),(630,310374242490502703344517289643383903584392),(632,8043708259925788049435),(633,131957100593242),(634,106394401034819518310514720),(635,131955422773392),(636,2329656651395711843043265374946587193934999030738895233046),(637,1139547611097399374),(640,117570471175457090184601610),(641,1522266157712302098),(642,1117024663345430617),(644,977394929264443545),(648,8523382168583599734931),(651,981902380739747986),(652,128658296782878),(655,16617236399593237087901235419493253126),(658,309514329630138468605683433504),(659,15704318048),(662,9150512907648506642489),(670,100617461899411),(671,1135040161635336285),(683,68916704763853643288092819),(700,11812429963),(704,9187505488733100589209),(706,1090000310829326429),(711,240188176272891670371462545434),(717,986402131136471195),(718,132502762283147),(724,63145348290970494991996903881989120026),(725,1117010367815032890),(730,12765583798203610259485),(732,9335079443521531822237),(733,13873000948669119651865),(734,138553297944777),(735,8892371099301170503857),(736,12987016787981636993041),(737,8117283551094550700171),(743,13356465085861937627178),(745,15705358563),(746,599231592306688183507108716576),(747,16242262243),(748,277330306866150144393750085666),(751,106114214789273),(754,70730646931628243549503647),(757,8966167085544847892630),(764,1044962121573064870),(769,13282160193960348811304),(772,1085494518957596841),(773,75264524642111064458494120),(774,136904701657257),(776,1121528812863619241),(777,87421711753363),(778,1117020816129196200),(779,810745250310135838),(783,7708172341677700124820318760296474),(784,106394401408633681216143392),(785,12214681654),(786,12550144090),(788,114363102445727),(790,1058459724167766167),(791,8043618172539877081231),(792,16926990787607296603275289),(796,1053921484755968033),(799,13429734148749316948012),(801,119861331779735),(802,8892380088356604084384),(804,86446239720617418101612566),(805,981871590654828571),(806,10469908508),(807,1135039063399415980),(808,1080994218401956011),(809,1135037413930541228),(810,1135039063399211180),(817,1751961834812653646),(820,37783101264017565484982304),(822,36574175444400737622622240),(823,716158662482206859),(834,927847086958428193),(835,963884131992952971),(836,571993285735001815661434486886),(839,9187573055923462799541),(842,66195846712790655993757830),(844,1675405039931916340),(845,7626493056676614216185157385781314),(846,1139547611231748280),(851,129204227285134),(853,2398324453952106733582),(855,16242270266),(856,66498004475292510776819745),(857,1135043461982617780),(860,206716307021912),(861,596758433233301089616807780384),(864,599234011929354503812629143641),(865,131957100331066),(888,58034306108762754844328078),(889,8486466158589753491595),(890,596756922740532746382944166027),(892,8671010164919097753807),(895,8486466158039661658246),(896,14647012050793696149510),(897,14315123789751604543522),(898,247605539200151558541587791890),(900,15089733908562725388294),(901,15089887040847405711394),(902,3449143),(903,3514655),(904,3547451),(905,1053947876525031457),(907,3481873),(909,76169447916704787734986908),(911,3514649),(912,3547417),(913,318540521099684036739578930083309669310486),(914,3416349),(916,3547421),(917,3383583),(920,1121530462063755417),(921,3547423),(922,6383294109016499798150),(923,277331515939561726010775109666),(924,14794739135668052885538),(925,1837530227732693070),(926,3187015),(927,106114013339790),(929,133052785754128),(930,3350827),(931,1085494517749522601),(933,29319808829440772280672285),(934,4427745545029807398930),(935,2892087),(937,1292586425543950368),(939,3547447),(941,3383611),(942,3416379),(944,13872496542762679066649),(945,80273610948675),(951,3547457),(952,10551929459065653248025),(953,1121528813870252205),(954,14942313105852063088706),(955,80273610948709),(956,711649014735487006),(957,123314123386405015691821122),(958,1053968766440915078),(959,3187019),(961,1121502422235349149),(962,3187027),(963,1801489334609272850),(964,128656686448704),(965,3383639),(967,3449175),(968,2810167),(970,2842945),(971,9150449851754554531870),(972,3514715),(974,133050705985670),(978,3514721),(979,1080944184179867760),(981,14462751814677760114728),(983,3383659),(984,623997044324487282614945054891),(987,702641815480746012),(988,1116972981198831736),(989,1053922586415644778),(990,11437526291493953937430),(992,9150449853955188408377),(993,7896143326083057901707),(995,2535581004225145997741678519263246),(996,26599578134303431016497166),(999,13023964301730452537376),(1000,29319808829436374502596625),(1002,3416445),(1003,3579060201952221806617),(1006,73148535468849800378728590),(1007,5608458770086332391440),(1008,8892078329587303645326),(1010,58035080944080237218766879),(1017,9187564032779745771693),(1027,864776900562919448),(1029,684627416971264024),(1036,8892357580805304238225),(1039,810742502202212376),(1044,136349643120727),(1047,1058459725174497422),(1054,9150666030035837517881),(1057,133605495595214),(1058,310372248648528833011484091986929035346056),(1065,86447125015711426791342094),(1071,1089998115967500459),(1075,1089999768187732145),(1082,16242311247),(1083,819735405792378934),(1085,837749804301860922),(1086,864771402066083904),(1088,114363102224523),(1089,1026919683100868776),(1090,927821796849270862),(1091,86871888756769),(1092,132503433453707),(1094,981864992377716826),(1095,7969808679346279465096),(1096,7121253952754528780384),(1097,11806208973589243494429),(1098,3383607),(1100,128657491869786),(1102,70730683825120790760251596),(1104,8634058125577939419334),(1106,9298244509318241714380),(1108,1135006073687965820),(1114,309514329630138465305336471574),(1129,963872582959571002),(1156,14497112150),(1161,616566986015657720641381187614),(1168,136904701403248),(1172,9187573055923462799573),(1175,6368924221690545855929420603539496),(1178,927840490828922958),(1179,36557907971070132391120708948521549968),(1185,8043744286519219970071),(1186,968380033428308121),(1187,72845455256526777952116878),(1188,129204428611723),(1189,75264524628593670587252920),(1193,1053944579198648486),(1194,1135043461982658740),(1211,8633940996796946661425),(1219,86446092128594904578514970),(1221,1085473624679514269),(1225,136354878570616),(1237,932333643954790539),(1238,1026942225639678146),(1239,8855432564711244300430),(1240,2629919),(1241,114857140314784724117061689),(1242,1117019161626460249),(1243,11437373169657520209951),(1244,1117024659184681049),(1245,10551947470165694996502),(1246,113813212446865),(1247,86441553675610017862246425),(1248,19647110820264355939139598),(1249,3449209),(1250,8855279415932480438384),(1252,29319808829438023770046493),(1253,8412692696941886718105),(1254,932332543839125638),(1255,8486484160886587252763),(1256,2892063),(1257,4464580488031405129753),(1258,37782916774043986778587184),(1260,8855148803293056737310),(1262,74962256293719262832951494),(1263,1116971880478679073),(1264,8523422700980246069390),(1265,96718677800160054364004384),(1266,8412670175645416308881),(1267,68916594069877852527411339),(1268,129205166981262),(1269,8855419025868775497821),(1270,86441553801713007995387935),(1271,708131022280062442320593084447),(1272,8855301932278463569979),(1273,869282149794168971),(1274,16108011627),(1275,10551947470165694996494),(1276,86441775180659589822799886),(1277,105563720646689),(1279,968374535870169230),(1280,8117288055794293702795),(1281,936862535705477259),(1282,11806479192865622130736),(1283,1135043461982617785),(1285,105563720712225),(1286,109962371203209),(1287,105563317993505),(1289,10551974489564368805902),(1290,7121280982050149761170),(1291,8412584591306959995019),(1292,1121528814205984944),(1293,127558852821175),(1294,19647258394216945615552526),(1295,1589839395187032124),(1296,968361891486441614),(1298,113810192195738),(1299,963850593868234838),(1300,8966135550450710536373),(1301,819742552953045046),(1302,8412584596254762442899),(1303,2892097),(1304,1445708812874547232),(1305,1085473625417785504),(1306,106394364519677170971017248),(1307,3383643),(1308,2892123),(1309,27808651491857247890653213),(1310,9187573055923462529205),(1311,3121499),(1312,29319845686888028321480733),(1313,1134987379708313724),(1314,80273610948704),(1315,6862904954082770862138),(1316,869291496716894365),(1317,1040449725382910154),(1318,127005875372202),(1319,5866722219609308266574),(1320,19647073926779507122053142),(1321,26296202859679909463449626),(1322,16926990787607296603275286),(1323,1292581477405999126),(1324,3088727),(1325,2547999),(1326,16242139260),(1327,106114483224733),(1328,11140472847),(1329,127005875388566),(1330,1117010367546597430),(1331,2892119),(1332,1116998272918749241),(1333,932333094467485835),(1334,2535541388330094307793960826036249),(1335,113811266027679),(1336,14315123807345938333762),(1337,131955221053470),(1338,87971601793163),(1339,720663362091032723),(1340,842261101920067731),(1341,1139547611231617208),(1342,29319845722916825407553568),(1343,15704399968),(1344,87421510402187),(1345,102815008735371),(1346,14430003350),(1347,113810125045910),(1348,132504104698040),(1349,716155913233113112),(1350,3416411),(1351,2842967),(1352,1135013220848730224),(1353,1139547611231748312),(1355,132506654916777),(1356,7084265876919165919265),(1357,131957100101662),(1358,1035945575462789254),(1359,127558852591799),(1360,70730204160228680669446282),(1361,127005875323022),(1362,5050916748228279694518374927663136),(1363,126457662914590),(1364,128656686170142),(1365,1134992872366907451),(1366,1089973374874558525),(1368,932345737978658880),(1369,15503745190),(1370,15772155968),(1371,69521130730605173451858054),(1372,66196252509633430609363084),(1373,102816149659787),(1374,15975673079436241494042),(1375,118211795427475),(1376,9150670557827942449320),(1377,16108044391),(1378,134702658117778),(1379,4624921765511848427887129443590280),(1380,240188176272914189469111025689),(1381,9298140911124588765262),(1382,132505715417264),(1383,8855414550312466382990),(1384,138553096110173),(1385,8892371093803075444872),(1386,131955691233424),(1387,1116994424628682904),(1388,129205167063182),(1389,76171219020309195453202601),(1390,36574286124867380379582496),(1391,8080646800016091431062),(1392,37783211921949166198521888),(1393,9298010295746184970396),(1394,113808983597127),(1395,1135037413930401964),(1396,869282149794267286),(1397,571983612040409045366091284506),(1398,16108044384),(1399,87421510336535),(1400,65893320078456071998611591),(1401,455612715245090992391564951686),(1402,9150639008432972570679),(1403,114363102060679),(1404,1053944579265749130),(1405,1116976274834137143),(1406,14497276099),(1407,76171218835662161023672476),(1408,6863008486290155315225),(1409,8892357580805304344770),(1410,932333094467477639),(1411,9150310227517561577527),(1412,1058466322848465038),(1413,94001066421122474233430048),(1414,8892393606303452627088),(1415,1589837195895308344),(1416,1135009371148263485),(1417,1116999922856960055),(1418,9335106457972940046507),(1419,12684992654),(1420,11409891470),(1421,10551947467966604615705),(1422,8412584594056007590023),(1423,1085497268072218825),(1424,30226318708694410943070226),(1425,1085497266461343889),(1426,1396207697464320022),(1427,14698414144),(1428,12885639232),(1430,932336942758183047),(1431,1040449725315760270),(1432,114363102093451),(1433,7084252354570109820987),(1434,4624936620792319960538468557439124),(1435,7674638256168789745799),(1436,114363102478495),(1437,8966153565948462940307),(1438,118211594494102),(1439,8412584596256037601441),(1440,8634116660274104713351),(1441,1103501219409182857),(1442,65894390138245978464043143),(1443,1053944578527314058),(1444,27808651527870649867649046),(1445,131954281111616),(1446,1121515067424448672),(1447,1085492866602918065),(1448,113813011087519),(1449,106115020226720),(1450,74960522106096258303393944),(1451,968380033428332691),(1452,1040455771153162409),(1453,581901641568037320048243843206),(1454,932353984919879819),(1455,1966310),(1457,1292586425544015904),(1459,3914970575483541142330184414994578),(1460,133056142303399),(1461,8412584595705207955609),(1462,27808651491856696322809878),(1463,819754099772031030),(1464,127007620407462),(1465,1292566082363932698),(1466,869291496448458905),(1469,73752592532275843088703636),(1470,1085497268139204777),(1471,1121528813870252208),(1472,1544788004408262688),(1473,29319698144468883111936022),(1474,869298094524833945),(1475,126457663193152),(1476,69823878671839741628178578),(1477,106115020071065),(1478,129206845071506),(1479,1292586425275514912),(1480,29319698112917294823981070),(1481,1139516820744831129),(1483,127000640020519),(1484,1040449725517127830),(1485,12765709902292852490266),(1486,29319845736440270149648410),(1487,106114483200145),(1488,87421443293329),(1489,1089990960550764571),(1490,62871780292669494613074056),(1491,29319698112917294823981078),(1492,26599578080260235488083990),(1493,26599578080272879938953242),(1494,869295894494970001),(1495,702614324535320603),(1496,106114483224718),(1497,869294244489199649),(1498,87971601817739),(1499,579421832554398342737652990090),(1500,118761685926023),(1501,9150666051479267909830),(1502,75264524651096823370743981),(1503,981886983818403975),(1504,1121528812863414441),(1505,64986920965243517267132554),(1506,10551929453568162258970),(1507,307044494512725194975226642484),(1508,37782916774043986778521632),(1509,69823436044572409723961478),(1510,128656686153756),(1511,41875732783973988955462776364216025270),(1512,71334740861516985543000203),(1513,1121530463808970968),(1514,8043618185727237677083),(1515,12765561280205473407007),(1516,29319845722928921377816598),(1517,106115221528733),(1518,1121530461929537689),(1520,1040450275608510671),(1522,10551893412126692425745),(1523,11806208971389683367961),(1524,9150296712869919252510),(1525,129203757637771),(1526,12987485177736650776608),(1527,70728027219216661935603818),(1528,128656686399546),(1529,9298244509318174343337),(1530,1121528813870252225),(1531,1121528813870227632),(1532,12987016787981905428497),(1533,873795096142897298),(1535,517249969260297448407461202620828797698114),(1536,968361891486376071),(1539,104580053358461655569883162),(1540,1053947876122378273),(1541,29319845722916825407553565),(1542,972895731106177177),(1544,8929057398223344566425),(1545,12987070831177098764368),(1546,1094492921246458006),(1547,68915893012521213693763723),(1549,963870386419859479),(1551,127005874790471),(1552,981904030141407378),(1553,1135043461982617789),(1554,29319845686869884500394006),(1555,1067457027952148576),(1556,767587508603611648236347383846),(1557,9298244509318174679241),(1559,55012028466727876987764790),(1560,8412710713539151020189),(1561,1085473625417687185),(1562,136128400686889749762659555718424179056646),(1563,58035265461062774004326464),(1565,37782916796570231252451357),(1566,8929174493463661822102),(1567,599235825428872510129172832415),(1569,9187505488733838868674),(1570,716158662683549838),(1571,1121502421899804825),(1572,1121523865061171353),(1573,11806479192865622130720),(1574,11806479192865622065184),(1575,475417337985142373782020735040),(1576,3579060207452397232153),(1577,9187573047676252905653),(1578,1040449725517127703),(1579,15705161824),(1580,27506087995559712257204238),(1583,309514329630174497402702397472),(1584,132506721845329),(1585,5050916748228279694518374927654944),(1586,10551785325735635533849),(1588,106115422945453),(1589,932332544577454225),(1590,16108044518),(1591,1044962122311327951),(1593,7084265882417462706326),(1594,10551929453568162258958),(1595,16242262222),(1596,113808983597131),(1598,127005405470855),(1599,36272091504896278249619508),(1600,1026942225639629000),(1601,4462655047742850250367179798225035),(1602,1058460275534078091),(1604,9187564043225576104141),(1606,1094493471136538771),(1608,136354006221005),(1609,932353985255563403),(1610,10588822942266880737311),(1611,58034269170230913495998497),(1612,11806713413031996907552),(1613,851282596369686674),(1614,1085481873164476589),(1615,16241844288),(1616,7674777867757640859787),(1617,869298093987979421),(1618,128658296733720),(1619,1085497268072095913),(1620,133606837706953),(1621,73145841654173107109445654),(1623,113811265994897),(1624,9187564043226314367183),(1625,7379494858986439647366),(1626,68915597837597185557201049),(1627,1040449725315375251),(1628,1089971173502492729),(1629,869298092779962401),(1630,12765709902292852555850),(1631,27808651550416138681237526),(1632,106115221422225),(1633,16926990841650492131713038),(1634,86447125290434853291434010),(1636,16175112385),(1637,12618117935304398225478),(1638,127007485935751),(1639,1080950779504238625),(1640,12765561280206010277917),(1641,116009685147786),(1642,972895730905047175),(1643,128656686366774),(1644,14020088505352482938909),(1645,8412683685340961161351),(1647,114859759342597481028821024),(1648,37781330205425513064038426),(1649,122407096840658888262115334),(1650,29319808829428677921341469),(1651,7121294492848293650486),(1652,127005405356167),(1654,70730204160229230425260170),(1655,8117414157133615882380),(1657,132502762373262),(1658,12214550582),(1659,113813011087499),(1660,1049465169229701254),(1661,1035927981263011974),(1662,138554170261628),(1664,9150404801458388541468),(1665,1085497266528559277),(1666,869296444452053046),(1667,1094501718279258295),(1668,711654512695975969),(1671,68916852369334729495330955),(1672,9150287690829337698363),(1675,70730646787499309766131846),(1676,8634058125027579256970),(1678,1053944578527420558),(1679,1026938926433296519),(1681,127005942538390),(1682,873778601589293190),(1683,13893132447),(1685,64987400589598832328958091),(1686,968388282986971275),(1687,128655745998912),(1688,106115489833105),(1689,1040445877024710791),(1690,968376734960574611),(1691,927847086824210465),(1692,1040455773166624934),(1695,869291496448450713),(1697,8412692696942356586638),(1699,10551803340134145040398),(1700,55616380669045303061651592),(1701,1090003057729216529),(1703,963870386017198219),(1705,9298244509316563935374),(1706,1121528813870399654),(1707,113810863284273),(1708,70428415458710186940809350),(1710,720663362090942603),(1711,12617969311018801094687),(1712,716156463526002742),(1713,15705358542),(1714,12987070831177165439005),(1715,139104932995265),(1716,1026926829993599118),(1719,1026919682899542184),(1720,837768498281513018),(1721,87971601760391),(1722,87971601784967),(1723,986376289995923603),(1724,12483117114),(1725,810742502202261534),(1726,864790096045736000),(1728,864778549428609088),(1729,9298244509318241452204),(1730,1080949679992610849),(1731,8892204436974610931858),(1733,8892384600202501554342),(1734,1135024762164027481),(1735,1094503917571063974),(1736,1094503917638443174),(1737,128655344214185),(1738,87421443252359),(1739,127008760971335),(1740,995415378779332754),(1741,65289410570967669760229511),(1743,118761685377159),(1744,87421510402183),(1745,70730573000523566361739436),(1746,819741997962543137),(1750,136355147006072),(1752,968361891486474387),(1754,87420973473808),(1755,118208171556999),(1758,86871620321313),(1759,435806883542358030672054009992),(1760,55617118610871343442477204),(1761,1121523863517569184),(1762,752189109372567687),(1764,11812397191),(1765,1950076232918056982),(1766,9298276025712023183453),(1768,828762948696940715),(1769,65289410557456870878118033),(1770,1139516821147680944),(1771,940939006552453628518105317402),(1772,309521583664748076135027572765),(1773,12765628834750780792858),(1776,8043694749126906568850),(1777,1058466322915647630),(1778,106115221553185),(1779,16107421726),(1782,1085473625686319257),(1785,477899263172476094639711199263),(1786,1117024664621293736),(1787,8634125667475641434281),(1788,103915661402278),(1790,136353804386393),(1791,8597218681173321253006),(1792,8080547694432385982598),(1793,1121515066753458342),(1795,8892398098906084646951),(1796,1053959970750283865),(1797,133051108237399),(1799,11812520075),(1800,15771877406),(1801,8633724806971932811345),(1802,7121294485151041167390),(1804,15637749902),(1805,8634058125027780444298),(1806,9298280541963685331113),(1807,117269494288329120636485649),(1808,869295894964723865),(1809,6161928673233353097294),(1810,9298212941231439978587),(1811,896308694488260742),(1812,7121262966551994310710),(1813,8634058125027579117706),(1816,119311374590104),(1817,74960522106096258035064984),(1818,128106460790951),(1819,56825306493165181198278796),(1822,8966158051954092548265),(1825,1067481767030948006),(1826,10603937822),(1828,1085495067438088337),(1829,623996742093032377854448730280),(1830,601696894284350885131875041344),(1831,475395574663711342685961060374),(1832,16175112368),(1833,1049465169229775018),(1839,824246703410618515),(1841,8486367051903113371681),(1842,1094475325906346131),(1843,4746653365566915461945481910894726),(1844,70730646913613845308473515),(1846,7084252339176946802713),(1849,114363102445713),(1850,8523382168583667310797),(1851,932351236409270411),(1852,113809252540446),(1853,12987070831177367224352),(1855,8671005660219421343883),(1856,69823436044572409724002442),(1858,9187577554575019221164),(1859,66496823744058005491163275),(1860,9298023757610624966720),(1861,129204428841126),(1862,74962366951659658565591218),(1863,711652309847171095),(1865,963885233048445062),(1866,8412584596256037666984),(1867,12482986042),(1868,123314123386405014953541657),(1869,11437373169657520111647),(1870,133052987965608),(1872,128658297061440),(1874,1026919682631073959),(1878,16980525146),(1879,127008761233591),(1882,12618009843414642122777),(1885,127005942538418),(1886,113810192195731),(1887,711652313672720417),(1889,127006546411689),(1890,10604068894),(1892,1121521114201645228),(1894,9150634513636217192607),(1895,1053941280395296874),(1900,128658297012282),(1902,309512515282083774287235506190),(1904,15200680102428179562528),(1907,16242262246),(1908,16980525286),(1910,1089956878240948315),(1911,98967590600800),(1912,702645114417979425),(1913,544755279439118145865691332752),(1915,8633913992795328405639),(1916,16242270298),(1917,1090000306399584283),(1918,477896845173195353846318374943),(1919,8855378519866314465441),(1920,10552627581337849225230),(1922,869298093987979409),(1923,132502560841867),(1924,1012654900665982928595003195398),(1925,5111707026057354508643886771110033),(1926,792357796103220073476047437872),(1927,106115489857681),(1928,132502560956561),(1929,20771215915288153484462606280588328994),(1930,1121529912375124149),(1931,1085495067438227601),(1932,36272091504896278249619513),(1933,123315045737123898500644930),(1935,932347937874485393),(1936,1040445877024596103),(1937,87971601793169),(1938,1932097572362125344),(1939,12987070831177367158816),(1940,113811266027659),(1941,20771215915288153484462596383238602758),(1942,8634008573884658434183),(1943,87421711687819),(1944,1121530463808970936),(1945,56826044448500371395133588),(1947,106390084321065885076029457),(1948,8523364149784627757195),(1949,12765583798204147130397),(1950,188022327369750),(1951,963857191877664907),(1952,7932964730244871307328),(1953,8855419042361449373723),(1954,1139543212648169648),(1956,11806208971389213605905),(1957,113810863366283),(1958,66497856824778177679360139),(1959,133604488495134),(1961,1121528813870096557),(1962,537320986753730234229943689230),(1963,113810863341703),(1964,9187564045425672847533),(1965,8929264581950494130262),(1969,128658296766492),(1970,128653061644312),(1971,100616656527502),(1973,1139543210835968173),(1974,9150404794861318774800),(1975,7158165463545855164550),(1976,9298140877039728304144),(1978,16242270332),(1979,1121528813870317752),(1981,76167713706561583562072155),(1982,1292583126337929242),(1983,72846451628423431014645902),(1984,981886983952621703),(1985,72845418363038630533013646),(1987,66498483964537087903039633),(1989,321263112565330333312722423503567937839244),(1991,87421711638561),(1992,1094492919233421465),(1993,136905372786883),(1994,8634004053787322966044),(1995,702640713217089569),(1996,1089958531266961546),(1997,1121529912375025817),(1998,113643491624268673533354039),(1999,8154420235271450837128),(2000,5903674260600472608903),(2002,810742502202245148),(2003,1080962878159519856),(2005,9298244509318241558704),(2006,9298212975316300472413),(2007,73148535509381639148068879),(2008,73148904457772261544763447),(2009,73148535414770310765076503),(2010,1085495066498539680),(2011,16242262129),(2012,1026919682966642856),(2013,6862891410292029530143),(2014,8633945489401927565418),(2015,128658297274458),(2016,564558995374124356240726499467),(2017,869298093987930257),(2018,71334740848004539675189385),(2019,1589819052812550166),(2020,10551974491763392094230),(2022,309514329630138465305269288977),(2023,8855301930079440609313),(2024,86447125258922849435574286),(2025,711652310518341665),(2026,2398324455051618361358),(2027,711654513232846881),(2028,9150512885652569923662),(2029,9150566947541339070491),(2031,60147638590542702428028950),(2033,810742502202146832),(2034,1035914785915191329),(2035,9298275991627162722397),(2036,15436726368),(2038,9298239962829606887517),(2042,1121502421430018193),(2043,1080981568514555993),(2044,7600761203479598972961),(2045,8855139800492855271457),(2048,869295894763380881),(2053,8043649714780571410522),(2054,1085473625686122641),(2055,1035945575932190859),(2056,1085481873164558512),(2057,596757829619378413292138127536),(2060,1117012018358452376),(2063,8412584596254762442891),(2064,1089984369185792081),(2068,1040450275608486038),(2069,8412692695292820635790),(2070,69823878775441777262977166),(2072,9298244509318174482601),(2073,596757829139718026981033951408),(2077,8855401009271242760281),(2078,86446239585456102966550550),(2079,869295894494912657),(2080,932333094467510411),(2083,986376289995833483),(2085,4746470122329664754961400484814880),(2086,8043618171440365453455),(2089,720663362091008139),(2090,7158160953350030549130),(2092,8929066392227318677638),(2096,5866771760855215292512),(2099,127005942538416),(2100,16242311398),(2101,16108011726),(2103,136355147202680),(2105,138554170458236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172c1b985711e25 0x1d6c3d287650b9a 0xb9c17483b10ebe 0x25c467083c52042) (w 0x8bc11588fd104e 0x2604491889f00b2 0xba640086e50752 0x15942b185b11e31)) (q (w 0x172c60983f30dd6 0x1e943b287d30b9a 0xf141d8875f0eb6 0x3c943af43ef9246) (w 0xe6c19583b11bfa 0x23f4651840b077a 0x21346d8895107de 0x260c4b890211876))) (q (q (w 0x28405982e9047e 0x22c1af81eb10de 0x6ae0d581fe85d3 0x22c05981eb10dd) (w 0xdbc5fb89a487df 0x100683388c51f62 0x267c4c883f306ce 0x1d6c32d86610eca)) (q (w 0x33841e282e50762 0x21bc5f2880088db 0x126e02c822f0476 0x13464b890210c41) (w 0x329c170863705d1 0x260c4c58a2d0512 0xba615d840b0812 0xfac2d982cd1469)))) (q (q (q (w 0x33a43ce82e9109a 0x10245a984d11292 0x267c4c882bb0936 0x196c330870f0f4a) (w 0xea41d8875f18ee 0x11b447e89710dca 0x1b7463b42bb927a 0x21bc4138a6d12c6)) (q (w 0x23142048ca30472 0xba669890210096 0x213417482fb10e9 0x23f415d83bd0792) (w 0xaee4b8893d08da 0xba61f78fb303d1 0x42c11781190355 0x1ccc1f782e910de))) (q (q (w 0x23142c285cb0f52 0x6ea236c99f0096 0x11b442683c90b66 0x195c4cc86591322) (w 0x1d0c4cf8e9d09c6 0xbb417d82f305f2 0x6ee1f682bb12e2 0x1d6c3d287d305a1)) (q (w 0x2002168c3b10ebe 0x21ba236c4e31a62 0x1ea439982e91946 0xf24426846d0b96) (w 0x23144b882d1077a 0xb4615d81bb0096 0x16944b186dd1f6d 0xb464b882d108db))))) (q (q (q (q (w 0x46c50c8e0714a9 0x11f41b38827074a 0xd7c132825f17b6 0xea405983ef10de) (w 0x6ec02588c50576 0xe9224dc2d1133e 0x2f6c23e82c31432 0x21ba268c04b04ca)) (q (w 0x3a741748b53045e 0xb7c13984d106be 0x231415d849b05c2 0xb444cf81bb0096) (w 0x2c5c38783ee85a3 0x2d4c1d883eb0ebe 0x213402c83c90812 0xaec37283a905a2))) (q (q (w 0xafc22642d18376 0x10245a983eb04be 0x3b9a24dc04b00b2 0x12c12f844d054a) (w 0x21bc318882689a3 0x2a246518b6b06ce 0x134e02588c51306 0x8e44378c65104d)) (q (w 0x3a74144840b045e 0xb7c13684d307b2 0x13441af83ef05c2 0xaec37283a90936) (w 0xb440dd804b118a 0x6ec32c899e8377 0x19a20ddc2d11322 0x2692168c99f08da)))) (q (q (q (w 0x3b9c50c827b1972 0x3ec21afc2a50586 0x18c03988c509ce 0x1b7477382ad04f6) (w 0xae430d873680e7 0x337c2e586ef0922 0xfcc1418b9b0b4a 0x11b4039896288db)) (q (w 0xb7c168866506be 0x1f4c1f783f305c2 0x1c3c3cc87a50eca 0xb941d8875f0eb6) (w 0x6ec47e8ce1078a 0xea444f89710576 0x1b442008ee680e7 0x27820ddc3f306ce))) (q (q (w 0x15cc4a88827026e 0xf0c26785cd0aca 0xfbc17482e110de 0x1c3c4c18c771dce) (w 0xaee02588c50f4a 0x23f46b389a50da2 0xf0c17041bb8376 0xffc0dd897085a3)) (q (w 0xec43af875b0eca 0x21ba0ddc073134e 0x17bc462862905d2 0x362c63b8ee704f6) (w 0x2f2a1afcf450d02 0x159412489511e72 0xb7c36889a51dce 0x249425983ef09f6)))))) (q (q (q (q (q (w 0x1b4463b43c38abe 0x133c2e683c307ff 0x1c3c3d2897106be 0x11b609089508803) (w 0x45c08c89e1104e 0xba47d8886f06a6 0xb84136827b118a 0x31dc77383ef09ce)) (q (w 0x126e4c1835f0da2 0x2f2c369811900bd 0x159441389510222 0x157c27d89a50ae6) (w 0x9244b885b90b9a 0x3b9c32f84eb1606 0x133c368899918ee 0x228202fc9251306))) (q (q (w 0x31dc77386470bde 0x19fc3408d8b0da6 0x1cac3cf805f1e8a 0x2ab420087550936) (w 0x1c346144401877a 0x1cbc1958ecd113a 0x31dc773864704da 0x362c369835f1ed6)) (q (w 0x359c7a2867f0d02 0x2a241b3804b118a 0x17c77685ca8657 0x11b21afc971099e) (w 0x17f4413835318de 0xb8435f823304da 0xba41f783c310de 0xd9c02588c50812)))) (q (q (q (w 0x1f2c77385d71512 0x31dc4b882bb0eaa 0xaee3688d67134a 0x1cac3cf835f1d59) (w 0x100447e832b0576 0x1ab437d42bb877a 0xffc2758b030b72 0x3a7449289830cea)) (q (w 0x2312195c2f705e2 0xcfc75d89a50d76 0x3b9c34983450d52 0x3ba219fc6d10df6) (w 0x260c19f85b9163e 0x3a7417d88fd124a 0x209a1afc2f705e2 0x4644b884351d6a))) (q (q (w 0x1e2c174886f0c52 0x3ec41fb87650e56 0x286c63788c512a2 0x190432385d71dce) (w 0xcac1ff835f0ce6 0xb9417d88fd155a 0xea40dd83bd0576 0x37da0ddc073134e)) (q (w 0x1cc7ba42bb84be 0x6ec4cf8fb700e7 0x15cc36088268787 0x10060dd906887ff) (w 0xa0224dc39106c1 0x15f466d8cf9073e 0x126c4628bc512a2 0xfbc4c181e9022e))))) (q (q (q (q (w 0xe361c68c10873f 0x23f43a182fb1a95 0xaa442f8ee68937 0x23141c68d2289a3) (w 0x45c08e812b104e 0x13ee0dd88e289a7 0x15944d283971eed 0x2a8a28ac55f1c16)) (q (w 0x134c04588c5054a 0x7946558b910256 0xce4531452392e2 0x180609a8d228bff) (w 0x269a318c2fb1c41 0x6344a84647878a 0x63608c822d1c16 0x19c626680711c55))) (q (q (w 0x2a7437f80711c35 0x1ab67848e988d53 0xb7c537808b1e01 0x1b442c289a68d77) (w 0x1b7c62588e28d83 0x18143d846e3804e 0x1bb611c85de8dcf 0x138c49e8e731001)) (q (w 0x13237dc4cf09aa 0x132a13cc27904f6 0x272a37ec2e11c6a 0x33e42628bcb0942) (w 0x22c7e847079c6a 0x924288879c8e2b 0x408426a82a68e4f 0x19d432a42a78966)))) (q (q (q (w 0x2da436886350592 0xfd226acb511672 0x1e7c2e5849b155a 0x169c3cd8a370ede) (w 0x11cc24089630b6a 0x9c05982e309aa 0x126e0e283a905ca 0x23f452085b31ee9)) (q (w 0xa9c32d899f05f6 0x126e172849b127a 0x302c6728ead0479 0x23f44a88aad0a2a) (w 0x219c4cf82fb0b7e 0x266463b8ee70cae 0xb940e2849b0bae 0x11b4528423d8752))) (q (q (w 0x9b446285bf11fa 0x267c1718aa305f6 0x31dc77386570166 0xb9401385d71332) (w 0x31343ca8b9a88db 0x18d60138f750937 0x8bc4cf810b0355 0x12c17d82f91ad2)) (q (w 0x12044b1863511fa 0x2cc17184d508e6 0x209c23682e51306 0xa6411e884d0232) (w 0xd7a085c0270786 0x9c32083e30656 0x6ae17b82f11d3a 0x6ac4d385251df1))))))) (q (q (q (q (q (q (w 0x267c17d88fd06bf 0x42c49e82a70cb6 0x213408c882708da 0x9c1e18299047a) (w 0xe54715410b85ca 0x2cc54381b5035a 0x2a0c36f8c771dce 0x30fc6a741ad853a)) (q (w 0x1bd40c5884d0232 0x238c0858185150e 0x267c63b85d7035a 0x6d677389990cae) (w 0x120c2678fdf16a1 0x14540da89630fba 0x9c3ce86f512a2 0x3b9c43380b30bae))) (q (q (w 0x45c4cc8657133e 0x61463b8a870776 0x6d60d688e30216 0x4b457c846d104d) (w 0x31dc54381b5001a 0x6b4471810b030a 0x1e942e0899e836b 0xfdc4d3876d0356)) (q (w 0x200447e836d18be 0x258c4268c6b045e 0x9c36e8a251df6 0x238c085818505ca) (w 0x23f21cac1b5035a 0x1ea417d876f17ce 0xa9c32d85cd133e 0x25447058395127a)))) (q (q (q (w 0x4b40a088c5104e 0x4fe1728027027e 0x172c027803d1e55 0x1e9401d80bd017e) (w 0x31343b5876d0e2e 0x6ac47e8827134e 0x267c42682fb0232 0xa9c32d823d1002)) (q (w 0x24f404582d5018e 0x4fc543820103f6 0x2604491889f01c2 0x42c0c282e5004e) (w 0xee0da81ad11c6 0xb94013835f0489 0xbec47e82fd054e 0x213201ec65b133e))) (q (q (w 0x3e6408c82ab047a 0xec11f8201036a 0x6b4471810b030a 0x2f627a8950809f) (w 0x1e7457b8db7099e 0x9b43b68beb0f4a 0x23f41b68a5107ee 0x3bec462884d045e)) (q (w 0x209c01e893d0c5a 0x8040fe8117009e 0x6140da803b047e 0xb940d688e30216) (w 0x2ec2e6403b804e 0x1d5438f87a502ba 0xdb44a883531c16 0x1e74462814114a2))))) (q (q (q (q (w 0x9c08b8dc90c5a 0x2cc170826d104e 0xf601d8a6f0556 0x66c20082490f39) (w 0xaac14c8027030a 0x13e53782a911c6 0x8bc400803d11f9 0x13c5438a2518d6)) (q (w 0x3bec039403d8076 0xaa4471803d109a 0xec5378299004e 0x258c3698076807b) (w 0x614027c18b144a 0xa6401383a90376 0x2a1a05dc84d14de 0x2fe14e8abb20b2))) (q (q (w 0x17c063c6fd0d01 0xfcc62583bd134e 0x1d5444a87a50eca 0x8bc47e836d06a6) (w 0x2ec0c28a2515de 0x231405f88e30376 0x195c124827b133e 0x9b401e89991dce)) (q (w 0x29bc059829905c2 0xf6413803b004e 0x26941b883151df1 0x269c01385fd0c0a) (w 0x23f408b8ae880bf 0x1dbc3ab8c4b06a6 0x63481040bb804e 0x161401385c90b96)))) (q (q (q (w 0x2fe01e8c770f52 0x23f44d280d91945 0x2ec1b3836d06e2 0x9b436889a7017e) (w 0x267c63b88270076 0x24f433089910cb6 0x189c01840bb807a 0x102c516829516fa)) (q (w 0xc61178ca31b62 0x31dc3b780bf1ee9 0x1b8c7ba40bf807a 0xc447e836d017e) (w 0x2ec16e8e0f0f3a 0x31dc413803b1306 0x19844c8865b133e 0x3a72018c03d127a))) (q (q (w 0xf1419c85d516b2 0xa9482a89a714c6 0x23f416e8e0f0da2 0x2494025827b20ce) (w 0x264463b803b004e 0x2f205dc93d0cc2 0x1e7405081412042 0xd4c1368e0f05c2)) (q (w 0x1db408b88950f4a 0xdb44498c730eca 0x209c01d802707da 0x2ec4628031109a) (w 0x3bec0dd40bd807a 0xec01382dd0532 0x2314018884d18ee 0x24f432d899f0176)))))) (q (q (q (q (q (w 0x2d4c74e40bf807a 0x1b4402c805f1f6a 0x2f447e80bf04e6 0x31dc413803b0062) (w 0x19844c8865b133e 0x2ec46283a9127a 0x37246d04031807a 0x1d2018c03b0062)) (q (w 0x1ea45cd81f30e52 0x172c3ad8a37023e 0xf2405c8c3b077e 0x269c42689630a7e) (w 0x2004810819b035e 0x3c445fd826d0da2 0x6140dd829905ba 0x227c05d88c50062))) (q (q (w 0xec01389251246 0x267c32f8c77104e 0x24f433089910cb6 0xf463b86af007a) (w 0x267c14c81ba8063 0x266463b865714de 0x6b4471803b004e 0x7fc3688076807b)) (q (w 0x3e640d681190166 0xf4018803b0af2 0x1ca4137405f830a 0xf242e587a90f42) (w 0x1b440d789a70a7e 0x267c0dd829917f6 0x17c49e90210cb6 0x3e645d08801007a)))) (q (q (q (w 0x9c49281850af2 0xc408c884d0076 0x7ea02fc1ad11c6 0x8fc368812d00b2) (w 0x16203ac11905be 0x62c0fd89630da6 0xa6415581bb1f32 0x24f432d899f00ea)) (q (w 0x464426803b004e 0x17c0d688e30062 0x2a1c1558f9880b3 0xc401d805914de) (w 0x13c01e403b80be 0x238c02f803b18ee 0xc408c884d035a 0x9ec59781528063))) (q (q (w 0x3470780ab00e2 0x594569403b8492 0x7840ec8c3102d2 0xab408382bf0582) (w 0x21344b1803b0f3a 0x238c0dd8187032a 0x9c4928983053a 0x3b9c124803110de)) (q (w 0x266432b899f18ee 0x13ac341403d8532 0x7844b18c310c0e 0xafc16182c1032a) (w 0x260c47182ad0376 0x13e14c8027124a 0x16944a8812b0e45 0x23144b183b7134a))))) (q (q (q (q (w 0x298c37089a70dce 0x13c268831b0daa 0xc44378027020e 0x175c4cc8657133e) (w 0x3b9c124879d007a 0x4ac5a4404f98ee 0x258c1db818912a2 0x175c018886f004e)) (q (w 0xc9a02ccee718ee 0x254409585151f8e 0x16cc4d280590e4e 0x269c37388c509fa) (w 0x42436a8a6301fe 0x21bc01384d10636 0x266432b899f0062 0x3b9c124879d007a))) (q (q (w 0x166027884d18ee 0x16447181870375 0x21bc013804f109a 0x266432b899f0062) (w 0x14545c1404f8532 0x23144a884351f66 0x9ec4f084cf099a 0x2ac44080711712)) (q (w 0xf4027800d1c1e 0x21bc01389251306 0x267c7738c770062 0x254201ec9990cae) (w 0x278426784cd06aa 0x2ac44080710076 0x31dc018886f1306 0x16243c3403b9dce)))) (q (q (q (w 0x7c04686710006 0x23140f687151abe 0x1e7c75787330f16 0x146c40084350f52) (w 0x2c0c2778c510b9a 0x260c491889f099e 0x31dc2eb8027124a 0x266432b899f1dce)) (q (w 0x7e018886f023a 0x195c4cf82d118ed 0x2312027cee71332 0x270c75785f70b76) (w 0x7b40dc872f086a 0x2694027808b05b2 0x382c08e801f16fe 0x175c018886f004e))) (q (q (w 0x3844cc8657133e 0x924413803b0f3a 0x10ba00fcc771dce 0x269439388c5022e) (w 0x32c41db8eaf0abe 0x7c4a884451796 0x249401e88270076 0x31dc77382490bae)) (q (w 0x7e4cc8657133e 0x26942028d6701b1 0xd9c1b6837111fa 0x284c397870d06a6) (w 0xee018886f0236 0x2dfc30284c30be5 0x1aec2b28b8e807b 0x133c5818abf12a2)))))))) (q (q (q (q (q (q (q (w 0x13e01389251306 0x3a5437b8a2d00ed 0xd9c202840b0cfe 0x260c7ce8e9b11fa) (w 0x1c344e1803110de 0x2544383867e80b3 0x24944c1872f00b2 0x2314124879d04da)) (q (w 0x404a02cc5fd04f6 0x3c0442989510e4e 0x1824018802700b2 0x175c01e89a5009e) (w 0x9b4462803b104e 0x3ca43ce82df0116 0x3b9c16e827b0492 0x31dc4cc8657133e))) (q (q (w 0x15940958a568077 0x17cc4a884350d76 0xc4437803b18de 0x269416e827b118a) (w 0x195c4cf82df007a 0x175c63b8ee71332 0x13ea00fc01f0077 0xf616f8ad90532)) (q (w 0x21bc013808b03ce 0x1e4357404f8062 0x72c36f801e80b3 0xc4437802703d6) (w 0x2e8c174405f803e 0x3be203ac0270dba 0x196c4cf804f1376 0x2b644718075127a)))) (q (q (q (w 0x21bc013805f0116 0x13e462801f0062 0x1ca02fc0790375 0x1d601382df0532) (w 0x2944008f371ee9 0x21bc013819500ea 0x258c357899f0062 0x1cac3cf801f0dba)) (q (w 0x133c5bf4075809e 0x16941ff85cb134a 0x269c77c80271cf6 0x7c03a80778da2) (w 0x13e027872b0f3e 0x169425d81950d5d 0x1b444d386dd12c6 0x21bc013804f127a))) (q (q (w 0x17a027c01f0062 0xa64018886f004e 0x9ec16e82a911c6 0x254202fc01f009e) (w 0x45c2698c3d1732 0x29440082eb1382 0x17c4cf865b127a 0xd9c04582a9054a)) (q (w 0x419c47e82e105ba 0x9c027804b04f6 0x13e00f803110de 0x200439687d50001) (w 0xa6416f80a507de 0x16940ca8401078a 0x1b7436f896311c6 0x9c1a6804b11fa))))) (q (q (q (q (w 0x198449e803110de 0x13c4c886d1134e 0x6542004001803e 0xb7c36e829912c6) (w 0x7c018886f004e 0x31842e5405f809e 0x1cac14c879f1ca6 0x16940ca89f70376)) (q (w 0x17c04586dd12c6 0xc4437802711c6 0x19644cf86d1134e 0x400f804f1322) (w 0x13e2000c01f0dbe 0x1b7c59088e30256 0x172c248851d08ae 0x16941c58b9b1cf6))) (q (q (w 0x1f543cf86dd12c6 0x1cac070875d151a 0x2c41f7879d0e5a 0x21bc01389810116) (w 0x42bc81850062 0x269c330893d0cba 0x3b9c4c886590da2 0xa6420088e2803f)) (q (w 0x13e01382df15b2 0xd8447e83670dc5 0x3cc07c87650096 0x7c3ce872b118a) (w 0x269c02780b107de 0x3b9c330893d0da2 0x15e40c280271322 0x1e7c03b401f8002)))) (q (q (q (w 0x298c46282e90e56 0x9243ce80f301f2 0x40c280270af2 0x13e018886f003e) (w 0x17e01386c117f1 0x2b6414c807311c5 0x17c40080a505be 0x1cac3cf804f133e)) (q (w 0x3e453188c505d2 0x15e4124879d01e6 0x7c0008185004e 0x39ea027c03110de) (w 0x13444b189a70a2a 0x6ec47181b70daa 0x32dc4a8803b0532 0x2314174872b0f3e))) (q (q (w 0x1e7407980f914c6 0x61401385790492 0xc4437801f0002 0x13c4cc8657133e) (w 0x2a345cd8ef8803f 0x12d425c81eb0e5a 0x614018886f004e 0x24f436889a70002)) (q (w 0xf201dc01f18ee 0x1e7c310403d804e 0xf404581eb0e56 0x267c36889a70076) (w 0x7c49e8c770cb6 0x21bc0138001030a 0x313435740018062 0x23f4368801f934e)))))) (q (q (q (q (q (w 0x401382e505f6 0x26940df801e8077 0xbec47e83f706f2 0x7e00082e5004e) (w 0x7ac39587650075 0xf6018886f004e 0x179c0bf843f06fd 0x43c3ac850113d2)) (q (w 0x1ce438188e30e76 0xf341e283cb109a 0x2604491889f079e 0xcb430c803110de) (w 0x13e413811706ce 0x16cc0e4810102f9 0xc4013884d0482 0x17e00082fd05f6))) (q (q (w 0x3a429086b70e99 0xebc37786eb069e 0x13c36f88e303e6 0x199430c8923113e) (w 0xbdc74e82fb11fa 0x157c046808f05e2 0x55c3b387d50eb6 0xec3b2872b03d2)) (q (w 0x417e88010126 0x21bc013803d0116 0xe7a027cf750062 0x14f470186c9158a) (w 0xe1c5ad872b0dbe 0x231441389a50eca 0xdac1bb8379003e 0x9c4928367009e)))) (q (q (q (w 0xbdc74e82fb11fa 0xf4049893d05e2 0xbf4400803110de 0x191a00fc55f0002) (w 0x3a42f383af1dd2 0x1d043a287010e76 0x248c44f83c3053e 0x9c39581e90eb6)) (q (w 0x5fa027c03110de 0x269c014805f021e 0x179c1a68ee919f6 0x1c243a4873b0622) (w 0xb8c1d780e90006 0xf0c02782990782 0x248c44f86df11c6 0x3a7419686650c32))) (q (q (w 0x23c04582f105ee 0x200401e8093011a 0x1c943ad855f05fa 0x1cac0f481170ece) (w 0x23f400f83f70eca 0x9c00082e505f6 0x1562001c03110de 0x1ab44d2848f1296)) (q (w 0xc4138cc50ae6 0x260c4c08923113e 0x200401e808d011e 0x7a408b855f05fa) (w 0x7c1fb87650e56 0x417282fb11fa 0xe018886f004e 0x15cc46283851349))))) (q (q (q (q (w 0x13e018886f0236 0x387c3848f1b0b95 0x1404091856f0ad6 0xe341cb88c5134a) (w 0x1b444d3804f104e 0x1cac3d281e90006 0x7c1fb87650eda 0x9c4c08923113e)) (q (w 0x3a7417d88fd05ca 0x23404782f105ee 0x417e8801007a 0x258a001c03110de) (w 0x173473d84cf1bc6 0x1dbc01d401f804e 0x3dd449e801f0f52 0xf404580930006))) (q (q (w 0xc443782fd1002 0x148c7d740038002 0x9c4c18b911956 0x196c49e803110de) (w 0xc4cf86591322 0xbbc2698ba8803f 0x10d4222880112a2 0x9c00f86fb09c6)) (q (w 0x24f4000803110de 0x267c32c89910cb6 0x134c6e5401f8006 0x20044a887db05de) (w 0x138c2e286f9066e 0x133c33384db09be 0x21bc01389811246 0x269c2af80010062)))) (q (q (q (w 0x24f400f83ff0da2 0x267c32c89910cb6 0x1614612403b8006 0x269c018886f004e) (w 0x2d6a01dc03b0da2 0xa944628ccd0722 0x254470584d30256 0x269401d81172052)) (q (w 0x264400f855f07fe 0x267c32d8659127a 0xc443789250006 0xc402c886e8007) (w 0x23c67140038006 0x3d244a882571e02 0xd9c69188c50b7e 0xf343b7873307ee))) (q (q (w 0x227c73d8a7d0f52 0x21bc01389811246 0x31dc2eb82e50062 0x23f47738867065a) (w 0x267c17e880105f6 0x400189990cae 0x14547ad401f8b4a 0x3b9c4338c770abe)) (q (w 0x266432b899f0002 0xb5c69c403b8006 0x365c2a4403d93c2 0xb5c0f6872f0f1e) (w 0x134c01d80270116 0x31dc14e803d12a2 0x219c13289830bae 0x3b9c018886f0002))))))) (q (q (q (q (q (q (w 0x2b942e6404f8006 0x1cac3c7879f0a92 0x7c4d340598e5e 0x7a437086d512c6) (w 0x2544269804f00b2 0x260c14e803b007a 0x175c018886f004e 0x3b9c433826518ee)) (q (w 0x173200fc0030002 0x29f43d285af1c3e 0x297462683c50eda 0x1644dd80c912c6) (w 0x9c4c08923113e 0xbec47e8c7705ca 0x7c47182fd1002 0x266432b899f0a2a))) (q (q (w 0x4433826509a6 0xc773803110de 0xcfc33985f68077 0x172419584350b3e) (w 0x1e3c3cf89a70a92 0x1cac1de83c5155a 0xb5c0f68a1d0e5e 0x1454269803b0116)) (q (w 0xb94018886f004e 0x3b9c43382650bae 0x195c4cf82fb11fa 0x238c00080031332) (w 0x16fc4a8401f803e 0x3b9c32b899f003e 0xc2eb899918ee 0x124c18b40018002)))) (q (q (q (w 0x2f242c982b500ba 0xe6268765146e 0x394a000c00112e1 0x1b5c000401f8ce6) (w 0x9c32b88f8804f 0x2a7a01dc04b0063 0xe3c30587730986 0x152201eca3d0c0a)) (q (w 0x23fc2b486bf183e 0x1e3c01d88fb007a 0x8340f6872f1386 0x45c09783671022) (w 0xe245318ebb11de 0x2ac42c887d0646 0x12c47a80b30162 0x2d3a01dcc9f004e))) (q (q (w 0xf675d90670632 0xec027c0270f11 0x341a01dc04b0fd6 0xc2c02cc277051e) (w 0xb8455182bd193e 0x176025827b0076 0x80c26784351c9d 0x15a453a8b3916a2)) (q (w 0x204459788ef029e 0x1b40068005022e 0x1ce3c4805f80e2 0xe0c51e88ff004e) (w 0xc6453188f5007a 0xaf402e82f71afa 0x9ec01d82e11546 0x2d1a02ec04b193e))))) (q (q (q (q (w 0xec02e80758db6 0xee64f802704f6 0x1d202ec09311d9 0xa3c61b40758116) (w 0x38f472640778096 0xaf40a780771d76 0x1d4006800505c2 0x22c551827b193e)) (q (w 0x1de02580270076 0x1d403b813500e5 0x22c551827b193e 0x1ce02580270076) (w 0x327c53182871c99 0x12c13d82e11546 0x35f451e830a80ef 0x23fc02c80798096))) (q (q (w 0x1d4002807700e6 0x2a8c15e8c9f004e 0x9ec01d808b05c2 0x111402e40598096) (w 0xa4c0a48a9f10b2 0x22c170804b050e 0x24c42c405d84f6 0x2f0c02f814911da)) (q (w 0xc647c888ff14c6 0x16402e8d7d00f2 0x22c55182e1057a 0x9ec47587eb0076) (w 0x2d2a01dcc9f0096 0x12c01388f905fa 0x29402740598076 0xec02c827b05c2)))) (q (q (q (w 0x3d4c1f4403b8096 0x16632d8824809f 0x202ec6db0001 0x1b3c000405f8db2) (w 0x3eac7198d8280e7 0xac203ac04b05f6 0x111423a40778852 0x2361868eba80f3)) (q (w 0x312a047cc8d0001 0x2049c3c51366 0x141c00040b9852e 0x196c41788168177) (w 0xbf41718b47104a 0x202c6e48033006a 0x2840ff80f3033e 0x205ecbb51e46))) (q (q (w 0x66c12640bf9b1e 0x36c440540ff833a 0x170a080cf2f1802 0x2f440341099906) (w 0x4a440e8fd307da 0x9c24640bd8406 0xbe45fd410b899a 0x202c04a81fd00da)) (q (w 0x7fa08ccc01102a 0x3f5c08c81410142 0x207405e88110406 0x209409088c28233) (w 0x47e039899c823b 0x2091c69d0001 0x1a84000413f9526 0x10a4230809e82af)))))) (q (q (q (q (q (w 0x1a7c000409f8c2a 0x5a653d800082cb 0x5fe20486451f55 0x20c4c5d10001) (w 0x17c338418d9e2a 0x132c33b8df48357 0x2cec00041ad8be6 0x1dcc347860a836b)) (q (w 0x1e2c25e8c74836f 0x4ac3d4879f0e66 0x2a343ea8dd68377 0x72605e8810837f) (w 0x3aec83383190c2d 0x79e77e8d7a8397 0xbbc17a87e50c2d 0x78c2548ef283e7))) (q (q (w 0x3b72100c3430682 0xf141d7420d8116 0xbc4745423d832a 0x9062878000847f) (w 0x212bc3190001 0x1a94000426f863a 0xa1e351800084ef 0x2149c6910001)) (q (w 0x1a3400042978d16 0xa7e2858000853b 0x2153c50d0001 0xc8c00042a98a26) (w 0xad649480008563 0x215ecca90001 0x3e4400042c19e9e 0xb56746800085a3)))) (q (q (q (w 0x2174ca290001 0x28f400042eb9b22 0xc5e62980008623 0x218cc3b50001) (w 0xe24000431b9086 0xc8e2f58000863b 0x2193cc150001 0x3994000432b88ba)) (q (w 0xf601e8000865b 0x20dbc1b70001 0x72c000433f9f36 0x72e4f888e08003) (w 0x2782196c27b0659 0x36454443558166 0x2d1206ccd6705f6 0xbec0bf435f815a))) (q (q (w 0xd8612f8ada82ff 0x23e209ec13d08bd 0xf242d443779696 0x23ca1bcc18b0b5a) (w 0x2cbc649806f0226 0x24043c48d2d088a 0x3a089c0a711f2 0x2d02177c2f505de)) (q (w 0x1e221bfc87d1b02 0x23d40898f4106aa 0x6745404113804e 0x8641138840870b) (w 0xe1e54c8a448433 0x17241728abd0f51 0x1c4537438994fa 0xe2e0598b2f139a))))) (q (q (q (q (w 0x25921c6c06d1e99 0x360a1cac9570aca 0x12c17d8e0f19f2 0xb4c373439f800a) (w 0x19cc2fa42d39aaa 0x11dc41a43af9c86 0x20ea1dac8f911da 0xede2d68e250cbe)) (q (w 0xfcc10181fd0411 0xedc37787db0ede 0xe345f883b51622 0x10dc1a086530686) (w 0x1b403480731b26 0x18ac02e82c3055a 0x16321dac6370532 0x2f321ddccd11f2a))) (q (q (w 0xeec51b87d319b2 0x383c2f6829309fa 0xbec6f68075076e 0x18dc5f883b5073e) (w 0x2b9c2168a070c9e 0x194c1a1838d0672 0x10dc1a082ad00e6 0x17431582c31b26)) (q (w 0x2264315807319fa 0x37421a1c05f0c56 0xf421b8e4b04ae 0x17415685e31112) (w 0xb0c31580730c9e 0x17c3158898871b 0xf145448788876b 0x315c2d286ef077a)))) (q (q (q (w 0x193c31b8bf119fa 0x18ac161807300ba 0xefe3e983b50686 0x197c4a08a0511d9) (w 0xec21e1cbf11e1a 0x1e241e289d50b16 0x1e221e5c2e505f6 0x205c1de83c51bda)) (q (w 0x2aa4278811b0762 0x2e241a981171502 0x34008829904da 0x173a1e7cbf100da) (w 0xf3c72183af0796 0xa6431b85e30cbe 0x17c161864f055a 0x1cc67e805d17e2))) (q (q (w 0x16944b643af8c56 0xb9417d878913aa 0x2fc4161864f0c6e 0x18ac0398cfd00ba) (w 0xf146f688f88797 0x46c1d88823077a 0x45c5408aa9032a 0x383c1368b8906a6)) (q (w 0x2fc467e83af0796 0x22543ad87af19ae 0x193c14c85e3077e 0xab4036800d0022) (w 0x17403982c30c56 0x358c1da8343071a 0x34bc29643438c56 0x1bbc51f83ba876b))))))))) (q (q (q (q (q (q (q (q (w 0xf6414983b709fa 0x10dc2f68bf119fa 0x1a0464d8c231c1e 0xef41cf82fb0e8e) (w 0x335c1b783b51512 0xab4006864f0c6e 0xb0c57384a7085a 0xe3402e80730c56)) (q (w 0x17c44c834306ce 0xd0e3158dad0c56 0xe3618885d3062d 0x1d6c3d783af0795) (w 0xd9c1e18765112a 0x1b9c7988e8505ca 0x335c0ab82d30c0a 0x129c2128437071a))) (q (q (w 0xb0c327834315ce 0x18ac02e805f00e6 0x17c44c862b1ac6 0x17415642d38c56) (w 0x18ac57384e71102 0xd0e03982d30586 0x194432784a71629 0x18ac16182d30686)) (q (w 0x33bc0e181de85a7 0x25cc79d884e8387 0x230432b88c28687 0xebe11380bc873f) (w 0x21aa1dacc0120c1 0x30ba1dbc8490416 0xeee7978d951ac2 0x35a1dfc4272031)))) (q (q (q (w 0xe7420343c382e6 0x84410b880d115a 0x3fd46738f048797 0x8441138855115a) (w 0xfb61018c46879f 0x9cc17a80a105c1 0xfbe7978d6085eb 0x7e406b807b1ac1)) (q (w 0x230c32b862283f3 0x171a184c30907ff 0x29bc45944018f3e 0x3c44461445d8cb6) (w 0x3c1468282bf08ba 0x117610183090816 0x1174406821b1171 0x87c45c445d9062))) (q (q (w 0x1176418845d0fce 0x117442a820b1171 0x14ec59a445d9062 0x88445c4461885a) (w 0x1176418845d115a 0x36944568b8b1c51 0x117410181791ac2 0x11de6d288ac88db)) (q (w 0x43c0e68e2903f2 0x35c06e807b08da 0x36920fcc45d0406 0x100c43b88ad1f42) (w 0x80c0eb81cd020e 0x22b20ebc45d00f6 0x3584236cda50816 0x1ec10181d702f2))))) (q (q (q (q (w 0x38a2067c0cf08ba 0x170c6b0448187b2 0x74c24088ad1b4a 0x22f40c18179135a) (w 0x74e22e82031162 0x22b4249c3bb1b49 0x74c0878e29094f 0x80c0fc80cf01aa)) (q (w 0x26c43b41d388ba 0x41c236809b812a 0x80c22e81d30196 0x3cc01688768197) (w 0x21140bc81f980ce 0x22c445e80cf0196 0x32e0e9845d0406 0x80c06f84811c6d))) (q (q (w 0x30c20540cf88ba 0x3cc6d288ad019e 0xb40658d6110ee 0x30e0e9820302f2) (w 0x19c0a9831b03b5 0x3404a807b0132 0x80c0bc802d0186 0x11da061c1d308ba)) (q (w 0x75c06f40cf9c52 0x32e06180cb0406 0x32c22e810f019d 0x74c06181070136) (w 0x13b40f140c388ba 0xe4c1cc8e2919ce 0x117410188b1117a 0x124a065c17502de)))) (q (q (q (w 0x22b4067c45d0406 0x117410183ba83a7 0x341404080ca83af 0x32e061845d03a6) (w 0x41c0e68fa110ed 0x32c1018d6102f6 0x22b46d2845d00f6 0x30c22e80811a0a)) (q (w 0x74e16283e8839b 0xeee22e83ef1b49 0x339c06a81f903b1 0x80c1c983991c52) (w 0x22b20fcc16108ba 0x73406181f90776 0x7e66738fc2839b 0x33c45683991c52))) (q (q (w 0x30c06581cd111e 0x76a061c45d0406 0x26c02f81070172 0x80c67388ad1b4a) (w 0x1a406840cb88ba 0x444083843310ee 0x80c45888bd03b2 0x32c64840cf88ba)) (q (w 0x5f40ed80cb966a 0x26c09681070146 0x339c45683a31b4a 0x22c445e8265019e) (w 0x5f2067c45d0406 0x26c051812d0196 0xd041ec88ad1b4a 0x2dbc0878e3703b6)))))) (q (q (q (q (q (w 0x80c45888bd019e 0x7e4456409b88ba 0x117404d81591b4a 0x314022803f008e) (w 0x129a04dc0c30182 0x1174101809b07da 0x129a04dc0c3018a 0x11422e820319ce)) (q (w 0x5ac20340c18186 0x80c0eb8da5115a 0x3f0a062c0c30182 0x33e68280cb85fe) (w 0x33c21184610b05 0x33e10188b1117a 0x10cc4f2849f0991 0xfc06780b9064e))) (q (q (w 0x21541e5809b008a 0x22b406082031172 0x117461881d71b4a 0x22c40618047117a) (w 0x38a4201409b818a 0x1174101810f02e2 0x3346828402818b 0x31404d81e30102)) (q (w 0x3040eb8da5115a 0x26e22e82030186 0x28041488d6102f1 0x85445c40c19a7e) (w 0x339c06080c390aa 0x1f9c22e8203080e 0x328c06140c18136 0x34141ee81e3058e)))) (q (q (q (w 0x1f9c22e82030182 0x8a445c40c18136 0x1f9c06080c5915a 0x3143f340c18136) (w 0x29ac43b40c58136 0x184c1018b0502b2 0x1f9c45c821510aa 0x2152066c45d0136)) (q (w 0x117445c82151f1e 0x160a067c09b0fce 0x5ec7cf839d0172 0x68401285bd02f2) (w 0x33c6b0887703fe 0x85442a8613019a 0x80c06080c51172 0x26c3f3845d00e6))) (q (q (w 0x41c6ba8876804b 0x2ed422e8203004a 0x1f9c061845d0406 0xbd445f40258136) (w 0xf3c5aa8ce70cb2 0x215411287e71c52 0x89c45682030422 0x1174012880d1172)) (q (w 0xd8417588be8137 0x22cc14480730cc2 0xa5404d88c31e2e 0xf3c5aa8ce70816) (w 0x80c11287e71c52 0x22e411388ad08ba 0x328a04dc025101a 0x844456885507b2))))) (q (q (q (q (w 0x94406845d044e 0xc243f3409b8136 0x203411388ad044a 0x9645c809b004a) (w 0x26e08b90291835 0x38d457384a1098d 0xb842778e491646 0x169c5e640c1814a)) (q (w 0x277c47f40c39132 0x20cc11088d6818b 0x1d2c42b40cd9196 0x20cc46a88d711a6) (w 0x2592067c34d00aa 0xa8c79440d18686 0x97c150844c82b3 0x6865d7895682e3))) (q (q (w 0x736427818b12c9 0x291443d89f91cf1 0x75e045887d111a 0x1ac20fccbb313f5) (w 0x2442150c20907c6 0xbae0058011192e 0x3a184c015158d 0x1eda1a1c3930732)) (q (w 0x5a1d1ca450416 0x29121ddca45042a 0x177c6bd43cb8276 0x3cbc600887c879f) (w 0x39b447943e99b62 0x219210cc1c90432 0x87c7d243ed9fae 0xe8c42e43ef9fc6)))) (q (q (q (w 0xe8e0058011002a 0xe1e05380ad070d 0x5c522822910f9 0x10602081788847) (w 0x36b222eca390b95 0x10ca230cc570aca 0x11b62c18f9317ee 0xd5a23bc7df0fed)) (q (w 0x182a1abc4cf16fe 0xbc47bb8bd3068a 0x109c506434585ee 0x1cd42348dbf0112) (w 0x25ca044cce905c2 0xdbc1f944699b9a 0xb7c07f80888903 0x28417a8ce91292))) (q (q (w 0x2ccc480408985f2 0x2fd422f44939622 0x33244bf44a79b5a 0x1204517835c897b) (w 0x1346013897a898f 0x256a269c14b0099 0x1fe4114852500be 0x394426782e505fa)) (q (w 0x35f42f185e10cf2 0x99c13188a912d2 0x1cc02e88db04d2 0xdbc2b2866c84c7) (w 0x98c32b897e84cf 0x195c25e426389a2 0x98e131802712f6 0x2912134c3d50811))))))) (q (q (q (q (q (q (w 0x27ec04c84bd992e 0x135607b8e7889a3 0x1de426c808717d1 0x10b407a8ad489b7) (w 0x39fc28c40f584c6 0x32fa26fc4d909aa 0x11cc368886305b6 0x146426685e91612)) (q (w 0x91c3c587c50d7e 0xd4016854710e2 0x3cfc0a784db010e 0x3dc27e811709be) (w 0x2184434804b10b2 0xe4400080f489bf 0x7ca000c4d90272 0x2e0c16d89fb0542))) (q (q (w 0x4438856517b2 0xb843388063086a 0x1f0c13d8aa3099e 0x218402581170d0e) (w 0x10a46cc886509b2 0x137c07b8e110a2e 0x602f84d90156 0x17f42a38a590d7d)) (q (w 0x21c13f8871048e 0x45c79f814f09b6 0x12c42c80f709fa 0x600084df10c2) (w 0x279c21c40f58176 0x2a6a03bc26300ee 0x1de407a8077090a 0x154c07b854f19aa)))) (q (q (q (w 0x133207ac4190002 0x42a980f509aa 0x3d605284cc8003 0x9640cb830b05b9) (w 0x10640558cd3049a 0x153c66a804b01ee 0x98c20c843901ea 0xb944e040f58176)) (q (w 0x65e7b782dd06ce 0x3df207ac0f50999 0x25aa0f9c9bb032a 0x252c0d182478a4e) (w 0xb8c551835918da 0xd6c692848500e2 0x153c66a80f50832 0x21f213fc26301ee))) (q (q (w 0x1ac669824d032e 0x45c4fd827f0116 0x402580f70832 0x3d607a854f19aa) (w 0x106426580bb13c9 0x3d607a80a504c6 0x53c1dc80270295 0x1df20cbc0f501ee)) (q (w 0x65c09c827f804e 0x2fc676413981ee 0x10ca05fc517085a 0x2bdc1ad8b71053e) (w 0x2fc131802d0832 0x4e42fd8251005a 0x2fe66980f501ee 0x12c24184d10999))))) (q (q (q (q (w 0x2d740ed4139800a 0x1426889fb00f6 0x65e02582090406 0xa7e032806f03b5) (w 0x366428b8531032d 0x7cc46b41398272 0xd6436581a312ae 0x2a8c1718f4b1bfe)) (q (w 0x1427e81170f86 0x10a461080010272 0x3d402e85170a5e 0x1ac038847301ee) (w 0x17c05f8cf7017e 0x2fe11b8e8680d7 0x61405f805d0c91 0x17427240f583d2))) (q (q (w 0x2fc0368aa28273 0x1e4c39980f50412 0x14c404c804b0a96 0x2a7409c84fd086a) (w 0x3d66cc85170852 0x1f0a0cbc21711f5 0xf211bc42915aa 0x9ec1708889196a)) (q (w 0x98c11b80ab1546 0x145c2148a9d01ea 0x53c000811700be 0x1ac2a980f7006a) (w 0x1f240458aa281eb 0x9343dc8431009a 0x97412d8a2704b2 0x8de5588a45042e)))) (q (q (q (w 0x106411b83911edd 0xd40a780f509fa 0x45c000806b0aa6 0x165c266400181ee) (w 0x3dc0a9802d006a 0x36344d4406b8002 0x124c58888ca81eb 0x8de5c08546829f)) (q (w 0xb401a80050215 0x145c216800102a6 0x76a000c0f700d6 0xeec3bc406b8472) (w 0x215c108880e8217 0x976120800084b3 0xb8a016c02d1c55 0x2dc434442a18ce2))) (q (q (w 0x11d42f38cd31d02 0xb6e20c85530a9e 0x1a24233829718dd 0x80c14f82088617) (w 0xee603c8c6c86b3 0x31b42f380ab0615 0xee405d841900ee 0x2ec03b80270a9e)) (q (w 0x1de20c80010aa6 0x154c07b802d0ef9 0x1dc16d802704ba 0x4e2000c0010176) (w 0x39a2016c0010292 0x29bc170815904f6 0x17c28b40778166 0x10b477f87c28273)))))) (q (q (q (q (q (w 0x7f403b81390852 0x3494316805d0d0e 0x51407b84190166 0x151212ec0010292) (w 0x273216dc5cd14ce 0xc2e000814501ee 0x13bc5078477046d 0x3dc211bc4fd099e)) (q (w 0x1e7c2e48ad118d6 0x2f4c41485450f16 0x10a429782030de6 0x145c0fe843500e6) (w 0x10f459884cb0c86 0x3dc27e8117046e 0xb40a481350096 0x418580a904ba))) (q (q (w 0x174c18b81a2846f 0x68e2668a9f0906 0x2a7416d8bd31bf9 0x133c33b81a3086a) (w 0x10a4295852f0f86 0x167403b826b0272 0x45c114862d1112 0xb40a2813509fa)) (q (w 0xc2c02e80a904ba 0x8dc07b80010292 0x3a24564413984c6 0x11cc24188f100e6) (w 0xb6a0d1c04b09fa 0x132426684cf086a 0x283c40885670346 0x2a411b80b70272)))) (q (q (q (w 0x12c27e81170616 0x2de0168001026a 0xfdc172862d00ed 0x15141bd87930ede) (w 0x14bc5e9882912e6 0x132437f8b030a56 0xb427e8419022e 0x23cc2598a4f04ba)) (q (w 0x17409a881d0096 0x5240a280b7148a 0x1de13180f70002 0x120c28b84290f85) (w 0x2dc5228149097e 0x4e6000814501ee 0x132403b84ef141d 0x4d402584350272))) (q (q (w 0x51405b8a4f04ba 0x1de259800101ee 0x4e65e98d590d89 0xdec3c9876f1895) (w 0x4e441489730a8e 0x14ac297807312ea 0x324c58180710406 0x235c03b84cb099a)) (q (w 0x23cc40e8a4500ba 0xb412e80b7149e 0x12c09a81450292 0x13f420c81170966) (w 0xb6131800101ee 0x29d203bc5970919 0x31bc233838b1dfe 0x10b423d8516816f))))) (q (q (q (q (w 0x1de01380768273 0xb407b8d4f0272 0x34606888e48347 0x123458180b718d9) (w 0x7d40f8835b0996 0x40a380f70832 0x1df205bc2630aa6 0x51c07b84191796)) (q (w 0x324a0f8c54f0002 0x154c14b81f1016e 0x2ec00081a30482 0x12144e640b78346) (w 0x3dc0d18147016e 0x2a467d40b78002 0x13ca0d1c48d00e2 0x12fc71a8cbf114a))) (q (q (w 0x2b4414b81ad086a 0x11cc27e80730d92 0x29bc0548b1905c6 0x68c297848d00e2) (w 0x45c0fe822b02ce 0x190c01680550266 0x123403780a90a2e 0x405b81370272)) (q (w 0x2de2cb802701ee 0x10d42a9854b00a9 0x3eb209cc4fd022e 0x25b42e581a380e6) (w 0x13cc793896e835b 0x7c60398bd31346 0x2b420fac22b1769 0x68411bc59100e6)))) (q (q (q (w 0x2e0a120c95711ae 0x17406882410aca 0x6b432b81f103ea 0x45c59c89cd099e) (w 0x190c05b800109fa 0x14bc0a88055086a 0x17c28b8429153a 0x2a3401a855301ee)) (q (w 0x4e43c5879f0f1a 0x2dc5a88027005a 0x273400040b78002 0xd6c03b41ad81ee) (w 0x6b40578035099a 0x154c64940778002 0x2dc101802d1a9e 0x324a057c00100ee))) (q (q (w 0x8dc27941ad8406 0x13bc2e181fd030a 0x15942e341f18152 0x35741208ad101a2) (w 0x2b5415a805d00e6 0x9c546879f03e2 0x4e454e878d0f16 0x36642148531035a)) (q (w 0x3dc27e86430a2e 0x1dc05480050406 0x4057813700aa 0xb6267802d016e) (w 0x2a405b8203208d 0xb465040af8002 0x403b80a9015e 0x2d9a000c0b70406)))))))) (q (q (q (q (w 0xb613183d516d6 0x3f0203bc0a913e5 0xbe470780d50516 0xa8c1a180630472) (w 0x15dc81540a984c6 0x2652057c2630aa2 0x257446e87fb1f9a 0x232205bc86912d6)) (q (w 0x22e445b88ab116a 0x26ba068c855004a 0x7640f1830100ce 0x5841a182c705fe) (w 0x98c11c8b850812 0x9c2e9829281ef 0x6b60258a150273 0x60c08886b307aa))) (q (q (w 0x3c2058b4d0522 0x3dc1f083dd0686 0x2f840a682391716 0x12c00281530002) (w 0x44403540f784c6 0x10ec0d684330a72 0x8e4025802d0aaa 0x1bc008826317c2)) (q (w 0x3dc0a6806508fe 0x12c00281530002 0x8e44228a02805b 0x196131807f0022) (w 0x272c0328067015d 0x15440b1816f02da 0x5340a98011005a 0xb6131804b000a)))) (q (q (w 0x12941828c170379 0x1fc80080d701aa 0x98c0d381a900ce 0xf841ee864e80cb) (w 0x75401381bd0962 0x69c03284f7170a 0x1fc11c806f0352 0x19613180111396)) (q (w 0x8e455c80b900d5 0x98c00889cb00fe 0x58c0b7816d00ca 0x12c002814d02a6) (w 0x65805a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14161666199),(1,170159794802573447013674270624883251871770),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,8892398124748231852202),(16,846849518089030855946956030024),(18,12214255649),(19,235),(22,62569032319924574599921803),(23,8892384591956231037019),(24,12885827648),(28,113811735502881),(29,15503646784),(30,1085494519091626167),(32,55616823422429918951276679),(37,1581239),(38,1035928528602734689),(39,623997044324473749823011897524),(40,567608602161276519391595796357003050434577),(42,14362787926),(44,131951596527640),(46,187),(47,219),(50,594276810203851493099116314763),(57,253),(58,76171477306278366571667608),(59,932351236409368715),(60,8523368657784785199298),(62,58337054090517623562469515),(67,136903090692231),(68,4766938243796315810499936264585361),(70,127005942538291),(71,118761685508243),(72,616566985978876829631471657051),(73,7708108006276379231926934898696224),(77,69823436008529866393845783),(79,41210956509473238913669925440562151592),(84,58336980290028330214867083),(87,8006855315719552426126),(90,136355146301553),(91,5111736738431612291201783703404566),(92,121510666363086),(93,14430150867),(94,83567246057496),(95,66496713050082214595928203),(96,623994626214472011643241201809),(97,8634058124475004362845),(98,1116998270368808993),(99,8892267506062165672078),(100,7890565457472423925014783756255249),(101,869298093786603665),(102,864793393505976353),(103,539806541522675632447970295863),(104,623987673120009193258102472726),(108,1121528813870129336),(113,708186330525489717430808944659),(115,58654213782778251633642296189116481565),(117,14564114486),(118,19949416080169151672434694),(119,2028471242300489109506482273075206),(122,1135043459901522009),(126,871585958027008451779867836448),(127,7158106903557298151558),(128,64985666478548567813398552),(129,25942769225122153660669548427196984680334556897306),(132,4462655047742924050855373231497355),(133,5829828732011913723937),(134,864793393237540897),(137,76170849999863177035374656),(140,7932802596809591758872),(142,8855256894083166822423),(143,15704490090),(145,139104932921528),(148,83572547919905),(156,134155855347890),(158,136904903041230),(159,139104932921560),(165,1053956124741918855),(167,1135012671697158205),(171,16712114357),(172,113811266052235),(178,16712114389),(180,139104932790456),(184,1035930730847666349),(191,9298244509315624296608),(196,15772475619),(198,136903694753973),(203,8855301908088200896543),(204,1825580289944514897476308764278790),(208,981870487116668955),(209,1053962166686457949),(213,1053956125547126926),(218,1035946125620854931),(219,75264524642111066874708136),(220,26599578080260235488075790),(221,106690950599804599530684447),(222,4462669911486872350414054800654482),(223,126035128862779262621941786),(225,4462669911486872350414054800588938),(228,105563317084184),(229,8855301948774091194429),(230,9150566931048664883227),(233,9298023808194401697969),(235,5801308951070501719579938782265478),(243,3914950763908924189811467533164577),(247,711654513232322591),(249,27506087995559712257204246),(250,87421711753355),(252,99516406693921),(256,544756790485752738703819907216),(258,2398346975798534291481),(259,10551947454772330766350),(260,105563720744993),(262,354088633525081903613127950367),(265,132502292406414),(268,105563586494497),(270,105563586428961),(273,1121528811319795872),(286,94905288935630121780789279),(287,132506923147430),(291,15705358432),(292,127007485984903),(293,869295894494969993),(294,873792345753075846),(295,873796743799586950),(296,124804368777350),(299,12282405043),(300,6862900447730471485473),(301,873793445264703622),(305,229),(307,36574175444400187866800160),(308,869297544232173725),(309,1026919682631073934),(311,12148170899),(312,96768365830279),(314,41875732783973988844782311921958715574),(315,16443416757),(316,100616522113121),(319,126453636219014),(320,1035927981128999046),(323,16980549813),(326,2535600813381616239697596120277017),(329,134155586912434),(333,127558852821161),(334,1859763),(335,8117481711128026448011),(336,8634058125027579314318),(339,14295916691),(340,14430134419),(342,1053944578930204810),(344,12282388627),(345,12618117929805699014681),(346,1121528813870317781),(347,4612122915974116999197),(349,1053970418393022633),(350,16174932169),(352,13825720350),(357,544755278406032920444406988938),(359,76171182140358783877128334),(360,118209782390937),(361,1941675),(362,9150602993386829324466),(372,1017930627868450997),(373,878307491057909793),(375,1026919682966429835),(378,127004935708817),(385,9187564032778806075537),(388,564565645203929936007949082760),(392,1121528813870047413),(393,1751932144374407186),(394,309521583664748077784295014425),(396,1040449725315604627),(397,14832820430),(398,1053960524197716115),(399,1080969475833340048),(400,121509928083591),(401,1049465722005807254),(402,477900471655506295856448012422),(403,118211795427478),(404,13893132430),(405,1121528813870309552),(406,127005875232915),(407,30225248662412552969740306),(409,1116998272919207993),(410,92919336927265),(411,63140865398122214537117884574230708290),(413,103916131229862),(414,309512515282083774287235506198),(415,136903694655641),(417,8412584594056007590027),(418,9187564043226448593073),(426,8523422700980246143126),(427,9187518993482789290065),(428,66498410321676530493775905),(429,113813212414094),(430,12987052816778924843040),(431,8043748796172604792967),(432,9298244509315087335593),(441,11806208973589042167833),(442,11806479223652350337056),(443,131957100380224),(444,940939013525403961419945697309),(447,579425760936028194743761584192),(448,16108011616),(450,87421711728779),(451,864778549428609057),(452,2880342351894699334834249099640858),(453,69823399115038420506919046),(454,9187564044875044675765),(458,1117012560395837527),(461,9187505475537685840044),(463,131957100298294),(465,107212988186657),(467,517276387849255355810583870719605722005521),(471,83569393803297),(473,13825916982),(474,64985666478548567410745440),(475,8633787881006215995425),(477,5387097863744825597983),(479,136354006147224),(481,537328847096122236276697055372),(483,11585118260682304167978),(485,7932789085461021802592),(487,58337312398979500560556062),(488,12987052816778589241376),(489,8412584595155787710617),(495,596745435509996935711961497740),(499,8560329705974331482318),(500,64986847074673984699244608),(502,711654513232322590),(503,54408008319310177917214753),(508,131956831944768),(511,16107618358),(512,1855536378965327952),(527,14499591248083033849922),(529,7084207329024163233825),(530,136905372598441),(533,118210990121095),(535,571996609764109550677863374870),(539,130304208887976),(540,72846193301955953345216706),(543,1035919732711039073),(549,1040450275608019079),(550,1035927981665894568),(551,1035941177416278150),(552,8486466158589753508040),(558,1562802403186180128),(559,16108044494),(560,1117021364273487959),(562,1080983221607956624),(564,1135043460169924701),(565,869298093518168209),(566,596756922814328733728884981936),(567,932351236409311377),(568,65289669010057027776749704),(572,12175328513094859710474),(574,106114483200153),(576,11806461178467179749408),(579,986399931039309878),(580,343044507118220237439298888728319677956126),(581,8892371089404491858087),(582,1053962173263995018),(588,8892204429827315540113),(589,2535541388329872973888874172645402),(590,70730240842023453326450794),(593,702641266060017692),(595,8634116672373028036728),(597,849264650346164774728439889952),(599,716156462586454049),(605,29319845736435318991872026),(606,7084261373319203307553),(608,16108044367),(611,299610809352780439751368302624),(616,62568995426430379329896481),(617,70730646882077102843043937),(620,824242854582894622),(626,14362820694),(632,8043708259925788049435),(633,131957100593242),(641,1522266157712302098),(642,1117024663345430617),(644,977394929264443545),(648,8523382168583599734931),(652,128658296782878),(655,16617236399593237087901235419493253126),(683,68916704763853643288092819),(700,11812429963),(704,9187505488733100589209),(711,240188176272891670371462545434),(717,986402131136471195),(725,1117010367815032890),(730,12765583798203610259485),(732,9335079443521531822237),(745,15705358563),(748,277330306866150144393750085666),(751,106114214789273),(754,70730646931628243549503647),(764,1044962121573064870),(767,1040433231030558870),(768,1040432681274564761),(769,13282160193960348811304),(773,75264524642111064458494120),(774,136904701657257),(776,1121528812863619241),(777,87421711753363),(778,1117020816129196200),(783,7708172341677700124820318760296474),(785,12214681654),(786,12550144090),(788,114363102445727),(790,1058459724167766167),(791,8043618172539877081231),(792,1085473625417703577),(796,1053921484755968033),(799,13429734148749316948012),(804,86446239720617418101612566),(805,981871590654828571),(806,10469908508),(807,1135039063399415980),(817,1751961834812653646),(820,37783101264017565484982304),(822,36574175444400737622622240),(823,716158662482206859),(824,8634058125027579355278),(834,927847086958428193),(836,571993285735001815661434486886),(842,66195846712790655993757830),(844,1675405039931916340),(845,7626493056676614216185157385781314),(851,129204227285134),(852,4746653365566915461945483857084550),(853,2398324453952106733582),(856,66498004475292510776819745),(860,206716307021912),(865,131957100331066),(883,76171514199766513923522731),(886,106114214764697),(888,58034306108762754844328078),(895,8486466158039661658246),(898,247605539200151558541587791890),(900,15089733908562725388294),(901,15089887040847405711394),(902,3449143),(903,3514655),(904,3547451),(905,1053947876525031457),(909,76169447916704787734986908),(911,3514649),(912,3547417),(916,3547421),(917,3383583),(920,1121530462063755417),(921,3547423),(922,6383294109016499798150),(926,3187015),(927,106114013339790),(933,29319808829440772280672285),(935,2892087),(937,1292586425543950368),(939,3547447),(941,3383611),(942,3416379),(944,13872496542762679066649),(945,80273610948675),(951,3547457),(952,10551929459065653248025),(953,1121528813870252205),(954,14942313105852063088706),(955,80273610948709),(956,711649014735487006),(957,123314123386405015691821122),(958,1053968766440915078),(959,3187019),(961,1121502422235349149),(962,3187027),(964,128656686448704),(965,3383639),(967,3449175),(968,2810167),(971,9150449851754554531870),(978,3514721),(979,1080944184179867760),(981,14462751814677760114728),(989,1053922586415644778),(990,11437526291493953937430),(992,9150449853955188408377),(995,2535581004225145997741678519263246),(999,13023964301730452537376),(1000,29319808829436374502596625),(1002,3416445),(1003,3579060201952221806617),(1008,8892078329587303645326),(1017,9187564032779745771693),(1036,8892357580805304238225),(1039,810742502202212376),(1044,136349643120727),(1054,9150666030035837517881),(1085,837749804301860922),(1086,864771402066083904),(1088,114363102224523),(1089,1026919683100868776),(1090,927821796849270862),(1091,86871888756769),(1092,132503433453707),(1094,981864992377716826),(1095,7969808679346279465096),(1096,7121253952754528780384),(1097,11806208973589243494429),(1098,3383607),(1100,128657491869786),(1102,70730683825120790760251596),(1106,9298244509318241714380),(1114,309514329630138465305336471574),(1156,14497112150),(1161,616566986015657720641381187614),(1168,136904701403248),(1175,6368924221690545855929420603539496),(1178,927840490828922958),(1179,36557907971070132391120708948521549968),(1185,8043744286519219970071),(1186,968380033428308121),(1187,72845455256526777952116878),(1193,1053944579198648486),(1194,1135043461982658740),(1211,8633940996796946661425),(1219,86446092128594904578514970),(1221,1085473624679514269),(1225,136354878570616),(1237,932333643954790539),(1238,1026942225639678146),(1239,8855432564711244300430),(1240,2629919),(1242,1117019161626460249),(1243,11437373169657520209951),(1244,1117024659184681049),(1245,10551947470165694996502),(1246,113813212446865),(1247,86441553675610017862246425),(1249,3449209),(1250,8855279415932480438384),(1252,29319808829438023770046493),(1253,8412692696941886718105),(1254,932332543839125638),(1255,8486484160886587252763),(1256,2892063),(1257,4464580488031405129753),(1260,8855148803293056737310),(1262,74962256293719262832951494),(1264,8523422700980246069390),(1265,96718677800160054364004384),(1266,8412670175645416308881),(1269,8855419025868775497821),(1270,86441553801713007995387935),(1271,708131022280062442320593084447),(1274,16108011627),(1275,10551947470165694996494),(1277,105563720646689),(1279,968374535870169230),(1283,1135043461982617785),(1285,105563720712225),(1287,105563317993505),(1289,10551974489564368805902),(1291,8412584591306959995019),(1292,1121528814205984944),(1295,1589839395187032124),(1296,968361891486441614),(1298,113810192195738),(1301,819742552953045046),(1302,8412584596254762442899),(1304,1445708812874547232),(1305,1085473625417785504),(1307,3383643),(1309,27808651491857247890653213),(1312,29319845686888028321480733),(1313,1134987379708313724),(1314,80273610948704),(1315,6862904954082770862138),(1316,869291496716894365),(1317,1040449725382910154),(1318,127005875372202),(1320,19647073926779507122053142),(1321,26296202859679909463449626),(1322,16926990787607296603275286),(1325,2547999),(1327,106114483224733),(1328,11140472847),(1329,127005875388566),(1330,1117010367546597430),(1332,1116998272918749241),(1335,113811266027679),(1336,14315123807345938333762),(1337,131955221053470),(1338,87971601793163),(1339,720663362091032723),(1340,842261101920067731),(1342,29319845722916825407553568),(1343,15704399968),(1344,87421510402187),(1346,14430003350),(1347,113810125045910),(1348,132504104698040),(1349,716155913233113112),(1350,3416411),(1351,2842967),(1352,1135013220848730224),(1355,132506654916777),(1357,131957100101662),(1359,127558852591799),(1360,70730204160228680669446282),(1361,127005875323022),(1362,5050916748228279694518374927663136),(1363,126457662914590),(1364,128656686170142),(1365,1134992872366907451),(1369,15503745190),(1370,15772155968),(1371,69521130730605173451858054),(1375,118211795427475),(1376,9150670557827942449320),(1377,16108044391),(1381,9298140911124588765262),(1382,132505715417264),(1383,8855414550312466382990),(1384,138553096110173),(1386,131955691233424),(1387,1116994424628682904),(1390,36574286124867380379582496),(1391,8080646800016091431062),(1392,37783211921949166198521888),(1393,9298010295746184970396),(1397,571983612040409045366091284506),(1398,16108044384),(1399,87421510336535),(1400,65893320078456071998611591),(1401,455612715245090992391564951686),(1402,9150639008432972570679),(1405,1116976274834137143),(1406,14497276099),(1407,76171218835662161023672476),(1408,6863008486290155315225),(1409,8892357580805304344770),(1410,932333094467477639),(1411,9150310227517561577527),(1413,94001066421122474233430048),(1414,8892393606303452627088),(1415,1589837195895308344),(1417,1116999922856960055),(1419,12684992654),(1421,10551947467966604615705),(1422,8412584594056007590023),(1424,30226318708694410943070226),(1425,1085497266461343889),(1426,1396207697464320022),(1427,14698414144),(1428,12885639232),(1430,932336942758183047),(1431,1040449725315760270),(1432,114363102093451),(1435,7674638256168789745799),(1436,114363102478495),(1438,118211594494102),(1439,8412584596256037601441),(1441,1103501219409182857),(1443,1053944578527314058),(1444,27808651527870649867649046),(1446,1121515067424448672),(1448,113813011087519),(1449,106115020226720),(1451,968380033428332691),(1453,581901641568037320048243843206),(1455,1966310),(1457,1292586425544015904),(1462,27808651491856696322809878),(1465,1292566082363932698),(1466,869291496448458905),(1469,73752592532275843088703636),(1471,1121528813870252208),(1472,1544788004408262688),(1473,29319698144468883111936022),(1474,869298094524833945),(1475,126457663193152),(1477,106115020071065),(1478,129206845071506),(1481,1139516820744831129),(1483,127000640020519),(1484,1040449725517127830),(1485,12765709902292852490266),(1486,29319845736440270149648410),(1487,106114483200145),(1488,87421443293329),(1490,62871780292669494613074056),(1491,29319698112917294823981078),(1493,26599578080272879938953242),(1494,869295894494970001),(1496,106114483224718),(1498,87971601817739),(1499,579421832554398342737652990090),(1500,118761685926023),(1501,9150666051479267909830),(1502,75264524651096823370743981),(1503,981886983818403975),(1504,1121528812863414441),(1506,10551929453568162258970),(1507,307044494512725194975226642484),(1508,37782916774043986778521632),(1511,41875732783973988955462776364216025270),(1512,71334740861516985543000203),(1514,8043618185727237677083),(1515,12765561280205473407007),(1516,29319845722928921377816598),(1517,106115221528733),(1518,1121530461929537689),(1520,1040450275608510671),(1524,9150296712869919252510),(1526,12987485177736650776608),(1527,70728027219216661935603818),(1528,128656686399546),(1529,9298244509318174343337),(1530,1121528813870252225),(1535,517249969260297448407461202620828797698114),(1536,968361891486376071),(1539,104580053358461655569883162),(1540,1053947876122378273),(1542,972895731106177177),(1549,963870386419859479),(1554,29319845686869884500394006),(1555,1067457027952148576),(1557,9298244509318174679241),(1560,8412710713539151020189),(1561,1085473625417687185),(1562,136128400686889749762659555718424179056646),(1565,37782916796570231252451357),(1569,9187505488733838868674),(1570,716158662683549838),(1571,1121502421899804825),(1572,1121523865061171353),(1573,11806479192865622130720),(1574,11806479192865622065184),(1575,475417337985142373782020735040),(1576,3579060207452397232153),(1578,1040449725517127703),(1579,15705161824),(1580,27506087995559712257204238),(1583,309514329630174497402702397472),(1585,5050916748228279694518374927654944),(1588,106115422945453),(1590,16108044518),(1594,10551929453568162258958),(1596,113808983597131),(1598,127005405470855),(1599,36272091504896278249619508),(1600,1026942225639629000),(1602,1058460275534078091),(1604,9187564043225576104141),(1608,136354006221005),(1610,10588822942266880737311),(1612,11806713413031996907552),(1614,1085481873164476589),(1618,128658296733720),(1619,1085497268072095913),(1623,113811265994897),(1625,7379494858986439647366),(1627,1040449725315375251),(1629,869298092779962401),(1630,12765709902292852555850),(1632,106115221422225),(1633,16926990841650492131713038),(1637,12618117935304398225478),(1639,1080950779504238625),(1643,128656686366774),(1645,8412683685340961161351),(1652,127005405356167),(1655,8117414157133615882380),(1657,132502762373262),(1658,12214550582),(1659,113813011087499),(1660,1049465169229701254),(1661,1035927981263011974),(1662,138554170261628),(1664,9150404801458388541468),(1665,1085497266528559277),(1668,711654512695975969),(1671,68916852369334729495330955),(1672,9150287690829337698363),(1675,70730646787499309766131846),(1676,8634058125027579256970),(1678,1053944578527420558),(1679,1026938926433296519),(1681,127005942538390),(1682,873778601589293190),(1683,13893132447),(1685,64987400589598832328958091),(1686,968388282986971275),(1688,106115489833105),(1689,1040445877024710791),(1690,968376734960574611),(1691,927847086824210465),(1695,869291496448450713),(1697,8412692696942356586638),(1699,10551803340134145040398),(1700,55616380669045303061651592),(1703,963870386017198219),(1705,9298244509316563935374),(1706,1121528813870399654),(1707,113810863284273),(1710,720663362090942603),(1711,12617969311018801094687),(1713,15705358542),(1714,12987070831177165439005),(1715,139104932995265),(1716,1026926829993599118),(1719,1026919682899542184),(1720,837768498281513018),(1721,87971601760391),(1722,87971601784967),(1723,986376289995923603),(1724,12483117114),(1725,810742502202261534),(1730,1080949679992610849),(1731,8892204436974610931858),(1733,8892384600202501554342),(1737,128655344214185),(1738,87421443252359),(1741,65289410570967669760229511),(1743,118761685377159),(1745,70730573000523566361739436),(1750,136355147006072),(1752,968361891486474387),(1754,87420973473808),(1758,86871620321313),(1760,55617118610871343442477204),(1761,1121523863517569184),(1762,752189109372567687),(1769,65289410557456870878118033),(1770,1139516821147680944),(1772,309521583664748076135027572765),(1773,12765628834750780792858),(1776,8043694749126906568850),(1778,106115221553185),(1779,16107421726),(1782,1085473625686319257),(1785,477899263172476094639711199263),(1788,103915661402278),(1790,136353804386393),(1792,8080547694432385982598),(1796,1053959970750283865),(1799,11812520075),(1801,8633724806971932811345),(1802,7121294485151041167390),(1804,15637749902),(1806,9298280541963685331113),(1807,117269494288329120636485649),(1809,6161928673233353097294),(1811,896308694488260742),(1813,8634058125027579117706),(1816,119311374590104),(1818,128106460790951),(1825,1067481767030948006),(1826,10603937822),(1829,623996742093032377854448730280),(1833,1049465169229775018),(1839,824246703410618515),(1841,8486367051903113371681),(1843,4746653365566915461945481910894726),(1849,114363102445713),(1850,8523382168583667310797),(1851,932351236409270411),(1852,113809252540446),(1853,12987070831177367224352),(1863,711652309847171095),(1865,963885233048445062),(1867,12482986042),(1869,11437373169657520111647),(1872,128658297061440),(1874,1026919682631073959),(1879,127008761233591),(1882,12618009843414642122777),(1885,127005942538418),(1886,113810192195731),(1887,711652313672720417),(1889,127006546411689),(1890,10604068894),(1892,1121521114201645228),(1895,1053941280395296874),(1900,128658297012282),(1902,309512515282083774287235506190),(1904,15200680102428179562528),(1911,98967590600800),(1912,702645114417979425),(1915,8633913992795328405639),(1923,132502560841867),(1925,5111707026057354508643886771110033),(1927,106115489857681),(1928,132502560956561),(1935,932347937874485393),(1936,1040445877024596103),(1937,87971601793169),(1942,8634008573884658434183),(1943,87421711687819),(1944,1121530463808970936),(1945,56826044448500371395133588),(1950,188022327369750),(1951,963857191877664907),(1952,7932964730244871307328),(1953,8855419042361449373723),(1962,537320986753730234229943689230),(1963,113810863341703),(1964,9187564045425672847533),(1969,128658296766492),(1970,128653061644312),(1971,100616656527502),(1974,9150404794861318774800),(1979,1121528813870317752),(1981,76167713706561583562072155),(1983,72846451628423431014645902),(1984,981886983952621703),(1985,72845418363038630533013646),(1987,66498483964537087903039633),(1989,321263112565330333312722423503567937839244),(1993,136905372786883),(1995,702640713217089569),(1998,113643491624268673533354039),(1999,8154420235271450837128),(2002,810742502202245148),(2003,1080962878159519856),(2005,9298244509318241558704),(2006,9298212975316300472413),(2010,1085495066498539680),(2012,1026919682966642856),(2013,6862891410292029530143),(2014,8633945489401927565418),(2015,128658297274458),(2017,869298093987930257),(2018,71334740848004539675189385),(2020,10551974491763392094230),(2023,8855301930079440609313),(2026,2398324455051618361358),(2027,711654513232846881),(2028,9150512885652569923662),(2029,9150566947541339070491),(2033,810742502202146832),(2034,1035914785915191329),(2035,9298275991627162722397),(2036,15436726368),(2038,9298239962829606887517),(2042,1121502421430018193),(2043,1080981568514555993),(2044,7600761203479598972961),(2045,8855139800492855271457),(2048,869295894763380881),(2053,8043649714780571410522),(2054,1085473625686122641),(2055,1035945575932190859),(2056,1085481873164558512),(2057,596757829619378413292138127536),(2063,8412584596254762442891),(2068,1040450275608486038),(2069,8412692695292820635790),(2070,69823878775441777262977166),(2072,9298244509318174482601),(2073,596757829139718026981033951408),(2077,8855401009271242760281),(2078,86446239585456102966550550),(2079,869295894494912657),(2080,932333094467510411),(2085,4746470122329664754961400484814880),(2086,8043618171440365453455),(2089,720663362091008139),(2101,16108011726),(2103,136355147202680),(2105,138554170458236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5340b582390495 0x407a035c04b000a 0x3de5c2807f84c6 0x140a6816b00d6) (w 0x1f41a1406b8096 0x53411c806b0306 0x98c032804b000a 0x8e4176840280d7)) (q (w 0x1f4179800e80fb 0x43c0b082390806 0x12c002814d00d6 0x1bb40a6406b84c6) (w 0x1ac03f804b000a 0xd0c125818280d7 0x8e41ee807f039e 0x2e40de407d84c6))) (q (q (w 0x1f411c8b8502c2 0x19403581a9034e 0x140a9814d005a 0x9c22f402d8096) (w 0x1ae1cc8a3280cb 0x262c1a1407d8472 0x8e4016807d01ee 0x98c0258005029a)) (q (w 0x98c23e8d6e805b 0x4ec57e825a80fb 0x54e2db80b881ef 0x272a0b0c2630865) (w 0x98c2ab416384c6 0x5b613189dc82d7 0x4a0b7c2632055 0x98c007401384c6)))) (q (q (q (w 0x261318008801f 0x26b20c1c2631885 0x98c61841a784c6 0x73e1318580835b) (w 0x16e20eac2631a3d 0x98c68741f184c6 0x9061318cda846f 0x220a12ec26313c1)) (q (w 0x98c6a1428b84c6 0xb6e1318b02852f 0x35ba185c2631901 0x98c6b4431784c6) (w 0xee6131902c86f7 0x285a20cc2630871 0x98c7bf442984c6 0x10ce13188188863))) (q (q (w 0xe6a135c26304d5 0x98c7dc439b84c6 0x10f613189e48873 0x3a92233c2631b45) (w 0x98c58e447584c6 0xf4e13183d288ef 0x2cfa23dc2630c15 0x98c516448384c6)) (q (w 0x27e131809e890b 0x6da01ec2630079 0x98c1aa41b784c6 0xbbe13182ee86ab) (w 0xd0a184c2630611 0x98c236434384c6 0x98e131834488db 0x255a1a2c10f03b1))))) (q (q (q (q (w 0x12961bc849380be 0x3bbc64e82db18ad 0x10b44888b531a7e 0x17c0d0442d8466) (w 0x10b617d842c8343 0xc5a25fc1210f79 0x13565a9840b1b26 0xe9226dc22f1316)) (q (w 0x2845de8b0d085a 0x2c5c6138fb50166 0x12c5a984091dde 0x25ac3738a6e885b) (w 0x1cc56b865d18ae 0x54226fc04b12da 0x342bc8a811a56 0x29bc17082ad1dee))) (q (q (w 0x8cc26f8c570166 0xbec0258d93085a 0x137e5378c56885b 0x1b9c14044eb85f6) (w 0x13b60258d671c3a 0x1d443ae81a10761 0x9b42768b0706a6 0x15e4707806915de)) (q (w 0x13ac14c82ad000a 0x102c26d804b1172 0x10b420283bd11ae 0xafc26f41a185f6) (w 0xbec21684050342 0xb7c5d882ac8343 0x137e0178624885b 0x1cc4ba8aed0342)))) (q (q (q (w 0x2a343ea84a48343 0x5fa275c72d0eba 0x5fe17d840907ae 0x6fc3fb872d040d) (w 0x255c5688c571646 0x1f4420818700be 0x2194025896d074a 0x1b9446b83bd0342)) (q (w 0x2ec40458c271122 0x102c0bf8d931dde 0x2bb417d840916a6 0x81c50c8e52840f) (w 0x309c777867b057e 0x2d4c205817f1b26 0x12c57682fb0812 0x81e32e896a82ff))) (q (q (w 0x1c3474d832b00a9 0x22c13681ed0e5e 0x81c3738cf305ba 0xe6c1ce881d0236) (w 0x12c45c896d06ce 0x5fc10181a110ca 0x2f3a103cd6705f6 0x81c5448fab0906)) (q (w 0x12c4888d671c3a 0xaea103c2fb02fe 0x25d47d58e4b09be 0x394a15dc20705f6) (w 0x1cc7d582bb057e 0xaee544804b05f6 0xb7604584eb1a8d 0x2c5c4ba88d71082)))))) (q (q (q (q (q (w 0x25b40398c6917b6 0x5fc10181a110ca 0xb7416f43d79512 0x2cbc387898685bb) (w 0x1a40388c570ebe 0xb7414c82ad0762 0x235c1ec8841030e 0x25d481884831dde)) (q (w 0x68443288b912da 0x12c17d817f0406 0xf5c15d8a89077a 0x329c1398e4280d3) (w 0x1a41ed8dd51dde 0xbec54482bb07ae 0x1cc26f897480d3 0x29540ca84928577))) (q (q (w 0x37b4136881d0236 0x219445c8eef12a6 0xd9c02582030342 0x1cc1b0817f07fa) (w 0xaec46b806905f6 0x15439689ec85bb 0x2b4462b9029037e 0xf240c3805f12ae)) (q (w 0x11f40b381771082 0xaec46b82dd15ae 0x22e44b6807312ea 0x5fc10181a110ca) (w 0x5de034804b040e 0x2b0422682c31c95 0xbec0258d9300e6 0x6860bb8069040e)))) (q (q (q (w 0x5c436a83611c95 0x81c03481770342 0x1a6576804b05f6 0x12540ad8c3502b9) (w 0x11f45c583ce82e3 0xf2402841778472 0x1462d683790c96 0x87c2b28b810a85)) (q (w 0x13bc49387ed121e 0xb8406384ed099e 0x136c0598a6f106e 0x81e17d8413081e) (w 0x2e0c04584cf018d 0xaee095834d18ea 0x204a16eca5f09a9 0x80c11c82bb0ace))) (q (q (w 0x103c7e4883705ba 0x3cf43c9873305f6 0x216c03488cd0256 0x58a103c34d040e) (w 0x1e4525867f0942 0x2f84000902880f3 0x7cc02f890a8577 0x216c2098411022e)) (q (w 0x1d8c288890a879f 0x97404580ab18b2 0x104c208885b079e 0xd540a0838a879f) (w 0xf5e2fe8dd88717 0x81c483838b079d 0xf3e17d8249119a 0x5fc16e820b106d))))) (q (q (q (q (w 0xe2c42d83cf0406 0xbec1248207120e 0x81e32f890282ff 0x5fe30c805d02fe) (w 0x32240c1c1830575 0x249c26781b68493 0x169c2b2858f0abe 0x20dc487890b1392)) (q (w 0x8ac13e82731c02 0x204c0c28d1d0406 0x45c0908a8703fe 0x1864209840d0822) (w 0x81c02e80b3119a 0x9f4700890a879f 0x10440c28d1d0b2a 0x20da1fec413081a))) (q (q (w 0x249c115836f1126 0x23a428481671eee 0x80c54388cd02fe 0x2c920b3c207144a) (w 0x353c4098b4706da 0x2a341fe8a8702ce 0x1e4c3c6876f0eae 0xd3405983cf1e7a)) (q (w 0x1740bf88e90c32 0xfca0b3c541040e 0x243c10b8bc50756 0x11b21d5c8e9136e) (w 0x30ac49582171932 0x3ddc091890f0a6a 0xdbc49386051e62 0x1ccc3ab83ab06ce)))) (q (q (q (w 0x4ac79e87930ede 0x18642a0816710b6 0x174466817f11d2 0x22c62c890a8247) (w 0x139c1ad82171cea 0x10342088163121e 0x59e15d84450826 0x17644e186bf124d)) (q (w 0xb94173872f0656 0x1aac50987ed061e 0x21fc04580a51faa 0x157c2f38665083a) (w 0x59c409836d0576 0x1744668123120e 0xc3e0bf88e9040e 0x6140c382cb106d))) (q (q (w 0x133c2778ba70486 0x132c11b85330a6e 0xc3c14b816f06b6 0xaec2af8445121e) (w 0x46c0f9890b03ca 0x204c10784130822 0x2334091890702ce 0x5fc474820700ba)) (q (w 0x61e1368a5082cf 0x4dc09485f91026 0xb9417e8677022e 0x7541c583550c52) (w 0x241c222816710b6 0x81c0bf88e90246 0x1bb45c5807c8247 0x3647ac839a80fb))))))) (q (q (q (q (q (q (w 0x9c48d412985f6 0x32f2091c12302cf 0x246a0bfc4130822 0x7ce48b80270cba) (w 0x103c66541238246 0x111c0b742078826 0x2c4120420f8162 0x247c32b8166846f)) (q (w 0x1172091c1230483 0x243c507817f0b4a 0x11ec0db8303099e 0x3ddc5e0892b0722) (w 0x181418882b5027e 0x48c457804b081a 0xb8209fc05f1216 0x197c0b3429785ee))) (q (q (w 0x2a3c10341679206 0x242c495890f02fe 0x241c09f892700be 0x4fe03981670576) (w 0x1d9451b817f121d 0x362c1b382e507e2 0x23341e2827b007a 0x22bc02588e900ba)) (q (w 0x17c485892b0246 0x28dc2004123804e 0x133c487817f0b4a 0x17c485892b0246) (w 0x7cc039813f0abe 0x24e5f680928247 0x292a091c1230481 0x7b209fc2bb034e)))) (q (q (q (w 0x1dbc39983f714c2 0x5fe139829682cf 0xfca0f9c9d11cf5 0x290a103c1e91362) (w 0x6d20a0c1470282 0x51e154855d0876 0xbaa0dacb7303d1 0x8a43f74241802a)) (q (w 0x122214bc91111d6 0x2c0440742cb93b2 0x1ea43b78c5f07ee 0x1f5437442eb9cf6) (w 0x168c2d08bc68607 0x16945ce430f8246 0x25ba1d5c8f311e2 0x1a645ff43cf93d6))) (q (q (w 0x172c73d84570ac2 0x1cb439587d50f3e 0x268a1f8c1230b4a 0x159c2e643fd80e6) (w 0xd4452d81e88803 0x103e5508b2e881b 0x1e7c0398e7b1345 0x2eea209c72b0823)) (q (w 0x333c47d441d888a 0x115e17c88fa8877 0xfd41f98283125d 0x387a141c76f0e22) (w 0xd72064c1230192 0x177c242446d93a2 0x3e9a23ec239170a 0x117a241c3990726))))) (q (q (q (q (w 0x12260968027150e 0x12240cd805f079d 0x23ec23787fe879f 0x25bc4258d85043e) (w 0x126c14c8d568927 0x133c59c84731476 0x2cc1c480e70b96 0x23ec0e580731346)) (q (w 0x6144b0897d1136 0x17c00389c511c2 0x4b40cd84931096 0x72e24483cf12de) (w 0x1940e582331d79 0x253c81d8b828397 0x80c4a7811d12de 0x346475e8435088a))) (q (q (w 0x72c02f800d08be 0x104208ec027065a 0x253c81d8eb50f16 0x18a41018435088a) (w 0x17c4b080651d7a 0xcb446181cb104a 0x2d7c4b7811d099e 0x27ac7fd85c8823b)) (q (w 0xf3e1168f228397 0x10462d28a311895 0x72a244c2031b61 0x8120e5c96f1fee) (w 0x8164708f43078a 0x2d7a249c1bf0e59 0x4bc158849594c6 0xac40a18494825f)))) (q (q (q (w 0x3fdc20987708287 0x4bc4128143129e 0x258402588fb042e 0x25bc08e886d00be) (w 0x50e2d283fc825f 0x9541f843fd92c2 0x186c3d987bf0c7e 0x2e6c24883370eea)) (q (w 0x158c2b080731346 0x1e7c1fe85c9184a 0x1cb43958a8d0faa 0x25bc4b0897d178a) (w 0x48c35a894f0256 0x212c1ce847c84ab 0x84410588fb104a 0x25bc02f8255042e))) (q (q (w 0x474436812f1186 0xcde11c8bac84ab 0x1ffc10a84131789 0x5f46488b4287e3) (w 0x9dc78580f31a92 0x3e9c137834b050e 0x541f88337090a 0x1d2c4258239020e)) (q (w 0x25844b782550a0a 0x253c09788c300be 0x3cca137c11d10da 0xf74579840301e6) (w 0x1c137825f2002 0x1d2c4258239020e 0x25844b782550a0a 0x253c09788c300be)))))) (q (q (q (q (q (w 0xc3a003c11d10da 0x1af42e48e7b0662 0x1cac22989c30f3e 0x2eac5d38a530e5e) (w 0x1ffa137c12b178a 0x121413782150196 0x1c1b383990906 0x1d2c42589a112fa)) (q (w 0x25844b782550a0a 0x253c09788c300be 0x9ba003c11d10da 0x25f447d883d042e) (w 0x9ba13bc9a11186 0x1c412821106e2 0x9544d0850504ee 0x17c4b0897d129e))) (q (q (w 0x230c4b7811d10da 0x11641874007825e 0x1afc2e48e7b0662 0x1cac4e1879f0d7a) (w 0x7a45d3840d0e5e 0x25840a1896e84ab 0x123c23c414380be 0x1c240b189f50f02)) (q (w 0x15c2ac8b99104a 0x164c08b811b024e 0x28dc49d81e903d6 0x1ea43cf84bb0e66) (w 0x226c07080150b92 0x25bc08e886d12c2 0x230c0a1812300be 0x15e09780070552)))) (q (q (q (w 0x33bc05c830b1379 0x1ffc041805f167a 0x4c42ac8163042a 0x209400380150552) (w 0x21b4105884b0422 0x15c101896f023a 0x12142418336824f 0x1ffc425812707ba)) (q (w 0x85410588fb104a 0x21b402b82170422 0x156202bc96f023a 0x157c4dc81278262) (w 0x15e00382a900ae 0x2c8454684910b25 0x7a45a48c250e5a 0x8442b685710b4a))) (q (q (w 0x4c403988251346 0x3842af8559022e 0x474436896112fa 0x1c154854112de) (w 0x104c0f440e180be 0x49a0a1c2110236 0x3840a188250afa 0x230c00382a900ae)) (q (w 0x21b402f8961025e 0x1dd2003c96f023a 0x48c53840578246 0x476091841e81c3) (w 0x1a6a093c12318fd 0x48c0cc412f8246 0x3b609180ec8287 0x1dea0ccc1230a3d))))) (q (q (q (q (w 0x48c70f42878246 0x40e0918102866f 0x1e9a091c12302e1 0x2e6415481718156) (w 0x7940f7434b84ba 0xb6006802c83df 0xd7a0f7c1ef07d9 0x994100435f80ba)) (q (w 0x44e1a681128403 0xa02132c04b04e9 0x4ac1cf427584be 0xb741f543ed9536) (w 0xfae17c8f0f16a6 0x2bfa1f8c6571091 0xdc4091436186c2 0xc161828b7487fb))) (q (q (w 0x2902209c20303fd 0x133c480897515a2 0x15e45988a9105ca 0x239c0d98cfd0cae) (w 0x26740ce88510362 0x9c83941b3804e 0x9ec0528212883f 0x38c00c814288b3)) (q (w 0x662071c05302ba 0x173422d80190b46 0x1e940ae815b0b92 0x103402987550e3e) (w 0x46c1088cc306a2 0x640c9812280a7 0x7a450985c90b9a 0x1c7c38787a502ba)))) (q (q (q (w 0x1c6200cc11b0422 0x39429481050626 0x396198821102b6 0x284c0c9801d01d9) (w 0x39438e872b03d2 0x1d543b083530662 0x46c02980190f96 0x208200cc5730422)) (q (w 0x205a00ec7fb044a 0xc5a029c93f06e2 0x189c14d40e596a6 0xe9414a8ec3194e) (w 0x208417d840b16a6 0x3b632f86611046 0x2d4c34082950749 0x3afa082c2fb0816))) (q (q (w 0x1fc2091c271015a 0x27320a1c0a10166 0x3af482081939b8a 0x3f8a0ccc1430fe2) (w 0x9cc17d898b16a6 0x198432d801d0ffe 0x80c5078ef10332 0x7f20ccc22502aa)) (q (w 0x23ac67480ff81fe 0xb7c2598b53170e 0xbd421842718142 0x1e245c38fcf11d6) (w 0x12cc050822702aa 0x30cc4c7429b8cb6 0x1302189c28904e6 0xc4c18b898b054a)))))))) (q (q (q (q (q (q (q (w 0x80c16f82710536 0x19840cc80a1044e 0xbf422b42718cb6 0x212404481fc8537) (w 0x9c441c8835108e 0x197c330865b0536 0x89c10d81550406 0x2732044c1990142)) (q (w 0x39dc138c46f0066 0x80c41a8ff91d7a 0xa96113821b02aa 0x9c675e904104e1) (w 0x3540fb81d12019 0x9f4014803320d6 0x3fc13882f90142 0xbe416f8271120a))) (q (q (w 0xdfc75040298142 0x2ad475e90411e3e 0x224152802911da 0xa611382030332) (w 0xa6c32b8ab51811 0x22605082e105f2 0xd407fc63316a1 0x27340ff819f1a3a)) (q (w 0xb8c75e9041144a 0x89410181430fe2 0x89c01480891de2 0x2d5c749419982aa) (w 0xc5c0918db5152e 0xbec0828b5305c2 0x743ff823f0252 0x197c330865b0ffa)))) (q (q (q (w 0x3bc402581990966 0x80c0148089141e 0x76113822502aa 0xbe417080a50581) (w 0x40341398e148053 0x392044ca73154e 0x55413e82730e6a 0x39617c8089014a)) (q (w 0x13bc5a989130209 0x3f9428c865910da 0xbe4014808901ca 0x282c6de81ef0096) (w 0x8440aa8203003a 0xa601387fc803b 0x3d5c01a80ff1e59 0x7fc4e6819f0066))) (q (q (w 0x41040598ebd144a 0x2d4c40f40338406 0x20940bf82fb1316 0x205c330865b1042) (w 0x1f617d807c8113 0x944210841502d9 0xb7c13e82ab049a 0x39603e8c4705c2)) (q (w 0x31140728b8b06f5 0x1f422f807d20d6 0x196c3d340898112 0x29c0568613110a) (w 0x4a407640e580fa 0x197c33088231042 0x3945458817104a 0x7410180330112))))) (q (q (q (q (w 0x1ac0f340338096 0x36f4101898b1716 0x297c2ef8fe28113 0x36f410182151716) (w 0xcc6de81770066 0x197c0a18bb08067 0x20ea072c0270ffa 0x212207fc65f14de)) (q (w 0x39410f80ff004e 0xfbc1808409057e 0x3424778806b0726 0x2f62072c2030066) (w 0x39431840ff886a 0x3960198d091de2 0x3943ff86570051 0x87c326884a8053))) (q (q (w 0xa601980e50052 0x41045828ebd1399 0x35d453b80168067 0x8744fd820303ea) (w 0x396014801d0392 0x80c0fa8d75189d 0x21f2082c21d13f6 0x414099812d03ea)) (q (w 0x27ec10e80e50452 0x39600e80290392 0x215a082c19710d9 0x2402091c8cb042e) (w 0x2212099c873042e 0x1eec16c83290cbe 0x105412880270bf6 0x27da0a1c27f049a)))) (q (q (q (w 0x2d1a0aac5a50ea6 0xa0a0b6c2ad04ea 0x540a141778572 0x65e2ff8d228287) (w 0x223a0ccc1310795 0x215a0cfc13b007e 0x3b402c41c99f76 0xd4c13685f880b3)) (q (w 0x3f5c101878281db 0x7447fa881e83a3 0x2e7c00e8fd71b7a 0x40020e8cfd71b7a) (w 0x100a0f3c04b15ae 0x207c1ec81ef85f2 0x7440f38203175a 0x7de00e8fd71b7a))) (q (q (w 0xa2402c8caf102d 0x32ec1ec83fb103e 0x74025820303ee 0x36f47eb81d103ce) (w 0x46608c8ef080b3 0x16408c81010051 0xed202cc203003a 0x9c03441019b62)) (q (w 0x3f0c02cc0590233 0xf7401383ea83a3 0x74610181d107c2 0x1640e883d51f85) (w 0x82c77741d185f2 0x32c0f3cfa51af6 0x7de0e8805908d6 0x195c4368b230581)))))) (q (q (q (q (q (w 0x79c1668027076e 0x7dc02c839907f6 0x102a112c1d110ca 0x8fe112820305fe) (w 0x89411f8bad1af5 0xedc4b642258406 0x9361cc903e847f 0x17c56841e783ce)) (q (w 0x9c32b823e84e3 0x74408c820b1096 0x3c1c07b4225844a 0x10cc1938577157e) (w 0x16411283a31a06 0x7440fb82cd057e 0x3de0e8805903ce 0x16407b83931bc9))) (q (q (w 0x2bc15d40f785f2 0xeec42e40af84ba 0x7460058011002a 0x3dc4438b8b00b1) (w 0x11dc020800883cf 0xcd457940418276 0xb408541f78406 0x3dc44380590262)) (q (w 0xe646f98e14805b 0x162112c88707ba 0x7de01680f703ee 0x1047c082c704d1) (w 0x5e41488402847f 0x389c0b542698732 0x9a400980850612 0x8fc016810b01f6)))) (q (q (q (w 0x80c0ee81e300c2 0x79c07b888700b2 0x12141cc824a82d7 0x16407b888702d6) (w 0xd0c125423f8406 0x10411f810b00fe 0x3dc443816b07ba 0x1fe101805903ce)) (q (w 0xb403f822502f1 0x80c0b583dd0082 0x79c07b888700b2 0x6a40d2810a80ff) (w 0x894192416b910e 0x80c1ee8041005a 0x79c07b888700b2 0xac56f8160834b))) (q (q (w 0x2140b1817b0086 0x78c0b5813b0082 0x80c03f81a503ba 0x3dc0e8888700b2) (w 0x4ec6cd402b83ce 0x118c2ad40418af6 0x104016817b0087 0x16410181ad0af6)) (q (w 0xac07b81d1110e 0x10e2bd80428083 0x10c024839903ed 0x10e01680f700b2) (w 0x42c2a680f90271 0x69c09f8b31098a 0x15ec0f88a070616 0x12b40ec8f9f073a))))) (q (q (q (q (w 0xac0e8817b02c6 0x10c0bc8225110e 0x16407b81e7005a 0xac02080b90406) (w 0xc040448eee8087 0x58c2ad4049910e 0x2e409d84470642 0x16401580410086)) (q (w 0x122015c0f703a2 0x3c0854041860e 0x1045ba80438012 0x16401581070406) (w 0x29240f380f7110e 0x221c0f380410406 0x224443404181ee 0x16409d802c8093))) (q (q (w 0x10c1ee8b84805b 0x221c0f3802b020e 0x1642ef805901ee 0x3dc014407f8406) (w 0x195c5c6896c810b 0x2142ac896f0222 0x3dc4438041020e 0x164015807f02ea)) (q (w 0xe646e0402b805a 0xb607880131a7e 0x2882020c1371741 0xa4522407f815a) (w 0x25145108067005a 0xac03f81370082 0x1022016c20300b2 0x4e42f882ed1bf2)))) (q (q (q (w 0x15742be895505aa 0xaa407c808f0e36 0xb412d8d350c26 0x80c510806700fe) (w 0x4dc5428073128a 0x32ca016c0590056 0x5f40bc857b095e 0x28845a98407068e)) (q (w 0x98401581370406 0xae01680590726 0x352016c2031ae9 0x283a020c0dd0952) (w 0xb401582031802 0x242218470805b 0x2c041808102c2 0xfc6cf80d680b3))) (q (q (w 0xb401589fb0406 0x1fe016802b1416 0x206016802b1415 0x6040bd811100b1) (w 0x4ec4fd803f033e 0xac101807f0102 0xb40158209005a 0x1fe731896a80b3)) (q (w 0x35a040c12311ad 0x20c101803f013a 0x27ec104800b02c6 0x282c01680590056) (w 0x27ea02cc02d0056 0x22601680858056 0xac044803f1415 0xa3c21c403f805a))))))) (q (q (q (q (q (q (w 0x70a044c2e105c6 0x14358859900ba 0x2416284a91772 0x1040cf8181051e) (w 0x4446cf842b02c2 0x282c01f813b02f6 0x27ec02c800b0412 0x54c01682030056)) (q (w 0x44421e842b02c2 0xfc101813b02f6 0xb44fd82091416 0x2602c800b0056) (w 0x1a14013865f0e25 0x27ec2bb843d007f 0x282c005800900b2 0x25d2004c02b005a))) (q (q (w 0x43c0e9402d8266 0x10603d80bf03be 0x86409b8ba10439 0x157c15d40598056) (w 0x1641018100813b 0x89c19380bc81ab 0x164015820307d2 0xebc7a040f181aa)) (q (w 0x3c407bc02b026e 0x35602c8f2f01aa 0x104a078cf2f01ed 0x422051c0f10146) (w 0x4dc07b80b9033a 0x2e841d740f18406 0x24015848910fa 0x35405180f10cde)))) (q (q (q (w 0x80c080805900be 0x122421140a380b2 0x80c829802b0012 0x28c0158a0f026e) (w 0x9c389405980b2 0xac02c803e8147 0xf941f1800e81ab 0x3de05d855481e3)) (q (w 0xaec03f86590209 0x59409c41018056 0x25ba085c0bb0213 0xaec03f81010cb2) (w 0x90427484ef02c6 0x1640158a0b13f6 0x386430a40d581aa 0x10ec17e80a50d02))) (q (q (w 0xaa42ac41018cb2 0x40404241238262 0xac02c807f01aa 0x2e9418484bc8203) (w 0x8240808427008e 0x214004802b0406 0xac505805901aa 0x198403f408580b2)) (q (w 0x16404286850056 0xbbc06f407f8056 0x21603d810f02be 0x3c7c186570875) (w 0x32145d28713008a 0x82450582030132 0x48c25e409993f6 0x2405c833f0132))))) (q (q (q (q (w 0x2660158a0b0afa 0x15640b080fb1f0d 0x4060988107157e 0xb240888fc502c1) (w 0x10400781e31bc2 0x36c022804703a6 0x12f4268807b174a 0x27ec1048a0b0406)) (q (w 0x51c08041238482 0x18bc06d41018262 0x1ec0de80bf03a6 0x2161018084817f) (w 0x37c06b862f0081 0x156c22784630083 0x48c03d80bf010a 0x1cc19f8101097a))) (q (q (w 0x82402f80090132 0x282c2be824113f6 0xac02c820301aa 0x1ec020407f80fe) (w 0x21609f80b88083 0x5402f8161093e 0x374a04cc07f157e 0x32dc01f40bf8af6)) (q (w 0x58404c808303b6 0x1640158203017e 0x1fc55f8131002a 0x16401589fb020e) (w 0xfe02c802b0412 0x20e03f82bb0635 0xb3a04ccb7b01ed 0x2640b084b105fa)))) (q (q (q (w 0x3c1a4834102fa 0x11402382c501e2 0x18bc06b80db004e 0x80c0ed8359037a) (w 0x17c2a0890901aa 0x2401f84bd00f6 0xac02c89fb0412 0x1cc02040998106)) (q (w 0x17c06a820302be 0x27ec004803f097a 0xac10480990106 0xa3c0c0404180b2) (w 0x36a05fc04501be 0x3c0e982cd17a2 0x11040b080bf01e2 0x35410180410ab6))) (q (q (w 0x1ec03f85411212 0x27ec004803f097a 0x264088810f0106 0x10602c802b0412) (w 0x3c0b082c91f15 0x35c06d8045008e 0x44402086b10c5e 0x1ec0418099021e)) (q (w 0x242410489fb097a 0x2401582030a82 0xfc06a805900be 0x78c31783c28083) (w 0x27ec10482030d62 0x11c1858084808f 0x17c2bd807f01aa 0xfc25e807b0482)))))) (q (q (q (q (q (w 0x1044fd82090012 0x12f2023c02b00b2 0x27ec004803f012e 0x193a041c02b00b2) (w 0x9c1ac84b105fa 0x27ec104807b0172 0x5cc16280f10056 0x1a2406b80db008a)) (q (w 0x58403d80470106 0x8244fd8241097a 0xfc02085770af6 0x17c004802b0406) (w 0x1fc2f380d500b2 0x17401580591416 0x7ec0968bee8013 0x6740cd87ba8057))) (q (q (w 0x2eda015cd950056 0xfe0028f210892 0x18e4110802b1091 0x80c47c87131812) (w 0xf741828ece8057 0x106015820307b2 0xac020820303dd 0xe4c0658ece808b)) (q (w 0xac020846b008a 0x10400e88228083 0x39dc49c404181ca 0x87c3fe89970cb6) (w 0x104424802b076e 0x7f40ff806107be 0xac1db8203012a 0x86c411821f0ffa)))) (q (q (q (w 0x2e82015c0411092 0x365401587bb025a 0x87c3fe821b1046 0xae0208849076e) (w 0xf4c2bc812d0381 0x8cc79182f91742 0x2fba020c233093a 0x1060208d950c26)) (q (w 0x101c1ed8fad01fd 0x1a540378cf7022e 0x7fc4a683431d9e 0x2bc5d88d1d0f76) (w 0x289475e8e79160a 0x247432d893918da 0x1ff44cb84e303ca 0xea411985df0082))) (q (q (w 0x1eec0538428808b 0x1f43188af10726 0xea402f823300d6 0x62c1d383b0808f) (w 0x1f5403e88490792 0x1ea43d087290e22 0x35dc4af8fad1cf6 0x8cc0158665008e)) (q (w 0x1cc4ce80410ffa 0xd247674041808a 0x11620386c9169a 0x2c1451280b31a2d) (w 0x3ec3dd40479ac6 0x30344a2844b00ce 0x1661198a21026e 0x311c20382c50089))))) (q (q (q (q (w 0x25342b2899b073a 0x11c2af823300b2 0xea4119804b0082 0x1161198d748083) (w 0x29e43dd81b114e9 0x8cc02088df008a 0x312415d813c8083 0x17413240458afa)) (q (w 0x24740b4804518da 0x257a022c39d0afa 0x1b54370899d005e 0x11341698ac0808f) (w 0xbec02e807d06c2 0x2b0c03980450096 0x384c0aa4045931a 0x1cc04580a5133a))) (q (q (w 0xac4cb845f015e 0x166022804110d6 0x58c27382fb2025 0x116022891d0576) (w 0x24e425d807d0185 0x257c0ca8059008a 0x104435802b00be 0x1722022c05d11be)) (q (w 0x27b4395879f0346 0x2534015805d11be 0x21ac02588c1008a 0xc0a02cc95f0082) (w 0x27b445a872d0cce 0x17446f40618256 0x265c4ce806100cf 0x68c7bb81690d26)))) (q (q (q (w 0x15944cd839d0d92 0x230401580590abe 0x2534020886b0096 0x99202cc95f008a) (w 0x15944cd839d1ace 0x31b403e88490e96 0x253448e805900ba 0x21ac02588c1008a)) (q (w 0x10602f895f0082 0x21aa022c2fb18d9 0x12e40dc40599426 0x1860dd8401096e) (w 0x1d4035c5fd0629 0x1ad41b88073133a 0x17c32d899712be 0x12c46080411046))) (q (q (w 0x136c825407f8056 0xbc267863711be 0x266c7de84a71432 0xbec030886b00fe) (w 0x198432d898d132e 0x17c4af802b0966 0x23040208823129a 0x1bc540402f8096)) (q (w 0x18668c8b511a9e 0x18443589bf00cd 0x1ccc3c58eb5086a 0xac73d87a90f3e) (w 0x104411804b1182 0x253449c805f12be 0x27a017c02f023e 0x1a0454485e7052a))))))))) (q (q (q (q (q (q (q (q (w 0x265c33182fb1ace 0x34c43fe84e3066e 0x25e47d685a107c2 0x24e402f895f123a) (w 0x2cc02c4061899e 0x208c02588c10116 0x404463640598082 0x1324222848d008a)) (q (w 0x1ea439980590996 0x133c69680610b92 0xbc02f804b0056 0xf8454440619272) (w 0x13b414080750512 0x19c422384451c6a 0x12c17d82e105be 0x38ac11d829e80cf))) (q (q (w 0x5bc56785330a6e 0x31b415d8445165e 0x1ea4399805900ce 0x10401580610b9a) (w 0x18649c802f00be 0x13b467c807300e9 0x1146368cfb05c2 0x237c2da8473165e)) (q (w 0x164435835f00ba 0x1e7c3998a371636 0x21242d385c90f52 0x2304015893900c2) (w 0x257c02088230096 0xa32022c02f00be 0x267403a899b0bfa 0x230442480730656)))) (q (q (q (w 0xbec02088230096 0x265c01784b31ac6 0xbe01580450cb6 0x21ac11d87d10ff9) (w 0x237c01784db05ba 0x196c4cb82fb008e 0xbe02f895f008a 0x63433d84370899)) (q (w 0x38747de80910656 0x12c33282fb1ace 0x117c022c99b12be 0x10470488230ae6) (w 0x11e02f802f0abe 0x11402382bb18d9 0xbc2af8e090ae6 0xbe02f80411046))) (q (q (w 0x62020c7cf1cf5 0x23640678857038a 0x180a022c8ab10f2 0x4bc3d6866b0bd2) (w 0x39ec27f85a300ae 0x1e7c22985470b92 0x1f5c5d389c30f1e 0x26ec0ca872f0e56)) (q (w 0x22ec45b88ab10aa 0x1ae2023c37106fa 0x65439782551386 0x6c1fe40579376) (w 0x1e7c0ae83530b92 0x1e2c0c887210eae 0x3ad45d58c510f26 0x38c0e385c88037))))) (q (q (q (q (w 0x1ccc390879f02b6 0x6e400d87930f16 0x6e1b88eb51756 0x3e9a02cc02f12d9) (w 0x18649a847b0cb6 0x1fe28285650169 0x237a041c65d1181 0x257c46088f913de)) (q (w 0x24639981ec810b 0x2392021c0130085 0x212a04ac8ab019e 0x224691409787e2) (w 0x27e23689ec8133 0xdbc13740b98b4a 0x114c01180ee817f 0x15246af83530b9a))) (q (q (w 0x16c40c888950f4a 0x81c3b2876d0956 0xdbc1e289e3098e 0x268c32b899c8047) (w 0x32e1c886008187 0x8a067ca1f06b9 0x325463a40238aca 0x9ec0cb809881ab)) (q (w 0x35e08b8aea8133 0xcf411e83670119 0x2364dd872d0eba 0x36e62b8fad0975) (w 0x23206fc5a50975 0x2360ca83c501ae 0x232206bc65f1af1 0x36a06fc8b901be)))) (q (q (q (w 0x1cc013865f0966 0x79405180d7032a 0x9c44c40a38cbe 0x2502051c4b30146) (w 0x234449f88b313c6 0x15945d540d791da 0x36e4cd88c112da 0x38e476808d1281)) (q (w 0x24e40df8acb1265 0x38c06b8767004e 0x23442788941078a 0x1cc05181e511da) (w 0x2ac3388aa281af 0xc640a5887b01c7 0x3be06b8027088a 0x298c70782b1049d))) (q (q (w 0x59c1fb811705ca 0x39ea078c27b0ede 0x1ea407bc8d70b56 0x52c01e836701e2) (w 0x9c46580ef11ce 0x942077c07301ae 0xc640a58eaf01c6 0x35c01380e3888a)) (q (w 0x47412987aa81ff 0x16842d184e1061e 0x1af435f85c907a2 0x26244d480f512ea) (w 0x3c440287a90f9a 0xf401d8367011a 0x19942f384590296 0x9c07780ff09ca)))))) (q (q (q (q (q (w 0x3aba077c07301ae 0x3be077841b082a 0xb6c20c84a10cf9 0x15dc0b182e50bfa) (w 0x270c40783f70d7e 0x1ea43d180190ede 0x23642af8e7b056e 0x22ac3e088d710f2)) (q (w 0x6646588e511ce 0x4c40cc8f7b17ad 0x13f43968b99151a 0x22c0588c5913ee) (w 0x132c1df847f08e6 0x111415d889d1496 0x2e9c19e897481ff 0x2ec1998b99022e))) (q (q (w 0x133c27382db02c6 0xaec013855f01fe 0x315461240bb832a 0x3fc2d284fd099e) (w 0xaec2af88f30756 0x6405d8901032a 0x1cc15d8445004e 0x1c1200cc0ef01ae)) (q (w 0xfdc4db8f9d050a 0x1dbc3ab89c3079a 0x1e8c263818f0d2e 0x16941378add0f52) (w 0x139446b85ab01ee 0x1f04472887911b2 0x1cc46588e71156 0x2fc46440bb81de)))) (q (q (q (w 0x2fe4c480f512ea 0x2fc76e8b9b14d1 0x1cb45468bd708d2 0x1314045847313ee) (w 0x26a207bc1950996 0x124c4f640bf817e 0x3fe0ca88c708d2 0x169473d81bf0f41)) (q (w 0x4060ca8a651172 0x4041b7812b0679 0x36c05f83c501fe 0x36e0ca80f7086a) (w 0x240447f80b911e5 0x139403980db115a 0x6401380bb01de 0x40446040b981ae))) (q (q (w 0xcf445a8a6881b7 0x2fc1e280db0256 0x15945d340bf832a 0x22b447f88f30256) (w 0x9c05c84cf017e 0x6427280bb032a 0x83200cc0ef00e6 0xca4458892d1626)) (q (w 0x3bc00c88eb119e 0x8200cc07301ae 0x1cf43c281250a06 0x13842d780e10192) (w 0xe541e8835d09ba 0x25944ac888b12ae 0x1d9439580e309ca 0x3c41f987930f52))))) (q (q (q (q (w 0xf40a587f506ce 0xf1448685e708b2 0x24c401388d512ce 0x6447880a300e6) (w 0x128416b867c8043 0x133c44e8a4b0996 0x255c2fe85cd0bf2 0x11142af80270d7e)) (q (w 0x8c4ab40b98576 0x1e9405c84e51286 0x278c3b4876d1386 0x22dc1b7807312ce) (w 0x235447889650042 0x6444589591262 0x79434240198146 0x79422c89fa8043))) (q (q (w 0x8e05180190042 0x29417e89470181 0x13bc10180270173 0x84011820900e6) (w 0x640f289fb0146 0x8627780b88033 0x8e2af82bb0b55 0x157c2b282bb09c9)) (q (w 0x235a05cc66d0147 0x8c47287c10cda 0x2fe00c80648177 0x30a060c41d0575) (w 0x1b0c04680c980e6 0x13ca046c019004e 0x6404680d7804e 0x103c006814c811b)))) (q (q (q (w 0x29401f825d015e 0x36e3858286807f 0x3be45c8a650cd9 0x2fc00c80bb11c1) (w 0x2c41a540bb811a 0xfc02b8acf022e 0x79415d84450abe 0x15e461896f1342)) (q (w 0x15c272850504ed 0x2fc00c896f107a 0x2ec0ca8027011a 0x2ee1b7839e80af) (w 0x157c05d866d14fd 0x99c53f40f18576 0x3c427280bb01de 0x2fc00c8057016a))) (q (q (w 0x5c202bc027011a 0x15c06b408d8162 0xc447d40578032 0x15e00c80570063) (w 0x1ec79f833b0689 0x2a8c04c82ef00da 0x29413d82e1168e 0x25bc32b871280f7)) (q (w 0x15c10b81e50032 0x6600c8031004e 0xc65518071168d 0x1bbc24b863d01b5) (w 0x15e3ed87a90b96 0x5da00cc05f0031 0x33c53e87a90c3a 0xd4a058c3c506ba))))))) (q (q (q (q (q (q (w 0xdbc05a40bb8e9e 0x20c45f40bf907a 0x33e2698d628107 0x22206bc27906c5) (w 0xd9206bc0d704f2 0x35e13c80d704ae 0x312c62680e9065d 0x1d743b2823d0762)) (q (w 0x6541e2872d0e56 0x17742ed86ea81b7 0x640138ed881d3 0x64039841e81df) (w 0x3de0138d6281e3 0x28dc08b855f180d 0xdbc3b2833d0082 0x1694067808313c6))) (q (q (w 0x41bc7df8247032a 0x3bc0788019004e 0x33c2638082820f 0x41bc7df82470b4a) (w 0x6408384e5004e 0x17c07780f1078a 0x22d463c8b6c819f 0x9c75040ef8b4a)) (q (w 0x39ca067c019019e 0x29406e8b37156e 0xe047f482fd09de 0x640f28a0b13f6) (w 0x33c10b80090406 0x37421f88f281e3 0x13bc05282fd0426 0x23fc1fc8b8713f6)))) (q (q (q (w 0x64067820301e2 0x18440db401983ca 0x55c1cb86c6819f 0x3c63d085ca81bb) (w 0x41e3538f6704d5 0x20ea087c6930e61 0x2f72088c93906f2 0x22c048411d82ca)) (q (w 0xd9c58740918f52 0x19ec54483d10bfa 0xab416182bf099e 0xe7c17d82df018e) (w 0x294232411f8096 0x48e15d8b2f1496 0x27b2092c04b07fd 0x13cc061807f03e6))) (q (q (w 0x19245688b6280ff 0x6c21a842e825b 0x65444589591036 0x1fa00dc12b1fb6) (w 0x13940928073004e 0x1c046407f80be 0x65432b8acf024b 0x624279802f007e)) (q (w 0x1fc15d84450182 0xfe02f81e50096 0xfc03fc0270d85 0xb6c03c8586807f) (w 0x2b345cc8a850a56 0x26c0f440798576 0x102441887330472 0x39ec1de83c90f52))))) (q (q (q (q (w 0x1cc01788c90202 0x22dc5ea802705f6 0x79402580eb14ca 0x131204dc03f00be) (w 0x2e9c21a84cf2066 0x254a060c12b1756 0x402c2f6840515ae 0x1d406081950036)) (q (w 0x17c025812d00fa 0x1cc17d8bf30256 0x344200dc03f004e 0x20a407a80ff00fa) (w 0xbc00d83950aca 0x12c04d8073004e 0x6e272803f00be 0x1f440780470089))) (q (q (w 0x22ac01180950256 0x139400d88e511aa 0xfc02f81e50096 0x173404880668037) (w 0x404c09684cf00fa 0x1cc0138079022e 0x6c15d855f05f6 0x37a00dc05f007e)) (q (w 0x22cc45b8bd50da2 0x1aa01fc04b19ae 0x11603a881700a6 0x133c170848b0ab5) (w 0x172c04581170abe 0x1e840f581e90b92 0x20ec1e481bf0e5a 0x27c272804500fa)))) (q (q (q (w 0x33f40ca865f0b4a 0x22646d68bf1005e 0x1cc03282fb004e 0x46402f801b007e) (w 0x2a343ae81108037 0x3e4c124402f8faa 0x195c09280ee807f 0xfb40ca805900d2)) (q (w 0x1b0c02f84f303ca 0x1cc01380c30096 0x195c00387a6808f 0xee402c820f0156) (w 0x11c27282bb0aea 0x9c27986c3032a 0x11e032801b00be 0x344045826d01a9))) (q (q (w 0x133c60d8cf31c86 0xe741cd8a190dce 0x2fd4094805f06ce 0xfc27280d905f6) (w 0x11c6b381e50096 0x22d408c40678036 0x2fc467e88991836 0x17c1ce832b099e)) (q (w 0x36417d8bf50252 0x6c0238d6700ce 0x10a00dc1e50096 0xbcc17c82ed03f2) (w 0x25b2021c2030816 0x2a43d3402b8056 0xbe4674882505be 0x195c0038097014a)))))) (q (q (q (q (q (w 0x65410582110052 0x9c27980690056 0x1e032801b00be 0x82c32f84a3162d) (w 0x1a40158ae3110e 0x1cc013840905ba 0x79400382fb0086 0x35c2003c01b0406)) (q (w 0x1fa45cf8b8b049a 0x235c0e48259042a 0x1e00d81e5000e 0x362a00dc02718da) (w 0xc9c1b082db0502 0x2084039823700fa 0x45c095811b09ca 0x1c48c82fb0096))) (q (q (w 0x1a04169801e8053 0x17c05b84cf0cfe 0x19746b1802900e6 0x16400381e50096) (w 0x12c041801b05f6 0x294063401f800e 0x7c6b1802989de 0x6c003804b05f6)) (q (w 0x9b425f4007804e 0x24c401789408037 0x29417c842c803f 0x364c1a08428805f) (w 0x3304052802f1e1e 0x3af40c98d1c805f 0x1b4021ca250166 0x3c2023ca250bca)))) (q (q (q (w 0x21cc33f81bf099e 0x20b403982cd0b4e 0xef470a8d7b0c96 0x102c5a984091b26) (w 0x9c02c8a9b05f6 0x17c431886510ae 0x2e4c0a84067800e 0x11c0ff837b165e)) (q (w 0x29d4053857900de 0x1b440218005001a 0x16033805f0096 0x25c3d083c9037d) (w 0x133c2e584f30d86 0x2cc4568818505f6 0x1dc53a81b30af2 0x9c03480590086))) (q (q (w 0x16033805f000a 0x31f2006c0a10e7d 0x370c23d406785f6 0x1ae11186051f6a) (w 0xd72036c2fb09a9 0x117a037c93f1596 0xb0203bc027000a 0x7c4684079800e)) (q (w 0x25148268a20803f 0x3e416a808e80fb 0x4dc03e832301f6 0x102c2048fab128a) (w 0x226417d804509b6 0x358c32f8dad19fa 0x262c036404580f2 0x1bc00f87a080db))))) (q (q (q (q (w 0x114272806d0cbe 0x7e0d0807300b2 0x17c00f806b1ac5 0x7e002802700ee) (w 0x12c00f80050765 0x157c15d89b4800b 0x11602f883e803f 0x1e846b2809d0395)) (q (w 0x62c06183c9037e 0x13cc4f58073012e 0x1b0c02f8233045e 0x27d432b845f1bce) (w 0x9c02c8005000e 0x1f82035c02700d2 0x1c28c406d8166 0xbec537406f804e))) (q (q (w 0xd846a9861480ef 0x1e617d80b300ea 0x2cb401b859b177d 0x1b403b807909da) (w 0x8cc117807305f6 0x9c035800500de 0x37f201bc0271ac6 0x144431401f803e)) (q (w 0x17c3888a370faa 0x35943d4879f0f42 0x3912028c4b3105a 0x1d41b885fd062a) (w 0x28c02882391012 0x1cc439800510e2 0xa43f18857006e 0x12c013806b05f6)))) (q (q (q (w 0x9b405d4051800e 0xe747218e8f01fa 0x17c27284cf06ce 0xfc5fa80d91432) (w 0xdc03982fb00a2 0x1c554806b004e 0x17bc0d54051804e 0x1dc03686e700ea)) (q (w 0x8bc11980730166 0x14401382fb000a 0xf5a03cc03700d6 0x3f6403a8dad00a6) (w 0x18dc61d405399fa 0x20ec0298a1906ae 0xbec03c8bf119fa 0x8cc11a822f0cbe))) (q (q (w 0x16401b807300a2 0xde0358005004e 0x1ac01b80270341 0x2c0088142806f) (w 0x4630781608017 0x2194101802f0091 0x17c023402f800e 0x80c0378d63008f)) (q (w 0x12601b80270096 0x345a98bb108e9 0x3617a82f90142 0x1c54d802f1551) (w 0x392017c027006e 0x9c034802f001a 0x3602480370406 0xbe006804b0c45)))))))) (q (q (q (q (q (w 0x157c2b382bb00a9 0x19c4243811e806f 0x13b42f788c7099a 0x19c02a82d30cf6) (w 0x28ac036807705f6 0xe7c04182bb006e 0x8bc45c84b301d6 0x940028233101a)) (q (w 0x12c006800710aa 0x376a01bc02f0c32 0x22dc0c585a708ba 0xdc45984d700be) (w 0x8d441887e7005e 0x215445c8005045e 0x12c00688ab004a 0x2e5c25f4005800e))) (q (q (w 0x6cc02140078566 0x8ac019400d944a 0xce1c38d24805f 0x12646ba8f9714ee) (w 0xde1018227017a 0x2aac568855f0711 0x6140cd81af011e 0x5040ea8a87139a)) (q (w 0x3c4414b40498166 0x872005c0370016 0x291c1e7403794ee 0x3341148d750fd2) (w 0x1446b88cb021a 0xdb4020404b8406 0x24a028cff7104a 0x1d6c3d287650fa6)))) (q (q (q (w 0x4436640538ebe 0xa2008c1cf023a 0x8c424c402985fa 0x19e6a7838480b3) (w 0x7d46ba8a771485 0x16410c40698456 0x1e441a9406b843a 0x12e025808080db)) (q (w 0x1be0c184170245 0x1d600282cb10c9 0x12a03bc5a518c5 0xbc033404b800a) (w 0xe1c01b8a0e80f3 0x41201bc0a10406 0x25bc6c28fcf005e 0xddc22f802b0cae))) (q (q (w 0x11141ad806e80fb 0x2c9468e406f8166 0x15f415d4081822e 0x24e00283768123) (w 0x9c05a80b914fd 0x17c02084f2812b 0x268c4b789a10146 0xd3404980bf012a)) (q (w 0x14013807300fe 0x256013845f16be 0xdc0ff808103f9 0x2061018027000a) (w 0x254002802700f9 0x24e0138092812b 0x13ca04dc0270191 0x21ac1b6811b067a))))) (q (q (q (q (w 0x244037882300be 0x19a4770409d88be 0x140428fad0e56 0x195c1e28027069a) (w 0x27402a807300be 0x24c5af809b0cae 0xd34013807f012a 0x2f243338a40810b)) (q (w 0x27e1e285b30cd2 0x9b4116897714a1 0x208c5a380430242 0x27c04b802f00f2) (w 0x1540428ec50166 0xd340028657013a 0x2d7c049809500fe 0x216013845f0136))) (q (q (w 0x3d0c4f685a50925 0x24402a805f09e6 0xf145af8095069a 0x117c049807f0136) (w 0x2460138085132e 0x244412805f0409 0x246042809b0126 0xdac081872900ad)) (q (w 0x172c6258c4d06d2 0xe240df80e70ece 0xf144258fed0316 0x14204bc97d1136) (w 0x17c2798097005e 0x21b4059806f00aa 0x117c04289970122 0x1cc03f834d0136)))) (q (q (q (w 0x2d7c0498095004e 0x1403e802715da 0x34745434051804e 0xb94528406f8166) (w 0x2d1c156826d05be 0xf042ec407d804e 0x4840368eb480ff 0x1142036c8d7101e)) (q (w 0x18dc25086eb021e 0x4421384e70cfe 0x2c4c02c80c48023 0x206040836f15f6) (w 0x23c69681d50ef9 0xd742af84cf00aa 0x3efc7d68e7b0822 0x1e94123836f00be))) (w 0x11c10189e30eda 0xd346b180190a32 0x14750807320e6 0x216013906f1db2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14161666199),(1,170159794802573447013674270624883251871770),(2,1581242),(3,846844687145160997130964754457),(4,1761313),(5,72844864897653925808185377),(6,76170960644295522262442108),(7,98967590600843),(8,517270574829825499438066711905537889378364),(9,98967590600851),(11,657604719695413264),(12,136352328269855),(13,11437733493363985276953),(14,6509830169),(15,1117006517242740825),(16,623994626214472011642167337105),(17,9150625505885796638778),(18,12214255649),(19,235),(20,132505044172945),(21,15704342561),(22,1135012669817847841),(23,113810125070489),(24,70730683757550851753033870),(25,58639986517186433803927585),(27,105563787747361),(28,113811735502881),(29,15503646784),(30,132506654802103),(31,1121528813870309583),(32,309514329630174497402702463008),(33,8634008573884255953034),(34,10469720092),(35,70730646882077102776254623),(36,41875043097844871262948050404096040992),(37,12482723873),(38,1035928528602734689),(39,623997044324473749823011897524),(40,16107651127),(41,6389575557072351248608943141249056),(42,14362787926),(43,39461938150166757315176349699717342854711643226144),(44,1085474173495746705),(46,187),(47,219),(48,9187518993483057954984),(50,1966286),(51,7896026206101581267083),(52,1134994527809118332),(53,8892204447419501608993),(54,460559637005355570860086714406),(55,8634008573884658606230),(57,253),(58,623994323392626708838778929182),(59,5050916748228279694517825171841056),(60,7896138808736783507595),(61,38884604643228138406625145168160071825),(62,3772954080574683060116648072781846),(63,18611321846558736723369934308470300706),(64,6288161068236368399302656335994913),(65,128658296979510),(66,1117019163908194359),(67,136903090692231),(68,101716906524814),(70,1080977719821459568),(76,127005875159182),(81,8523328109439380889689),(87,1040449725315358862),(88,1393961289354206605334089794715049406314758176),(97,138554573144188),(101,1121523313090486425),(103,1121528813870317776),(107,824241204711333985),(109,47688589897599826717041831136735780887),(110,136904768397465),(112,1747451636638908488),(113,70730683825120790692970679),(114,9664471073),(116,208915598712892),(117,14564114486),(118,767592950577837568706499502102),(119,4198810400709563766922617561538582),(123,1884366),(126,871585958027008451779867836448),(131,1058446529826791566),(132,1121522765348356274),(133,1121522765482598578),(137,76170849999863175491092535),(147,4427745545031283966004),(165,1053956124741918855),(167,1135012671697158205),(172,113811266052235),(176,116561924391106),(178,16712114389),(182,579425458483194354400245137542),(191,132506654679182),(195,50475051293364720217825302),(196,15772475619),(218,18136064199188913963876374),(223,126035128862779262621941786),(230,9150566931048664883227),(233,9298023808194401697969),(234,118211392823431),(235,5801308951070501719579938782265478),(256,66498631651092862805975184),(260,105563720744993),(270,105563586428961),(286,94905288935630121780789279),(291,15705358432),(295,873796743799586950),(299,12282405043),(305,1121528813870317745),(312,16912711773),(323,15052993577442018517068),(325,98968060395688),(329,134155586912434),(334,1859763),(336,8634058125027579314318),(339,14295916691),(344,12282388627),(346,1121528813870317781),(347,4612122915974116999197),(349,127008090284239),(350,16174932169),(352,13825720350),(360,118209782390937),(365,1085484072456282306),(372,1017930627868450997),(373,30908242676918713102727459530913218592),(392,1121528813870047413),(398,1053960524197716115),(399,1080969475833340048),(404,13893132430),(405,1121528813870309552),(406,127005875232915),(409,1116998272919207993),(426,1040449725315408022),(441,11806208973589042167833),(442,11806479223652350337056),(444,940939013525403961419945697309),(450,87421711728779),(452,2880342351894699334834249099640858),(453,8523364149784963440774),(454,9187564044875044675765),(473,13825916982),(483,11585118260682304167978),(488,12987052816778589241376),(499,8560329705974331482318),(511,16107618358),(520,309514329630138468605683499040),(530,136905372598441),(550,1035927981665894568),(560,1117021364273487959),(563,8633913996644156047532),(572,12175328513094859710474),(573,9187564043223227007144),(576,11806461178467179749408),(594,940939013525403961420281241629),(606,7084261373319203307553),(607,11437526309087280939033),(611,299610809352780439751368302624),(617,70730646882077102843043937),(620,824242854582894622),(626,14362820694),(652,128658296782878),(745,15705358563),(748,277330306866150144393750085666),(754,70730646931628243549503647),(774,136904701657257),(783,7708172341677700124820318760296474),(788,114363102445727),(790,1058459724167766167),(824,8634058125027579355278),(834,927847086958428193),(852,4746653365566915461945483857084550),(865,131957100331066),(883,76171514199766513923522731),(888,58034306108762754844328078),(895,8486466158039661658246),(901,15089887040847405711394),(904,3547451),(911,3514649),(917,3383583),(939,3547447),(941,3383611),(942,3416379),(951,3547457),(953,1121528813870252205),(955,80273610948709),(956,711649014735487006),(959,3187019),(964,128656686448704),(965,3383639),(971,9150449851754554531870),(978,3514721),(989,1053922586415644778),(992,9150449853955188408377),(995,2535581004225145997741678519263246),(1002,3416445),(1017,9187564032779745771693),(1085,837749804301860922),(1086,864771402066083904),(1088,114363102224523),(1092,132503433453707),(1094,981864992377716826),(1098,3383607),(1100,128657491869786),(1106,9298244509318241714380),(1114,309514329630138465305336471574),(1168,136904701403248),(1179,36557907971070132391120708948521549968),(1225,136354878570616),(1237,932333643954790539),(1239,8855432564711244300430),(1245,10551947470165694996502),(1249,3449209),(1255,8486484160886587252763),(1257,4464580488031405129753),(1265,96718677800160054364004384),(1277,105563720646689),(1279,968374535870169230),(1285,105563720712225),(1298,113810192195738),(1307,3383643),(1313,1134987379708313724),(1314,80273610948704),(1318,127005875372202),(1320,19647073926779507122053142),(1329,127005875388566),(1332,1116998272918749241),(1338,87971601793163),(1347,113810125045910),(1350,3416411),(1359,127558852591799),(1361,127005875323022),(1362,5050916748228279694518374927663136),(1364,128656686170142),(1369,15503745190),(1386,131955691233424),(1392,37783211921949166198521888),(1402,9150639008432972570679),(1413,94001066421122474233430048),(1427,14698414144),(1428,12885639232),(1431,1040449725315760270),(1443,1053944578527314058),(1453,581901641568037320048243843206),(1455,1966310),(1471,1121528813870252208),(1498,87971601817739),(1524,9150296712869919252510),(1528,128656686399546),(1542,972895731106177177),(1565,37782916796570231252451357),(1573,11806479192865622130720),(1574,11806479192865622065184),(1579,15705161824),(1618,128658296733720),(1643,128656686366774),(1658,12214550582),(1662,138554170261628),(1664,9150404801458388541468),(1676,8634058125027579256970),(1678,1053944578527420558),(1682,873778601589293190),(1683,13893132447),(1686,968388282986971275),(1689,1040445877024710791),(1691,927847086824210465),(1703,963870386017198219),(1706,1121528813870399654),(1710,720663362090942603),(1713,15705358542),(1721,87971601760391),(1731,8892204436974610931858),(1750,136355147006072),(1779,16107421726),(1790,136353804386393),(1792,8080547694432385982598),(1806,9298280541963685331113),(1809,6161928673233353097294),(1813,8634058125027579117706),(1816,119311374590104),(1826,10603937822),(1839,824246703410618515),(1843,4746653365566915461945481910894726),(1852,113809252540446),(1853,12987070831177367224352),(1863,711652309847171095),(1867,12482986042),(1872,128658297061440),(1879,127008761233591),(1882,12618009843414642122777),(1885,127005942538418),(1892,1121521114201645228),(1900,128658297012282),(1923,132502560841867),(1944,1121530463808970936),(1951,963857191877664907),(1962,537320986753730234229943689230),(1969,128658296766492),(1970,128653061644312),(1974,9150404794861318774800),(2006,9298212975316300472413),(2015,128658297274458),(2028,9150512885652569923662),(2035,9298275991627162722397),(2036,15436726368),(2055,1035945575932190859),(2078,86446239585456102966550550),(2103,136355147202680),(2105,138554170458236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404124 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xde400f822b1ec5 0x197402f8fbf1cf6 0x28dc3ea87a5010a 0x1d943b3876d0eb6) (w 0x11c101824713c6 0xd3400c906f0a32 0x14750807320e6 0x7e0138d631db2)) (q (w 0xc1728e1d0899 0x14c0ca83b10532 0x199402f8fbf1f5a 0x3b640399073078a) (w 0xd3400f80051d42 0x26ea001c051004e 0x1cb411e8c4b069e 0x16940df80530ece))) (q (q (w 0x197402f8fbf139e 0x1cc83983c50006 0x140138ea11db2 0xe0138247003e) (w 0x5b408582db1a59 0xc3454380350d52 0xf141d883ad030a 0x3a8476c807320e6)) (q (w 0x19c414c8d27000a 0x358c059834d0bca 0x7c028802700be 0xb940088ca4806b) (w 0x312c626836706da 0xd43ad87650fa6 0x14400185191a4e 0x1cc83983c51ac6)))) (q (q (q (w 0x140138ea11db2 0x3941234003803e 0xd346b180290006 0x202001c051004e) (w 0x3a5a008c051000a 0x164408401f85d6 0x2164479801d01ca 0x34016401d91d6)) (q (w 0x80c039800519fa 0x84554400d804e 0x8610189fb0412 0x1e4408801b168d) (w 0x1f541bc8835005e 0x1e843ab8711146e 0x15473d87a90f3e 0x2c9c059811311e2))) (q (q (w 0x23fc42c88f30146 0x232c47c87891202 0xc0398027069a 0x7a00dc0050032) (w 0xd340ea838b05ca 0xbc03988e70006 0x176200fc02717e2 0x225422a876506ea)) (q (w 0x12fc03689d314a2 0x2d1c03e826d055e 0x7c02a80790242 0xadc419802f101e) (w 0x235c42b80230166 0x2fc447388e50f82 0x1994013834d10f2 0x14400185e700e6))))) (q (q (q (q (w 0x7e00d80050032 0xb94415818705c5 0x2cbc0578071022e 0x1241aa81d50716) (w 0x131a011c0b312ea 0x14034814f04e2 0x1fa016c07312ea 0xf44240837308b6)) (q (w 0x1c7c3d2876502ba 0x274c5288755112a 0xd6090836f097e 0x9b40378d4f168d) (w 0x154016882b006a 0x21cc05180b30046 0x229c4ba8cfd1352 0x9c0398665069a))) (q (q (w 0x6402880030bce 0x8e00f801b000a 0x2aa405180411c89 0xd343cb887110ca) (w 0x1400c8003004e 0xb600d801f0046 0x133c33b8b0b01d9 0x18a42af82e50666)) (q (w 0x7541c580af022e 0x2cc1aa84450576 0x12d423c4035869a 0x16442c6805b0c36) (w 0x303407084fd0efe 0x157c2b5856f092e 0x169473d84110dde 0xf14074805f1132)))) (q (q (q (w 0x15cc7b28fd8808f 0x17c44c40499b5a 0x12402dc04100a7 0x28dc3ea87a5008e) (w 0x278c3b287670eda 0xd462b8dad06de 0x49c30e83c6806b 0x172c57086ef09ba)) (q (w 0x158c4cd88031fce 0x1d6c1e285650ac2 0x1e943b387d50eca 0x112023cc4b0eda) (w 0x1160238041056e 0x11e31d84dd1875 0x1dbc38582e71899 0x15e1e28057050e))) (q (q (w 0x15c1c4805f0399 0x26144518fe7008e 0xdac57a8d011eda 0x164022836f06d2) (w 0x2cc1e2834d005e 0x380454340459a4e 0x3ad408b881b00de 0x18a469984350a92)) (q (w 0x1e2c3d285cd099e 0x312c02087650eda 0x15402283331bfa 0x6c00f8023006a) (w 0x9c02880730006 0xb4693834d000a 0xbc2528840808b 0x1c35f402f92da)))))) (q (q (q (q (q (w 0x270c0178dfd103a 0x1d6c3c58a370faa 0x1d943b38769112a 0x11453489731896) (w 0x8c016803500aa 0x144001801b003e 0x1e1a68005004e 0x36b4230836f00b5)) (q (w 0xd402a800718ae 0x6c00f8023005a 0x9c028834d000a 0x3c1c10e40078006) (w 0x9f471182991aba 0x61468e80f30762 0x1d440fe81ff0eba 0x197c1e28011006e))) (q (q (w 0x34010804b003a 0xd3400382030056 0x144001802700e6 0x33a003c0050032) (w 0x22d404584cf1eaa 0xfc02a85a501de 0x2164479812b1652 0x1cc00288cb1202)) (q (w 0x1c1a6803f00aa 0x2a92006c00300a2 0x239c46b88330b66 0x53c003800300a2) (w 0xad2008c00500e6 0x133c16d80fd0afe 0x38c200dc6651242 0x1094452847b01ba)))) (q (q (q (w 0x763028773019e 0x13c1d0825f126d 0x1cc028834d0402 0x1412180070006) (w 0x6c81e8864803f 0x1db439587a500be 0x53c00883f30eca 0x3cc47478367003e)) (q (w 0x594299857f0a6e 0x7427382db056a 0xfc0148055001a 0x9c039834d000a) (w 0x14433280071242 0x1dc029400d8006 0x33f43c48c5717e2 0x9c002800d0023))) (q (q (w 0x1c001807300a2 0x34642f88b46801b 0x6e0598003004e 0x6c0338d4f0de1) (w 0x3cc41d083390526 0xad40b2857f0a56 0x5fc02f801d05b6 0x1401f80b30052)) (q (w 0x24840398027069a 0xc00380510cca 0x1400680110037 0xc0038073004e) (w 0x6c4fd400380a2 0x1441a680050052 0x2ed400540078006 0x1e2462b86851a6e))))) (q (q (q (q (w 0x80c015865f000e 0x14401380050006 0x21c426988648007 0x1400c800310aa) (w 0x1400c8de6800f 0x3600183fe8017 0x1e941d685cd11ad 0xfd43b2876d0eb6)) (q (w 0x3aec0f0830d077a 0xc7c56a8089022a 0x133c0698245135e 0x220451282e51bfa) (w 0x52409a829900c6 0x2d1c68e803105c2 0xec19680991546 0x2c059800d04f6))) (q (q (w 0x2e0028b5f004e 0x5a008c15908cd 0x22345218a450f8e 0x2ac052808b011a) (w 0xa2c14e860c802f 0x3cfc1c88ebb04ae 0x2645518b470546 0x9ec013805f01c6)) (q (w 0x6e0058b5f001a 0x1cac3b28c4b0185 0x298c1b3811703da 0x1d400b82b11d76) (w 0x1b0c00d808b014a 0x9c02f803b010e 0x2d7c006800b00e6 0x4540e981e0802f)))) (q (q (q (w 0x2b5418f89af048a 0x2894440806301a6 0xb8c1708b470062 0x2cc065832d1a3a) (w 0x9ec0398027002e 0x140058b5f001a 0x3631681fe8017 0x403c53a4017806e)) (q (w 0x6e00482030086 0x294083838316b5 0x2acc01c89fb1416 0x5e101801704f6) (w 0x80c4fd807b0411 0xc01280170012 0x34745124009800a 0x5c0048037003b))) (q (q (w 0x80c0128b5f04f6 0x2e00180050016 0xa82006c0b30019 0x399c715401780be) (w 0x76059801c803f 0x8601380030105 0x1cc464807719e9 0x8445588ad0016)) (q (w 0x1400188550032 0x152011c0031172 0x10419980b1015e 0x22b445c80a30b4a) (w 0x232445d88ab000a 0x22e403b8003118e 0x17c03988b71192 0x230401080230166))))))) (q (q (q (q (q (w 0x1445688ab004e 0x1a011c00b0006 0xbc40084029804e 0x3e0058889001e) (w 0xca400f831d1a49 0x1f5430f81b48023 0xf140ca85a5151a 0x290c446872d01b6)) (q (w 0x1ddc43d8a4510fa 0x143dd8e7903ae 0x42200fc0730006 0x1094009402b854e) (w 0xac401582db0fe6 0x9c02f838d002a 0x3c008801f0027 0x21c013805f071a))) (q (q (w 0x56011800b0052 0x7fc1c289ab0489 0x2cc0a489ff05a2 0x41748160803f) (w 0x1bfc543847f057a 0x44007801f201e 0x9c0a585d300be 0x349c059800b000a)) (q (w 0x2192000c023002a 0x298c26c8be91cf6 0x21cc43187790562 0xe0c79f401180e6) (w 0x44055800f0132 0x21cc625876d0f4a 0xf41b3803b10ae 0x17c07184e50296)))) (q (q (q (w 0x1400c802700e6 0x4600080230016 0xfdc3b2878b0a91 0x4d417284351bfa) (w 0x1bc1708017022e 0x38c27280110166 0x9ec01d802700be 0x2c000803d06ce)) (q (w 0x130c3b940118046 0x35547648a9f0112 0xf400886050622 0x2c011800104f6) (w 0xe402688648003 0x36101800d10e2 0x94006801b000d 0x1400c80030002))) (q (q (w 0x740008009000f 0x80c003802704f6 0x1e0018001004a 0x10c00480130979) (w 0x9c02f838d001e 0x80c0128007010e 0xc002800b0002 0x93a003c0650003)) (q (w 0x26453180ad014e 0x51405680d68013 0x360a28d728017 0x400280190581) (w 0x4600080f6801f 0xbdc075831108f5 0x1c00182f104c6 0x335c3738a4c8027))))) (q (q (q (w 0x2dfc19583e70312 0x400180730026 0x4400780070c0a 0x397c5da8032801f) (w 0xc012800d000a 0x1aa006c203001e 0x340078007000a 0x3fa4005804c800b)) (q (w 0x400780211326 0xc00083b28017 0x4d40248040801b 0x226462b8cfd17e2) (w 0xec013800906ce 0x1cc000803d065a 0x3c00680070016 0x182002c00500be))) (q (w 0xcb413d838f1b0e 0xe340008011007a 0x14007802700be 0x42000c00d000e) (w 0x22c420a841b1d5e 0x2e80010006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  intro h55 h57 h87 h112 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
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
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3915 u57 57),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z776 u95 95) u111 111),Z1649,Z2656⟩,⟨⟨Z287,Z3991,Z287,Z287⟩,Z967,Z1892,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z459,Z4078,Z459,Z459⟩,Z1223,(R Z2088 u57 57),Z3321⟩,⟨⟨Z616,(R Z4147 u57 57),Z616,Z616⟩,Z1421,Z2269,Z3670⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3934,(R u1 Z103 1),(R u1 Z103 1)⟩,Z793,(R u98 Z1730 98),(R u55 Z2716 55)⟩,⟨⟨(R u87 Z334 87),(R Z4012 u57 57),(R u87 Z334 87),(R u87 Z334 87)⟩,(R u87 Z1051 87),(R u98 Z1937 98),Z2995⟩,⟨⟨Z522,Z4096,Z522,Z522⟩,Z1274,(R u34 Z2128 34),Z3439⟩,⟨⟨Z648,Z4163,Z648,Z648⟩,Z1441,Z2330,Z3759⟩⟩,⟨⟨⟨Z175,(R Z3952 u112 112),Z175,Z175⟩,(R Z827 u112 112),Z1780,Z2781⟩,⟨⟨Z380,Z4045,Z380,Z380⟩,(R u82 Z1108 82),Z1988,Z3112⟩,⟨⟨Z551,Z4113,Z551,Z551⟩,(R u82 Z1325 82),Z2170,Z3521⟩,⟨Z669,Z1502,(R Z2379 u112 112),Z3849⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3970,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z907 82),(R u98 Z1828 98),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z406,Z4061,Z406,Z406⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),Z2029,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z594,Z4129,Z594,Z594⟩,(R (R Z1390 u95 95) u123 123),Z2224,Z3596⟩,⟨Z722,Z1542,(R u98 (R u82 Z2583 82) 98),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3919,(R u65 Z26 65),(R u65 Z26 65)⟩,Z780,(R (R Z1656 u95 95) u128 128),Z2680⟩,⟨⟨(R Z298 u66 66),Z3996,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z998 82),Z1900,Z2946⟩,⟨⟨Z488,Z4082,Z488,Z488⟩,Z1228,Z2094,Z3327⟩,⟨⟨Z622,Z4151,Z622,Z622⟩,Z1426,Z2276,Z3706⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3938,(R u65 Z117 65),(R u65 Z117 65)⟩,Z797,(R u98 Z1736 98),(R u125 Z2734 125)⟩,⟨⟨Z341,Z4016,Z341,Z341⟩,(R u87 Z1064 87),(R u98 Z1944 98),Z3004⟩,⟨⟨Z530,Z4100,Z530,Z530⟩,Z1286,(R u34 Z2137 34),Z3458⟩,⟨⟨Z653,Z4167,Z653,Z653⟩,Z1447,Z2335,Z3764⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3956,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 (R u1 Z838 1) 18),Z1791,Z2794⟩,⟨⟨Z388,Z4049,Z388,Z388⟩,(R u82 Z1115 82),(R (R Z2008 u111 111) u119 119),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z557,Z4117,Z557,Z557⟩,(R u82 Z1332 82),(R (R Z2195 u47 47) u59 59),Z3559⟩,⟨Z694,Z1510,(R (R Z2458 u47 47) u64 64),Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3975,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z914 82),(R u98 Z1838 98),(R u55 Z2863 55)⟩,⟨⟨(R u1 Z420 1),Z4065,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1199,Z2041,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z598,(R Z4134 u112 112),Z598,Z598⟩,Z1395,Z2233,Z3616⟩,⟨(R (R Z747 u31 31) u47 47),Z1548,(R u55 Z2600 55),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3925,(R u65 Z30 65),(R u65 Z30 65)⟩,Z784,(R u34 (R u1 Z1666 1) 34),Z2691⟩,⟨⟨Z307,(R Z4000 u112 112),Z307,Z307⟩,(R u82 Z1008 82),(R u34 Z1906 34),(R Z2962 u123 123)⟩,⟨⟨Z498,(R Z4086 u112 112),Z498,Z498⟩,(R Z1259 u57 57),Z2103,Z3339⟩,⟨⟨Z632,(R Z4155 u57 57),Z632,Z632⟩,Z1430,(R (R Z2299 u47 47) u61 61),Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3944,(R u65 Z127 65),(R u65 Z127 65)⟩,Z808,(R u98 Z1742 98),(R u125 Z2744 125)⟩,⟨⟨(R u87 Z345 87),Z4037,(R u87 Z345 87),(R u87 Z345 87)⟩,(R u18 Z1077 18),Z1955,Z3016⟩,⟨⟨Z542,Z4104,Z542,Z542⟩,(R u18 Z1297 18),(R u98 Z2152 98),Z3465⟩,⟨Z658,(R (R Z1471 u31 31) u61 61),Z2343,Z3813⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3960,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 (R u65 Z866 65) 82),Z1796,Z2802⟩,⟨⟨Z398,Z4053,Z398,Z398⟩,Z1126,Z2013,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z562,(R Z4121 u57 57),Z562,Z562⟩,(R (R Z1364 u31 31) u59 59),Z2205,Z3574⟩,⟨Z705,Z1527,Z2525,Z3868⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3979,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u87 Z949 87),Z1850,Z2897⟩,⟨⟨(R u65 Z437 65),Z4069,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u87 Z1212 87),Z2053,(R u125 Z3208 125)⟩,⟨⟨Z605,(R (R Z4138 u57 57) u112 112),Z605,Z605⟩,Z1404,Z2241,Z3620⟩,⟨Z751,(R (R Z1628 u31 31) u64 64),Z2636,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3929,(R u1 Z89 1),(R u1 Z89 1)⟩,Z789,(R u98 (R u65 Z1694 65) 98),Z2700⟩,⟨⟨Z330,Z4008,Z330,Z330⟩,Z1023,(R u34 Z1918 34),(R Z2989 u57 57)⟩,⟨⟨Z513,Z4092,Z513,Z513⟩,Z1265,Z2115,Z3412⟩,⟨⟨Z643,(R Z4159 u57 57),Z643,Z643⟩,Z1437,(R u125 Z2321 125),Z3739⟩⟩,⟨⟨⟨Z139,Z3948,Z139,Z139⟩,Z815,Z1769,Z2755⟩,⟨⟨Z369,(R Z4041 u112 112),Z369,Z369⟩,(R u18 Z1089 18),(R u55 Z1968 55),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z546,Z4109,Z546,Z546⟩,(R u82 Z1316 82),(R u98 Z2160 98),Z3491⟩,⟨Z664,(R u125 Z1491 125),Z2374,Z3823⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3966,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z901 82),(R u34 Z1811 34),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z402,Z4057,Z402,Z402⟩,(R u87 Z1167 87),Z2021,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z581,Z4125,Z581,Z581⟩,Z1375,(R (R Z2219 u111 111) u123 123),Z3585⟩,⟨Z718,Z1538,(R u34 (R u18 Z2557 18) 34),Z3878⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3985,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u87 Z960 87),Z1875,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4074,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u87 Z1216 87),(R Z2062 u112 112),Z3222⟩,⟨⟨Z612,Z4143,Z612,Z612⟩,Z1412,Z2257,Z3639⟩,⟨(R Z772 u111 111),(R Z1632 u64 64),(R (R Z2645 u119 119) u123 123),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3916,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z777,(R Z1653 u95 95),Z2670⟩,⟨⟨Z288,Z3992,Z288,Z288⟩,(R u18 Z981 18),Z1893,(R Z2911 u128 128)⟩,⟨⟨(R Z483 u2 2),Z4079,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1224,(R Z2089 u57 57),Z3323⟩,⟨⟨Z617,(R Z4148 u57 57),Z617,Z617⟩,Z1423,(R Z2270 u112 112),Z3691⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3935,(R u1 Z104 1),(R u1 Z104 1)⟩,Z794,(R u98 Z1731 98),(R Z2725 u61 61)⟩,⟨⟨Z335,Z4013,Z335,Z335⟩,(R u87 Z1052 87),(R u98 Z1938 98),Z2998⟩,⟨⟨Z524,(R Z4097 u57 57),Z524,Z524⟩,Z1277,(R u34 Z2131 34),Z3445⟩,⟨⟨Z650,Z4164,Z650,Z650⟩,Z1442,Z2331,Z3760⟩⟩,⟨⟨⟨Z176,Z3953,Z176,Z176⟩,(R Z828 u112 112),Z1781,Z2782⟩,⟨⟨Z382,Z4046,Z382,Z382⟩,(R u82 Z1109 82),Z1991,Z3113⟩,⟨⟨Z554,Z4114,Z554,Z554⟩,(R u82 Z1328 82),(R (R Z2191 u47 47) u59 59),Z3524⟩,⟨Z670,Z1503,(R Z2381 u112 112),Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3971,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z909 82),(R u98 Z1829 98),(R u55 (R Z2829 u23 23) 55)⟩,⟨⟨(R u1 Z411 1),(R Z4062 u57 57),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2031,(R u125 Z3175 125)⟩,⟨⟨Z595,(R Z4130 u57 57),Z595,Z595⟩,(R (R Z1392 u95 95) u123 123),Z2228,Z3613⟩,⟨Z723,Z1545,(R u98 (R u82 Z2586 82) 98),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3921,(R u65 Z27 65),(R u65 Z27 65)⟩,Z781,(R (R Z1657 u95 95) u128 128),Z2681⟩,⟨⟨Z300,Z3997,Z300,Z300⟩,(R u82 Z999 82),Z1901,(R u125 Z2955 125)⟩,⟨⟨Z491,Z4083,Z491,Z491⟩,Z1234,Z2096,Z3328⟩,⟨⟨Z628,Z4152,Z628,Z628⟩,Z1427,Z2285,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3939,(R u65 Z118 65),(R u65 Z118 65)⟩,Z804,(R u98 Z1737 98),(R u125 Z2735 125)⟩,⟨⟨(R u87 Z342 87),Z4034,(R u87 Z342 87),(R u87 Z342 87)⟩,(R u87 Z1065 87),(R u98 Z1948 98),Z3007⟩,⟨⟨Z531,Z4101,Z531,Z531⟩,Z1287,(R u98 Z2145 98),Z3460⟩,⟨Z654,Z1453,Z2337,Z3794⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3957,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 (R u65 Z859 65) 82),Z1792,Z2795⟩,⟨⟨Z389,Z4050,Z389,Z389⟩,(R u82 Z1119 82),(R (R Z2009 u111 111) u119 119),(R Z3121 u123 123)⟩,⟨⟨Z558,Z4118,Z558,Z558⟩,Z1337,(R (R Z2196 u47 47) u59 59),Z3560⟩,⟨Z695,Z1513,(R (R Z2459 u47 47) u64 64),Z3863⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3976,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1839 98),(R u55 Z2865 55)⟩,⟨⟨(R u1 Z421 1),Z4066,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1202,Z2043,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z599,(R Z4135 u112 112),Z599,Z599⟩,Z1399,Z2235,Z3617⟩,⟨(R (R Z748 u31 31) u47 47),Z1551,Z2623,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3926,(R u65 Z31 65),(R u65 Z31 65)⟩,Z785,(R u34 (R u1 Z1668 1) 34),Z2696⟩,⟨⟨Z309,Z4003,Z309,Z309⟩,(R u82 Z1009 82),(R u34 Z1911 34),Z2965⟩,⟨⟨Z501,Z4089,Z501,Z501⟩,(R Z1260 u57 57),Z2106,Z3341⟩,⟨⟨Z633,Z4156,Z633,Z633⟩,Z1432,(R (R Z2300 u47 47) u61 61),Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3945,(R u65 Z128 65),(R u65 Z128 65)⟩,Z809,(R u98 (R Z1745 u66 66) 98),(R u125 Z2746 125)⟩,⟨⟨(R u87 Z346 87),Z4038,(R u87 Z346 87),(R u87 Z346 87)⟩,(R u18 Z1082 18),Z1958,Z3017⟩,⟨⟨Z543,(R Z4105 u112 112),Z543,Z543⟩,(R u18 Z1302 18),(R u98 Z2154 98),Z3467⟩,⟨Z659,(R (R Z1473 u31 31) u61 61),Z2345,Z3816⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3962,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z891 18),(R u34 Z1800 34),Z2804⟩,⟨⟨Z399,Z4054,Z399,Z399⟩,(R u87 Z1156 87),Z2016,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z564,Z4122,Z564,Z564⟩,(R (R Z1366 u31 31) u59 59),Z2211,Z3575⟩,⟨Z706,Z1528,Z2537,Z3873⟩⟩,⟨⟨⟨Z244,Z3980,Z244,Z244⟩,(R u87 Z950 87),Z1852,Z2898⟩,⟨⟨(R u65 Z443 65),(R Z4070 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u87 Z1213 87),Z2056,(R u125 Z3210 125)⟩,⟨⟨Z606,(R Z4139 u112 112),Z606,Z606⟩,Z1406,Z2242,Z3632⟩,⟨Z752,(R (R Z1629 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3930,(R u1 Z91 1),(R u1 Z91 1)⟩,Z790,(R u98 (R u65 Z1695 65) 98),(R u55 Z2703 55)⟩,⟨⟨Z331,Z4009,Z331,Z331⟩,Z1032,(R u34 Z1924 34),(R Z2990 u57 57)⟩,⟨⟨Z518,Z4093,Z518,Z518⟩,Z1267,Z2117,Z3417⟩,⟨⟨Z645,Z4160,Z645,Z645⟩,Z1438,(R u125 Z2322 125),Z3741⟩⟩,⟨⟨⟨Z146,Z3949,Z146,Z146⟩,Z817,Z1777,Z2761⟩,⟨⟨Z372,Z4042,Z372,Z372⟩,(R u18 Z1094 18),(R u55 Z1974 55),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z547,Z4110,Z547,Z547⟩,(R u82 Z1319 82),(R u98 Z2161 98),Z3493⟩,⟨Z665,(R Z1494 u95 95),Z2375,Z3825⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3967,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z902 82),(R u34 Z1812 34),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z403,Z4058,Z403,Z403⟩,(R (R u87 Z1176 87) u95 95),Z2025,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z588,Z4126,Z588,Z588⟩,Z1381,(R (R Z2221 u111 111) u123 123),Z3589⟩,⟨Z719,Z1539,(R u34 (R u18 Z2560 18) 34),Z3879⟩⟩,⟨⟨⟨Z275,Z3986,Z275,Z275⟩,(R u87 Z961 87),Z1880,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4075,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u87 Z1217 87),(R Z2063 u112 112),(R Z3229 u128 128)⟩,⟨⟨Z613,Z4144,Z613,Z613⟩,Z1413,Z2258,Z3641⟩,⟨(R (R Z773 u95 95) u111 111),Z1643,(R (R Z2646 u119 119) u123 123),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3917,(R u65 Z24 65),(R u65 Z24 65)⟩,Z778,(R (R Z1654 u95 95) u128 128),Z2678⟩,⟨⟨Z293,Z3994,Z293,Z293⟩,(R u18 Z983 18),Z1894,(R u125 Z2944 125)⟩,⟨⟨(R Z484 u2 2),Z4080,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1225,Z2091,Z3324⟩,⟨⟨Z618,Z4149,Z618,Z618⟩,Z1424,(R Z2271 u112 112),Z3697⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3936,(R u65 Z115 65),(R u65 Z115 65)⟩,Z795,(R u98 Z1732 98),(R u125 Z2731 125)⟩,⟨⟨(R u87 Z336 87),Z4014,(R u87 Z336 87),(R u87 Z336 87)⟩,(R u87 Z1053 87),(R u98 Z1942 98),Z3001⟩,⟨⟨Z525,(R Z4098 u57 57),Z525,Z525⟩,Z1282,(R u34 Z2132 34),Z3452⟩,⟨⟨Z651,(R Z4165 u57 57),Z651,Z651⟩,Z1444,Z2332,Z3762⟩⟩,⟨⟨⟨Z184,Z3954,Z184,Z184⟩,(R Z829 u112 112),Z1789,Z2783⟩,⟨⟨Z385,(R Z4047 u57 57),Z385,Z385⟩,(R u82 Z1113 82),(R (R Z2005 u111 111) u119 119),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z555,(R Z4115 u112 112),Z555,Z555⟩,(R u82 Z1329 82),(R Z2192 u47 47),Z3525⟩,⟨Z671,Z1504,Z2446,Z3858⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3972 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z910 82),(R u98 Z1836 98),Z2859⟩,⟨⟨(R u1 Z414 1),Z4063,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1182,Z2034,Z3177⟩,⟨⟨Z596,Z4131,Z596,Z596⟩,(R (R Z1393 u95 95) u123 123),Z2229,Z3614⟩,⟨Z724,Z1546,(R u98 (R u82 Z2587 82) 98),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3923,(R u65 Z28 65),(R u65 Z28 65)⟩,Z782,Z1659,Z2682⟩,⟨⟨Z302,Z3998,Z302,Z302⟩,(R u82 Z1000 82),Z1903,(R u125 Z2956 125)⟩,⟨⟨Z492,Z4084,Z492,Z492⟩,Z1235,Z2100,Z3333⟩,⟨⟨Z630,Z4153,Z630,Z630⟩,Z1428,(R (R Z2297 u47 47) u61 61),Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3940,(R u65 Z125 65),(R u65 Z125 65)⟩,Z805,(R u98 Z1739 98),Z2736⟩,⟨⟨(R u87 Z343 87),Z4035,(R u87 Z343 87),(R u87 Z343 87)⟩,Z1074,(R u98 Z1949 98),Z3010⟩,⟨⟨Z539,Z4102,Z539,Z539⟩,Z1288,(R u98 Z2148 98),Z3462⟩,⟨Z656,(R (R Z1469 u31 31) u61 61),Z2339,Z3799⟩⟩,⟨⟨⟨Z194,(R Z3958 u57 57),Z194,Z194⟩,(R u82 (R u65 Z862 65) 82),Z1794,Z2800⟩,⟨⟨Z391,Z4051,Z391,Z391⟩,(R u82 Z1120 82),(R (R Z2010 u111 111) u119 119),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z559,Z4119,Z559,Z559⟩,Z1341,Z2198,Z3561⟩,⟨Z702,Z1515,(R (R Z2460 u47 47) u64 64),Z3864⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3977,(R u65 Z237 65),(R u65 Z237 65)⟩,Z917,(R u98 Z1840 98),(R u55 Z2866 55)⟩,⟨⟨(R u1 Z423 1),Z4067,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u87 Z1210 87),Z2044,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z600,(R Z4136 u112 112),Z600,Z600⟩,Z1400,Z2236,Z3618⟩,⟨(R (R Z749 u31 31) u47 47),Z1606,Z2624,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,Z786,(R u98 (R u65 Z1689 65) 98),Z2697⟩,⟨⟨Z328,Z4004,Z328,Z328⟩,(R u82 Z1011 82),(R u34 Z1916 34),Z2977⟩,⟨⟨(R Z509 u66 66),Z4090,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1262,Z2109,Z3380⟩,⟨⟨Z634,Z4157,Z634,Z634⟩,Z1433,(R (R Z2302 u47 47) u61 61),Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3946,(R u65 Z129 65),(R u65 Z129 65)⟩,Z811,Z1746,(R Z2749 u119 119)⟩,⟨⟨Z348,Z4039,Z348,Z348⟩,(R u18 Z1083 18),(R u55 Z1961 55),Z3071⟩,⟨⟨Z544,Z4107,Z544,Z544⟩,(R u18 Z1303 18),(R u98 Z2157 98),Z3488⟩,⟨Z660,(R u125 Z1480 125),Z2362,Z3817⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3964,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z894 18),(R u34 Z1802 34),Z2805⟩,⟨⟨Z400,Z4055,Z400,Z400⟩,(R u87 Z1158 87),Z2019,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z565,Z4123,Z565,Z565⟩,Z1369,(R (R Z2217 u111 111) u123 123),Z3578⟩,⟨Z707,Z1529,Z2538,Z3874⟩⟩,⟨⟨⟨Z249,Z3983,Z249,Z249⟩,Z951,Z1860,Z2901⟩,⟨⟨(R u65 Z446 65),Z4072,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u87 Z1214 87),(R Z2059 u112 112),(R u125 Z3211 125)⟩,⟨⟨Z607,(R Z4140 u112 112),Z607,Z607⟩,Z1407,Z2252,Z3633⟩,⟨Z755,(R (R Z1630 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3931 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z791,(R u34 Z1714 34),(R u55 Z2704 55)⟩,⟨⟨(R u87 Z332 87),Z4010,(R u87 Z332 87),(R u87 Z332 87)⟩,Z1043,(R u98 Z1932 98),Z2992⟩,⟨⟨Z519,Z4094,Z519,Z519⟩,Z1271,(R u34 Z2119 34),Z3432⟩,⟨⟨Z646,Z4161,Z646,Z646⟩,Z1439,(R Z2324 u111 111),Z3756⟩⟩,⟨⟨⟨Z159,Z3950,Z159,Z159⟩,Z820,Z1778,Z2762⟩,⟨⟨Z377,Z4043,Z377,Z377⟩,(R u82 Z1103 82),(R u55 Z1977 55),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z548,(R Z4111 u57 57),Z548,Z548⟩,(R u82 Z1322 82),(R u98 Z2163 98),Z3495⟩,⟨Z667,Z1500,(R Z2376 u112 112),Z3830⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3968,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z903 82),(R u98 Z1826 98),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z404,Z4059,Z404,Z404⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2026,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z590,Z4127,Z590,Z590⟩,(R Z1388 u95 95),(R (R Z2222 u111 111) u123 123),Z3591⟩,⟨Z720,Z1540,(R u34 (R u18 Z2561 18) 34),Z3881⟩⟩,⟨⟨⟨Z281,Z3988,Z281,Z281⟩,(R u87 Z962 87),Z1881,(R Z2908 u119 119)⟩,⟨⟨(R u65 Z452 65),(R Z4076 u57 57),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u87 Z1218 87),Z2064,Z3317⟩,⟨⟨Z614,Z4145,Z614,Z614⟩,Z1414,Z2259,Z3642⟩,⟨(R (R Z774 u95 95) u111 111),Z1644,Z2647,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,Z779,(R (R Z1655 u95 95) u128 128),Z2679⟩,⟨⟨(R Z296 u66 66),Z3995,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z997 82),Z1898,(R u125 Z2945 125)⟩,⟨⟨Z486,Z4081,Z486,Z486⟩,Z1226,Z2093,Z3325⟩,⟨⟨Z621,Z4150,Z621,Z621⟩,Z1425,(R Z2275 u112 112),Z3703⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3937 u57 57),(R u65 Z116 65),(R u65 Z116 65)⟩,Z796,(R u98 Z1735 98),Z2733⟩,⟨⟨(R u87 Z340 87),Z4015,(R u87 Z340 87),(R u87 Z340 87)⟩,(R u87 Z1063 87),(R u98 Z1943 98),Z3003⟩,⟨⟨Z529,Z4099,Z529,Z529⟩,Z1285,(R u34 Z2135 34),Z3456⟩,⟨⟨Z652,(R Z4166 u57 57),Z652,Z652⟩,Z1446,Z2333,Z3763⟩⟩,⟨⟨⟨Z185,Z3955,Z185,Z185⟩,(R u18 (R u1 Z836 1) 18),Z1790,Z2793⟩,⟨⟨Z387,Z4048,Z387,Z387⟩,(R u82 Z1114 82),(R Z2006 u111 111),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z556,Z4116,Z556,Z556⟩,(R u82 Z1331 82),(R (R Z2193 u47 47) u59 59),Z3553⟩,⟨Z678,Z1507,(R (R Z2456 u47 47) u64 64),Z3860⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3974,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z912 82),(R u98 Z1837 98),(R u55 Z2862 55)⟩,⟨⟨(R u1 Z415 1),Z4064,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1196,Z2040,Z3196⟩,⟨⟨Z597,Z4132,Z597,Z597⟩,Z1394,Z2230,Z3615⟩,⟨Z735,Z1547,Z2594,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3924,(R u65 Z29 65),(R u65 Z29 65)⟩,Z783,(R u34 (R u1 Z1663 1) 34),Z2690⟩,⟨⟨Z305,(R Z3999 u112 112),Z305,Z305⟩,(R u82 Z1007 82),Z1905,(R u125 Z2957 125)⟩,⟨⟨Z497,(R Z4085 u112 112),Z497,Z497⟩,Z1236,Z2102,Z3337⟩,⟨⟨Z631,Z4154,Z631,Z631⟩,Z1429,(R Z2298 u47 47),Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3942,(R u65 Z126 65),(R u65 Z126 65)⟩,Z806,(R u98 Z1740 98),(R u125 Z2743 125)⟩,⟨⟨Z344,Z4036,Z344,Z344⟩,Z1076,(R u98 Z1950 98),Z3012⟩,⟨⟨Z541,Z4103,Z541,Z541⟩,(R u18 Z1290 18),(R u98 Z2151 98),Z3463⟩,⟨Z657,(R (R Z1470 u31 31) u61 61),Z2341,Z3801⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3959,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 (R u65 Z864 65) 82),Z1795,Z2801⟩,⟨⟨Z395,Z4052,Z395,Z395⟩,(R u82 Z1121 82),Z2011,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z560,Z4120,Z560,Z560⟩,Z1344,Z2200,Z3572⟩,⟨Z703,Z1516,Z2488,Z3866⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3978 u57 57),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u87 Z948 87),(R u98 Z1841 98),(R u55 Z2869 55)⟩,⟨⟨(R u1 Z424 1),Z4068,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u87 Z1211 87),Z2047,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z601,(R Z4137 u112 112),Z601,Z601⟩,Z1401,Z2240,Z3619⟩,⟨(R (R Z750 u31 31) u47 47),Z1617,Z2630,Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3928,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z787,(R u98 (R u65 Z1692 65) 98),Z2699⟩,⟨⟨(R u87 Z329 87),Z4006,(R u87 Z329 87),(R u87 Z329 87)⟩,(R u82 Z1012 82),(R u34 Z1917 34),Z2978⟩,⟨⟨Z512,Z4091,Z512,Z512⟩,Z1264,Z2112,Z3395⟩,⟨⟨Z638,Z4158,Z638,Z638⟩,Z1436,(R u125 Z2319 125),Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3947,(R u65 Z130 65),(R u65 Z130 65)⟩,Z814,Z1763,Z2753⟩,⟨⟨Z353,Z4040,Z353,Z353⟩,(R u18 Z1088 18),(R u55 Z1964 55),Z3087⟩,⟨⟨Z545,Z4108,Z545,Z545⟩,(R u18 Z1306 18),(R u98 Z2158 98),Z3489⟩,⟨Z663,(R u125 Z1482 125),Z2364,Z3818⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3965,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z401,(R Z4056 u112 112),Z401,Z401⟩,(R u87 Z1161 87),Z2020,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z575,(R Z4124 u112 112),Z575,Z575⟩,Z1370,(R Z2218 u111 111),Z3579⟩,⟨Z714,Z1530,Z2539,Z3875⟩⟩,⟨⟨⟨Z262,Z3984,Z262,Z262⟩,Z952,Z1866,Z2904⟩,⟨⟨(R u65 Z447 65),Z4073,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u87 Z1215 87),(R Z2061 u112 112),(R u125 Z3212 125)⟩,⟨⟨Z610,Z4142,Z610,Z610⟩,Z1411,Z2253,Z3635⟩,⟨(R Z771 u95 95),(R (R Z1631 u31 31) u64 64),(R Z2643 u119 119),(R Z3909 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3933,(R u1 Z101 1),(R u1 Z101 1)⟩,Z792,(R u34 (R Z1729 u2 2) 34),Z2710⟩,⟨⟨Z333,(R Z4011 u57 57),Z333,Z333⟩,(R Z1046 u23 23),(R u98 Z1936 98),Z2994⟩,⟨⟨Z520,Z4095,Z520,Z520⟩,Z1273,(R u34 Z2122 34),Z3437⟩,⟨⟨Z647,(R Z4162 u57 57),Z647,Z647⟩,Z1440,Z2329,Z3758⟩⟩,⟨⟨⟨Z172,Z3951,Z172,Z172⟩,(R Z825 u112 112),Z1779,Z2776⟩,⟨⟨Z378,Z4044,Z378,Z378⟩,(R u82 Z1107 82),Z1985,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z550,Z4112,Z550,Z550⟩,(R u82 Z1323 82),Z2166,Z3496⟩,⟨Z668,Z1501,(R Z2378 u112 112),Z3848⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3969,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z906 82),(R u98 Z1827 98),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z405,Z4060,Z405,Z405⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),Z2028,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z593,Z4128,Z593,Z593⟩,(R (R Z1389 u95 95) u123 123),Z2223,Z3595⟩,⟨Z721,Z1541,(R u98 (R u82 Z2577 82) 98),Z3895⟩⟩,⟨⟨⟨Z282,Z3989,Z282,Z282⟩,Z963,Z1882,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z455,Z4077,Z455,Z455⟩,Z1222,Z2065,Z3318⟩,⟨⟨Z615,Z4146,Z615,Z615⟩,Z1418,Z2265,Z3661⟩,⟨(R (R Z775 u95 95) u111 111),Z1646,Z2655,Z3914⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
