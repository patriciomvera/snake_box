import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2573315 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12684992683) (lf 6510338079) (lf 14362001443)) (node (lf 10671480971) (lf 1515689) (lf 1117027413064843444) (lf 16242131034)) (node (lf 14563844233) (lf 7047094345) (lf 3408175) (lf 14563844233)) (node (lf 87971601793166) (lf 16443416787) (lf 3424633) (lf 87971601793166))) (node (node (lf 13355786375) (lf 7583703081) (lf 860261) (lf 16644333688)) (node (lf 7674566190327676371080) (lf 68723570860085) (lf 8255266875) (lf 1876080)) (node (lf 50029859659787) (lf 14698504331) (lf 3522875) (lf 50029859659787)) (node (lf 1319057) (lf 118761685926086) (lf 86871082516496) (lf 1319057))) (node (node (lf 1812062219) (lf 1482805) (lf 136355080077512) (lf 119859250413626)) (node (lf 14161207443) (lf 103366442483872) (lf 8658034801) (lf 1982576)) (node (lf 120409073868947) (lf 1663175) (lf 3490135) (lf 120409073868947)) (node (lf 1482925) (lf 16711885001) (lf 9664692240) (lf 1482925))) (node (node (lf 112711552966797) (lf 12685058197) (lf 13577380161131920359472) (lf 119861129461846)) (node (lf 10671546503) (lf 1876173) (lf 3326217) (lf 10671546503)) (node (lf 121508719730829) (lf 120410953392339) (lf 3342691) (lf 121508719730829)) (node (lf 15637815465) (lf 53332555817045) (lf 10603642910) (lf 15637815465)))) (node (node (node (lf 1204363) (lf 12684992653) (lf 53332555800609) (lf 786467)) (node (lf 44532435656719) (lf 1531963) (lf 13872528070710125199448) (lf 1876064)) (node (lf 972865490509791368) (lf 15638012103) (lf 3522863) (lf 972865490509791368)) (node (lf 18144022470673) (lf 16443482325) (lf 3219847) (lf 18144022470673))) (node (node (lf 13355901063) (lf 97318323159184) (lf 1908965) (lf 548918)) (node (lf 7674638256168252833928) (lf 12685107373) (lf 114852675792889672658419772) (lf 16644874360)) (node (lf 102815008792731) (lf 7315529805) (lf 3195205) (lf 102815008792731)) (node (lf 811043) (lf 118211594469526) (lf 102264245534736) (lf 811043))) (node (node (lf 11476770955) (lf 4094107701) (lf 13355992207901063921738) (lf 12483084346)) (node (lf 1220629) (lf 12349472928) (lf 3187075) (lf 1982588)) (node (lf 8043618172539944263826) (lf 1712209) (lf 3391835) (lf 8043618172539944263826)) (node (lf 3691323431) (lf 104576584825608357357961242) (lf 102265050841116) (lf 3691323431))) (node (node (lf 1140973579) (lf 30239992635415) (lf 134156727763122) (lf 14362132566)) (node (lf 118208171532423) (lf 56630687883271) (lf 3359007) (lf 118208171532423)) (node (lf 8117414157133615939724) (lf 133605361377491) (lf 3457387) (lf 8117414157133615939724)) (node (lf 1400875) (lf 68725718605853) (lf 10603986974) (lf 1400875)))) (node (node (node (lf 1105927) (lf 1360121175547920422) (lf 106390194929471084095537184) (lf 835619)) (node (lf 82209907429036952849072136) (lf 94905178124558541550600218) (lf 136905574121656) (lf 1982560)) (node (lf 972878685320413320) (lf 15638143177) (lf 3408183) (lf 972878685320413320)) (node (lf 10805829789) (lf 12617996333166656897094) (lf 3359103) (lf 10805829789))) (node (node (lf 11342520455) (lf 11289668610479358230546) (lf 1612345848116297798) (lf 1876022)) (node (lf 3422773267) (lf 12684992669) (lf 1056863) (lf 917606)) (node (lf 102814874558603) (lf 13758980237) (lf 3162439) (lf 102814874558603)) (node (lf 1859747) (lf 66526963769431) (lf 9664462864) (lf 1859747))) (node (node (lf 13624270987) (lf 93091568025198314593337364) (lf 68727060930667) (lf 136351925076026)) (node (lf 954862087519248530) (lf 811075) (lf 3293443) (lf 954862087519248530)) (node (lf 85837127663781805736280084) (lf 53331750363153) (lf 3408225) (lf 85837127663781805736280084)) (node (lf 11208507526) (lf 121510733373595) (lf 15369207836) (lf 11208507526))) (node (node (lf 2080497675) (lf 11437260579116744491030) (lf 68727597867093) (lf 136353804124246)) (node (lf 12416376981) (lf 13490512007) (lf 3490079) (lf 12416376981)) (node (lf 17044242358287) (lf 981902380739747986) (lf 3375473) (lf 17044242358287)) (node (lf 102815948431499) (lf 53332555702301) (lf 10604068894) (lf 102815948431499)))) (node (node (node (lf 4764852231) (lf 1450033) (lf 13060772240729089523746) (lf 917539)) (node (lf 97316510998665) (lf 103366643826842) (lf 8389615723) (lf 1876070)) (node (lf 50029859676187) (lf 1663051) (lf 3309881) (lf 50029859676187)) (node (lf 10805829777) (lf 119311441748167) (lf 3473791) (lf 10805829777))) (node (node (lf 110512261177481) (lf 133603213598867) (lf 66528037642343) (lf 1982518)) (node (lf 10403094675) (lf 4228341791) (lf 1720445434587758654) (lf 917610)) (node (lf 120407194820755) (lf 14832738445) (lf 3162451) (lf 120407194820755)) (node (lf 1482915) (lf 14564384981) (lf 9664544784) (lf 1482915))) (node (node (lf 86321394720907) (lf 16443154611) (lf 62129454063665) (lf 868419)) (node (lf 30238650327047) (lf 1679561) (lf 3482023) (lf 30238650327047)) (node (lf 103914654638221) (lf 114912656949392) (lf 3514795) (lf 103914654638221)) (node (lf 7046832169) (lf 120960977617050) (lf 16241623068) (lf 7046832169))) (node (node (lf 9731956875) (lf 1405189058262892584) (lf 136905641320661) (lf 15369715802)) (node (lf 12416376969) (lf 1646665) (lf 3260709) (lf 12416376969)) (node (lf 86441664369572064459407374) (lf 6241853525) (lf 3539313) (lf 86441664369572064459407374)) (node (lf 4094042157) (lf 121510666338508) (lf 10604216350) (lf 4094042157))))) (node (node (node (node (lf 1138823) (lf 11611234445) (lf 6376087639) (lf 14362632278)) (node (lf 10671480967) (lf 16711622825) (lf 2039929) (lf 136354072559706)) (node (lf 14564139157) (lf 7047028745) (lf 3440943) (lf 14564139157)) (node (lf 87971601760398) (lf 14295916693) (lf 3449251) (lf 87971601760398))) (node (node (lf 10134610055) (lf 7583703057) (lf 893029) (lf 1015843)) (node (lf 7674638247921714299016) (lf 68723570860077) (lf 8255135803) (lf 1982565)) (node (lf 50031738740763) (lf 119860459298954) (lf 3350935) (lf 50031738740763)) (node (lf 319523) (lf 972895731106496662) (lf 9663963152) (lf 319523))) (node (node (lf 5033287691) (lf 3825639475) (lf 136355080077480) (lf 12483035194)) (node (lf 12013756563) (lf 12617973936) (lf 8658034785) (lf 16643981424)) (node (lf 120409073868939) (lf 1663119) (lf 3539287) (lf 120409073868939)) (node (lf 1876141) (lf 1117012018962530504) (lf 86871887822876) (lf 1876141))) (node (node (lf 918828891648401546) (lf 16443220149) (lf 134706483585203) (lf 14362083414)) (node (lf 14429708439) (lf 1876181) (lf 3211535) (lf 14429708439)) (node (lf 6936696433977169445004) (lf 133605092925651) (lf 3424615) (lf 6936696433977169445004)) (node (lf 15637881001) (lf 53332555817037) (lf 102265185058846) (lf 15637881001)))) (node (node (node (lf 1335435) (lf 8707709976289488486540) (lf 53332555735073) (lf 1335392)) (node (lf 44533509398543) (lf 33539064487963) (lf 13872528070710125068344) (lf 835680)) (node (lf 972878685320429716) (lf 13490512009) (lf 3277107) (lf 972878685320429716)) (node (lf 53328528793629) (lf 14832803989) (lf 3375485) (lf 53328528793629))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 2007269) (lf 14362001462)) (node (lf 1204243) (lf 12685107357) (lf 114852675792889672658288700) (lf 1015909)) (node (lf 120407194837147) (lf 7315628109) (lf 3260741) (lf 120407194837147)) (node (lf 1368227) (lf 1777753) (lf 9664225296) (lf 1368227))) (node (node (lf 13624254603) (lf 3825639445) (lf 13355992207901063921706) (lf 12483117114)) (node (lf 10537312403) (lf 581699) (lf 3195139) (lf 16644014200)) (node (lf 8043618172539944263818) (lf 62128917192781) (lf 3490139) (lf 8043618172539944263818)) (node (lf 3691307015) (lf 104576584825608357357895706) (lf 117658213859356) (lf 3691307015))) (node (node (lf 17043571204103) (lf 11437260579666835947558) (lf 1099011914909499570) (lf 14362165334)) (node (lf 963857191810515078) (lf 12027664485213765386246) (lf 3408159) (lf 963857191810515078)) (node (lf 8117414157133615890572) (lf 120410953375891) (lf 3244397) (lf 8117414157133615890572)) (node (lf 3959791659) (lf 68725987057749) (lf 10604027934) (lf 3959791659)))) (node (node (node (lf 1543577607) (lf 1360121175547920398) (lf 106390194929471084095471648) (lf 1335398)) (node (lf 79724190736521) (lf 94905178124557991190806554) (lf 136905573990584) (lf 16643981408)) (node (lf 1269787) (lf 14564270217) (lf 3424567) (lf 1269787)) (node (lf 10805829789) (lf 12617996333166656897046) (lf 3383707) (lf 10805829789))) (node (node (lf 13490004103) (lf 102816485367955) (lf 1612345848116297766) (lf 835638)) (node (lf 5570256915) (lf 851282596235411612) (lf 1007711) (lf 1982566)) (node (lf 120407060603019) (lf 14832771277) (lf 3211591) (lf 120407060603019)) (node (lf 10773348927599370633250) (lf 66526963769429) (lf 9664503824) (lf 10773348927599370633250))) (node (node (lf 11476885643) (lf 12416622771) (lf 68727060930637) (lf 12483264570)) (node (lf 1237015) (lf 696393) (lf 3326211) (lf 1237015)) (node (lf 86322065875085) (lf 62128917192721) (lf 3440993) (lf 86322065875085)) (node (lf 1384489) (lf 120410684874907) (lf 10469818396) (lf 1384489))) (node (node (lf 2080497671) (lf 1515577) (lf 68727597867061) (lf 14362312790)) (node (lf 14563860629) (lf 118210990497927) (lf 3522847) (lf 14563860629)) (node (lf 86441664369572614550798358) (lf 5973385299) (lf 3457393) (lf 86441664369572614550798358)) (node (lf 94569476931722) (lf 68725987057693) (lf 10604118046) (lf 94569476931722)))) (node (node (node (lf 4765048839) (lf 3288702993) (lf 15302680738) (lf 1335408)) (node (lf 114910844559501) (lf 103366643761306) (lf 8389615707) (lf 868453)) (node (lf 50031738724379) (lf 12175328511995280900106) (lf 3326265) (lf 50031738724379)) (node (lf 10805813393) (lf 119311441748119) (lf 3506559) (lf 10805813393))) (node (node (lf 13490266249) (lf 837768498751226002) (lf 62129454243913) (lf 16643981366)) (node (lf 12013707411) (lf 516151) (lf 8658067577) (lf 1982570)) (node (lf 102815008776331) (lf 14027415751) (lf 3277139) (lf 102815008776331)) (node (lf 1417385) (lf 14564384969) (lf 9664593936) (lf 1417385))) (node (node (lf 112710479093899) (lf 12685090997) (lf 13577380161132188991568) (lf 917571)) (node (lf 47832447049751) (lf 1745097) (lf 3514795) (lf 47832447049751)) (node (lf 103914386137229) (lf 1728595) (lf 3539297) (lf 103914386137229)) (node (lf 7046766601) (lf 120960977551514) (lf 10469998620) (lf 7046766601))) (node (node (lf 87420906365063) (lf 1515701) (lf 136905641320629) (lf 14630568026)) (node (lf 14563860617) (lf 5436416071) (lf 3309861) (lf 14563860617)) (node (lf 87421577519247) (lf 7852466261) (lf 3309941) (lf 87421577519247)) (node (lf 7315365933) (lf 121510263619740) (lf 1335350) (lf 7315365933))))) (node (node (node (node (lf 1204359) (lf 12685025453) (lf 6376087583) (lf 14630469667)) (node (lf 711647915559436422) (lf 2039993) (lf 66528306077753) (lf 14630748250)) (node (lf 14564139145) (lf 14027399367) (lf 3457327) (lf 14564139145)) (node (lf 87421510402190) (lf 14832836821) (lf 3539321) (lf 87421510402190))) (node (node (lf 11208351879) (lf 11879686289) (lf 958565) (lf 1335420)) (node (lf 7674638256168252850316) (lf 68723570860061) (lf 68727329366109) (lf 1982693)) (node (lf 87421711769747) (lf 1679437) (lf 3547567) (lf 87421711769747)) (node (lf 352291) (lf 118761685926038) (lf 10939924496) (lf 352291))) (node (node (lf 9597722763) (lf 4094074931) (lf 128108407095464) (lf 12483076154)) (node (lf 14161240211) (lf 12617973920) (lf 8657969249) (lf 1015920)) (node (lf 6862900449933387776138) (lf 1630351) (lf 3211609) (lf 6862900449933387776138)) (node (lf 1876149) (lf 1794139) (lf 10940022812) (lf 1876149))) (node (node (lf 918828892453707914) (lf 9002857885867424759956) (lf 134156727894226) (lf 14362124374)) (node (lf 14429642887) (lf 125358554317000) (lf 3490065) (lf 14429642887)) (node (lf 8117288054694580748428) (lf 118211795902611) (lf 3457383) (lf 8117288054694580748428)) (node (lf 15637749897) (lf 68725987057755) (lf 117658348077086) (lf 15637749897)))) (node (node (node (lf 1335443) (lf 3288686631) (lf 53332287299617) (lf 1876003)) (node (lf 44533509529617) (lf 94905178124558541550665770) (lf 13872528070709319761976) (lf 868448)) (node (lf 972878684649324680) (lf 14564335817) (lf 3309875) (lf 972878684649324680)) (node (lf 53328528793617) (lf 1761367) (lf 3391869) (lf 53328528793617))) (node (node (lf 1188989886728839174) (lf 32439284441139) (lf 57731273482279) (lf 14630469686)) (node (lf 1812127763) (lf 103916399665309) (lf 114852675792889672121417788) (lf 1876092)) (node (lf 102814874558611) (lf 14027432139) (lf 3293509) (lf 102814874558611)) (node (lf 1400995) (lf 53332287348821) (lf 117657408552976) (lf 1400995))) (node (node (lf 10403045515) (lf 7852204085) (lf 13355992207901063725098) (lf 12483166266)) (node (lf 12147990677) (lf 614467) (lf 3260675) (lf 12147990677)) (node (lf 8043618172539877081226) (lf 53331750395921) (lf 3318163) (lf 8043618172539877081226)) (node (lf 6912663591) (lf 121510733439179) (lf 119857237147676) (lf 6912663591))) (node (node (lf 1140973575) (lf 11437260579666835947542) (lf 133605831098546) (lf 14362214486)) (node (lf 10805764245) (lf 12027736542807803314182) (lf 3440927) (lf 10805764245)) (node (lf 1302559) (lf 133605092909203) (lf 3309933) (lf 1302559)) (node (lf 3959775243) (lf 53332555767837) (lf 15369224222) (lf 3959775243)))) (node (node (node (lf 1543626759) (lf 1360121175547887630) (lf 106390194929471083827036192) (lf 868387)) (node (lf 97316511015053) (lf 103916399648923) (lf 136904768684216) (lf 1015904)) (node (lf 17044376608787) (lf 15638012041) (lf 3473719) (lf 17044376608787)) (node (lf 10805829777) (lf 12617996333166656798742) (lf 3408255) (lf 10805829777))) (node (node (lf 11342585993) (lf 133603213615283) (lf 1612345848116068390) (lf 868406)) (node (lf 5570453523) (lf 4228341815) (lf 1007679) (lf 16643981414)) (node (lf 120409073885339) (lf 14027432077) (lf 3162443) (lf 120409073885339)) (node (lf 1384611) (lf 66526963769417) (lf 15369109520) (lf 1384611))) (node (node (lf 13624369291) (lf 12685058227) (lf 68727060930605) (lf 14362001475)) (node (lf 30238650327059) (lf 696397) (lf 3350935) (lf 30238650327059)) (node (lf 103914386186389) (lf 14027432081) (lf 3473761) (lf 103914386186389)) (node (lf 3825541159) (lf 120960977617098) (lf 10469851164) (lf 3825541159))) (node (node (lf 9961376916589078724614) (lf 66524279136309) (lf 13724918087123332661300) (lf 14630518874)) (node (lf 12416458903) (lf 14430036103) (lf 3178789) (lf 12416458903)) (node (lf 86441664369572614550798350) (lf 6241820755) (lf 3482023) (lf 86441664369572614550798350)) (node (lf 1417261) (lf 121510733455517) (lf 16241639454) (lf 1417261)))) (node (node (node (lf 9597689991) (lf 7583703085) (lf 1876069) (lf 1982499)) (node (lf 114910844690577) (lf 102816283967642) (lf 8389615675) (lf 1876074)) (node (lf 32437673615379) (lf 14698520779) (lf 3359035) (lf 32437673615379)) (node (lf 1319069) (lf 119311441649815) (lf 3539327) (lf 1319069))) (node (node (lf 900812294115631238) (lf 1089970077883973778) (lf 66528037642313) (lf 1015862)) (node (lf 10403111059) (lf 4228309023) (lf 8658067569) (lf 16643981418)) (node (lf 120407194820747) (lf 1712331) (lf 3359063) (lf 120407194820747)) (node (lf 1482921) (lf 16711885015) (lf 16241524752) (lf 1482921))) (node (node (lf 95118293082253) (lf 12416622741) (lf 13577380161132188991536) (lf 1982531)) (node (lf 10671546515) (lf 1876169) (lf 3547567) (lf 10671546515)) (node (lf 121506572181645) (lf 12470386349580669698066) (lf 3162467) (lf 121506572181645)) (node (lf 12416589993) (lf 120410617757850) (lf 10603487262) (lf 12416589993))) (node (node (lf 9731956871) (lf 16711622837) (lf 134706483601589) (lf 14630600794)) (node (lf 14564139159) (lf 7047028807) (lf 3326245) (lf 14564139159)) (node (lf 720663361889681550) (lf 14564368595) (lf 3252619) (lf 720663361889681550)) (node (lf 7315234829) (lf 6510338139) (lf 12482723875) (lf 7315234829))))) (node (node (node (node (lf 1335431) (lf 11879686285) (lf 6376054815) (lf 14631067738)) (node (lf 1187857) (lf 16711622825) (lf 66528305946681) (lf 827488)) (node (lf 828750302433935496) (lf 14564270279) (lf 3506479) (lf 828750302433935496)) (node (lf 1318945) (lf 16443449557) (lf 3187075) (lf 1318945))) (node (node (lf 13355835527) (lf 11879653521) (lf 1876195) (lf 12482723894)) (node (lf 7674638256168252850312) (lf 12685107381) (lf 114852675792889672658419804) (lf 16643981413)) (node (lf 87421711769739) (lf 6241787981) (lf 3178821) (lf 87421711769739)) (node (lf 417827) (lf 118761685827734) (lf 9664118800) (lf 417827))) (node (node (lf 10403029131) (lf 7852171315) (lf 67627280850987) (lf 15369453626)) (node (lf 14161436819) (lf 12617908384) (lf 3162371) (lf 16644980856)) (node (lf 8043492070650799079562) (lf 114362766901390) (lf 3359067) (lf 8043492070650799079562)) (node (lf 1026919682631073954) (lf 104576584825608357357961290) (lf 10469425180) (lf 1026919682631073954))) (node (node (lf 1171471) (lf 31339772796951) (lf 134156727894194) (lf 15369683030)) (node (lf 118208171532435) (lf 1630279) (lf 3391773) (lf 118208171532435)) (node (lf 8117414157133615939732) (lf 133605361361107) (lf 3391851) (lf 8117414157133615939732)) (node (lf 8560118009301034123400) (lf 53332555816989) (lf 119857371365406) (lf 8560118009301034123400)))) (node (node (node (lf 89070240874630) (lf 3288686607) (lf 106390194929471084095537232) (lf 1876131)) (node (lf 82209907429036952849072140) (lf 94905178124558541550665754) (lf 136905574121688) (lf 917600)) (node (lf 972878685320429704) (lf 15638077641) (lf 3424565) (lf 972878685320429704)) (node (lf 53328528777233) (lf 48934106587159) (lf 3416479) (lf 53328528777233))) (node (node (lf 9731907719) (lf 32439284424723) (lf 57731273252903) (lf 786486)) (node (lf 3422740499) (lf 12685058205) (lf 1056891) (lf 868454)) (node (lf 120407060603027) (lf 14832738507) (lf 3342661) (lf 120407060603027)) (node (lf 1466531) (lf 53332287348809) (lf 119856431841296) (lf 1466531))) (node (node (lf 11476787339) (lf 7852236853) (lf 13355992207350703931434) (lf 16241868858)) (node (lf 14295474325) (lf 680003) (lf 3285391) (lf 14295474325)) (node (lf 51129237069837) (lf 62128917192777) (lf 3375457) (lf 51129237069837)) (node (lf 11275657378) (lf 121510733439131) (lf 10469769244) (lf 11275657378))) (node (node (lf 2080514063) (lf 11437260579666835849238) (lf 2007157) (lf 16242098262)) (node (lf 10134659209) (lf 14430052551) (lf 3473695) (lf 10134659209)) (node (lf 18144022454287) (lf 133605361344659) (lf 3285391) (lf 18144022454287)) (node (lf 7181131819) (lf 68725987057741) (lf 10604036126) (lf 7181131819)))) (node (node (node (lf 2617368583) (lf 1360121175145234446) (lf 13060754226330580041762) (lf 1335402)) (node (lf 97316511015049) (lf 103366643826858) (lf 1121530463204868280) (lf 835685)) (node (lf 32437673631771) (lf 8560262142083443769480) (lf 3522871) (lf 32437673631771)) (node (lf 1319071) (lf 12617996332616565440534) (lf 3441023) (lf 1319071))) (node (node (lf 13490069641) (lf 133602810945683) (lf 1908841) (lf 917558)) (node (lf 10134659219) (lf 516155) (lf 778303) (lf 1015910)) (node (lf 102815008776339) (lf 15906611405) (lf 3342667) (lf 102815008776339)) (node (lf 1417379) (lf 12691900403601495457864) (lf 9664512016) (lf 1417379))) (node (node (lf 13624500363) (lf 12148170901) (lf 110016382146554406048989228) (lf 1876035)) (node (lf 47832446984211) (lf 11953940565911115726914) (lf 3449251) (lf 47832446984211)) (node (lf 103914386186381) (lf 14027399313) (lf 3490145) (lf 103914386186381)) (node (lf 3825606697) (lf 990912328639266970) (lf 10469900316) (lf 3825606697))) (node (node (lf 87420906365067) (lf 66524279136297) (lf 13724936101521842143284) (lf 14630559834)) (node (lf 14563942551) (lf 117661167575174) (lf 3227941) (lf 14563942551)) (node (lf 86441664369572614550765582) (lf 7852433491) (lf 3506545) (lf 86441664369572614550765582)) (node (lf 7315234859) (lf 121510733389981) (lf 136350046027806) (lf 7315234859)))) (node (node (node (lf 10134560903) (lf 3288670225) (lf 827491) (lf 1982627)) (node (lf 6493974569610265067656) (lf 1548349) (lf 8255266907) (lf 917605)) (node (lf 32437673615371) (lf 13758980235) (lf 3391803) (lf 32437673615371)) (node (lf 10805813393) (lf 118211661586583) (lf 85771570872336) (lf 10805813393))) (node (node (lf 1138699) (lf 1089973376418857106) (lf 66528037642281) (lf 117660227125306)) (node (lf 12013723795) (lf 516127) (lf 8658067553) (lf 1015914)) (node (lf 120409073901723) (lf 1712271) (lf 3424599) (lf 120409073901723)) (node (lf 1876137) (lf 16711885013) (lf 136349106503696) (lf 1876137))) (node (node (lf 112710479126669) (lf 16443187381) (lf 13577380161132188794928) (lf 1015875)) (node (lf 14429642899) (lf 1745101) (lf 3383707) (lf 14429642899)) (node (lf 121508719730837) (lf 12470404363979179180050) (lf 3309923) (lf 121508719730837)) (node (lf 11879653513) (lf 1810525) (lf 10940039198) (lf 11879653513))) (node (node (lf 10671497359) (lf 16711622837) (lf 1117027414004498644) (lf 14630649946)) (node (lf 12416360585) (lf 5973352521) (lf 3359023) (lf 12416360585)) (node (lf 87971601793174) (lf 14832804051) (lf 3375481) (lf 87971601793174)) (node (lf 11879686315) (lf 6510338135) (lf 12483584058) (lf 11879686315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb92366c2230b61 0x1bc10946cf861a 0x13a62c984e88da3 0x1602369c5830a05) (w 0xeec17245818b06 0x13fe2c984fe8dab 0x153a36bc4390911 0x164425c46d989d2)) (q (w 0x164c2c844df89be 0x1b7625c854f0db7 0x164c28e46df882a 0x1ac41a985b68a3b) (w 0x17cc1a985a08dc3 0x159626c85648dc7 0x15c236dc6db0afd 0xb922c8c5910b26))) (q (q (w 0x1b9e1aa86e586ae 0x1392374c4dd09e5 0x73410844e58ab2 0x1bb627f85708dd7) (w 0x1bbe33f83e70bad 0x16722cdc59b0971 0x13ce27984b909ba 0x1bc6282857509dd)) (q (w 0xe9a379c0e10305 0x128432046f581ca 0xffc33046f7893e 0x100c33a46f987fa) (w 0x179a201c6f90cc6 0x17a237cc3fd0802 0x1be637c8675080a 0x3a37dc1ef0425)))) (q (q (q (w 0x120237ec1af0472 0xa84254425f84be 0x117237fc4bb08e6 0xe9a380c221087e) (w 0x5d2182c305061a 0x94c11d47038de2 0x1c1e15586528e0b 0x60a384c27b038d)) (q (w 0x180c007470b81c6 0x1c3e2ac85568e1b 0x104a388c4d70a25 0x164c2a347138db2) (w 0x1c562c7851e8a8f 0x3a303c607001d 0x182c00747178c4a 0x17fe2ff800e8e33))) (q (q (w 0x13f416b84d50a5d 0x165e2cb84b88e37 0x1b52384c2810e11 0xda41d046d58772) (w 0x1c7e04086068e3b 0x1c62390c4d90a09 0x20400747238102 0x1c9639183ff0c06)) (q (w 0x5fc393c0dd01c6 0x9ba394c1970302 0x240a4472b84e6 0x183c00741498296) (w 0x8ac147414b85ca 0x14fe2c1853e8c1f 0x14f2396c39509da 0x1c44276453d8b26))))) (q (q (q (q (w 0x118426e85788b27 0x1cbe05e80ea8af3 0x1662398c5fb001d 0x141625c85050aea) (w 0x13742844733842a 0x18ac1d8863a8e6b 0x14f42a747378c5e 0x1cee2c7858c8e73)) (q (w 0x13c239ec2850221 0xef424944f189b6 0x136c2ab84128e7f 0x1d06040818089b7) (w 0x189438447438276 0x1c223a2c2a90d5a 0x189c31885fb0552 0x1c2609d800e8bf7))) (q (q (w 0x142a3a3c2bb0c4d 0x133e27c8231099e 0x13e63338603038d 0x71a285c52705ad) (w 0x13f2293c6ad0c4a 0x5fa26ac1b309aa 0x189609b84fd81ba 0x17a2301c6030e11)) (q (w 0xa5a333c40707fe 0x1c2615482c303fe 0x1d26213842b08cd 0x14e14c8053052d) (w 0x1d2e10a84ff0a9d 0x15223a6c13902fd 0x131434945498b1e 0x1b4c289474f8982)))) (q (q (q (w 0xe2c0af80d08da7 0x128c33e40d184c2 0xf520afc6f70c96 0x10e421a46f78642) (w 0x198c20085e48ea3 0x100434846678cce 0x100434447538bea 0x10042ef47558bda)) (q (w 0x10ac232460b8c16 0x1bc40bb4757884e 0xe923acc2bf042a 0x5da1b2c3b906ca) (w 0x130c36144f389e6 0x12423a7c74f0d1e 0x15ca248c4290856 0xfa433a44d989b2))) (q (q (w 0xd622b9c5cf0d2a 0xa421acc2db05be 0x5fa3adc2a503de 0x6440bf475d832e) (w 0xe8a3b0c0e30ebf 0x73433d476386c2 0x187c00747658c5a 0x1d9e2bf848c8c3f)) (q (w 0x131a369c6d3042d 0x6cc00084f50b0e 0x178c03f85a88ed3 0x1db60f782168ed7) (w 0x23b7c3130079 0x1c62263c4c9098e 0x163c28044c98272 0xdfc1fd45018a3e)))))) (q (q (q (q (q (w 0x73e0d581ce8a3f 0x14823b8c1cd042d 0x20c0c144dd89ba 0xd4c11184608a43) (w 0x1dc625b87708ee7 0xe8a305c60b001d 0x17c21d1c6d501be 0x15a23bac68d0802)) (q (w 0x163c2b345698aea 0x15d6113809e8acf 0x9aa376c6ed0425 0x135e11584d70a26) (w 0x20c39183fd0e3d 0x19041fe86428a27 0x19ea38fc139026e 0x14e23bbc68b07fa))) (q (q (w 0x161c29a45398b0e 0x1bce04186f28a6b 0xf723bcc4510959 0x114422f477b86d2) (w 0x158e2c185628efb 0xe943bfc38505c9 0xb923c0c333060a 0xea23c1c3870626)) (q (w 0xdfc172478585ea 0x1e26115829c8f0f 0x123c24981e30889 0x1e2e0f0849483c7) (w 0xb1a284c5790a11 0x8a412dc2c904b6 0xb122bcc1bd0382 0x1e36382823b04aa)))) (q (q (q (w 0x1da6116822f0ed1 0x3a3c7c2630901 0x1dc0c041b5836a 0x1c6e38d81b28f23) (w 0x105220dc4270835 0x15642bb479386a6 0x1bd636a86f48aef 0xf643cac38908c9)) (q (w 0x1bc2d3479786ce 0x91c26781b28f33 0x7f60fe871a899f 0xf623cdc6d90821) (w 0x5123cec3dd065e 0x122a14ac0c3052a 0x104236dc4b90db6 0x15242ca46dd8dba))) (q (q (w 0x1e8609f82988f3f 0x112624c84510891 0x1e8e09182b902e5 0x10523d2c19d0589) (w 0x45c0b947a78db2 0xf941e547a98572 0x148c29b47ab8936 0x14de000831b09a6)) (q (w 0x1eb603f81950305 0x116a2abc5770aad 0x60221dc43b069e 0x164c13645778256) (w 0x1e9e3d381728b27 0x36c396c72d02e5 0x89c16447af857a 0x1ece2ca84b88f63))))) (q (q (q (q (w 0x1b723dac3f30db9 0xaac3d247b787ca 0x16342c785948f73 0xb5a2c6c4a70972) (w 0xbc083452f8a5e 0x1eee2c584a88b2b 0x15023dbc49b0f6d 0x13742ce45418ab2)) (q (w 0x1efe25c82930f7b 0xe9228bc5250a2d 0x5ca292c3a10052 0x164425c47c181b6) (w 0x14b42a6857a8b23 0x103a3e1c2d708ee 0xb5a3e2c3950e72 0x964240452d8a5a))) (q (q (w 0x124a3e3c46508da 0x15642a547c9877e 0x15660a183dc8a97 0x9b23dec7bd0971) (w 0x1ef4147426d81b6 0x12e43cf83c88f7b 0x1f2e15582988f3f 0x106a3e6c0bf02fd)) (q (w 0x6ac0e8441b8362 0x746215847e8357 0x7ca11ec1af0479 0x6bc11f41f3835a) (w 0x8ee0d7823a847f 0x120212fc42b04bd 0x10a4221447f8856 0x110621484408887)))) (q (q (q (w 0x1c12222c4290889 0x144c37c4481835e 0x1c1621587828a27 0x1b5a3c1c3890f1d) (w 0x109423b46d78982 0x1bfe24e86fe88ef 0x11d218dc2cd0635 0x69c1184475884a)) (q (w 0x115e21184568463 0xd721afc2cf06bd 0xb2c176435d859e 0xbae16582ea85db) (w 0x106220bc1a9082d 0x1c9433344198352 0xd9606f83648e4b 0x1eaa3c7c4050f45))) (q (q (w 0x130438047a387fa 0x1e360d7878c8e03 0x1f023c9c4c50f25 0x12743ad47ab857a) (w 0x14de16685368eb7 0x1f123dbc3fd0f6d 0x10043d347c187fe 0x134626880008f4f)) (q (w 0x2269c4d30001 0x133400044cb8996 0x133627a81b28003 0x6ca27ac4f70365) (w 0x143c12841b389f6 0x13de29482d684a3 0x12e216bc52b05ad 0x166425c44fb8b3a))))))) (q (q (q (q (q (q (w 0x139e2c784e68973 0x1572128c58304a1 0x161c298450f8b0e 0x132e2c484ca8a53) (w 0x13d227bc58909ed 0x15bc00044f58afa 0xb5e2b782d68003 0x14b2268c54d09a1)) (q (w 0x148c270452b8a9a 0x146e291851a89c3 0x3a269c52309a5 0x6c400741b98372) (w 0x6b60d6800e8363 0x3a0d7c1af001d 0x177c00741b7836e 0x14b6309800e8a47))) (q (q (w 0x3a298c61b001d 0x1884007454d8b8a 0x15be30b800e8abb 0x71a007c5a5001d) (w 0x2c0e34007800e 0x3600681c68017 0x10620e3c2d1082d 0x107c0e3441785a2)) (q (w 0x105e20f8416838f 0x1eaa20cc42b0f05 0xadc3ad457d880e 0x161e25f87b68b07) (w 0x16260058007035d 0xa7414c820103e5 0x16662c8845e8b1f 0x15f2286c4d10a19)))) (q (q (q (w 0xdfc3ca459d8232 0x119c1c0846c8b4b 0x177e15882c68b8b 0xdc2309c0c106e1) (w 0x13c0f94617818e 0x18861ad84688c37 0x2122ccc4510b31 0x13c40b94085809a)) (q (w 0xa7c163475b8b36 0x162c25547838432 0x1eae13982c48f2b 0x7ec22b852b0ad9) (w 0x1ee03d81828adb 0x1c6e22a84530e35 0x1214164821908c1 0x814114448584e6))) (q (q (w 0x12323dbc2c9058a 0x12242b8857f090a 0x164422d44858afe 0x1f161ad83a48b23) (w 0x1f3e08c83e90791 0x43a3e8c0e30749 0x15ac22b47d383ca 0x1234126847688af)) (q (w 0xabc005424d8912 0x15ae19880a088ef 0x11fa3eac2e7074d 0x95411e47d784c6) (w 0x1f6e14e829b0fb3 0x183a389c71302e5 0x1f761ec84690226 0x1f12229c45308b5))))) (q (q (q (q (w 0xfcc20947df81a6 0xfdc1fa82e48fc3 0x136e26d859a8fc7 0xefe1e083bf05c9) (w 0x1b3a1e0c2850591 0x1252367c3850666 0x4bc1ec47e5850a 0xa6c061823c8fcf)) (q (w 0xccc17247e9852e 0x1fb602e809e8fd7 0x185e232861708cd 0x6023f7c50f0999) (w 0x14d418d47f180fe 0x11bc24b431b8a16 0x1fce3f183da8a6b 0x14ca3fac33b07a9))) (q (q (w 0x36c0bb47f789ee 0x14ac2bd84748ff3 0x1fee197877e88eb 0x1ff62cd854b0795) (w 0x93e127837b08e9 0x129a1bdc47908c9 0xe92127c4ad049e 0xb7c1e1447586da)) (q (w 0x95411d47ff85b2 0x1e1e19787869003 0x1f9a401c0970079 0x155c23047e786de) (w 0x58a2abc3530f26 0x13741484805855e 0x11cc238871a900f 0x202619880628e37)))) (q (q (q (w 0x1cc2405c1250e61 0x49c405480d81c2 0x203e0c7862e9017 0x189a408c1970301) (w 0x12643bc4813893a 0x47408f84d28ef3 0x340058730902b 0x119240bc0070c62)) (q (w 0xdc240cc38706fa 0x3141ea481b86fa 0xdf4309481d87b6 0x205e31888168c27) (w 0x89c40fc2810591 0x208e13d82c49043 0xb122efc2250bbd 0xabc40b4825855e))) (q (q (w 0x2e40b548278562 0x1e4398482982d2 0x11ec233482b80fa 0x664164482d846a) (w 0xa6c0618296905f 0x59c10480629063 0x46c2c1406382ca 0x9ec14088168413)) (q (w 0x1d5418e86d49067 0x170a41ac6f90cce 0xda42fa4837831e 0x20ee14f82909073) (w 0x1e061d487810fe9 0x1de42c5851d0b05 0x178c15287750a3b 0x17e42e1860b0286)))))) (q (q (q (q (q (w 0x1f8c08980bd0a4a 0xf541ee83df070a 0xd843c085f30962 0x1d5433386f905ca) (w 0xcec41a83a08f03 0x1d5417283610f02 0xd541ab86f90cce 0xd8605e860a8677)) (q (w 0xd1a3c0c3d50df1 0x1fd617a87850046 0x1d4e061846d0ea5 0x178c28ec2a50a39) (w 0x106c3a9860b0286 0x1dd408986f90962 0xf7c3f185c307ba 0x1be43aa85f90f02))) (q (q (w 0xcec3fa87538be6 0xd841ee47818cce 0xbbc1d4834700f2 0x1be433387f50f02) (w 0x199c37c88390676 0xd863cb85f48677 0x30c3c0c46d0be9 0x182c172836106d6)) (q (w 0x1d5417a82ef0836 0x1be4190831d0cce 0x2fc3c043618676 0x182a3c0c36b0752) (w 0x1d5420d87810dea 0x1be4190831d0cce 0xe8219dc3610676 0x1d5433383618daa)))) (q (q (q (w 0xd1c3fa80848f03 0xe841ea83dd0d9e 0x1d543c0831d010b 0xcee19d86f90cce) (w 0xcec17782f50ea5 0xd9430547538cce 0x1d4c18e832105ca 0x1d5419d82f505de)) (q (w 0x199c41c86f90cce 0x8c0d7433b8df2 0x5043054365817e 0x173c28e86430286) (w 0x1a5408983df0fc6 0xbbc1a083dd07aa 0x1d5425883a90f0a 0x100434786f90cce))) (q (q (w 0x14921eac7750676 0x50c30587f50d9e 0x199c3aa83d1017a 0xd823a9c3d50df2) (w 0x1d543ce83dd0682 0x182a1a0c6f90cce 0x2141a387f500f2 0x199c3aa839d0d9e)) (q (w 0x1be41e883d5017a 0x147434a40858682 0xe8417787e30b9e 0xf7c3a98643010a) (w 0x1be433387550962 0x1dd419d84010d1e 0x182a042c3410226 0x2f404286f701ca))))) (q (q (q (q (w 0x1be433383d50682 0xbbe2848214810b 0xd063be81ef0dd9 0x1be404283690d21) (w 0x21619d84010cce 0x4ec20180e90e31 0x60c0c0813f0e3e 0x6ba19dc643010a)) (q (w 0xdfc3f54361817e 0x8ea1cec3dd07b6 0xe86236846504b2 0x11b21eac36908d9) (w 0x9661b4846504b2 0xda412c823b08d9 0x3a407386068963 0x182e1a283a88a13))) (q (q (w 0x14240bf8667818a 0x100c04280810a26 0x83c41d82c68a13 0x83e25984b70432) (w 0x7bc10885010521 0x214284870a8a03 0x140434645098806 0xb241628219053e)) (q (w 0xff419d84b3096e 0x2140c081130a12 0x84410787708967 0x1c8438a868d03de) (w 0x9cc13785150a22 0x60419d81130966 0x12dc07480e70e46 0xff40e680850806)))) (q (q (q (w 0x199c289420f8a12 0x83c19dc18302fe 0xcea107c0850806 0x214201820f01a6) (w 0x14241fe87770c5e 0xcee09e84c8841f 0x60c107818101c2 0xd0c1ee4403810a)) (q (w 0x1c6419d817f0182 0x21420180810106 0x12c430f4403841e 0x1c9a259c7250362) (w 0x12ca25bc0850106 0x2041078729027e 0x83c3a680850106 0x212259c4b7010a))) (q (q (w 0x21225bc4b30306 0x4f40c044c981c2 0x1404264870c8a03 0x100c1ff820f010a) (w 0x12dc07184b70966 0x4e40c04403810a 0x83c04284b30806 0xd8c1dc83a4841f)) (q (w 0x12ce1f9851c8807 0x21610781970109 0x1e22107c2230b51 0x12de108827103d2) (w 0x132616587f705d5 0x1f52284c7350421 0x73434545118756 0x8b4150828c8a27)))))))) (q (q (q (q (q (q (q (w 0xc2417b42b5856a 0x147618382f68a2b 0x199e15f82bb0bc1 0xe4a289c5130c5d) (w 0x17c05446ed81b6 0x17cc08b85d68df3 0xfcc208471f8c9a 0x2c003861e8e47)) (q (w 0x1c2ff47258d4a 0xa72393c6470016 0x4e427e4729827e 0xaf415c86268e9b) (w 0x1c9e00687268573 0x17b4003800b0a45 0x97a3a9c5ed001a 0x1ea3aac4670b8a))) (q (q (w 0xcc084407b832a 0xf941f385da8ee3 0x190c1f385c88eeb 0x13542b081c68eef) (w 0x1e2615d87308f03 0x1dd42e683f30d09 0x604027829a8eeb 0xaec31547d58276)) (q (w 0x6041b282988fd7 0x29c19a806486cb 0x1f541b247f5813e 0x199c06e878886cb) (w 0x199a3eac66702fe 0x199c3fbc0e10a42 0x1f543a08666906b 0x1fdc3c447d5906a)))) (q (q (q (w 0x1f54333813b026e 0x1f5615382c48f13 0x18823fbc1df020d 0x1dd42b9462188de) (w 0x1dd614182c88ae7 0x42241ac43908b9 0x20ee0d08839806e 0x164625e84510b21)) (q (w 0x179a41ec1ef0895 0x127425c483f87ca 0x8ee063823a9083 0x210e2f1849d0bf1) (w 0xeac1d884950bed 0xadc08d87fc908b 0x211e154829a8ffb 0x16842e183530fc1))) (q (q (w 0x1f860c381a1033a 0x212615882af0ea5 0x212e1ef83d90ae5 0x213614282ab0589) (w 0x171a427c30b0079 0x89c40b4851822e 0x3340884853844a 0x215e1df827f10ab)) (q (w 0x184a406c0dd1019 0x1e2415c46138736 0x202602588088573 0x1df2426c19d1099) (w 0x342c4477d897a 0xad624e82b48b13 0x1bb23bcc4bd0ef1 0x38403d46ed880e))))) (q (q (q (q (w 0x101620287ce80f7 0x20f23e7c4070ff1 0x1d5c3e347f98942 0xc6e166831a8f8f) (w 0x215a259c4c50965 0x108c38d483d838a 0x1ff625187fc8e37 0x12123f0c4c50fc1)) (q (w 0x131421d44858982 0x101624d84048877 0x16423e7c2bd0f9d 0x65c3f045918932) (w 0xd0625e83408fc3 0xf4602a83d10645 0x215e34a818b0bb5 0x119a323c6470e4d))) (q (q (w 0x512393c5c508fe 0xf620a2c003000a 0x49c0c0485987be 0x20960c9882490b7) (w 0x217635784390d79 0x1c005800d0ab9 0x1b3c1ec455d8d52 0x1a94006872490bf)) (q (w 0x2c00681b08e4b 0x1192430c427000e 0xda4292446586d2 0xea4183877e90c7) (w 0xbc41a34307874a 0x219e11185a090cb 0x12aa42cc35b10b1 0x162c310c3c90c42)))) (q (q (q (w 0x126c2cd84df0a96 0x162c3bc85f090d3 0x21ae25f866709be 0xa7c43584990be1) (w 0x17e42f483f3010a 0x21ae2f982ab0b86 0x1e5624d84df0f29 0x3400580070add)) (q (w 0x1c0d6486d8d3a 0x45c2e6486f801a 0x21ce250829090e3 0x21c23a3c2b70e8d) (w 0x7bc31a48718246 0xf9c30348758c4e 0x34003854d0e32 0x1c38c48778016))) (q (q (w 0x3a43cc00b001a 0x170a43dc54d031e 0x172243ec11b0246 0x2c007487f8232) (w 0x21e634488789103 0x2c00680070a59 0x142427d48838d32 0x18ec0e686b48a13)) (q (w 0x1e7418383d8910b 0xc4438e430786d2 0xc840d7471d8612 0xe244318469017e) (w 0x1dec38e82e50ff6 0xda41ec879d060e 0xadc25e88408e3b 0x210606d826e8ff7)))))) (q (q (q (q (q (w 0xb1a443c2730581 0xadc3de48898332 0x1a3424c86948f7b 0x19d424d86949117) (w 0x223e011817e911b 0x8bc13848918302 0x1a3c25e86949127 0x58c02f83f8912b)) (q (w 0x10a4247489782ce 0x73435748998856 0x226e10a86fb0c6a 0xb1a3fcc4510ff1) (w 0x1bc2f2489d844a 0x228604284de913f 0x1c32451c3eb0a55 0x5fa452c181024e))) (q (q (w 0xd2c229436586ca 0xfbc1f5852e88a7 0xfbe1f788a287d7 0xa62451c55f038d) (w 0x1352453c12d0466 0x13f2454c27704ea 0x15a422544fd824a 0x22ae1f284128897)) (q (w 0x2a22ccc4990b31 0x47c26348ad8342 0x115e27a8456915f 0x1274228844b0ff5) (w 0x13d640384fa8897 0x5f606e812502f9 0x1fee23685c506e1 0x152639d85490c41)))) (q (q (q (w 0xac4310c28109f1 0x1e92403c2c70592 0x201c458c2af04f6 0x9f42494807833a) (w 0xd4c45548b388f6 0x36426348ab897a 0x22de1038162916b 0xb2240fc197103d)) (q (w 0x9bc0cf88b984e6 0x86403781710b5a 0x19a40e68211042e 0xadc43981170b96) (w 0xb1a439c66b03de 0xadc10888bb8432 0x1efa45ec29f03de 0x22fe15b811d045e))) (q (q (w 0x1cd437d8219100d 0xadc25f849d09f6 0x22f2403c2a50b96 0x16b4266819f0392) (w 0x1c4039806f098e 0xa8c2e588bf100e 0x7bc15a8873054a 0x180433286550cd6)) (q (w 0x137428b87350c56 0x198c25f849d09f6 0x18fc15b80850ce6 0x85c0b88270898f) (w 0x131e26385e4900f 0x19aa439c11d115d 0x21cc26648af83de 0x201c15181cb0392))))) (q (q (q (q (w 0x1cd43df828d056a 0x127427d84dd0a2e 0x35445a428d856e 0x22d60e68668900f) (w 0x60245ec2b7042e 0x1da245fc0670226 0x72c0e487a30086 0x8642bb82110cc2)) (q (w 0xa9415182c70b96 0x22fc1498291053e 0x199432a88bd00ce 0x1c542cd854b0c02) (w 0x127427d87350f66 0xadc33184bf010a 0x18fc3158197115e 0xb12149c673098e))) (q (q (w 0x18fe14f84c7850a 0x1e8e039807109a1 0x1522457c6f10425 0x183c24e83e50246) (w 0x183e24e82b70246 0xede27b8545076d 0x19f207dc0fb0141 0x8c227bc4990936)) (q (w 0x1bc410b42318a1a 0x126c2a4450d82ee 0xb2c16783968a8b 0x69c05882308597) (w 0x8c617383468163 0xb3e06d85930af9 0x15261f2849b0955 0x167a2c9c4990d75)))) (q (q (q (w 0xc5401e46f180de 0xd4c1d886c2862b 0x18f245ec4130822 0xf943ca48bf8932) (w 0x21be005886e8f2b 0x1e6e2ce83e70f35 0xe3e2a5838f0791 0x2306006800b028d)) (q (w 0x1d6a399c1cd0e65 0xe3e36e859b071e 0x7ca3abc7570d49 0x16ba461c29700a6) (w 0x17e2462c5c107ca 0x46433f483f907e 0x230414e48c78bae 0x128c1c748c190de))) (q (q (w 0x128c3ad438f8246 0x8ac3de48c98246 0x109421084888f7b 0x12ac194856c9197) (w 0x1740b444a7894e 0x233601a809e8adb 0x2202460c5891181 0x532440c007001a)) (q (w 0x1932467c003000a 0x189a468c6c5093a 0x33c0b248d38246 0x33408348d587ea) (w 0x4c4096871891af 0x1b4e369827091b3 0x41a46dc0590141 0x126435c48dd806a))))))) (q (q (q (q (q (q (w 0x127c35f48df8d8a 0xa6224fc4f70d0a 0x126c33f44f7846a 0x342a648e18d8a) (w 0x14c2471c00b000e 0x23960058007001a 0x19f2473c1270add 0x21ba474c6bf07ca)) (q (w 0x62c2e448eb83fe 0x23be25086ba91db 0x6342cf48f18c9e 0x219c2f948f38316) (w 0x160e08b858290cf 0x194a47ac49d0c95 0x1b1247bc4a10932 0x17e247cc4c5097e))) (q (q (w 0x7bc35c485790ae 0xa9c41148fb8c9a 0x17c424c85f891fb 0x6f40e0822891ff) (w 0x23cc41b85a08383 0x20de3be85f88453 0x1d1a107c20f0c99 0x1d1e33381970f12)) (q (w 0x19ea480c49b0b5d 0x24042e049038936 0x24160c485ce9203 0x1e6a483c4bf0d91) (w 0xaa444e479b8316 0x1a04251864e9213 0x18b425186269217 0x2c0038606921b)))) (q (q (q (w 0x1a84472490f801a 0x243e33c890e91cb 0x2202488c2251111 0x1bc2d449138b6a) (w 0x1b141f985d6922b 0x246611288e4922f 0x246e113819f0ee9 0x67c48ec2250581)) (q (w 0x24861578724923f 0x243a47ac8f711e9 0x1b22491c2b1055e 0x23d435f45938b26) (w 0x1f1a492c8f711eb 0xac448f48199032 0x194c0918684923f 0x177e0cf85de8d0b))) (q (q (w 0x1bc2d781230b51 0x11da493c17702e6 0x4cc1eb44778562 0x194c0f786be87af) (w 0xaac0cf82c09253 0x137e26f87669257 0x67c0b347678872 0x22c4158886c925b)) (q (w 0x16d44588880925f 0xb02440c18d11e6 0x1dca479c19d08ee 0x89c47147738872) (w 0x1ea43c785cc9263 0x24d6228858c9267 0x7c60f88131108d 0x84a3d8c1a10f61))))) (q (q (q (q (w 0x174447147038e06 0x238e154891c908f 0xb2415382a91261 0x24763dc85d1058a) (w 0x24c62cf83530bad 0x1402093c1270e81 0x2040c2493780ee 0xf4619783d09273)) (q (w 0x229a214c4290e39 0x89c48c42ad855a 0xa3e15b828e8e3b 0x1bea148c2b70521) (w 0x6440be46fb856e 0x114e25e845282fb 0x22aa41ac4c11069 0x13043b948a787fa))) (q (q (w 0xd0615b83408ee7 0xb3a22bc42308ad 0x101c3d742cf857a 0x1e6e1fe879a880f) (w 0x2472399c2bb0e65 0xadc3df47af8342 0x100620087128f7f 0x155a389c2b71135)) (q (w 0x69c3b44557898a 0x1e5625f87948ed3 0x22f227ac2b709e9 0xaec36943ff87fe) (w 0x1f7615b87dc8da7 0x15da307c3fd0c1d 0xaf4420489b8326 0x9b615e826c9083)))) (q (q (q (w 0x166215ec4bf0a91 0xff43ca4549897a 0x166625f860e87fb 0x7ca2abc4390aad) (w 0x1dcc33f460f83fe 0x1e5633d85af0d06 0x16e2455c4510d19 0x16e245ec5c10932)) (q (w 0x24660f788fb0446 0x247615482a70e49 0x24ee15581350535 0xb0249ec2af10f1) (w 0x107c3c0493f855e 0x11443fc87010dfe 0xb2e16586548dff 0x8a42d889050bd1))) (q (q (w 0x1a541d886728453 0x2416366868e8f03 0x6e219801b0991 0x1f12264c3531189) (w 0x160c35d47c58756 0x21e22c1c5d90c9e 0x157627c855d0762 0x17dc2f485570b41)) (q (w 0x19b41d8868e8aaf 0x128434648c58d86 0x89c16049418c86 0x29c0ac80a29287) (w 0x8c61a4823082b3 0x1fca0cac1950c49 0x4a41b249458266 0x17fc2518606928f)))))) (q (q (q (q (q (w 0x32c0cd81069293 0x25360cd81629297 0x1dbe085876f020d 0x253e32684a30cfd) (w 0x11b24a8c0370141 0xbda4a9c0c3018a 0x4f449c49558616 0xd9609f83649273)) (q (w 0x192073c0e708e9 0x4ec2984065840e 0x8c1d34475826e 0x48c1e44027804e) (w 0x220443c43c9810a 0x255e3c187789103 0x1df24acc27d1049 0x1ef4434495792ae))) (q (q (w 0xfe23dec085056e 0x85a1fcc2d905b6 0x141604281cd0a0a 0x46e152811b0f79) (w 0x78a3dec0770add 0x1c542cc41e39132 0xa0c3c587748b33 0x1e2e455868e8e2b)) (q (w 0x256448d85df1105 0xbce17986f49157 0xe941d080bf08d9 0x32c06f81088deb) (w 0xf2625183c89237 0x169a3bac2270ee9 0x163a4acc5b7039a 0x1740f9495b8dfa)))) (q (q (q (w 0x4a43b0495d80b2 0xaac0c989468ec3 0x4c409681b0928f 0x1e2e3c5869492bf) (w 0x18da4b0c18d1201 0x22524b1c6b1039a 0x3c40b1489591f2 0x1e7e042879e91f3)) (q (w 0x5da0b9c08502e5 0x2141c84177810a 0x105604284148723 0x5d2208c0850821) (w 0x2140bc4175810a 0xf2e04283ca82f3 0x104a1e3c085078d 0x2142074413810a))) (q (q (w 0xe560428394881f 0xe4a1cbc085072d 0x2142794393810a 0x1d66042875889e7) (w 0x1e4a36ec0850db9 0x2143d44793810a 0x1b6e04286da8f53 0x165a27dc08509f5)) (q (w 0x2143d94597810a 0x166e042859a8f67 0x1efa25cc0850971 0x2143ad47bf810a) (w 0x1b7e04286de8eb7 0x16423fec0850ff9 0x21426d4591810a 0x1f8604287e089b7))))) (q (q (q (q (w 0x21a22c6c0850b19 0x2142254869810a 0x152604285488897 0xa322a2c0850a89) (w 0x214284428d810a 0xe3e042838e8a13 0x13d2399c0850e65 0x21438144f5810a)) (q (w 0x1d9e04287668e07 0x143249ac0851269 0x214499450d810a 0x249e04289269267) (w 0x137a391c0850e45 0x2143da44df810a 0xb2e04282ca8f6b 0x1cb22abc0850aad))) (q (q (w 0x214464472d810a 0x23260e68758810b 0x1e3e0b9878f10fd 0x59243fc89f0b59) (w 0xcac22f489f80b2 0xd2c2a785710826 0x2461a980908657 0x22be03788af02ed)) (q (w 0xec42cd870f081d 0x61c09349658986 0x38406e861e824f 0x55c2ba872492cf) (w 0x259a2bac2b1055e 0x12cc35d4127824e 0x4ec32786c10d92 0x259c03b81810226)))) (q (q (q (w 0x49c2ec818f0b7a 0x7642844127830e 0x1b5c0f7843504f2 0xdcc1bb853705d6) (w 0x14ec1ae82d505a6 0x132c00085190a66 0x9bc117822d0f46 0x1cc35981cd04e2)) (q (w 0x15fc2b281790796 0xe34278854b0a2e 0x166c27d88a10972 0x197431c872f0f3e) (w 0x44c2fa80d30c3a 0x1c920ecc4c5056e 0x33404f891f044e 0x5aa16ac0ef01e2))) (q (q (w 0x1c940ec82af07be 0xb5411282270d82 0xd407c88f283b3 0x242c34081d9013e) (w 0x13409881330c9e 0x1a94001803f00b2 0x9ec39241d98b7a 0x894113811106bb)) (q (w 0x28404f816b0d9e 0x532259c6a505aa 0x74229bc3c50f5e 0x4d411f8265070e) (w 0x20f408885370d02 0x15d4113872504f6 0x17640a9805f00ba 0xd76140835c8a6f))))))))) (q (q (q (q (q (q (q (q (w 0x12cc02e85370582 0x187c011801f0aea 0x17642de80bd03b2 0x12ce0fb876883b3) (w 0xa441e584ad0086 0x151c39d8179051e 0x153c2a886e909ba 0x48c1f2840f0ab6)) (q (w 0xf0c1be83d90d02 0x4441d583bf061a 0x18e415c80a70692 0x1a94008801f01ca) (w 0x12fc069865d0d46 0x10c00c84b28573 0xa3c14883cb095a 0x13742a3873b02f2))) (q (q (w 0x156c2a785510dd2 0x48c1f2840f0f82 0x18e41ec866f0d02 0x30406f83490756) (w 0xd430f80a70222 0x74c25f82b9056e 0x58439286c911e2 0x193c14f82af02b6)) (q (w 0x1974351892b0582 0xd7402f805901a6 0x1ebc11f42b980ba 0xe140e88265017e) (w 0xabc41e8855125a 0x89c04c8725019a 0x17402f835d0572 0x23320e8c5d90bea)))) (q (q (q (w 0xac41578725044e 0x17640e882d502c6 0x594367811083a3 0x2dc03c861e847f) (w 0x8c35280a9047e 0xae6278859a816f 0x1a04091817982f2 0x58430f80c107b2)) (q (w 0xd425f80b7008a 0xadc47787250d92 0x24ac160864f055e 0xd74011806701a6) (w 0x1c940668804816f 0x2de05b8095044e 0x17415888f9123d 0x17640ec81d1016e))) (q (q (w 0x17d40c6818b0b7a 0x1b9205bc187024e 0xe2c07f80a90666 0xac448f816902c6) (w 0x49e352822500ba 0x2a4186835505c9 0x1c941138035021e 0xd7435280cf019a)) (q (w 0xd449041d1824e 0xd740e8810702c6 0x250c39241d1824e 0xd74066815b03b3) (w 0x26449f872485ab 0x74416a8107006a 0x16f42ec812706ba 0x5fc2fa818d0316))))) (q (q (q (q (w 0x1c92093c0b7030e 0xd7408380351162 0x55406681d883a3 0x2a20e8c35d03a2) (w 0x7420ecc1090d9e 0x237439241d18bbe 0x16f40e885d885ab 0x2dc0c3818d0316)) (q (w 0x20c30f41d1824e 0xe160c1804d024a 0x17640c7807f0b79 0x7442fa8183070a) (w 0x2de05b8187024e 0x236a093c09b02d5 0x40405441d180f2 0x2dc348410182ca))) (q (q (w 0xe160f787be816f 0x93629783010499 0x5b433382230da1 0xf2e1e883468603) (w 0x1bc0e680db0eb1 0x9fe13f84968967 0x7de0fd81f70521 0x189a0fdc06f02e9)) (q (w 0x125e38986490e66 0x14de499878f0c81 0x12e22a8c9030d6d 0x784221456589b2) (w 0x46e1f4811a8aeb 0xe5a1f4c3e90a89 0x61c47e45458a82 0x208427c461d8526)))) (q (q (q (w 0x61c14989090c3a 0x61c0be88a48c3b 0x63c2e5818d0bca 0x5f630e86630b5a) (w 0xa4c337c2ab0535 0x5f4386804d009e 0x172c0c685e509fa 0x187433185ad031e)) (q (w 0x4a4149417d830e 0x17940be80e10eba 0x198c0c7818d0b96 0x1042094c61d0b5a) (w 0x8c084417d87ca 0x2a405381530bcb 0xaa427c4153805e 0x15a425c461d854e))) (q (q (w 0x12f445087ba8d03 0x16b2368c49908a2 0x1b5e16382230342 0x166c22f84470601) (w 0x13bc27884d90e42 0x940d544478446 0x6ae30e82c4804b 0x12da301c6030301)) (q (w 0x19ca25bc7350a2e 0x12dc2ad841307e6 0x6642d6822306a6 0x6140c085cb01a6) (w 0x1314094813f1136 0x4a44538672896f 0x228424d86728b97 0x172e26285cb0a9e)))))) (q (q (q (q (q (w 0x20bc0cc82270355 0x12dc33085cb0b5a 0x18ac0e687eb0526 0x68416241ab80ce) (w 0xa4c113861d096f 0x172c0d082c88b97 0x198c0d5887f0b97 0x76c181802c8357)) (q (w 0x13941a9809105de 0x131411182150a0e 0xb4270852e805b 0x104c009830306f2) (w 0xcac048879305de 0x199433184c506a6 0x1c3c27281290caa 0x88c10a84ff0a0e))) (q (q (w 0x7f2009c1cd0b5a 0x23c0ed830306f2 0x1e4c177845f0826 0x13141a9832b0122) (w 0x15c4283870f09ca 0x198c111821509fe 0x4c13782710486 0x88c10a85030e22)) (q (w 0x7340d585cb0b5a 0x4a432a86010cca 0x4e33487eb0c56 0x1b5a016c3530825) (w 0x12f43f585090432 0x9ec31040918ce6 0x88c1a982ee8357 0x68433185ad10fe)))) (q (q (q (w 0x135c14b41db832e 0x180a0fec2150a06 0x19c43f88310de6 0xb1c484821903fa) (w 0x18ac334843903b6 0x19cc25e82730fd6 0xa1433881ab0526 0x126433541db8026)) (q (w 0x19cc0ed81e90122 0x6aa048c62b116a 0x4c14980910552 0xf3c06283708027) (w 0x1264450409186fe 0x76e09a87ca8357 0x189a009c0130cd9 0x83a0fec2b70f12))) (q (q (w 0x83e10a82171232 0x85e1d683af0a5d 0xb1c16281dd11d5 0x12fc1f984da8527) (w 0xd341a8850a8607 0x4b409885308657 0xd46340844e869b 0xde633f81230c99)) (q (w 0x166a1e7c19d0525 0xdcc1af444f897a 0x142226bc395072e 0x193c35d88f103de) (w 0xcb6196856a89c3 0xa4a27fc19b1071 0x1dfa281c2c504a6 0xc4e083810b0626))))) (q (q (q (q (w 0x49a297c12d02c5 0x1bc3ac409d813a 0xf6c28f83dc824f 0x1b7442c83928a3f) (w 0x17a22b5c5970a7e 0x128c33a45ad907e 0xe3e1f2838e8947 0x5e60b6866702f1)) (q (w 0x17a22e5c82f0d99 0x180634786cd0eb2 0x1042301c06f0bd1 0x12842dc461d8762) (w 0xa0416046218b52 0xa04436462b844e 0xaa415387450932 0x63c3464655924a))) (q (q (w 0x175443682270b72 0x17040c786948cc3 0x12642ed8527044e 0xaac32a82c90cc2) (w 0x24940c382a70552 0xa5c0ff88c28cab 0x24940c38655058e 0x1ec49b856e83ff)) (q (w 0x126438b46558e9a 0x68431546618ade 0x198e25f87228c57 0x1baa27ec19109f9) (w 0x131401646658576 0x5f625f817c805b 0x1c0a179c2d905e5 0xafc2864667857e)))) (q (q (q (w 0x19a615f89268a1b 0x22ba042c2b70109 0x66c0a942bf857e 0x12f625e893482a7) (w 0x172a338c4bf0f69 0x126c08d45cb8432 0xbce16e82f28237 0x1412339c4c10ecd)) (q (w 0x106c1ea45058576 0x164c2be86818026 0xef443146d783fe 0x1bae1c687808dcb) (w 0x10bc17647038d96 0x14a41af80b504e2 0xdd416b850b0a76 0x1a5417e841107e2))) (q (q (w 0xd6c234846f0912 0x1b2c38183930e5a 0x7fc2c984b5095e 0x1c442c08011078a) (w 0x14fc16584e90a9e 0x50433086d709da 0xe3406d81130286 0x127c49281350bb6)) (q (w 0x106c23640b58d56 0x1ada16bc5930597 0x13b43888841039a 0xbf624f81130dae) (w 0x6842e08353088d 0x22cc293871511be 0xb5c1ad86ed0756 0x1a5417e82730e12))))))) (q (q (q (q (q (q (w 0x12d425786bf016a 0x1b5c276853f0b26 0x2d624f8113124a 0x105c2b0851b04f1) (w 0x210413884330486 0x10dc0e986af039a 0xeac459849510da 0x158c38884b50dda)) (q (w 0x44c36b84ed0a7e 0xb5e2c9848301b6 0x1c2416b835b0595 0x2d424c849f124a) (w 0x1a32165c2850b26 0x9ec00342d78762 0xb5c35e42fd8502 0xb5c331868c85af))) (q (q (w 0x2d424c85d50596 0x7fc36b84e90a9e 0x249424f81350226 0xb2e45f8634816b) (w 0x11a414c841907b1 0xb5e24f89250b26 0xdd61c687810dd9 0x1344269857b0499)) (q (w 0x176c08a83ed00e6 0x104420a83270f96 0x1f3c02086eb0d2a 0x1ba42a7857f0afa) (w 0xd6c1ba85430a7a 0x7fc25786cb05ae 0x197c16580b5124a 0x1702126c6ab0c46)))) (q (q (q (w 0x7fc10c82bf044e 0x20b429381e901b6 0x8042c9824d0836 0xb2c05a829d0532) (w 0x2554051424d924a 0x1bc2e086e7068e 0xc02480570a1a 0x7fc2c7861b039a)) (q (w 0x80435680db071a 0x249414e81e90532 0x2d420d87970d6e 0x93424f85930596) (w 0xd1c01c82f6849b 0xf741b386e70146 0x12402b800b044e 0xaa41538003009e))) (q (q (w 0x164c14c829d0b1e 0x2d41c6849f124a 0x93424c869d0596 0x1c8418088de8073) (w 0x16e4037817709de 0x36c12684990072 0xe60ff84b50596 0x249401c81e90539)) (q (w 0x164c34082cb016a 0x186c4084039893e 0x4fc14e87a10402 0x249424f803911fe) (w 0x1af424c86ca8073 0x28e095875e80af 0x6da05ac8b1079d 0x7fe30d804f004e))))) (q (q (q (q (w 0x5aa100c49b0c79 0x5260a68149008e 0x43408581a10079 0xdb411c846c821b) (w 0x936026814c8473 0x9c413782430161 0xb5e1c3847e857f 0x246a193c0df1295)) (q (w 0x8043b243758daa 0x17e2100c551039a 0x59a1c3c5e70936 0x22c411441498292) (w 0xfb61908944879f 0x18f21f8c19b0149 0xefc3f2442f9026 0x12561ad8392888f))) (q (q (w 0x61c070801d0305 0x172424e85da895f 0xec44318012893b 0xbc3f644b58756) (w 0x43c12e810889a3 0x46443e85c884bb 0x13d2277c8710c82 0x234c316450d83de)) (q (w 0x6e00d84308a53 0xa6414d82350525 0x35e06b88928527 0xa662c982350071) (w 0x1c3c016814f011d 0x1632047c35309ca 0xec436f414f897e 0x12fe0f786648863)))) (q (q (q (w 0x220a272c2a709ed 0x136a27bc1dd04f6 0x79418a453f8dc2 0x126c1f2896483cb) (w 0x4ac4478576862b 0x11862b284608a87 0x15862dd806f0be5 0x184105833702d1)) (q (w 0xbc401983168417 0xcde251864285e3 0x128e2ff84a10add 0x115438d88a90db5) (w 0x159640c852488ab 0x1bec33287a31145 0x14140e3457b83de 0x13340d9850f0f46))) (q (q (w 0x1fe42bd821d0442 0x16442f9457b83de 0x1064234458f8bf2 0x38c3ae44199002) (w 0x186e0c9885a8bb7 0x1a0615782b10019 0x5dc0b9806b10e5 0xaec31c406b856e)) (q (w 0x7060e082c2856f 0x70403f81990301 0x187c03d81c08d5b 0x8f412986ad0276) (w 0x1fc0c241c18fb2 0x64c4254185826e 0x16f405b817f005a 0x241c2cd870f030a)))))) (q (q (q (q (q (w 0x4dc05f80c70d22 0xadc36085930382 0x4de39986b2818f 0x164c09b84c50d21) (w 0x17d4111806f0c72 0x4de36080c70b7a 0x61615580b50cdd 0x64e0d0890906b9)) (q (w 0x6840c988e305a9 0x2fc11980bb026e 0x4de1d886628177 0xc04333808f0a0d) (w 0x7a4360806f0446 0x6742de85d90fb6 0xb1405b85f50342 0x94c3ec80c70d22))) (q (q (w 0x7ea047c0bb047a 0x241c25b85bd0572 0x1f6406385f5056e 0x44c05d823d04a6) (w 0x164c34880b7011e 0x2de2c984fa811f 0x1ba436382b70982 0x1ec448e40bb8d82)) (q (w 0x684484835d058a 0x64e0c481fa818f 0xadc0c980c70b79 0x2d43f440bb8176) (w 0x2ec2ec82ab1162 0x141435940bb8d4a 0x16f403786390b26 0xa740f486c70976)))) (q (q (q (w 0x2ec08986c9018e 0x2044b3408f811e 0x2ee0cb875d0302 0x4ec4b385210c3d) (w 0x2ee0cb86250176 0xb2047c08f0bea 0x1b040c9c2230e96 0x1b241f986b3039a)) (q (w 0x1bc0c48639056e 0x16f405d86910bea 0x23c42680c70bb2 0x2de15b80b6811f) (w 0x1eaa05dc9070d21 0x60c2fa40c7853e 0x177c06986c90b06 0xb24139835d04de))) (q (q (w 0x141433280670432 0x145c26e86b3039a 0x1aec05b81ef0e6a 0xadc0d080bb0b26) (w 0x2de047864f0c72 0x65c0c180d304e1 0x1b403485f50ed2 0x7bc282806700de)) (q (w 0x1aec388821f0436 0x1acc0e6859709c2 0x18e415b86a30cba 0x2dc2de808f0c9e) (w 0x1a605d808f11e2 0x1f72036c19b0201 0x23e034846f06d2 0x15ea05bc1ef0519))))) (q (q (q (q (w 0x1cd42b4822d045e 0x2de27d84b9016e 0x1a205dc3d500d1 0x63434941018b32) (w 0x1a4a0c4c5f70b7e 0x7063a785bf07fe 0x10520f4c27d04c9 0x21142ab41fb8986)) (q (w 0x8ce2f785f30bd2 0x16c406d806f0c01 0x245211ec62f0a26 0x1bc43ad84f3022e) (w 0x88c464425389e6 0xa3603786c50d6e 0x7a415bc47b00d1 0xae6236806883d3))) (q (q (w 0x1a216ac47900d1 0x1bf42c9435d9166 0xf5600480050072 0x1b4a1ffc4990d5d) (w 0x68e0d281a70346 0x1f52236c85d0d71 0xda4034427d84fa 0x8d611a806886d3)) (q (w 0x1a211bc23700d1 0x119c034447988fa 0x11a6234806888cf 0x1a2235c46b00d1) (w 0x225420a447b8dfa 0x104644a8410882b 0x123223ec8950915 0x2254244448b912a)))) (q (q (q (w 0xd8e1b180688913 0x1a21b3c36700d1 0xdb4034436f86de 0x118e231806886db) (w 0x116a22fc89508bd 0x2254256445b912a 0x117644a845c891b 0x104a254c8950951)) (q (w 0x22542074413912a 0x12ae44a84aa881f 0x1a2256c89509e5 0x225436e44b78ef6) (w 0x13063e380688977 0x2282261c8950f4d 0x225436d44c5912a 0x13ce44a84fa89c3))) (q (q (w 0x1eca27dc8950b2d 0x22542cd4507912a 0x12e644a84b88aaf 0x1a22bdc8950f7d) (w 0x171403445838b4a 0x165e44a875a8b27 0x1a2127c895049d 0x1f9c03445998c2e)) (q (w 0x12c625880688b37 0x1b7a12cc25900d1 0x22543fe45a5912a 0x17163aa80688b7b) (w 0x1a22ecc72700d1 0x225426d446588ca 0x100644a840089b7 0x1a22c6c8950b19)))))))) (q (q (q (q (q (q (q (w 0x21a403443a18742 0x10a403445df912a 0xc1e18380688853 0x14222fac7fb00d1) (w 0x22543cd4509912a 0x185e44a88ca8c03 0x129a30fc8950e65 0x225427a44a7912a)) (q (w 0x137e44a84de89eb 0x1a2042c8950109 0x2254282463992a6 0x193e37a80688a0b) (w 0x1a232ec8950f3d 0x225408d40e781ce 0x256c034411b80d2 0xbbe44a82ee8cc7))) (q (q (w 0xd4224bc895092d 0x22540d54351912a 0x187644a861c8357 0x5e22b5c8950ad5) (w 0x22541c74179912a 0x1a444a83e8871f 0x1996372806887d3 0x1a2333c74900d1)) (q (w 0xa4c034437b86f6 0xe1644a83848527 0x1a225ac4b500d1 0x139403442398472) (w 0x143644a850c89cb 0x14fa20cc41900d1 0x2254230453f912a 0x100e201806888c3)))) (q (q (q (w 0x1a222ac89508a9 0x225421840698aca 0x2de44a80b68863 0x117a129c89504a5) (w 0x15962f985e90dc6 0x5a22b4c5690971 0x17c20a6c829029a 0x1382348c5d50316)) (q (w 0x1cc2349c46908de 0x22b2351c74d126e 0x61c1e046a5806a 0xa7c3bc86348d5b) (w 0xfcc41982c50c6e 0x126c262858b0c5e 0x1ace0c381fd0c7a 0xb24444811b0bf5))) (q (q (w 0x1ec351862d0c7a 0x63c2d3818b0bc2 0x1aca2fdc1870c5e 0x1ec351862d044a) (w 0x17ee2e385fb030e 0x171c2fd880f0b4d 0x17840c5862e8bf7 0xc4a2fdc5c70bf6)) (q (w 0x214a1c5c2df0716 0x29c2fd86a39162 0x56c16046b3830e 0x217a35dc5fb030e) (w 0xdf431682c102ae 0x4c31d82e5062a 0x44436a83bf061a 0x7f4318862f0d76))))) (q (q (q (q (w 0xcd41a4863d030e 0x214a04dc09b0bf6 0x1b3c04e8335855e 0x17ec0c386310222) (w 0x1aee06786e6813b 0x1acc04d809f013a 0x2762fd81870c62 0x1ace31886bb0bf5)) (q (w 0x13405e80230e61 0x1acc11f81070d77 0x17ec0c386310136 0xcd44a6409b813a) (w 0xcd62fd81870152 0x61c0fe81010a0d 0xf6431685e10c7a 0xa7c0b08627085e))) (q (q (w 0xcd404a82c11256 0x1cc406080bd0c5e 0x8c04d85fb101a 0x1e404e8187020e) (w 0x32c4154095813a 0x2562fd809d012a 0x214c41381d902d5 0x61c318827b0502)) (q (w 0x17408180fd0bf6 0x26e04a85fb1066 0x2542fd805d1065 0x27c35d8162813b) (w 0x9ec1408853104e 0x25407885fb030e 0x1b9c0544095813a 0x42412e80cf10a6)))) (q (q (q (w 0x18c404d809d012a 0x82a04ac5fb030e 0x32c1728731009e 0x61c3188163019e) (w 0x26e2fd88270bf6 0x205c06682af1299 0x11fa04dc5fb0136 0x9ec04ec4690712)) (q (w 0x209c160816b02c3 0x1cc406580c50186 0x17ec0c3809b009a 0x25c01a802f006e) (w 0x25c35680950126 0x209c2fd4093812a 0xb1204dc095006a 0x25404d818701f2))) (q (q (w 0x257c061848081f3 0xb941c4858308d2 0x20cc11280a50666 0x7f62fd81870c62) (w 0x7f4086838b0785 0x17ec0b186310122 0x1a8c052410d830e 0xbc08684030dce)) (q (w 0x61c2638093006a 0xdc31885fb0136 0xc4a049c0f9012a 0x24c02f805d1066) (w 0x3e42fd81870c62 0x3fc42982c08127 0x3e62fd8187019a 0x17404c88330581)))))) (q (q (q (q (q (w 0x26c07c809302d6 0x24e2fd8187012a 0x1bcc40587410e61 0x6342f084fd030e) (w 0x17ec04985a70c5e 0xf9424d84da8127 0x26e1558292812b 0x133a07cc06f0c3d)) (q (w 0x2be135826f015e 0x1742086c34b081d 0x7f634485ed0316 0x82e17e802f0221) (w 0x97613d82810015 0x9ae38c818b0a99 0xcce38c818d001d 0xcd6489818f108d))) (q (q (w 0xe2e2e4818f0b51 0xf0e2ea818f0b71 0x10be2e6818b0ce9 0x2ec31c80bf060d) (w 0xda43c244b18962 0x4bc0998730899f 0x7ee39c81fa8b07 0x17fa018c031020d)) (q (w 0x141a2e4c139027a 0x1d5a2e6c7790e76 0x8ee0e286670476 0x1e420c8c19106c9) (w 0x1ec0ca814b0276 0x66417182e105ba 0x20d410e80ae832b 0x114438081cd090e)))) (q (q (q (w 0x1aa434c869d097a 0x107425d83ab1132 0x6fc29386310c1a 0x15c414481c50386) (w 0x2be2798517098a 0x149c20689570d39 0x61c0e281c3037e 0x66433986988333)) (q (w 0xb1442682730d52 0x15c40ca81fd0556 0x2bc0c384c50b16 0x70c0df852707ca) (w 0x1d842ae4195838a 0x634426840f0bda 0x6542da833506a6 0x6fc29383e5015e))) (q (q (w 0x13142a781c50386 0x109c232855c832b 0x7140e181bf0856 0x19cc06385cc8333) (w 0x1aa40cc88830d3a 0x7140e181bf0a4e 0x31e0c381950cf2 0x117a0ccc2850921)) (q (w 0xb1c1f5821908aa 0x1214155843f087a 0xfcc204840b0ba2 0x61c0cc86a9018e) (w 0x18c432b860d083a 0x7140e181bf0a4e 0x13e2063c4c50ae2 0x1ee4139846504da))))) (q (q (q (q (w 0x8ac318842b084e 0xaac0c8875303b6 0x17440e281c3037e 0x19e406380af07e6) (w 0x149c2798517032a 0x2be0e281c3037e 0x6fc29384990d39 0x1a8405781c50386)) (q (w 0x3e2057c23b0e8e 0xaac16340c78446 0x2be057868881f3 0x20403385051019) (w 0x128c2b781ef1106 0x6e40da829d0c8e 0x2041b081ad036e 0xd1a0c8c0c10046))) (q (q (w 0x65605780790dce 0x1d1c2cb811307b5 0x6fe2a285568333 0x17020e1c19b113d) (w 0x5dc03785610a92 0x7f614685c0838b 0x155c11dc2cb0932 0xe4a0e2c1c509e2)) (q (w 0x1af434683b103f6 0x9b603784ac83f7 0x18a146c3670dcd 0x26a031c3db063a) (w 0x12042e2409b815e 0xc34088809b088e 0x1f8c1fb8347061e 0x18e0578063079a)))) (q (q (q (w 0x1edc3c687150bb1 0x30407880f30f72 0x444142847e85bb 0x119c2a083930756) (w 0x1e341ac80390aae 0x18c1e98135068e 0x1d1c11483cf05ba 0xc009835b01a6)) (q (w 0x8c014841b003e 0x18e0c380c101d6 0xb7644283b10a25 0x82a146c0af0519) (w 0xb86057837d0706 0x2002105c0af0415 0x15042ab80390f72 0xeac07e82e38726))) (q (q (w 0xd6c06981670416 0x30407581870026 0x1c0f082f086cb 0xd9406680f307ef) (w 0x19410382e105ca 0x29c1e983cd063a 0x18c14683470142 0xa400f8003030e)) (q (w 0x1d1c06080eb0046 0x3341fb4063815e 0xc74032820705ca 0x1b9c1a380a1014e) (w 0xa4001838301e6 0xb860578023003e 0x28405382070415 0x3f4171816686cb))))))) (q (q (q (q (q (q (w 0xf3418e80650756 0x284053836507a6 0x1d1c170828d068e 0xc009835b01a6) (w 0x3ac0118029003e 0x8ca032c1a10182 0xb0c10c8575038a 0x124c23381fb052a)) (q (w 0x21ac46141c58836 0x118c01c87090332 0x4c1ad8145038a 0x67404887470006) (w 0xb640ce83fa828b 0xd640a2839d07b6 0x5160578349067a 0x17cc2c783530bd1))) (q (q (w 0x93a0ccc5f10b42 0x11441f983b10b16 0x170424c86710356 0xd2c1a985ab0b66) (w 0x237c2b084ac8357 0xd4c0d585b8838b 0x88c09341ab9262 0x18d42dc86af039a)) (q (w 0x16440fe863c824f 0x8f40e281ab024e 0xbe417884370332 0x1d1c009836705ca) (w 0xd1c18e819d015e 0x34c07b80f5028a 0x30407580230052 0x1ae207ac06500c6)))) (q (q (q (w 0x1c543db40f7824e 0xec413785bf04e6 0x1bc1c989590756 0x12b42a085170f32) (w 0x3dc11d855709e6 0x1d1c009835b047a 0x219c2a485f8824f 0x17cc2f485a106a6)) (q (w 0x19407a81270be2 0x18e069874700c6 0xe4c39b82dd04e1 0x13cc11585410a2e) (w 0x106c24f85930aae 0xb6c009874703c6 0x206c032c3710702 0x3041ad80d300c6))) (q (q (w 0x3d60ce816480c7 0x1592093c3330a45 0x6340bb414590ce 0x6662dd868f0ac2) (w 0x16dc345818d04d9 0x7161b480628357 0x18c06080e50a45 0xc640ca814483f7)) (q (w 0x20fc2fc83c708a2 0x17a42f8839f06b6 0x152c26285710bce 0x1d1c0e2849f0aae) (w 0x18c1b185f303f6 0x19a40e18536828b 0x16ac4ac82be8387 0x1d1c3cc806f00e6))))) (q (q (q (q (w 0x145c0fdc289007e 0x1d1c2798597095a 0x8ce0d080a083fb 0xc7c02582e5006e) (w 0x2bc3738079032a 0x71424f80d303fa 0x18c1cf8363028a 0x66c4a8878683fb)) (q (w 0x1b9c03c819500b2 0x13c4334424f815e 0x13bc127828d8aae 0xd8c24f87470b2e) (w 0x1b144948300849f 0x3b407781d0852b 0x44c27781c30cd2 0x1d1c2ab859709e2))) (q (q (w 0xa32076c49f01a6 0x7f412780ed0dce 0x71424f80d30e8e 0x18c1cf8363028a) (w 0x2dc2e040ed815e 0x16ac2d985a30b72 0xd0432141c38b52 0x1bc14a82230d1a)) (q (w 0x13c40cc81c3031a 0x1b9c27987350aae 0x127c06987470692 0x18c1b18145038a) (w 0x7f605780ed0126 0x6ac0cc80c70385 0x6663a3855709e2 0xc7c025895105c9)))) (q (q (q (w 0x664025c079032a 0x71424f80d303fa 0x18c1cf8363028a 0x2bc0768093030e) (w 0xaac09882928333 0x6ae05781870452 0x12e05786e70095 0x61c02581ab0331)) (q (w 0x18c1b1839f01da 0x666072833281db 0x3943a3826d001d 0x127c06080d30332) (w 0x18c0768145038a 0x6660728062801f 0x21408986630bfd 0x1d1c0cc86070b2e))) (q (q (w 0x71424f80c101a6 0x5aa0ccc0ed028a 0x3bc23387e50fae 0x77c1b0826b088a) (w 0xcbc19680a5003e 0xd1c19182d90662 0x7141cf839b0182 0x1b9c076841b028a)) (q (w 0x61c0318363001e 0x17fa007c0af0332 0x5e40f781130cde 0x15bc296826b0a0a) (w 0x3c033802303fe 0x127c1cd80c101a6 0x18c0768145038a 0xdc2007c1990126)))))) (q (q (q (q (q (w 0x204200fc2df063a 0x7c19180550102 0x156060800f01c6 0x17fc37d82190781) (w 0x65c0c0872900ce 0x34c2b5855d035a 0x6e40db871907a6 0x15bc2798735036a)) (q (w 0x15419083610072 0x38c00980c101c2 0x12fa031c747001e 0x1a2c321868f0446) (w 0x3be34680ed8b62 0x13cc26d87350c5e 0x666408800e828b 0x1d1c0df82310289))) (q (q (w 0x3c0c88198828b 0x128c18187168333 0x4ac060833b0a9a 0xd2409f813d0e8e) (w 0x6640bd8063068e 0x4ae00780e1001e 0xa400984a3037d 0x4f409582e7073e)) (q (w 0x34c3a38199027e 0x4ae00780c106b6 0xbda0ccc747037d 0xe7c014837105b6) (w 0x6ae09580298182 0xd840d880e30be9 0x3c09580c1038b 0x136c30d857283fb)))) (q (q (q (w 0x7fe24f80810e8e 0x117c2e5872b0c5d 0x7fc289868f0f16 0x13ec26287110ae2) (w 0xd1c1a48747093e 0x4ac03181ab0102 0x192031c0d3001e 0x34c03181fd01d2)) (q (w 0x184c00780c106b6 0x61c28040638256 0x3a6007808100c6 0x3c06080230389) (w 0x15401483470102 0x5ec0c84029801e 0x6fc0094055801e 0x4fc173839f124a))) (q (q (w 0x1d1c02a8181068e 0x61c007835b01a6 0x60202ac02900c6 0xa402a834307a6) (w 0xa60318187001e 0x1c642c986e710f5 0x15dc074841b06c2 0x18c0c38029067e)) (q (w 0x38405780c1001e 0xd6c0324029801e 0x3c014861301c6 0x26a007c0d30182) (w 0xae423d819d0262 0x3c20d864f0a4a 0x15605781848053 0x3aa031c0810c35))))) (q (q (q (q (w 0x1062014c0030052 0x6740b180f50556 0x106c1d0406580b6 0xef436a80650262) (w 0x3ac007802901e6 0x11da014c0af0006 0x8341804065815e 0x3940db409b92c6)) (q (w 0x3ce14c892481d3 0x1b52095c0af05c9 0x2bc1d1417b815e 0x36057800c830b) (w 0x1a005c0af0015 0x2bc3674007815e 0x6ae05787e28323 0xe720dfc0af077d))) (q (q (w 0x2bc2c441c5815e 0x7fe057887683fb 0x21ba106c0af060d 0x2bc3f94231815e) (w 0x76605781d8849f 0x8fa135c0af1181 0x2bc475423f815e 0xa36057831284db)) (q (w 0x2d2149c0af0dcd 0x2bc17e40b5815e 0xa6605783ec852b 0x140a15fc0af0d01) (w 0x2bc1ba42c3815e 0x976057825c85b7 0x1432057c0af0961 0x147216ec29f0226)))) (q (q (q (w 0x4bc0b342df8732 0x12642b442e18356 0xb4416686590892 0x18a432f865b0576) (w 0xb360d083c08577 0x161c25d84c90d89 0xb46262854f082a 0xaec1f183e10f85)) (q (w 0xb961ea892485c7 0x11aa178c74709f5 0x119a17ec46f06b6 0x158430f430388de) (w 0x19bc09a88e10d62 0x1d8416380b50432 0x2d631b82ab033a 0xc1e0a081430a61))) (q (q (w 0xc4e061841b0175 0x19b406d88d10b2d 0x17cc0a081130626 0xc4e3a386370272) (w 0x17cc18ec18b0d1d 0x4e4189831f8bae 0x37c1064313825e 0x1d72196c3130647)) (q (w 0xcce189833181ba 0x1ae15d806b0655 0x4440ee820711c9 0xdc05380a1107a) (w 0x32c03585bb0336 0xeb4033871f0356 0x12b42cb84f10692 0x18642ab84db0976)))))))))) (q (q (q (q (w 0x249432683df0d3e 0x1ae3a385f3037e 0x1aa050c0370e79 0x1a3c19985f301b6) (w 0xdbc18983d90f3a 0x1ae31b832d0cda 0xe241fd83431135 0xc4c1ec83dd0f3a)) (q (w 0xd840bf419b86de 0x24002819b08d2 0x1ac0c3831306de 0x63405085ba8337) (w 0x6ac34781bf0196 0x61c0cd85f3063e 0xc4c1ec879d00d6 0x97c234406b86de))) (q (q (w 0x67c27f8111017e 0x762050c0370196 0x3f438e88e500ba 0x66e0cf827b0502) (w 0x1bea0eec2d708d1 0xa8c0d984570f46 0x1cec19482770956 0x2594270858d0e42)) (q (w 0x11bc10c84b90a0e 0x90415782650582 0x66c14680bf03ba 0x2ac06580370142) (w 0x1b0c1ef869f0c32 0x1d1c15d819f0d8a 0x16ec0c6856a806f 0xfd40d588d1006e)))) (q (q (q (w 0xdbc18983d90f3a 0x19b42f980db0c9a 0x1d1c19688c50d1e 0x1ea436c861c806f) (w 0x1a3c01b85d7063e 0xdbc18983d907be 0x17cc06d86c30c9a 0x131201bc32d0cda)) (q (w 0x18742a7874711a2 0xdbc18983d907be 0xcb434786c30cda 0x1d3401b40a180d6) (w 0x18dc03580a1030e 0xc4c00480050cc6 0xa0413d88e4806f 0x44c47d84f480d7))) (q (w 0x19341528037129e 0x175c00284750d8a 0x1b12050c331024a 0x23842cb40ab87ca) (w 0x4963a3866d01b6 0x4441ae803511c9 0x19b850a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1728663),(9,1753174),(13,7261360160768999016161786257309768),(15,963886332492996754),(18,1368207),(19,118761685377159),(20,711655062921953419),(22,12987016787981905428497),(24,6789163015433138372743),(27,14698045552),(28,1458299),(37,954871983392301195),(41,103366643826827),(42,12550643866),(43,16644006008),(49,10671595659),(50,103915124400267),(52,1117016966831947911),(53,12416548976),(54,544759209185919669107931881612),(61,10671497351),(66,409860003831472150),(71,777492843671939862523988639803),(72,121510397894811),(73,442401),(74,4612122917624391122976),(77,1360114028118269969),(78,1117014217717088434),(80,10671513712),(81,120407194837142),(85,61579161477211),(87,124259512541370),(88,19949416080169151672434694),(90,968376734759125104),(91,170161456479582186305375655897496398610463),(93,124259512541362),(99,4501514517371563532305),(104,121508719665298),(107,93694961032858202682998803),(115,118761685508243),(116,968369037775093898),(118,11142671169223278723127),(119,1360189351711735863),(121,1482875),(122,990878240020267148),(123,648576622605361174),(124,102816149667997),(125,65591900280287259140407436),(128,126035128817742714512039967),(134,12987016787981905887309),(141,68725584125981),(146,65894352879894234692575258),(147,5829828732011913723937),(148,14362001441),(149,14228750536),(155,106390084357094681826557981),(162,33566779778325057683725753952575422486),(164,4462669911486872350414054800654482),(165,7822338331537795268742),(166,4462669911486872350414054800588938),(167,37783433390988083753353278),(169,65289668897444495090655367),(172,62871116281940435107168392),(175,14631256187),(176,1117014217717129394),(185,10551816850933027127318),(186,10551816850933027127310),(187,10551816850933027094542),(188,549456198714441742),(189,14564384972),(190,12987070831177367224352),(194,968389382297403539),(196,1116979578671136801),(200,14832836817),(201,279803768724101750517011718158),(202,954874184965693579),(204,549486988798509078),(205,75263602039157615423004784),(209,30238918754318),(213,121510733349021),(214,94018043199622),(215,98416089710726),(216,124804368777350),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(223,16711885004),(224,106394622359732250525491232),(225,460557220445182083744338796560),(226,986403230916870298),(227,23757373539),(231,1376423),(232,7674566196924947456136),(236,547222696003834850093854457992),(237,120409074057373),(238,1117012018693832882),(241,136905573990600),(242,128102769434758),(244,1121499673456427156),(248,102815948316811),(249,11544125578),(251,11585104777371481120794),(253,767579346952291064972172247055),(254,98968060395688),(255,8043591158639566749789),(256,14630740007),(260,11585118287072999202845),(261,7969768146949297545351),(262,120410952908950),(263,11142671169220258349070),(267,123314123386405015691821122),(276,86871888756769),(280,98967590625448),(281,936828446616682632),(282,12550840499),(283,12148170899),(284,124259243876499),(285,5313216294808537260054),(286,5829819698420956528671),(287,517514552912656481250752692360),(294,8043618172539877081231),(295,986399382491603098),(296,127243722429311588778786836),(297,460560848034338199270186016790),(300,124259512541365),(301,12148146336),(302,12416549003),(303,136355885252793),(309,65893357062023359596052636),(310,98967926169768),(318,136901748498592),(319,1121530463204868277),(326,8154379716069413798036),(327,11585104750433446281242),(328,11585104750433446215706),(329,14228791441),(330,12416548999),(332,120409946300555),(342,102816485187731),(346,11585118260682304167978),(347,16712114357),(348,15168323762),(349,67),(350,14020088509750865256508),(351,103915124400275),(353,103366106898592),(357,1007670),(358,16711549073),(359,26296202859679909463449626),(360,539785382959374379688978268192),(362,16712114389),(363,136355885293748),(365,7933018773990558294152),(366,851265549912334395),(367,119311173214342),(368,66196068168295132548989075),(369,307044494512783751117506412596),(370,1204347),(373,1468220762355195910),(374,1468229558448218118),(375,34155991687202664043823118),(376,3440762),(377,14430052487),(382,124256760275027),(384,1360149212691685393),(385,15168061557),(386,118211527385238),(387,986391133134307440),(394,37783396411922196894187582),(397,32040223946946570214768650),(398,61574866001949),(401,120410952908947),(403,7932928700348072337544),(410,54408008319310177917214753),(411,119859250684000),(422,842259452384034928),(424,4501487493026295562282),(431,1522266157712302098),(432,98416425255046),(435,14698586323),(436,14698602707),(438,14430134419),(439,14698569875),(444,981886980864598043),(445,136904366006482),(450,549497982371119130),(451,119857371635742),(453,6862891436133170233377),(455,309514329630169992153807454239),(456,1540279456911474758),(457,1540279456911474710),(458,1540279456911376406),(459,1540278906820018198),(464,124258908323986),(475,297135835857889432578000748610),(480,16711549088),(481,702640713821331489),(484,12765561280206010277919),(485,995409880146993294),(487,99516406693921),(488,14832722075),(491,8117553796212875042955),(500,126037084298715317290639386),(501,123315045737123898500644930),(503,122408351372412926619615298),(504,7674638254518985408652),(508,14832845001),(510,4612208489316584243260),(511,8389615718),(512,240188175866973202366140203030),(513,14430150806),(514,12765709898993713274909),(515,26599578080272879938953242),(519,1585320401323098192),(520,1585320401323098144),(521,1585320401323032608),(523,23757406307),(525,227),(532,128107803238554),(535,981870486713802783),(536,36876702047209025519992864),(541,13577312604388663763017),(544,16644907208),(545,16644907176),(549,4612194984015730008106),(551,1927609368179515454),(553,13577366650333038387277),(555,277331515939561726010775109666),(557,1657386792527921232),(558,1657386792527921200),(560,4501514517922997321776),(561,16443400371),(563,16376414386),(564,16376283314),(565,134155586912434),(566,16643866729),(570,842260551895662704),(572,16443416757),(573,102816350814342),(574,1693419988130136120),(576,102266997989522),(580,1693419988130267224),(581,1693419987324829752),(582,14020088513050138345532),(586,1540347076943732758),(587,1360189350234947598),(590,102265051373596),(591,1785979),(595,4237311749177358838688117838567301463753162818),(596,14020088513050675347516),(597,14020088513050675216444),(598,4501284794756294164494),(599,87420369428513),(601,31133049836269896642846737),(602,986362543549980761),(603,120410953302170),(604,28455157822),(605,4501442453732426498080),(606,37783433390990833203511358),(607,11142315362309506523184),(608,136354610184402),(609,240186966941153587736965496854),(610,27716960318),(611,16711647392),(612,8043428996612623147089),(613,14499438098204019736582),(614,14315123789751604543522),(615,120410952876167),(616,53199119357155448965939335),(617,15089733908562725388294),(618,15089887040847405711394),(619,103375627981416422011224082),(620,3481969),(621,4501442453731889627168),(622,3547451),(623,4501550546720553156664),(624,4501550553317622923320),(626,12550840474),(627,3416349),(628,3383583),(631,8043618172539943247899),(632,3514655),(633,28992028734),(634,549472143847800858),(635,101716705247334),(638,10671595667),(639,7969898749689358090385),(642,549495783079362574),(643,27918286910),(644,549473242621231142),(645,14315123807345938333762),(646,549497982438301722),(647,3187043),(648,118207567044679),(649,786471),(650,128107467563142),(651,3547447),(653,3350841),(654,119311374540934),(655,986400482137440410),(656,87971601760391),(657,711649014735487006),(659,98967590600828),(660,981886976972283931),(661,14942313105852063088706),(662,80273610948710),(663,56826413324833400558870668),(664,80273610948720),(666,1121523865061097589),(668,3187027),(670,3383639),(671,43525830971101129900277792),(672,3514711),(673,986376289995956359),(675,3383643),(676,4612194984014522073136),(677,3514715),(680,14630740070),(683,28723593278),(684,986403780672577675),(689,3449191),(691,3416427),(693,4442229025607632282930206568874006),(694,66497856833787026402918545),(695,80273610948714),(697,14631010397),(700,12148015248),(701,549471593488007194),(702,10551929453568162258970),(704,3449209),(705,986374640459890742),(707,4612122917624927993888),(710,4612235521360850026558),(713,15168348338),(714,6789122477538799657095),(715,4501284794756294197270),(716,1099002568523825364),(717,120960977182867),(718,86441553801710807428620317),(722,4501442451532866371616),(726,119857371389982),(734,414381198463688733),(740,8080511661237051899962),(742,37783433377476734779637820),(748,136354609922226),(749,14429708442),(751,53801811073250623320719386),(754,7969714097156363714695),(767,837749804301860922),(768,29319808829440772280672285),(769,86867861184527),(771,981864992377716826),(773,118211594076303),(775,11879669898),(779,206716307021912),(782,12987052816778924843040),(783,549495783079411726),(784,102264246067216),(786,102815075917971),(789,12617851025),(796,15167873171),(799,16711417917),(803,837768498281513018),(807,1017932277471658170),(810,986376289995858026),(814,4501419935184131178522),(816,80273610948731),(817,102814673092742),(818,136903896260743),(823,102815746990234),(824,37783433305408693367734301),(825,36876702119275416187813944),(834,981886981669904411),(840,711654510145839137),(841,63475173120163953171218488),(850,936845490858893452),(870,79172421287985),(872,4612208498113751007292),(880,79171683098705),(881,711647912471961630),(884,3547423),(886,12617969311018801094687),(887,981870488190722141),(889,10738720903),(891,120960977617035),(892,62871706577752443885592712),(893,1360145915297792014),(895,517290349550174368700384506403120398827554),(898,134704738697353),(899,103914385932346),(901,118208238706830),(903,3514721),(904,3449143),(905,166030215610382),(906,136903694557344),(907,80273610948732),(908,80273610948704),(909,2535600817311215543840439949131810),(916,986391134678106271),(920,80273610948662),(922,3547439),(923,136353803870262),(925,3416445),(927,136905573982392),(929,102815075917963),(931,63),(934,120407261962387),(936,13208413754460270542886),(937,810742502202261534),(945,8080646800016091431062),(946,14630469671),(948,2028404386284037923462673126735878),(949,837748149664858128),(950,11142315339769518014478),(951,55616786528940122130481286),(952,7969898751338625532039),(953,13577348635934461796369),(954,136900540366993),(955,837755298839748666),(956,14020088508102268911676),(958,13577366650333239574576),(961,10737918001),(962,118211594076295),(966,102266595180690),(970,13577920650814249771098),(972,79168461332495),(974,120410617782426),(977,14942159955973921456143),(978,12617973917),(982,10671538321),(983,102816686415900),(984,12349415569),(988,12550865053),(990,5866722220709424185450),(994,118207567044691),(996,136905573966008),(997,102816283861146),(998,806232304901111955),(999,10551929453568162258958),(1000,118761685926047),(1001,8597155617034575544470),(1002,102816686710944),(1007,118761684885527),(1008,12987232976158591819806),(1010,16712007896),(1014,53199119357155448965939336),(1015,13097638680886774136866),(1016,87971601793169),(1018,435806883542358030672054009992),(1019,6789199049178630766740),(1020,13356005721448725102651),(1023,136354006221005),(1024,103916332540050),(1025,7379494858986439647366),(1027,117570471175457090184601610),(1028,111611974123661),(1034,123615100291544634567647238),(1038,120960977551507),(1039,11812544671),(1041,12617949344),(1042,101167217762461),(1044,8117414157133615882380),(1045,80274080784438),(1047,101166882218129),(1051,111227005084638763425333278),(1053,972888030498160785),(1057,102265185591326),(1059,810742502202245148),(1060,851272699154243614),(1062,16711639197),(1063,896308694488260742),(1064,702593981086949403),(1067,86871888592929),(1072,124806650757288),(1074,936859786657513607),(1075,86871082672158),(1077,103916399476766),(1078,98967590600810),(1081,117570471193471488694116358),(1082,12482691115),(1084,98967590600800),(1088,6641602578039986987039),(1091,103365905481785),(1092,103365905473681),(1093,1007712),(1094,14630740064),(1096,87971601793159),(1099,539805937133561809179447034001),(1101,120407194837134),(1102,103365704155281),(1107,106390084321065885076029457),(1109,1121483728926941286),(1110,936845489248239752),(1112,1482909),(1115,56826044448500371395133588),(1116,11812470841),(1117,12617777201),(1118,9664684048),(1121,103366643826860),(1122,136353804058713),(1123,981870488190181403),(1127,981886983952621703),(1130,8080633258976881098892),(1131,6789217058629136597128),(1132,842259452384034912),(1135,1007728),(1136,14630740080),(1137,842274296999182481),(1138,98967590600816),(1139,5866771765803084726378),(1140,119853881761885),(1142,6862891410292029530143),(1146,12483256426),(1147,12483256427),(1151,10604208158),(1152,119856432111632),(1154,9664462897),(1156,102815948341393),(1158,119859250683958),(1159,981883686357368922),(1160,103365704147089),(1163,85769423954013),(1167,101166680875153),(1169,981888633891168346),(1170,1523835),(1173,842274297200484497),(1175,103915124400234),(1179,986376289995858059),(1180,120407194779787),(1181,120409073991837),(1182,851274898848587872),(1184,12483256416),(1187,12550660253),(1188,8043618165941666365563),(1189,6789108966739850436744),(1190,6936682921528617214092),(1196,9663995920),(1198,94018781454477),(1200,8043429002110180794399),(1201,917543),(1202,36876702047211774768971838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573315,get4 s2573315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafc472823703d1 0x7a411386a483d3 0x66c0df805f06aa 0x175c142891f0196) (w 0x61c0c6818b0b76 0x18dc3478037024a 0x772092c0a10be6 0x252c08880c1017e)) (q (w 0x6f40ce80cb006a 0x153c0be86c48337 0x16ec0c6857d09d2 0x42c3ff870483d3) (w 0x11e444b80bd1296 0xafc472823704ca 0x67406581e90336 0x49446286010bae))) (q (q (w 0x18dc01b867f0d1e 0x7a605085f30cda 0x1dbc16080bd116d 0x7a40dd891f0562) (w 0x175c0ce80cb000a 0x1a3c09288c50c02 0x19b431b80370cfe 0xb8a0ddc0a10be6)) (q (w 0x11f4208817d048e 0x13a417d85810a9e 0x101c26182cf09da 0x5f63a380db0afa) (w 0x58c06180c50139 0x6342dd805d02d6 0x9ec03582bf02fa 0x6740dd82730502)))) (q (q (q (w 0x175c06586c30d3e 0x1a3c09288c50c02 0x19b431b80370cfe 0x1a3a04ec0a10be6) (w 0x49601b867f0156 0xdc47084bb0d1d 0x115a092c1250e8e 0xa8c13b8219097e)) (q (w 0x163412082c10e6a 0x97c27983fd09c2 0x11a4358846f05ae 0x14bc0b1864d0186) (w 0x1b0c47086370c32 0x19fc05583250806 0x16ec02f86c5006e 0x37c1d2817b031a))) (q (q (w 0x175c065809d06da 0x1a3c05085f30316 0x2ae3a38125030e 0xac415f806b0335) (w 0x62c2dd85d70156 0x2842f98125031a 0x37c1d2406b8d1e 0xdb403583ab0143)) (q (w 0xef4050406b813a 0x1ae04e836d00d6 0x84a04ec7470429 0x1d1c10840ab8e8e) (w 0x5ce3a38172824b 0x5d20bbc74702ed 0x1d1c13741758e8e 0x66e3a3827082fb))))) (q (q (q (q (w 0x12ea0ddc7470959 0x1d1c2c341e98e8e 0x84e3a384c48423 0x141a10ac74709e5) (w 0x1d1c2ab42378e8e 0x91e3a384b88483 0x134a000c2bb0001 0xaec295426f8576)) (q (w 0xb8e15d850a84e3 0x165a17dc2bb0995 0xaec38d43138e8e 0xcae15d8814863f) (w 0x136a196c7470b49 0x1d1c20043318e8e 0xcee15d83ee8667 0x177a19ec7470b19))) (q (q (w 0xaec1f543418e8e 0xd663a385488687 0x201a1aec2bb0f45 0xaec3b443638576) (w 0xdc615d887286cb 0xff21bac7470a11 0xaec25343818e8e 0x2c615d80b08707)) (q (w 0x12f21ccc7470ce5 0x1d1c26f439b8e8e 0xe7e3a38670873b 0xbba1d1c7470cb9) (w 0x1d1c4b242ef8e8e 0x83e3a3820e877f 0x1b421dbc2bb076d 0xaec10b43c78e8e)))) (q (q (q (w 0xd463a38350842f 0x15aa1e6c747089d 0x1d1c1c743d38e8e 0x35e3a380d6871f) (w 0x14fa0c9c7470325 0x1d1c0a743d58e8e 0xc563a38314829f 0x2da1f0c74708c1)) (q (w 0x94a05bc2bb0e8e 0x1d1c21842538e8e 0x2563a380948577 0x1a4a1f1c7470b99) (w 0x1d1c3b643eb8e8e 0x70e3a381c287db 0x5f2168c74705a1 0x18dc4b182150a2e))) (q (q (w 0x1ac3e588c687df 0x14c423d80bd006e 0x231c18e8312806f 0xdc00480290bae) (w 0x1ae47080d302da 0x1ac1b483210ab1 0xde07185f3006e 0xe8a035c3070419)) (q (w 0xc1e33f88c70dde 0xc1c0c587c503d1 0x1542eb831d8dde 0xdc03588e10d1e) (w 0x175c18e868e87eb 0x1ac47083f5069a 0x176c2f94037806e 0xdc2f9406b806e)))))) (q (q (q (q (q (w 0x133c01bc06b08ea 0x14001814701ca 0xda002c16d006e 0x73c015406b81ca) (w 0xbc31582f500fa 0x1ac01b82ab016a 0x65c3794005800a 0xdc00285f30057)) (q (w 0xd6c02a8306800b 0x176c2f988e10f0a 0xdc072868f000a 0x1ac072820c80d7) (w 0x13ba002c037000a 0x24014403782da 0x19c03c820e8053 0x18bc01685a680d7))) (q (q (w 0x70c2d041478c6e 0x6441a341c38b76 0x8f42f441cf8a3a 0x1f3c0fd8144841b) (w 0xcc4371857d01b6 0x13c43878517028e 0x123a0a2c241042a 0x7041a381e30612)) (q (w 0x78e209861d0692 0x1cdc1d880db0bed 0x14541c88397091e 0x17da11ec01305ce) (w 0x17cc2d085ef0ee6 0x15f40fd87ce860f 0x123c18380db124a 0xd1c0e282cb061e)))) (q (q (q (w 0x145c29e84d9047a 0x156c2a785550dd2 0x51401c846303c6 0xda400981cf041a) (w 0xf6c1ef835b0006 0xc841ee800f1272 0x219c3718836828b 0x7160c685f30be2)) (q (w 0x1a3c2f480c70d15 0x84c0e18571038a 0x24c1148055124a 0xf740078939028a) (w 0x74428f40558642 0xbdc18582d90526 0xd9c0ca84b70006 0x516190805507ba))) (q (q (w 0xf6c0a2819f07f5 0x12dc00182f705b2 0x1541ee8367032a 0x5161a280558642) (w 0x1884421818d1281 0x6ac19f831683a3 0xa04158844302d2 0x3ac087828504ba)) (q (w 0x1e411480090006 0x61c02a80450102 0x3fc3d24145828a 0x78e01d806502c6) (w 0x15e4337878d0bb1 0x78c0a281bf0836 0x24114829905b2 0x204022804f00f2))))) (q (q (q (q (w 0xc8425b818700aa 0x3dc11d81ba808b 0x219c04d895881ef 0x1ae040807900d6) (w 0x125a04dc321096d 0x19c10a873500d6 0xf8a035c92500aa 0x18f431b86350596)) (q (w 0x3dc14d80db053e 0x15403c804f00ce 0xf7c04d8013008a 0x13e190806b07b6) (w 0x23fc035c6e30661 0x20403c804f0bd2 0xf6c1ef804500aa 0x1e640ba40458642))) (q (q (w 0x90412984f101b6 0x44c0578013124a 0x106c02281430266 0xbdc1858232809f) (w 0xe841b38293032a 0xc840048003015e 0x106c0278047009a 0x135a027c0450286)) (q (w 0xd9429c82e9002a 0x15041108013099a 0x2bc122822f03f2 0x1434120850506ea) (w 0x17cc0f781cd0af6 0x17c42f785e31086 0xf142f085eb0bba 0x65411440558836)))) (q (q (q (w 0x164c1ad819905ce 0x1e3406d80390742 0xc8400480af0026 0x24c0c3841b0266) (w 0x50c09e8055009e 0x11601f80450226 0x13d2027c48108d1 0x171c313863d054a)) (q (w 0xda41ec405590ea 0x20611c80ae80f3 0x894293829511ad 0xbc02f809f044e) (w 0x1a5442b818d0b82 0xbcc09585f9030e 0x130204dc4030e2e 0xdb41d283bd0836))) (q (q (w 0x182a04dc4030136 0x1f42e040f786da 0x3dc38b8695031a 0x1d4204dc5f90136) (w 0x117207bc3990a22 0x84c1ba8571085a 0x16ec0c685f2827b 0xa1c0df8110828b)) (q (w 0x66647685e2832b 0xe8a0dfc3990be5 0x7b41b241e386b6 0x137414784f503d6) (w 0x247c49e41fb842a 0x95c02942338582 0x14e157805902c6 0x6d202cc2fb0a65))))))) (q (q (q (q (q (q (w 0x5e211cc0e50052 0xd540bd423b86c6 0x43c068815b00da 0xc9c11c810702aa) (w 0x89c31580350502 0xc140a5406d830e 0x29c12e829500be 0x3fc07887ed013e)) (q (w 0x29e1608149019e 0x5a413d805d0a4d 0xac429340d18582 0x37c04d40f1855e) (w 0x29a04dc24d009a 0x149c04d805d1052 0x3c416080d104f6 0x29a04dc18700da))) (q (q (w 0x5a40a68829009a 0x9ec48780d180ba 0x3420a5c9230582 0x8cc13d88790562) (w 0x61c04d814b07ca 0x9a04dc3df00da 0x1740db816b0206 0x52e43080ae81a3)) (q (w 0x4bc160827b01a2 0x9ec0a542338266 0x8f426881b6847b 0x1b409781330466) (w 0x61c160809b07be 0x8ce04d83df00f2 0x8f615782b10295 0x26e036809b0466)))) (q (q (q (w 0x52a119c06d0479 0x8cc160827b00da 0x6ac068423d830e 0x6dc01782f30fda) (w 0x3fc18280a881a3 0x4cc0b481630356 0x8f402e80d10052 0x3460c382330582)) (q (w 0x32c17083bb1075 0x61c11980d101be 0x31408283a481a3 0x1740a6894d03b2) (w 0x2406f80cb001a 0x225c12683f08013 0xdfc095829300be 0x5360a483a509fe))) (q (q (w 0x5ec08281910df1 0x2a20a4c149029a 0x5760ae814d8526 0x1764126856d10c1) (w 0x33c07f815d014e 0x2424082850292 0x193a053c2c104f6 0x148c0d8812303c6)) (q (w 0x3f430385ff1292 0x2405380e50052 0x1b40c382c104f6 0xe82004c0d10136) (w 0xaf207ec861001e 0xf242a3858b0606 0x11aa0a4c64710c2 0xd6c1d283bd05ae))))) (q (q (q (q (w 0x218443c80fd0292 0xafc491880101e2 0xa7c15782b11092 0x1b404d80d10012) (w 0xa5a004c18701f2 0x26e112826d03fa 0x14a068c0e50b29 0x33406881b90262)) (q (w 0x1b40c3809b04f6 0xab400640538012 0x24112806d00a6 0x58c20d863880a7) (w 0x26606683270132 0x12c20d82df0741 0x6e4014810b0772 0x9ec06680d10132))) (q (q (w 0x218426385d88097 0x61c029804b03fa 0x12e004822500da 0xf940a4835b0571) (w 0x218443c814b121e 0x212415f880101e2 0x12c14f82ab055e 0x260368009044a)) (q (w 0x211c3a9818b10f1 0x3dc069817c8097 0x22740254053839a 0x1b600481870c56) (w 0x11a440080c30645 0x179c255836908de 0xa7c109811b0b16 0x210c0cc809987e6)))) (q (q (q (w 0x17a403682a910ae 0xaca04dc0090b86 0x1b4004809b10d6 0x346348868c8137) (w 0x215c4a080b70d19 0x190c34386090126 0x3c634780090136 0x13741ef808f0ae5)) (q (w 0x34410a83e3078e 0x66414f8857093a 0x24078818b0bae 0x1ec2047c09b00da) (w 0xaa4025809b8502 0x1b60368009011e 0x8dc1b48101085d 0x23e42b819908d2))) (q (q (w 0x17a42e180990bc5 0x11a41b486748133 0x190c08b823707d2 0xa7c04c808f0b9e) (w 0x1b4131825510ae 0x1b413d82c50012 0x62c421408f830e 0x24047849d1282)) (q (w 0x61c036827b0faa 0x13341b8823a8013 0x7b40f581c90396 0x85439a80ab013a) (w 0x23e00483ce80db 0x39414a8031000d 0x37c01481268063 0x212204cc0090452)))))) (q (q (q (q (q (w 0x8a415882811102 0x233c10380f88157 0x77c16040df8062 0x612078c281020e) (w 0x3403082db109e 0x26409380c501e2 0x59c0b5804701be 0x23c0048229030e)) (q (w 0xa040ef82c8808f 0x8a402382bf01bf 0x5e2078c1870012 0x16c40fd806f01b2) (w 0xd0207bc5e90c86 0xa7c2fc85e70b5a 0x170408085ae81f3 0x3dc07c818d0b52))) (q (q (w 0x84c11b857f0c2e 0x62402d81650226 0x42c1d583bd02f6 0x2004032825d03a6) (w 0xa7c04980f1024e 0xc404c82ab02be 0x2411480470562 0x41a02dc187011e)) (q (w 0xc404c805b0156 0x8a40c380470562 0x49a023c08f0012 0x16e1148133025e) (w 0x16c07a8809049d 0x2ac3b781070076 0x61c15880310132 0x11c04780090452)))) (q (q (q (w 0x843b1812a8077 0x1840bd81090066 0x5ac02d80e50062 0x61c023803b02ce) (w 0xce04780090452 0xee1dd80e50ee1 0x264084830b074d 0x61c0d583bb0076)) (q (w 0xee01980090452 0x61c1fc80df0079 0xf601d80330012 0xcdc34783990d15) (w 0xeac139803b11b2 0xce40b182850312 0x8a4019810902f6 0x26401e81070156))) (q (q (w 0x11e004808f030e 0xe642a786e1081d 0x5141ef849f0426 0xa141d58189008e) (w 0xf4083810904e6 0xcc00481870132 0xe8c33d403d8076 0x41c24f82730732)) (q (w 0x44c1ef83cb003a 0x39417a83a70756 0xe9c1d4835b0322 0x2d40c480e505ea) (w 0x81c0b188cf109a 0x23c01882b10076 0x241148033030e 0xc415882c7007a))))) (q (q (q (q (w 0x241148187007a 0x2c093401d811e 0x6342fc400b800e 0x1f4a018c6950b82) (w 0xef43f282850472 0xe9c01081e48067 0xa40744021821e 0x1f94019800b0042)) (q (w 0x23c0c383bd050a 0x24114801d0196 0x8607280988017 0x8b423982a104a1) (w 0x190c03682f104ea 0x1bc30486870bd2 0xce0e281c28053 0xcc2f480290b61))) (q (q (w 0x62410c82130ae2 0xcec0d9402983a2 0x1ee401482c88067 0x2c0648093030e) (w 0xa600e80090452 0x16e201dc18d060d 0xf624c88ff031a 0x158c029803b0b6d)) (q (w 0x85417885710a2e 0x5140c4803d0426 0xa4139800b0126 0x1b341ac400b8012) (w 0x2c34780090d1a 0x19d424d861e8077 0xbd43458127008a 0x16c40498089011a)))) (q (q (q (w 0x8a4065800b074e 0x7401481030012 0x24018803b0042 0x207c14087f68013) (w 0x1c2a005c0b9001a 0x6bc2ec400d80fe 0x38c290401d8362 0x1e940aa876e8043)) (q (w 0x97c0f1846a8053 0x126c1f28029050a 0x1c6405d890f066a 0x6c438b81af036a) (w 0x44c385804d0016 0x38c00684030bb6 0x2e0c380090042 0x30c07383bd03b9))) (q (q (w 0x8400581b706da 0x176c0c3870b009a 0x12bc401400b8012 0x98408581070776) (w 0x61c385825b058a 0x9ec0de800901c6 0x7e424640098016 0x116c22e81b30816)) (q (w 0x11c4229831f04e2 0xefc252845a8017 0x9d4244800b069e 0x1cec2b8857f04ee) (w 0xec411b8213073a 0x251c49b83c28017 0x18ac118400d830e 0xaac33781f10b72)))))))) (q (q (q (q (q (q (q (w 0x342f880d1031a 0xa4c456400d8286 0x2574017860f11aa 0xaac09a85b90536) (w 0x61c2f880d1031a 0x127c079800d0ade 0x2242010c2e5124a 0x342b78021027e)) (q (w 0x127c49282e5030e 0x4e43e6400d81e6 0x2f411f40218f1a 0x3aa014c0cb1296) (w 0xa4a01dc0230f7a 0xa401d8107019e 0xd4004809f0152 0xabc4368281044e))) (q (q (w 0x11a2014c1870562 0x564186812b06fa 0xaac00488010076 0xac4157886d044e) (w 0x2fc0608468807b 0x41c0ca82d7007a 0xa40ad805f0222 0xac44368281006a)) (q (w 0x21b2014c187055e 0xa4315805d1162 0xee01d80fa806b 0x41c0178097039d) (w 0x3aa01dc3d10076 0x247c105810b11ce 0xf40c8803a807b 0x21b4066894d02d6)))) (q (q (q (w 0x240c3891f0582 0xee01a80290c56 0xf60c881051159 0x2940a9804d0add) (w 0x13e098804e808f 0x15bc01785e50fd9 0x160423e846f009e 0x11c1a4840f0aa6)) (q (w 0x5ac1ef8091007a 0x9cc01a8187129a 0x4a414286bd0762 0x9ec43682250012) (w 0xf6014862b0076 0xf406780ff0299 0xec13d886d044a 0xd4014862b030e))) (q (q (w 0x24414281608077 0xadc132403d929a 0xa34085886d0ffe 0x30c05e803d123e) (w 0xec0658829129a 0x61c014862b006a 0x12541eb40298012 0x28c2b780d300a2)) (q (w 0xf7c474889b0a86 0x4a435c8353081e 0x34120870f0a82 0x6342f884fd0012) (w 0xd601485b9030e 0xa7c0f085350955 0x1af41e082c5125e 0xd41d583b10812))))) (q (q (q (q (w 0x1cec09481870d7e 0xd60068009046e 0x103c35f84730065 0x1ae41a9843d087e) (w 0xec423e839d03ea 0xa0413d86bd10da 0x15fc01a8273050a 0x16e412082130e1e)) (q (w 0x4a434d86150052 0xc6a014c009001a 0xddc207810d069e 0xe8c2de83810e1e) (w 0x3434d86b90482 0xfc32a867d07ce 0x63c2dc86bf054a 0xa42ea81870d22))) (q (q (w 0x604089813b0c96 0x16e4348818700ee 0xce01485d5031e 0xcc2b780dd0f59) (w 0x1a440c785b900f6 0x9fa019c0290baa 0xf84436843704c6 0x86411282c50d72)) (q (w 0x1af414282cd0eea 0xcc1d5840d0762 0xa42ea818f0b72 0x61c0048129001a) (w 0x1d34022856e801b 0x340f486f311d2 0x3c0c14029832e 0x1c54131886c8067)))) (q (q (q (w 0x15ba01ac2c50926 0xd201dc04d018a 0xa141e082c5040a 0x9c01d4035832e) (w 0x19ac38587d10bb6 0x65c01a86bd0762 0xa2449280290756 0x18943a1856e804f)) (q (w 0x65c013864b0056 0x2040a1856e804f 0xa63328429015e 0xf242ea87b90c95) (w 0x152c1db8373080a 0x90419e82ff0652 0x3434d8211012a 0x127c47480270be2))) (q (q (w 0x1afc20d80290cfa 0xef43f28483071a 0xa6142873f08de 0xd618987df0745) (w 0x1754057813500f1 0x7a41cf83df11d2 0x1e1201dc6bf001a 0x11423d803d81ca)) (q (w 0xfe01c849f06d2 0x114c1da83b304e1 0x105c2af86bf0076 0xbc42b885630866) (w 0x1a6c0e6803f0426 0x1ae420d86bd0c6a 0xfe014846d0d5e 0xb8c28784170035)))))) (q (q (q (q (q (w 0xec22983b50766 0x1af41c6869b0d7e 0x15c423686b90836 0x1abc17885630426) (w 0x106c01f80af093e 0x84435f401b8052 0xe0a014c67d001a 0x13c4199873b079a)) (q (w 0x17542ce811909d6 0xa14249884d08de 0xeb41d883af0d7a 0xa435f88e90756) (w 0x19ac06d800d0d36 0x9c2f886350036 0x21432540298cfa 0x19ac06d800d0052))) (q (q (w 0x9c2f886350036 0xcaa014c49f0cfa 0x1a6c30a821700e6 0x9c2f8801b0cd6) (w 0x17c431a800d0afa 0xee00d866b004e 0x54201fc4f10481 0x75413c824b0492)) (q (w 0x139c06d82cf0336 0x15f4276871109d6 0x1361a586b8808f 0x5a4101804903e5) (w 0x67415581350536 0xcac01f857c8093 0x4ac00882f90686 0xd9c190801f0ade)))) (q (q (q (w 0x18542cd83d907b6 0xf7c335800d0d36 0x17c431a83f30baa 0x2494325801b004e) (w 0xf7c1f985d50092 0x44c18940118052 0x175402489250022 0x19ac06d800d07e6)) (q (w 0x9c2f886350036 0x4635f83df0052 0x53c27883290075 0x249412081bb0662) (w 0x18d406d800d0c96 0x1afc00880270be2 0x1af4142849308de 0xeac00d866b0762))) (q (q (w 0x1341378216803f 0xcc40208073022a 0x1a6c30a81bb0626 0x17c431a80db001a) (w 0x6c3358011004e 0x13428d82168077 0xf640898333008e 0xec01c822b08c6)) (q (w 0x1a6c00f884d0baa 0x17c431a80db001a 0x124c0088029004e 0x19ac1d886bd050a) (w 0xf6201fc3ab0036 0x15f41c9811306b6 0x156c2a786e90a7a 0x36c006803f0822))))) (q (q (q (q (w 0x17c431a801b0cd6 0xfe0088029004e 0x73401c822b0335 0xd7c16982ed07a6) (w 0xbec00085330a76 0x10400c81130166 0x1f3c2be8393072a 0x153c37485170a7a)) (q (w 0x3430a84110ab6 0x18d400d866b01b6 0xa41e280270be2 0x44c02340018022) (w 0x8ac231851b0f3a 0xec1928039042e 0x7c42685d507f6 0x17c431a800d0d36))) (q (q (w 0xe240088029004e 0xec435e82850926 0x41d5801b0cd6 0x7540924001807e) (w 0xd9c1bd400d83ae 0x6000868c8023 0x1a9a005c4390015 0x44c1e940198c2e)) (q (w 0xa8c37f401b8626 0xae437b81ae803f 0x8441d58034804f 0x108c254402987ca) (w 0x112c311403b884a 0xfe0d281a90c2a 0x18f200dc3b10035 0x1f22023c5c7026e)))) (q (q (q (w 0xa54160404985aa 0xbc04f87ed02ae 0x13e25088f4809b 0x2192028c7790ca5) (w 0xdbc1ab87311056 0x14e02283dd049e 0x14c2c1807d0099 0x214402a404d833e)) (q (w 0x4f418c8219009a 0x18f422887f9089a 0x169c31982370ace 0x40f786370602) (w 0x13602782150e6a 0x14e34b80b70d6d 0xa2c1b2803b0d55 0x734110821d0336))) (q (q (w 0x47c01f8053097e 0xad428c82788077 0x1b141ae801b001a 0xec30c868f07de) (w 0x84c2c5800103de 0x137439a82f10e22 0x15f408e80db042a 0x90427887cf00e6)) (q (w 0x88410e8364801b 0x4c006804c8037 0x36027841b015e 0x68c01dc0530d61) (w 0x5f201fc1ef0a0a 0x12fc0e68219110e 0x69c14f803b009b 0xfc0b783850a1a))))))) (q (q (q (q (q (q (w 0x85439a82f10e22 0x24c06d8093030e 0x2bc009800d0077 0x36000804f0836) (w 0x18f41c780290025 0x14a4316862f009e 0x19dc05b403f801a 0x48c1bc86850c0a)) (q (w 0x108420f843280ab 0xbc42b180530036 0x6e0f78375034e 0x1a3c36280290cfd) (w 0x36413480710036 0xc4c1c281750026 0x90427880550afa 0x34000804f007e))) (q (q (w 0x2401d8128801b 0x36000804f001a 0x4a200dc3df028d 0xbaa005c0090016) (w 0x36c06c80d500b2 0x25421d8459086a 0x18ac053403b88a2 0x187c10c803b0e0e)) (q (w 0x5b40b880370242 0x15c432586430bfa 0x73417885630426 0x31c2d481a101a6) (w 0x4c05786410c92 0x3420d862701b6 0xdc0148652806f 0x36c00980af0c82)))) (q (q (q (w 0x1934313841b0c86 0x90c0584029801a 0x5f40398071006f 0xa418981bb0336) (w 0x1c443138649039a 0xe6a014c00d05e2 0xd6c23786ed0812 0x8ac32982b908ce)) (q (w 0x1504325841b0336 0x193417887110482 0x189c004812901b6 0x73400686430052) (w 0x3600686270c92 0x1cc0cd803702f9 0x194a014c041039a 0xa40bb40378016))) (q (q (w 0xa6374851702e6 0x138a006c9250019 0x5401dc07505f6 0x178c3b58180802b) (w 0x2b400a403f801a 0x22e40be40418082 0x12fc28282190082 0x21c01f81ef039a)) (q (w 0x342f785f10bba 0x1cd401fc1130fe2 0x6fa020c2150a2e 0xb0414285f70762) (w 0x2bc10c82670026 0x17bc20d84bf009a 0x178c10a85170e6a 0x1434029c29f001a))))) (q (q (q (q (w 0x342f185e9070a 0x172202ac0010082 0x13427b405981c2 0xa7c4888889058a) (w 0x145c39a80590a1a 0x1eb40698001042a 0x15602080550fe2 0xa7c2f788bb097d)) (q (w 0x1cd400685e30a1a 0x14202cc001042a 0x193432388250eee 0xb141138225053e) (w 0x7343244051905e 0x1904028827302fa 0x84c2c582150a2e 0x16e3d680d30002))) (q (q (w 0x107c0e381f70fdd 0x7240218351089a 0x1bec1ba80170076 0xa7c444804d0432) (w 0x14340d3822d045e 0x34c02d81ef070a 0x3402a80590f5a 0x85426e85170e6a)) (q (w 0x10404382370ace 0xebc1a140178002 0x4c26a8331065a 0x2bc10d821f0116) (w 0x17bc20d84bf0a0a 0xad42ee85eb0e6a 0x137400685e303de 0x42d085f9042a)))) (q (q (q (w 0xee00b800d0bd2 0xfaa020c6f30b91 0xcc29686b5096a 0x9cc37d84bf00ce) (w 0xa7c16382c50432 0x85439a80410a1a 0x4e43c68113008a 0x20c1b082b88067)) (q (w 0x1040bf8181001e 0x1d342964041808a 0x60403380830a0a 0x18fc2864055808a) (w 0x7bc02a81130066 0xec20d80010082 0x85439a800101da 0x16b40354033802e))) (q (q (w 0xcc00b800d0bd2 0x258c45386b68077 0xe82020c1cd12b2 0x6040c1800f017a) (w 0x19ec1f283d480ab 0x19c02a40598d6e 0x1640e6841b041e 0x15610a873501de)) (q (w 0x8640c082dd058d 0x1cd41f6837500ce 0xea02cc1ef042a 0x5e00b803300aa) (w 0x16842f988a70bf1 0x8401c40338bce 0x5e49280168043 0x4e440e87f10035)))))) (q (q (q (q (q (w 0x6c37987308037 0xc64022800d0bc2 0x8dc3878567089a 0x114443a80210482) (w 0x178400086370c7a 0x4f200dc017001a 0x114422583e30f06 0x443a863d07ca)) (q (w 0x243431786270c66 0x5c00d86370c5a 0x6e1b580a0802f 0x174a010c1cd00b1) (w 0x1f8201cc2091156 0x210c2fc83cd0e1e 0x65c00680170be6 0x65c2f4403b802e))) (q (q (w 0xee00b803b001a 0x27202ac0090251 0xa4202dc08d0112 0x1cd401f838500a6) (w 0x7bc10a84dd0a2e 0xfe00685f10bc6 0xa7c02180150099 0x16b42288779089a)) (q (w 0x219c111803f0bf2 0x7bc25f83ed01ae 0x17a42ee8187039a 0x84c2c585f10bde) (w 0x159c10a85170e6a 0x1542f1804f046e 0x5600685f30076 0xfe27e80630bfd)))) (q (q (q (w 0x190c32880370c99 0x2a01bc6450bfa 0x16c18a400b8b46 0x61c01080368087) (w 0x447b80150076 0x1d3437985fe806f 0x14b2026c0450042 0x114026874d0de6)) (q (w 0x5401d88f7030e 0x7c286404d8002 0x192430886b50d6e 0x162c2b880370d62) (w 0x57c11b85670426 0x1fc40898001009a 0x7e00a803b030e 0x190432980430b51))) (q (q (w 0x61c0e680210ca2 0xde02a82150e6a 0xc5404680890e25 0x1ad435b867b0b6e) (w 0x7c07780370c92 0x1340af82150e6a 0x400a803b00aa 0x3c3c682b8803f)) (q (w 0x61c3f887ad0272 0x3e01d841b002a 0x5f4320827300a1 0x540c381cd0042) (w 0x85428b82130b16 0x3c01d8001124a 0x1adc01c867a806f 0x34c3d640398c92))))) (q (q (q (q (w 0x13740078039006e 0x400f8925042a 0x1bcc01f400f802a 0x14b200fc1870716) (w 0x1bcc2e984fd00c6 0x1640108959031e 0x1cd400780ef003e 0xec0c38925042a)) (q (w 0x5a007c001002a 0x342f08093032e 0xb9c3a8400d801e 0x561de801a801f) (w 0x3200bc2890019 0x8d4006401b9276 0x86153800c803f 0x3201bc47b0019))) (q (q (w 0x4d400640398282 0xfe09f800c8077 0x32021c1310019 0x4b4006404d8556) (w 0x14614b800c809f 0x32029c29b0019 0x18940064059853a 0x1762ac800c80b7)) (q (w 0x3202fc84d0019 0x238c00640619256 0x196484800c80c7 0x32033c7b90019) (w 0x251c006406d8f5e 0x1ce331800c80e3 0x3203ac26b0019 0x139400640778f96)))) (q (q (q (w 0x1ee0ed800c80f3 0x3203ec27d0019 0x230c006407f8e52 0x2163a1800c8107) (w 0x32002c0050019 0x5c014400d83e2 0xa6023863a802f 0x20412c80690039)) (q (w 0x15f4009401d86d2 0x11e2f98637000a 0x1a6341849b0d95 0x19fa023c8c7008d) (w 0xaec0f482d10992 0x46401a40818762 0x10428940358756 0x31c2df40418eca))) (q (q (w 0x1702043c5f70d6a 0x18f42fc86b7018e 0x8a4032804a8113 0x1f402f804b830e) (w 0x134161408b830e 0x22a00dc07b0036 0x8a203dc1870eea 0x22c03d828300ce)) (q (w 0x1a54482877c80cf 0x5c10a407b8d1e 0x2361ff86b68117 0xcc41cd83530b81) (w 0x7c0108082811f 0x17419783fa803f 0x5405d8037004e 0x46008866506d2))))))))) (q (q (q (q (q (w 0x7a200ac29f07c5 0x16c42d7859f006a 0x2182004c0090b42 0x68404d8065003e) (w 0x12640798526803f 0xd626c807a804f 0x79c08783110881 0x1fd2011c0250046)) (q (w 0x1c113802300c2 0x684001802f052a 0x8601088228007 0x8e0d0809b0096) (w 0x26c032802100e9 0x10e417740258342 0x24042a882010446 0x14c4ae8168805f))) (q (q (w 0x1fa025c04d0342 0x38402d81ad006e 0xfe0cb803f02fe 0xd612383310069) (w 0x4602f801f0021 0x114008841b0039 0x9c1f980148023 0x447288790a4e)) (q (w 0x1f4032806d058a 0x560d082850eea 0x1614245827300c5 0x10e400b83b10006) (w 0x15c079866101b6 0x23446f82e50596 0x148a001c1a111fe 0x1cc08980390afa)))) (q (q (q (w 0x1940108006803b 0x74003c1a10136 0x9042788013008a 0xf7c025401d8022) (w 0x18ec014861d0076 0xc120870f003a 0x4400a8013008a 0x18bc445801c8007)) (q (w 0x68400d40038006 0xe01280030046 0x3403c81fd00ed 0x13c0d6400d8086) (w 0x13401b807700a2 0x134315800d000e 0xe40d840038006 0xf401b80730176))) (q (q (w 0x12ca003c04506d2 0x23446f82cb0446 0x5a006c8bd11fe 0x170c2e985c701b6) (w 0x245c1f980888023 0x36c04586e0802b 0x540358147006a 0x90410a870f0022)) (q (w 0xc000820d001a 0xcf2003c0070026 0x1cfc044845108de 0x41428003000a) (w 0x13c40478046801b 0x834120806b08de 0x106c00680130b32 0xa140248001093e))))) (q (q (q (q (w 0x600385730006 0x2404100806f0325 0x272006c387111a 0x51c020802d0c06) (w 0x2438787350446 0x140068241042a 0x2600385730006 0x15cc001800d11c1)) (q (w 0x1c3c0e0400d800e 0x83400682410102 0x15cc00080090026 0x6a000c003000e) (w 0xba003c001033a 0x1a4470835300de 0xc1c3888d1202 0x26003800100be))) (q (q (w 0x21a006c0890d89 0x4c00283a7001e 0x10404580d301b6 0xf9404a81470dc2) (w 0xcc3ca82d10756 0x158c120870f000e 0x17c12384d905e2 0xc004800d0002)) (q (w 0x1a2c063868e8003 0x17a431780058b62 0x600180090002 0x411481870035) (w 0x258444640078006 0x2c3704009870e 0xec418a818d0032 0x1540a28795060e)))) (q (q (w 0x91c26c82f10b02 0x2c00285e88017 0xc40c480070012 0xc000809300ce) (w 0xe8c17e83808003 0x7fc089849b053e 0xfc02c890f00a2 0x6c40dc87170e32)) (q (w 0xdc0db81ad036a 0x65c015805b010a 0x100e2 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h23 h55 h57 h59 h76 h91 h95 h96 h97 h103 h111 h112 h119 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have good : Claims4 f s2573315 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1107 82),(R u63 Z2392 63),Z3995⟩,⟨(R u103 Z341 103),(R u96 (R u76 Z1437 76) 96),(R Z3017 u126 126),(R Z4130 u57 57)⟩,⟨(R u76 Z606 76),(R u34 Z1811 34),Z3538,(R u76 Z606 76)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z2151 98),Z3860,(R (R Z774 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z118 65),(R u23 Z1189 23),(R u34 (R u18 Z2557 18) 34),Z4014⟩,⟨Z401,Z1507,(R u63 Z3139 63),(R Z4146 u120 120)⟩,⟨Z633,(R u103 Z1893 103),Z3596,Z633⟩,⟨(R u96 (R u76 Z820 76) 96),(R (R Z2217 u111 111) u123 123),Z3897,(R u96 (R u76 Z820 76) 96)⟩⟩,⟨⟨(R u1 Z205 1),Z1288,(R (R Z2694 u115 115) u120 120),Z4055⟩,⟨(R u65 Z447 65),(R u96 (R Z1653 u95 95) 96),(R u63 Z3269 63),(R (R Z4162 u57 57) u120 120)⟩,⟨Z663,(R u119 (R u103 Z1996 103) 119),Z3722,Z663⟩,⟨(R u82 Z910 82),(R u76 Z2269 76),(R Z3917 u126 126),(R u82 Z910 82)⟩⟩,⟨⟨Z293,(R u82 Z1331 82),(R Z2884 u55 55),Z4114⟩,⟨(R u76 Z543 76),(R u98 Z1740 98),Z3359,(R u76 Z543 76)⟩,⟨Z717,Z2091,Z3774,Z717⟩,⟨(R u82 Z1009 82),Z2330,(R Z3964 u91 91),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1119 82),Z2448,(R Z3999 u112 112)⟩,⟨Z362,Z1447,(R Z3092 u59 59),(R Z4134 u112 112)⟩,⟨(R u76 Z613 76),(R u98 Z1828 98),Z3543,(R u76 Z613 76)⟩,⟨Z779,(R u98 Z2160 98),Z3868,Z779⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1231 u87 87) u120 120),(R u98 (R u82 Z2583 82) 98),(R Z4036 u91 91)⟩,⟨Z405,(R u96 Z1528 96),Z3199,Z4150⟩,⟨Z647,(R u34 Z1917 34),Z3633,Z647⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2222 u111 111) u123 123),Z3902,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1299 18),(R Z2721 u55 55),(R Z4059 u115 115)⟩,⟨Z459,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z3318,(R (R Z4166 u57 57) u126 126)⟩,⟨Z667,Z2011,Z3735,Z667⟩,⟨(R u23 Z922 23),Z2299,Z3945,(R u23 Z922 23)⟩⟩,⟨⟨(R u23 Z303 23),Z1355,(R (R Z2961 u123 123) u125 125),(R Z4118 u115 115)⟩,⟨Z556,Z1766,Z3460,Z556⟩,⟨Z721,Z2102,Z3806,Z721⟩,⟨Z1023,Z2339,(R Z3972 u112 112),Z1023⟩⟩⟩,⟨⟨⟨Z88,(R (R u23 Z1151 23) u55 55),Z2458,(R Z4005 u115 115)⟩,⟨Z378,Z1471,(R (R Z3119 u123 123) u128 128),(R (R Z4138 u57 57) u112 112)⟩,⟨(R u76 Z617 76),(R u98 Z1839 98),Z3574,(R u76 Z617 76)⟩,⟨(R u76 Z804 76),(R Z2191 u59 59),Z3880,(R u76 Z804 76)⟩⟩,⟨⟨(R u76 Z175 76),(R Z1260 u57 57),(R (R Z2615 u55 55) u59 59),(R Z4043 u91 91)⟩,⟨(R u1 Z423 1),(R u96 Z1540 96),(R u63 Z3235 63),(R (R Z4154 u115 115) u120 120)⟩,⟨Z652,(R u98 Z1938 98),Z3642,Z652⟩,⟨(R u82 (R u65 Z866 65) 82),Z2229,(R Z3909 u112 112),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1311,Z2755,Z4063⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1669 1) 34),Z3325,(R Z510 u66 66)⟩,⟨Z694,Z2029,Z3759,Z694⟩,⟨(R (R (R Z969 u87 87) u91 91) u115 115),Z2311,Z3954,(R (R (R Z969 u87 87) u91 91) u115 115)⟩⟩,⟨⟨(R u23 Z314 23),(R Z1367 u59 59),Z2977,Z4122⟩,⟨(R u76 Z594 76),(R u103 Z1779 103),Z3465,(R u76 Z594 76)⟩,⟨Z735,(R Z2112 u97 97),Z3826,Z735⟩,⟨Z1057,Z2344,(R Z3976 u117 117),Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1182,(R Z2513 u57 57),(R Z4009 u120 120)⟩,⟨Z391,(R (R Z1496 u95 95) u125 125),(R u63 Z3126 63),(R Z4142 u115 115)⟩,⟨Z622,Z1852,Z3586,Z622⟩,⟨(R u96 Z811 96),Z2198,Z3884,(R u96 Z811 96)⟩⟩,⟨⟨Z186,Z1280,Z2652,(R (R Z4047 u57 57) u91 91)⟩,⟨(R u65 Z437 65),(R u63 Z1569 63),(R u63 (R (R Z3247 u55 55) u59 59) 63),(R (R Z4158 u117 117) u120 120)⟩,⟨Z657,(R u98 Z1949 98),Z3697,Z657⟩,⟨(R u82 Z903 82),(R u76 Z2253 76),(R Z3913 u117 117),(R u82 Z903 82)⟩⟩,⟨⟨Z275,(R u82 Z1323 82),Z2878,(R Z4093 u117 117)⟩,⟨Z529,(R u98 Z1735 98),Z3335,Z529⟩,⟨Z711,(R (R Z2063 u112 112) u120 120),Z3763,Z711⟩,⟨(R u18 Z983 18),(R (R Z2325 u111 111) u125 125),(R Z3958 u57 57),(R u18 Z983 18)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z1420 u12 12) u32 32),Z2994,Z4126⟩,⟨(R u76 Z599 76),Z1799,Z3493,(R u76 Z599 76)⟩,⟨Z750,(R u34 Z2128 34),Z3832,Z750⟩,⟨(R u18 Z1087 18),(R (R Z2376 u112 112) u126 126),(R Z3980 u126 126),(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1108 82),(R u63 Z2394 63),Z3996⟩,⟨(R u103 Z344 103),(R u96 Z1438 96),Z3071,Z4131⟩,⟨(R u76 Z607 76),(R u34 Z1815 34),Z3539,(R u76 Z607 76)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z2152 98),Z3861,(R (R Z775 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z125 65),(R u23 Z1192 23),(R u34 (R u18 Z2560 18) 34),(R Z4015 u126 126)⟩,⟨Z402,Z1509,(R u63 Z3140 63),(R Z4147 u57 57)⟩,⟨Z634,(R (R Z1903 u97 97) u117 117),Z3613,Z634⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2218 u111 111),Z3898,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1290 18),(R (R Z2695 u115 115) u120 120),(R Z4056 u112 112)⟩,⟨(R u65 Z449 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 Z3270 63),(R Z4163 u120 120)⟩,⟨Z664,(R u119 (R u103 Z2000 103) 119),Z3724,Z664⟩,⟨(R u82 Z912 82),(R Z2270 u112 112),Z3940,(R u82 Z912 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1332 82),Z2948,(R Z4115 u112 112)⟩,⟨(R u76 Z545 76),(R u98 Z1742 98),Z3384,(R u76 Z545 76)⟩,⟨Z718,Z2093,Z3787,Z718⟩,⟨(R u82 Z1011 82),Z2331,Z3965,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1126,Z2450,(R Z4000 u112 112)⟩,⟨Z363,Z1453,(R Z3094 u59 59),(R (R Z4135 u112 112) u115 115)⟩,⟨(R u76 Z614 76),(R u98 Z1829 98),Z3559,(R u76 Z614 76)⟩,⟨Z781,(R u98 Z2161 98),Z3873,Z781⟩⟩,⟨⟨Z139,Z1235,(R u98 (R u82 Z2587 82) 98),(R Z4039 u91 91)⟩,⟨Z406,(R u96 Z1529 96),Z3200,(R Z4151 u126 126)⟩,⟨Z648,(R u34 Z1922 34),Z3637,Z648⟩,⟨(R u82 (R u65 Z859 65) 82),Z2223,Z3904,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1302 18),(R Z2722 u55 55),(R Z4060 u117 117)⟩,⟨(R u76 Z486 76),(R u34 (R u1 Z1663 1) 34),Z3319,(R Z4167 u126 126)⟩,⟨Z668,Z2025,Z3739,Z668⟩,⟨(R u23 Z934 23),Z2300,Z3950,(R u23 Z934 23)⟩⟩,⟨⟨Z305,(R Z1363 u59 59),(R Z2963 u125 125),(R Z4119 u117 117)⟩,⟨(R Z564 u91 91),(R Z1768 u39 39),Z3462,(R Z564 u91 91)⟩,⟨Z723,Z2103,Z3813,Z723⟩,⟨(R u23 Z1025 23),Z2341,Z3973,(R u23 Z1025 23)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R u23 Z1153 23) u55 55),Z2459,(R Z4006 u115 115)⟩,⟨Z380,Z1473,(R (R Z3120 u123 123) u128 128),(R Z4139 u112 112)⟩,⟨Z618,(R u98 Z1840 98),Z3575,Z618⟩,⟨(R u96 Z806 96),(R Z2193 u59 59),Z3881,(R u96 Z806 96)⟩⟩,⟨⟨(R u76 Z176 76),Z1267,(R (R Z2616 u55 55) u59 59),(R (R Z4044 u91 91) u115 115)⟩,⟨(R u1 Z424 1),(R Z1551 u126 126),(R u63 Z3239 63),(R (R Z4155 u57 57) u115 115)⟩,⟨Z653,(R u98 Z1942 98),Z3644,Z653⟩,⟨(R u18 (R Z900 u2 2) 18),Z2235,Z3910,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1316 82),Z2767,(R Z4064 u126 126)⟩,⟨Z512,(R u34 Z1720 34),Z3327,Z512⟩,⟨Z702,Z2031,Z3760,Z702⟩,⟨Z970,Z2320,(R Z3955 u115 115),Z970⟩⟩,⟨⟨(R u23 Z317 23),Z1394,Z2978,(R Z4123 u126 126)⟩,⟨(R u76 Z595 76),Z1781,Z3467,(R u76 Z595 76)⟩,⟨Z747,(R u34 Z2119 34),Z3829,Z747⟩,⟨(R (R Z1072 u87 87) u117 117),Z2345,(R Z3977 u120 120),(R (R Z1072 u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u23 Z1185 23),(R (R (R Z2537 u97 97) u115 115) u117 117),(R Z4010 u120 120)⟩,⟨Z395,(R (R Z1497 u95 95) u125 125),(R u63 Z3127 63),(R Z4143 u117 117)⟩,⟨Z628,(R Z1875 u39 39),Z3587,Z628⟩,⟨(R u76 Z814 76),Z2200,Z3885,(R u76 Z814 76)⟩⟩,⟨⟨(R u76 Z187 76),(R Z1282 u91 91),Z2653,(R Z4048 u91 91)⟩,⟨(R u65 Z440 65),(R u63 (R u23 Z1571 23) 63),(R u63 Z3265 63),(R (R Z4159 u57 57) u117 117)⟩,⟨Z658,(R u103 Z1985 103),Z3703,Z658⟩,⟨(R u82 Z906 82),(R u76 Z2258 76),(R Z3914 u120 120),(R u82 Z906 82)⟩⟩,⟨⟨Z282,(R u82 Z1325 82),(R Z2880 u55 55),(R Z4095 u120 120)⟩,⟨Z531,(R u98 Z1736 98),Z3337,Z531⟩,⟨Z714,Z2064,Z3764,Z714⟩,⟨(R u18 Z986 18),(R (R Z2326 u111 111) u125 125),(R Z3960 u126 126),(R u18 Z986 18)⟩⟩,⟨⟨Z331,(R u96 (R u76 Z1432 76) 96),Z2995,(R Z4127 u115 115)⟩,⟨(R u76 Z600 76),(R u34 Z1800 34),Z3495,(R u76 Z600 76)⟩,⟨Z761,(R u34 Z2131 34),Z3848,Z761⟩,⟨(R u18 Z1094 18),(R (R Z2381 u112 112) u126 126),(R Z3984 u91 91),(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1113 82),(R u63 Z2398 63),Z3997⟩,⟨(R Z347 u87 87),(R u96 (R u76 Z1439 76) 96),Z3086,(R Z4132 u126 126)⟩,⟨(R u76 Z611 76),(R u98 Z1826 98),Z3540,(R u76 Z611 76)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2154 98),Z3864,(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1222 96),(R u34 (R u18 Z2561 18) 34),(R Z4016 u126 126)⟩,⟨Z403,Z1510,Z3194,(R Z4148 u57 57)⟩,⟨Z645,Z1905,Z3620,Z645⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2219 u111 111) u123 123),Z3899,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1293 18),(R (R Z2696 u115 115) u120 120),Z4057⟩,⟨(R u65 Z450 65),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R u63 Z3272 63),(R (R Z4164 u120 120) u126 126)⟩,⟨Z665,(R u119 (R u103 Z2003 103) 119),Z3726,Z665⟩,⟨(R u82 Z914 82),Z2276,Z3942,(R u82 Z914 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1337,(R (R Z2959 u123 123) u125 125),Z4116⟩,⟨(R u76 Z547 76),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3397,(R u76 Z547 76)⟩,⟨Z719,Z2094,Z3789,Z719⟩,⟨(R u82 Z1012 82),Z2332,Z3970,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u23 Z1130 23),Z2453,Z4002⟩,⟨Z373,Z1469,(R Z3096 u59 59),(R (R Z4136 u112 112) u117 117)⟩,⟨(R u76 Z615 76),(R u98 Z1836 98),Z3560,(R u76 Z615 76)⟩,⟨Z786,Z2170,Z3874,Z786⟩⟩,⟨⟨(R (R Z165 u2 2) u12 12),Z1236,Z2598,(R Z4040 u91 91)⟩,⟨(R u1 Z417 1),Z1532,Z3201,(R Z4152 u126 126)⟩,⟨Z650,(R u98 Z1932 98),Z3639,Z650⟩,⟨(R u82 (R u65 Z862 65) 82),Z2224,Z3907,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1303 18),(R Z2724 u55 55),(R Z4061 u120 120)⟩,⟨(R u76 Z497 76),(R u34 (R u1 Z1666 1) 34),Z3323,(R u76 Z497 76)⟩,⟨Z670,Z2026,Z3756,Z670⟩,⟨(R u23 Z935 23),Z2307,Z3951,(R u23 Z935 23)⟩⟩,⟨⟨(R u23 Z306 23),(R Z1364 u59 59),(R (R Z2964 u123 123) u125 125),(R Z4120 u120 120)⟩,⟨(R u76 Z592 76),(R Z1769 u39 39),Z3463,(R u76 Z592 76)⟩,⟨Z724,Z2106,Z3816,Z724⟩,⟨(R u23 Z1037 23),Z2342,Z3974,(R u23 Z1037 23)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u23 Z1154 23) u55 55),Z2460,(R Z4007 u117 117)⟩,⟨Z382,Z1479,(R (R Z3122 u123 123) u128 128),(R (R Z4140 u112 112) u126 126)⟩,⟨Z619,(R u98 Z1841 98),Z3577,Z619⟩,⟨(R u76 Z808 76),(R Z2195 u59 59),Z3882,(R u76 Z808 76)⟩⟩,⟨⟨(R u76 Z184 76),Z1268,(R (R Z2619 u55 55) u59 59),(R (R Z4045 u91 91) u117 117)⟩,⟨(R u1 Z426 1),(R u63 Z1566 63),(R u63 Z3240 63),(R Z4156 u115 115)⟩,⟨Z654,(R u98 Z1944 98),Z3661,Z654⟩,⟨(R u82 Z901 82),Z2240,Z3911,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1319 82),Z2768,Z4081⟩,⟨Z524,(R u34 Z1723 34),Z3328,Z524⟩,⟨Z703,(R u103 Z2041 103),Z3761,Z703⟩,⟨(R u18 Z972 18),(R (R Z2323 u111 111) u125 125),(R Z3956 u117 117),(R u18 Z972 18)⟩⟩,⟨⟨(R Z322 u39 39),Z1398,(R Z2989 u57 57),(R Z4124 u112 112)⟩,⟨(R u76 Z597 76),(R u103 Z1790 103),Z3488,(R u76 Z597 76)⟩,⟨Z748,(R u34 Z2122 34),Z3830,Z748⟩,⟨Z1076,Z2362,(R Z3978 u57 57),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u23 Z1186 23),Z2541,(R Z4011 u57 57)⟩,⟨Z399,(R (R Z1499 u95 95) u125 125),(R u63 Z3128 63),(R Z4144 u117 117)⟩,⟨Z630,(R u103 Z1880 103),Z3589,Z630⟩,⟨(R u96 (R u76 Z815 76) 96),Z2205,Z3886,(R u96 (R u76 Z815 76) 96)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1285 u91 91),Z2664,(R (R Z4049 u91 91) u126 126)⟩,⟨(R u65 Z443 65),(R u63 Z1572 63),(R u63 Z3266 63),(R Z4160 u117 117)⟩,⟨Z659,(R u119 (R u103 Z1987 103) 119),Z3716,Z659⟩,⟨(R u82 Z907 82),(R u76 Z2259 76),(R Z3915 u57 57),(R u82 Z907 82)⟩⟩,⟨⟨Z287,(R u82 Z1328 82),(R Z2881 u55 55),(R Z4097 u57 57)⟩,⟨(R u76 Z539 76),(R u98 Z1737 98),Z3339,(R u76 Z539 76)⟩,⟨Z715,(R Z2088 u57 57),Z3765,Z715⟩,⟨(R u82 Z1007 82),(R (R Z2328 u111 111) u125 125),Z3961,(R u82 Z1007 82)⟩⟩,⟨⟨(R u103 Z333 103),(R u96 Z1433 96),Z3001,(R Z4128 u117 117)⟩,⟨(R u76 Z601 76),(R u34 Z1802 34),Z3496,(R u76 Z601 76)⟩,⟨(R Z771 u95 95),(R u98 Z2145 98),Z3854,(R Z771 u95 95)⟩,⟨(R u18 Z1095 18),(R u63 Z2385 63),Z3985,(R u18 Z1095 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1114 82),(R u63 Z2401 63),Z3998⟩,⟨Z353,(R u76 Z1440 76),Z3087,(R Z4133 u112 112)⟩,⟨(R u76 Z612 76),(R u98 Z1827 98),Z3542,(R u76 Z612 76)⟩,⟨Z777,(R u98 Z2157 98),Z3866,Z777⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1225 96),(R u98 (R u82 Z2577 82) 98),(R Z4034 u91 91)⟩,⟨Z404,(R u96 Z1527 96),Z3198,Z4149⟩,⟨Z646,(R u34 Z1916 34),Z3632,Z646⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2221 u111 111) u123 123),(R Z3901 u91 91),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1297 18),Z2709,Z4058⟩,⟨(R u65 Z452 65),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z3317,(R Z4165 u57 57)⟩,⟨Z666,(R (R u103 Z2006 103) u111 111),Z3733,Z666⟩,⟨(R u82 (R Z916 u66 66) 82),Z2297,(R Z3944 u91 91),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z300,Z1344,(R (R Z2960 u123 123) u125 125),Z4117⟩,⟨Z551,Z1746,Z3452,Z551⟩,⟨Z720,Z2096,Z3803,Z720⟩,⟨Z1021,Z2333,Z3971,Z1021⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u23 Z1132 23),Z2456,Z4004⟩,⟨Z377,Z1470,(R (R Z3118 u123 123) u128 128),(R (R Z4137 u112 112) u120 120)⟩,⟨(R u76 Z616 76),(R u98 Z1837 98),Z3566,(R u76 Z616 76)⟩,⟨Z792,Z2174,Z3875,Z792⟩⟩,⟨⟨(R u76 Z172 76),Z1247,Z2604,(R (R Z4041 u91 91) u112 112)⟩,⟨(R u1 Z420 1),(R u96 Z1538 96),(R u63 Z3232 63),(R (R Z4153 u115 115) u117 117)⟩,⟨Z651,(R u98 Z1936 98),Z3641,Z651⟩,⟨(R u82 (R u65 Z864 65) 82),Z2228,Z3908,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1306 18),(R Z2726 u55 55),(R Z4062 u57 57)⟩,⟨(R u76 Z498 76),(R u34 (R u1 Z1668 1) 34),Z3324,(R u76 Z498 76)⟩,⟨Z680,Z2028,Z3758,Z680⟩,⟨(R (R (R Z965 u87 87) u91 91) u115 115),Z2309,(R Z3952 u112 112),(R (R (R Z965 u87 87) u91 91) u115 115)⟩⟩,⟨⟨(R u23 Z308 23),(R Z1366 u59 59),Z2965,(R Z4121 u57 57)⟩,⟨(R u76 Z593 76),(R u103 Z1777 103),Z3464,(R u76 Z593 76)⟩,⟨Z726,Z2109,Z3823,Z726⟩,⟨(R u23 Z1038 23),Z2343,(R Z3975 u115 115),(R u23 Z1038 23)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u23 Z1155 23) u55 55),(R Z2512 u57 57),(R Z4008 u117 117)⟩,⟨Z385,(R (R Z1495 u95 95) u125 125),(R Z3123 u128 128),(R Z4141 u115 115)⟩,⟨Z621,Z1850,Z3579,Z621⟩,⟨(R u96 (R u76 Z809 76) 96),(R Z2196 u59 59),Z3883,(R u96 (R u76 Z809 76) 96)⟩⟩,⟨⟨(R u76 Z185 76),Z1271,Z2647,(R (R Z4046 u91 91) u120 120)⟩,⟨(R u65 Z434 65),(R u63 (R u23 Z1568 23) 63),(R u63 Z3246 63),(R (R Z4157 u115 115) u126 126)⟩,⟨Z656,(R u98 Z1948 98),Z3670,Z656⟩,⟨(R u82 Z902 82),(R Z2247 u12 12),(R Z3912 u115 115),(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1322 82),Z2776,Z4088⟩,⟨Z528,(R u34 (R Z1729 u2 2) 34),Z3333,Z528⟩,⟨Z705,(R u103 Z2044 103),Z3762,Z705⟩,⟨(R u18 Z981 18),(R Z2324 u111 111),(R Z3957 u120 120),(R u18 Z981 18)⟩⟩,⟨⟨Z328,Z1403,(R Z2990 u57 57),Z4125⟩,⟨(R u76 Z598 76),(R (R Z1796 u97 97) u115 115),Z3491,(R u76 Z598 76)⟩,⟨Z749,(R u34 Z2125 34),Z3831,Z749⟩,⟨(R u18 Z1083 18),Z2364,Z3979,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u23 Z1188 23),(R u34 (R u18 Z2551 18) 34),(R Z4012 u57 57)⟩,⟨Z400,Z1500,(R u63 Z3138 63),(R Z4145 u120 120)⟩,⟨Z632,(R u103 Z1882 103),Z3591,Z632⟩,⟨(R u96 Z817 96),Z2211,Z3896,(R u96 Z817 96)⟩⟩,⟨⟨Z194,(R Z1287 u91 91),Z2665,Z4054⟩,⟨(R u65 Z446 65),(R u63 (R u23 Z1573 23) 63),(R u63 Z3267 63),(R (R Z4161 u117 117) u126 126)⟩,⟨Z660,(R u119 (R u103 Z1994 103) 119),Z3719,Z660⟩,⟨(R u82 Z909 82),(R u76 Z2265 76),Z3916,(R u82 Z909 82)⟩⟩,⟨⟨Z288,(R u82 Z1329 82),(R Z2883 u55 55),(R Z4101 u126 126)⟩,⟨(R u76 Z542 76),(R u98 Z1739 98),Z3341,(R u76 Z542 76)⟩,⟨Z716,(R Z2089 u57 57),Z3773,Z716⟩,⟨(R u82 Z1008 82),Z2329,Z3962,(R u82 Z1008 82)⟩⟩,⟨⟨(R u103 Z335 103),(R u76 Z1436 76),(R Z3012 u126 126),(R Z4129 u120 120)⟩,⟨(R u76 Z605 76),(R u34 Z1810 34),Z3536,(R u76 Z605 76)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2148 98),Z3858,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R u63 Z2388 63),Z3986,(R u82 Z1103 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
