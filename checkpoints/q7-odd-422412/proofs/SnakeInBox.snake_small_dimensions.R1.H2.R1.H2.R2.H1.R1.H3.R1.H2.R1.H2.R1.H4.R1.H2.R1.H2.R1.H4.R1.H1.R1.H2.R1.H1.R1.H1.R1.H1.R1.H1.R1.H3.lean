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
private def s2573315 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443154611) (lf 1117027413064843444) (lf 9518817198302440800262)) (node (lf 79724190736521) (lf 1646665) (lf 3473761) (lf 79724190736521)) (node (lf 120407060603027) (lf 133605361344659) (lf 1982499) (lf 120407060603027)) (node (lf 1417379) (lf 1585320401323098144) (lf 1417379) (lf 1417379))) (node (node (lf 13355835527) (lf 1414163272303001626) (lf 9187586568371679461560) (lf 13355835527)) (node (lf 10134659219) (lf 1486229663507824650) (lf 3383707) (lf 10134659219)) (node (lf 85837127663781805736280076) (lf 1540278906820018198) (lf 16107651130) (lf 85837127663781805736280076)) (node (lf 12416589993) (lf 1108013067185733798) (lf 12416589993) (lf 12416589993))) (node (node (lf 10403029131) (lf 12684992669) (lf 3522845) (lf 10403029131)) (node (lf 14429642899) (lf 15906513101) (lf 10469425180) (lf 14429642899)) (node (lf 1288047087694594070) (lf 66526963769431) (lf 14630748250) (lf 1288047087694594070)) (node (lf 12684992683) (lf 129758144315562) (lf 12684992683) (lf 12684992683))) (node (node (lf 112710479093899) (lf 1745097) (lf 3162439) (lf 112710479093899)) (node (lf 828750302433935496) (lf 14027432081) (lf 15369224222) (lf 828750302433935496)) (node (lf 10805829789) (lf 120960977551514) (lf 1917158) (lf 10805829789)) (node (lf 1080961228892078224) (lf 134706483716307) (lf 1080961228892078224) (lf 1080961228892078224)))) (node (node (node (lf 1204363) (lf 12685058197) (lf 16577880295) (lf 1204363)) (node (lf 114910844559503) (lf 99135754527527676485877768) (lf 3285391) (lf 114910844559503)) (node (lf 102815008776339) (lf 14564368595) (lf 14362001462) (lf 102815008776339)) (node (lf 1876137) (lf 1053968771944571042) (lf 1876137) (lf 1876137))) (node (node (lf 40133315338247) (lf 103366643826842) (lf 1711436585126035516) (lf 40133315338247)) (node (lf 12013723795) (lf 15772377291) (lf 9664118800) (lf 12013723795)) (node (lf 103914654638221) (lf 135804250415255) (lf 1982531) (lf 103914654638221)) (node (lf 15637749897) (lf 136905372803303) (lf 15637749897) (lf 15637749897))) (node (node (lf 11476787339) (lf 12416589985) (lf 3522847) (lf 11476787339)) (node (lf 118208171532435) (lf 15906480269) (lf 15436316700) (lf 118208171532435)) (node (lf 87421577519247) (lf 16711885013) (lf 1966176) (lf 87421577519247)) (node (lf 11879686285) (lf 132507057873101) (lf 11879686285) (lf 11879686285))) (node (node (lf 918828891648401546) (lf 1630279) (lf 3293515) (lf 918828891648401546)) (node (lf 972878685320429704) (lf 1080978823225868432) (lf 16241639454) (lf 972878685320429704)) (node (lf 10805813393) (lf 53332555817037) (lf 1884284) (lf 10805813393)) (node (lf 102816485367955) (lf 1108019665061036210) (lf 102816485367955) (lf 102816485367955)))) (node (node (node (lf 1105927) (lf 1396146674501828630) (lf 2039929) (lf 1105927)) (node (lf 114910844690577) (lf 13490512009) (lf 3375481) (lf 114910844690577)) (node (lf 120409073901723) (lf 14832836821) (lf 1916982) (lf 120409073901723)) (node (lf 1026919682631073954) (lf 1876195) (lf 1026919682631073954) (lf 1026919682631073954))) (node (node (lf 11342585993) (lf 68723570860085) (lf 2105593) (lf 11342585993)) (node (lf 14161436819) (lf 5436448843) (lf 15369109520) (lf 14161436819)) (node (lf 121508719730829) (lf 1108004270019068102) (lf 16242098262) (lf 121508719730829)) (node (lf 129205167038635) (lf 136904835915945) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 13624500363) (lf 140750106263712) (lf 3359035) (lf 13624500363)) (node (lf 12416376981) (lf 13960298694) (lf 136349911810076) (lf 12416376981)) (node (lf 87421510402190) (lf 1558296054712647754) (lf 1884389) (lf 87421510402190)) (node (lf 15906218125) (lf 1080994217999302828) (lf 15906218125) (lf 15906218125))) (node (node (lf 87420906365067) (lf 15503794375) (lf 3424599) (lf 87420906365067)) (node (lf 50029859676187) (lf 120410953392339) (lf 12483584058) (lf 50029859676187)) (node (lf 417827) (lf 68725987057749) (lf 1917052) (lf 417827)) (node (lf 837768498751226002) (lf 1108019114164240562) (lf 837768498751226002) (lf 837768498751226002)))) (node (node (node (lf 11208302727) (lf 1515689) (lf 141303956283609) (lf 11208302727)) (node (lf 7674638256168252850316) (lf 15638143177) (lf 3219847) (lf 7674638256168252850316)) (node (lf 8043618172539944263826) (lf 16443416725) (lf 12483035194) (lf 8043618172539944263826)) (node (lf 11879653543) (lf 135805324288227) (lf 11879653543) (lf 11879653543))) (node (node (lf 1812062219) (lf 12685107373) (lf 3260675) (lf 1812062219)) (node (lf 954862087519248530) (lf 14832738507) (lf 16241524752) (lf 954862087519248530)) (node (lf 8117414157133615939724) (lf 1108003719927611542) (lf 15705260122) (lf 8117414157133615939724)) (node (lf 1053936882281627786) (lf 9150666052578913616040) (lf 1053936882281627786) (lf 1053936882281627786))) (node (node (lf 42333143965709) (lf 680003) (lf 3547567) (lf 42333143965709)) (node (lf 12416360585) (lf 13557612686) (lf 102265185058846) (lf 12416360585)) (node (lf 53328528793617) (lf 121510733439131) (lf 1966309) (lf 53328528793617)) (node (lf 11879653521) (lf 1153054011597586608) (lf 11879653521) (lf 11879653521))) (node (node (lf 10671497359) (lf 14430036103) (lf 3318163) (lf 10671497359)) (node (lf 50031738740763) (lf 133604958691475) (lf 1884323) (lf 50031738740763)) (node (lf 1859747) (lf 121510733389981) (lf 16644980856) (lf 1859747)) (node (lf 7852236853) (lf 136905641320661) (lf 7852236853) (lf 7852236853))))) (node (node (node (node (lf 1138823) (lf 12685090997) (lf 16712130803) (lf 1138823)) (node (lf 97316511015053) (lf 5436416071) (lf 3539297) (lf 97316511015053)) (node (lf 102814874558603) (lf 981902380739747986) (lf 1982627) (lf 102814874558603)) (node (lf 1482915) (lf 1585320401323032608) (lf 1482915) (lf 1482915))) (node (node (lf 11208417415) (lf 1414163272302936090) (lf 9445854497302006923448) (lf 11208417415)) (node (lf 10403094675) (lf 14698520779) (lf 85771570872336) (lf 10403094675)) (node (lf 86322065875085) (lf 119311441748167) (lf 16241868858) (lf 86322065875085)) (node (lf 11879653513) (lf 1108012517094375590) (lf 11879653513) (lf 11879653513))) (node (node (lf 11476770955) (lf 851282596235411612) (lf 3359007) (lf 11476770955)) (node (lf 10671546503) (lf 14027432077) (lf 119857237147676) (lf 10671546503)) (node (lf 1288047087694594062) (lf 14564384981) (lf 1876064) (lf 1288047087694594062)) (node (lf 11611234445) (lf 129207784521898) (lf 11611234445) (lf 11611234445))) (node (node (lf 95118293082253) (lf 1876169) (lf 3211591) (lf 95118293082253)) (node (lf 972865490509791368) (lf 16174948553) (lf 15436333086) (lf 972865490509791368)) (node (lf 10805829777) (lf 120410617757850) (lf 1966310) (lf 10805829777)) (node (lf 1466419) (lf 135805995344083) (lf 1466419) (lf 1466419)))) (node (node (node (lf 1335435) (lf 16443220149) (lf 16577880279) (lf 1335435)) (node (lf 97316510998665) (lf 14027399367) (lf 3482023) (lf 97316510998665)) (node (lf 120407194820755) (lf 14832804051) (lf 786486) (lf 120407194820755)) (node (lf 1482925) (lf 1089997568963535010) (lf 1482925) (lf 1482925))) (node (node (lf 9731907719) (lf 103366643761306) (lf 2105591) (lf 9731907719)) (node (lf 14161207443) (lf 14698504331) (lf 102264245534736) (lf 14161207443)) (node (lf 103914386137229) (lf 118211661586583) (lf 15436791894) (lf 103914386137229)) (node (lf 8560118009301034123400) (lf 132506789404873) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 13624270987) (lf 103366442483872) (lf 3178789) (lf 13624270987)) (node (lf 118208171532423) (lf 14027415751) (lf 15704752156) (lf 118208171532423)) (node (lf 87971601793174) (lf 16711885001) (lf 1982560) (lf 87971601793174)) (node (lf 15906250925) (lf 132507057873069) (lf 15906250925) (lf 15906250925))) (node (node (lf 918828892453707914) (lf 47833655336967) (lf 3342667) (lf 918828892453707914)) (node (lf 972878685320413320) (lf 1728595) (lf 136350046027806) (lf 972878685320413320)) (node (lf 1319069) (lf 68725987057755) (lf 1966314) (lf 1319069)) (node (lf 133603213615283) (lf 1108019665060905138) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 4764852231) (lf 1515577) (lf 1693419988130267224) (lf 4764852231)) (node (lf 6493974569610265067656) (lf 14564335817) (lf 3424633) (lf 6493974569610265067656)) (node (lf 120409073868947) (lf 16443449557) (lf 1966134) (lf 120409073868947)) (node (lf 92370185240710) (lf 1908965) (lf 92370185240710) (lf 92370185240710))) (node (node (lf 13490069641) (lf 68723570860077) (lf 2105585) (lf 13490069641)) (node (lf 10537312403) (lf 7315497035) (lf 15436218384) (lf 10537312403)) (node (lf 6936696433977169445004) (lf 972895731106496662) (lf 14630518874) (lf 6936696433977169445004)) (node (lf 129204227498123) (lf 9150666052579048063176) (lf 129204227498123) (lf 129204227498123))) (node (node (lf 7453250302387237781643) (lf 140749837828256) (lf 3391803) (lf 7453250302387237781643)) (node (lf 14563860629) (lf 114362766901390) (lf 10469998620) (lf 14563860629)) (node (lf 1318945) (lf 1558296054712647706) (lf 1917029) (lf 1318945)) (node (lf 8707709976289488486540) (lf 132507057856721) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 9731956875) (lf 127008023060679) (lf 3539287) (lf 9731956875)) (node (lf 50031738724379) (lf 133605092925651) (lf 14631067738) (lf 50031738724379)) (node (lf 1368227) (lf 68725987057741) (lf 1982704) (lf 1368227)) (node (lf 1089970077883973778) (lf 2007157) (lf 1089970077883973778) (lf 1089970077883973778)))) (node (node (node (lf 13355786375) (lf 16711622825) (lf 9445854497302812360920) (lf 13355786375)) (node (lf 7674638256168252850312) (lf 14564270217) (lf 3375485) (lf 7674638256168252850312)) (node (lf 8043618172539944263818) (lf 1540279456911474758) (lf 15369453626) (lf 8043618172539944263818)) (node (lf 12416524455) (lf 135805190037703) (lf 12416524455) (lf 12416524455))) (node (node (lf 5033287691) (lf 12685107357) (lf 3326211) (lf 5033287691)) (node (lf 1237015) (lf 15906480331) (lf 9664692240) (lf 1237015)) (node (lf 8117414155484147122316) (lf 1777753) (lf 16107913306) (lf 8117414155484147122316)) (node (lf 7315234859) (lf 130307900137643) (lf 7315234859) (lf 7315234859))) (node (node (lf 86321394720907) (lf 696393) (lf 3178821) (lf 86321394720907)) (node (lf 14563844233) (lf 1712209) (lf 117658348077086) (lf 14563844233)) (node (lf 53328528777233) (lf 120960977617098) (lf 1982565) (lf 53328528777233)) (node (lf 16174686377) (lf 1085497268139327664) (lf 16174686377) (lf 16174686377))) (node (node (lf 10671480971) (lf 15503777927) (lf 3375457) (lf 10671480971)) (node (lf 87421711769747) (lf 133605361377491) (lf 1916963) (lf 87421711769747)) (node (lf 434221) (lf 121510666338508) (lf 1982588) (lf 434221)) (node (lf 12416622771) (lf 136905641320629) (lf 12416622771) (lf 12416622771))))) (node (node (node (node (lf 1204359) (lf 12416622741) (lf 16712130791) (lf 1204359)) (node (lf 114908697059469) (lf 5973352521) (lf 3244397) (lf 114908697059469)) (node (lf 120407060603019) (lf 7852433491) (lf 16644333688) (lf 120407060603019)) (node (lf 1417385) (lf 1585320401054597152) (lf 1417385) (lf 1417385))) (node (node (lf 13355901063) (lf 103916399648939) (lf 1711436585663037532) (lf 13355901063)) (node (lf 12013707411) (lf 15772262603) (lf 86871082516496) (lf 12013707411)) (node (lf 103914386186389) (lf 119311441748119) (lf 1884227) (lf 103914386186389)) (node (lf 15637815465) (lf 1908841) (lf 15637815465) (lf 15637815465))) (node (node (lf 13624254603) (lf 17248526521) (lf 3408159) (lf 13624254603)) (node (lf 14429708439) (lf 15906611405) (lf 10469769244) (lf 14429708439)) (node (lf 1288047087694561294) (lf 14564384969) (lf 1884256) (lf 1288047087694561294)) (node (lf 15906218155) (lf 1941613) (lf 15906218155) (lf 15906218155))) (node (node (lf 112710479126669) (lf 1745101) (lf 3457353) (lf 112710479126669)) (node (lf 972878685320429716) (lf 14027399313) (lf 15704768542) (lf 972878685320429716)) (node (lf 1319071) (lf 1810525) (lf 1982694) (lf 1319071)) (node (lf 32439284441139) (lf 133605898215603) (lf 32439284441139) (lf 32439284441139)))) (node (node (node (lf 1335443) (lf 16443154581) (lf 16577781975) (lf 1335443)) (node (lf 114910844559501) (lf 14564270279) (lf 3309941) (lf 114910844559501)) (node (lf 102815008776331) (lf 16443416787) (lf 1876022) (lf 102815008776331)) (node (lf 1876141) (lf 893029) (lf 1876141) (lf 1876141))) (node (node (lf 11342520455) (lf 102816283967642) (lf 2097398) (lf 11342520455)) (node (lf 12013756563) (lf 15772246155) (lf 119856431841296) (lf 12013756563)) (node (lf 121506572181645) (lf 135804116164759) (lf 15705227350) (lf 121506572181645)) (node (lf 1400875) (lf 132506789404841) (lf 1400875) (lf 1400875))) (node (node (lf 11476885643) (lf 140750106329264) (lf 3227941) (lf 11476885643)) (node (lf 963857191810515078) (lf 14027382927) (lf 16107405340) (lf 963857191810515078)) (node (lf 87971601793166) (lf 1117012018962530504) (lf 1015904) (lf 87971601793166)) (node (lf 12684992653) (lf 130307900154029) (lf 12684992653) (lf 12684992653))) (node (node (lf 1171471) (lf 1468213065706651654) (lf 3277139) (lf 1171471)) (node (lf 1269787) (lf 50033618214931) (lf 10604216350) (lf 1269787)) (node (lf 10805813393) (lf 53332555816989) (lf 1982698) (lf 10805813393)) (node (lf 133602810945683) (lf 9076897096180008894642) (lf 133602810945683) (lf 133602810945683)))) (node (node (node (lf 9597689991) (lf 1515701) (lf 1693419988130136120) (lf 9597689991)) (node (lf 7674566190327676371080) (lf 15638077641) (lf 3449251) (lf 7674566190327676371080)) (node (lf 120409073868939) (lf 16443482325) (lf 1982518) (lf 120409073868939)) (node (lf 126455045701766) (lf 1941733) (lf 126455045701766) (lf 126455045701766))) (node (node (lf 13490266249) (lf 68723570860061) (lf 3162371) (lf 13490266249)) (node (lf 12147990677) (lf 7315529805) (lf 15704653840) (lf 12147990677)) (node (lf 8117288054694580748428) (lf 1108004270019068054) (lf 15369715802) (lf 8117288054694580748428)) (node (lf 129205167022219) (lf 8855486620552901755048) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 15944059559947) (lf 581699) (lf 3522875) (lf 15944059559947)) (node (lf 12416376969) (lf 13960298638) (lf 10940039198) (lf 12416376969)) (node (lf 18144022470673) (lf 1558296054712582170) (lf 1917157) (lf 18144022470673)) (node (lf 11879686289) (lf 132507057660081) (lf 11879686289) (lf 11879686289))) (node (node (lf 87420906365063) (lf 118210990497927) (lf 3359067) (lf 87420906365063)) (node (lf 32437673615379) (lf 118211795902611) (lf 1335392) (lf 32437673615379)) (node (lf 1400995) (lf 68725987057693) (lf 16644964472) (lf 1400995)) (node (lf 1482805) (lf 13724918087123332661300) (lf 1482805) (lf 1482805)))) (node (node (node (lf 10134610055) (lf 2039993) (lf 9445854497302812360888) (lf 10134610055)) (node (lf 7674638256168252833928) (lf 15638012041) (lf 3391869) (lf 7674638256168252833928)) (node (lf 8043618171440365453450) (lf 1540279456911474710) (lf 15436562490) (lf 8043618171440365453450)) (node (lf 11342766217) (lf 1108013067185963206) (lf 11342766217) (lf 11342766217))) (node (node (lf 5033385995) (lf 103916399665309) (lf 3449251) (lf 5033385995)) (node (lf 47832447049751) (lf 13758980237) (lf 86871887822876) (lf 47832447049751)) (node (lf 8117414157133615890572) (lf 53332287348821) (lf 16242131034) (lf 8117414157133615890572)) (node (lf 7315365933) (lf 129758144512202) (lf 7315365933) (lf 7315365933))) (node (node (lf 112709673787531) (lf 11953940565911115726914) (lf 3293509) (lf 112709673787531)) (node (lf 14564139157) (lf 53331750363153) (lf 119857371365406) (lf 14564139157)) (node (lf 10805829789) (lf 990912328639266970) (lf 1982693) (lf 10805829789)) (node (lf 132503030800529) (lf 1153054011597390000) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 10671480967) (lf 127008023044231) (lf 3408225) (lf 10671480967)) (node (lf 87421711769739) (lf 120410953375891) (lf 1917091) (lf 87421711769739)) (node (lf 10773348927599370633250) (lf 121510263619740) (lf 16644014200) (lf 10773348927599370633250)) (node (lf 12685058227) (lf 134706483601589) (lf 12685058227) (lf 12685058227))))) (node (node (node (node (lf 1335431) (lf 16443187381) (lf 16712130775) (lf 1335431)) (node (lf 97316511015049) (lf 7047094345) (lf 3309933) (lf 97316511015049)) (node (lf 120409073885339) (lf 7852466261) (lf 1335420) (lf 120409073885339)) (node (lf 1482921) (lf 133606435250403) (lf 1482921) (lf 1482921))) (node (node (lf 13356032135) (lf 103366643826858) (lf 1711436585662906428) (lf 13356032135)) (node (lf 10403111059) (lf 13758980235) (lf 10939924496) (lf 10403111059)) (node (lf 103914386186381) (lf 119311441649815) (lf 1966147) (lf 103914386186381)) (node (lf 15637881001) (lf 66527500509225) (lf 15637881001) (lf 15637881001))) (node (node (lf 10403045515) (lf 17248526513) (lf 3440927) (lf 10403045515)) (node (lf 14429642887) (lf 14832738445) (lf 15369207836) (lf 14429642887)) (node (lf 1288046537603203086) (lf 16711885015) (lf 1917024) (lf 1288046537603203086)) (node (lf 12685025453) (lf 1639370194458083372) (lf 12685025453) (lf 12685025453))) (node (node (lf 112711552966797) (lf 125358554317000) (lf 3162443) (lf 112711552966797)) (node (lf 972878684649324680) (lf 16174948497) (lf 16107421726) (lf 972878684649324680)) (node (lf 10805829777) (lf 53332555817045) (lf 16644882552) (lf 10805829777)) (node (lf 32439284424723) (lf 1108019665061036242) (lf 32439284424723) (lf 32439284424723)))) (node (node (node (lf 89070240874630) (lf 9002857885867424759956) (lf 1117028513516142806) (lf 89070240874630)) (node (lf 114910844559497) (lf 15638012103) (lf 3252619) (lf 114910844559497)) (node (lf 120407194820747) (lf 14295916693) (lf 1884214) (lf 120407194820747)) (node (lf 1876149) (lf 958565) (lf 1876149) (lf 1876149))) (node (node (lf 13490004103) (lf 1548349) (lf 17249018097) (lf 13490004103)) (node (lf 14161240211) (lf 1053962173263995018) (lf 9664462864) (lf 14161240211)) (node (lf 121508719730837) (lf 135804116066455) (lf 16107880534) (lf 121508719730837)) (node (lf 102815948431499) (lf 136904835915977) (lf 102815948431499) (lf 102815948431499))) (node (node (lf 13624369291) (lf 140750106329248) (lf 3424567) (lf 13624369291)) (node (lf 10134659209) (lf 13624729743) (lf 16241623068) (lf 10134659209)) (node (lf 87971601760398) (lf 1794139) (lf 1884261) (lf 87971601760398)) (node (lf 15906349229) (lf 1067481769849749676) (lf 15906349229) (lf 15906349229))) (node (node (lf 2080514063) (lf 14430052551) (lf 3359063) (lf 2080514063)) (node (lf 32437673631771) (lf 12470404363979179180050) (lf 1335350) (lf 32437673631771)) (node (lf 1319057) (lf 68725718605853) (lf 16644915320) (lf 1319057)) (node (lf 133603213598867) (lf 1099011914909499570) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 10134560903) (lf 16711622837) (lf 1693419987324829752) (lf 10134560903)) (node (lf 7674638247921714299016) (lf 14027399305) (lf 3187075) (lf 7674638247921714299016)) (node (lf 6862900449933387776138) (lf 14832803989) (lf 16643981366) (lf 6862900449933387776138)) (node (lf 1384489) (lf 2007269) (lf 1384489) (lf 1384489))) (node (node (lf 900812294115631238) (lf 12685107381) (lf 3195139) (lf 900812294115631238)) (node (lf 14295474325) (lf 14027432139) (lf 16107307024) (lf 14295474325)) (node (lf 8117414157133615939732) (lf 1108004270018969750) (lf 15436824666) (lf 8117414157133615939732)) (node (lf 837764100167843978) (lf 9150634525732254580904) (lf 837764100167843978) (lf 837764100167843978))) (node (node (lf 24740957921293) (lf 614467) (lf 3350935) (lf 24740957921293)) (node (lf 14564139159) (lf 13960265870) (lf 10603642910) (lf 14564139159)) (node (lf 53328528793629) (lf 1558295504352788506) (lf 1966181) (lf 53328528793629)) (node (lf 16174686381) (lf 141303419314385) (lf 16174686381) (lf 16174686381))) (node (node (lf 9731956871) (lf 15503909063) (lf 3391835) (lf 9731956871)) (node (lf 32437673615371) (lf 133605361361107) (lf 1876131) (lf 32437673615371)) (node (lf 1466531) (lf 121510733455517) (lf 1966204) (lf 1466531)) (node (lf 7852171315) (lf 13724936101521842143284) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 11208351879) (lf 16711622825) (lf 9445854497302812229816) (lf 11208351879)) (node (lf 5570256915) (lf 1663051) (lf 3416479) (lf 5570256915)) (node (lf 8043618172539877081226) (lf 1540279456911376406) (lf 15704997946) (lf 8043618172539877081226)) (node (lf 15637749927) (lf 1108013067185963174) (lf 15637749927) (lf 15637749927))) (node (node (lf 9597722763) (lf 12685058205) (lf 3547567) (lf 9597722763)) (node (lf 10671546515) (lf 14832771277) (lf 10940022812) (lf 10671546515)) (node (lf 1302559) (lf 53332287348809) (lf 136354072559706) (lf 1302559)) (node (lf 11879686315) (lf 129758144512170) (lf 11879686315) (lf 11879686315))) (node (node (lf 95118293049483) (lf 1679561) (lf 3342661) (lf 95118293049483)) (node (lf 14564139145) (lf 16174948557) (lf 10603986974) (lf 14564139145)) (node (lf 88521357631633) (lf 120960977617050) (lf 1876092) (lf 88521357631633)) (node (lf 16174686353) (lf 1153054011328954544) (lf 16174686353) (lf 16174686353))) (node (node (lf 711647915559436422) (lf 1035945575462789254) (lf 3440993) (lf 711647915559436422)) (node (lf 102814874558611) (lf 133605092909203) (lf 1966243) (lf 102814874558611)) (node (lf 1384611) (lf 1585320401323098192) (lf 1384611) (lf 1384611)) (node (lf 12148170901) (lf 1103514964915290292) (lf 12148170901) (lf 12148170901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb522bfc29304cd 0xa2c16a458185b6 0x1284221458385b2 0x1616024807e8887) (w 0x124a2c3c2e105a9 0xe1c1ce4493892a 0x162e1a282668b13 0x163629b80f90a39)) (q (w 0x11422c7c44308f5 0xaa41ad44518942 0x164e0cf83b88b23 0x15fa2cac01d05ad) (w 0x166616b8597856e 0xb84172c2e504cd 0x167615382668b37 0x532224c43f0891))) (q (q (w 0x53a2cfc14f014e 0x31c19b45a18186 0x16662cc82d88b47 0x16960bb81ef001d) (w 0xcda2d3c2070801 0x7c22d4c28b0526 0x3140a745ab83f6 0x10f621e844e8b5b)) (q (w 0x11d2227c58f0705 0x16be23d84758942 0x1114229c49f08a5 0x13ce279800e8b63) (w 0x3a2d9c4750935 0x13d400745b58a0e 0x13c6278800e89eb 0x162a2dbc27705a1)))) (q (q (q (w 0x2408c458b8686 0x13dc00741198236 0x78c110411b84ce 0x11c624a847089ef) (w 0x16e618f8495888e 0x111a237c4a108dd 0x29c066443d887a 0x13be277800e8943)) (q (w 0x142c28483410a2d 0x16ee237847a8a13 0x53224ec49f0939 0x16fe08685bd80f6) (w 0x64222dc45b04b9 0x52a283c55f0a0e 0x1706084855f817e 0x170e114804d044d))) (q (q (w 0x11da2e2c387077d 0x75c12845c7893e 0xc5c09780b88b93 0x12c03f40b98412) (w 0xd6a097c2d705a2 0xe5c1f345cb8556 0xbd419a45cd8722 0xa541db42f58686)) (q (w 0x14ca2e7c3dd07b2 0x1746262854d06de 0x174e0e081cf0781 0x17561ca82c107a1) (w 0x175e130826505d1 0xcca2ecc1650295 0x140c00742f185e2 0x114622884908a07))))) (q (q (q (q (w 0xf3a248c2db05ad 0x102c2b243cf872a 0x102429845db881a 0x10d22eec5db0a56) (w 0x5f4000844b092e 0x112e14d8036886b 0xb5a2efc28b04fd 0x177c16a45e1804a)) (q (w 0xb8c13345df85b2 0x10fe21f84548bc7 0x11560bc83910715 0xf0a2f2c07d029d) (w 0xb622f3c04d009e 0x12c1e145e98552 0x30419945eb8092 0x76404945ed8b16))) (q (q (w 0x119e24b84668bdf 0xd8a2d0c07d0b41 0x9dc16c45f185f6 0x17d618882668be7) (w 0x17de15f85a9066a 0x99a2fcc26f05a1 0xce22fdc3130536 0x69c1da45fd84f2)) (q (w 0x108a0d3c41b083e 0x80c12841a5834a 0x79c21a420384a6 0x82c20041e583ca) (w 0x5fe0bf800e83cf 0xe221dac0710299 0x162c2d143898722 0x168e18a83e6886b)))) (q (q (q (w 0xb422ffc2f706be 0xa3419a46018552 0x163c1c046038672 0xd7a303c1410c0b) (w 0x1112304c3630572 0x10341c5449f893e 0xa2c1d0438b8816 0x10f40a2460b852a)) (q (w 0x3e40a0460d8422 0x18460b5824e8c1f 0x183c23bc49f08ed 0x107224fc0f906aa) (w 0x163c1c2441d880a 0x185607781408c27 0xd5230bc2770671 0x11c16a461986d6))) (q (q (w 0x16bc1c0461b809e 0x115c235461d86a6 0x11ae00082a10876 0x187e03c8163029d) (w 0x502310c43d0421 0x16e40a046138c26 0x76412945b9817a 0x189611d86108c47)) (q (w 0x38222fc45f04b9 0x35404946278056 0x18ae219842c8c53 0xb42316c1b50b49) (w 0x84168462f85b6 0x8d4110463185aa 0xb44318827e8c67 0x18de05e81408c6b)))))) (q (q (q (q (q (w 0xfdc22e84790919 0x11c418e43f784ba 0x66c211463988fe 0xe8a0cdc3b1073e) (w 0x106a2c9c39d0b26 0x18f61d4863b885e 0x18fe18f85bb06fd 0x100212ec45d04b9)) (q (w 0x11761f383f10402 0x6da320c23b0451 0xcc2112c2250382 0x5e41c4464384ee) (w 0x64e0b981928713 0xffa0cac1730329 0x5dc0f943ff872e 0x6de0ba81b683e7))) (q (q (w 0x7c20dcc1750371 0xe5c2d341f182ee 0x10061cb84008b4f 0xee21d9c3930765) (w 0xe541e843b98726 0xede1c983b687a3 0x17ea2d5c1770b55 0xc540f345fb872e)) (q (w 0xe2e0bc838a83cf 0x185a31ec4050c79 0x5dc1124617881a 0xa8612b82a0844b) (w 0xf1a1fac38f07e9 0x96417743c7871a 0x95612a826c84b3 0x66a136c0c105e9)))) (q (q (q (w 0x95c235419b880a 0xbd621d800085df 0x221bc4370001 0x11340be40018872) (w 0x122c232828882fb 0x10e622c84408513 0x10da21dc49708c1 0x123c0be44378932)) (q (w 0x6244800082fb 0x972220c47908d1 0x115c17a425d88f2 0x5ce0b9800e85eb) (w 0x3a0c1c183001d 0x5d4007417982f2 0x5de0bb800e82eb 0x3a0c0c181001d))) (q (q (w 0x13e4007444d89aa 0x116627f800e88af 0x3a230c4bf001d 0x13f400744658a0a) (w 0x3e253800e88d3 0x642003c0070321 0x340c8400b8016 0x6461cb81e6801b)) (q (w 0x18ca0f3c26905a1 0x1c0bb446b81e6 0x3c431b44798016 0x122e18585a28913) (w 0x123e1f4830d07e1 0xd5224bc04b055d 0xdbc07984290b66 0xfe431e436f846a))))) (q (q (q (q (w 0x129e12082508933 0xfaa25fc0ab0605 0x1408e44d585d6 0x13e60e283d0823b) (w 0x13fe1de84fd8786 0x121a282c01f02e5 0x6f42d1c3c704ba 0x1d603a814e8b67)) (q (w 0x18ce0eb823904a1 0xcd227fc2a909fd 0x8419c464585d6 0x192606283348c8f) (w 0x942242c485078d 0xe1c22e464b83be 0xe1c1de464d8812 0x194611f800a8c9f))) (q (q (w 0x100231cc6390701 0x9f419b46538416 0x7f40f9427d881a 0x195e22781408cab) (w 0x19660da81030455 0x162232dc4090859 0x6c411545898812 0xddc133465d8472)) (q (w 0x77c129465f86f2 0xf0c16284f88cc3 0x9c0c944f9877a 0x10b2013c39f073a) (w 0xc242cb4663880a 0x19961e483bc8b2f 0xd261a5834904cd 0x15fa1a5c21d04a5)))) (q (q (q (w 0x108a2bfc311057e 0xd7a333c431043a 0xafc13346698202 0x19b603180928cd7) (w 0xe72126c2390499 0x1e40a6466f84ee 0x19ce18485908ce3 0x6da33ac2a504cd)) (q (w 0x165419b4677838a 0x119c150459584f2 0x197c1b0446788b6 0x19ee02482d48cf3) (w 0x19ca33ec2ad0786 0xa9433246738622 0x19fe05e81448ccb 0x99a340c29f05a9))) (q (q (w 0x12341fa468385f2 0xae42fa468584ba 0x7e418386848d0f 0xc1e15682d483f3) (w 0x7e621481f90849 0x44e180811306c5 0x178a2c3c2a50b0d 0xb8c2fc45e385be)) (q (w 0x1a2617f83348bf3 0xb5a345c42f0cc5 0x125e13b85b7092e 0x1a3612f82650699) (w 0x1a3e16c804f0299 0x7c2348c0bd0c1d 0x11dc0a341fd83fa 0x99a349c0f906aa))))))) (q (q (q (q (q (q (w 0x9a424846958cca 0x1a5e04380368923 0x190a334c3010cd1 0x9dc20683370156) (w 0x2bc05386168d33 0xe7414c85928d37 0x1a7e16082668d3b 0xffa350c23f0265)) (q (w 0xaf403443ff8626 0x1a8e0798352857b 0x5ca2c9c3870b25 0x13ba0b9c0230156) (w 0x10cc28946a581f6 0x1aa61c383c28d4f 0x10a2355c0c309dd 0xc242cc46ad846a))) (q (q (w 0x10ac2fe8279066e 0x1a9607e86a48bfb 0x532357c15b0a15 0x3dc17a46b182ca) (w 0x2c27740f581ea 0x145207bc50d001a 0x143c14682990b12 0x1c07b42f58a22)) (q (w 0xc4c18483e681ef 0x10241c386950d67 0xbd428685150a1e 0x1aca17ac5130a22) (w 0xc2418146b5870e 0x1ad620486b48d6f 0xd6a35cc36b06fd 0x12fa35dc361015e)))) (q (q (q (w 0xfbc20744bf8612 0x16bc1a843ef8712 0x143407b43518702 0x103e10c825281ef) (w 0x93a2d7c42b03b2 0x75425346bd842a 0x1afe0f78228894f 0x1b06120823f01ed)) (q (w 0x1b0e09c80a30279 0x1b1603b807309dd 0x13f6327838709f9 0x1b1e0f583fb07d1) (w 0x4d409b81cd00d1 0x29c30d84ee80d3 0x85410c80f68d93 0x1b3613882668d97))) (q (q (w 0xb5a367c15b0979 0xd72368c27900ee 0xb4416c857f008e 0xb8c168435d8556) (w 0x1b56160867c8da7 0xcda36bc20103e5 0x5da36cc33102e6 0xc2c33546db8152)) (q (w 0x7c2335c36306c2 0x1b761f883e70402 0x165e16b8597066d 0xfc236fc2fb07e1) (w 0x80617d83e70402 0xbec10081f107e1 0x1a3e03d868e8403 0xe741d1819f0325))))) (q (q (q (q (w 0x1b8e21983de8dc3 0xef2372c4310859 0xe8a33bc3c30cee 0xa2c33546e784ee) (w 0x532145c2d905aa 0x9dc37046e9821e 0xbcc1a183348dd7 0xa7c1e283c08ddb)) (q (w 0x1bc615f82e88ddf 0xe441c9866f0aa1 0x17cc2cb86168cdf 0x75c126459784ee) (w 0x1bce13b83a0849b 0xe8a37ac1cf07a1 0xcda37bc01f0042 0x941d1427384e6))) (q (q (w 0x1a0616d86808df3 0x9fa37dc28f04fd 0xaec1e146fd851a 0x19404e46ff877e) (w 0x1c0e1ba83808e03 0x8aa382c3cb077d 0x1bd637f83bf0dea 0x108614982950841)) (q (w 0x157400580070a05 0x2c00384f08e0f 0x44411644f18a36 0x1c2e085855e8e13) (w 0x1132278c00d09e1 0x3427080070016 0x123c2d3470d89c2 0xb041e745a787d2)))) (q (q (q (w 0xe8a387c3d907be 0x58c03a4711870e 0x1c4e185830282c7 0x134a38ac02f01c5) (w 0x150238bc36b06da 0x130e38b84c306ea 0xfba2a0c1a301c1 0xfcc26a43ef8812)) (q (w 0x130e26185d089ab 0x1746218821b04a5 0x5bc38bc03301c5 0x1c6e14c83b88e33) (w 0xa6614c828d0b11 0x18b40f880090ced 0xf9c1f883fb0e3b 0x139a38fc3870812))) (q (q (w 0x1ad413386658cca 0x1c86138838709c2 0xfec38684310335 0xe1c36a419b870e) (w 0xab427e82ad0c9e 0xfa431e80b1089a 0xe1c20487210336 0xa94341419b84f6)) (q (w 0x7140d9864f089a 0x9c413d84e10336 0x99c17c844c8337 0x66c1e186ff055a) (w 0x9c413d838709c2 0x1bfc152871e8337 0x66c1f383f904ce 0x9ec1c3840909c2)))))) (q (q (q (q (q (w 0xe1c332419b84e2 0x12f40a981348367 0x10fc23d846b0702 0xd0418d847308de) (w 0x136427684df06d6 0xf0c316804d0086 0xbe426e844d055a 0x136c17582f7061e)) (q (w 0xe1c24781e30916 0x1c741e142f98812 0x114420943f9870e 0x9c25e83a508d6) (w 0x8940c281c30276 0x89626c81e3036e 0xeb41cf81990dc5 0xd0411287050e1a))) (q (q (w 0x12f20ccc2ad09be 0xdbc0e881cf0276 0x4ee27683c507a2 0x6dc0c283b9004d) (w 0x13640cc813b0b8a 0xab422685a5015a 0x13b41fc829f0596 0xfcc1fe831909ba)) (q (w 0x123c17c83e70b22 0x13ac0d982670916 0x9ec13884db0336 0xe1c20484e104ee) (w 0xeac133413b84d2 0x97c27e41998792 0x1b820cdc1990772 0x4ec1c384090006)))) (q (q (q (w 0x102436381b68367 0xfa40f581b6844b 0xff40cd42f98812 0xeec386822505f2) (w 0xe8c0cf84e1038a 0x4ec2c483870812 0xeac34a419b8366 0x1a7407341c589c2)) (q (w 0x16243708019038a 0xff422e8173041a 0x89417c820709c2 0x4ec1d181b30316) (w 0x7c20d9c3870812 0xebc33a41c58162 0x7141f4848f0802 0x6c40cd864f09c2))) (q (q (w 0xe8c0cf81b30e1a 0x4ec2c483870812 0x7c400286e08337 0x66c1f841c58812) (w 0x6cc38681b1038a 0xe1c20483a3033e 0x39a0cdc13b0b12 0xe8c37080230032)) (q (w 0x1ad424781fb03fe 0x139c38281990e1a 0x10241d1819f09c2 0x66c1df813b0b12) (w 0xaa416a4019870e 0x66611c822a8277 0x66e120823f0e19 0x66271801909d1))))) (q (q (q (q (w 0x130a0cfc40b0dbd 0x93a0d8c36506be 0x6ce10e823b0862 0x3da0e2c291006d) (w 0x3aa103c1d503b2 0x2fc355420d816a 0xbe61c8838a844b 0xaf218cc325097d)) (q (w 0x5bc2d742bd808a 0x6ce0b581b286df 0xd2a1c5c4330c65 0x3423c434b8862) (w 0x58e0618162873f 0x1172100c40b0401 0xe3c34243a38b9a 0x95e12b84668757))) (q (q (w 0x190a1dcc4090b25 0x103437343bb881a 0xfe620686ea878b 0x104e2a6815709a5) (w 0xfa2228c51b09e1 0x191a22ec48f0802 0xc08e4467803a 0x11ae154828a823b)) (q (w 0xf621e7c25f079d 0xeda1cac393072a 0x1bfc1e843b7879e 0xab42ef43bf877e) (w 0xb2403543cf8006 0x1574006870680d7 0x2c00681788593 0x4821e8c391000e)))) (q (q (q (w 0x17d201ec03d00aa 0xce619a8339051a 0x109a1dbc3b70e1d 0x139a239c35309aa) (w 0xaa431a44798866 0x10741ff8422897b 0xec610d84050762 0x34005800708d1)) (q (w 0x1c0ba43ff8aaa 0x1c27a44bf801a 0x3a269c00b001a 0x3a26ac46102b6) (w 0x150c26944d98016 0x34003845689a7 0xf7a26dc5510016 0xce41af43df85ce))) (q (q (w 0x94226ec2fb0c12 0x1b6c19a416782ce 0x4cc032837a89c3 0xe4c20d44eb826e) (w 0x7541284397872e 0x129e21584a68837 0x3e40a1c06f0285 0x146e219852e89e3)) (q (w 0x117e1b9837108bd 0x150e07f81e90451 0x2722a8c0fb0abd 0x3f41da455582de) (w 0x157e1548630876b 0x164e03982ab05a9 0x121220ec3a90839 0xa941e0417d82fa)))))))) (q (q (q (q (q (q (q (w 0x123c18143c98792 0x171c239448587e2 0x8543084473893a 0x85c20f45af847e) (w 0xdac32b45cd87f6 0x724099461181f2 0x18ce1b686a28c5b 0x18f62c186f105a9)) (q (w 0xf7a321c165081d 0x196c295464783be 0x874127451b8a36 0x146e28d85308a57) (w 0x11ce1b580f908e5 0xf0c2f5804d0515 0x19d637d86008ccb 0x11ce07c84f708e5))) (q (q (w 0x72e0df81cb0781 0x13de1b5860509e1 0x14fe2be836b0a7d 0xf7a00cc01909c9) (w 0x188431b43ad875a 0xdac21343df817a 0xf361e683c08c43 0x13341a086050911)) (q (w 0xa7401b46838aea 0x181e0788606853b 0x181225fc00b097d 0x1a0a244c48906da) (w 0x1816266851306da 0x108a303c36d0c0d 0xad42d943a98752 0x4e215ac425084e)))) (q (q (q (w 0xc4049442380c6 0x1c00684d8884b 0xc002811e89b3 0x158c1c3856a8b67) (w 0xddc05b81348d07 0x1a1605a80e086ef 0x3820eec1dd0759 0x3423043ad8062)) (q (w 0x1162230c00b000e 0x1a560058007001a 0x1a8e2b8836b0a71 0x93a1ecc1cf07b1) (w 0x6fc25f46ab82ca 0x64e0038192837f 0x128e0ab81590945 0x13b225fc39f0909))) (q (q (w 0x62c0f044138826 0x5bc33046c7830e 0x128c36784a48cc3 0x13160aa84c4894b) (w 0x106a244c1570911 0x56427b46cf8472 0x341e884be89ef 0x2c00384f2897f)) (q (w 0x156434a44f3801a 0x13ce29a84f28d2b 0x134229ac4b109b1 0x95418f46df86ea) (w 0x7540ef86948dcf 0x15f636f857c8dd7 0x5b436fc1d50495 0x1c1611f82c88de3))))) (q (q (q (q (w 0x13ca325c4330c95 0x18b2383c241047e 0x1bc2124c2410492 0xaec1ee46f18482) (w 0xb9c0ef84970b6e 0xf9434e83368577 0xf9630b82770cde 0x12aa24bc0770bf9)) (q (w 0x50403784ad01f2 0x90432844ab828a 0x936219824c895b 0x92a1cec3930739) (w 0xf022fec23b02da 0x9dc19b46518baa 0x1c760da83c28e1f 0x4da38fc2770b31))) (q (q (w 0x16bc26c472182da 0x128e0ac84a30962 0x12c60b584ad0495 0x6660d781030331) (w 0xf0a0d7c16f0c45 0x131c23044d982ea 0x8ec0b5824a88c3 0x188e11c86de898f)) (q (w 0x94207ec0fd0b79 0xf6621981d707b2 0x172621982410b91 0x129a035c1d100d5) (w 0x8f42a1416d82da 0x8f6217841c83a3 0x1baa20ec4330c8d 0x10342cb44a783b2)))) (q (q (q (w 0x165e21986608a87 0xec20afc15f0769 0x102c26e43b1830e 0xe561ca85ce876b) (w 0x5f226ec38d0b45 0x5c40f2417d871a 0x79620583e482e3 0xe361c3840907cd)) (q (w 0xec21f2c1650b59 0x55c30343b18862 0xaee21982ba8b47 0x173e11c82370591) (w 0x181e11d81070455 0x92a323c23f09a5 0x3cc29b4661847e 0xedc1ca46df8992))) (q (q (w 0x12bc26284de876f 0xbec1ad44af894a 0x8d4077822086b7 0x137e19d8644898b) (w 0x15d429783410a91 0x1bae0ec824a8c8b 0x19461568651060d 0x25a1dfc175077d)) (q (w 0x1aea094c09b0252 0x41433c47238552 0xbac1b286388e4b 0x38231cc36306c2) (w 0x19da393c0b302d2 0xc1412b47298552 0x4ca12bc35506a6 0x112c070430582d2)))))) (q (q (q (q (q (w 0xcc04a444b81ca 0x19ee028867a8e57 0x5e40c1817708b9 0x18be14f862e8e5b) (w 0xfc2397c5e305a1 0x164a398c0ad015e 0x12c16b459385ce 0xe761ce869c8e67)) (q (w 0xf12183c07b060d 0x9dc34c86d902f2 0x1d606580748d33 0xefa064c0c90d11) (w 0xfaa1dfc1790302 0x17ac0a643ef87de 0x1a7616083bc8d13 0x86010801d066d))) (q (q (w 0x134a39ac0f906a5 0x102c06447378946 0x97c130837a8193 0x1ce6038846886f7) (w 0x69a0afc15f08d1 0x114c23941a7872e 0x86c0d285d0872f 0x9d421a41a58862)) (q (w 0x6241c980268437 0x2a41f842758722 0xe4620583350dba 0xe4e05980c101c5) (w 0x10d60f885ab0419 0x11ce08180ff02f1 0xf722e8c0d10265 0xc8239dc3cb0396)))) (q (q (q (w 0x8d428e4321892a 0x100c2e6473d8992 0x101e203842c8b9b 0x1a6239fc36b0af5) (w 0x10bc1d447418042 0x1d0e03982d68753 0x140a3a2c15301f9 0xb223a3c0c3017e)) (q (w 0x90411f81270bde 0x1d163a287468bdf 0x18a60ef86290b2d 0x1c40a680410ae6) (w 0x133c0ad84b90e8e 0xb223a2c1530e8a 0x2d404986f103b2 0x15ca3a4c0cf01a2))) (q (q (w 0x354258474b83be 0x11c3a580930062 0x1d2e25c855d00b6 0x3ac3a6c2150591) (w 0x4f42bf81d503b2 0x15743a480950126 0x1d4604682d68e9f 0x92c3a6c2190e99)) (q (w 0x17bc3a780630ea2 0x140c00e8017004a 0x133c25c80a70e96 0x5c60dd81708bdf) (w 0x88c1aa84290076 0x11d424e81470442 0x11ec23e8449087e 0x3e41b5837f0906))))) (q (q (q (q (w 0xd34184835f0a7a 0x3ac19d83490526 0x31c28a809b05b6 0x156c2ae8011002e) (w 0x5c23a5c0bb0a52 0xd54214803b0026 0x12740a382210446 0x11f4224843f08ea)) (q (w 0xdfc31f848308f6 0x14c429e80f906d6 0xb6c19d851506be 0x26c07580ab0182) (w 0x65c3a580310a06 0x4ac09882c90af6 0x92c291822f047e 0x2ec294855b0bfa))) (q (q (w 0x18c3a6806500b6 0x99c14685988077 0x8fc10687210622 0x76404582c9016a) (w 0x18c032874d0076 0xee26784e90aba 0x8fc16481d90849 0xec3a481330482)) (q (w 0x15fc075403b899e 0x1cc2814171826a 0x157404e81710142 0x79c18f40a1803a) (w 0x51c14f844708e2 0x14f41b580f90d26 0x30419d835f0a62 0x4c428180eb0156)))) (q (q (q (w 0x28401f80850256 0x8fc164857b0062 0x2ec2fe824b0a46 0x2163a6801d00da) (w 0x76416480b50d41 0x1bc2041c0850106 0x20c03182410ba2 0x12e426785ef0076)) (q (w 0x1d14274815902ae 0xafc172403b82a6 0x4cc18b80d9013a 0x18c12086f10272) (w 0x99a041c55d03aa 0x3a404e829305c2 0x2d416481d90062 0x20c3a6855d016e))) (q (q (w 0x4cc0188704810b 0x20c3a6808501c2 0x28637582c8810b 0x4c63a680b50256) (w 0xc404586610591 0x1d34042813101c2 0x55c25c84cf0106 0x54c0a584e902b2)) (q (w 0x22c07040838076 0x21609381230496 0x21c047868705a9 0xb2411f824b027a) (w 0x38407280310066 0x282098c74d0aba 0x2140988125016a 0x15fc04e40858e9a))))))) (q (q (q (q (q (q (w 0x17242b940a181c6 0xeb41644085810a 0x12e404284ce8263 0xec0a9815902ae) (w 0x1f428140858106 0x3ee0a7804701f6 0x133c0ad80790971 0x214274814f01f6)) (q (w 0xee01d81530106 0x272041c08d0279 0x152a042c13501b6 0xa34300403b8076) (w 0x73404e40db8526 0x11dc1ab40fb838e 0x25c022806a832f 0x125418e406b85aa))) (q (q (w 0x6f40dd8222812f 0x6f617383dc8377 0x8aa0e6c2a906c5 0xdac1c041e78476) (w 0x88610c8624841b 0x48c172c01d01c5 0x48e015809d0136 0xb5416b82a30d99)) (q (w 0xdb41aa43578b36 0xd64057830286db 0x41c32043ad8616 0x182c1808504884b) (w 0x11de204866b06c6 0x1fc1f583150b35 0x1b840bc810b015a 0x102413a847706b2)))) (q (q (q (w 0x196a1acc2d105b2 0x182c1d082e907ae 0xb641ac8077003e 0x7e20482d1057e) (w 0x1b8433582e30d05 0x9d400f8003008e 0x7e20482d905a2 0x94412781a1037d)) (q (w 0x9d6079836c8343 0x1454274803b0cfd 0x14ec07c852086b3 0xe8620283a886db) (w 0x13121d4c16b0341 0x18bc32b43d78b62 0x14c223bc0f9093e 0x157405d80bd0a86))) (q (q (w 0x13161548664892b 0x14160eb81db0591 0x1c3a290c1690e2d 0x7ec0d045b1881a) (w 0xa6c2fa45d1849e 0x4ca14dc0e101ca 0x24404140ff81fe 0x24621884068107)) (q (w 0x101e05e83210cfd 0xb5a1bec31506f9 0x185215bc2d9056e 0x1bdc03f43d787ae) (w 0x17d61a083808bdf 0x4ba2fec3410add 0x86412546258e86 0x10c42e6462f83b2))))) (q (q (q (q (w 0x18be0b7862e8b9b 0x86a0aec15d0aa1 0x10343a0421b84be 0x48e0b4812284bf) (w 0x95a2a8c0030c49 0x98c10d4257871e 0x98e20686988437 0xe3e10c8215000d)) (q (w 0xea2312c59b0da1 0x1c7c36c43a98b5e 0xf1437b82770006 0x1a7c16a466187f2) (w 0x12c33545838b06 0x10409e4665808e 0xda08cc11f0232 0x39e07380e502de))) (q (q (w 0x1002335c047023d 0x30439343138626 0xe4e2c583928d27 0x1c9208cc119026d) (w 0x5a404c46998556 0x1a862eb83028d3f 0xc6a333c3490ccd 0x540a7431b8b76)) (q (w 0x17e2366c1530186 0x1b4613785e30e66 0x19b207fc0b301fd 0x100c0d346d98056) (w 0x3a410280e2834f 0xb5c0258262840b 0x12e20685950b6e 0x8a411581eb0341)))) (q (q (q (w 0x8a61c3873083d7 0xbcc24786b309c1 0x1386219865a84c7 0x36e33980db04cd) (w 0x162c1a182a50e5d 0xf0a2cac5b104ee 0x102438842f985f2 0xbec20584668787)) (q (w 0x6a60d4829c8817 0xa6635a829904cd 0x19da14ec2b90c61 0xafc14e4467854a) (w 0x16de00e85e0853b 0x19c0e982c50271 0x2ac05381cc83a7 0x17433d80528bc3))) (q (q (w 0x14e039861b054e 0x10bc16b85e90d41 0x10be21984cc80bb 0x18c6134806d080d) (w 0x1cc418085ff0745 0x8c37c45ff8856 0xb9c2db46738856 0x7f40c883ea8cf7)) (q (w 0x1a8606285d88323 0xe3632d84190719 0x6da20cc2b704cd 0xb7c1e482a50e76) (w 0xb7e3378660854b 0xf2613b866f0831 0x106611f82410019 0x53c0a881610239)))))) (q (q (q (q (q (w 0x19940db40cb8196 0xf5417181cb0782 0x47630082a90bd2 0x7cc05481090bb1) (w 0x8dc0fd86aa8213 0x4262b984330212 0x17720a8c3b10ac9 0x514221847b0bea)) (q (w 0x58405e85dc82c3 0x6c431581510af2 0x1454109824d0592 0x152c05680b103d2) (w 0x183424a85648163 0x54c2b9816b0162 0x2403f81e30a2a 0x13a425c806f000a))) (q (q (w 0x1d3412940b18212 0x10cc282838b02a3 0x2c60f480b10ae6 0x1d341c5865d0ad5) (w 0x188c098416182de 0x294058816f02c2 0x29605680a903d2 0x15e4058c3410e05)) (q (w 0x8f42bd81318bba 0x11ec2b985650c56 0x58601d81450886 0x15cc0d8c5dd0c55) (w 0x14540b080bd036f 0x13a425c806f099e 0x15ca0b0c16f02d6 0x58412781e98866)))) (q (q (q (w 0x1b5c32a81090a96 0x29605281f303f6 0x89a084c2db0abd 0x8ec052855d0752) (w 0x2c42a5416183d2 0x12e40aa80b1836e 0x173c2bd874d035e 0x110c23d85790472)) (q (w 0x2c20aac161099e 0x1af40d040b182a6 0x554113857b0162 0x11ec2bc80a50aba) (w 0x2960b084cf0886 0x1d3412781af0b9d 0x6da058c16f0d9e 0x12e4037813f06b2))) (q (q (w 0x1be0f480b1014a 0x17640a6807b0e8d 0x179428140a582ca 0x1704052810d0e8e) (w 0x1be03784e902ca 0x1bc21886630ac9 0xb240b7820280df 0x77c0de81dd0796)) (q (w 0x15b42b985650866 0x2ec39f8476814b 0x2c62ae82770b2a 0xcf40fc81bb09b9) (w 0x18442fa82b1067e 0x14a41b58619041a 0x2f42bd80f90ab6 0x15cc2b280b10a62))))) (q (q (q (q (w 0x171c24e847b0ada 0x13c4222844308a6 0x13a405284b902b2 0x14f403785230a2a) (w 0x9ac14440b18a96 0x5f416e8029074e 0x15c176825705de 0x18cc090805900aa)) (q (w 0x133c07986ad04ea 0x10cc28081f50b5e 0x10e424083410ae6 0x188423d84750906) (w 0xdac2fa847d093a 0xa428282528053 0x15cc219824f045e 0x105c1d283d88053))) (q (q (w 0x59401482130e9a 0xd042fa847f0926 0x159425c868b0af2 0x15ec1b580a50ae6) (w 0x152c29e806f0a46 0x1592014c0b10076 0x1ec0a585030d36 0x5941f285a1018a)) (q (w 0x1f406540558a62 0x2c4014805480af 0x15626287288053 0x80c12885d307a1) (w 0xe6c2f486010112 0x10b402a836f08aa 0x15742b6816f0552 0x54202cc02900de)))) (q (q (q (w 0xe6c2b983d9023a 0x15b421680550732 0x1594014806f0aba 0x10b433181308053) (w 0x3bc0a1844308f6 0x5942a584cf09d2 0x1bc291802902d6 0x159402c84b90076)) (q (w 0x212014c1e90af6 0xa7c30c403b82d2 0xc7c248838480b3 0x111c221847108f6) (w 0x21613086d080df 0x22618a830b07d5 0xa2052c2770095 0x67c01440b18786))) (q (q (w 0x3be1cb80288197 0xa2079c217041d 0x100c315410d89c2 0x100c014411d8052) (w 0x4c61fd80288243 0xfc401440f381e6 0x5462e680288287 0xfa424786530d7d)) (q (w 0x1c320aac1ef0e62 0x171401441618946 0x67e17d802882fb 0xa20d0c1ed0051) (w 0xfa401441b787fa 0x7a61f3802883bb 0xa20f6c3eb0051 0xe1c01441ef87da))))))))) (q (q (q (q (q (q (q (q (w 0x7d62d2802883e7 0xa20fdc3e30051 0xbcc014421787c2 0x93617b80288473) (w 0xa212bc3010051 0x1024014426b85fe 0xb262f880288513 0xa216ec3a30051)) (q (w 0x126401442e38c9a 0xbbe2c4802885db 0xa2179c48b0051 0x193c01442f7891e) (w 0xbfe32d802885f7 0xa2089c1130051 0x1acc01443018772 0xe1e35a802886b3))) (q (q (w 0xa21cbc6690051 0x13f401442018402 0xe6e2d380288733 0xa21d1c45d0051) (w 0xed401443a58dba 0xec62428028874f 0xa21dac6a90051 0x79401443b98d06)) (q (w 0xf0e396802883cb 0xa21eac7310051 0xd6c01443918722 0x326064802886b7) (w 0xa21ecc4bf0051 0x7c01443e187de 0x7ae0f58028803f 0xa20d3c1a70051)))) (q (q (q (w 0xa6401442298452 0x6460c880288533 0xa2131c2630051 0x17fc01443e38dda) (w 0xe361c6802887cf 0xa21f4c40b0051 0x55401440898112 0x1b0c08f81388053)) (q (w 0x132c0ab84e482ab 0xfb62ed833687d7 0x15521f7c4310a55 0x54c1a543f18062) (w 0xff609086e487f7 0x75436585970a25 0x102617385128807 0x1b2c07d80d50c3d))) (q (q (w 0x10240a9825302ce 0x1abc25440fb8806 0x142a07dc4c101f6 0x130407d84d702ae) (w 0xc5c14d40fb8d4e 0xa3416b416784ca 0x4b4075831104ce 0x54c07d809500ca)) (q (w 0x16dc250428d8a1a 0x8940ec86c10e42 0x143407580e10b16 0x81a112c0fb02a6) (w 0x16c1468225016a 0x54c04a809b00ca 0x4ac125409581f6 0x3aa112c0fb02a6))))) (q (q (q (q (w 0x54c112828d85ea 0x8fc103408d811a 0x1434075857f0106 0x166a041c0fb02a6) (w 0x2340498083016e 0x3ec0a9850d012a 0x29c00e84ee8107 0x54c146408d808e)) (q (w 0x25405986c4812b 0x4f2041c0fb0106 0x86410386c10142 0x3ec0a9850d042a) (w 0x7b204ac0dd01ae 0x18c04a40d7815a 0x25604180fb0d96 0x20c07d80630d95))) (q (q (w 0x24c0468132844b 0x85410c82070d82 0x20c06880fb02a6 0x166c04e4083844a) (w 0x38c10280b7040e 0x143404a82250106 0x74a041c0fb02a6 0x2cc13384ef0092)) (q (w 0x54c2868133016e 0x23607d86c101f6 0x3dc05a823f0609 0x1002046c0fb011a) (w 0x3de0f68095862a 0x4f4365821502da 0x2bc05686c10496 0x23402384ef0166)))) (q (q (q (w 0xac01980fb02a6 0x20c04080870062 0x206041808707f6 0x20c01886c101f5) (w 0x22c3648132811b 0x354067824b011e 0x3ec04681530056 0x2b42d5408f8106)) (q (w 0xc5417981ed08e6 0x5b404c82bf04ce 0x54c28686cb03aa 0x59c1a641d381f6) (w 0x14341d681d301ce 0x39e0a980fb0266 0x99c2cd82b905a9 0xac07385db07c6))) (q (q (w 0x54c1f780810062 0x20c019850d011a 0x1b2c14d4033811e 0x1434019806500c6) (w 0xce04780fb02a6 0x2d406c82070495 0x92a040c0fb02a6 0x4f4031808b0d96)) (q (w 0x20c04680810066 0x13ba019c0fb02a6 0x54c2d086a50b7a 0x142c0ac84d702ba) (w 0xce07d80330952 0x2a040c23b03d5 0x3a041c2150432 0x1182007c4f502b2)))))) (q (q (q (q (q (w 0x512046c53502b6 0x2a41d3408f812e 0x176c10080cb07aa 0x32e2dd8384812f) (w 0x136a016c02d01c1 0xa240c78189031a 0x942073c5590c56 0x15423440fb8476)) (q (w 0x5d40bc822d0313 0x2ac00e807b0db6 0x1674397418d81ce 0xb4a042c0e7010a) (w 0x65a0c7c0730b36 0xab422b40f981f2 0x3e430741978ac2 0x182c126826681f3))) (q (q (w 0x39c00e85b7056e 0x14cc07c851883a7 0x63e073818e81f3 0x151c1a080cb0639) (w 0x17a42b040cb8ade 0x2ac066801d004a 0x1a603484ae83d7 0x8c0f5828903a5)) (q (w 0x74e05580cd004a 0x16da040c0e70101 0x99413080cd05d2 0x7ae05581d30606) (w 0xc741c183410a7d 0x111c221847108f6 0x816090842c8403 0x3e6255820101f1)))) (q (q (q (w 0x812034c15300d1 0x47c03480f900ba 0xc3c132851b05d6 0x1c4c16c829f0606) (w 0xdac1a0835080bb 0x14dc2b385450ad2 0x3ac1c5838e80d3 0x1741fe806902a6)) (q (w 0x16dc16c82db053e 0xc28d82eb0176 0x1adc187801d002e 0x8c058830303d6) (w 0x2ac066802503a6 0xabc16c401781ce 0x17600e80250006 0x174058801709c5))) (q (q (w 0x99406680250046 0x5e05581d30606 0x15dc18e85bb0d71 0x2ec2a2853b0c8a) (w 0x10c40d3405d8a36 0xb6c15780b100ba 0xc17585b705b2 0x98400e80250046)) (q (w 0x19ec181830d04ca 0x3340e980170d6e 0x65c16840178156 0x2ac2cd8625014a) (w 0x5c11c832b064a 0x2141dc402381ce 0x2ac11c83c30bd6 0x5c196832b018e))))) (q (q (q (q (w 0x99c10e842080bb 0x17ac1e082170582 0x1fc0978585055a 0xcb402e80e70472) (w 0x5c06380230656 0xab42f183be8047 0x31c01182d905ae 0x5c11c832b0156)) (q (w 0x5ac09a402381ce 0x3e007844c80bb 0x5cc12f860b0791 0xcac192804b065a) (w 0x214011856a8097 0x8e00b832b0472 0xa9c022872b04cd 0x39c2cd8073031e))) (q (q (w 0x115c0638016808b 0x8e4011804b0156 0xa8c1814017802e 0xa240cb402384ca) (w 0x6040bf818307b2 0x30c05582a9055a 0x12e0738017018a 0xabc027807b0d61)) (q (w 0x2ac00b80c50046 0x12c23440698096 0x2ac06180690556 0x1ac400b404b802e) (w 0x1b82034c017031a 0xb62052c2d9003a 0x5c03481490096 0x940bc81888163)))) (q (q (q (w 0x1a4088810f0162 0x1a607380170156 0x11a4065807b0b01 0xbac05d856b05da) (w 0x146c18c804b002e 0x1a4181826104fe 0x2c6012832b0156 0x61c01383d30731)) (q (w 0xbdc33e871d03e2 0xed40f982fb02ea 0x2c4013c28904ca 0x94181826104fe) (w 0x1a402580ab0656 0x7403d8178804b 0x2ac14480a505b2 0x115c00b804b004a))) (q (q (w 0x1ec16c40698156 0x29600b804b004a 0x294034807d05b1 0x96012804b002e) (w 0x1c24181828905ed 0x5e414483b08097 0x5d436d804b0312 0x5e400b845707f2)) (q (w 0x5c06180e70156 0x1a60a9868e8097 0x175a052c2e70ad5 0xb2c01380a5021a) (w 0xc0c130806904fe 0x31402580030156 0x1ba2013c025002e 0x5c03d802502a6))))))) (q (q (q (q (q (q (w 0x9c30d814c80d3 0x5c025807b00d2 0x166200bc02502a6 0x9607383270686) (w 0x9bc013c5db0661 0x5c013404b802e 0x1740c88132804f 0xc5409c406982d6)) (q (w 0xe2402181e905ba 0x8ec08186590456 0x100421a81ec814b 0x4cc18b80cf016a) (w 0xfc32840b18272 0x19b202fc05f0086 0xf3425882e901aa 0x13432881850396))) (q (q (w 0x39c0b580470c36 0x33c0d5800a8187 0x8fc2e98245048e 0x17c06180b100d2) (w 0xecc05283910712 0x6540b5842d0122 0xcbc02580030776 0x18ac0738017004e)) (q (w 0xc0668027065e 0x13c0f38390804f 0x9c156838900a2 0xc06680170776) (w 0x17411d8190804f 0x12e030816b0266 0xca402580470049 0x9c06983470b16)))) (q (q (q (w 0x39c00180cd002e 0x12e2158252804f 0x136a02fc0e70959 0x64c1e880cd078a) (w 0x17240738215000e 0x39c133406182d6 0x246073858a80d3 0x17b2052c0e70bed)) (q (w 0x39c17140b181ce 0x36073800c8187 0x1a005c0e70015 0x39c2bf400781ce) (w 0x33e073865e8197 0xc02069c0e70691 0x39c1ae40f981ce 0x47e07385428223))) (q (q (w 0xe7a097c0e70515 0x39c2f1414981ce 0x626073868682e7 0x1c7a0c6c0e70671) (w 0x39c33c418f81ce 0x64e073872e8323 0x5c2050c0e70141 0x39c0df417181ce)) (q (w 0x65e073829a832b 0x13120d3c0e70b35 0x39c24b41ab81ce 0x72e07383a8837f) (w 0xe3a0e9c0e70b05 0x39c33341e781ce 0x7ae073869883d3 0x11aa100c0e706ad))))) (q (q (q (q (w 0x39c14c420581ce 0x8960738418840f 0x174202ac0e700a9 0x39c06d422d81ce) (w 0x59e073816681b7 0x20a123c0e70725 0x39c04b408381ce 0x39e19186fc812f)) (q (w 0x97e1dd80170b61 0x9860678101026d 0xaa42c885f9019d 0x2ec32b4265833e) (w 0x29c0c640a5814a 0x164430d82a5022e 0x67c2ed8265039a 0x6360868524822f))) (q (q (w 0x97a132c1f300a9 0xd6416f4267868e 0x9be2ed81f304be 0x2920c6c18d0a4d) (w 0x157a052c36505b6 0xa2e27f82a90d3a 0xb22146c26b02e9 0x1e403542998552)) (q (w 0xda41b383f680d7 0x1a2c2b4429b831a 0x1a41038272853f 0x9f414642738bb6) (w 0x63a146c5db066a 0x176c13e86f7070e 0x98c06142a383e6 0x7cc2ed800904d6)))) (q (q (q (w 0x9cc11c83348187 0xbea11cc5db040e 0x30c0ba80510daa 0x7cc11c86ff0546) (w 0x7cc2f5811e80a3 0xa34135838c8187 0xa8c02880c302ea 0x1460f982390dfe)) (q (w 0xa1419e83f50569 0x127423d8383041a 0x6341b584450886 0x5d61f981dc8187) (w 0x5020eec3410709 0x158a108c211087a 0xe7211cc56b04de 0x13c37a426384ee))) (q (q (w 0x13e0da83b503e6 0x15220dac2890451 0x8a626684e702ae 0x6d62b181b50ad5) (w 0x9ce0da80bf0bb1 0x874218837d083d 0x7a2146c0d30242 0x158414680cf075e)) (q (w 0x6d41af8609039a 0x109a0f4c12104ae 0x78c24e81ed07e6 0x2f430a83d7088a) (w 0x12c0f641e3846a 0x17d2146c313094e 0x7342b042a38b1e 0x6d60da825705fe)))))) (q (q (q (q (q (w 0x7a40da83b907cd 0x8143188600836b 0x86410a869483d3 0x14ec1b5857684af) (w 0xf1c0bd80c2854b 0x7e412e8487091a 0xcf42bb86190562 0xa941c08657067e)) (q (w 0x110c2e3849d08f6 0x14ec2ab8637088a 0x104429780bd0a92 0xc434a40c3831a) (w 0x54610e80eb02a2 0x89434a81a101e5 0x3cc0ec83f081e7 0x544069806505c2))) (q (q (w 0x133410e86f10166 0x54c0ac8157096e 0x144c2a481b50186 0xa32079c27309ce) (w 0x1c9c07580ab0152 0x61c0b580b30062 0x11ec106857682a3 0x12dc0ac86370886)) (q (w 0x39434685fa82f7 0x6dc27580a70e4e 0x89434a81a1041e 0x5ac059817b02a2) (w 0x3cc3228489099a 0x144c0da853b0a92 0x54613984e70a5e 0x112c12580a70c59)))) (q (q (q (w 0x5440c286f10482 0x13340b580b3000a 0x152407986450912 0x14bc28981b50a76) (w 0xa6a002c27309ce 0x10541c0820d03ee 0x110c141849308f6 0x16e430983df088e)) (q (w 0x3da0a8c0bd0c6e 0x4f409980ad015e 0x56425b806302da 0x85412b822502a2) (w 0x5ac00282130432 0x133405985750aae 0x152407986450912 0x14bc28981b50a76))) (q (q (w 0xa6a002c27309ce 0xe0410681f7050e 0x124c23d8415082e 0x184c10884470886) (w 0x185c2b140f38282 0x16002826b0182 0x116a000c18d0001 0x63421b40f7831a)) (q (w 0x5ee0c683aa82a3 0x117a07ac18d01e9 0x63415a4185831a 0x15ac1dc83bc831b) (w 0x6d60b285a08343 0x1bca0dbc5db07c5 0x2401341f7881a 0xa62158028804f))))) (q (q (q (q (w 0x97c04283090221 0xc8431b408584ee 0xaac0974111817a 0x158c0eb86e2825f) (w 0x3340a980e90106 0xa4416686fd0df6 0x1ec001827f0012 0x64c2b141f9825e)) (q (w 0x1ec03984af06ee 0xaac0a9812f007e 0xa5c2a841f983f2 0x90400f81388423) (w 0x84414980e90106 0x12bc0f5827105a2 0x2400180cd03f2 0x1ec01f80730556))) (q (q (w 0xaac1648153025e 0x1ce15582c8807f 0x7c13484070a21 0xfc097806d0ac2) (w 0xd8417580730a36 0x1ec00c82ab06c6 0xc6c2fa401f825e 0x1bec31d85170a12)) (q (w 0x5cc0c981e904d2 0xb1406d80190a36 0xed40d581fb042e 0xc2c00f80490782) (w 0xd8c175836106ca 0x4bc03d803f00e6 0x113a06dc0030556 0x64e0f4867f05b6)))) (q (q (q (w 0x1241da80db0ac5 0x126155812f003e 0x142c2a4817303d1 0xc2c00f80190092) (w 0x146c1b1836105d6 0x4bc03d803f00e6 0x2942a2401f8556 0x17542c984af0032)) (q (w 0x67c04481f10316 0xf3c17c81d306b6 0xaac00483c10276 0x11c082804d01da) (w 0xfe00f810f022a 0xaac00180970bbd 0xe2400f8115008e 0x16ac0f6403f807e))) (q (q (w 0x172c18a81670093 0x242578201049a 0x17cc2508115020a 0x54c001810f008e) (w 0xfc144801f0556 0x7c08780188007 0x74c0b981a080e7 0x7c02382ab05aa)) (q (w 0x15c40f184ca8113 0x172c1b2851f0a22 0x4540828089049a 0xc02385f30a36) (w 0x13415583b500e6 0xe01f8289003e 0x5e4001872309b1 0x51200fc6bb0006)))))))) (q (q (q (q (q (q (q (w 0x67c1af403f8176 0x141c0f38684809b 0x19404981d903aa 0x104c0ac84bb0056) (w 0x1a427681530a9a 0x6dc2ed85b50436 0x161c1c482dc80e7 0x15340ac84bb0c2e)) (q (w 0x180c19a8069068e 0x176c276807304d6 0x185c2b44073836e 0x1dc25d408984d6) (w 0x2242da854d02b2 0x18d2039c4ed00e6 0xac22c40898da6 0x5a407280e90166))) (q (q (w 0x8cc0dd842881b7 0x157c154801e821f 0x115c0868458822b 0x54c07e815d025f) (w 0x103a09dc1530b42 0x5840a2c43303b6 0x54c21985c90b5e 0x12dc0ac84e682c3)) (q (w 0x12d209dc13b02c2 0x9440e081cf02fa 0x132a0b3c43303ae 0xe540b3815b02fa) (w 0x75c12881cf0382 0x10cc10a821d011a 0x59e0a9813b028a 0x130c16d82690c7d)))) (q (q (q (w 0xc183868f0682 0x2fc06284d50a36 0x8f422584d10176 0x54c26584c90b42) (w 0xbfc2594169894a 0x82c104816902b6 0x94c12781d7011a 0x54c219814502ce)) (q (w 0x59e25b808d8276 0x2340b3815b0999 0x7cc1d2408d8276 0x87c06980ea8277) (w 0x92c378864681a7 0x5a60fb854482cf 0x16c09981ff0b85 0x9c0bf405b847e))) (q (q (w 0xb840484173818e 0x3a405c812b0076 0x1a4c0b980e1024a 0x76431780310432) (w 0x16a408d403b82a6 0x26c04181e700ca 0x364068866d0126 0x2e61258119016e)) (q (w 0x4e410a80630a0d 0x90428340d18496 0x304039411b847e 0x2e2039c66b008e) (w 0x141c03980630d86 0x46c12580d1042a 0x2e2039c1530076 0x4e40aa86c3008e))))) (q (q (q (q (w 0x85427980d180c6 0x342092c7070496 0x59c10a84d30482 0x54c039812506d6) (w 0x82039c3650076 0x18c0c0813d01ba 0x3461e880968043 0x40412582150042)) (q (w 0x85406840dd820a 0x49436c8180824b 0xec080810501ba 0x54c125807306ca) (w 0x1360398365009a 0x37611f824101a1 0x13601d8073009a 0x342039c03b01b9))) (q (q (w 0x1cc12582150076 0x33c01040dd82a6 0x604015821b0cda 0x3642d4809c8043) (w 0x41409c8133019e 0x3740318021004e 0x860a980730496 0x2cc13083450e31)) (q (w 0x54c03980210182 0x2bc06f83348043 0x18c0aa83050142 0x2406080b3001a) (w 0x13ac335869e80e7 0xc2c03481a700ca 0x28608c83350a42 0x24406f80cb0e01)))) (q (q (q (w 0x272050c1190142 0x46609680dd834e 0xe8c335842307a1 0x2dc06c81190172) (w 0x1cc2d5821d0142 0x1a52050c24b042a 0x31c01380610302 0x92c10a80730142)) (q (w 0x186010803b02a6 0x1ce1e880170749 0x11d424d81750c41 0x28622883d10e6a) (w 0xcd41a3831303dd 0x134c03980a105d6 0x1c1c0fe811b07a2 0x8fc120819b044a))) (q (q (w 0x1340108061045e 0x5241cd40218076 0x31c0df404d87a2 0x3fc0cc80fb0302) (w 0x8ec10a804d00c6 0x54c01084c70366 0x52411340218076 0x189a026c1d5032a)) (q (w 0x40c02d4061818e 0x85405a80610306 0x8401d8153009a 0x1340e8800c809b) (w 0x13601081d50076 0x63c2c3838907a9 0x21c04580910266 0x9b4060869301ca)))))) (q (q (q (q (q (w 0x39c1d2405b816a 0x63c02285870712 0x38404380910686 0x16c0c1802701ca) (w 0x11610a80b500c2 0x5241e883ef0745 0xec0a9804d008a 0x50a022c02103aa)) (q (w 0x13cc1b580a105d6 0x46c1e884d301a2 0x8fc0cd822503fa 0x754022822f0476) (w 0x862ed803b0042 0x1184386815709a5 0x55c32585488077 0x10bc20d404582a6))) (q (q (w 0x84317803b02a6 0xf2c0de4045808a 0x11e40ea84e509ce 0x84317803b008a) (w 0x15240ab84cc808b 0xea026c0190042 0xee0a9838b028a 0x10cc02281cf0379)) (q (w 0xec121804d03be 0xee0108045009a 0x8a401d82150b2d 0x10cc2d740218042) (w 0x92c0c5818703c2 0x12bc0a98215047e 0x9412f403b8042 0x3040c14025823e)))) (q (q (q (w 0x1a022c1870896 0xb606381e7005a 0x12bc0608027001d 0x1cdc0cd404d8042) (w 0x12bc1208219048a 0x38c00d833680b7 0x19c07d80910856 0x31c01685b30392)) (q (w 0x3840d1824a80c3 0x71405840738432 0x1cc0068067048e 0x184026800f015e) (w 0x54c09b813d0082 0x18601d8021095e 0x1ce15e82c305a9 0x35a045c08d02d1))) (q (q (w 0xc4c0398135015e 0x39402583470122 0x89403f82190346 0x904016804d0012) (w 0xec01084af00c2 0x674045400982a6 0x24007805f0097 0x184120802d0352)) (q (w 0x54c01d8021095e 0x2402d80e08013 0x184120802d009a 0xec01084af02a6) (w 0x414080800e8013 0xaf40c8405f895e 0x38401a805f00ba 0xb4026805b0896))))) (q (q (q (q (w 0x8425781530482 0x1a201ac0090076 0x38c017801b05e2 0x31c01680670122) (w 0xd409b813d00be 0x8425781530012 0x31c38a40098076 0x924041401b868a)) (q (w 0x10ac17e8251001e 0x16c14883370666 0x13402f819701c6 0x33c1bc83450036) (w 0xec01084af02a6 0x12c01b401b8012 0x2401081a906f6 0x186c03f401b8036))) (q (q (w 0xd140c480cb0c7a 0x38c04882c70266 0x38402d84af0012 0x8401d804d0036) (w 0xb1406583db02a6 0x6c00480e30122 0xf72016c153009a 0x864016871b0866)) (q (w 0xb1406580e1043a 0x54c00d80e30122 0x134a016c009009a 0xd625781d702c2) (w 0x38410c802d0a92 0xec0a9804d0036 0x6e010808d0042 0x9e414e809107d9)))) (q (q (q (w 0x26004801b018e 0xd200dc43304a1 0x2c007402d83b6 0x1442a2400b800e) (w 0x2cc00581730a8e 0xec01084af0012 0x24120801a8013 0xec0168153011a)) (q (w 0x2611c8021095e 0x3432182190a81 0x1e42d6400b8146 0x176c13580d6801b) (w 0x5e40bb83a2801f 0x10c4200800f0bca 0x6dc35085ad008e 0x179200dc0c50bb6))) (q (q (w 0x23427a4021818a 0x1a842d680470016 0x8400d80c5001a 0x7b2005c1530012) (w 0x2b406483470626 0x84005818104d6 0x1a840a985ad008e 0x1a5a005c0090bb6)) (q (w 0x39407083450d9a 0x16b4101824f0412 0x61c00480c502a6 0x21c125400d842a) (w 0x3c07080450416 0x85402381830146 0x384104824a801f 0x3c03a80150d8e))))))) (q (q (q (q (q (q (w 0x2c10a800d0866 0x31435081530b5a 0x8640d740098012 0x1c9c05381708017) (w 0x1ce4066400d8166 0x2dc0d3400f803a 0x274006800f01c2 0x76401880090126)) (q (w 0x90411f83ff0432 0xc240f6400d82a6 0x3c094829300d2 0x76411d800903fa) (w 0x3e120823f07fe 0x3c05480ab03d9 0x3ac07080d30626 0xc4006812b00ca))) (q (q (w 0x9041ff836f0432 0x15aa006c153047e 0x854007c24b03be 0x18bc0a9806307fe) (w 0x54c0074015801a 0x37c2aa400f801a 0x11c234401b8196 0x122010c0990246)) (q (w 0xb94336402d8206 0xfcc01684690056 0xdfc23f8493082a 0xeb400d802105b6) (w 0x54c182813d06ca 0x15bc1a08213002a 0x5b4004851b043a 0x3c10a83ff03aa)))) (q (q (q (w 0x37200dc00d0c5e 0x75400d80b701b2 0x54c007821507fe 0x3e00a800d0c5e) (w 0x87410a809507c1 0x83a00dc305075a 0x3941ff868d0262 0x29c00d86f1032e)) (q (w 0x2cc3618305015a 0x343178015001e 0x36046800902a6 0x53c02086290ad5) (w 0xfac0a98071029a 0x34265815b096a 0x11a405f861e801f 0x56c25a8163001e))) (q (q (w 0x3600684cb07d6 0x6f430f80d500d5 0x15ac0ef859705ce 0x58c0ae815e801f) (w 0x6e219856a802b 0x11a2007c015001e 0x5942d080158006 0x2ec18f852c8043)) (q (w 0x1a3c0a783e504d2 0x11bc2d0846900f6 0x8429c820d08f6 0x121a010c165001a) (w 0xacc15083c70882 0x1ab413a810f007a 0x52c26580ed046a 0x3c25a800d02ba))))) (q (q (q (q (w 0x5943858539017e 0x10e421f8475093a 0x834241847b08fa 0x8438585390d46) (w 0x3e2b88165001a 0xd042b7821d0741 0xcec2b0825f0a5a 0x69410583fe8043)) (q (w 0xb6218824f083e 0x103420285fd0a59 0x11c05784688063 0x31432486a104fa) (w 0xb201ac1650b5a 0xd2c218824f038e 0x14b41a0856f043a 0xcec0188165006a))) (q (q (w 0x11a2007c00f0ac2 0x147c0da85c10b7e 0x1582007c165001e 0x3040bc402d84ce) (w 0x9430b808507d2 0xc604b83b9033e 0xcec25a84f70ae1 0x3c272825f0576)) (q (w 0xc42b585610a72 0x52018c51f0ac2 0x67c30b80c70182 0x190426540158ac2) (w 0xbac30e80ed01e2 0x434006861703ca 0x112401f825f0676 0x1b435183810906)))) (q (q (q (w 0x14e412f80250676 0xb42b08031002a 0x5600784e5001a 0x18dc076801b0101) (w 0x15c410684830892 0x168c265816b001a 0x5429680bd0a72 0x6e00784e50a22)) (q (w 0x110c23d86a30701 0x3400d851f0d22 0x139428880150a5a 0x15ba00dc539001e) (w 0xa2400d83410dca 0x6e2b080150a5a 0x96036800d00dd 0x4e40e180430371))) (q (q (w 0x5ac11d81070456 0x10ec12a8110805b 0xa040c280f701ea 0x8c23480690022) (w 0xd7c1b082eb0556 0x13ec09b80b70166 0x54296800d0aa6 0xdcc00784e50a22)) (q (w 0xb428f816b06e2 0x6c1b283750996 0x23c01286368063 0x3a40c2833b01ea) (w 0x1a4008802f0502 0x5c155802308d2 0xd7c1b082eb049a 0x342a984fb072e)))))) (q (q (q (q (q (w 0x132c1b2852d017a 0x8fc1ff821906ea 0x139428880310482 0x147c0b58015001e) (w 0xd941ba84cb005a 0x10ec12a40238036 0x184c2dc828301ee 0x11a4008856b0042)) (q (w 0x8c07681050202 0xdd41b983710996 0x14b405e800d0aa6 0x3c2728511002a) (w 0x15aa008c5710036 0x96c37340218042 0x4231846d04b2 0xe4009809f02a2))) (q (q (w 0x19fc31b831d063e 0x120c23d844908de 0x2f400684fb0702 0x139428880150a5a) (w 0x4400d834f001e 0x362a380018042 0x332007c2a30d21 0x3ac072802b0156)) (q (w 0x4e1a084888023 0x119a00ac26304bd 0x63200dc2e100a6 0x861c18381050a) (w 0x7741b282db0229 0x137c10640238bea 0x110c2e3847b06a6 0x18e2012c36b088a)))) (q (q (q (w 0x127a016c14101da 0xbe1b586110d02 0xc61aa86ef0851 0x32016c58f0059) (w 0xd04016403584ca 0x17ba011c2a90046 0x5c35b85eb01b6 0x3cc09d806f0426)) (q (w 0x142ab86450c6e 0xdb429d86050aea 0xa2409f856b0772 0xd4289851b017a) (w 0xb41dc8014805b 0x200ac10d0512 0x4342a4400184de 0x1542b54015802a))) (q (q (w 0xdb4061402d8772 0xb42a480010a26 0x600a868b002a 0x4ec2d581ff0021) (w 0x1410383b103e2 0x1524046836d0036 0x54c09f83b90ad6 0xb414480010012)) (q (w 0x2942c84001821a 0x460008562800b 0x9a423a805905b1 0xdac35c863f08f6) (w 0x6e05e81b0802b 0x3b400082990b19 0xbac1b28192805b 0xaa40e6806d06c2))))) (q (q (w 0x146c2c68035840a 0x3400080ed005a 0x67c0028116805b 0x115a002c5db027e) (w 0x7439e80c1004e 0x4fc012802f01de 0x14dc2ed8141088a 0x6c0168433000a)) (w 0x15a40008011001a 0x58002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15503671327),(1,1794187),(2,64986625429963341232865311),(3,98967590600839),(4,1761313),(5,17181253777),(6,234),(7,2454411750218125035474440857845791),(8,16107651103),(9,36573585121568230725640221),(10,2880411678048167374710008422023190),(11,1728663),(12,1294366),(13,132494842388503),(15,1058466873409618054),(16,7708187196958503626809042023383072),(17,581898011617301592982373523478),(20,1157561458844197011),(22,6862625674822525640731),(24,7708172374925484602595248007774234),(25,442401),(26,581898012834786701848747442207),(39,1080993118688862347),(42,129207784661178),(43,981902928750305415),(44,12766061198457352970266),(68,8892366589104003563718),(70,9664471073),(119,1032516346314036366583162953759),(124,9150666053678626570438),(126,87971601817739),(132,129207314210897),(134,1974503),(137,120410080764051),(142,2040049),(144,2040055),(151,9799024774),(157,9076856557185218855058),(162,16174620832),(164,98968060395688),(174,10671595667),(188,124804368777350),(189,4427745545031283966004),(218,1302663),(229,140750106222749),(248,102266662445202),(249,15772475619),(250,102816350814342),(254,103916332540050),(257,140749636501664),(262,12987070831177367224352),(272,140750039097501),(278,1153024870713745568),(311,15772475607),(313,16107430035),(324,2023655),(325,1080993118353580167),(335,16712081532),(375,129208187412678),(383,2097383),(421,16711549088),(453,132503701921952),(472,9076816017642015309970),(475,633900262407315420053641724072),(481,1117027957317124230),(487,1058472370631721099),(510,249),(526,16175136913),(530,120409074057373),(543,3547451),(545,3383583),(555,126453636219014),(556,131951194357894),(562,1116972981198831736),(570,3383643),(590,3416445),(599,86871888756769),(606,8671005662968670716104),(636,1080993118353596618),(653,1753174),(702,1116978477548707933),(710,1035947773545144347),(719,87971601735822),(720,10738720903),(725,102266997989522),(727,17181352093),(731,13959880839),(735,102815075917963),(736,102815075917971),(739,3416411),(740,132502762291357),(749,2023639),(750,2023510),(752,129207314342035),(754,87971601760391),(755,129207784136843),(762,12987052816778924843040),(768,129207314809030),(771,120409073991837),(776,309514329630138465305336471574),(780,12765709902292852490266),(783,10671538321),(789,2015473),(795,10551929453568162258970),(805,132503768924305),(824,87971601793169),(825,1157552112995065991),(826,71032989121046137846497414),(827,1058470170803519626),(836,8670987616130876784779),(839,108862389870731),(862,140750106304672),(867,131953543487632),(871,1153024320555188369),(879,1035947771532107803),(880,1108012517094375558),(891,1108012517093924999),(893,1049465171377447046),(926,1035930179346604093)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573315,get4 s2573315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x7601183fd0acd 0xac4010823102f5 0x1844077833d067e 0x484106861906d6) (w 0x12742e38411053e 0x504221847b088a 0x3c1b585688043 0x7429b80210ace)) (q (w 0xb42a780050a36 0x3400880010036 0x42a280010a1e 0x180414784bc800b) (w 0x234173841d0b1a 0x44002800d0012 0xac13f400f8002 0x107416b809b051e))) (q (q (w 0x54c25981df05ce 0x16429b401b8012 0x111430080890b8e 0x1dc2b481470df6) (w 0xb9c20e801b00da 0x564006800f011a 0x146c05e80110002 0x151400280330012)) (q (w 0x428e40058002 0x17840a54001800a 0x16840bc40058216 0x160018055000a) (w 0x32007c0010031 0x1162002c00f000a 0x4613b80570d1e 0x3f400dc15d08ad)))) (q (q (q (w 0x88c0d68030803b 0x14dc28e873d0dbe 0xb6c07680148043 0x1f42db80bb029a) (w 0x1274010801d0bca 0x11ec23e843f08ea 0x159c1a085f50906 0xdac21683fd0bba)) (q (w 0xbfc2b485450a6e 0x56006800f000a 0x92a00ec4330ac5 0x7c40fe861f0d8e) (w 0x4ec1d880170b56 0x74139801103e6 0x10cc215800f000a 0x1a22002c00d002a))) (q (q (w 0x1bdc0a740118bce 0x427340158ce6 0x138a00bc00502ca 0x140b280018002) (w 0x1600b843305fe 0x90a00bc07b079d 0x2641ee81cf024e 0xb9c0ef864b0406)) (q (w 0x7621980790ce2 0x56c2d0801b0991 0x5c00e85450966 0x4002800902a6) (w 0xbfc000c00d0ac6 0xf0c167859e8013 0x5400886770dc2 0x140a9800d03e6))))) (q (q (q (q (w 0x3c00084310856 0x13e400f40018012 0xd2002c2a90516 0x2004c63701da) (w 0x8dc000400d8c0e 0x460fa8000801f 0x200ac1070001 0x89c00040178476)) (q (w 0x762e080008037 0x200fc38b0001 0x1b3c00040218226 0x9e1108000804b) (w 0x2015c4250001 0x16fc00040298052 0x60278000805b 0xeda00dc1490035))) (q (q (w 0x77c0a2801f0696 0xe0a00fc16f0866 0x8c2be84650212 0x5c11640038006) (w 0x12006c02b001a 0xa5416b400583e6 0x9ec37b82ef01f2 0x401483b10022)) (q (w 0x43413781f3000a 0x6144842d07fa 0x54221847b0005 0xaa401080350012) (w 0x3c35e4003817a 0x260b5800c800b 0x2c0128005000d 0x42b5400582de)))) (q (q (q (w 0x1433a40018ac6 0x10cc00f82e7083a 0x1631585db021a 0x1582003c10d0a1d) (w 0x146c08e810d0006 0x64003862b0bb6 0x10cc0048005095e 0x408685450002)) (q (w 0x14dc00984c88007 0x146c2a280070ace 0x43408e862b0bb6 0x6a001c0030002) (w 0x17242d781cb004e 0x16219801702d6 0x400280030031 0x74016812e8003))) (w 0x8165036a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h23 h55 h57 h59 h76 h91 h95 h96 h97 h103 h111 h112 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u56 := (R u63 (R u55 (R u23 Z2815 23) 55) 63)
  have u53 := (R u63 (R u55 (R u23 Z2821 23) 55) 63)
  have u51 := (R u63 (R u55 (R u23 Z2824 23) 55) 63)
  have good : Claims4 f s2573315 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1323 82),(R Z3017 u126 126),(R (R u1 Z18 1) u2 2)⟩,⟨Z380,Z1799,Z3761,Z380⟩,⟨Z651,Z2109,(R Z4011 u57 57),Z651⟩,⟨(R u82 Z902 82),(R (R Z2458 u47 47) u64 64),(R u82 Z902 82),(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1470 u31 31) u61 61),Z3121,(R u65 Z127 65)⟩,⟨(R u65 Z434 65),(R (R Z1875 u39 39) u53 53),Z3881,(R u65 Z434 65)⟩,⟨Z695,(R (R Z2196 u47 47) u59 59),(R Z4061 u56 56),Z695⟩,⟨(R u82 Z1007 82),(R Z2645 u119 119),(R u82 Z1007 82),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1540 96),Z3458,(R u65 Z225 65)⟩,⟨(R u76 Z542 76),(R u98 Z1943 98),(R Z3944 u91 91),(R u76 Z542 76)⟩,⟨(R (R Z747 u31 31) u47 47),Z2229,(R Z4132 u126 126),(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1107 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z282,(R u98 Z1736 98),Z3642,Z282⟩,⟨(R u76 Z612 76),(R u103 Z2041 103),Z3974,(R u76 Z612 76)⟩,⟨(R u96 Z806 96),(R (R Z2326 u111 111) u125 125),(R (R Z4153 u51 51) u53 53),(R u96 Z806 96)⟩,⟨(R Z1231 u87 87),Z2946,(R Z1231 u87 87),(R Z1231 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1331 82),(R u127 Z3055 127),(R u65 Z28 65)⟩,⟨Z389,Z1824,Z3823,Z389⟩,⟨Z656,(R u98 Z2145 98),(R Z4039 u91 91),Z656⟩,⟨(R u82 Z909 82),(R Z2537 u97 97),(R u82 Z909 82),(R u82 Z909 82)⟩⟩,⟨⟨Z148,(R (R Z1496 u95 95) u125 125),(R (R Z3201 u61 61) u64 64),Z148⟩,⟨(R u65 Z446 65),(R u103 Z1892 103),(R Z3901 u91 91),(R u65 Z446 65)⟩,⟨Z711,Z2206,(R Z4097 u57 57),Z711⟩,⟨(R u82 Z1012 82),Z2678,(R u82 Z1012 82),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1649 96),Z3467,(R u65 Z232 65)⟩,⟨Z551,(R u98 Z1950 98),(R Z3955 u51 51),Z551⟩,⟨Z761,(R u76 Z2265 76),(R (R Z4137 u56 56) u112 112),Z761⟩,⟨(R u82 Z1114 82),Z2782,(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1746,Z3668,(R Z296 u66 66)⟩,⟨(R u76 Z616 76),(R Z2063 u112 112),(R Z3978 u57 57),(R u76 Z616 76)⟩,⟨(R u76 Z814 76),Z2331,(R (R Z4157 u51 51) u126 126),(R u76 Z814 76)⟩,⟨Z1267,(R Z2960 u125 125),Z1267,Z1267⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1364 u31 31) u59 59),Z3071,Z88⟩,⟨Z399,(R u98 Z1829 98),Z3858,Z399⟩,⟨Z660,(R u98 Z2154 98),(R (R Z4045 u53 53) u91 91),Z660⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R u82 Z2577 82) 98),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u76 Z184 76),Z1507,(R u127 (R u96 Z3297 96) 127),(R u76 Z184 76)⟩,⟨(R u65 Z452 65),(R u34 Z1906 34),Z3911,(R u65 Z452 65)⟩,⟨Z717,(R Z2217 u111 111),(R Z4121 u57 57),Z717⟩,⟨Z1058,Z2682,Z1058,Z1058⟩⟩,⟨⟨(R u65 Z239 65),(R u96 (R Z1656 u95 95) 96),Z3589,(R u65 Z239 65)⟩,⟨(R u76 Z594 76),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3959,(R u76 Z594 76)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2297 u47 47) u61 61),(R Z4142 u51 51),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1121 82),(R Z2805 u126 126),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z328,(R u103 Z1778 103),Z3719,Z328⟩,⟨Z622,Z2091,Z3986,Z622⟩,⟨(R u18 (R u1 Z838 1) 18),Z2341,(R (R Z4161 u53 53) u126 126),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1282 u91 91),(R Z2964 u125 125),(R Z1282 u91 91),(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 (R u76 Z1437 76) 96),Z3109,(R u65 Z117 65)⟩,⟨Z403,(R u98 Z1839 98),Z3868,Z403⟩,⟨Z667,(R u98 Z2163 98),(R Z4056 u112 112),Z667⟩,⟨(R u82 Z997 82),Z2622,(R u82 Z997 82),(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1528 96),Z3323,(R u1 Z205 1)⟩,⟨(R Z510 u66 66),(R u98 Z1936 98),(R Z3915 u57 57),(R Z510 u66 66)⟩,⟨Z721,(R Z2222 u111 111),(R Z4128 u53 53),Z721⟩,⟨(R Z1072 u87 87),Z2699,(R Z1072 u87 87),(R Z1072 u87 87)⟩⟩,⟨⟨Z262,(R u34 (R u1 Z1668 1) 34),Z3620,Z262⟩,⟨(R u76 Z605 76),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3965,(R u76 Z605 76)⟩,⟨Z786,Z2309,(R Z4146 u56 56),Z786⟩,⟨(R u96 Z1225 96),(R Z2907 u119 119),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u103 Z335 103),(R u103 Z1790 103),Z3756,(R u103 Z335 103)⟩,⟨Z634,Z2100,(R Z4006 u51 51),Z634⟩,⟨(R u82 (R u65 Z866 65) 82),Z2364,(R Z4165 u57 57),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1306 18),Z2994,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1325 82),(R u127 Z3045 127),(R u65 Z24 65)⟩,⟨Z382,(R u34 Z1800 34),Z3764,Z382⟩,⟨Z652,(R Z2112 u97 97),(R Z4012 u57 57),Z652⟩,⟨(R u82 Z903 82),(R (R Z2459 u47 47) u64 64),(R u82 Z903 82),(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1471 u31 31) u61 61),Z3122,(R u65 Z128 65)⟩,⟨(R u65 Z437 65),(R u103 Z1880 103),Z3896,(R u65 Z437 65)⟩,⟨Z702,Z2198,(R Z4062 u57 57),Z702⟩,⟨(R u82 Z1008 82),(R Z2646 u119 119),(R u82 Z1008 82),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1551 u126 126),Z3460,(R u65 Z226 65)⟩,⟨(R u76 Z543 76),(R u98 Z1944 98),Z3951,(R u76 Z543 76)⟩,⟨(R (R Z748 u31 31) u47 47),(R u76 Z2253 76),(R Z4134 u112 112),(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1108 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨Z287,(R u98 Z1737 98),Z3644,Z287⟩,⟨(R u76 Z613 76),(R u103 Z2043 103),(R Z3975 u51 51),(R u76 Z613 76)⟩,⟨(R u76 Z808 76),(R (R Z2328 u111 111) u125 125),(R (R Z4154 u51 51) u56 56),(R u76 Z808 76)⟩,⟨Z1235,Z2952,Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1332 82),(R u127 Z3056 127),(R u65 Z29 65)⟩,⟨Z391,(R u98 Z1826 98),Z3830,Z391⟩,⟨Z657,(R u98 Z2148 98),(R (R Z4041 u91 91) u112 112),Z657⟩,⟨(R u82 Z910 82),(R Z2538 u97 97),(R u82 Z910 82),(R u82 Z910 82)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1497 u95 95) u125 125),(R u127 Z3249 127),(R u76 Z172 76)⟩,⟨(R u65 Z447 65),(R u103 Z1893 103),Z3902,(R u65 Z447 65)⟩,⟨Z714,Z2211,(R Z4118 u51 51),Z714⟩,⟨Z1021,Z2679,Z1021,Z1021⟩⟩,⟨⟨(R u65 Z233 65),(R u96 (R Z1653 u95 95) 96),Z3488,(R u65 Z233 65)⟩,⟨Z556,(R u103 Z1985 103),(R Z3956 u53 53),Z556⟩,⟨(R (R Z773 u95 95) u111 111),(R u76 Z2269 76),(R (R Z4138 u57 57) u112 112),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2783,(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1755,Z3670,(R Z298 u66 66)⟩,⟨(R u76 Z617 76),Z2064,Z3979,(R u76 Z617 76)⟩,⟨(R u96 (R u76 Z815 76) 96),Z2332,(R (R Z4158 u53 53) u56 56),(R u96 (R u76 Z815 76) 96)⟩,⟨Z1268,(R Z2961 u125 125),Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1394,(R (R Z3092 u59 59) u64 64),(R u1 Z101 1)⟩,⟨Z400,(R u98 Z1836 98),Z3860,Z400⟩,⟨Z663,(R u98 Z2157 98),(R (R Z4046 u56 56) u91 91),Z663⟩,⟨(R (R Z964 u87 87) u91 91),(R u98 (R u82 Z2583 82) 98),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩⟩,⟨⟨(R u76 Z185 76),Z1509,(R u127 (R u96 Z3299 96) 127),(R u76 Z185 76)⟩,⟨(R u76 Z486 76),(R u34 Z1911 34),(R Z3912 u51 51),(R u76 Z486 76)⟩,⟨Z718,(R Z2218 u111 111),(R Z4124 u112 112),Z718⟩,⟨Z1059,Z2694,Z1059,Z1059⟩⟩,⟨⟨Z244,(R u96 (R Z1657 u95 95) 96),Z3591,Z244⟩,⟨(R u76 Z595 76),(R (R u103 Z2006 103) u111 111),(R Z3960 u126 126),(R u76 Z595 76)⟩,⟨Z777,(R (R Z2299 u47 47) u61 61),(R Z4143 u53 53),Z777⟩,⟨Z1126,Z2897,Z1126,Z1126⟩⟩,⟨⟨(R u103 Z330 103),Z1780,Z3724,(R u103 Z330 103)⟩,⟨Z628,Z2093,Z3998,Z628⟩,⟨(R u82 (R u65 Z859 65) 82),Z2343,(R (R Z4162 u56 56) u57 57),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1285 u91 91),Z2965,(R Z1285 u91 91),(R Z1285 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1438 96),Z3118,(R u65 Z118 65)⟩,⟨Z404,(R u98 Z1840 98),Z3873,Z404⟩,⟨Z668,(R (R Z2191 u47 47) u59 59),Z4058,Z668⟩,⟨(R u82 Z998 82),Z2634,(R u82 Z998 82),(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1529 96),Z3327,(R u1 Z207 1)⟩,⟨Z512,(R u98 Z1937 98),(R Z3917 u126 126),Z512⟩,⟨Z722,Z2223,(R Z4129 u56 56),Z722⟩,⟨(R u18 Z1083 18),Z2736,(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩,⟨⟨Z275,(R u34 Z1720 34),Z3632,Z275⟩,⟨(R u76 Z606 76),Z2011,Z3970,(R u76 Z606 76)⟩,⟨Z792,(R (R Z2323 u111 111) u125 125),(R Z4147 u57 57),Z792⟩,⟨(R u96 Z1226 96),(R Z2908 u119 119),(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩,⟨⟨(R u103 Z341 103),(R u103 Z1791 103),Z3758,(R u103 Z341 103)⟩,⟨Z645,Z2102,(R Z4007 u53 53),Z645⟩,⟨(R u18 Z894 18),(R (R Z2376 u112 112) u126 126),(R (R Z4166 u57 57) u126 126),(R u18 Z894 18)⟩,⟨(R u82 Z1316 82),Z2995,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1328 82),(R u127 Z3049 127),(R u65 Z25 65)⟩,⟨Z383,(R u34 Z1810 34),Z3813,Z383⟩,⟨Z653,(R u34 Z2125 34),Z4014,Z653⟩,⟨(R u82 Z906 82),(R (R Z2460 u47 47) u64 64),(R u82 Z906 82),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1478,(R (R Z3198 u61 61) u64 64),(R u65 Z129 65)⟩,⟨(R u65 Z440 65),(R u103 Z1881 103),Z3897,(R u65 Z440 65)⟩,⟨Z703,Z2200,(R Z4091 u51 51),Z703⟩,⟨(R u82 Z1009 82),Z2647,(R u82 Z1009 82),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1645 96),Z3462,(R u65 Z227 65)⟩,⟨(R u76 Z545 76),(R u98 Z1948 98),(R Z3952 u112 112),(R u76 Z545 76)⟩,⟨(R (R Z749 u31 31) u47 47),(R u76 Z2258 76),(R (R Z4135 u51 51) u112 112),(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1109 82),Z2753,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z288,(R u98 Z1739 98),Z3656,Z288⟩,⟨(R u76 Z614 76),(R u103 Z2044 103),(R Z3976 u53 53),(R u76 Z614 76)⟩,⟨(R u96 (R u76 Z809 76) 96),Z2329,(R (R Z4155 u51 51) u57 57),(R u96 (R u76 Z809 76) 96)⟩,⟨Z1236,Z2958,Z1236,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1334 82),(R u127 Z3061 127),(R u65 Z31 65)⟩,⟨Z395,(R u98 Z1827 98),Z3848,Z395⟩,⟨Z658,(R u98 Z2151 98),(R Z4043 u91 91),Z658⟩,⟨(R u82 Z912 82),(R u34 (R u18 Z2560 18) 34),(R u82 Z912 82),(R u82 Z912 82)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1499 u95 95) u125 125),(R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127),(R u76 Z175 76)⟩,⟨(R u65 Z449 65),(R u103 Z1894 103),Z3908,(R u65 Z449 65)⟩,⟨Z715,Z2212,(R Z4119 u53 53),Z715⟩,⟨Z1023,Z2680,Z1023,Z1023⟩⟩,⟨⟨(R u65 Z237 65),(R u96 (R Z1654 u95 95) 96),Z3491,(R u65 Z237 65)⟩,⟨(R Z564 u91 91),(R u103 Z1991 103),(R Z3957 u56 56),(R Z564 u91 91)⟩,⟨(R (R Z774 u95 95) u111 111),(R Z2270 u112 112),(R (R Z4140 u112 112) u126 126),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1119 82),Z2789,(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨Z300,(R (R Z1769 u39 39) u51 51),Z3703,Z300⟩,⟨Z618,Z2077,(R Z3980 u126 126),Z618⟩,⟨(R u96 Z817 96),Z2333,(R (R Z4159 u53 53) u57 57),(R u96 Z817 96)⟩,⟨Z1271,Z2962,Z1271,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 (R u76 Z1432 76) 96),(R (R Z3094 u59 59) u64 64),(R u65 Z115 65)⟩,⟨Z401,(R u98 Z1837 98),Z3861,Z401⟩,⟨Z664,(R u98 Z2160 98),(R (R Z4047 u57 57) u91 91),Z664⟩,⟨(R (R Z969 u87 87) u91 91),(R u98 (R u82 Z2586 82) 98),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩⟩,⟨⟨(R u76 Z187 76),Z1510,Z3317,(R u76 Z187 76)⟩,⟨(R u76 Z497 76),(R u34 Z1917 34),(R Z3913 u53 53),(R u76 Z497 76)⟩,⟨Z719,(R Z2219 u111 111),Z4126,Z719⟩,⟨Z1069,Z2696,Z1069,Z1069⟩⟩,⟨⟨Z249,(R u34 (R u1 Z1663 1) 34),Z3596,Z249⟩,⟨(R u76 Z599 76),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3962,(R u76 Z599 76)⟩,⟨Z779,(R (R Z2300 u47 47) u61 61),(R Z4144 u53 53),Z779⟩,⟨(R u96 Z1222 96),Z2901,(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨Z331,Z1781,Z3733,Z331⟩,⟨Z630,Z2094,(R Z4000 u112 112),Z630⟩,⟨(R u82 (R u65 Z862 65) 82),Z2345,(R Z4163 u56 56),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1288,(R Z2989 u57 57),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 (R u76 Z1439 76) 96),Z3119,(R u65 Z125 65)⟩,⟨Z405,(R u98 Z1841 98),Z3874,Z405⟩,⟨Z669,(R (R Z2193 u47 47) u59 59),(R Z4059 u51 51),Z669⟩,⟨(R u82 Z999 82),(R Z2641 u119 119),(R u82 Z999 82),(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1532,Z3333,(R u1 Z212 1)⟩,⟨Z531,(R u98 Z1938 98),Z3940,Z531⟩,⟨Z723,Z2224,(R Z4130 u57 57),Z723⟩,⟨(R u18 Z1094 18),(R (R Z2747 u119 119) u125 125),(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨Z277,(R u34 (R Z1729 u2 2) 34),Z3639,Z277⟩,⟨(R u76 Z607 76),Z2029,Z3971,(R u76 Z607 76)⟩,⟨(R u76 Z804 76),(R Z2324 u111 111),(R Z4148 u57 57),(R u76 Z804 76)⟩,⟨Z1227,(R Z2909 u119 119),Z1227,Z1227⟩⟩,⟨⟨(R u103 Z344 103),Z1792,Z3759,(R u103 Z344 103)⟩,⟨Z646,Z2103,(R Z4008 u53 53),Z646⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2381 u112 112) u126 126),(R Z4167 u126 126),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1319 82),Z3001,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1329 82),(R u127 Z3050 127),(R u65 Z26 65)⟩,⟨Z385,(R u34 Z1811 34),Z3816,Z385⟩,⟨Z654,(R u34 Z2131 34),(R Z4016 u126 126),Z654⟩,⟨(R u82 Z907 82),Z2525,(R u82 Z907 82),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1495 u95 95) u125 125),(R (R Z3200 u61 61) u64 64),(R u65 Z130 65)⟩,⟨(R u65 Z443 65),(R u103 Z1882 103),Z3899,(R u65 Z443 65)⟩,⟨Z705,Z2205,(R Z4095 u56 56),Z705⟩,⟨(R u82 Z1011 82),Z2667,(R u82 Z1011 82),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1647 96),Z3463,(R u65 Z231 65)⟩,⟨(R u76 Z547 76),(R u98 Z1949 98),Z3954,(R u76 Z547 76)⟩,⟨(R (R Z750 u31 31) u47 47),(R u76 Z2259 76),(R (R Z4136 u53 53) u112 112),(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1113 82),(R (R Z2776 u53 53) u56 56),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨Z293,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3661,Z293⟩,⟨(R u76 Z615 76),(R u103 Z2047 103),(R Z3977 u56 56),(R u76 Z615 76)⟩,⟨(R u96 Z811 96),Z2330,(R Z4156 u51 51),(R u96 Z811 96)⟩,⟨Z1247,(R Z2959 u125 125),Z1247,Z1247⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1337,(R Z3068 u91 91),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z398,(R u98 Z1828 98),Z3854,Z398⟩,⟨Z659,(R u98 Z2152 98),(R (R Z4044 u51 51) u91 91),Z659⟩,⟨(R u82 Z914 82),(R u34 (R u18 Z2561 18) 34),(R u82 Z914 82),(R u82 Z914 82)⟩⟩,⟨⟨(R u76 Z176 76),Z1500,(R u127 Z3295 127),(R u76 Z176 76)⟩,⟨(R u65 Z450 65),(R Z1903 u97 97),(R Z3909 u112 112),(R u65 Z450 65)⟩,⟨Z716,Z2216,(R Z4120 u56 56),Z716⟩,⟨Z1057,Z2681,Z1057,Z1057⟩⟩,⟨⟨(R u65 Z238 65),(R u96 (R Z1655 u95 95) 96),Z3575,(R u65 Z238 65)⟩,⟨(R u76 Z593 76),(R u103 Z1997 103),(R Z3958 u57 57),(R u76 Z593 76)⟩,⟨(R (R Z775 u95 95) u111 111),Z2276,(R Z4141 u51 51),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R Z2804 u126 126),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u23 Z308 23),(R u103 Z1777 103),Z3716,(R u23 Z308 23)⟩,⟨Z621,(R Z2089 u57 57),(R Z3984 u91 91),Z621⟩,⟨(R u96 (R u76 Z820 76) 96),Z2339,(R Z4160 u53 53),(R u96 (R u76 Z820 76) 96)⟩,⟨Z1280,(R Z2963 u125 125),Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 Z1433 96),(R (R Z3096 u59 59) u64 64),(R u65 Z116 65)⟩,⟨Z402,(R u98 Z1838 98),Z3866,Z402⟩,⟨Z665,(R u98 Z2161 98),(R Z4048 u91 91),Z665⟩,⟨Z970,(R u98 (R u82 Z2587 82) 98),Z970,Z970⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1527 96),Z3319,(R Z190 u66 66)⟩,⟨(R u76 Z498 76),(R u98 Z1932 98),(R Z3914 u56 56),(R u76 Z498 76)⟩,⟨Z720,(R Z2221 u111 111),(R Z4127 u51 51),Z720⟩,⟨(R Z1070 u87 87),Z2697,(R Z1070 u87 87),(R Z1070 u87 87)⟩⟩,⟨⟨Z261,(R u34 (R u1 Z1666 1) 34),Z3613,Z261⟩,⟨(R u76 Z601 76),(R (R (R u103 Z2009 103) u111 111) u119 119),(R Z3964 u91 91),(R u76 Z601 76)⟩,⟨Z781,(R (R Z2302 u47 47) u61 61),(R Z4145 u56 56),Z781⟩,⟨(R u96 Z1223 96),Z2902,(R u96 Z1223 96),(R u96 Z1223 96)⟩⟩,⟨⟨(R u103 Z333 103),(R u103 Z1789 103),Z3735,(R u103 Z333 103)⟩,⟨Z632,Z2096,Z4004,Z632⟩,⟨(R u82 (R u65 Z864 65) 82),Z2362,(R (R Z4164 u56 56) u126 126),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1297 18),(R Z2990 u57 57),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u76 Z1440 76),Z3120,(R u65 Z126 65)⟩,⟨(R u1 Z424 1),Z1852,Z3875,(R u1 Z424 1)⟩,⟨Z670,(R (R Z2195 u47 47) u59 59),(R Z4060 u53 53),Z670⟩,⟨(R u82 Z1000 82),(R Z2642 u119 119),(R u82 Z1000 82),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1538 96),Z3339,(R u65 Z221 65)⟩,⟨(R u76 Z539 76),(R u98 Z1942 98),Z3942,(R u76 Z539 76)⟩,⟨Z724,Z2228,Z4131,Z724⟩,⟨(R u82 Z1103 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z281,(R u98 Z1735 98),Z3641,Z281⟩,⟨(R u76 Z611 76),(R u103 Z2040 103),(R Z3972 u112 112),(R u76 Z611 76)⟩,⟨Z805,(R (R Z2325 u111 111) u125 125),(R Z4152 u126 126),Z805⟩,⟨(R u96 Z1228 96),(R Z2910 u119 119),(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨(R Z347 u87 87),(R Z1796 u97 97),Z3760,(R Z347 u87 87)⟩,⟨Z650,Z2106,(R Z4010 u56 56),Z650⟩,⟨(R u82 Z901 82),(R (R Z2456 u47 47) u64 64),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u82 Z1322 82),(R Z3016 u126 126),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
