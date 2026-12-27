import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2570697 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 11677319184) (lf 155655) (lf 155655)) (lf 96218744414351) (lf 135804250415255) (lf 1135043461982748884)) (node (node (lf 5570453523) (lf 15704342558) (lf 5570453523) (lf 5570453523)) (lf 12416639129) (lf 139103053766861) (lf 9298289549712696230074)) (node (node (lf 120407060603027) (lf 15369453626) (lf 120407060603027) (lf 120407060603027)) (lf 1745097) (lf 1908841) (lf 3195173)) (node (node (lf 100617059377319) (lf 16643981413) (lf 100617059377319) (lf 100617059377319)) (lf 44535523139599) (lf 7449960551) (lf 3440993))) (node (node (node (lf 11208351879) (lf 85772107743256) (lf 11208351879) (lf 11208351879)) (lf 16174686377) (lf 66526426882121) (lf 16577880295)) (node (node (lf 30238247673875) (lf 786467) (lf 30238247673875) (lf 30238247673875)) (lf 94905178124558541550665770) (lf 6376087631) (lf 1139548161054703804)) (node (node (lf 121506572181645) (lf 16643981379) (lf 121506572181645) (lf 121506572181645)) (lf 127007083520135) (lf 132506789159081) (lf 3424565)) (node (node (lf 3288670247) (lf 136355683172466) (lf 3288670247) (lf 3288670247)) (lf 62128917192721) (lf 62129856913489) (lf 3359083))) (node (node (node (lf 10403045515) (lf 138548666662936) (lf 10403045515) (lf 10403045515)) (lf 1089973376620322978) (lf 1117012018828214424) (lf 113643749955258445950812216)) (node (node (lf 118209782145171) (lf 102266258800686) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860085) (lf 133606435250403) (lf 2056415)) (node (node (lf 2080579601) (lf 15369683030) (lf 2080579601) (lf 2080579601)) (lf 14564270217) (lf 138004616011947) (lf 3547567)) (node (lf 1400875) (lf 133605092925651) (lf 1085497268139327664) (lf 3391859))) (node (node (node (lf 25840603750411) (lf 133051376877596) (lf 25840603750411) (lf 25840603750411)) (lf 93696104730988573316399126) (lf 9224371956933029675162) (lf 8255332459)) (node (node (lf 972878684850651272) (lf 119858981978166) (lf 972878684850651272) (lf 972878684850651272)) (lf 4228243487) (lf 65427989127239) (lf 3293443)) (node (node (lf 1859747) (lf 827488) (lf 1859747) (lf 1859747)) (lf 119860459298954) (lf 68727060930605) (lf 3162451)) (node (lf 1053937981793255562) (lf 16443449557) (lf 9224480056519836844210) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 638992) (lf 1335431) (lf 1335431)) (lf 1071953480082866318) (lf 122609976533143) (lf 8121147479)) (node (node (lf 10403111059) (lf 16912449566) (lf 10403111059) (lf 10403111059)) (lf 136901614297241) (lf 139103053652125) (lf 68727329235005)) (node (node (lf 120409073868947) (lf 133053390143546) (lf 120409073868947) (lf 120409073868947)) (lf 1876181) (lf 66528037642313) (lf 3326245)) (node (node (lf 127005875314855) (lf 128658296356966) (lf 127005875314855) (lf 127005875314855)) (lf 100949364644900102929432590) (lf 7449927727) (lf 3539297))) (node (node (node (lf 13356032135) (lf 102264782405656) (lf 13356032135) (lf 13356032135)) (lf 63225610018867) (lf 66526963769417) (lf 16577781943)) (node (node (lf 30238650327059) (lf 15436374118) (lf 30238650327059) (lf 30238650327059)) (lf 103916399648939) (lf 6375989279) (lf 1056891)) (node (node (lf 990895282651873428) (lf 786510) (lf 990895282651873428) (lf 990895282651873428)) (lf 126458200121478) (lf 9150666052578913616040) (lf 3506487)) (node (lf 7046832169) (lf 16107839688) (lf 70926084186193) (lf 3539307))) (node (node (node (lf 13624369291) (lf 100066027552796) (lf 13624369291) (lf 13624369291)) (lf 4094074931) (lf 104576584825608357357961290) (lf 136905641238713)) (node (node (lf 963870386017198226) (lf 119858445107246) (lf 963870386017198226) (lf 963870386017198226)) (lf 11658617006051033448476) (lf 1876069) (lf 137455464202462)) (node (node (lf 6509797401) (lf 133055269191766) (lf 6509797401) (lf 6509797401)) (lf 50033081294923) (lf 9224444023324234498250) (lf 3342661)) (node (lf 32438747488267) (lf 133605361344659) (lf 111830139851395719213367378) (lf 3539315))) (node (node (node (lf 43432789794823) (lf 1335326) (lf 43432789794823) (lf 43432789794823)) (lf 828762948696850582) (lf 1810525) (lf 8255266875)) (node (node (lf 50031738724379) (lf 126456051843126) (lf 50031738724379) (lf 50031738724379)) (lf 1540280) (lf 108203214782563847118569510) (lf 3482023)) (node (node (lf 1384611) (lf 16107044960) (lf 1384611) (lf 1384611)) (lf 6241755211) (lf 132507057873101) (lf 3424599)) (node (lf 7315267629) (lf 1761367) (lf 2007157) (lf 3359103)))) (node (node (node (node (lf 89070240874630) (lf 827408) (lf 89070240874630) (lf 89070240874630)) (lf 26941189365777) (lf 9076798002144061472918) (lf 7986896951)) (node (node (lf 14161240211) (lf 12482723875) (lf 14161240211) (lf 14161240211)) (lf 136901614182553) (lf 1135028616763637916) (lf 114852675792889672121417788)) (node (node (lf 981886983818403978) (lf 14362001475) (lf 981886983818403978) (lf 981886983818403978)) (lf 56630151028807) (lf 136905372803303) (lf 3359023)) (node (node (lf 127005338427527) (lf 138553901154406) (lf 127005338427527) (lf 127005338427527)) (lf 62127843434573) (lf 16175194287) (lf 3359079))) (node (node (node (lf 1812062219) (lf 119856968712216) (lf 1812062219) (lf 1812062219)) (lf 63225610002451) (lf 119311441764505) (lf 66528440393833)) (node (node (lf 47830836371463) (lf 16107462768) (lf 47830836371463) (lf 47830836371463)) (lf 102816351084699) (lf 6510321753) (lf 1007735)) (node (node (lf 2080595991) (lf 15704342606) (lf 2080595991) (lf 2080595991)) (lf 7047094345) (lf 109412288176133265261609002) (lf 3391803)) (node (lf 11342766217) (lf 47834460741651) (lf 111225898279995991730552880) (lf 3375473))) (node (node (node (lf 13691363466) (lf 117658213859356) (lf 13691363466) (lf 13691363466)) (lf 7852236853) (lf 122610379350227) (lf 1121531563521933496)) (node (node (lf 84122774184073) (lf 128654538260526) (lf 84122774184073) (lf 84122774184073)) (lf 139100906021021) (lf 958565) (lf 8658034801)) (node (node (lf 1297089471120080912) (lf 14630559834) (lf 1297089471120080912) (lf 1297089471120080912)) (lf 58829174300683) (lf 9224435015574619766954) (lf 3162443)) (node (lf 90068884478223274941366282) (lf 5973385299) (lf 135806129692899) (lf 3408249))) (node (node (node (lf 11678113930) (lf 548894) (lf 11678113930) (lf 11678113930)) (lf 1107986125593821334) (lf 68725718605909) (lf 16980599003)) (node (node (lf 50029859659787) (lf 136351656640566) (lf 50029859659787) (lf 50029859659787)) (lf 581699) (lf 131407143526599) (lf 3244315)) (node (node (lf 30239724216359) (lf 15435874405) (lf 30239724216359) (lf 30239724216359)) (lf 14832738507) (lf 1080994218402152652) (lf 3359067)) (node (lf 91277957943850287122169894) (lf 103367511432038939215151174) (lf 68727597867061) (lf 3473791)))) (node (node (node (node (lf 4764917767) (lf 16107044880) (lf 4764917767) (lf 4764917767)) (lf 11216124826914660876304) (lf 66526426882133) (lf 16712130803)) (node (node (lf 117108525703317) (lf 1335374) (lf 117108525703317) (lf 117108525703317)) (lf 32439015923739) (lf 6510338135) (lf 139104664527037)) (node (node (lf 6241361947) (lf 15435874371) (lf 6241361947) (lf 6241361947)) (lf 56630151012359) (lf 136904835915945) (lf 3506479)) (node (node (lf 8486285992611741450374) (lf 138554169589866) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 53331750412305) (lf 1080995317913796782) (lf 3506535))) (node (node (node (lf 5033517067) (lf 128653061865496) (lf 5033517067) (lf 5033517067)) (lf 133603213631667) (lf 136903762026649) (lf 66528306077753)) (node (node (lf 118207768879251) (lf 16644333688) (lf 118207768879251) (lf 118207768879251)) (lf 1126003273486450842) (lf 63229100089443) (lf 909375)) (node (node (lf 86441664369572064459407374) (lf 16912449614) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 13490512009) (lf 131407546245323) (lf 3522875)) (node (lf 15637815465) (lf 63227757748243) (lf 1085498367919587536) (lf 3482023))) (node (node (node (lf 43431850270727) (lf 15369207836) (lf 43431850270727) (lf 43431850270727)) (lf 65424633159703) (lf 121510733373595) (lf 8389615731)) (node (node (lf 119309428007063) (lf 102266795671606) (lf 119309428007063) (lf 119309428007063)) (lf 4228341807) (lf 2007269) (lf 3187075)) (node (node (lf 811043) (lf 131956025983066) (lf 811043) (lf 811043)) (lf 129207314784459) (lf 62129722712109) (lf 3408207)) (node (lf 129204361715851) (lf 14832804051) (lf 134706483585203) (lf 3219847))) (node (node (node (lf 1204243) (lf 786462) (lf 1204243) (lf 1204243)) (lf 66524279136297) (lf 68725987057741) (lf 16846315707)) (node (node (lf 85231410240267290920763402) (lf 117660227125306) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 630857) (lf 8781695141208057757862) (lf 3522847)) (node (node (lf 56628540203047) (lf 16107044965) (lf 56628540203047) (lf 56628540203047)) (lf 15906611405) (lf 7584211051) (lf 3539291)) (node (lf 97318524510375) (lf 122610110882003) (lf 139104664576213) (lf 10469212176))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214255632) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 131403384971431) (lf 122609976631495) (lf 2023543)) (node (node (lf 10134659219) (lf 16107044894) (lf 10134659219) (lf 10134659219)) (lf 16711622839) (lf 121510733389981) (lf 2072701)) (node (node (lf 102814874558603) (lf 126456320278586) (lf 102814874558603) (lf 102814874558603)) (lf 1876169) (lf 66528037642343) (lf 3227941)) (node (node (lf 96218610196615) (lf 16644874360) (lf 96218610196615) (lf 96218610196615)) (lf 43435743043599) (lf 7449960527) (lf 3473761))) (node (node (node (lf 13355835527) (lf 10200793112) (lf 13355835527) (lf 13355835527)) (lf 131953275027624) (lf 66526426882073) (lf 16577880279)) (node (node (lf 30238650343447) (lf 1335392) (lf 30238650343447) (lf 30238650343447)) (lf 94905178124558541550665754) (lf 6376087583) (lf 1139548161054572732)) (node (node (lf 121508719730837) (lf 16912449603) (lf 121508719730837) (lf 121508719730837)) (lf 127008023044231) (lf 136904835670185) (lf 3408183)) (node (node (lf 3825541159) (lf 138554706460786) (lf 3825541159) (lf 3825541159)) (lf 131955422757064) (lf 70926084186217) (lf 3391851))) (node (node (node (lf 11476787339) (lf 10469228572) (lf 11476787339) (lf 11476787339)) (lf 1089971177395601554) (lf 1794139) (lf 113643749955258445145505848)) (node (node (lf 118209782145159) (lf 11677491246) (lf 118209782145159) (lf 118209782145159)) (lf 68723570860077) (lf 1053968771944571042) (lf 2023663)) (node (node (lf 6509813785) (lf 126458199326806) (lf 6509813785) (lf 6509813785)) (lf 15638012041) (lf 130307900137643) (lf 3178821)) (node (lf 32438747504683) (lf 133605361361107) (lf 1990771) (lf 3424627))) (node (node (node (lf 43432789794827) (lf 136349911810076) (lf 43432789794827) (lf 43432789794827)) (lf 101717107957927) (lf 9224371956933029609626) (lf 8255332443)) (node (node (lf 1269787) (lf 12214599734) (lf 1269787) (lf 1269787)) (lf 12685090993) (lf 57731273252903) (lf 3326211)) (node (node (lf 368681) (lf 1876064) (lf 368681) (lf 368681)) (lf 128656552321162) (lf 110016824868412175078228012) (lf 3277139)) (node (lf 1053944578863022218) (lf 16443482325) (lf 9224480056519836713138) (lf 3473789)))) (node (node (node (node (lf 1204363) (lf 14362001424) (lf 1204363) (lf 1204363)) (lf 1071953480082833550) (lf 9076798002144061571270) (lf 8121147447)) (node (node (lf 12013723795) (lf 11678277678) (lf 12013723795) (lf 12013723795)) (lf 12416524441) (lf 1135028616763703500) (lf 114852675792889672658419804)) (node (node (lf 120409073868939) (lf 136351925076026) (lf 120409073868939) (lf 120409073868939)) (lf 125358554317000) (lf 66528037642281) (lf 3211559)) (node (node (lf 127004935774343) (lf 131956831289446) (lf 127004935774343) (lf 127004935774343)) (lf 100949364644899552838074382) (lf 7449731119) (lf 3162467))) (node (node (node (lf 7305658333200028598407) (lf 10201096216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225878454323) (lf 66526963769369) (lf 16577650871)) (node (node (lf 47830836371475) (lf 15704342563) (lf 47830836371475) (lf 47830836371475)) (lf 103916399648923) (lf 14967070935) (lf 1056887)) (node (node (lf 990895282651873420) (lf 827470) (lf 990895282651873420) (lf 990895282651873420)) (lf 1646665) (lf 1925227) (lf 3522871)) (node (lf 7046897705) (lf 1728595) (lf 111225898279995991999184976) (lf 3244397))) (node (node (node (lf 13624500363) (lf 102265050841116) (lf 13624500363) (lf 13624500363)) (lf 7852171315) (lf 104576584825608357357961242) (lf 136905641107641)) (node (node (lf 963870385950048390) (lf 11677728814) (lf 963870385950048390) (lf 963870385950048390)) (lf 11658900734476825231388) (lf 827491) (lf 8658067577)) (node (node (lf 6509797393) (lf 136353804124246) (lf 6509797393) (lf 6509797393)) (lf 58829174317131) (lf 9224444023324234498218) (lf 3162439)) (node (lf 58827831894059) (lf 981902380739747986) (lf 111830139851395719213367346) (lf 3309941))) (node (node (node (lf 43433863536647) (lf 11677319198) (lf 43433863536647) (lf 43433863536647)) (lf 1107986675685277862) (lf 53332555817037) (lf 8255135803)) (node (node (lf 32437673615379) (lf 128655075131446) (lf 32437673615379) (lf 32437673615379)) (lf 1540272) (lf 108203214782563297027211302) (lf 3514795)) (node (node (lf 1876137) (lf 16241279072) (lf 1876137) (lf 1876137)) (lf 7315497035) (lf 139104127639757) (lf 3473751)) (node (lf 1433647) (lf 48934106587207) (lf 68727597867123) (lf 3383707)))) (node (node (node (node (lf 1543626759) (lf 1875984) (lf 1543626759) (lf 1543626759)) (lf 62125695688749) (lf 9076798001593970114710) (lf 7986798679)) (node (node (lf 14161436819) (lf 12483584058) (lf 14161436819) (lf 14161436819)) (lf 1116994424628641944) (lf 1135028616360984732) (lf 139105067180253)) (node (node (lf 981886983751221386) (lf 14630469699) (lf 981886983751221386) (lf 981886983751221386)) (lf 56630687899719) (lf 132506789404873) (lf 3408175)) (node (node (lf 127005875298439) (lf 131957099724906) (lf 127005875298439) (lf 127005875298439)) (lf 53331750412361) (lf 16040943847) (lf 3408231))) (node (node (node (lf 5033287691) (lf 10201333784) (lf 5033287691) (lf 5033287691)) (lf 63225878437907) (lf 136903762043081) (lf 66528440393817)) (node (node (lf 47832447049751) (lf 16241279011) (lf 47832447049751) (lf 47832447049751)) (lf 138001260044443) (lf 6510321745) (lf 1007727)) (node (node (lf 2080595983) (lf 16107044942) (lf 2080595983) (lf 2080595983)) (lf 14027399367) (lf 109412288176133265261412394) (lf 3440955)) (node (lf 15637749927) (lf 63228026200147) (lf 132507192107241) (lf 3408241))) (node (node (node (lf 1171471) (lf 119857237147676) (lf 1171471) (lf 1171471)) (lf 93091568025198314593337364) (lf 122610379350219) (lf 1121531563521802424)) (node (node (lf 101715094462613) (lf 131953073193006) (lf 101715094462613) (lf 101715094462613)) (lf 16980091037) (lf 1876195) (lf 8658034785)) (node (node (lf 319523) (lf 15369715802) (lf 319523) (lf 319523)) (lf 58829979607051) (lf 9224444022773874507946) (lf 3244363)) (node (lf 90068884532266470469812234) (lf 6241820755) (lf 135806129692883) (lf 3424633))) (node (node (node (lf 11678113926) (lf 639006) (lf 11678113926) (lf 11678113926)) (lf 1515577) (lf 68725718605901) (lf 16980598971)) (node (node (lf 50031738740763) (lf 138550679928886) (lf 50031738740763) (lf 50031738740763)) (lf 614467) (lf 131407143526567) (lf 3408159)) (node (node (lf 56628003282983) (lf 15436914790) (lf 56628003282983) (lf 56628003282983)) (lf 15906480331) (lf 1135037413930598604) (lf 3391835)) (node (lf 91277957943850287122169870) (lf 103367511432038939215151126) (lf 112434676543674628493180980) (lf 3506559)))) (node (node (node (node (lf 11208302727) (lf 16241278992) (lf 11208302727) (lf 11208302727)) (lf 11879702697) (lf 53332287348809) (lf 16712130791)) (node (node (lf 116558434312338) (lf 14362632278) (lf 116558434312338) (lf 116558434312338)) (lf 67623924949035) (lf 6510338127) (lf 139104664395965)) (node (node (lf 103914386186389) (lf 15704342595) (lf 103914386186389) (lf 103914386186389)) (lf 98530627489893313900199942) (lf 128108608430249) (lf 3522863)) (node (node (lf 8486322021408760414342) (lf 133057014022256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 62127843434513) (lf 1974385) (lf 3539303))) (node (node (node (lf 10403029131) (lf 131951596797976) (lf 10403029131) (lf 10403029131)) (lf 133602945163411) (lf 136903761928345) (lf 66528305946681)) (node (node (lf 100615582834823) (lf 16912449571) (lf 100615582834823) (lf 100615582834823)) (lf 1126003273486385306) (lf 106993846205060452603936802) (lf 115457138689183988937637950)) (node (node (lf 2080612377) (lf 119861129461846) (lf 2080612377) (lf 2080612377)) (lf 14564335817) (lf 131407546245291) (lf 3309885)) (node (lf 15637881001) (lf 63228026183699) (lf 1085498367919587504) (lf 3506545))) (node (node (node (lf 25840603766799) (lf 126454307012636) (lf 25840603766799) (lf 25840603766799)) (lf 93696104730989123407855654) (lf 122610245066955) (lf 8389615723)) (node (node (lf 828746454143238280) (lf 12214362166) (lf 828746454143238280) (lf 828746454143238280)) (lf 4228341791) (lf 1892455) (lf 3195139)) (node (node (lf 1368227) (lf 133055537627226) (lf 1368227) (lf 1368227)) (lf 120410282221707) (lf 68726792478797) (lf 3440975)) (node (lf 129205167022219) (lf 16443416787) (lf 135805995344051) (lf 3375485))) (node (node (node (lf 5570224147) (lf 827422) (lf 5570224147) (lf 5570224147)) (lf 66524279136281) (lf 68725987057693) (lf 16846250203)) (node (node (lf 85232590831888008332066826) (lf 119859250413626) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 696397) (lf 9076843046387410583718) (lf 3178785)) (node (node (lf 56628003266567) (lf 16108003440) (lf 56628003266567) (lf 56628003266567)) (lf 14832738445) (lf 7584211047) (lf 3318163)) (node (lf 97318524510351) (lf 119311441748119) (lf 1135043461982863588) (lf 245776))))) (node (node (node (node (node (lf 1138823) (lf 12482723856) (lf 1138823) (lf 1138823)) (lf 792729753094504590) (lf 122609976631447) (lf 8121147507)) (node (node (lf 12013707411) (lf 16241279006) (lf 12013707411) (lf 12013707411)) (lf 101717107875993) (lf 139103053766813) (lf 68727732019293)) (node (node (lf 120407060603019) (lf 128655343566906) (lf 120407060603019) (lf 120407060603019)) (lf 1745101) (lf 66527500755017) (lf 3260709)) (node (node (lf 127005338443943) (lf 16912449637) (lf 127005338443943) (lf 127005338443943)) (lf 100949364644900102929465414) (lf 7449960495) (lf 3490145))) (node (node (node (lf 11208417415) (lf 10939990040) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 66526963769429) (lf 16577880247)) (node (node (lf 47830836387863) (lf 1335397) (lf 47830836387863) (lf 47830836387863)) (lf 94905178124558541550600218) (lf 6376054863) (lf 1139548160517701820)) (node (node (lf 846763051944411276) (lf 14362001486) (lf 846763051944411276) (lf 846763051944411276)) (lf 117661167575174) (lf 8855486620552901755048) (lf 3424567)) (node (node (lf 7046766631) (lf 138555109113976) (lf 7046766631) (lf 7046766631)) (lf 14027423944) (lf 62129722695761) (lf 3457387))) (node (node (node (lf 13624270987) (lf 10469269532) (lf 13624270987) (lf 13624270987)) (lf 1089973376418857106) (lf 51133398278219) (lf 136905775554745)) (node (node (lf 819738705199775878) (lf 11677581358) (lf 819738705199775878) (lf 819738705199775878)) (lf 68723570860061) (lf 1089997568963535010) (lf 2023647)) (node (node (lf 6509813777) (lf 128657222615126) (lf 6509813777) (lf 6509813777)) (lf 8560262142083443769480) (lf 131407411962027) (lf 3227973)) (node (lf 58827026571307) (lf 133605361377491) (lf 64329148555315) (lf 3473779))) (node (node (node (lf 43433863536651) (lf 138548935098396) (lf 43433863536651) (lf 43433863536651)) (lf 101717107957911) (lf 9224362949183415074970) (lf 8255332411)) (node (node (lf 32437673631771) (lf 12214640694) (lf 32437673631771) (lf 32437673631771)) (lf 12617973936) (lf 108203214782563847118798918) (lf 3350935)) (node (node (lf 827437) (lf 15435874400) (lf 827437) (lf 827437)) (lf 1679437) (lf 110016824881924623227781164) (lf 3342675)) (node (lf 4094009387) (lf 14832803989) (lf 9224471048769685307570) (lf 3506557)))) (node (node (node (node (lf 1335435) (lf 14630469648) (lf 1335435) (lf 1335435)) (lf 1071952929991475342) (lf 9076798002144061571222) (lf 7986896999)) (node (node (lf 14161207443) (lf 12214255651) (lf 14161207443) (lf 14161207443)) (lf 16711622825) (lf 995415378645057692) (lf 114852675792889672658419772)) (node (node (lf 981870491076804746) (lf 138550948364346) (lf 981870491076804746) (lf 981870491076804746)) (lf 1630279) (lf 108807751456828358694338600) (lf 3326247)) (node (node (lf 100617059360903) (lf 133056342933606) (lf 100617059360903) (lf 100617059360903)) (lf 1712209) (lf 16175194347) (lf 3309923))) (node (node (node (lf 92919001325703) (lf 10201186328) (lf 92919001325703) (lf 92919001325703)) (lf 32439284424723) (lf 66526426767385) (lf 9150697582724241866934)) (node (node (lf 47832446984211) (lf 15704809578) (lf 47832446984211) (lf 47832446984211)) (lf 138001394393267) (lf 14967062742) (lf 1056879)) (node (node (lf 8117414155484147122316) (lf 1876046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 5973286983) (lf 59930564976683) (lf 3309881)) (node (lf 11879653543) (lf 50033618231379) (lf 111225898279995991999184944) (lf 3342701))) (node (node (node (lf 7453250302387237781643) (lf 10469531676) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094107701) (lf 104576584825608357357895706) (lf 136904835801273)) (node (node (lf 1253401) (lf 15369355310) (lf 1253401) (lf 1253401)) (lf 12685107357) (lf 860261) (lf 8658067569)) (node (node (lf 6509764625) (lf 138552827412566) (lf 6509764625) (lf 6509764625)) (lf 58829979639883) (lf 8781713157805590528170) (lf 3211591)) (node (lf 58827026554891) (lf 1089990970819895442) (lf 111830139851395719213236274) (lf 3252619))) (node (node (node (lf 43433863667727) (lf 12214255646) (lf 43433863667727) (lf 43433863667727)) (lf 1107986675685277846) (lf 68725987057755) (lf 16980599027)) (node (node (lf 50029859659795) (lf 131953610063926) (lf 50029859659795) (lf 50029859659795)) (lf 1507504) (lf 131407277777123) (lf 3547567)) (node (node (lf 15302197410) (lf 16643981408) (lf 15302197410) (lf 15302197410)) (lf 6241787981) (lf 139104396091597) (lf 3490135)) (node (lf 26941189349415) (lf 48934106587159) (lf 66528306159669) (lf 3408255)))) (node (node (node (node (lf 2617368583) (lf 15435874320) (lf 2617368583) (lf 2617368583)) (lf 62125695688745) (lf 1777753) (lf 7986798647)) (node (node (lf 1220629) (lf 1335363) (lf 1220629) (lf 1220629)) (lf 1531963) (lf 1826911) (lf 139105067180221)) (node (node (lf 1286173) (lf 786499) (lf 1286173) (lf 1286173)) (lf 56630687948871) (lf 132506789404841) (lf 3440943)) (node (node (lf 6715398561535624495238) (lf 133056611369066) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 62127843434569) (lf 16040943791) (lf 3424615))) (node (node (node (lf 2885902347) (lf 15369175064) (lf 2885902347) (lf 2885902347)) (lf 92487031301390908245950482) (lf 119311441666201) (lf 66528440295513)) (node (node (lf 47832446984199) (lf 16241680498) (lf 47832446984199) (lf 47832446984199)) (lf 846779546229620890) (lf 106390194929471084095537232) (lf 1007679)) (node (node (lf 2080563215) (lf 16241279054) (lf 2080563215) (lf 2080563215)) (lf 14564270279) (lf 109412288176132714901618730) (lf 3473723)) (node (lf 12416589993) (lf 63228026216531) (lf 132507057856721) (lf 3441009))) (node (node (node (lf 25839664226315) (lf 10469769244) (lf 25839664226315) (lf 25839664226315)) (lf 1499191) (lf 121510733439179) (lf 1121531562716496056)) (node (node (lf 119307280507029) (lf 136351119769646) (lf 119307280507029) (lf 119307280507029)) (lf 138551150198940) (lf 1908965) (lf 8657969249)) (node (node (lf 352291) (lf 126458467762266) (lf 352291) (lf 352291)) (lf 99739700883462732043010058) (lf 1941613) (lf 3342667)) (node (lf 102816082649227) (lf 7852433491) (lf 134706483716307) (lf 3449251))) (node (node (node (lf 5435957263) (lf 14362001438) (lf 5435957263) (lf 5435957263)) (lf 31339772813337) (lf 68725718605853) (lf 16846315755)) (node (node (lf 50031738707987) (lf 12482797626) (lf 50031738707987) (lf 50031738707987)) (lf 680003) (lf 9076870068535266394310) (lf 3473695)) (node (node (lf 56628540153895) (lf 15704342629) (lf 56628540153895) (lf 56628540153895)) (lf 14832771277) (lf 1135039063399366860) (lf 3473755)) (node (lf 91277957943850287122137102) (lf 103367511432038939215052822) (lf 139104933028083) (lf 3539327)))) (node (node (node (node (lf 13355786375) (lf 16643981328) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 66526963769431) (lf 16712130775)) (node (node (lf 116558702747794) (lf 14630469667) (lf 116558702747794) (lf 116558702747794)) (lf 67623924949019) (lf 6510338079) (lf 139104127525053)) (node (node (lf 121508719730843) (lf 16107044931) (lf 121508719730843) (lf 121508719730843)) (lf 98531217785703672605851654) (lf 136905372803273) (lf 3178801)) (node (node (lf 8486322024707295297670) (lf 136355548954736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 62128917192781) (lf 62129856946281) (lf 3309929))) (node (node (node (lf 11476770955) (lf 133051108442136) (lf 11476770955) (lf 11476770955)) (lf 133603213598867) (lf 1117012018962530504) (lf 113643749955258445950943320)) (node (node (lf 118207768879239) (lf 16912769148) (lf 118207768879239) (lf 118207768879239)) (lf 1126002723126591642) (lf 106994141352965631956762658) (lf 2056439)) (node (node (lf 2080612369) (lf 14362083414) (lf 2080612369) (lf 2080612369)) (lf 15638077641) (lf 130307900334283) (lf 3326269)) (node (lf 15637749897) (lf 102158438002440724053245970) (lf 1085498367919390896) (lf 3539313))) (node (node (node (lf 43432789811215) (lf 128653330300956) (lf 43432789811215) (lf 43432789811215)) (lf 93696104730989123407855638) (lf 9224371956933029675210) (lf 8389615707)) (node (node (lf 7969822186296669536392) (lf 12214452278) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228309039) (lf 65427989127267) (lf 3227907)) (node (node (lf 1400995) (lf 136354072559706) (lf 1400995) (lf 1400995)) (lf 129206375243915) (lf 68726792478765) (lf 3457359)) (node (lf 837765199679471754) (lf 14295916693) (lf 133605898215603) (lf 3391869))) (node (node (node (lf 3422773267) (lf 1875998) (lf 3422773267) (lf 3422773267)) (lf 11511308765289616048152) (lf 139103053766869) (lf 16846250171)) (node (node (lf 85232590957988797898440714) (lf 12483035194) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 11953940565911115726914) (lf 9076870068535266164902) (lf 3277089)) (node (node (lf 56628540137479) (lf 16241279077) (lf 56628540137479) (lf 56628540137479)) (lf 15906480269) (lf 7584211023) (lf 3375457)) (node (lf 131403519221931) (lf 122610110881991) (lf 1117027414004498644) (lf 286736))))) (node (node (node (node (node (lf 1204359) (lf 548880) (lf 1204359) (lf 1204359)) (lf 1071953480082866342) (lf 118211661586583) (lf 8121147495)) (node (node (lf 14161191059) (lf 16643981342) (lf 14161191059) (lf 14161191059)) (lf 136901614297257) (lf 139103053717661) (lf 68727329366109)) (node (node (lf 120409073885339) (lf 131953878499386) (lf 120409073885339) (lf 120409073885339)) (lf 1876173) (lf 66527500754985) (lf 3309861)) (node (node (lf 100616656707719) (lf 16913309820) (lf 100616656707719) (lf 100616656707719)) (lf 100949364644900102929465358) (lf 7449927759) (lf 3514795))) (node (node (node (lf 13355901063) (lf 100065759117336) (lf 13355901063) (lf 13355901063)) (lf 32439284441139) (lf 66526426865689) (lf 16577781975)) (node (node (lf 47832447000599) (lf 15435874339) (lf 47832447000599) (lf 47832447000599)) (lf 94905178124557991190806554) (lf 6376054815) (lf 1139544861982818492)) (node (node (lf 990878240020267148) (lf 14630469710) (lf 990878240020267148) (lf 990878240020267148)) (lf 126457260597382) (lf 9150634525732254580904) (lf 3473719)) (node (lf 3825606697) (lf 16107839692) (lf 62129722695729) (lf 3506539))) (node (node (node (lf 11476885643) (lf 10940022812) (lf 11476885643) (lf 11476885643)) (lf 3825639475) (lf 50033349713947) (lf 136905775456441)) (node (node (lf 963853893275631750) (lf 117659421818926) (lf 963853893275631750) (lf 963853893275631750)) (lf 68723570810909) (lf 1089999767986790562) (lf 1958111)) (node (node (lf 1946361873) (lf 131955757547606) (lf 1946361873) (lf 1946361873)) (lf 1663051) (lf 138004481728683) (lf 3293509)) (node (lf 58827831877675) (lf 133605092909203) (lf 63228563054643) (lf 3506547))) (node (node (node (lf 25840603750407) (lf 286750) (lf 25840603750407) (lf 25840603750407)) (lf 100617327796375) (lf 9224371956382669815962) (lf 8255266907)) (node (node (lf 50029859676187) (lf 15369420854) (lf 50029859676187) (lf 50029859676187)) (lf 12617973936) (lf 108203214782563847118798886) (lf 3449251)) (node (node (lf 10773348927599370633250) (lf 15704342624) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 5436448843) (lf 139104396091627) (lf 3359063)) (node (lf 4094042157) (lf 16443416725) (lf 9224480055968940048562) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 786448) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 9076770979996205891734) (lf 7986896983)) (node (node (lf 12013756563) (lf 12215148598) (lf 12013756563) (lf 12013756563)) (lf 16711622809) (lf 1135028616763703452) (lf 114852675792889672658288700)) (node (node (lf 981886983818403986) (lf 639043) (lf 981886983818403986) (lf 981886983818403986)) (lf 47834058006599) (lf 108807751488355205353373736) (lf 3326251)) (node (node (lf 127005875364007) (lf 136354877866086) (lf 127005875364007) (lf 127005875364007)) (lf 53331750412365) (lf 16175194343) (lf 3342691))) (node (node (node (lf 1138699) (lf 117657945423896) (lf 1138699) (lf 1138699)) (lf 63225878470707) (lf 136903762043093) (lf 2039929)) (node (node (lf 30238650327047) (lf 16107044899) (lf 30238650327047) (lf 30238650327047)) (lf 138001394393259) (lf 53332555800657) (lf 1056831)) (node (node (lf 990895282651824268) (lf 15435874382) (lf 990895282651824268) (lf 990895282651824268)) (lf 7047028807) (lf 109412288176133265261609034) (lf 3359035)) (node (lf 12416524455) (lf 63227757764691) (lf 111225898279995991998988336) (lf 3285391))) (node (node (node (lf 112710479093899) (lf 10469621788) (lf 112710479093899) (lf 112710479093899)) (lf 7852204085) (lf 104576584825607806998102042) (lf 1121531563521933528)) (node (node (lf 3825410071) (lf 126455514972206) (lf 3825410071) (lf 3825410071)) (lf 16980091067) (lf 893029) (lf 8658067553)) (node (node (lf 1297053187236364304) (lf 14630518874) (lf 1297053187236364304) (lf 1297053187236364304)) (lf 50033081278475) (lf 9224444023324234301610) (lf 3342663)) (node (lf 90067113590792198824411146) (lf 1744981) (lf 111830139851395168316571698) (lf 3375481))) (node (node (node (lf 9597698182) (lf 12482723870) (lf 9597698182) (lf 9597698182)) (lf 1107986675685179542) (lf 53332555816989) (lf 16980599019)) (node (node (lf 32437673615371) (lf 133053121708086) (lf 32437673615371) (lf 32437673615371)) (lf 12617973936) (lf 128108608413863) (lf 3383707)) (node (node (lf 1368103) (lf 16912449632) (lf 1368103) (lf 1368103)) (lf 14027432139) (lf 1135039063399416036) (lf 3539287)) (node (lf 25841409253391) (lf 47834326425623) (lf 68727597867093) (lf 3441023)))) (node (node (node (node (lf 4764852231) (lf 15704342544) (lf 4764852231) (lf 4764852231)) (lf 62125695688721) (lf 53332287348821) (lf 7986667575)) (node (node (lf 86321931657363) (lf 639011) (lf 86321931657363) (lf 86321931657363)) (lf 33539064422427) (lf 6510338139) (lf 139104664527069)) (node (node (lf 4093878299) (lf 1876035) (lf 4093878299) (lf 4093878299)) (lf 47834057990151) (lf 136904835915977) (lf 3457327)) (node (node (lf 8486322024707362447522) (lf 136355146301546) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 62128917192783) (lf 16040911023) (lf 3457383))) (node (node (node (lf 5033385995) (lf 126454038577176) (lf 5033385995) (lf 5033385995)) (lf 102816619585683) (lf 136903762043033) (lf 66528306077785)) (node (node (lf 100615582834835) (lf 16643981347) (lf 100615582834835) (lf 100615582834835)) (lf 1126003273486450858) (lf 1859683) (lf 909407)) (node (node (lf 17044242358287) (lf 16643981390) (lf 17044242358287) (lf 17044242358287)) (lf 15638012103) (lf 131407546245347) (lf 3506491)) (node (lf 11879653513) (lf 50033618214931) (lf 132507057856689) (lf 3457393))) (node (node (node (lf 43431850270731) (lf 10469810204) (lf 43431850270731) (lf 43431850270731)) (lf 65424633258007) (lf 121510733439131) (lf 2056315)) (node (node (lf 101715094462601) (lf 138550143057966) (lf 101715094462601) (lf 101715094462601)) (lf 4228341815) (lf 1941733) (lf 3162371)) (node (node (lf 417827) (lf 128657491050586) (lf 417827) (lf 417827)) (lf 99740291233316286277107722) (lf 68727060930667) (lf 3359055)) (node (lf 129205167055019) (lf 14564368595) (lf 134706483716275) (lf 3187075))) (node (node (node (lf 5436219409) (lf 14630469662) (lf 5436219409) (lf 5436219409)) (lf 66524279136309) (lf 68725987057749) (lf 16846315739)) (node (node (lf 50031738707979) (lf 12482887738) (lf 50031738707979) (lf 50031738707979)) (lf 811075) (lf 9076870068535266394278) (lf 3490079)) (node (node (lf 30239724199943) (lf 15705350250) (lf 30239724199943) (lf 30239724199943)) (lf 15906513101) (lf 1957999) (lf 3490139)) (node (lf 91277957943849737030778894) (lf 103367511432038389123694614) (lf 136905641320661) (lf 10200743952)))) (node (node (node (node (lf 10134610055) (lf 16912449552) (lf 10134610055) (lf 10134610055)) (lf 16174686383) (lf 53332287348761) (lf 16712130743)) (node (node (lf 1237015) (lf 14631067738) (lf 1237015) (lf 1237015)) (lf 67623924883483) (lf 6376087639) (lf 1139548161054703836)) (node (node (lf 103914386137229) (lf 16241279043) (lf 103914386137229) (lf 103914386137229)) (lf 127008023060679) (lf 136905372803241) (lf 3162419)) (node (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (lf 62128917192777) (lf 62129856946257) (lf 3342697))) (node (node (node (lf 13624254603) (lf 136349643374616) (lf 13624254603) (lf 13624254603)) (lf 837769598262853778) (lf 977398781112287384) (lf 113643749955258445950943288)) (node (node (lf 118209782161559) (lf 100067235512366) (lf 118209782161559) (lf 118209782161559)) (lf 1548349) (lf 106994141370980030466244642) (lf 2056431)) (node (node (lf 6509813789) (lf 14362124374) (lf 6509813789) (lf 6509813789)) (lf 15638143177) (lf 130307900334251) (lf 3350935)) (node (lf 8560118009301034123400) (lf 102158438020455122562727954) (lf 1085498367650955440) (lf 3359091))) (node (node (node (lf 43433863553039) (lf 131951865233436) (lf 43433863553039) (lf 43433863553039)) (lf 93696104730989123407757334) (lf 8191345281055680184474) (lf 8389615675)) (node (node (lf 972878684850667656) (lf 117659958689846) (lf 972878684850667656) (lf 972878684850667656)) (lf 4228309023) (lf 57731273482279) (lf 3260675)) (node (node (lf 1466531) (lf 138553095848026) (lf 1466531) (lf 1466531)) (lf 129207314768011) (lf 68727060930637) (lf 3490127)) (node (lf 1053944579064422562) (lf 14832836821) (lf 9224480056519836844242) (lf 3416479))) (node (node (node (lf 5570256915) (lf 15435874334) (lf 5570256915) (lf 5570256915)) (lf 12416639145) (lf 121510733455517) (lf 16846119099)) (node (node (lf 102814874558611) (lf 12483076154) (lf 102814874558611) (lf 102814874558611)) (lf 1679561) (lf 9076870067985174806694) (lf 3178789)) (node (node (lf 88859811120682653817520134) (lf 16242221170) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8707854109071898132620) (lf 7584210991) (lf 3408225)) (node (lf 97318524477583) (lf 119311441649815) (lf 1135041812513980628) (lf 1335312))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x269e40782171195 0xe5c2be849b0709 0x15ec2be892e9353 0xbc417b84e49357) (w 0x54c0ac84e6935b 0x26c619d830a935f 0x233a4d9c60709c9 0x234a4dac98b0afe)) (q (w 0x26d64da857b0b12 0x1e424dbc05b03e5 0x1f5438a47918fd6 0x25b24ddc7951373) (w 0x20da4dec9650a06 0x10ac41d49bf8856 0x25924e0c99d12d2 0x1f4a4dfc98f137e))) (q (q (w 0x1f543da49c38faa 0x3cc47e47d38fa6 0x271e26084f4938b 0x1c424e4c4350615) (w 0x181c31e47118fd6 0x3cc48149cb8a06 0x1fa435d49cd92aa 0x1fac3be49cf8dde)) (q (w 0x274e3f587e893a3 0x1fea397c7eb0e5d 0x1e5a4eac8830742 0x275e27587978dd2) (w 0x1f3a4ecc1af04d9 0x276e35d89d393a6 0x1ec24eec1b30a51 0x27863f489df8fd6)))) (q (q (q (w 0x1eaa37cc6ed0df1 0xbf42b187450f9a 0x1eae0eb820c8ac7 0x1ec24f1c17903e1) (w 0x11bc42f49e58e22 0x1fcc35d49e792b2 0x1c5c3dc86f493d3 0x27b605e841093d7)) (q (w 0x27be333866911f5 0x27c630386091285 0x27ce2bc85811315 0x27c44c786131295) (w 0x182430b88f093eb 0x252c30588de93ef 0x182c47449f793ee 0x18544c749f98c0e))) (q (q (w 0x7ca4fcc9f911e2 0x21ac43789fb8396 0x57c11e801093fb 0x1bfc3eb871e93ff) (w 0x1a3211ac167046a 0x1c7e36585f10582 0x280610a850b0b59 0x140c32187d30b59)) (q (w 0x181c2c086cb0aae 0x280e2b385b88fa7 0x178a502c4370ca9 0x159c2a44a078bea) (w 0xb4c166890c9413 0x283631386c89417 0x1e12507c6ef0fb5 0x1ee43ae4a118f0e))))) (q (q (q (q (w 0xe24509c7f10ebb 0x8841764a158d76 0x1d7e3c3875e942f 0x1b9c3924a198e32) (w 0x287616b886e9437 0x1df450fc7eb0ee1 0x23ec32e890c9443 0x289637587369447)) (q (w 0x1bcc513c7df0e61 0x289651287769453 0x1f6a44fc89f0021 0x22f40084a2b943e) (w 0x28be4518010945b 0xba2449c8930021 0x1b943a44a3185aa 0x28d638482fd1467))) (q (q (w 0x5b23f7c7ef0d75 0x10c44e44a378516 0xf14311840a9393 0x28ee37487169473) (w 0x28f624d84a51279 0x43e088800b021d 0x28f443984a71249 0x28f6315826c8223)) (q (w 0x1ca251fc2250545 0x136434f4a418dd6 0x1f543b44a4389ae 0x1d9e3f587668ed3) (w 0x1bb43de4a458f9e 0x29041304a478b62 0x182c46e4a498dee 0x185c43a4a4b926e)))) (q (q (q (w 0x223c0084a4d90da 0x1c5c3dc87f0911f 0x293e0fa87178d76 0x1d6a528c6ed0e35) (w 0x12041854a538ed2 0x237c20e88f094ab 0x1d9c3be4a5791c6 0x296e3ef87dc94b3)) (q (w 0x194a375c6eb0ded 0x18244b646f7886e 0x86c0b64a5d927a 0x250444d88c714bf) (w 0x261c45e8a3694c3 0x22f40b64a63859e 0x196434748bd930e 0x22f410d88d694cb))) (q (q (w 0x250444d816c91af 0x25063a182fc9137 0x299e0ae815f056d 0x29a626b84d90d41) (w 0x28de3398a67146e 0x21aa533c28b117a 0x21b245fc8bf05be 0x22fe45f82e105ba)) (q (w 0x29ae47c86091215 0x29b643a8609110d 0x29be436860b110d 0x29c6441857d10e5) (w 0x1b960b386e50e11 0x832384c6250d91 0x17d43294a738082 0x29de16782b894eb)))))) (q (q (q (q (q (w 0x29e615c8047056d 0x29ee33e81d70a9d 0x29f6471860b12d9 0x178253fc21f05cd) (w 0x19c43644a818bea 0x2a163f587569507 0x1f7c3b94a878efa 0x2644288899e9513)) (q (w 0x2a363ca84e89517 0x2a3e30c85f50c9d 0x220a373c6e71519 0x21e443f86d50a22) (w 0x1b3c365896c951b 0x21e436988869523 0x1b4436a896c9527 0x61428a84fc952b))) (q (q (w 0x238c36988f0952f 0x228c4b1816c9533 0x1c964dc87249147 0x26e60ad815f04d5) (w 0x2a6e1f281230139 0x27bc482866b12ad 0x2a760418a9a93df 0x2a7e43582db1181)) (q (w 0x2a7c17082d910dd 0x2a863ea875a953f 0x22024dcc9b914bd 0x21ca52fc8830af2) (w 0x2552551c87f0b0e 0x2202552c98d076a 0x21ba553c8730b06 0x196432f88850472)))) (q (q (q (w 0x140c2744aa99112 0x75453982ba9557 0x42539c6c70d82 0x2264008488b9116) (w 0x2ab625c88809133 0x120c0934aaf910a 0x2594369898e9563 0x134c26c85de9567)) (q (w 0x6660ad8198956b 0x16f42dd833d0a4d 0x16042bd8992956f 0x60410d820a9573) (w 0x184c30689489577 0x21fc072885a957b 0x1e1c3f94abf9206 0x25a4369899c8fe7))) (q (q (w 0x13643284ac1952a 0x8dc1364ac389aa 0xcfc2df4ac5816e 0x1ba43db4ac78676) (w 0x264c2c288d28dd3 0x15fc2bc88d08f6f 0x16144b347b78f6e 0x11d44a748d19196)) (q (w 0x1e82564c85512de 0x72c15247a18fd6 0x1f543e14acb858a 0x1fae3f587be8f87) (w 0x65a566c5550b75 0x5e44aa4acf835e 0x283c3df4ad191c2 0x127424d88728f7f))))) (q (q (q (q (w 0x283e3e78642893b 0x1f42569c4d70ae5 0x1c940fb47d194b6 0x2b563eb86d68e4b) (w 0x2b5e0b380030dfe 0x18fa56cc1c5039a 0x12a44944adb8a02 0x190224ec49d10f2)) (q (w 0x17ac4434add8856 0x2b863ef87c095bf 0x1e4a571c1cb03ed 0x2222572c7c10fbe) (w 0x1b5c0014adf95be 0x296c3d946d78db2 0x1ece2f585cc8db3 0x1cc4573c7df0e25))) (q (q (w 0x65e0ad81968e63 0x235648581cb11a9 0x1ce2574c27b1045 0x9ec56e46ed8dda) (w 0x2b760bc84ea8e73 0x2bae0b084d30989 0x1a2a397c72f0fb5 0x1242a94aed88f6)) (q (w 0x15543464aef808e 0x16f419e83a495e3 0x1142a94af38b76 0x159c2a540458086) (w 0x1d5e4ef875695eb 0x1a7a4efc3a10b61 0x8bc2e74af78ace 0x189431484c495f3)))) (q (q (q (w 0x295623e8a5495f7 0xaea3e0cae70f81 0x16c4074afd88ae 0x11a42f486a295ff) (w 0x2c0e08484609603 0x1cd4582c7b90f49 0x2c260e58532960f 0x2c1e2998b070549)) (q (w 0x1c8c585c7df0f45 0x2c3e13f82e6961b 0x2c4615f85550d49 0x7ca589c6ed0541) (w 0x5bc27c4b1593ca 0x1e8e57387a2962f 0x16e2573c17904b5 0xf8c3524b198aaa))) (q (q (w 0x1d0c3eb87609637 0x2c762f486408ec3 0x24e23a8c7d70ea1 0xb3c3514b1f8bd6) (w 0x2c8e10785ae9643 0x2c9619c8337037d 0x119a593c5570d21 0x16ba594c677078a)) (q (w 0x1f543ca4b2b8aae 0x2cbe1ef830a965b 0x16e42de81b90a4d 0x2cce1ec830a9663) (w 0x149259ac4230c81 0x2cde32786530376 0x14ca59cc1b90ca9 0x19f42a44b3b960a))))))) (q (q (q (q (q (q (w 0x1c6e523871a967b 0x9b4523c1af0331 0x425a0c271167f 0x83c1764825904a) (w 0x1bbc3ed86909687 0xc56a87428ddf 0x1654261474385fa 0x8b456b4ad58b2e)) (q (w 0x1a6c3004b45844e 0x5a60b48010968f 0xbac17481b50525 0x2d2611c82708527) (w 0x2d2e35f82390579 0x1a7a51aca3502cd 0x134c2614b4d87c2 0x2d3e19a83248987))) (q (q (w 0x123e24783050921 0x27b2248c7870f75 0xf8c2ef49ed9392 0x2d4e1e1846116a3) (w 0x194a53ac61914e9 0x10325aac64f0376 0x11825abc413066a 0x1ce25acc46706e2)) (q (w 0x8e42f347398c16 0x1f7c3794b5b8cf2 0x1aec4e986408de7 0x2d7630285eb13a7) (w 0x11245afca890fd9 0x1b3c2368b618d76 0x189c2624b63892e 0xd3c3a144c58c46)))) (q (q (q (w 0xccc27e4b658692 0x1241b14b67867a 0x15ca5b4c46108ba 0x1bbc3b8457386f2) (w 0x8842dd46ef8892 0xe1c54384b48ee3 0x14ba543c57d072e 0x2dae32d85790aae)) (q (w 0x1dca5b6c5110b7d 0xeb43a146f38de6 0x186c32843ad876e 0xd34073844c8ee7) (w 0x15cc2dc4b6f8cce 0x1e943dc877496e3 0x1ee60c2816c8f4b 0x20825b9c6790d91))) (q (q (w 0x1a7a5bac7f7027a 0x11b42264b778cda 0x15ac2a44b798cba 0x1246248878496f7) (w 0xaea3c2c2390bc1 0x5144004b7d859a 0x1db2400c8cb10d6 0x2dfe12e8a419482)) (q (w 0x13da5c0c3970b55 0xb4c1744b838a2a 0x1aec3f9876c970b 0x1aea5c3c3f50fe7) (w 0xc9c2074b898fda 0xa16142826e9717 0xb341744187830e 0x1f743ef87ec971b))))) (q (q (q (q (w 0x1f7e34587dd8d76 0x1a323a4c74905f9 0x62c5c147ed8fb6 0x12d25c1c16d0aea) (w 0x1db23f4c7e913a2 0xb7c5c3476d8f0e 0x76c4ff49d18166 0x2e3e37687f4970f)) (q (w 0x102a5c8c6bb054e 0xb3c15d4b93864e 0x1cae3a0872a972b 0x1d0635d825d0fea) (w 0x10325cbc0a704f6 0x12d25ccc40b004e 0xbb2248c5ab0922 0x6ec1764b9b84e6))) (q (q (w 0x2e7e3958260973b 0x6625c9cb991725 0x2e86135826d004a 0x26ca4f0c9e10d75) (w 0x9fc1354ba38a06 0x2e9e046826c974b 0x146427b81af0ca9 0x2eae0c484f69753)) (q (w 0x1d1417e4bad8a32 0x1f3420d84170e8b 0x16ac36c868a8837 0x13dc0148324975f) (w 0x1df425a4bb189ea 0x13d44ee84fe9767 0x2ed6288864e93bb 0x2dda5dbc28304dd)))) (q (q (q (w 0xd1c2a74bb98bea 0x192c51e4bbb8382 0x2ef607982a68c97 0x11325dfc1b30a49) (w 0x296425a4bc181e6 0xa0c1354a5987ea 0x1d1e3a382fc9787 0x177a5e2c4b70bbd)) (q (w 0x28cc3864bc78c02 0xb3c350470d85fa 0x158e0f485629467 0x2f262c686750d91) (w 0x1b223f4c7e90d75 0xb4c3524bcb8b1a 0xbf63b082fc979b 0x119a3b0c7870eed))) (q (q (w 0x2e3c35d47778216 0x2e3e059825c8f0f 0x23025e7c58d1661 0x11f45bb48c185ae) (w 0x1524025836097a3 0x1e1c1514bd38a96 0x1e5655087948f0f 0x112a550c0e30895)) (q (w 0xae25afc6bb16be 0x6ec1734bd5859a 0x2f6618a838497af 0x9aa509ca130d75) (w 0x194a5edc26d004a 0x21404e4bdd8506 0x130e0b084c297bf 0x652122c15f0489)))))) (q (q (q (q (q (w 0x56c0ce419582b6 0x17f626c85fc833b 0x131a2ffc4d90bfd 0x57c12144c782c2) (w 0x7760ae81dc8487 0x78a0efc15d03bd 0x5740f041e382ba 0x66e0ad819a83c3)) (q (w 0x9022fdc4d90bf5 0x57c11f424182be 0x180626c8600847f 0x14922b8c4d70ae1) (w 0x1354294452589aa 0x15d626b85748a53 0x149a2b7c4d70add 0x12ac594452789aa))) (q (q (w 0x2b3e0ad8ace9653 0x2b5257dc16115f5 0x18945ad4ad582c2 0x2d1e1f18b4696b7) (w 0x2ed2262c1610989 0x18945a44bb58c36 0x7460aa81d09693 0x17ca4e5c6d11395)) (q (w 0x197c38f45f389a2 0xd5e17983568e3f 0x74a1aac2f306a9 0x133428641d382aa) (w 0x143e266850e8a1b 0xefa2b2c4cf0ac9 0xbd41de43bf85ea 0x73e0aa81ce877b)))) (q (q (q (w 0xc720bfc15302fd 0xbc418d431d85e2 0x12f60ac84bc8637 0x12fa25dc1590975) (w 0x2a3454944bf82b2 0x1ce63698738951b 0x2eb20c3c0bb030d 0x18945b94bad8c3e)) (q (w 0x2de624b8b7896e7 0x299a500c6d11401 0x19dc5a94a6794c6 0x2ea630d8ba896a7) (w 0x26e211ac1570469 0x197c56549b985c6 0x2a1e36a8a869597 0x1ee25b1c65d16c5))) (q (q (w 0x2a7c4fe47b982ba 0x2b660aa8ad893fb 0x1bba5b2c2f316c9 0xbd41d646ef8cba) (w 0x296624c8a58875b 0x2742248c6d50921 0x185c5cb49d18c2e 0x2e0e0048b82972f)) (q (w 0xa370c6e10005 0x1b6c00146e38dc6 0x1b7636e80028db7 0x59a001c6df0005) (w 0x1c040b346df8dfe 0x1c0638181668dff 0x59a381c70502cd 0x1c8412941678e0e))))) (q (q (q (q (w 0x1c163fa86ba84a7 0x94a35dc7f10d75 0x1f5c3c542538faa 0x1c863eb874a8e0f) (w 0x1bfa36dc7d90db5 0x1f3436e46ff8fb2 0x1c063e687008dbb 0xa3a2c7cd0e89)) (q (w 0x1ebc38140038f5e 0x1b863bd86e08e07 0x1c3a3a3c77b0e8d 0x1cfc39e470f8e7e) (w 0x1b8e39f86e28e7b 0x420adc15b0021 0x574008416182c2 0x57e0af801082bb))) (q (q (w 0x4239fc8950021 0x21a4008474b914a 0x1e2e45480108ef7 0x423d7c8b50021) (w 0x211c00847cd9162 0x1f5e45c80108fab 0x423ecc8ad0021 0x240b640118ffe)) (q (w 0x36006816c8013 0x12f2007c00f02d9 0xbdc25d416d85ee 0x12f617b84be8977) (w 0x12ea0b6c4cb02d9 0x132c25e44bb8996 0x12fe26984c6897b 0x2d1a263c4d315a9)))) (q (q (q (w 0x15fc50047f189b2 0x1ffe1678a368feb 0x2b2a423c6291371 0x126c543486985b2) (w 0x229625389d0912b 0xe2a454c4d71705 0x1d7422783f7026e 0x1fbc35d8a890ed2)) (q (w 0xd345ec48ad9712 0x2a243ac48b18b02 0x34004815e916b 0x26e61bc85bc9173) (w 0x274628285071469 0x9c2500c04703c1 0x2345a04271948e 0x11c0864a37800e))) (q (q (w 0x78415e4a478572 0x2b2e0058091150f 0x14ca56ac9e10b5d 0x29141f94b41852e) (w 0x15b45984a458c82 0x2d461ec8b50968f 0x2e0e2f083db0bcd 0x16e25ecc58f0d91)) (q (w 0x2c1435d4be195a6 0x2f962fb8bb497c7 0x2f9e18b830f0e85 0x2dba5f4ca891711) (w 0xeac5e24beb88ea 0x2fb604683ca978b 0x1e3a5f7c0930795 0x1b643464bf18dc6)))))))) (q (q (q (q (q (q (q (w 0x3c004888a97e7 0xeac2f14bf5801a 0x2dc62888b7097ef 0x2b525fcc2cf0d49) (w 0xeac2304ad58aae 0xafc1754bfb81c6 0xc641c44bfd841e 0x2d9202cc58700b2)) (q (w 0x1f6c34743bb8776 0x29160538a4497ff 0x1bbe2ab834d0ddd 0x3006466828d17e9) (w 0x2c8a5cdc20f1735 0x9cc1734b238aaa 0x301605383f29807 0x2912603c02102b5))) (q (q (w 0xc3c5b24a4584f6 0x1d1c3ce4c09862e 0x3036371879e9817 0x1b22607c56717a5) (w 0x12ea608c58f0c52 0x6e45ce4bf197e2 0x15842af8a349827 0xbb410785b0946b)) (q (w 0xbb260ac2730c72 0x30543214c178446 0x1f3c31e87b10f9e 0x306615f82e8982b) (w 0x16aa50ac3151429 0x155c2d54c1b93c2 0x39c23a844a983b 0x28de0498a36983f)))) (q (q (q (w 0x308607182250571 0xbaa611c28105d1 0x23345fa4c25841e 0xbf617e83bc97eb) (w 0x16e2613c34d0891 0xd345b04c29874a 0xe5c3f44b618b06 0x122418547e98afa)) (q (w 0x30b63528c2b890e 0x27a2617c1bd01bd 0x1eb2618c6050cc6 0x62414247ad8dca) (w 0x2d361ef8b4c850b 0x142c2d881a70c7d 0xc341d5840a834f 0x2341e64c338892))) (q (q (w 0x13d21e6c4110816 0xc7c2c786270a26 0x30de18f84f4986b 0x30e619b83330b71) (w 0xcf62de833d0b75 0x2f1a4e3c593138d 0x30ee33a86210982 0x164c61ec4c10a91)) (q (w 0x190c12785f2987f 0x17e41e085de8be7 0x18f2620c6230cda 0xda41c245f38be6) (w 0x4c371436d86da 0x1d941c483850066 0xfc41fa807b077e 0x31161398c189887))))) (q (q (q (q (w 0x1522623c37306c5 0xd5a624c56906b2 0x312e1c483850066 0x1e7a501c58d1405) (w 0xc7c205479f8dca 0x313e3ff82e8989b 0x1b22628cbdf01b9 0x31562c98c538c42)) (q (w 0x315e27f833709ed 0x2f4a5a5cb4b16e5 0x31662608c3d06e2 0x316e31383230821) (w 0x102a62ec2430579 0xcfc5014c5f9872 0x159c62f8c618676 0x17543504c5f8b1a))) (q (q (w 0x319608182ba98c7 0x318c5e94c6783b6 0xd8400583ca98c7 0x31ae0588b6498d3) (w 0x2f62636c31507e1 0x24c5654bd98c42 0x280650082b89597 0x2cf24e3c621138d)) (q (w 0x2a740704c6f8aea 0x16aa54ec2e901be 0x31ce1c88c718abe 0xc04313831f0799) (w 0x31d633289ce879b 0x31de312823904d5 0x37c07080830139 0x2b361078acc8107)))) (q (q (q (w 0x11fe241847f0615 0x31e62a483790ae9 0x31ee62587511281 0xb9a63ecc0b0a19) (w 0xa40ca4c7f8506 0x2dc2640c4f709ea 0x10543294b718b1e 0x164c3644c8384e6)) (q (w 0x2ac1fb4c858c36 0x19ec6244c878772 0x10cc217830a9893 0x186c28b8c369913) (w 0x11dc20b84b48a2f 0x13d419a8bb0986f 0x10ec21c830a9917 0x323614782ec8873))) (q (q (w 0x26c61ef83751361 0x3212647c67b1795 0xa3c1744c918cf6 0x32562b5830a9927) (w 0x118264bc28f0ca9 0x2c8c17741018202 0xd645bd4b238d4a 0xaec047824296f7)) (q (w 0x164c5754c99856e 0x327637187549937 0x327e3f787c30b91 0x3212650c50109e9) (w 0xa1c32a4ca38cde 0x1952652c61b0a32 0xecc1dd4ca7851a 0x32a633e86c88777)))))) (q (q (q (q (q (w 0x164c655c66f0d91 0x2886510844c995b 0x31b2657c027169d 0x161c3f9860d076a) (w 0x17823f9c60f0cc6 0xbb2325c6190c96 0x2ea46404c6d8506 0x32ce52a8bb89963)) (q (w 0x12461cb85570921 0x32d61bc837308b9 0x322265bc4811771 0x19dc1e284ab196a) (w 0x32e611c82b8996b 0x32da60ec3971839 0xd5a65acc89196a 0x4c17d83b1193a))) (q (q (w 0xe2462183f10066 0x1df454287671352 0xce1cb84b514b2 0xbee2ef8bef0bc1) (w 0x145a1d8c2391741 0x149228bc4c10b26 0x15a41854bef8372 0x32de2f48650993b)) (q (w 0x301217cc2f90639 0xa246584c05883e 0x16743454cb18caa 0x270c30285eb0c7a) (w 0x1dfc3c089cf14b6 0x167630284b50efa 0x12323c0c5eb14c9 0x5d42734a658602)))) (q (q (q (w 0x1f4431e4cbb8a0e 0x16742cf85a10d16 0x2cba2cec6050bd6 0x1d84226459f86e2) (w 0x1f4607985a193d2 0x32f61e380c10819 0x32fe1e085f70bbd 0x159c6308b4d0615)) (q (w 0xbfc182843c969b 0x318628a8770887b 0x2cca379c6f30271 0x14446584b3386e2) (w 0x1f2a658c6c70d8a 0x8942f047cb8e8e 0x19dc1e481009983 0x13d419f89dc8203))) (q (q (w 0x33163e7863c9987 0x186c28c82910ca9 0x33261da83f2998f 0xae2665c3b507e1) (w 0x28941524ccd93fe 0x3346112826a999f 0x1e9a669c22117e9 0x1bb41524cd58ebe)) (q (w 0xc2c1bc85b899af 0x336e1f085fe99b3 0x19d462a4cdd8ca2 0xcfc0dc852898ab) (w 0x17c42f78a3499bf 0x338e074844a99c3 0x56a672c61f0ca9 0xaf2046c025011a))))) (q (q (q (q (w 0x142c51a4ce783ae 0x15e45954ce98a12 0x33ae32f88d89657 0x8d2593c65b164d) (w 0x3bc3714ced80fa 0x19ac5e04cef81d6 0x3b407886e09783 0x31d63068c7499e3)) (q (w 0x239c007800d111d 0x33ce08382ba911f 0x223a67ac21f040d 0x514401488f8012) (w 0x328267cc86d19ef 0x33e44714ca1896e 0x33ee67b88e299f3 0x177a67ec21f0b7d))) (q (q (w 0x12d267fc3e107ae 0x33fa510c0f31442 0x2c0a680c6210982 0x19bc57b4b038cfe) (w 0x340e0c284f695ef 0xd825f6c3d717d9 0x34162a9854b06e6 0x17ca683c6c30d7a)) (q (w 0x239c44745f38f96 0x223e0a188e28f97 0x66a684c28b05d9 0x270c4e54d0b8366) (w 0x343e2ba8c3c9a1b 0x2daa688c6370d15 0x6141034bc5978a 0xaec04782b69a27)))) (q (q (q (w 0x33263078cc89a2b 0x16aa68bc28b0f95 0x1d7c1c8838506d6 0x34663c887b10f32) (w 0x196447e823912d5 0x1f456c4d1b8cbe 0x21a43978b2680fb 0x2c3412f472f858a)) (q (w 0x102c046841090d3 0x2b9657285ca9a3b 0x7ca3bbc67f0eed 0x1c6c0fa4d1f94a2) (w 0x2cac0e58b148e37 0x34861b783a4962b 0xd8c1ef867b08c1 0x22c0af4d238616))) (q (q (w 0x349e33d86c89a4b 0x1a32694c23f0bcd 0xcd41934d2b8aba 0x179a696c413081a) (w 0xf146944d2f878a 0x119c5ac8d229a63 0x34ce0c7826e9a47 0x34d60ae815b0419)) (q (w 0x13d427f81b30329 0x9c61388a3c9a6f 0x34e647e81cb12cd 0x154a398c7310541) (w 0xc7c1854d3b83ba 0x34c633b8d309a7b 0x2b5a69fc66d0d91 0x20120b9c17b02e6))))))) (q (q (q (q (q (q (w 0x8bc2e64d41842e 0x351656189829a87 0x7c26a3cae10b99 0x8bc12d4d4994a2) (w 0xbdc2658ad69a97 0x353e0bc84ba9a9b 0x34ea6a8c05f03e9 0x1a6c2ff4d538b1a)) (q (w 0x355e39881f69aab 0x3566010802309fd 0x104c206831f1a45 0xa840b78cd09ab7) (w 0x334652886ed03e2 0x13da6aec17912c9 0xb041504d5f8a22 0x32726b0c2d7044e))) (q (q (w 0x155c3464c9d958e 0x359625c85ca9ac7 0xdc42a882a9047d 0x359e2b58b770d42) (w 0x1a8422a82a90aa1 0x1a7457e445596ee 0x154c363846295fb 0x14e422d86c89ad3)) (q (w 0x1a8c1558d688a73 0x11443514afd95fa 0x2bf429d82a90d92 0xbec11f84550a72) (w 0x177c0498d671912 0x186467f85f50bc2 0x135c519823e88ab 0x17842ef809308aa)))) (q (q (q (w 0x22e222ac5f50c32 0x14e65aa864f09aa 0x17842ef809308aa 0x154a22ac6190bea) (w 0x1fea519c54b06e6 0x202257ec05f00da 0x359e57e887300b6 0xb9a6b4c39b0b61)) (q (w 0x35744714d6b8552 0x6e432682ec9abb 0xfca6b6c33f0a4a 0x22e26b7c0b30c2e) (w 0xbfc183843f0522 0x35ce147843e9ae3 0xe2c02980c90055 0x184c1f8876b0eba))) (q (q (w 0x21d2015c415062a 0x1c9c3ae838700da 0xb740bc839704b6 0x231c4a3893d0c2a) (w 0xae139802b11be 0x185c0538b7f1809 0x233c474883705ba 0x3012064c94312ca)) (q (w 0x5e430a825b1482 0x2374492882d05ba 0x3240158929118a 0x57c2bb8595159e) (w 0xd1c22d835f0d92 0x24c13983ab044a 0x29c16e8b7e8057 0x24a441688c5180a))))) (q (q (q (q (w 0x249430a86c90b2a 0x2b9c40048c791ba 0x233c16e8800919f 0x30dc23c8c7a919f) (w 0x23cc36a83970066 0x236c47288ed11c6 0x1d743be88cf111a 0x1dbc3b587670e56)) (q (w 0x105418a861307e2 0x24f40a188748067 0x3244638033105e 0x31bc36385770b2a) (w 0xcd421d83410056 0xf146b88d730656 0x11542e1852b0886 0x9cc67f83ab044a))) (q (q (w 0x35b4328823f093a 0x18642f085df0126 0x20c40a188768057 0x21040a188888067) (w 0x12d4019846d0193 0x1fba019c6d5072e 0xb7436783418cba 0xcc469899f12b2)) (q (w 0xb7436683408067 0x25a4465896f129e 0x1b5416e87ee8683 0x24cc49c88c50cba) (w 0x28441a08033124e 0x185446787291436 0xa3445c4033882a 0xd02394c8e70683)))) (q (q (q (w 0x1654394803312e6 0x10dc1fc86c90aee 0x9cc24e802b05f6 0x89422a8d6d0ca2) (w 0x33fc2f085df0126 0x39442f402b8c32 0x22e2019c9071106 0x30fc64584d70a32)) (q (w 0x164c1fc82fb08b6 0x17842ef809318aa 0xae015861919fe 0x148c56381b50ca1) (w 0x152426b88b90616 0xfe417d8c4908b6 0x33fc0158bcb0b1a 0x18642f085df0126))) (q (q (w 0x17842ef80930a72 0xe5c1c3402b8c32 0x14e636a8b808683 0x1ca651985750a95) (w 0x1c12373c6e70eb5 0x76410648c79626 0x19cc5fc48cf8b2a 0x3400487ae91a7)) (q (w 0x86c0044a4192fe 0x2b9e10d88b8959f 0x240400680091125 0x287650e886c9627) (w 0x81a460c2dd1181 0x34004815d02b6 0x2e0643e800c96ff 0x1dea5fcc87d0011)))))) (q (q (q (q (q (w 0xb7c5c0cbf91702 0x21f40074bf98f96 0x2fe63e582df17f2 0x8241038041180d) (w 0xa2c1408bf8980b 0xb7c16d88d897f3 0x31be0078b12980f 0x90a603cc071439)) (q (w 0x31ee15d82b50cf2 0x2dfa68acd151809 0x345415d4b7f801e 0x21f40078b809a2b) (w 0x17845c186009703 0x35c62c882069adb 0x16ec2df837715a5 0x35d662b83249ae7))) (q (q (w 0x81a6bbc4c109ed 0x13fa6bcc1b5035e 0xf641e54d7b861a 0x17ec58d85fc9afb) (w 0xe641d089328bf7 0x11b423788649637 0x2c4c16b87ca9aff 0x23f4237884a9627)) (q (w 0x1f2c16b89009b03 0x159c2dd42d7801e 0x36163c7816c9b07 0xd341c24d878dca) (w 0x362e1a683869b13 0xd8a69fc6231a7d 0x226c6c46716b2 0x19f46824d8f851a)))) (q (q (q (w 0x164c27e4d918b2a 0x1f2c16e8c009b27 0x23826cac28d0506 0x257a6cbc8c905ba) (w 0x36666bf885308f6 0x130a58fcb1f1269 0x7826cdc58d0b1e 0x17d43504d9d8cfa)) (q (w 0x368618a88dc9b3f 0x368e15a808b18f5 0x36961a783490759 0x238a6d3c3790ae1) (w 0x36a6424886d027e 0x36ae3fd814b10f1 0x36a416f8dad9086 0x36be0a587fa9b53))) (q (q (w 0x36c641382df1045 0x36a267dc2df19f5 0x36a66d88bf9171a 0x1eaa6c8c1d71b21) (w 0x17a45fb47ab8b2a 0x36c66bc8b7e97ef 0x2b2252cc41f14b1 0xb7c4714ac99b32)) (q (w 0x5244214db390f2 0x36de14682ec9b6b 0x36e6005800700dd 0x36ca6ddc5571101) (w 0x36ce3fd8da9029a 0x369e3508da70d45 0x36a46d982df111d 0x188c22b8d7c911f))))) (q (q (q (q (w 0x21e26bec5e10bca 0x6441054da9829a 0x5343fd4db39ab2 0x210c0a387fa9b7b) (w 0x19e425f84f6828f 0x82a6dfc6bd0cfa 0x1b1c6e0c01f004a 0x371630389ce9b87)) (q (w 0x9bc1358dc31a49 0x29542464dc38d8a 0x371e1f18c2b06ea 0x153c2a6867515d5) (w 0x194c19f8bbe8a9b 0x2efc32a4dc98ca2 0x37242ff83e10602 0xd7c08284629b97))) (q (q (w 0x373e2bf85b09b9b 0xe9e1d382ff0751 0x78a1d4c3050749 0x35e46e8c20b0086) (w 0x16b26bcc1b5035e 0x175c5754dd38a06 0xfc452983849bab 0x376616782e69baf)) (q (w 0x376e442866310ed 0xbbe0d781ad05dd 0x371e3508dc70d49 0x3776288858f0b75) (w 0xd34618875f070d 0x19ac6714ddf8942 0x17042c7852699c7 0xa346ec4de18b7a)))) (q (q (q (w 0x37962b386a09bc7 0x36da6f3c51f1701 0x37ae5c08de98442 0x306a6f6c34d0899) (w 0x14c260dc6cd0aae 0x11b443b4def8396 0xcfc19a89c69be3 0x1d744d488789be7)) (q (w 0x8ec50e8a6f0d76 0xd7433584a10ef6 0x2dec61e8877068e 0x221c5e386d10ad6) (w 0x2e1c4378d0110fa 0x164c51986210bce 0x4b261ec4c10cea 0x354a096c843057e))) (q (q (w 0x6240c2823f0016 0x2e1c5c0851509ee 0x164c33a85531a1e 0x18fa687c4c10c42) (w 0x30f43e780dd15d2 0x12843358361139e 0x17a4439830d0886 0x188433a84c10bbe)) (q (w 0x356a574c8870da2 0x2ba443b8c3d8956 0x6f4192888314e2 0x315c28085150376) (w 0x2e040ee818509ee 0x18842c9867510fa 0x2874437804b0982 0x214045886d14de))))))))) (q (q (q (q (q (q (q (q (w 0x1c049823b011e 0x287628a8b80837b 0x14a4574c1bb04dd 0x9c014823f143a) (w 0x1dec19083231762 0x1304310804b037a 0x6e417341bd8b26 0xc845c08bb10376)) (q (w 0x6f415489ff0646 0x12c26086210b26 0xc9400383ca837b 0xc8c1e3877a943b) (w 0xc2c1ac8a1c9aa7 0x2f4c1e4877a9ab7 0x354c6ad82ff0642 0x12c0de85e71706))) (q (q (w 0x164c33a887d0a86 0x1dea0dec4c10c42 0x31a663483c906be 0x2e026adca1903e9) (w 0x177c5e3869905de 0xc7c1908c5718d2 0x152c310887d0602 0x19d42c981bd1466)) (q (w 0x30f41924df58982 0x30f6003808f0116 0x17e461e88a90ef5 0x152c1af83c30bbe) (w 0x28cc6fa830b1706 0x19d443e8593037a 0x4b261ec6210982 0x1f6c345868d08ea)))) (q (q (q (w 0x21ac45f858b139e 0x13dc0c4818514de 0x19745c085750a2a 0x22242f483e70d96) (w 0xc941e08c410bbe 0x1284002803f0092 0x2d4461e887706c2 0x28cc2aa8df50616)) (q (w 0x19d443e81bd0a96 0x21cc26086210b26 0x3104687412d910e 0x188433a83051706) (w 0x2ba427b41bd8982 0x2e042f0823f0312 0x15ac5e384070c02 0x76c19281bd0616))) (q (q (w 0x188443e80050016 0x19d40968553187e 0x2f1a1b0c4c10b26 0xc8c6a981bd192a) (w 0x30fc260862110fa 0x2f1a0dec675025a 0x19d41858a1d0ad6 0x30fa50ec4c10c42)) (q (w 0x19d418285931152 0x17ca574c6210982 0x1f3c2d583950722 0xfc43b587670dd2) (w 0xf7406e88230846 0x177c36881bb0756 0x17e44418a710a52 0x340457486830ace))))) (q (q (q (q (w 0x740138a1d079e 0x29b45d883250a02 0x12841b081bd10ea 0x21ec438887d10ee) (w 0x130431085930b86 0x15544438873061a 0xd8633a812d187e 0xf0c2ef85f91151)) (q (w 0x1d121cac621060a 0xfc43a984190842 0x1ec454287671896 0xeac3fd839b0b56) (w 0x220c5388bc70da2 0xc2c1b28c490ad6 0x2ec41928501072a 0x21f443a811114da))) (q (q (w 0x1884295887b10e2 0x15544438873061a 0x164c33a812d187e 0xe561b084430982) (w 0xe5459480470379 0x19d4096855306c2 0x7da0dec4c10b26 0xe6443c43619ace)) (q (w 0x162c3fd8afd0712 0xf7632f86ba872b 0xd8438c875f0729 0x21ac54f858b06c3) (w 0x21cc18681d903b6 0x19d409685530382 0x315c0b7831f0222 0x13043108593037a)))) (q (q (q (w 0x23c34b8464872b 0xf242ef85e7178e 0x208c2118a448793 0xeac046808701ba) (w 0x21b469d823d0bce 0x1b440d78189030a 0x18842b388831702 0x13042c98675187e)) (q (w 0xf2417d86010bd2 0x44453683950ef6 0xc8419c8c5710ea 0x6f41808335063e) (w 0x21f4443812d187e 0x130431085930cea 0xcd45d48b80810f 0x21c2608593011b))) (q (q (w 0x2ec428c8b808223 0x164c6a98111025b 0x44604384c10c42 0xa40c28b8703b9) (w 0x164c5c0851909ee 0x28cc04384c10c42 0x17dc2c9887d0616 0x130433a85e7010e)) (q (w 0x164c088808d0c42 0x4b2088c0870982 0x354c049877b0642 0x19d408885df0bc2) (w 0x21c26086210b26 0x21c5d68b808223 0xc2a096c4c10b26 0x8fc5c38a33011a)))))) (q (q (q (q (q (w 0x164c33a887d0bee 0x44400580050982 0x4b4015812d010e 0xae04384c10cea) (w 0x76c4358a9f06c1 0x29c443981c103b2 0xc7c634408d82de 0x21f42a98a330616)) (q (w 0x179c08880050b26 0x130433a802b1706 0x1274046412d8c42 0x2e0428c84f7061a) (w 0x13040438111025a 0x2ea2046c5930c42 0x2342b4830b158e 0x2e0428c84f7035a))) (q (q (w 0x2e0c096804b187e 0x21f404381110056 0x130431085930cea 0x13fc0d98b808057) (w 0x271c26085930c42 0x197c444402b8056 0x1b4c4d2408790de 0x2a02046ca9112de)) (q (w 0x275c35d41118cda 0x1682096c6610972 0x1f5a0dec2d901d2 0x33921b0c8250846) (w 0x108c41943958506 0x107c4b643c9883a 0x20ba2d0c3c9107e 0x208a2f9c93d0856)))) (q (q (q (w 0x9fc17648a98856 0x17cc4a549d78436 0xd344cc4a1d8b42 0x29b63d885aa948b) (w 0x81a3dfc7bf0d19 0x22c12240438086 0x32aa540c26f04d6 0x2f406f4ae98b2a)) (q (w 0x10c1054afd805a 0xe1c5dd88808087 0x162c1cc89fd03e6 0x21ac3fd88731ace) (w 0x2e02435ca9f093a 0xa345c04b878442 0x2eee0158884975b 0xf8464e4c3d90fe))) (q (q (w 0x30fe32a8d730ca2 0x1af454082ad04d5 0x6e40d9820a9893 0x325630c85e698d3) (w 0x34ba64ec51f1ae5 0x3c3ec4cab8c46 0xa344bb8d8f001a 0x34be3368d9e9a1f)) (q (w 0xc2426a843f0c9d 0x314a6a9c30309b2 0x1a142d74d8f8b2e 0x1df43d886bb096a) (w 0x367e36a8a850eba 0xd5c51d803903e5 0x11b434287510d76 0xbcc61b84b51282))))) (q (q (q (q (w 0x74c38787548d0b 0x197432f803906ae 0x1df452889cf03e6 0x157c2b086850f12) (w 0x1b546e785af099a 0x1c3c0b281d28d0b 0xd5c3a987550e8a 0x30dc25a803908f2)) (q (w 0x28440f9865d0cbe 0x1ec43dd8a51139e 0xbcc18786850f7a 0x126c6cf83870712) (w 0x31f201cc3970daa 0x59626682f1061e 0x8fa0e9c28f1719 0xd5e0428bdf059a))) (q (q (w 0x272c2bd8dc50f9d 0x197c56a80388d0b 0x1f2a3a2c3970afe 0x16144fd47518442) (w 0x1e262698afa8eab 0x2fb2262c4d30989 0xf8c6aa47bb87f6 0x15ce26b85729397)) (q (w 0x28e257dc4d5177d 0x165453d4a398956 0x2efe33a8d0094f7 0x17ca5f6c2811a2d) (w 0x186408843c98792 0x17ce2c78c608223 0x1b22630c6771955 0x17e45e84c7d8ce6)))) (q (q (q (w 0x32ae30c8cbe97a3 0x32f2633c67d18cd 0x19ec5bd4cbd8c56 0x2f062518bc096f7) (w 0x2caa54bc58f152d 0x15f429c4b2b8d9a 0x22e600788b88a73 0x115265fc65f1ac1)) (q (w 0x1b2c3c044558cda 0x2c9e3668b268f03 0x3322680c4a71add 0x165c6894cc9893e) (w 0x2f7630f8bdc9a27 0x36fa68bc58d1b05 0xb5c5894d558d7e 0x2c4e2508b6e85af))) (q (q (w 0x307a458c4a11161 0x12845f54b6f8946 0x307e24c8c3697d7 0xec261bc57d18e5) (w 0x129c64343b18c4a 0x31ce3058cba894f 0x34c2643c60f1995 0x15f41a04cbb8c46)) (q (w 0x332e0ac8d4c8683 0x37ba698c57d1ad1 0x2ad45e34d4d8cd2 0xbf617a82fc978f) (w 0x30725a6c66f1699 0x12843f94c1d8daa 0x9c631582708fe7 0x3722397c6cd0e5d))))))) (q (q (q (q (q (q (w 0xc540b24d619586 0x1a16368868482cb 0x2eba5aec6cb16b9 0x1b543f44baf8d9a) (w 0x2d863338b608fd3 0x31620d3c6d1034d 0x126c2484c598cea 0x28d62678a348923)) (q (w 0x3382674c4cd19d1 0x54c0b94ce1899e 0x274626689d082e7 0x306a6b4c5831bbd) (w 0x16040964c1b8af2 0x35be2528dd6825b 0x2c520dec66b0379 0x1adc2ce4b158b0a))) (q (q (w 0x12a625488ac8b3b 0x318a35bc6d11829 0xb6466848ad8cde 0xe62bf803885b3) (w 0x1ca3a2c6cd0e89 0x2e52038c071000a 0x19745b740738ce6 0x2e563678c1e96df)) (q (w 0x129a60ac6cd186d 0x127c64344a78c1e 0xd0624d8340983f 0x307261bc5851a99) (w 0x19645ae4c1d8b06 0x1fa624d87e896bb 0x31625b0c4a116c1 0x160c2484c598b26)))) (q (q (q (w 0x318e10f8cd28923 0x4b260dc65b1835 0x1b3458a412d8c1a 0x1676356859c962b) (w 0xe223a2c4990e89 0x126418a839900be 0x321e16786008933 0x33464b7813f10c9)) (q (w 0x812637c90118dd 0x12e42734cd383c6 0x13545bf8bf49a9b 0xe644274d838b7e) (w 0x37441034d9f8ff2 0x371613f8b7e9b7f 0x13a2569c2ff15a5 0x1e3c25e4dc9862a))) (q (q (w 0x375e26b8bd29ba3 0x37be2698ddf860e 0x6626fac27f17e9 0x16ea122c245000e) (w 0x26426fbc4d509ae 0x1ba6fcc939062a 0x2b4c2934dfb8086 0x2b4e3ca83888a4f)) (q (w 0x37f627b8c570a51 0xb6c3fd8da91045 0x36f443c4da997f2 0x36a66d482ec9bff) (w 0x38064c885031349 0x152c2a4804b03b9 0x381617186a09c07 0x2a02286c79f0a19))))) (q (q (q (q (w 0xa5454f479f835a 0x203c1cd89289c0f 0x34ce3148d329c13 0x36a4703821b1701) (w 0x140c4d042db85b6 0x3c69a4da9931a 0x86c567800d1a6b 0x34007878a9c0f)) (q (w 0x382e4b9821b159e 0x24006800f0fad 0xa0c707c9831c1b 0x35d427f4e11836a) (w 0x253c664893c9aeb 0x253270ac96b1c27 0x14d270bc9490bd6 0x37141764e19869a))) (q (q (w 0x164410f8df7111e 0x29fa70dc2db10de 0x371467d4e1d857e 0x164410f8df705da) (w 0x187c5db4cfb9c36 0x2e1c1708bf4976f 0xad46ce82b89c37 0x2c3a6cec00b0112)) (q (w 0x2fc51e4b0f8442 0x33ec1108e1a9c3f 0x37d41708b809c37 0x33ec45f82ed04fe) (w 0x19e415b4cfb9c36 0x388611c8d6c9c37 0x130a711c7a50a69 0x1722712cd6d0312)))) (q (q (q (w 0x12ac65445c9876a 0x6b463b4e278c56 0x131c6e243b18762 0x17ac4c34e2989a6) (w 0x2902715c98312fe 0x3c3eb8a2d0bd6 0x38ae7158009001a 0x24006800f02c1)) (q (w 0x3c0ad4e2d89a6 0xf6e1ed85fe9c5f 0x17fe4cf85eb1335 0x38c643b82df11c1) (w 0xb9a719c5eb11e1 0x38de1468e358436 0x177a71cc5030c7d 0x283271dc623078a))) (q (q (w 0x223c6034a0d8b2e 0x38fe31285e29c7b 0x2caa3bbc35f0eed 0x21ba36ccb270db2) (w 0x208c5fc82db171a 0x81a5fccdab1086 0x2e344214e4195ce 0x326c2a84dab9b56)) (q (w 0x37fc5fc4c9b8a9e 0x37fe11c8e1a97f3 0x8e463b802504d9 0x390e33986a09c37) (w 0x152a722c28305d1 0xcd45974e478cfa 0x3322597c40d0826 0xc8c27e4e498846)))))) (q (q (q (q (q (w 0x210a725c4c3098e 0x7c1374daf9b5e 0x6341064e4d8042 0x393e0dc8db6831b) (w 0x154a572cae509cd 0x16540224e518b2a 0xb346d64e538f56 0x395610b87fa9b5b)) (q (w 0x35ca72bc39b10e5 0x30451e45278a4e 0x39660d682ec947b 0x396e13781891171) (w 0x35d272ec62904da 0x1f743c04e5f8312 0x1a3a730c6cb0cb2 0x1f6c5fbc44b17ee))) (q (q (w 0x19744f489cf0ec2 0x2bc63ed8af09cc7 0x147c732ccdd0729 0x39a63028e609ccf) (w 0x3012735c21b1a25 0xc544394e6d8212 0x39c625586c89cdf 0xc546214e738c46)) (q (w 0x19744e78bfe9887 0x1dcc66d865497ff 0x39d6146861b0a32 0x28d467484210c79) (w 0xa343b94e778d96 0x976117825c9cf3 0x1efe32c87bf0b95 0x38b273cce791c59)))) (q (q (q (w 0x12ac1924e7b850e 0x30c43af838a864b 0x11c0258b289cfb 0x3a0633a87089cff) (w 0x20d4006800f1049 0x1a8a412c8350012 0x243ec4e838ce2 0x3a164bb800f001a)) (q (w 0x3a1e007800902b9 0x9fc744ce2d1ad9 0x12ac4934e8b8506 0x3400488989d1b) (w 0x2372747c92d001e 0x7d2748c92f02f2 0x16144c44e939376 0x3944294e958b12))) (q (q (w 0x2bd63378af49d2f 0x320274cc673056d 0x1f040f84e9b8a22 0x29443aa47c18b96) (w 0x13ac1c185349d3b 0x28ec3cb8b0503ee 0x5e40e582a10e6a 0x1e2c7428e8f0972)) (q (w 0x16442c7858d17ea 0x184433282db0aee 0x140465b4e9f845e 0x1e5c3e184e70b96) (w 0x1cd439984b902f2 0x72c74d82a10f16 0x199416d81eb0b0a 0x32de117861104aa))))) (q (q (q (q (w 0x3a1465b8cf517e9 0x31bc15f8e9f15ea 0x444520815d059e 0x240ad8e2d1172) (w 0x18bc6a2800f001a 0x9ac3e54cb785d2 0x3c004815b196e 0x18bc6a2800d1172)) (q (w 0x33d63618cf4996f 0x13ac13083ef0b9d 0x1ccc3cb8a1b0f86 0x72c0bc82a10e6a) (w 0x160425c8cf517ea 0x5743c58af51d0a 0xb6c71682bf02b6 0x8bc33286c30c06))) (q (q (w 0x30a274fc2cf18de 0xc0c18384d509ae 0x32dc36180091853 0x3a7c614800c9d43) (w 0x186c30c86c31482 0x187c3e5861d1136 0x30a675082e9196e 0x2164409814b12c5)) (q (w 0xba41698c29001e 0x18642fa86509853 0x72c2c28b06996f 0x2552583c2db0cd2) (w 0xd344a74ea18972 0x19a41524ea39252 0xb6c16e88d89d4b 0x3a5e0798e969d4f)))) (q (q (q (w 0x21a2614cde91851 0x36546378c3702f2 0x33d425c8e991802 0x1e2c0ae8e9f014e) (w 0x2094520889b02b6 0x3c0048e850f96 0x15542b3800d1172 0xa3c141827309ae)) (q (w 0x18643018c29051a 0x16ea434c61b0c3a 0x191c32288691c0a 0x191661486bd0d86) (w 0x5e461b8b0d04b5 0x31bc6c1822f0c8f 0x155413982cf05ae 0x16dc14187cb0c22))) (q (q (w 0x1e2c25c85b50b66 0x3c00487af0a22 0x135c45c8111001a 0xa342b38e851c5a) (w 0x16dc17545b39852 0x35c22d9c5b30b6b 0x5740ad8bf518c6 0x135c007800d0012)) (q (w 0x191a434cc29051a 0x8bc16e86110972 0x2c362c78c808c8f 0x31bc600c2cf1d31) (w 0x7ac586878b0c8e 0x1ebc0ae85b310d2 0x3c0048e850222 0x1f2c716800d1172)))))))) (q (q (q (q (q (q (q (w 0x9cc26b85550ace 0x1914614828d0506 0xdac1ea8c0a8b67 0x172c19781a90a1e) (w 0x139c27585350b9e 0x12e40e5864703e2 0x1e5c51d85890cc2 0x1c8c5708727160a)) (q (w 0x18540bc822f04b6 0x163457a464785ba 0x21a63238d0f0e4f 0x4445208c0118de) (w 0x5743a5873f0f16 0x9cc317859b02be 0xa3471682830f96 0x21a4520473f9852))) (q (q (w 0xa5411f81dd0222 0x1f2c139862f0b36 0x30a41468e2d0506 0xb3c72141dd83d6) (w 0x25cc0ee89010e97 0x2426c84c9122e 0x16cc614828d0e7e 0x19bc7028d1683bb)) (q (w 0x44452086471a1e 0x25cc3a58c6f047e 0x136426484d5122e 0x18bc2cd81dd001a) (w 0xa0c3e585b304e6 0x776614828d1c5a 0x191c2468e3b12fd 0x345c35f8e850d3e)))) (q (q (q (w 0x166c16982e30b76 0xa0c3e582730c5e 0x245c26483071c5a 0x193c184843f12e6) (w 0xa3c18184d50c8a 0x3c26c874b18de 0x30a414685b303ba 0x19bc3238e848d3f)) (q (w 0x1a7c69786a112fe 0x245c4b9874b18de 0x77400784d90992 0x16cc139862f0b36) (w 0x30a4141828d0f96 0x7742888b0c83bb 0x38b4322828303d6 0x2dfa0eecc29051a))) (q (q (w 0x16ce2c884c99bee 0x774322cbf5043e 0x24120eecc29051a 0x263234fc6650cc2) (w 0x28c417473f8c2a 0x52c3ea482f8166 0x28bc0288011025e 0x3c004830507ce)) (q (w 0x1a9c26c85fd001a 0x19b435f81dd0ee2 0x3c0048a2e80a3 0x52c00845fd801a) (w 0x3400780090faa 0x2f8a2fec5fd0d4f 0x12e45178c370da6 0xb6c30284f70f16))))) (q (q (q (q (w 0x31bc520815b0b0a 0x3400780091d0a 0x87c24e88011c1a 0x155426b84bf036a) (w 0x245e16d8d4a90d3 0x2bd607480f31085 0x237a605c5831b11 0x20be4178827014a)) (q (w 0x30a60bc80a3106d 0x318e4758d8b11b9 0x774028886905d5 0x19bc35f86bd0cae) (w 0x16ea028c66d0ce6 0x1afc17188698d2a 0x5040a1880e99eb 0x352e4128b871a1f))) (q (q (w 0x352a6c1c00d0021 0x1a4c2dd87710502 0x352e35f8cf500a2 0x3400780090f15) (w 0x7c40bc8d8992e6 0x228c36986bb1476 0xb5c2c281cb093a 0x3a146378bf51c1e)) (q (w 0x19cc33786570f96 0x5e448b42d793f2 0x352c64082d697eb 0x1dc42dd820f043e) (w 0x77467a80510d26 0x19bc25f86bf0d7a 0x21a417340518cda 0x139a16bc0510d7e)))) (q (q (q (w 0x2cb42e589170c72 0x1c4c38a8ae11436 0x8bc25c817903e2 0x23844ae89550396) (w 0x27e44ab895b11f6 0x2902349ce951d4e 0x28641c34869801e 0xd1c2994a1983e6)) (q (w 0x8844514cf58aaa 0x1c126c5c2d71a97 0x36560bc8d499a92 0x38164788179131d) (w 0x1b4c02d8e9d0e09 0x257443b85850c0a 0x255c4ad88fb101a 0x16c5c34e0d893a))) (q (q (w 0x1c14528820f0eaa 0x5144404e9999f6 0x3a6624e8e991d3b 0x894117826b1005) (w 0x3cc0f882a702de 0x3a6440b87fb0396 0x2e243828a2714a2 0x3a6667d849d041e)) (q (w 0x3a7e2c585851261 0x3a6636986051d32 0x3aa640d81451109 0x3aae40e8145110d) (w 0x21ba74ccea91d32 0x3a64754c805028a 0x362c4008cfb1c1a 0x14416b820f043e)))))) (q (q (q (q (q (w 0x19bc33986710cda 0x1460ee86570d7a 0x118216bc58f09ed 0x12ac1e28b59165e) (w 0xccc19d8a38965f 0xb6c36683dc8677 0xc54036838a87bb 0x2cc12f4b598b12)) (q (w 0x2e963128ba49b17 0x10323c3c2db0f0d 0x6b44514e0d9a4a 0x3ab611682609d33) (w 0x59a1bec37d0ae9 0x3abe26881a3049e 0x3852653c519194d 0x2cc49e4e158eda))) (q (q (w 0x350a758c4ab10f2 0xb845fc4d43876a 0x184430b89489d67 0x136426a864e9d6b) (w 0xc541a689889d6f 0x262275cc389070e 0x7d43aa88eb02f2 0x3af62ab8c369d77)) (q (w 0xe2271fc2391c7d 0x2b5275fc3150b0e 0x1132760c6cd0736 0x18fa667c66b199e) (w 0x1d1a4edc65913b6 0xe746384ec388ee 0x11e423b8748873b 0x33062f48cc098e3)))) (q (q (q (w 0x5b223cc4791d85 0x540bf4ec38f1a 0x37f2762c1f103e6 0x12d2763c4f718d2) (w 0x9dc3724d119a22 0x18e43464ec984f2 0xafc1724ecb8b5a 0x3b3e58285309d9b)) (q (w 0x196c56ac57915a9 0x202c0a288749da3 0x3b243a44ed3927a 0x3b5e0d68b0c9dab) (w 0xf7276cc0ef0dad 0x197c2bc85571d9e 0x335e66b87049db7 0x3b762f38b830795))) (q (q (w 0xbaa0cdc1ad0335 0x2a245fb4edf843e 0x28a409c4bf794b6 0x3b8616d82a51453) (w 0x1b5a771c6e907b9 0xcf452a4ee5815e 0x860108d0a9dcf 0x822774c46f19c5)) (q (w 0x345c6bc4eeb80a6 0x2c1a68bc1bb0b22 0xcbc2874eed869a 0xc2a777c4e709d6) (w 0x2b1e2de8ac706f2 0x2a4057827915ad 0x9e40b8825a95af 0x7dc09b82609de3))))) (q (q (q (q (w 0x3b660758ed89de7 0x1b7a514ca29054d 0xb0c0bb81711db2 0x2e441508cbf1de6) (w 0x1c14376872b14a2 0x3b9277ac2db0cbe 0x28ec0fb4ee58152 0xa94770873504b2)) (q (w 0x5c45a2425985b6 0x3b860e181c902ee 0x231a77bc4290969 0x231e16d85850396) (w 0x231a77cc21519c1 0x130422a4efb844a 0x12ec2f685ca9dfb 0x7d22f6c78d02ce))) (q (q (w 0x1843704eff841e 0x24c11f4f0180ce 0x159c2c685bc9e07 0x3c1e41788749e0b) (w 0x35f2563c3df158d 0x13ea6bec5e50122 0x2fda784cd93097e 0x2fde32f846d01e6)) (q (w 0x197c16d80f3147e 0x3c2e1a68bc0947f 0x3492786c1cb0541 0x34cc13580431b82) (w 0x12e476d4d33831e 0x3c462c48c749e1f 0x370a68bc21d1a2d 0x12e42e74dc38086)))) (q (q (q (w 0x10c0f18d709e27 0x3c5e30289489e2b 0x29d465b833f17dd 0x18a40dd8baa97df) (w 0x15963d685649757 0x2c22384c66d0e11 0x1eb62c5866b069a 0x16b2584c1811501)) (q (w 0x30fc2dd44dd89ba 0x27cc55c8988987f 0x196c32e895693e7 0x3c6e32c895a9e33) (w 0x3c76304860f1341 0x3f2632c1d518c9 0x265a07ec6dd0de2 0x237278fc315025a))) (q (q (w 0xfda790c8030732 0x23ba791c2f105ea 0x3c6a792c6170c1e 0x19644ca4f1b8cba) (w 0xc5456e4f278cb6 0x30fe28f8c3e9e53 0x3cae553802b1545 0x24ca796c58b1251)) (q (w 0x23b2797c5830af2 0x30fa798c8e90a22 0xe5c40c4c3f8442 0x268a58dcb1b1012) (w 0x3cce78d895f0cc6 0x24ba79ac3b516dd 0x259a79bc58b0b12 0x14644514f398cb6))))))) (q (q (q (q (q (q (w 0x30fe3628c3e9e77 0x13f253cc6c114f1 0x1b344b44f3d8a32 0x185c30988e89e7f) (w 0xf7c19f843e9e83 0x2ffa7a1c6530ca2 0x15fc4994bff88da 0x29c4114f458b16)) (q (w 0x2f6a7a3c3e9105e 0x347434bdb8d8a 0x136426b8e429d0f 0x3d263628eb69c87) (w 0x4327a5cb551c59 0x2652086c00f001a 0x373a7a6c6630cce 0x5e452749e193c2))) (q (q (w 0x6b46404a4f8b12 0x293e30a8a4e9e9f 0x4b27a8c09308c9 0x7827a9c179062a) (w 0x3d5636082b714f2 0x152a434c97f10d1 0x1b1c3608e2d1d0e 0x3d6620a8b549eaf)) (q (w 0x12e0258543188d 0x1b1c360835f0a9d 0x311e0ad826a8a87 0x290a7adc009001a) (w 0x1b041838309091a 0x3d7e33089769ebb 0x3c7e4d08f1f131d 0x3d8640f846d1019)))) (q (q (q (w 0x22225efc3e717bd 0x43415e4df19be2 0x246a086c6c11d0e 0x3d8e17a891316c2) (w 0x3afa749ce9309d1 0x1e1a6adc1791ab6 0x197c4af4f65844a 0x3da60c48a809ecf)) (q (w 0x3dae26884cd0c79 0x3db6424860b10c5 0x23827b7c5110ca9 0x1d0a7b8c93b0166) (w 0x7040fb4f7381da 0x1b0474382b69eeb 0x256a7bbce431172 0x3de67a689570cc2))) (q (q (w 0x2d72086c8b90219 0x3c6c14f7b883a 0x105406f4d838012 0x267c32f89069efb) (w 0x3474d878a9eff 0x1b14004800f1c5a 0x147c32a4f818d8e 0x3e1611787ae9f07)) (q (w 0x339453a81b31501 0x22e47ad4ce58d8a 0x57c6234f5b8d8a 0x3d9e3358f66988f) (w 0x5727c3c8d5132d 0x1b0415b8a7917b6 0x3e2e01280de9f13 0x397a392c72504c1))))) (q (q (q (q (w 0x397e36386c50982 0x14d41c584b71af5 0x24a436386c51d46 0x6ec0d784f69af7) (w 0x330a7c6c6c70d8a 0x3e3e36386c507fa 0x3e46308822f0f0d 0x32c256ac39715a9)) (q (w 0x1bc407c4c8b9916 0x198444240f98dba 0x1b1c3608d049f27 0x3e563608c989a0b) (w 0x3c5e78e8f171295 0x3c762ab8397175d 0x30f630a86111879 0x3bda6cac1c11b29))) (q (q (w 0xeec2254ef78726 0xa447c143bb889a 0x1d9c6214f838d8a 0x5e46e44c43950a) (w 0x267c32d89929b93 0x257c33389989f2f 0xc542754f199e32 0x3ca630b8f289f33)) (q (w 0x3e6e49885571265 0x3d044a1861511bd 0x2400787d49f3b 0x183c4c647d5801a) (w 0x21fa55ecabd1286 0x38627cfc8870c0e 0x3c3e64fa18396 0x173a7d1c00d0012)))) (q (q (q (w 0x35827d2c22f076a 0x1b047014d619baa 0x3c0c2f04dd58d8e 0x3e9e36286c10bbe) (w 0xef444384250c79 0x12e426f87651a5e 0x1fc43f86e3155e 0x30ac5b0844d18ae)) (q (w 0x1a9425b85e908d2 0x155429a816f0d42 0xd346a4806500d6 0x22040e589fd0f5a) (w 0xa5436386c50d82 0x1d8443e887110ce 0x1f3c3828a5113d2 0x19ac35d8b05139e))) (q (q (w 0x1b1437b43bd8b16 0x1bde07b86e089bf 0x144436386c51915 0x1b042fd86a09917) (w 0x1bde07a86f68bf7 0x12d41a3846908c9 0x3b243a04fa9870e 0x10dc6584fab844a)) (q (w 0x30342874c8b9916 0xd441c9817b034a 0x3afc253812d09ca 0x1d7425c831516b2) (w 0x1fbc3b486bb0f2e 0x696330860d0b12 0xe4c0bd83af0e85 0x4b41f883510696)))))) (q (q (q (q (q (w 0x10745ac8ebf094e 0x1da435d875d062a 0x181c33085890fde 0xe4e0e58bbc82f7) (w 0x2e5460e834b02c9 0x28443d883410712 0x8543d387a10ebe 0x129e1cb8b151d7a)) (q (w 0x2f02287c46f1625 0x2d662c281cb1c46 0x199c0788353089d 0xa163628284977b) (w 0x3a92515ca2b0d15 0x3a143ea81cb01d2 0xfa42564c0d98de 0x3e141c94e238886))) (q (q (w 0x34742800f1702 0x3e163e58c6f0012 0x289c56182ed0372 0x3b4c5028e9f1712) (w 0x3a1a7d6c6c51c46 0x37647ca8faf8372 0x3b4c5028fad059e 0x388e3628ac31c46)) (q (w 0x3400786110f5d 0x23a23d7c7cb0012 0x23ba7d6c6110c1a 0x388a39fcfad0e7e) (w 0x24da711c73f1e9a 0xe4a78fce051e3e 0x3a145c08fb1845e 0x2b8a7d9cc6f0f96)))) (q (q (q (w 0x24d44ca806d02f2 0x242444288ef131a 0x293c4814fb59d3e 0x2c6c6b38c631d76) (w 0x3ecc74f820f0442 0x2e245138fb505da 0x1aec3ae870514a2 0x318e39f8e9f1e9a)) (q (w 0x318c7d9c2cf05d1 0x23f416785fa98c7 0x14d429781cb0aaa 0x25ac4b28ea30972) (w 0x2c2c7118c6312ce 0x3a7c2218f4d1712 0x3aea2fdc73f1002 0x31bc7478c6380da))) (q (q (w 0xbb4711c20f1702 0x4fc4254f4d9d3e 0x1a6475d886b1f6f 0x83c0dc86511ace) (w 0x1b0417482ed05a6 0x1c1452886c70d8a 0x200474f86bb0eba 0x21cc75f887e9f73)) (q (w 0x29447dc8f4c9f77 0x1cfc4008e9f0e0a 0x3ef60bc8d4c9f73 0x3a127dccfb31f71) (w 0x26527dfcc6f0cd2 0x1a7e34f89090cd2 0x3ee67dc8fc19f66 0x240c47a88ff02f5))))) (q (q (q (q (w 0x3c7c0a988f7120a 0x3b4c0fa8ebb1f76 0x8842558d671636 0xbb41078f4d0d26) (w 0x29447da86bb0eba 0x3ecc39f8e9f0e0a 0x17ec4008fb91f82 0x3c7e255893c8d27)) (q (w 0x25ac4b2894f1ea6 0x1a4c494896711c6 0xe4a2fdc8010bf6 0x1ea444186938dda) (w 0x24cc354834d0a6a 0x23b411781cb0972 0x1b43924fb98daa 0x220c7e0c0b31f77))) (q (q (w 0x3ee44ac84ab1da6 0x24cc48381cb045e 0x3ecc36a88ed02f2 0x7744cd898b1326) (w 0x3ee636a873f1d3e 0x14d43d48693110d 0x1b4c49b86a9069a 0x3f0e54c822f0972)) (q (w 0x12ac7698fc1110d 0x23541178fc312ba 0x1b4c49b8a991216 0x38144cb89a11f66) (w 0x3a7c3698fb91566 0x3ee62fd873f1002 0x253c7588fbb10f1 0x3ece7d988fc9f77)))) (q (q (q (w 0x14d43d4869310f1 0x72c25c8929069a 0x8bc7dd88e3045e 0x238c0bc89290396) (w 0x259c4b589651f66 0x3a7c2fd86a91f72 0x26222fdc73f1002 0x3ece48288eb17ea)) (q (w 0x141c1a68ad90a69 0x23dc47f890b0032 0x139c17882310452 0x4b412d891704be) (w 0x1fbc5968a1b02f2 0x6625c8b891616 0x6446c8fa111b9 0x665c48b0b0972))) (q (q (w 0x240c43f8fb111d1 0x286c7da8fb30032 0x29445c48a270fde 0x1cfc74f869f0e0a) (w 0x8a62558ed28033 0x23ec4378fa18166 0x3ee60bc891704be 0x1b4255817b1da5)) (q (w 0x223446d88dd11e2 0x3ee443688e111ca 0x3ee60598ed282f7 0x23a44aa8fa104b9) (w 0x3ecc0bd890310fe 0x286c52880191f6a 0x3a7c34f87ef0e0a 0xb3c7bb40198e7e)))))))))) (q (q (q (q (q (q (w 0x23f450d8bf482f7 0x1fbc471896b12ca 0x1a7c39f8e9f0032 0x2684323890a8033) (w 0x2fd64908981132e 0x2acc5fa86d31145 0x5ec00c8a99152a 0x17ec139828f0516)) (q (w 0x1b4498417b9002 0x139c52784b9155e 0x28141768501041e 0x2cb43628443095a) (w 0x1cfc74f869f0fde 0x3ee413045fb82f2 0x22044ab822f0956 0x8bc47b4a95920a))) (q (q (w 0x3b4c2f48f290b96 0x139c2808a050ca2 0x5e42fd8a950972 0x1f0c5968a1b0d8a) (w 0x1cfc74f869f0fde 0x12ac0d28ed28bf7 0xd3443688e100da 0x72c25c8ebd0a6a)) (q (w 0x236c46e88eb11e6 0x2c2c2fd88d9111a 0x1cfc74f869f1712 0x1c145288fb50c5e) (w 0x69639f8e9f0d3e 0x17ee1178c19118d 0x240c4748989131a 0x2ffa446c69f0e7e)))) (q (q (q (w 0x26642f58a951832 0x1a7c3f78a1b132e 0x14d422385ce955f 0x1f0c0e5822f1722) (w 0x111e5c48b0b0fde 0xeec29a807d0b95 0xd3413b863908da 0x2244485890d0632)) (q (w 0x2a243e1844711ee 0xcbc1788b891616 0x139c0d584cd025a 0x5e43f78b2d0972) (w 0x172c09b8ade80fb 0x8bc0fb8b9104c2 0x1fbc3e18a1b0396 0x8a209bc70514a2))) (q (q (w 0x4dc47b88fb1ea6 0x5e455784b900fa 0x7da03ec69f1d3e 0x8cc436817300da) (w 0x172c2ae8351048e 0x12e42f585310a6a 0x23ac47888f30396 0x236447288db11ba)) (q (w 0x2c2c3f787c300fa 0x1a7c3828a511712 0x69400c8fb51d3e 0x1a7c3828a51111a) (w 0x220203ec73f1d3e 0x325a09bc85d027e 0x4da0d2c6c519ba 0x1fbc59681791a9a))))) (q (q (q (q (w 0x2fac47042299d3e 0xc5446f84ab10da 0x23cc42484b909ca 0x2cb411488dd11d6) (w 0x3a7c5c48a890fde 0x216c09f887e8453 0x8a639f822906a3 0x19641ddc6611331)) (q (w 0x256a114c2290c73 0x2524255888517d6 0x2e245968a891b92 0x268c430865b0fde) (w 0x23bc4c68935132a 0x74c0d285010452 0x223639f88011d3e 0x36b42ad850f10c9))) (q (q (w 0x73437182bb0e92 0xecc07181550382 0x113429a852f00fe 0x2a2418c834d16c2) (w 0xbc425c8b891616 0x4fc42741cd9afe 0x7342adc8730767 0x4b45c681cd8d82)) (q (w 0x2b3452748e582f2 0x140c0368aed128e 0x21d44288e17129a 0x214628086c71296) (w 0xb1c0fb823115b1 0x17ac347806d0b96 0x214c6cc88770a0e 0x2144255895d12be)))) (q (q (q (w 0x1f6c2668f530632 0x29443f787c3139e 0x4b417884b90e0a 0x23942ad82c782f2) (w 0x2e340bc812d065e 0xafc7aa4851899a 0x11ec2e5868f044a 0x23c447988490bd6)) (q (w 0x8a444684b910a2 0x1fbc3e189cf0fb6 0x2e3409b873f1d3e 0x8a6400817b00fa) (w 0x17ac23d8c190d1d 0x8a44c7899110b6 0x1cfc74f89cf0fb6 0x5ec03e8b8d111a))) (q (q (w 0x8a60bd86391002 0x2e344308beb1109 0x214632d8b891512 0x221420e83151149) (w 0x21444ad84ab1292 0x24d44ca89a30cb6 0x8a447789a1131a 0x200474f807d111a)) (q (w 0x3d5203ec17b0e7e 0xcbc0e64229859a 0x5e427384cd025a 0x4b625c87ef165a) (w 0x3a3449280b310e5 0x894114812d058e 0x5e412d825f09ce 0x3a7c3f78b2d1436)))))) (q (q (w 0x6474284b90e7e 0x1f4139828f0516 0x1f45f6880102f6 0xe3458c898a825b) (w 0x11b46b483410fbe 0x21fc4aa806d069a 0x107428089430956 0x26442f58b5d0c7e)) (q (w 0x3a14096898f125e 0x273c35d87cf0eba 0x5ec39f8e9f0d8e 0x1f4139828f0516) (w 0x4b60bd86391002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,15302197383),(6,15302197387),(7,15302197395),(8,80273610948624),(12,2765621836833561121078170066145293284787290159),(16,1049465169229701263),(21,133606435250206),(25,1080966175620202523),(28,1393957206962846245367628086171025980195725326),(33,1071953480082833547),(34,9224444022773874024587),(37,15906463915),(40,139105067213032),(44,100949106390483070995275783),(56,1425551),(57,139100771664026),(62,2698708711537471710302516300080466656859242558),(65,7969948304129068834952),(67,138550948356126),(70,16913465473),(100,138548666663009),(124,1338782645162543749576811622776838),(126,1825580289944514897476308764278790),(128,8966117539901095518355),(134,8412719720187777319068),(135,119859250954395),(136,1139547611231699122),(150,2698708711537471705348337516423868065602322494),(155,128653330301025),(163,10469228569),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(178,297137346941367964621597106216),(179,14905419600110310195234),(180,92918531571846),(182,194621209362531),(185,2089335797133173826439968242941962),(189,42041744289247508033078911020934348862),(191,10847144912192706764806),(195,1107986124989735047),(198,8781474434036232470663),(202,819750800968704134),(203,1035927981531660455),(204,1035923583082487942),(205,1035927981732978822),(206,1035927981531652230),(210,76171514204269013502460057),(211,7627097171416302116710106792591401),(222,21270041529267106657726320818088435741),(231,10994520702001000833034),(232,10994736874783114616842),(233,136901748301977),(238,16980582641),(239,128655344124075),(240,128654538793098),(241,128655344099466),(276,8634080632029257777309),(282,282280554095039643588122443794),(287,102266796662930),(288,133053390700723),(289,133053122240658),(290,73148498426726920123383975),(297,127243722429311588778786836),(300,1360507449795814015458262289830374844592766990),(302,767558491911644794567556259862),(312,69521167552049472674644102),(322,8523400165387373060246),(329,136352059801752),(363,9076883579334148505766),(364,589409937000352294884238471516655865684010),(365,516155),(375,12617851047),(380,12027736546106740891654),(381,619044377583702044082964185300),(382,282280555275775397087943393298),(397,12027664488512367419398),(398,12027736546106405347334),(402,1004423126850265222),(413,1094495120404390089),(414,1085498367919333552),(416,12322934001327489499150),(424,126454307012705),(426,12175256455500821782538),(427,954867037066649749),(432,74959009283906837427200087),(438,100949364644907249755070534),(446,138554573168781),(457,6368978705258333407274873697722399),(458,136904768684215),(462,911162559152462536124746440781),(467,1966289),(468,14295900360),(470,2028466291749516060052333485178886),(472,73450729886136926427553966),(473,85768417165343),(477,1135035757280321651),(478,852704586564744336852980327688819996782742874663786924577118650490910),(479,12470512453668838203410),(484,117657945710681),(486,73148535482366097423524041),(493,138554908754131),(494,128150749096656005726191675),(525,119989577382464785461379138),(540,1121521666105114777),(542,136354006221005),(547,11693373604736720784093480453172498960538592010287),(554,9335174031210683580598),(572,122408351372412926619615298),(575,1026942225773822109),(583,138553297944732),(584,309519165923820841466545766479),(588,826977195503139602116999766033),(590,95),(595,93547067311599614275760137303967704616500168101322766),(596,1427413770109361527243751217473391537794039839),(605,194620672491619),(606,194621209395299),(607,16242262243),(609,15705358563),(610,16577749207),(611,16040878255),(612,1085498363892588712),(622,7464243682763584366514178506907696),(623,9187577549626411516057),(646,2434149150677748454006948261855266),(647,104576031436796394391986205),(651,9187573052624927908041),(658,1080992019110232232),(659,5111781311226268844893320796045480),(660,1117024664621220008),(668,13577312604388730871887),(673,8707921671313585160331),(678,8781713157805858963626),(685,10469777486),(689,2515288693821595292415957181939761),(690,2515296122368525333366585419956258),(695,138554573168874),(696,131957302051020),(697,138554371817693),(698,138554573168844),(718,20771662187727206311753767545383616574),(719,1026942225639629000),(720,136349643120727),(729,132502963740840),(730,132507057856700),(740,916112505662633731795905634391),(758,36907042146544928874387534636901618156846339915810),(761,132506990731433),(765,30574840353575369631146320064984571951),(766,15302197404),(767,9298249016208954138736),(768,138555110105300),(802,16174612526),(803,163354646046384696539016463816118745096239),(805,5071218968503064172673080587862166),(834,302093943871829718097587798078),(841,8782585448092882187724596600758303),(847,133056611958907),(851,125355601133665),(859,1020099166731137257682879840336),(861,128150859795137595272052798),(875,14351864145614343323654),(876,37783101309053563100954672),(877,14499438098204019736582),(878,14647012050793696149510),(879,14315123789751604543522),(880,14942159955973048975366),(881,15089733908562725388294),(882,15089887040847405711394),(883,101251891319779729364008998),(884,3481969),(885,3514655),(886,3547451),(887,21270183513565901537836806884918157372),(889,104877783118695159373676558),(891,122407096840672632358789126),(892,3547423),(895,14499591230488700059682),(896,14647165183078376472610),(897,14794739135668052885538),(898,130568711434366853621465150),(899,3187043),(900,1139544312361238711),(902,10884029409635961733186),(903,3350827),(904,3383599),(907,91580853751795062737190974),(909,21269940117222110271070761202089246734),(911,14020088512500382261301),(912,3187015),(914,19608344156405100255370743221156233230),(915,1139543212648317098),(916,76171551088753261007356074),(917,3547447),(919,309519165923766777377276010522),(920,91580632120618311320223786),(924,13872496542762679066649),(926,3350845),(927,133056343490679),(928,21270122678717397669908921531949793302),(929,2028448957264014187361744988487686),(930,1393957206962663681397971987320993827170672654),(931,14942313105852063088706),(932,15052993570294320398402),(933,139104597409979),(936,132503366410294),(938,91277847263391892245962766),(939,3023183),(942,3481935),(943,3514703),(944,3514715),(947,3383639),(948,3449175),(950,3514711),(952,1085498367919587497),(953,1121530463204991160),(955,8670969634171383144587),(957,80273610948638),(960,14020088512500852293692),(962,75566940623010503427842231),(963,2596450522304369832751454587600922),(964,16577749175),(965,1035908187906162790),(968,3383655),(970,2941263),(971,3481959),(975,74357866968202067710451881),(976,3383659),(977,2973999),(978,2974043),(981,1058448728514674830),(982,109411771653779054783848495),(983,1089996466364416119),(985,916113412504594915006008148018),(987,131957100232815),(988,1040456869993603239),(989,119861331779735),(991,2596457949944827000563971568140338),(992,1360506089663693382950563239635904559797583910),(993,3449203),(997,12215189558),(998,1080944184179867760),(1000,174244844984052921713000847470588403867679),(1001,309521583996834513706558095408),(1002,125355601133596),(1003,1116972981198831736),(1004,1053922586415644778),(1006,115154907234280331643961406),(1007,21270183535852147602715405446500024382),(1012,302093037066712479041694851134),(1013,3383667),(1014,124524082349806706056069180),(1015,126941933975522966097346622),(1016,136355885326525),(1017,316947410474810426097557692478),(1018,13577348635934796931113),(1023,139100771786905),(1024,1425454),(1042,11275534360),(1047,963870386016215063),(1059,8523422686684984516783),(1076,16241721458),(1077,55501394730762499934860152707670736926),(1093,783706608773414958),(1095,12550848575),(1097,837749804301860922),(1098,34155733486843123370377230),(1100,80273610948686),(1101,14362673238),(1103,981864992377716826),(1105,1376352),(1106,316949526353235657380768178207),(1108,684613670324084766),(1110,5132051340522759500811255714250940),(1112,100949254004974105169363023),(1114,2842959),(1116,15302287528),(1118,16912810108),(1119,12215238719),(1120,102266258841655),(1123,2596450522304259152287012330291247),(1127,1058442130840731787),(1128,128654538301536),(1129,139104060407995),(1130,9150422825756194070571),(1131,138550344384558),(1163,93696104969681552993083430),(1184,14315123807345938333762),(1235,95665095704625),(1236,12322934001327489499206),(1237,15435964527),(1238,13208400242012188368963),(1239,13208400242012188368931),(1240,125359158403281),(1241,108203325463028289376108614),(1242,131956831797359),(1243,747749031476021552104815714321),(1244,8892402621749313249456),(1245,2941231),(1246,1117019159009239136),(1247,1117019161626460249),(1248,1117024659184681049),(1249,3449209),(1250,837722313356206107),(1251,1094503917638443206),(1252,1026940026482163865),(1253,134706416558269),(1254,8486484160886587252763),(1255,124826313791197365041610814),(1256,2454431560583041301546289728946210),(1257,21270122686147456569133365357963624504),(1258,131947905556510),(1259,12282355881),(1260,9076622340864785834134),(1261,174245343505418383557977407447214991065144),(1262,5030646720749273539747878333382854),(1263,911162558709727164257830043665),(1264,174244844984060354189382573582620943581231),(1265,747749032988717620942231429162),(1266,3023151),(1267,8855419025868775497821),(1268,129359785614752224446758974),(1269,2482463),(1270,609135416291447883923727786119),(1271,128657491705979),(1272,126458199482487),(1273,131957100691567),(1274,136354878636151),(1275,136353804632183),(1276,136354878374007),(1277,747749033136291575730931097614),(1278,747772005198944158732723142670),(1279,1094477525801844870),(1280,75566497648920365718945963),(1281,1139543212648366288),(1282,9187586561773468582041),(1283,76473782584193713530618034),(1284,76473782548160517928403146),(1285,103914385932346),(1286,1126026915335561391),(1287,124524082331790107717861432),(1288,3514721),(1289,101252260308712096134840382),(1290,174244844984052924433157710568700051439630),(1291,16174743721),(1292,18278791686639621810442803507880083470),(1293,3449143),(1294,136353804386393),(1295,3383643),(1296,174244844558082705350558819595937806508063),(1297,1135026965348048954),(1298,2842939),(1299,3416379),(1300,20272633635745108690892954178194423822),(1301,104879037781068981967093852),(1302,1134987379708313724),(1303,80273610948704),(1304,138550948855964),(1305,9224444022773874532522),(1306,2535581007851665260734022372622370),(1307,9076834028190153687187),(1308,1094495120471548102),(1309,3481903),(1310,968375087236792467),(1311,38093887980256072224268090806827256556825392668703),(1312,133052182446194),(1313,139105000005852),(1314,9298212923638247186507),(1315,619035913036677177452705054866),(1316,86744781268204455561838614),(1317,136351656632398),(1318,117659958960158),(1319,2596450517770307569268298883653646),(1320,3547439),(1321,2810191),(1322,1139536064883155144),(1323,1117010367546597430),(1324,2596440612436530882431597146218518),(1325,3416445),(1326,136353804116064),(1327,131957099716638),(1328,117659623145518),(1329,851283146326614140),(1330,995415378108162204),(1331,102816753590396),(1332,139105000005820),(1333,1117010367815278650),(1334,124524082295756912920952912),(1335,136351656632350),(1336,16107036702),(1337,8228094636420488282251),(1338,1139547611231617208),(1339,1139548157229023386),(1340,1004406083547447435),(1341,1062978718233223343),(1342,136351656632416),(1343,132503769120943),(1344,9076888057641853968550),(1345,1139545961628680411),(1346,3383631),(1347,75566497644411818020651146),(1348,3416411),(1349,9298280537558256320614),(1350,128101762514974),(1351,1139547611231748312),(1352,16644055165),(1353,16644055070),(1354,421989019424278294460358522773961829703718),(1355,9076883578782177681577),(1356,136351656714294),(1357,121508719665298),(1358,995414277253963912),(1359,12483674175),(1360,104577802436819111333552210),(1361,15435948062),(1362,8929260079443331440723),(1363,15704383518),(1364,1135007723424800798),(1365,886401642488316187993707167782),(1366,1053905541636317214),(1368,8080597228530393317516),(1369,136354877939814),(1370,1126035163082170578),(1371,614091106047893552814687125672),(1372,131957099716711),(1373,1071957328373555342),(1374,133056343752823),(1375,1035930179346415643),(1376,16644964481),(1377,136905708314808),(1378,9076640358562769608851),(1379,72846562308902719162286256),(1380,138553096110173),(1381,9224425995178608017555),(1383,125356205269127),(1384,8486484158686758821927),(1385,108505151017491535271346190),(1386,174245343525700792254639506702717287907376),(1387,164713282278461703394822068178980731805706),(1389,113647623803040771750133816),(1390,886400735498758529246915125295),(1391,1135043453391888414),(1392,3416435),(1393,747749033136291575730863915022),(1394,20273120547290047749167355019070423078),(1395,1026919133210861714),(1396,1139545961427353775),(1397,16242229475),(1398,940873120095352198417775075357),(1399,9224444022773874122891),(1400,124528103753527223290593340),(1401,1085498367919358128),(1402,85768014356507),(1403,1139544862318485724),(1404,916112505662629218849355423799),(1405,1080992019110232231),(1406,7969961814928823361671),(1407,52779712503823),(1408,1139548157295632477),(1409,8191345281055680061587),(1410,3481963),(1411,32644945066126123295170586),(1412,74357866968202067710435497),(1413,3416427),(1414,609139345669368582630328877224),(1415,132503769112745),(1416,1139548159443050557),(1417,104576031414278396255133725),(1418,2535581007247054731934273276076046),(1419,8781695141208057757735),(1421,16106922065),(1422,113648066524898540779143224),(1423,1135040155125456974),(1424,1139548161054572731),(1425,61149619874772371525765829904198123600),(1426,7416487435123968778406),(1427,14020088508102268911676),(1428,1094495120404332698),(1429,13577366650333239574576),(1430,3449191),(1431,619044377546740998092642009238),(1432,614091106047893552814687387848),(1433,1026942225236975816),(1434,930969599633477189228986564633),(1435,616568497505117774933978185928),(1436,9187586552975295127721),(1437,128452869835063674763034666),(1438,8781713157805590528187),(1439,609136019315345003808002588806),(1440,7342534367140935344304050072412187),(1441,1507377),(1442,16616688732438838669006218255830958086),(1443,5132063720829920483788770644697288),(1444,1094477526070509718),(1445,8966117521756737847450),(1446,9335137998015148269772),(1447,119311374540934),(1448,9224480055968940138709),(1449,74357904041855093361516698),(1450,1121531563521802409),(1451,9076798001593970139286),(1452,2474718920435988054436622388027423),(1453,1094498968359362743),(1454,309521584070634995852476137528),(1455,21270122678717397670044048764036431898),(1456,316948317316753594907674402878),(1457,309520677191744295698673778750),(1458,2028466290842674116885172300431366),(1459,9076870067984033980582),(1460,75566497802060897743159500),(1461,13356005721448725102666),(1462,9187564047074940551344),(1463,12765709898993713274909),(1464,623997044324487282064988283088),(1465,1094505566234435767),(1466,85772107767832),(1467,1139544862452711644),(1468,12765709902292852490266),(1469,9335124487216131956941),(1470,1126002722589614234),(1471,1071982067452338344),(1472,1376286),(1473,9224480055968940073138),(1474,16980050077),(1475,16174686238),(1476,125733008155908336922640446),(1477,609136020532996765652469596294),(1478,12550865053),(1479,767558490878627124790486777887),(1480,21270122678717397669908923180881625114),(1481,74357424408491479600349384),(1482,12987070831177098764368),(1483,21270122686145037905733796470563684377),(1484,9076798002144061571207),(1485,466993),(1486,15637807273),(1487,130870573684138420438614038),(1488,74357424237336549335089320),(1489,108203325476542386793103430),(1490,1094475326711734438),(1491,9076748444953826705555),(1492,9187550532427432263849),(1493,8781690634856899731625),(1494,16711622686),(1495,2535603292889062664220725840937040),(1496,74357719601440902302318792),(1497,124524082223690521716129872),(1498,1121530463808970968),(1499,136901479940246),(1500,1139547611231781084),(1501,129208119345182),(1502,104576031423285595711201291),(1503,1094503917571219669),(1504,12765561280205473407007),(1505,1121531559427850406),(1506,60152638020808608935587475826384986186),(1507,623997346814250652546679603410),(1508,1108019115171078366),(1509,1126035162948002014),(1510,1139548160517701789),(1511,614091105974102072920221810888),(1512,1139544312226996437),(1513,75566645439072129009795276),(1514,1126002723126485146),(1515,128105722544297),(1516,1126033513680527582),(1517,1004403884255756423),(1518,136905573990583),(1519,134702188167317),(1520,76171219038350535755956428),(1521,109714741046014500357783614),(1522,9187573055923462799573),(1523,16617114724944771795730637837180223498),(1524,104879037767555983658958910),(1525,104576695564619044209549341),(1526,12416393270),(1527,76473745663680668939780273),(1528,262474119589653374185372729350),(1529,111528129788949442427977788),(1531,38093174350964701594737502667617621606129971191839),(1532,516126),(1533,9224371956933028634651),(1534,499761),(1535,21270183525948022604103072556266274876),(1536,139100771729578),(1537,12617908281),(1538,8781442908838840983698),(1539,12483739711),(1540,2028466291749552967052931537059858),(1541,100949253964441708053258310),(1542,52176945482962081665907736723648380975),(1543,626473226634530962869478703308),(1544,1126032413497737399),(1545,1908905),(1546,13577366650333038239821),(1547,131953744789672),(1548,1507389),(1549,309520677302469803284835729470),(1550,111225787599529900205940815),(1551,12618090910408166268998),(1552,1126003273485410331),(1553,12617965721),(1554,1540145),(1555,856691383371008017142481829967),(1556,69518842685763405895426071),(1557,1139536064882999453),(1558,76473782525637019884290205),(1559,8597155617034575487126),(1560,1059715363719143223721548537918),(1561,470991674082679006688308600376968918679623),(1562,1085494518957662409),(1563,13355929156955920621615),(1564,1085498367919333575),(1565,623996742166823858302160109778),(1566,129200602669086),(1567,623997044324505294813894475945),(1568,1139544311555875029),(1569,309054070069310940554108079243297221328014864508534818),(1570,499769),(1571,9076626847211648532614),(1572,9261355500028216926374),(1573,55501962291568291390370549320192196678),(1574,74357461301979627019452617),(1575,139100838912153),(1576,534854176828931903333271257224),(1577,1126033513479200990),(1578,133606435250398),(1579,9076870067985174831270),(1580,8966180598543021744346),(1581,8523395679932774531207),(1582,75566792792319196128297106),(1583,626472017708697830293858042057),(1584,1094498968963571890),(1585,411099983824775224915597942283584401694751),(1586,9224218816400803995787),(1587,1058449279075721355),(1588,1071984816164249742),(1589,136128068501605072126751667825461470355474),(1590,16711606448),(1591,12483625018),(1592,123315045737123898500644930),(1593,108203325463027739284398121),(1594,1022577162319198364743632404539),(1595,1094477526137757862),(1596,623997346519066714172261376202),(1597,6936818044912077586578),(1598,1139545961628680379),(1599,136901815623856),(1600,609138438975003871658447847592),(1601,1121531563520761913),(1602,1126036811812757726),(1603,1117027411990913211),(1604,1121521666105204940),(1605,75264524642109967832563865),(1606,16711549081),(1607,1108018015256690907),(1608,1121525515335483611),(1609,16711647385),(1610,9224493566767822160050),(1611,1121531562716496025),(1612,9224462011331243327658),(1613,9224462037722743783594),(1614,76171514199768713148104873),(1615,21270122678719211833617790445988495422),(1616,9076870067983294996579),(1617,1139547610694869214),(1618,1121523315305275561),(1619,1121531562649387177),(1620,1108016365989249211),(1621,9224493566767822201045),(1622,1139545961427427550),(1623,119311374540951),(1624,616566985868164856487181926553),(1625,76473745663678469782593736),(1626,76473745663674071132086487),(1627,1139547611231748280),(1628,9224466514930870706330),(1629,73450582456316567458594962),(1630,8966117537701804040339),(1631,11585118260682304167978),(1632,9224480055968939286579),(1633,5030646720749273539747878333522118),(1634,124524082331790108523298904),(1635,1121523315305160857),(1636,12618090910408166268950),(1637,29922832695026112912244742),(1638,75566829690313690879967366),(1639,1906774311216278323433512003518490),(1640,138548935098399),(1641,70729023428980979499384970),(1642,2974031),(1643,21270122678717397669908923731241418778),(1644,596759038582136555363808968904),(1645,138554908754137),(1647,1117024664621359281),(1648,2535600817311215543840439949131810),(1649,104575551798932480008347677),(1650,626472923738894166425985278121),(1651,9224430485583491883162),(1652,2535600816102142132265419658395682),(1653,837769594638655542),(1654,282280554095039643588122443803),(1655,123615100291544634567647238),(1656,122407096840658888262115334),(1657,9224358428539813707933),(1658,109416531346112680586731562),(1659,100062068129823),(1660,1490998),(1661,1974335),(1662,1085498367650955439),(1663,9224480055968940105941),(1664,12617969311018801094687),(1665,74357719601440902301999273),(1666,8670987650769452613770),(1667,9113750042584395628682),(1668,11812544665),(1669,1049465169229701254),(1670,15532703509397612847192),(1671,253977),(1672,4237620726563626614101396905160139809355432016),(1673,1040428282691272873),(1674,75566645222872955261149354),(1675,9335137971074227364009),(1676,7281701994517219895782971269554246),(1677,824257146489102432),(1678,74357129233564151586283658),(1679,130870278536229392593797134),(1680,14027415752),(1681,5071166968674295379304952085299338),(1682,98416425255046),(1683,1108016365989249243),(1684,619044377546731985943639015570),(1685,940873120095352198417707663405),(1686,74357424408490929508499590),(1687,1139547611231781052),(1688,111225898279992691517685777),(1689,74357719596911461265703087),(1690,71939498770590350747713670),(1691,609138438938087850119729102982),(1692,1053944573828915243),(1693,619041959399944847107890200714),(1694,8523422700980582056135),(1695,1139544312361238743),(1696,837731656990597167),(1697,7504793646388295530868210397569079),(1698,135255299653752),(1699,126035018231867612016033842),(1700,21270122678717397669908917133366345766),(1701,16174686304),(1703,13060772240176380764199),(1704,747749032103273901555815071761),(1705,1121531562515153048),(1706,1130531065322496166),(1707,20272958154299069681152071912466464782),(1708,9076870067985174356103),(1709,149741357162420583207272396914399482601486),(1710,1035927976296177703),(1711,75264709154593298808848550),(1712,616568497357498784695807533223),(1713,940873120095352198418110701628),(1714,916112505662633731796509712434),(1715,385039),(1717,842274297401966763),(1718,76171551124786456609702066),(1719,2393596706639118028016075976294470),(1720,1085464278964977830),(1721,9298244511517399384240),(1722,74357719596934553090179206),(1723,74357904095905436588105894),(1724,8781704123665549222057),(1725,33070199083517796825728977140675929036962329346062),(1726,75566866831521262777811099),(1728,837755298839748666),(1729,15302197264),(1730,224308023312483),(1731,282281160255261575416230772770),(1732,15436415078),(1733,767558490878627124790486679583),(1734,75566497802060347382907018),(1735,1126033513009365167),(1736,8670987648018593210506),(1737,9076856557736384053414),(1738,232774409096600626406950325916674789081135),(1739,981884786002575423),(1740,1135026963334570077),(1741,16175194339),(1742,6936818042713322741907),(1743,85768417189916),(1744,819711762869313590),(1745,6936818044912077586583),(1746,2028466291749516073564784185065478),(1747,9335178535360402374844),(1748,9150675058121249792105),(1749,12550864926),(1750,12685107230),(1751,10469777438),(1752,8781677101517425205418),(1753,74357719596934550540116103),(1754,85768416772121),(1755,16711549097),(1756,1204367),(1757,1053911039865626654),(1758,6509805593),(1759,8781704123664945242278),(1760,1071953480082710663),(1761,71939314343690258917744806),(1762,8781677101517894975663),(1763,76473782525637020488368316),(1764,7261394825205866787606221721886767),(1765,5111783788617652277633346463793319),(1766,75566534695549045161828491),(1767,111225898279992691584794671),(1768,224308023345251),(1769,911162559004888583535338512432),(1770,8707921672963121168558),(1771,75566645434565230847541452),(1772,139100771778736),(1773,133055537700894),(1774,1121528814205984944),(1775,9224444022774076031194),(1776,74962293209714411527602344),(1777,1139547607473193129),(1778,9335178535360469491900),(1779,136905372803102),(1780,16712081577),(1781,16712081438),(1782,856691383371008017142481805338),(1783,1126030764498788570),(1784,1135026959375114270),(1785,1094503917571219657),(1786,101717107916846),(1787,132507124932784),(1788,1135033558256771143),(1789,8781442908838572449926),(1790,614092617278964055144869986470),(1791,1094478076094898346),(1792,9298276032309361516649),(1793,75566645439072129009533102),(1794,9150620988537844391975),(1795,1071982067519447182),(1796,7584088145),(1797,126455716896870),(1798,609133602681357536392710799494),(1799,16644374648),(1800,101717107941496),(1801,103371201321300480420937750),(1802,129666223359703027364331542),(1804,896305464738879200475201789994),(1805,9076892561791237152903),(1806,132503500611645),(1807,968375087236792473),(1808,623997346814250652546679398583),(1809,50183103494236468530296999223285497903),(1810,41875753083718380303702388008769888423),(1811,8781708645409131815095),(1812,1022418832521035951),(1813,1135043461780930677),(1814,1859752),(1815,1026913085225517190),(1816,119858981978175),(1817,9150404784419448447030),(1818,103366442475689),(1819,136901815558313),(1820,930969599633477189230731780152),(1821,9224471048769685381335),(1822,1491007),(1823,9224471048768611377335),(1824,71939498788608599427170450),(1825,139103590383803),(1826,16711647415),(1827,8781713157805590405290),(1828,103367622207080622914215958),(1829,609137230049166236582979879047),(1830,1107986675684991111),(1831,16712016041),(1832,9224430507025579237546),(1833,75566534713545298776735883),(1834,62125695688734),(1835,62127843033105),(1836,12349415591),(1837,74357461328983630449893526),(1838,1040456870597681302),(1839,601709892007997355495731306630),(1840,2535600817613520790236088081301564),(1841,187094682875812380099340986070771557269974521855049754),(1842,76171514222288910174060727),(1843,623997044508990757093707800745),(1844,309521584070634995852744572988),(1845,127005338452137),(1846,71939166783244619765596315),(1847,56630687883294),(1848,1126035162746544343),(1849,1126033513479102679),(1850,1135044011537260713),(1851,34346682438567400797444304795534294061758384767010),(1852,1121530463204991203),(1853,136904432885943),(1854,174244678769706219787524775691521704312846),(1855,1094495120404078731),(1856,1094505567107137719),(1857,1139544860909068476),(1858,15704850538),(1859,15302221992),(1860,76171551124786456609308840),(1861,76171551115777604194853042),(1863,1376334),(1864,1035927975088218151),(1865,19608344260406571403115382104710758414),(1866,128658296397871),(1867,981870484633411611),(1868,11879637088),(1869,5050929130655156665074380413714600),(1870,128649974784017),(1871,15704383535),(1872,8486484121854260568154),(1873,119853948862539),(1874,94904624722236330264051738),(1875,102266795712559),(1876,12483043386),(1877,16643981409),(1878,767558489956276409755230191635),(1879,14905496164052754554914),(1880,1004423119869763607),(1881,516143),(1882,133055269232695),(1883,136905708314840),(1884,55500015477353159184325238437018460174),(1885,50183103494235256947628264095243165710),(1886,109412398870107956040917039),(1887,100949106390486919353589774),(1888,170161456581009092627932758757332226539537),(1889,222109000056931),(1890,50184320141681686332046676450519367720),(1891,5030646720749273539746775398924430),(1892,123617129618052973334986786),(1893,4237642504635109554163058745624980222785298480),(1894,12349472829),(1895,128452869835063674763231274),(1896,2596457949944716284063034502529072),(1897,1753174),(1898,20106601885204116591857456178595725346),(1899,4990069519723467428907654363594919),(1900,117570471193471488694116358),(1901,309520677302469799986300674090),(1902,619044377546731990343564542098),(1903,16174776495),(1904,2028404386284037923464322595741730),(1905,111528019076954854573981755),(1906,117570471175457090184601610),(1907,626470506440747354463697330352),(1908,104575662488404121520398365),(1909,1071953480082866191),(1910,267427390608980069483643527194),(1911,59822521210100598451419113466395688998),(1912,767559398716689967782268624937),(1913,3457026586479831237007000344157016830582710299),(1914,95792390601553408898453790999291722044790856873164831),(1915,871548477747684348347361648713),(1916,20771641895413477735140884063891873826),(1917,3630868268580297475021358640881711),(1918,9335174031210683621558),(1919,91280430023736642897231886),(1920,122406174417886809864421391),(1921,116010960470195),(1922,1139543212648169648),(1923,963870386016665623),(1924,9076888082933775646886),(1925,104576031414278396255363103),(1926,777463220856599546766528233519),(1927,2535593389066516912761321021726762),(1928,1022577162319166834596290977839),(1929,916112505662629223798567223346),(1930,72846562335905072721289382),(1931,136355683942519),(1932,138554170359931),(1933,133055537717371),(1934,20771662175347201345291682489664503887),(1935,122610244124758),(1936,100062068351030),(1937,12618104422856248549398),(1938,133053121749079),(1939,133056611459195),(1940,886398317388842358911785164847),(1941,16308363294),(1942,7449870383),(1943,16107036779),(1944,9187527987483609186358),(1945,138554707230843),(1946,104576695600647841765384221),(1947,15435948079),(1948,128651250065504),(1949,136904835915872),(1950,75264709141078649420980390),(1951,131950053400672),(1952,126456051982423),(1953,75264709168094750700929176),(1954,16107036719),(1955,819738700904062999),(1956,136904567415000),(1957,1121531563521892568),(1958,6125867125761287671399718446415919),(1959,4990062092083231716626004968849575),(1960,75565981279706136704139411),(1961,21269980674613375623865864887892107311),(1962,8634080632579617603758),(1963,1062978719978348712),(1964,1121531563521417305),(1965,8412719701495811211410),(1966,1139536614773178524),(1967,128658229387379),(1968,1135026959375114256),(1969,579421829565624924151323582526),(1970,3630868268580297488532157522993178),(1971,138553095839803),(1972,74357867170865150520909993),(1973,13872528070710259392600),(1974,1116992773615968284),(1975,9187586566722344911032),(1976,8043744286519219970071),(1977,136128068440738034159215693611858126782470),(1978,91280208662807758382612494),(1980,133056612221051),(1981,2535600816706641899537583613395000),(1982,828746454143139929),(1983,1135039059975954544),(1984,616566985757470858703235514470),(1985,9187564038827596390553),(1986,427434866746219607949324843301785771163695),(1987,9150639005139001606187),(1988,67404551261561588951695506),(1989,7969822193993452159111),(1990,1040455773703315625),(1991,614090803558148201129082298583),(1992,2596450521397675468040482706612250),(1993,133049162227742),(1994,8929228537758970462378),(1995,1135039063197180016),(1996,886400735498758529248056172582),(1997,1080992561818869838),(1998,126458199982199),(1999,136354877857822),(2001,131956697530480),(2002,7504793646388258560818869313167415),(2003,9003105606939492958390),(2004,263428182720895202193867729377204160738374455462060046),(2005,306066486847171128379578969159092235575586805357232150),(2006,126456051982451),(2007,128108406907051),(2008,52174673573288144674164980269202137119),(2011,837755299107913759),(2014,7261394826717245441077138673819695),(2015,128655344074875),(2016,160631555836390246132247230102401343340575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570697,get4 s2570697 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570697 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7363608e870579 0x12ac4a480b31109 0x7340718ded12b6 0x894114886108f6) (w 0x286c544825b04be 0x5e432d87ef1712 0x24d44bf89951346 0x6409688ef131a)) (q (w 0x1f4139828f0516 0x5ec39f88011d3e 0x7041668f948033 0x2fac29a88fd10aa) (w 0x21e44a78ea3088e 0x2e242558a891616 0x3d4c33084b9127a 0x238c4b5896512de))) (q (q (w 0x3a7c00c892912ce 0x660bd873f1002 0x14d43d486931111 0x8bc0e584b9069a) (w 0x222203ec8f3121a 0x257c2558ed31f82 0x24340e5822f00fa 0x222203ec8f302f2)) (q (w 0x1f40e9812d99a2 0x26444d189391332 0x1aa439f8e9f0d9e 0x3bfc176407d811a) (w 0x1e6c528887900da 0x12e40d2850109ce 0x238c4b5896502f2 0xa3c03e892912ce)))) (q (q (q (w 0x1cfc0bd8019011a 0x205a00cc8011d3e 0x3e1203ec881028a 0xba41458c8109aa) (w 0x12fc36386c505a6 0x11bc0de417b8d3e 0x212a0d2c84310de 0x5ec0d2850f1f62)) (q (w 0x2a245138801069a 0x21ca0dec69f1712 0x6f447b822f0726 0x2e24513807d0032) (w 0x6f634f88011d3e 0x21b40bd850f1091 0x289c54481bd11ba 0x1a7c00c8e9f1712))) (q (q (w 0x1eba0dec80100fa 0x23c44738437194e 0x3c9430286111da6 0x6f600c86c5037a) (w 0x83c6b3875518dd 0xb4c17482eb0516 0x212c09f886e839b 0xb1e07287d48453)) (q (w 0xa2c64084d51702 0x72c11785fb1722 0x1b1c36281cd0452 0x294403e8019097e) (w 0x1a7c4008e9f0e0a 0x73409f8848888f 0x294403e844710da 0x1a7c4008e9f0e0a))))) (q (q (q (q (w 0x17ec139825c839b 0x3b4c25588e0888f 0x73431ccf250c22 0x2b6c64041bd837a) (w 0xa3c145888715be 0x8bc2fd839304e6 0x73640086c70d8a 0x1b41c383991009)) (q (w 0x21bc47b8801069a 0x289c4e787cf039a 0x73635d875d1712 0xd342368bc110d9) (w 0x73446c88dd11e6 0x3a7c5c48a8900fa 0x1a7c00c84bf1002 0x3c7479841cd837a))) (q (q (w 0x11b4349c5e90a02 0x23cc14784df140a 0x3b4c47888dd11d6 0x73479286050c22) (w 0x136c4008e9f0d8a 0x7360de869f0032 0x9c00e8f7d07e9 0x13fc6ba8273061a)) (q (w 0x2a54059816f04ba 0x255c2558ed31102 0x1b1c362890511d6 0x3a7c3f787691436) (w 0x221c56f863e8e7f 0x1b461287548f5f 0xafc64085010f5e 0xa84139828f0516)))) (q (q (q (w 0x1b140e5822f0bf6 0x273c3e788010d8e 0x1c145288b89144e 0x1ebe0a288048bf7) (w 0x3bd22fdc5fb1d51 0x21cc49c81cb045e 0x23dc48788971256 0x73439f8e9f0bf6)) (q (w 0x12fc00c869f037a 0x3c841c441bd9002 0x7dc0b784ff061a 0x237443681cb00da) (w 0x1d7439f81bd11b2 0x1b1438286bb14a2 0x12fc4008e9f0d8e 0x18e40e6869f0032))) (q (q (w 0xb3c62741bd839a 0x3e522fdc1bd039b 0xbac10781f30382 0x4fc166885c8e7f) (w 0x2944440806d0e7e 0x266430886590e0a 0x1cfe74f88eb1262 0x32047ca84d51d0d)) (q (w 0x1b1c36282e90516 0x143c6cf838690a3 0x21441668dad00da 0x2e24544834d1002) (w 0x1cfc33086bb0eba 0x12fc00c81bd0bf6 0x2142446c8011d3e 0x22342ad48e5859a)))))) (q (q (q (q (q (w 0x12fc00c81bd11ca 0x137c3498a04911b 0x237447988df051e 0x3c94302861111e2) (w 0x1b142218d99111a 0x1cfc33084db1d3e 0x6f447288010bf6 0x2226fc4bf0032)) (q (w 0x13dc6ba84d50372 0x1b1410781f502de 0x3dec70746938d8e 0x9cc1458a631136) (w 0x223634982ed191a 0x4347308e7512b9 0x12ac4a9895f1b32 0xafc6d6806d111a))) (q (q (w 0x2944472880110a2 0x2394330855b0e0a 0x17ec39f84df0c72 0x12fc4008e9f037a) (w 0x143c43041bd8032 0x2a24513888502f6 0x1a7c5c489951002 0x5c403581f689bf)) (q (w 0x2de42ae86e50dee 0x1e3c26f89a3197e 0x1eb429a816d0f1a 0x25f447784db069a) (w 0x24240e588b3123e 0x2a245138801132a 0x1c145288b891616 0xa2c004406b8d3e)))) (q (q (q (w 0x5bc1768d7509bf 0x1b43aa81f7041e 0x1ac4ad84ab110a 0x1b1c362870514a2) (w 0x24d400c84bf1d3e 0x24240e5869f12fe 0x1ae40081bd132a 0xe5c173820f1431)) (q (w 0x32c412c899b057e 0x10dc03680f3069a 0x2684442895b051e 0x1ac75a860b0956) (w 0x3a7c34f89090396 0x23bc00c84bf1002 0x1ae0de8995126a 0x2394430813f1109))) (q (q (w 0x640de806b097e 0x19841c9887880d7 0x111a0dec96b045e 0x23f40de894f1d62) (w 0x2e2451387ef1436 0x200474f89670cc2 0x1ac4b588e30c22 0x2fac0e6896e837b)) (q (w 0x96642a896710f2 0x39844518e7512d9 0x73408c811712de 0x3ac443c806d0272) (w 0x239442a8259129e 0x1c1454486f9037a 0x25ac33086111712 0x1ac494896711c6))))) (q (q (q (q (w 0x6425f88011d3e 0x264c0ee899680d7 0x72c66741bd9332 0x217c4f3890701d2) (w 0x11bc66742598886 0x242c43188d501d2 0x966400825903ba 0x111e49981dd126d)) (q (w 0x2a4c485806d0ea9 0xbac51d828f041e 0x5ec169873505d2 0x1b5436986cf037a) (w 0x1de437682a682f7 0x2354079850f045e 0x2a4c478890b10c6 0x5ec12c82bf1926))) (q (q (w 0x6f43548801069a 0x111c36a86d30d9e 0x6403586d50da6 0x9661478a0482f7) (w 0x12b40bd808d1516 0x6426d86c50886 0x5ee03586d50d9e 0x2cc5c280331451)) (q (w 0x1b40e5822f1da6 0x256444189070956 0xce14781dd11da 0x13dc6ba85150011) (w 0x2cc2fdc72502de 0x1b411784ab1da6 0x2574560898311aa 0xcc54988f11216)))) (q (q (q (w 0x200474f86c70d8a 0x1b3c0de86ab0d52 0x1ac0bd86d50da6 0x1b5422384bf0032) (w 0x267a019c06b0da6 0x1b3c36a808d1916 0x266c0ee89a082f7 0x1b54369817b0066)) (q (w 0xce0358019097e 0x24f40368a8d1409 0x113c2d483b5070e 0x1d7458287610f5a) (w 0x3a415387350e6e 0x72c35486c5069a 0x1b40728a28888f 0x111c4a78eb110f2))) (q (q (w 0x7745c2896910aa 0x8bc0e586a9051e 0x16a614588a2888f 0x2c140fb816f1af5) (w 0xe4c39a8a3b0eba 0x24a4221887900da 0x1b42fd46398396 0x253c2558eb110f2)) (q (w 0x1b142238ac10c72 0x1aac35484db0d8e 0x8bc0e5892912c6 0x322c4b4444792d6) (w 0x17ee4b7808d0d9a 0x259c47188fd088e 0x12fc4008e9f0066 0x5ea019c06b0032))))))) (q (q (q (q (q (q (w 0x64019806b039a 0x7342fd417b897e 0x64035803302f6 0x17d47d34019897e) (w 0xafc1108c0c8067 0x274a035c2e905da 0xa2c711417b883a 0x3a7c1698b8505d6)) (q (w 0x1ac14586a6888f 0x2944223806b9eba 0x27bc5c48705144e 0x1aea2fdce9f0886) (w 0x111c1458a3b1f7e 0x2172223ce9f170a 0x4fc4294639827e 0x8847a646f790ee))) (q (q (w 0x362c443473785da 0x286c0bd8e0511e2 0x1bda39fc9f90fde 0x17a439f8ed30956) (w 0x294439b82731f4e 0x27e42618e9f0e0a 0xbb41108fbe8e6f 0x21861458fbe90a3)) (q (w 0x27e4223873710a2 0x27e42fd84c30066 0x265a223c4c30066 0x17ee4c489931c72) (w 0xef64008c630779 0x240c4838e391215 0x1b41de88768e6f 0x72c75d8d491d22)))) (q (q (q (w 0x3b4c25585fb0e6e 0x9cc2f4820f0e7e 0xb4c5c28fa705d6 0x1c1452889cf0f9e) (w 0xcc4fc88011d3e 0xd0442f43bd8986 0xd340d2806d0a1e 0x1d745c48a890ab6)) (q (w 0x140c6e441a58d76 0x21b443f8883110e 0x2c747d3473f93f2 0x3814176841d04e6) (w 0x1b475d81f7041e 0x200411481cb0e7e 0x2cb44e787cf0986 0x27e43828a510fde))) (q (q (w 0x1bdc2558ed30ab6 0x3a7c1de8137034a 0x111c261803313f2 0x2e121dec8010032) (w 0x19a4114444790c2 0x111e223855b826e 0xa2c70743bd877a 0x4fc431473f970a)) (q (w 0xef43698a930e7e 0xef600c84c30066 0x320428985b71859 0x3e9c175828b09b2) (w 0x1b1436082d3170a 0x359c349473f8d8e 0x383a430c2ed0d27 0x3e9c2f4817b82f6))))) (q (q (q (q (w 0x3b4c43082730516 0x1c1452881dd1002 0x12ac03586f690c3 0x3a7c5c48a2710c2) (w 0x641de873f1002 0x1cfe3058e0e80d7 0x77417682210ea2 0xa2c39f8bec90c3)) (q (w 0x77403588610e7f 0x21861108e2c80d7 0xa2c716488d85da 0x1ac446c88d1167) (w 0x9cc145817a80d7 0x12ac769869305da 0x294409b81a50dee 0x17a44008e9f0e0a))) (q (q (w 0x305a0bdc0191f4e 0x3e3c1768083036e 0x17e40bd89f70e7e 0xb4c7d384d90bea) (w 0x20e03583bd0032 0x29bc0bdc1451031 0x28ec3d886bb1b9e 0x359c58d81f50e22)) (q (w 0x32046fe850102de 0xbac147828b041e 0x1b1c362808305d2 0x1ac1de88011d3e) (w 0x257430588e080d7 0x32dc28c8e2c8107 0x3edc4fe41a5851e 0xbb41078d670eaa)))) (q (q (q (w 0xb4c71681370516 0x3a7c3828a5100d6 0x22cc17446939002 0x3db2349c06b0d26) (w 0x1bde53782d3027e 0x1a4c37b873f05d1 0xef400c806b034a 0x6e40d684f680d7)) (q (w 0x1b1c362828b05da 0x2204334886e8d27 0x4fc0a287f88def 0x1ae223806a8e23) (w 0x2b02223c1dd1c1d 0xce34984470066 0xcc44681a51581 0x641de806b0da6))) (q (q (w 0x251402f8d5a8067 0x2032035c989102e 0xef643b81a5828a 0x111e11088b91ea9) (w 0x3a7c475806b1261 0x22ce72a888280d7 0x293a019c1cd0065 0x1d447df8f811ace)) (q (w 0x3234110820f1002 0x2356362828f1586 0x1b046b68efb18dd 0x3efc46fce850d8a) (w 0x239615f84c313f2 0x35b246fc2bf11bd 0x1b0464084d51172 0x4da473c6c70d8a)))))) (q (q (q (q (q (w 0x1c14528871113fa 0x4de4008d671d3e 0x8844728e2d11cd 0xcc40082e905da) (w 0x22e2472c01911aa 0x35b47d388e789b2 0xa2c36286c11c5a 0x6446a88e5123f)) (q (w 0x197c48248d58066 0x323411088bc91cb 0xcc46a86cf011a 0x21ac75d87ae91ab) (w 0x1c1435d8a510eba 0x359c74f86c70d82 0x196c50549439002 0x2c6c03589430cd2))) (q (q (w 0x15bc10788011f3a 0x21ac05988dc80d7 0x29443ae8fa907ea 0x1c1435d877d0ed2) (w 0x1b1c36089cf0fde 0x207a435c8011ace 0x20144048817094e 0x3e5c37b81451d3e)) (q (w 0x359c58d8e9f10d6 0x185c67b44a79002 0x46c253886b949a 0xc34192802701b6) (w 0x10ec3b984fd0baa 0x6dc0d684b7082a 0x305c3498cc70a32 0x1b1476984ad00d6)))) (q (q (q (w 0x15bc107862f0d8e 0x235414782e9191a 0x1c4a035c0190066 0x359c3aa889f17ee) (w 0x2445c800d1702 0x31bc74288bd001e 0x1ac2558a050372 0xcc00c88010d82)) (q (w 0x323410786c51586 0x1ae14782e9057e 0xc96334865b1219 0xa3c174806b05a9) (w 0x1b3c4cf406b8066 0x38b446f44a78daa 0xf9c1f080e08ee7 0x247c17648df8c02))) (q (q (w 0x1dce7df87729287 0x252647b87551261 0x252e0708caf01b5 0x134185832102d1) (w 0xd5c2f1845b06fe 0x25c08d8a9b023e 0x130c27e894b0132 0x1b1c36286c11f4e)) (q (w 0x1c446f816b05d2 0x6dc0dc81ad074e 0xba40ef856f0ee6 0x247c4a184ad13ee) (w 0x4dc38888b28643 0x27dc190855b1002 0x129c03580191002 0x37a09bc03311aa))))) (q (q (q (q (w 0x27e427e840907fa 0x241c0e589928643 0x138c27e898886af 0x16bc6e7852d0a02) (w 0xe1c1c4830d06ae 0x7d44a481f302de 0x1aec3d88a510eba 0x1b1c36289cf0e0a)) (q (w 0x2c5440c43fd9d3e 0x10264028817103e 0x359c1fe8a6f028a 0x129c4a1820f1636) (w 0x1ac09b84ab13de 0x235425380191002 0xe945f0406b8066 0x4de181830709aa))) (q (q (w 0x1b1c16682eb088e 0x323411086a6888f 0x111c362828f1586 0x116e45c8e88888f) (w 0x1b046fb82ed0516 0x22e2296c6c70d8a 0x8847168d6d026e 0x1b1c36286c10a5a)) (q (w 0x226a223c4470a5b 0x116a353c10d0956 0x269222dc6c50d82 0x623b9c8f30c16) (w 0x111e0358033088e 0x2c9a46acad512f5 0x21644bd87db08f6 0x3a1422d865b139e)))) (q (q (q (w 0xb341458a630e7e 0x323417582ed057e 0x74c388447b894e 0x237e14782e91b5a) (w 0x22f422d865b11a9 0x23562538e8f1d0a 0x247e17487111b59 0x2356145873f11a9)) (q (w 0x235448fcb8d123d 0x237c74f847b041e 0x64019806b088e 0x196c44440339002) (w 0x16a4176406b9102 0x250a23dcd4b088f 0x182c1fe45a9991a 0x32dc02f896d1582))) (q (q (w 0xa2c0dc880f1c12 0x83c4b486691252 0x228c4b388fd088e 0x382402f8b14888f) (w 0x83c46ac929101e 0x25a4223896f0b52 0x6440088fd08f6 0x111e01988e312ce)) (q (w 0x14b445182211919 0x185c78f8ac888f7 0x269c15f8ec10db2 0x2e34174880f1c12) (w 0x25bc32d89290516 0x11ec4b488a3039a 0x644008e9f039a 0x111c01988e312ce)))))))) (q (q (q (q (q (q (q (w 0x387c7ae88b88033 0x1c14304889b0956 0x31bc36981cb05b2 0x21441108e0f1d0a) (w 0xafc5c286c503ba 0xa04176820f05d2 0x3d6c07288588067 0x89413680b71702)) (q (w 0x73636282a50542 0x28ec0f9806d1701 0x31bc0e581cd0e6a 0x3a7c7df8e8f1d0a) (w 0x83c17482bf170a 0x1d520e6c28105da 0xff453581cb0e62 0x359c560807d0ab6))) (q (q (w 0x2a0405f8225196e 0x6b458d826f04d6 0x83c01981cd0372 0x1b1417482ed057e) (w 0xce1408b851d3e 0x387a0e6c00f1eb5 0x20021fec0bf18a2 0xbb2019c0190066)) (q (w 0x11ee00c84478502 0x36ba09bc6c7026d 0x4dc0e6452d8e22 0xa0423d82210066) (w 0x1b443741378032 0x2cac444447b91ee 0x222458a88828ab7 0x3a740a285a990de)))) (q (q (q (w 0xbb41078d670812 0x102658d82811002 0x241a36cc1cb1aad 0x4dc20447319a82) (w 0x247a019c0190066 0xcc00c81378502 0x102625589548067 0x214649982171011)) (q (w 0x237e1408d4b05d9 0x289c07282bf1d49 0x2e14389885505d2 0x17c43c896f0eaa) (w 0x111c107880f11aa 0x259c14088fd0396 0x6449488df12d2 0x203a223c0331002))) (q (q (w 0x215443c88df827a 0xcc2238b8d1293 0x200200cc0190502 0x375200cc0191d66) (w 0x22346ea403389ae 0x2c343c544478ace 0x293c004800f001a 0x197c446c4d70b6e)) (q (w 0x38b445e8dd50d9e 0x200436287cb18de 0xbb4110820f117e 0x6422388011ace) (w 0x252e17682211146 0x22124cac6651f21 0x2e142964a198cca 0x29365c289491453))))) (q (q (q (q (w 0x364c2aa85af1315 0xd1c18681c10a9e 0x12641c3838903e6 0x1aec3af8a510dd2) (w 0x1b1436089e90e0a 0x288a531c05f0d8e 0x135c7434a239ece 0x38b46ea872914d7)) (q (w 0x592545c6c70d82 0x16c43a2855f083a 0x20641c48b950b5e 0x1d7c50886e9103e) (w 0x129c4f486bb14c6 0x207c0a2888882cb 0x59632f81648e8b 0x359c3a28ea910d6))) (q (q (w 0x67c0dc81ad1636 0x83c00c8ed31516 0x22fc4008f4505da 0x262a435ca4d1296) (w 0x15542d788ed149e 0xc340e08d930a9e 0xe1c1c481f3068e 0x1aec3af8a510dd2)) (q (w 0x1b1436089e90e0a 0x359c50283210d8e 0x6dc0dc81ad1636 0x21ac2558a231516) (w 0x83c00c86c70d8a 0x22fc4008f4505da 0xc86526894b094e 0x21ae43981451011)))) (q (q (q (w 0x172c4b543218642 0x1ca475784b70982 0x70c0bb86e10e82 0x3bc07582990382) (w 0x1f0c09c81f303ea 0x1c143f786eb14a2 0x3b4c758861713d2 0x3d1436386c1095a)) (q (w 0x293c4b289151142 0x1b34494887900da 0x23f432f88e312d2 0x1a4c5454a8d92de) (w 0x3cc4ca896b0982 0x259454684ab129e 0x1b3443c806d149e 0x23f44b789690cbe))) (q (q (w 0x2934190892911c6 0xafc107894b1e8a 0x200400c82e905da 0x30f44364321917e) (w 0x3c7d38a408d27 0x38b46ea84d70d32 0x21bc33588769297 0x38ac4e78af09483)) (q (w 0x250c45e873f1eae 0xbac15f828b051e 0x31bc32f88bc9287 0x199432f89a2951b) (w 0x243432c8908952b 0x2a344a14a95952a 0x37dc147808d0516 0x22fc19084470d8e)))))) (q (q (q (q (q (w 0x223470149438032 0x83c3a88e2d151a 0x1b143608d671286 0xa2c45f88010d8e) (w 0xc841478447011a 0x162c74744478032 0xc841458801088e 0x265426b82c6888f)) (q (w 0x31bc3e58b811baa 0xafc1698e2d1296 0x3d14145801905d6 0xa3c2238ac11002) (w 0x237c42a42c78642 0x223629689488ea3 0xa2c00c82c71515 0x111c1118321088e))) (q (q (w 0xbaa163c3210516 0x19744064321859a 0xbb414585fc888f 0x17f63638df70642) (w 0x2e346d687111145 0x1c462fe82e90442 0x1b1c3608ddf0219 0x1c44163410d9c5a)) (q (w 0x34146ef8e868e23 0x237e71686c70d82 0x22e44a1c1451025 0x319c46f81070572) (w 0x228c5c0852d0d82 0x17f4110871105c6 0x21622fec2c70032 0x228c3948e87027e)))) (q (q (q (w 0x1b041678dad1c5a 0x2e3417487118d8e 0x25262fe82c70032 0xe2388c2cd0e21) (w 0x3a1c44d897b083a 0x237c394806d0956 0x3a3c71688a31702 0x1ffc533873f1c1e)) (q (w 0xa3c29586c70d82 0x2a2e32e89549297 0x1ca40ed8c251295 0x1b1c36087ff1c5a) (w 0x200400c89490e22 0x17f62fe82c7117e 0x247a223c447103d 0xa2c5c687510516))) (q (q (w 0xb1e1638dad0bfa 0x1c460e080e30575 0x17f414582c705d1 0x38b401988b8858f) (w 0x2e044a18f5a8067 0x9b405b88a30502 0xb1c14086c50066 0xaa45d040338032)) (q (w 0x135c7138bb10a96 0x38b4086830309aa 0x1b1c36286c1039a 0x640198b8d05d2) (w 0x9ba019c2c70502 0x1b1425680bf1cb2 0x43616380330502 0x2aa443f861314c5))))) (q (q (q (q (w 0x3d1443987fb10ea 0x5922fecb1b094e 0x202c40f88150c26 0x17f40a288051012) (w 0x5967a28d671636 0x1b3432f86131429 0x24f44b789651c12 0x17f649488fd12d2)) (q (w 0x9ac5408e5f02ca 0x8840dc81ad1e8a 0xa0416982ed041e 0x359c3628187033e) (w 0xd7c0b441658956 0x4340b2888c923f 0x2a7c40080330032 0xb1c14082e9058e))) (q (q (w 0x348418083fc821b 0x154c51985bf1392 0x376417382a90e52 0x6b40d981b115d6) (w 0x387c13782850472 0x1b1c36286c1017e 0x5961408b8d02d6 0x132142c281142d)) (q (w 0x42c0ed854306fa 0x247c167828502d2 0xa045628165095a 0x43417486c5030e) (w 0xb1c140803300e2 0x19ac48440198032 0x19944ad40338cc6 0x20a2019c03311f6)))) (q (q (q (w 0x2672086c8310cd6 0x20da0b2c8ed0c16 0x20f2142c8270c2a 0x2362163c8310cc6) (w 0x227a1bec8e10cd6 0xff6007800d0012 0x12b60a281430fed 0x150e0a1813f1041)) (q (w 0x150e2a18db51045 0x3e8a410c5670be5 0x3e4c440482792f6 0x24263338dec913f) (w 0x12b21fec95307f9 0x208a48fc1eb0032 0x6448f89499b7a 0x3a1c600491f83d6))) (q (q (w 0x360a4a5ce431172 0x5243ea495b9026 0x10ac4d24a15904a 0x12b44a44a639082) (w 0x2a6e304889a9293 0x6b40dc8c771cc9 0x9fc50b4aa984fe 0x249c02f880c955f)) (q (w 0x2b3410b81f4959b 0x2b567a28959101a 0x2854412814910b1 0x24e47cd8690942b) (w 0x4ac1f2809a95b3 0x351445c409b824a 0x239619288e495b7 0x270c3ef85a50c79))))))) (q (q (q (q (q (q (w 0x22e40884af18fde 0x33fc291843e961b 0x380a58cccb714ea 0x268a58ec58d0ace) (w 0x32a21ddcf270776 0x31e25cac6290b26 0x19dc23184670bba 0xc94472899897db)) (q (w 0x2bac3c48f6891cb 0x2c663368b1897eb 0x28e25fbccff178d 0x178c278860107c2) (w 0xf861e286771ada 0x180418283e316d1 0xe8410b8b14981b 0xdc40264c2d80b6))) (q (q (w 0x189445c8e8a987b 0x2434079895e98a3 0x322e1ba848a98c7 0x324e48186071215) (w 0x32be3128e251749 0x582658c6251d15 0x2632060c0c10186 0x26824c6c6050c0e)) (q (w 0x18347874cc78c1a 0x33761418e64999f 0x33de4cf8b5d1335 0x20744cb8c2d1339) (w 0x26626a0c90b134a 0x26726a5c90d0396 0x263c4cb8f87199e 0x333e48589a51342)))) (q (q (q (w 0x263a6a6c6291ed1 0x13d24c6c98d198e 0x33dc4ce4cc789aa 0x6246248c1099ef) (w 0x355e13f822105ce 0x262a6b4c27f1ccd 0x24d26bdc99b0c1a 0x9c26bfc92f0c1a)) (q (w 0x1c242c788b90012 0x340048e2e84e3 0x283e4e78a0e9b07 0x364e47b866b124d) (w 0x20126ccc503141d 0x360447d4d9f829a 0x9fc70d815c9b03 0x15145ad8e87146e))) (q (q (w 0x11c3128e430b32 0x37fc33982390572 0x1a1c5364599859e 0x140c34287e9139e) (w 0x36f251bc3970c0e 0x14546b94a6d8286 0x12d26dac2211b5f 0x2bc64f48a1115e2)) (q (w 0x24007815b1785 0x2d3a6dec00d1172 0x13ec013c02707fe 0x9bc5e186510bae) (w 0x18a40c48ca70a32 0x13ee5618dbc87ff 0x256a1ffc3ff0c52 0x182446345d7828a))))) (q (q (q (q (w 0x2fc11283251016 0x9ac6a08817100a 0x175c0c4822104de 0xba417682bf0fee) (w 0x18a45368eb3028a 0x62648f8c5507fe 0x175a192c1450fed 0x23e20c4c1891a9a)) (q (w 0x202c4a3894d185a 0x35a46de43ff928a 0x2d3e30f8ac31792 0x202c40486130071) (w 0x51440a8819103e 0x323410781b9140a 0x359c30f8eb309f6 0x6e464640398312))) (q (q (w 0xe546a0c61f09f6 0x247c5a78039082a 0x399201cc4ad0a56 0x2a025a7c61f1a82) (w 0x35a630f8ac31b96 0x140c1d082171b9d 0x375611085d69b7b 0x28dc4044dd985da)) (q (w 0x207440f88050cbe 0x3acc0a288151032 0xe40f58dd9136a 0x14ec0264ddf8312) (w 0xd14185835d06fe 0x26408f811b0652 0x2a7407080bf1a4a 0x6b40db826f04d6)))) (q (q (q (w 0x1c40b581870372 0xba460b82ed074e 0x377c20a86750d92 0x6246ec84ad123e) (w 0xbb20c3c52d03d6 0x7ac6ec8c170f3e 0x3c443ed4187830e 0x34007868d0f16)) (q (w 0x21a426b85550012 0x31bc45e8e2b1c06 0xba417682bf0442 0x2a5436186bd03d6) (w 0x359c0f943299d66 0xbb410787290382 0x29440f589b51d66 0x2a5419489b50e0a))) (q (q (w 0x180c36186250f12 0x3acc0f581870d7a 0x278201cc0390312 0x2a020c3c6070a06) (w 0x231a122cba1048a 0x22e463789730c0e 0xba415f8e851c1e 0x30b440a4329844a)) (q (w 0x262c48189911312 0x20642ab8dd28a77 0x2e823c4c81f102e 0x23940f584fb0652) (w 0x201446388168653 0x8941ff8613028a 0x14ec137826b017e 0xbb415f8221035a)))))) (q (q (q (q (q (w 0x3acc19488e505d2 0xca625680390312 0x266c4c985ff1ac9 0x17fe2f58d6287ff) (w 0x16c6de835703e5 0x884667853b0f12 0x273c3d881eb0bae 0x2394759870514a2)) (q (w 0x180c176820f1d2a 0xca430f81890c4a 0xe8459540398072 0xb6444187fb0f7a) (w 0xbb415f820f170e 0x72c2c2865f05d2 0x2fc72d8e1e8313 0x62444443298c52))) (q (q (w 0x21bc01588810c52 0x35345c0402b8072 0x3afa015c0390056 0xe844398d670eba) (w 0x21d4441861307ba 0x323450287fb0442 0x18942c484fb1a82 0x2f240c488808a77)) (q (w 0x36f43fd41898c4a 0x1ec40c4879f9106 0x14ec4438607139e 0x29b44118eb3123e) (w 0x162443788890cbe 0x62601c802b10fe 0x221c3cf8b8705d9 0x1ec45368823169e)))) (q (q (q (w 0x3acc0c4888518ea 0x21bc015887f0b12 0x9fc412402b8072 0xae536802b0502) (w 0xe65288c2503e5 0xb4c61183251045 0xae296802b14da 0x35b20c4c5570fbd)) (q (w 0x8e463b8b7309e6 0x22f2192c6290cf2 0x1f52279c8690cb2 0xb34172453b90b2) (w 0xac09b84ac8f3f 0x29b409b8822895b 0x20a2015c4ad0056 0x181c4cb41379b3e))) (q (q (w 0x140c16d8a0e895b 0x1e2c3eb88930f9a 0x207402f89368f17 0x6624a80188fab) (w 0x2f0a24ac6771c75 0x19e471f47d78c3e 0x278630d8ca6923f 0x3d1a536c1531d5d)) (q (w 0xa3c39f4a9d84aa 0xa8e16d82a28e7f 0xa9a152c2db0549 0xb6c15042a785b6) (w 0x1d5616d87548543 0x245a3c2c6790f09 0xb6c75249178c22 0x2f0e33e8e52969f))))) (q (q (q (q (w 0x39ca502c61d1409 0x129475f4c2d8cee 0x302e2508c0a994f 0x2ef2667c4971dd1) (w 0xb6c63a44a38946 0x31d60458d9c977b 0x362a24cc58b0931 0x182459a4d418c2e)) (q (w 0x13162628e4a966b 0x2cba12ec61104b9 0x1b341ce4b2f8c46 0x2bb63678aec873b) (w 0x3bc2699c5971a65 0x1b446e94d638c16 0x362e3638dc29acb 0x2e3a6cec6d31ded))) (q (q (w 0x161c7944b8f8c2e 0x2c763378b1c9b3f 0x36f26e1c6691e19 0x37dc55b4dbd8da2) (w 0x34662be8d18956f 0x14326e9c6791c41 0xb6c58a450d899a 0x350e3318d42962b)) (q (w 0x231a6ecc61b1d35 0x55c77048c78cd2 0x33961438ce49bbf 0x3722527c2dd149d) (w 0x198c7d24dc98b0e 0xe4e33383929bdb 0x15925acc66b16b1 0xb6c5c84565899e)))) (q (q (q (w 0x167635c859c9723 0x3aea35cc67d0e51 0x127c75c4e0585b6 0x2d160ab8b44893f) (w 0x335a5ffc6cf17fd 0x12947a94cd785b6 0x1c9616e87249c2f 0x372a36cc5850db1)) (q (w 0x160c7604dcb9586 0x38862508e7c9c37 0x356a61fc1dd187d 0xb6c46a4d5b8b0e) (w 0x16a65fc85a891ab 0xffa3c4cab90f11 0xb8477943ff8c0e 0x34463698d109c47))) (q (q (w 0x17b2712c6091ced 0x125c51f45ed8c0a 0x12962528c42947f 0x2e8a3c2c6250f09) (w 0xb7c6a04ba38af6 0x97616d825c9887 0x34ca597c677165d 0xb746b14d338c52)) (q (w 0x358e2bd8d649a83 0x2e3a24dc49b1b39 0x12844844b8f85be 0x242616d8dc28943) (w 0x350a6b2c6251ba5 0x163c6ec4d438c2e 0x370e3098dc89b3b 0xe4a6e4c6171bd9))))))))) (q (q (q (q (q (q (q (q (w 0x1acc2ce439385b6 0x376674a8e048b3b 0x2b1a6f6c6cd1da1 0x125c5ff4ac79bee) (w 0x2ffe16e8e16892f 0x2aa236cc6690db1 0x196c70d4aa98c3e 0x30fe0b58c3e9c0b)) (q (w 0xffa6adc2dd1ab5 0x1b3c51f43ff9f2e 0x129630984a4947f 0x22e270bc399070d) (w 0x386e2a582b709ae 0x2bb21d4c3010751 0x22f4715853b0aae 0x14ee1dd8e85104e))) (q (q (w 0xffe4ce83ff1315 0x16b41d08557102d 0x17c70b4e278b62 0x383a717c80511ee) (w 0x36f44ac4a9b9536 0x38ee4aa880d12ba 0x24a271fc55712cd 0x28ec3aa8e4b80be)) (q (w 0xb6c2bb86690d76 0x16c43ab8ca69ca7 0x38244b289bd00be 0x394c4b38cad1252) (w 0x15dc40781eb134e 0x23445e489689ca7 0x21fa72ac1eb0afe 0xc5447b4e5b9cde)))) (q (q (q (w 0x19944024e5f9206 0x19ac4064e619036 0x392c2fe4e67900a 0xb6c72a8bc918aa) (w 0x205a725c80f11fa 0x39560e58357042e 0x305a737caaf1145 0x108c4e94e739a9a)) (q (w 0x38ac707889b05b6 0x2a5478b8c6f104a 0xd861b0878a9ceb 0x15fc0528e151861) (w 0x25a44a78a1d1066 0x25b449e896b10f2 0x2d7470040a59d66 0x2e543db478b941e))) (q (q (w 0x5044184c31936a 0x1fe270ac877101a 0xac05247f98282 0x25bc5648e68814b) (w 0x15fc73bc96d12d6 0x308c15f82cd12d2 0x39f6759802b014a 0x39d6139827f1ce9)) (q (w 0x228c115819f1c49 0x3cc34684710f0e 0x253c47e85eb1cd2 0x25ac4b7887912d2) (w 0x24544b688a1127a 0x3c5c4e787db0f9e 0xac17482bf1e66 0x3acc05282811cfa))))) (q (q (q (q (w 0x39f62bf8968814b 0x20ca052c02b014a 0x2dd44114d0f9a1e 0x33ce1668cf296eb) (w 0x4f40f988550382 0x7ac40789a700b6 0x28ec01588790cfe 0x1964745ceb30d76)) (q (w 0xac4b5896f12d2 0xac73e80a51e2e 0x39f66878878814b 0x16c2fe4e8d8056) (w 0x21e40f5880f1ce6 0xa040528eb30056 0x2fd470140a59d1a 0x2967a280a48bfb))) (q (q (w 0x1fe65ba813b0ff1 0x2945fac02b1cdd 0x3a6e55488a2814b 0x3a6c66e8f3b1ad1) (w 0xa0c176861f0056 0x56c3eb4d69814a 0x2b6c004800d001e 0x187c561862f1552)) (q (w 0x6e466e4aa98506 0x14441224e9b8c3e 0x2aa474d8d6919ba 0x29430f828305da) (w 0x1540b940a583d6 0x15646a482330456 0x259c0e588c70eaa 0x358c36185550bfa)))) (q (q (q (w 0x2a0462487b11476 0x273c35d880f12ca 0xb6c3328d4d035a 0x25a447e88a30afe) (w 0x24544b6896112d6 0xba415f802b03d6 0x25520b9c2ed041e 0xb3c0b94233862a)) (q (w 0x5ce78b80a505d2 0x5cc2fec27f1145 0x5ce0158e6f0056 0xb3c54081ad1b05) (w 0xa0c5618e4505da 0x29605281730c3e 0x32c20b9c27f05d1 0x259a624c2390cf2))) (q (q (w 0xbdc38648d591aa 0x3af42998ec506ce 0xb6c2ab81cb1656 0x31544b98c508e1b) (w 0x17bc3868e850cea 0x133428585030a12 0x274c3748a3b160a 0x108c16d83dd141e)) (q (w 0x209c4128a8d18de 0x95445e8e0f1136 0x31461408273014a 0x140c28485ef0e19) (w 0x274c7b58e010a16 0x273c3e787b1141e 0x1aec51d8b891616 0x3a6e2118d989ad3)))))) (q (q (q (q (q (w 0x361a74ec5571ac5 0x3af43fa871f0996 0xe6c653471f8aae 0x263c3ea89371b0f) (w 0xe6c58a47d5903a 0x15dc74087b6962b 0xac0b988a28f6f 0xc9619283b082e7)) (q (w 0x3a964b388c711f9 0xac0d68ba5044a 0x5cc1718325057e 0xac45181eb014a) (w 0x2442757c02b14ba 0xac7254eb19e46 0x7ac0b982e3064a 0x392e0528eaf0c4a))) (q (q (w 0xbb4624802b11f9 0x3142757c0a51c96 0x392c1768c4904fe 0x3a6c38f4c51814a) (w 0x202c3fe87f7102e 0x2c2c4e787db0f62 0x33b274dc2db1712 0x2cd44638b4f0496)) (q (w 0x25344cc8d4b1082 0x84c40e8e9b130a 0x170c12a8217042a 0x1f3c1408273057e) (w 0xb6c5c48a27139e 0x5cc1768c4911ca 0x3abc6288827014a 0x297472582ed04fe)))) (q (q (q (w 0x26f450741738056 0x197c125c9f50792 0xb6c176828104e6 0xac47e896d12de) (w 0x315472582ed1892 0x9fc41380a502e6 0x7ac3db8e4b05da 0x3a920b9cbf5014a)) (q (w 0x6b45d2822514ba 0xafc16780a505da 0xac0b9827f05d2 0x1ede167894a8793) (w 0x24f44b48e5311f9 0x3c7df8360974b 0xd8644d8009001a 0x18945d2c02b1749))) (q (q (w 0x2941e487b70e12 0xf260158a5d02e6 0x18942cc89f51749 0x2941e48c550e12) (w 0xac73781eb02e6 0x63c2cb8dfc814b 0x75c70d41738c52 0x23f21e4c5950cfa)) (q (w 0x24ca2ccc8f9083a 0x23e64d5898b0b0e 0x36a24d5ce9d1c15 0x1ca23c5ca0f0f16) (w 0x29762ca867d03ae 0x24a2293c527156d 0x228a55bc9650b0e 0x2e9610d8a15942a))))) (q (q (q (q (w 0x2e94176827f1429 0x312620e8d0c974b 0x383c7158e0b0fc2 0x298441388a30a76) (w 0xa04176821b14ba 0x14ee4008aeb174a 0x12fc6aa8c131bf9 0x2e540c785970d92)) (q (w 0x1f4c74247e18c52 0x287446b83c9104e 0x6d4708820f1c16 0xba41758c2304e6) (w 0x1f84575853b059a 0x20fa1e4c0a51002 0x5264b688630292 0x14ee10d8e2d02e5))) (q (q (w 0x382c16d841d0d09 0x31bc4518e0f1c56 0x86c29d8ed3104e 0x25cc5bf47e1952a) (w 0x209c0b985770af6 0xa0413f8e291cea 0x20041e487e105da 0x2fcc6b143c9814a)) (q (w 0x382c52e8e850aae 0x13cc15f820f15d6 0x33da3f0c21b104e 0x2abc3224a618f16) (w 0xf2605283c90c8b 0x19e440084c71ad9 0x131e3128b730472 0x140c2d883a11c11)))) (q (q (q (w 0x2fce2ca86c8974b 0x3662609c65711ca 0x3a044f94c518af6 0x16547404ced8aee) (w 0x25bc20e894c99ef 0x343609b88fc929b 0x2941e484c705b6 0x382c2818e269aab)) (q (w 0xbb4107821b1146 0x25b4139824a9b33 0x155c2d6820f05da 0x273c3d88967137a) (w 0x25cc1b0424b93ea 0x3664139827f18a2 0x28744fa89cf0f62 0x20fc0a6881c86c3))) (q (q (w 0x294400824b06c2 0xd86064896e8497 0x20046098cf70496 0xf2431280a5098e) (w 0x53440c424b9aaa 0x355641d89691827 0x26ac742424b8496 0x26ae176820f0436)) (q (w 0x3666176821b1c1d 0x36a6176821b104d 0x14ec0c785971b7d 0xf7437489aa9c37) (w 0x235c4138e0f18de 0x92c14082ed0436 0x33dc70d89f519da 0xf2405284c71002))))))) (q (q (q (q (q (q (w 0x2f242618d648497 0x6cc78a44c78c4a 0x87c2c88d730a4e 0x2f2405284c71002) (w 0x131e1e486250496 0x200410f818f1e29 0x294263858f16e6 0xf24312824b1792)) (q (w 0xf264d389688497 0x25a44b785ff12cd 0x267a263c3bb12d6 0x4ec42a45278cb2) (w 0xb3401588331b5a 0x26f44ed45ff85d2 0x25a44b6896f0bd6 0x3acc4edc98d12d6))) (q (q (w 0x17fc139802b1862 0x130c6b645ff9002 0xbb25b9c6790472 0x8e433c8cb1064a) (w 0x12e43df43258bfe 0x38ac3f045ff8bd6 0xbb410d88d71c1e 0x1efe19281eb05d2)) (q (w 0x2094451842b0fa5 0x384446b8e85104e 0x9cc0f5820f1c16 0xb3450a47d384fe) (w 0x1f4e3e9827f05d6 0x1efa3f0c143107d 0x209a3dfc3250fa6 0x83c7058e851d3a)))) (q (q (q (w 0x50440e47d38436 0x32a250ac83f110e 0x374c3df4e118b2a 0x18ac1928e110986) (w 0x6b460b43258496 0x2fc13787bf85da 0x92c19282810c56 0x140c25c8ae49ba7)) (q (w 0x209c71588b912e6 0x6047078e8510d2 0x8944f983bb1ba6 0x18ac05f826f02de) (w 0xa0470f8239131a 0x36a572c24b064a 0x6c68e8431013a 0x6b40cc80050052))) (q (q (w 0x18ac14080bf04de 0x2e345728e1105da 0x18ac1928281158a 0x6b4122401b8496) (w 0x666176809d9502 0x3b8c3e942458c56 0x27cc63788d7104e 0x2634192c21b03d6)) (q (w 0x916125801b048a 0x207416d8e05126d 0x26944ce890b132e 0x6c4c6820f048a) (w 0xb6c637424585da 0x20f421589da8fa7 0x1f3c31f8a610bd6 0x23944c689f3139e))))) (q (q (q (q (w 0x2b9653189da958b 0x29841408503158a 0x23944f9827f0fa6 0x263412282730036) (w 0x1f4c53089bf1382 0x263400d88e513e6 0x91413f828104e6 0x916122827f1c1e)) (q (w 0x2a7c3e9c32505d9 0x2d0c6b149bf8036 0xac4b34a618aae 0x1ec4015896f14c2) (w 0x29864f988e5139e 0x26fc53087d31001 0xb0c16c47d38036 0x21fa4dfc1cb0e3e))) (q (q (w 0x298640a88370282 0x83c4df8e0b1001 0xbb445385c30c56 0x273c3748b050fb6) (w 0x262416d83dd0e0a 0x92c3e989911206 0x91400d88e513e6 0x18c460c868c8fa7)) (q (w 0xb660e582d8937f 0xafc7058ac59002 0x26fc2d687bd05d2 0x155c30389030c56) (w 0xafc56249bf841e 0x1f8c37482e91356 0x18ac10789bf0fce 0xbb430389891206)))) (q (q (q (w 0x92c3e986071322 0x1f4e00d88e513e6 0x1f9e4c586070649 0x1f9c400802b12d1) (w 0x1f4e00d87d305da 0x1ec46b18e3f12dd 0x58c38647e7939e 0x35a438f842d084e)) (q (w 0x26444818989106e 0x2c2c3f388a712e2 0x2e2452887b10fb6 0x2a7c0158705139e) (w 0x27cc12a83251002 0x9142e1801b11ca 0x1f4c107828104e6 0x2004015896482c7))) (q (q (w 0x58e0b186071c16 0x6c3e9827f18dd 0x2c9c25788a2848b 0x306c3ed82eb057e) (w 0x91416d89cf18a2 0x9cc00d88e513e6 0x140c0b187d304fe 0x3144215896682c7)) (q (w 0x58c482883905b6 0xa04139801b11ca 0x298c4b741638fa6 0x58c48682db18a2) (w 0xa04139801b11ca 0x1f4c13f8d890fa6 0x58c3038d8882c7 0x9fc41387d304fe)))))) (q (q (q (q (q (w 0x83c56241638fa6 0xba41768d99057e 0x242c16d87050c56 0xc9613f8e0e848b) (w 0x265c472824b048a 0x1ef426e8ebc848b 0x83c40082d90f52 0xba41768d99057e)) (q (w 0x155c485824b0c56 0x25b216cc9a5133a 0xb62213c8010056 0x263c4cb8245064a) (w 0x6c4f988e502c6 0x373c77c85aa82c7 0x140c4d689af0c7e 0x204c3748ba4848b))) (q (q (w 0x16542bd8e0707ba 0x86c0ff8c6f1b12 0xbb4540820f013a 0x18ac00d8163131a) (w 0x10ac41241ff8496 0x263409b82db0f16 0xb6c4ed42d9952a 0x9cc00d82d911fa)) (q (w 0xb660ff827f0502 0x9fc16c857b1b11 0x36a404e41ff83fe 0x6c125862b05da) (w 0x10b613f882685b3 0x22f20ffc1ff05b2 0x276176809d0436 0x9cc1408ae50c85)))) (q (q (q (w 0xb6c5de87cf013a 0x380448689a30af6 0x26340ff899f1322 0x27600d824b0c56) (w 0xf743748e091b9d 0x83c01586070a06 0x20046868a6105da 0x2fc74c826e83ff)) (q (w 0x50440c42d98c56 0x7fc6aa44dd9076 0x200401582ed05b2 0xac1258ced0bfa) (w 0x58c04e8cf71002 0x2004015896f0036 0x2760b1809d19ee 0x18ac1928d990331))) (q (q (w 0x6e04e801b0496 0x27400d8cf7084d 0x3814439401b82c6 0x27644088b30ff6) (w 0xb1430287dd098d 0x25bc42a896b11fa 0xb1473b4163952a 0x6664b7885511fa)) (q (w 0x58c0cc85931a4d 0x66610b8b1482c7 0x3a220ffc27f1a99 0x18ac11c8679195e) (w 0x19dc22e432598aa 0x2b241a384c7878a 0x155c3978b0708d2 0x21e44b382c501ca))))) (q (q (q (q (w 0x16a2386c85511fa 0x22cc3fd88730736 0x104a2d4cd671102 0x303413285df09e2) (w 0x181474543e187c2 0x3acc015896b1cee 0xeec400802b12d2 0xafc00d8b951862)) (q (w 0x13c600d8e7305d2 0x222444286050139 0xa043fc809d9106 0x2e5427888011d66) (w 0x3d140b144f18036 0x13c44008a9f0056 0x58e00d824b0c56 0x13c64b7870d12d1))) (q (q (w 0x30b41e2867707c1 0x13c21f0cc550c56 0x315419288010056 0x58e00d824b02c6) (w 0xbac10382af05a9 0x63c50685970a76 0x58e00d824b02c6 0x25a440786051c09)) (q (w 0xb564b589671252 0x21040a0c141103d 0x308c04e82d509e3 0xac75982eb041e) (w 0xc941668b951002 0x2760b1801b0496 0x39ca0b1ca510ea9 0x274400802b0bfa)))) (q (q (q (w 0x16a444142d58036 0x17f646a88fc8b53 0xca42d484f109ba 0xbb460b820f02d6) (w 0xc2a194c80118aa 0xac2fe470d989a 0x1cbe400801b18aa 0xafc2ab80f31dd9)) (q (w 0x85c1758817101a 0x1cbc107873110a2 0xac19485a907c2 0x200400d8c550496) (w 0xca42d4828109e2 0x6c62a824b0056 0xa042d484dd1002 0x3154400802b0652))) (q (q (w 0x27416a824b0036 0x9fc10d8d32813b 0x151c29d820685ab 0xb540b98a0d097e) (w 0xca61258597031e 0x386a1f0c09d0036 0xf84192c4c1064a 0x92c04e82d502e6)) (q (w 0xca404ec4270036 0xb546fe83250036 0x6c04e818f0b2e 0x2fd400dc24b0c56) (w 0x40bf409d9002 0x55c37f82350e16 0x132c2678c368003 0x79c12481a10002)))))))) (q (q (q (q (q (q (w 0x1d541c98b4f03ee 0x160c49740018396 0x8d613f8b0882ff 0x274125c1eb0c89) (w 0x9fc4a5401b8036 0x6c04ec2cf05d2 0xc964fe888085ab 0x2552194c2250725)) (q (w 0x17821f0c9030cd6 0x1a8471684d71172 0x51c5ba44278cda 0xb6473e41478ff2) (w 0x2004052802b05da 0x2941408e8c814b 0x15ec4b240a59002 0x70415042d992d2))) (q (q (w 0x107445144dd857e 0x21ba278c89b1c1e 0x1994434453b9432 0x19944b5454798de) (w 0x166448545a991fa 0x31441398a288b33 0x1c2e10d82ec8dff 0x383c4fa85470dfd)) (q (w 0x362416a8c6f05b6 0x2944eb88a3104e 0xe5c35b46ff8036 0x3efc35bc9cf1d1e) (w 0xb6c4fa86ff19ee 0x140c2bd82d518de 0x228c70788271b12 0x275c27880a513ae)))) (q (q (q (w 0x19a44b346ff814a 0x140c35b472f91fa 0x383c41382db0c0e 0x31bc4518fbf1b12) (w 0x2ba44f982d513ae 0x6c05286ff0c56 0xc340b78aaa8d6f 0x2fc140841104de)) (q (w 0x604413478b8c56 0x2fc140826f0f7b 0x1e2a05fc62b1382 0x181c41287ef165a) (w 0x3624707842b05b6 0x275c4518fbf18de 0xb5435b8415017e 0x1bfc3158ae913e6))) (q (q (w 0x21da05fc01b014a 0x2fa16acaf51d2e 0x92c400802b1cde 0x8d40b940bf817e) (w 0x165c3848c7d097e 0x2fc3148cad014a 0x87c5bf42358036 0x1446ab84d5014a)) (q (w 0x8d42c78c110e12 0xada028c01b017e 0x1e22052c26b03f2 0x28f211ac50313be) (w 0x2cfc5a4424b8476 0x25fa314c2390c4a 0xf042f1462b9ebe 0x1bfe24284608d6f))))) (q (q (q (q (w 0x1e26483866b12b1 0x3c4a3c5c8b51815 0x2d1c18547d3876a 0x1fe60c082068fcf) (w 0x3b9a44dc591043a 0x161c47b48b58d3a 0x24c5d348d59206 0xcd419c80dc9297)) (q (w 0x5fe0bf8988866b 0xce66fc865f1cbd 0x5fc2c085871261 0x21fc2c0888082ff) (w 0x23c04885e6931b 0x26b632f89389347 0x26fe043847b00da 0x270644084a110e5))) (q (q (w 0x122a37fc6710dfd 0xd9c4e849db96a2 0x17c42f784b516f2 0x274c507877d1512) (w 0x11b430389cf1712 0x277e0da8e8686cf 0x10424fec20b041a 0x17e435b4a0d8052)) (q (w 0x286620384668d6f 0x330a514c35b08b9 0x28a45b44a3d998e 0x1d1c0e281669453) (w 0x7da0e2c90f1262 0x2eac6a64a6394a2 0x2a7e0e58534952b 0x31e2562ca9d1e0d)))) (q (q (q (w 0x19d45a88bc71666 0x66602f819895cb 0x37f2583c4231059 0x28e20adc15b02d2) (w 0x6b464e4b099a7a 0xb5e6ce851105ae 0x326258ac16f122d 0x572599c6bd0c32)) (q (w 0xbdc5f84b3f83b6 0x2d3e30588ea968f 0x267a3c5c78b0941 0x257a5bac6d10d96) (w 0x2e564cc89390942 0x2e96797857d1325 0x2e9e36586cd1339 0x21dc4398b611101))) (q (q (w 0x1274079844a9757 0x2fc67cf8baa977b 0x2fd649b8607125d 0x302a606c3a91915) (w 0x1b045428a1f1866 0x304624e834d0cae 0x39f260bc86b1251 0x175c4514c199292)) (q (w 0x30ce1108b871863 0x1afc60685730b7a 0x293a626c6750cda 0x3cc3c54caf80da) (w 0x2ff65fe8b268f17 0x155c3d887db0b5e 0x2f0450f8e091987 0x259c75188790d9a)))))) (q (q (q (q (q (w 0x331e5d28969129e 0x330a0bdc17b1105 0x5ec608c3971822 0x331c03e83bd0d9e) (w 0x188c2348c17174a 0x51440f4cc38cea 0x1d163a2896e99db 0x31363368c4d1986)) (q (w 0x182c4818b711215 0x16f2661c9010c2a 0x30342b98c6f0442 0x19b462686750d7e) (w 0x30444834c0d8cf2 0x24343678583181a 0x23f447d88f7120a 0x19b43118469189a))) (q (q (w 0x592606c6790cea 0x2a243ed8b89164e 0x2c9a608c49d143e 0x1f6c29984a1052e) (w 0x27a44e78b050ec2 0x155c36682db07ba 0x30cc5634c4d893a 0x19b435f848b06ea)) (q (w 0x331c4944d0d87be 0x19b42348d0d12de 0x265a663cc0d0cea 0x12740288b4f969e) (w 0x34366868c0c9a3b 0x349e4ac8f0b1105 0x287c1a68b410941 0x2ff45954b418f42)))) (q (q (q (w 0x1e0c3bf86e914b6 0x12740bd8397096a 0x20e421b8d1c8eff 0x22044c981430fd2) (w 0x195c36084690efe 0x28823bfc2db082a 0x267c444834d072e 0x21ac3bf899912be)) (q (w 0x11a46638d0d094e 0x105433a866d0cae 0x3e23bfc49d181a 0xe6470b805900ae) (w 0x1744024057893a 0x343448388fd112a 0x23dc482834d10de 0x303420a877f11f6))) (q (q (w 0x16633c867508d2 0x127416d8f651cc5 0x1dfe2c886c881f3 0x122a3c1c4d31bad) (w 0x2d8a44ac2ff0602 0x18545d54a218756 0x7da5fec87f10da 0x12740bc86150e2e)) (q (w 0x612b80008e2f 0x3164260837913b5 0x16346f385be84af 0x26e61ba89b893b7) (w 0x3cc5de8a250549 0x30363038be8944b 0x163c6da845b0d91 0xeac5e34cc790fa))))) (q (q (w 0x331c2618bf116a2 0x322a5f8c2db08d2 0x2ff2645cb7117ca 0x2e4c40083ab0056) (w 0x2e1c4dc86c70b22 0x322c2618b510916 0x11a443c887d17e2 0x225416d80590c46)) (w 0xcc7893a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,148933932368472108309282357300759862700791344483356254102953844750),(1,14794586003383372562438),(4,15302197383),(6,15302197387),(7,15302197395),(8,80273610948624),(12,14966702233),(13,9298276027915274551390),(16,1049465169229701263),(19,14564253847),(21,824229107063308335),(25,133055538217083),(28,130873156444485369979027470),(33,1071953480082833547),(34,9224444022773874024587),(37,15906463915),(40,1117014765660536926),(43,249938520969060116604058322231614664564951613096214545),(44,1130537111965614295),(53,138554169581598),(56,1425551),(57,139100771664026),(62,15704342625),(65,1117012566570098778),(67,138550948356126),(70,16913465473),(77,6936682921528885657740),(78,16980074679),(82,5071211524238659446016150471057583),(95,9150621010532305469534),(96,1022435325195247754),(100,138548666663009),(124,22838706405730508194267023038320849756688445038618),(126,1825580289944514897476308764278790),(128,8966117539901095518355),(134,981886983549706264),(135,119859250954395),(136,1139547611231699122),(150,16912711804),(155,102264782725178),(160,138546786852889),(163,1278104),(164,136349912072312),(173,5030646720749273539746773452537990),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,15975362285431414972430),(178,1117024661198004336),(179,14905419600110310195234),(180,92918531571846),(182,194621209362531),(185,74962256293718160435437736),(189,16107044961),(191,15705358447),(195,174244845044907583000300691366315278336047),(196,174245343525700793161555290896516671832126),(198,8781474434036232470663),(202,819750800968704134),(203,1035927981531660455),(204,37783101309046414865981457),(205,1035927981732978822),(206,1035927981531652230),(210,119853277724703),(211,7627097171416302116710106792591401),(222,1053910490579599466),(226,318520912491861261575245903116432449011746),(230,1026943322936500392),(231,10994520702001000833034),(232,10994736874783114616842),(233,136901748301977),(238,16980582641),(239,128655344124075),(240,128654538793098),(241,128655344099466),(255,1089998115900416169),(276,102265051160634),(281,8486484108109022879815),(282,500937519657846342572961200479163984388144),(287,102266796662930),(288,133053390700723),(289,133053122240658),(290,281390221735513029236833419984574220537268794739327023),(293,1094492919300546707),(297,127243722429311588778786836),(299,623997346740450161055248392410),(300,1121531562716487833),(302,11437499272096421175318),(312,42041764588987667735089987091682361494),(322,1035927980054863896),(329,136352059801752),(336,11585104750433446281258),(337,11585104750433446281242),(338,11585104750433446215706),(339,11585104749883086422042),(355,1089990966792642584),(362,119857236893723),(363,41875732796355505153148510329858605230),(364,131956831281248),(365,516155),(375,12617851047),(380,12027736546106740891654),(381,619044377583702044082964185300),(382,282280555275775397087943393298),(397,12027664488512367419398),(398,12027736546106405347334),(400,12550799517),(402,747786512751789624077268008974),(404,94907281256061970101428255),(410,7416487435122425118868),(412,9298194943326745714759),(413,1094495120404390089),(414,1085498367919333552),(416,12322934001327489499150),(424,126454307012705),(426,12175256455500821782538),(427,8855491099955487432747),(432,16912679036),(435,6428518516108686153648060752024030479963525307453569669283866),(438,100949364644907249755070534),(446,981886985562972214),(457,94904624852840169098043423),(458,136904768684215),(462,111225787599531549473382477),(467,1966289),(468,1745105),(470,2028466291749516060052333485178886),(472,73450729886136926427553966),(473,85768417165343),(477,138554707361915),(478,14630527066),(479,12470512453668838203410),(484,131953073061937),(486,73148535482366097423524041),(493,138554908754131),(494,128150749096656005726191675),(496,1035947773545898086),(510,14631108698),(511,7505115550093248009750285254524978),(516,1035950524270952538),(525,119989577382464785461379138),(531,9335160520962093842600),(534,131953811972208),(540,1121521666105114777),(542,136354006221005),(547,138553095839760),(554,9335174031210683580598),(557,9298276039463167320232),(572,122408351372412926619615298),(573,102258474082319),(575,1026942225773822109),(583,138553297944732),(584,309519165923820841466545766479),(586,1099011914909573335),(587,309520677413163774677482979388),(588,100949106403997718168330257),(589,12987052816778924777545),(590,95),(591,6774904233075336800979828582506510),(592,12765628834750780792858),(593,12765628834200420605963),(594,4605259070534863879754041146115675686640828450),(595,138554572284001),(596,1427413770109361527243751217473391537794039839),(598,1117021358435156071),(605,194620672491619),(606,194621209395299),(607,16242262243),(609,15705358563),(610,70730720759141332610760839),(611,8966117539901095993546),(612,1085498363892588712),(622,11585406552635603378226),(623,125356741959815),(632,136353804517465),(633,138554706821243),(637,1121531559495000232),(646,297137347494716228791800496162),(647,104576031436796394391986205),(651,9187573052624927908041),(658,1080992019110232232),(659,1135039055748030576),(660,1117024664621220008),(662,1278049),(668,13577312604388730871887),(669,133053390217246),(673,10470228065),(675,133053390585979),(678,8781713157805858963626),(685,111230473072524620821037086),(689,2515288693821595292415957181939761),(690,307042983687456028022492430370),(695,138554573168874),(696,131957302051020),(697,138554371817693),(698,138554573168844),(716,1117010367815032890),(718,309521584070648515997811310680),(719,1026942225639629000),(720,136349643120727),(724,133053390217312),(729,132502963740840),(730,132507057856700),(740,916112505662633731795905634391),(747,11275083807),(758,4505254168279410255556399132841752717999538210),(761,132506990731433),(765,62478746433754701144252858047463768120),(766,70729023199263308944637999),(767,21270183533376267487242149000875835442),(768,138555110105300),(788,73450729886136376067539078),(789,133056612311163),(796,1053928081825996831),(802,16174735406),(803,163354646046384696539016463816118745096239),(805,5071218968503064172673080587862166),(834,302093943871829718097587798078),(841,129204831051806),(847,133056611958907),(851,8412719703144071921750),(859,76473782570681263502041266),(860,76171182144862937689841834),(861,128150859795137595272052798),(875,14351864145614343323654),(876,264937908971150434294726705166),(877,14499438098204019736582),(878,14647012050793696149510),(879,14315123789751604543522),(880,14942159955973048975366),(881,15089733908562725388294),(882,15089887040847405711394),(883,101251891319779729364008998),(884,3481969),(885,3514655),(886,3547451),(887,21270183513565901537836806884918157372),(889,104877783118695159373676558),(891,128655343706142),(892,3547423),(895,9335052420824926757018),(896,14647165183078376472610),(897,14794739135668052885538),(898,130568711434366853621465150),(899,3187043),(900,1139544312361238711),(901,12349464745),(902,4990044759713423815276348451733708),(903,3350827),(904,1126003273485344795),(907,2596450519886259794987226644168718),(909,21269940117222110271070761202089246734),(911,34714767716475112885402438281566097306805923577890),(912,3187015),(914,2393596696664114799487050347364366),(915,1139543212648317098),(916,76171551088753261007356074),(917,3547447),(919,128655343706208),(920,1080966169043017775),(923,62478746433753490595119764931848126520),(924,13872496542762679066649),(926,3350845),(927,12416393335),(928,21270122678717397669908921531949793302),(929,2028448957264014187361744988487686),(930,2064508),(931,14942313105852063088706),(932,15052993570294320398402),(933,139104597409979),(936,10469769247),(938,11142315338119512449038),(939,3023183),(942,3481935),(943,3514703),(944,3514715),(947,3383639),(948,3449175),(950,3514711),(952,1085498367919587497),(953,1135043457754038391),(955,8670969634171383144587),(957,80273610948638),(959,1126035162947895471),(960,14020088512500852293692),(961,9224444022774075965644),(962,1099011914909311159),(963,2596450522304369832751454587600922),(964,1080983769819603056),(965,264946977058590268120166260767),(968,3383655),(970,2941263),(971,3481959),(975,102816686669981),(976,3383659),(977,2973999),(978,2974043),(981,1058448728514674830),(982,109411771653779054783848495),(983,102261091418143),(985,916113412504594915006008148018),(987,16980074664),(988,1040456869993603239),(989,119861331779735),(990,1080964527628279920),(991,131953744789671),(992,1360506089663693382950563239635904559797583910),(993,3449203),(997,12215189558),(998,1080944184179867760),(1000,174244844984052921713000847470588403867679),(1001,7504793646388258601357863297933362),(1002,100954456558775988602462255),(1003,136901480038566),(1004,1053922586415644778),(1006,115154907234280331643961406),(1007,21270183535852147602715405446500024382),(1008,1116976278525452319),(1011,5132063720829920483788770913157320),(1012,302093037066712479041694851134),(1013,3383667),(1014,124524082349806706056069180),(1015,126941933975522966097346622),(1016,136355885326525),(1017,316947410474810426097557692478),(1018,13577348635934796931113),(1020,8781474434586324058281),(1023,139100771786905),(1024,1425454),(1040,1139543212648358057),(1042,11275534360),(1043,16107503728),(1047,963870386016215063),(1059,8523422686684984516783),(1064,131946630225967),(1072,16175095985),(1076,16241721458),(1077,794702),(1093,783706608773414958),(1094,156),(1095,12550848575),(1097,837749804301860922),(1098,138553297944777),(1100,80273610948686),(1101,1085468127255675049),(1103,133056611442718),(1105,1376352),(1106,316949526353235657380768178207),(1108,684613670324084766),(1110,5132051340522759500811255714250940),(1112,100949254004974105169363023),(1113,131944684052510),(1114,626470506440711321818253205680),(1116,15302287528),(1118,16912810108),(1119,12215238719),(1120,102266258841655),(1123,316948317316762585062955171887),(1127,1058442130840731787),(1128,128654538301536),(1129,139104060407995),(1130,126456320352314),(1131,138550344384558),(1135,1058468522609672330),(1138,138554170097787),(1139,16443138216),(1148,16108011631),(1156,11585037196439035723823),(1163,11437499272096421175334),(1167,1099011913835569335),(1184,14315123807345938333762),(1185,15368724511),(1188,1245281),(1189,1108001519159402643),(1190,1135024762164027481),(1197,1376272),(1222,128658296397854),(1226,316947410733078338533331492890),(1233,9224480055968939597971),(1235,95665095704625),(1236,12322934001327489499206),(1237,911194599560818370585962684529),(1238,138546720129083),(1239,13208400242012188368931),(1240,125359158403281),(1241,108203325463028289376108614),(1242,131956831797359),(1243,747749031476021552104815714321),(1244,1085498366912733360),(1245,2941231),(1246,1117019159009239136),(1247,1135009368933523471),(1248,12766200791903456444442),(1249,3449209),(1250,837722313356206107),(1251,1094503917638443206),(1252,1026940026482163865),(1253,134706416558269),(1254,8486484160886587252763),(1255,124826313791197365041610814),(1256,2454431560583041301546289728946210),(1257,21270122686147456569133365357963624504),(1258,131947905556510),(1259,12282355881),(1260,9076622340864785834134),(1261,9187564045424129343518),(1262,5030646720749273539747878333382854),(1263,125356742156459),(1264,136904701575337),(1265,747749032988717620942231429162),(1266,3023151),(1267,8855419025868775497821),(1268,129359785614752224446758974),(1269,2482463),(1270,609135416291447883923727786119),(1271,128657491705979),(1272,126458199482487),(1273,131957100691567),(1274,136354878636151),(1275,136353804632183),(1276,136354878374007),(1277,747749033136291575730931097614),(1278,8781677101517358022798),(1279,1094477525801844870),(1280,75566497648920365718945963),(1281,1139543212648366288),(1282,1121523864993988761),(1283,76473782584193713530618034),(1284,76473782548160517928403146),(1285,103914385932346),(1286,74357129233564149505769607),(1287,21270122686147456347745414875684782136),(1288,3514721),(1289,101252260308712096134840382),(1290,16644243576),(1291,16174743721),(1292,619037123106321038637456900247),(1293,3449143),(1294,136353804386393),(1295,3383643),(1296,522448479864220483856026386494),(1297,138553096355963),(1298,302085178237160673120295927839),(1299,3416379),(1300,75566497802060897743159435),(1301,104879037781068981967093852),(1302,1134987379708313724),(1303,80273610948704),(1304,138550948855964),(1305,9224444022773874532522),(1306,2535581007851665260734022372622370),(1307,1427417854162601737379724709659090767651135550),(1308,1094495120471548102),(1309,3481903),(1310,614092617278964055144870387910),(1311,567643165294171455864021997211713983176735),(1312,119859250683934),(1313,139105000005852),(1314,9298212923638247186507),(1315,619035913036677177452705054866),(1316,86744781268204455561838614),(1317,136351656632398),(1318,2072760),(1319,316949526095008244352936173582),(1320,3547439),(1321,2810191),(1322,1139536064883155144),(1323,1117010367546597430),(1324,2596440612436530882431597146218518),(1325,3416445),(1326,9298240006267967332527),(1327,131957099716638),(1328,15436284006),(1329,130870278536228842502406158),(1330,995415378108162204),(1331,102816753590396),(1332,139105000005820),(1333,15906201768),(1334,1819518574713471015),(1335,136351656632350),(1336,16107036702),(1337,8228094636420488282251),(1338,1139547611231617208),(1339,1139548157229023386),(1340,1004406083547447435),(1341,1062978718233223343),(1342,136351656632416),(1343,132503769120943),(1344,9076888057641853968550),(1345,1139545961628680411),(1346,3383631),(1347,75566497644411818020651146),(1348,3416411),(1349,1035947769452257382),(1350,138550948724859),(1351,1139547611231748312),(1352,16644055165),(1353,16644055070),(1354,73148793777319922036564137),(1355,9076883578782177681577),(1356,136351656714294),(1357,136353804517495),(1358,83568722632727),(1359,896305464738879200474060775471),(1360,104577802436819111333552210),(1361,15435948062),(1362,8929260079443331440723),(1363,15704383518),(1364,1135044007845879985),(1365,886401642488316187993707167782),(1366,1053905541636317214),(1367,16174735529),(1368,8080597228530393317516),(1369,136354877939814),(1370,1126035163082170578),(1371,15435948128),(1372,131957099716711),(1373,1071957328373555342),(1374,133056343752823),(1375,1035930179346415643),(1376,16644964481),(1377,136905708314808),(1378,963870386016411671),(1379,8892402621749917253808),(1380,138553096110173),(1381,9224425995178608017555),(1382,119852807610383),(1383,125356205269127),(1384,8486484158686758821927),(1385,108505151017491535271346190),(1386,91282754799894084226244646),(1387,164713282278461703394822068178980731805706),(1388,7707939643711617422390579887194172),(1389,1107986675416760440),(1390,886400735498758529246915125295),(1391,1135043453391888414),(1392,3416435),(1393,747749033136291575730863915022),(1394,343045836914249777464876126942823993549000),(1395,1026919133210861714),(1396,1139545961427353775),(1397,16242229475),(1398,114852565098911132447154205),(1399,9224444022773874122891),(1400,11693407061300033534041611143051226148220823076926),(1401,1085498367919358128),(1402,85768014356507),(1403,1139544862318485724),(1404,916112505662629218849355423799),(1405,1080992019110232231),(1406,7969961814928823361671),(1407,52779712503823),(1408,1139548157295632477),(1409,8191345281055680061587),(1410,3481963),(1411,684613669787197518),(1412,601708682971479263127449272524),(1413,3416427),(1414,9335174031210213818536),(1415,132503769112745),(1416,1139548159443050557),(1417,104576031414278396255133725),(1418,11437733490063571353655),(1419,8781695141208057757735),(1420,5132066198221340778486247305060504),(1421,16106922065),(1422,9335137998015013798062),(1423,1135040155125456974),(1424,1139548161054572731),(1425,61149619874772371525765829904198123600),(1426,7416487435123968778406),(1427,14020088508102268911676),(1428,1094495120404332698),(1429,13577366650333239574576),(1430,3449191),(1431,8966144560948835467414),(1432,614091106047893552814687387848),(1433,9187591041181961076906),(1434,113643749955257344492765209),(1435,616568497505117774933978185928),(1436,9187586552975295127721),(1437,128452869835063674763034666),(1438,8781713157805590528187),(1439,1058448728246075526),(1440,68623870008747381030381629489797374011),(1441,1507377),(1442,2028404386284037923462673126735878),(1443,32040297801453765893636102),(1444,1094477526070509718),(1445,8966117521756737847450),(1446,9335137998015148269772),(1447,1117021362663121002),(1448,9224480055968940138709),(1449,74357904041855093361516698),(1450,1121531563521802409),(1451,9076798001593970139286),(1452,264948790484262715057731133471),(1453,1094498968359362743),(1454,309521584070634995852476137528),(1455,21270122678717397670044048764036431898),(1456,316948317316753594907674402878),(1457,309520677191744295698673778750),(1458,2028466290842674116885172300431366),(1459,9076870067984033980582),(1460,75566497802060897743159500),(1461,13356005721448725102666),(1462,9187564047074940551344),(1463,12765709898993713274909),(1464,623997044324487282064988283088),(1465,623996742277540353190837838007),(1466,138554572284025),(1467,1139544862452711644),(1468,12765709902292852490266),(1469,9335124487216131956941),(1470,1126002722589614234),(1471,1071982067452338344),(1472,1376286),(1473,9224480055968940073138),(1474,16980050077),(1475,16174686238),(1476,125733008155908336922640446),(1477,609136020532996765652469596294),(1478,12550865053),(1479,11437373169657520209951),(1480,2596450522304369832750904227741722),(1481,74357424408491479600349384),(1482,104581381609640741120475162),(1483,21270122686145037905733796470563684377),(1484,9076798002144061571207),(1485,466993),(1486,15637807273),(1487,130870573684138420438614038),(1488,74357424237336549335089320),(1489,13208413754460270772294),(1490,131957099716687),(1491,136355549028477),(1492,9187550532427432263849),(1493,579421829565624924151524868126),(1494,16711622686),(1495,2535603292889062664220725840937040),(1496,74357719601440902302318792),(1497,124524082223690521716129872),(1498,1121530463808970968),(1499,136901479940246),(1500,1139547611231781084),(1501,129208119345182),(1502,104576584816600607743238175),(1503,1094503917571219669),(1504,12765561280205473407007),(1505,8670987630975357599883),(1506,60152638020808608935587475826384986186),(1507,623997346814250652546679603410),(1508,1108019115171078366),(1509,1126035162948002014),(1510,1139548160517701789),(1511,614091105974102072920221810888),(1512,1139544312226996437),(1513,75566645439072129009795276),(1514,1126002723126485146),(1515,128105722544297),(1516,1126033513680527582),(1517,1004403884255756423),(1518,136905573990583),(1519,134702188167317),(1520,76171219038350535755956428),(1521,109714741046014500357783614),(1522,9187573055923462799573),(1523,16617114724944771795730637837180223498),(1524,104879037767555983658958910),(1525,104576695564619044209549341),(1526,41875611087041695966602178139214209178),(1527,76473745663680668939780273),(1528,2810234218592837398103559755301672088299331614),(1529,1126035162545242287),(1530,136354877857870),(1531,623997346814250652546679644370),(1532,516126),(1533,9224371956933028634651),(1534,4746653365565734514481566038081566),(1535,316947410622438421332469669935),(1536,139100771729578),(1537,12617908281),(1538,8781442908838840983698),(1539,12483739711),(1540,2028466291749552967052931537059858),(1541,12322906976431257542726),(1542,859169077391832128933677744190),(1543,626473226634530962869478703308),(1544,3869516891933580275057977069467749553571086396),(1545,131948912320537),(1546,13577366650333038239821),(1547,78),(1548,152),(1549,309520677302469803284835729470),(1550,111225787599529900205940815),(1551,12618090910408166268998),(1552,1126003273485410331),(1553,12617965721),(1554,1540145),(1555,856691383371008017142481829967),(1556,69518842685763405895426071),(1557,1139536064882999453),(1558,133606636478679),(1559,8597155617034575487126),(1560,1376287),(1561,1974449),(1562,1085494518957662409),(1563,13355929156955920621615),(1564,1085498367919333575),(1565,623996742166823858302160109778),(1566,66800715464475091397607563),(1567,9187564047074403483817),(1568,1139544311555875029),(1569,11437373169657520111647),(1570,499769),(1571,9076626847211648532614),(1572,127243907148985244444270679),(1573,55501962291568291390370549320192196678),(1574,170161456581009092627932749756731182628923),(1575,139100838912153),(1576,21270122686147456458421375718314721336),(1577,1126033513479200990),(1578,133606435250398),(1579,9076870067985174831270),(1580,8966180598543021744346),(1581,8523395679932774531207),(1582,75566792792319196128297106),(1583,626472017708697830293858042057),(1584,1094498968963571890),(1585,9298140900131283918875),(1586,9224218816400803995787),(1587,1058449279075721355),(1588,1071984816164249742),(1589,136128068501605072126751667825461470355474),(1590,16711606448),(1591,12483625018),(1592,123315045737123898500644930),(1593,108203325463027739284398121),(1594,846779545961029779),(1595,1094477526137757862),(1596,623997346519066714172261376202),(1597,6936818044912077586578),(1598,1139545961628680379),(1599,136901815623856),(1600,609138438975003871658447847592),(1601,1121531563520761913),(1602,1126036811812757726),(1603,1117027411990913211),(1604,1121521666105204940),(1605,41875732788927864769848763642302644440),(1606,16711549081),(1607,1108018015256690907),(1608,1121525515335483611),(1609,1117019163908300858),(1610,9224493566767822160050),(1611,1121531562716496025),(1612,9224462011331243327658),(1613,9224462037722743783594),(1614,76171514199768713148104873),(1615,21270122678719211833617790445988495422),(1616,9076870067983294996579),(1617,1139547610694869214),(1618,1121523315305275561),(1619,12322888959833724805134),(1620,1108016365989249211),(1621,9224493566767822201045),(1622,1139545961427427550),(1623,2596450517770307645829492548952095),(1624,9298285046659536052402),(1625,76473745663678469782593736),(1626,76473745663674071132086487),(1627,1139547611231748280),(1628,9224466514930870706330),(1629,73450582456316567458594962),(1630,8966117537701804040339),(1631,11585118260682304167978),(1632,9224480055968939286579),(1633,5111763977949471345314580104953911),(1634,124524082331790108523298904),(1635,343045006045318075210354474590743592132638),(1636,12618090910408166268950),(1637,29922832695026112912244742),(1638,75566829690313690879967366),(1639,12765583798204147130397),(1640,138548935098399),(1641,70729023428980979499384970),(1642,2974031),(1643,2596450522304369832751454587535386),(1644,596759038582136555363808968904),(1645,138554908754137),(1646,9298280544713001730231),(1647,1117024664621359281),(1648,2535600817311215543840439949131810),(1649,104575551798932480008347677),(1650,76473745573595479300038825),(1651,9224430485583491883162),(1652,2535600816102142132265419658395682),(1653,837769594638655542),(1654,138546787393567),(1655,123615100291544634567647238),(1656,122407096840658888262115334),(1657,1126020315916615837),(1658,109416531346112680586731562),(1659,1094503916966961327),(1660,1490998),(1661,1974335),(1662,1085498367650955439),(1663,9224480055968940105941),(1664,12617969311018801094687),(1665,74357719601440902301999273),(1666,8670987650769452613770),(1667,9113750042584395628682),(1668,11812544665),(1669,1049465169229701254),(1671,10201333791),(1672,517287686287244295162772619581169108484176),(1673,1040428282691272873),(1674,75566645222872955261149354),(1675,9335137971074227364009),(1676,888879638002563292213115723846),(1677,824257146489102432),(1678,9150639024927123890282),(1679,130870278536229392593797134),(1680,14027415752),(1681,5071166968674295379304952085299338),(1682,98416425255046),(1683,856727050777944906106353082427),(1684,619044377546731985943639015570),(1685,940873120095352198417707663405),(1686,74357424408490929508499590),(1687,1139547611231781052),(1688,111225898279992691517685777),(1689,1040432681274704047),(1690,71939498770590350747713670),(1691,609138438938087850119729102982),(1692,1053944573828915243),(1693,619041959399944847107890200714),(1694,8523422700980582056135),(1695,1139544312361238743),(1696,11437526291494759424041),(1697,111829918476942290041921591),(1698,135255299653752),(1699,126035018231867612016033842),(1700,21270122678717397669908917133366345766),(1701,9298212957725321977899),(1703,13060772240176380764199),(1704,747749032103273901555815071761),(1705,1121531562515153048),(1708,9076870067985174356103),(1709,2089320948200596116642836349575182),(1710,1035927976296177703),(1711,75264709154593298808848550),(1712,616568497357498784695807533223),(1714,9298276039463032807607),(1715,385039),(1717,842274297401966763),(1718,76171551124786456609702066),(1719,2393596706639118028016075976294470),(1720,1085464278964977830),(1721,9298244511517399384240),(1722,74357719596934553090179206),(1723,74357904095905436588105894),(1724,8781704123665549222057),(1725,1090003066655006832),(1726,75566866831521262777811099),(1727,133056342974542),(1728,981886983817895994),(1729,15302197415),(1730,224308023312483),(1731,100949475365900790123339790),(1732,15436415078),(1733,8228076619823022727334),(1734,75566497802060347382907018),(1735,1126033513009365167),(1736,8670987648018593210506),(1737,119859250683982),(1738,232774409096600626406950325916674789081135),(1739,981884786002575423),(1741,16175194339),(1743,108202661326189092844003375),(1744,819711762869313590),(1745,6936818044912077586583),(1746,2028466291749516073564784185065478),(1747,9335178535360402374844),(1749,12550864926),(1750,12685107230),(1751,76171219038350535688585385),(1752,8781677101517425205418),(1753,74357719596934550540116103),(1754,9298244511517399376041),(1755,16711549097),(1756,1204367),(1757,1053911039865626654),(1758,111225640025575111036100625),(1759,8781704123664945242278),(1760,1071953480082710663),(1761,108202698242195238399959087),(1762,8781677101517894975663),(1763,76473782525637020488368316),(1764,111829881506892948957519927),(1765,623997044508990756547039002791),(1766,75566534695549045161828491),(1768,224308023345251),(1770,132503030210591),(1772,747786514375139103323181146126),(1773,133055537700894),(1774,1121528814205984944),(1775,247607957310063223079140941863),(1776,74962293209714411527602344),(1777,1139547607473193129),(1778,9335178535360469491900),(1780,16712081577),(1781,16712081438),(1782,309520677302469797786337919024),(1783,1126030764498788570),(1784,1135026959375114270),(1785,1094503917571219657),(1786,101717107916846),(1787,132507124932784),(1788,1135033558256771143),(1789,8781442908838572449926),(1790,614092617278964055144869986470),(1791,1094478076094898346),(1792,9298276032309361516649),(1793,75566645439072129009533102),(1795,1071982067519447182),(1796,7584088145),(1798,609133602681357536392710799494),(1799,16644374648),(1801,103371201321300480420937750),(1802,14630977626),(1803,826977195281765158035220733966),(1804,896305464738879200475201789994),(1805,74962256307231708298010799),(1806,132503500611645),(1808,21270102388880153671922322583323131918),(1809,422000315732401271932901431418968512651291),(1810,4192710258614144095408718211193115768867061794),(1813,1135043461780930677),(1814,1859752),(1815,827000165351966700951208149039),(1816,119858981978175),(1817,9150404784419448447030),(1818,103366442475689),(1819,136901815558313),(1820,930969599633477189230731780152),(1821,911198831170329092482744926255),(1822,1491007),(1823,1053911039865626720),(1824,71939498788608599427170450),(1825,139103590383803),(1826,16711647415),(1827,8781713157805590405290),(1828,103367622207080622914215958),(1830,1107986675684991111),(1831,16712016041),(1832,9224430507025579237546),(1834,72544183090806216125177899),(1835,62127843033105),(1836,12349415591),(1837,126449676247070),(1838,1040456870597681302),(1840,133053390217232),(1842,76171514222288910174060727),(1843,119859250683920),(1844,309521584070634995852744572988),(1845,127005338452137),(1846,71939166783244619765596315),(1847,16174735456),(1848,1126035162746544343),(1852,1121530463204991203),(1853,136904432885943),(1854,1245280),(1855,1094495120404078731),(1857,1139544860909068476),(1858,15704850538),(1859,15302221992),(1863,1376334),(1864,1035927975088218151),(1865,19608344260406571403115382104710758414),(1866,128658296397871),(1867,981870484633411611),(1871,15704383535),(1872,8486484121854260568154),(1873,119853948862539),(1875,102266795712559),(1876,12483043386),(1877,16643981409),(1878,767558489956276409755230191635),(1880,12618536781615085412374),(1881,516143),(1883,136905708314840),(1886,109412398870107956040917039),(1889,222109000056931),(1891,5030646720749273539746775398924430),(1892,123617129618052973334986786),(1893,4237642504635109554163058745624980222785298480),(1894,12349472829),(1895,128452869835063674763231274),(1897,1753174),(1898,20106601885204116591857456178595725346),(1899,4990069519723467428907654363594919),(1900,117570471193471488694116358),(1901,309520677302469799986300674090),(1902,619044377546731990343564542098),(1903,16174776495),(1906,117570471175457090184601610),(1909,1071953480082866191),(1911,59822521210100598451419113466395688998),(1914,95792390601553408898453790999291722044790856873164831),(1918,9335174031210683621558),(1920,122406174417886809864421391),(1921,116010960470195),(1922,1139543212648169648),(1924,9076888082933775646886),(1925,104576031414278396255363103),(1932,138554170359931),(1933,133055537717371),(1941,16308363294),(1942,7449870383),(1943,16107036779),(1945,138554707230843),(1946,104576695600647841765384221),(1947,15435948079),(1948,128651250065504),(1950,75264709141078649420980390),(1951,131950053400672),(1952,126456051982423),(1953,75264709168094750700929176),(1954,16107036719),(1956,136904567415000),(1957,1121531563521892568),(1959,4990062092083231716626004968849575),(1960,75565981279706136704139411),(1962,8634080632579617603758),(1963,1062978719978348712),(1964,1121531563521417305),(1966,1139536614773178524),(1968,1135026959375114256),(1969,579421829565624924151323582526),(1973,13872528070710259392600),(1975,9187586566722344911032),(1976,8043744286519219970071),(1977,136128068440738034159215693611858126782470),(1978,91280208662807758382612494),(1980,133056612221051),(1983,1135039059975954544),(1985,9187564038827596390553),(1987,9150639005139001606187),(1988,67404551261561588951695506),(1989,7969822193993452159111),(1990,1040455773703315625),(1994,8929228537758970462378),(1996,886400735498758529248056172582),(1997,1080992561818869838),(1998,126458199982199),(1999,136354877857822),(2003,9003105606939492958390),(2005,306066486847171128379578969159092235575586805357232150),(2006,126456051982451),(2007,128108406907051),(2014,7261394826717245441077138673819695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570697 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e2454484a1102d 0xa5451182db08d2 0x1912686c49d01e6 0x182c4018d4d8056) (w 0x5144048d0d103a 0x12742c78db51146 0x1444fc8b889a1b 0x2cc45de86c71512)) (q (w 0xc1c1ba83790756 0x130c5a8848b178e 0x16431184691a1a 0x225414a8a2305b6) (w 0x39bc4714d0d893a 0x12845448b890c2a 0x355624e896712ca 0x2d442458dd51371))) (q (q (w 0x36226abc6230986 0x2a245c48d638c2a 0xeac0158bbd1006 0x16445c98de91002) (w 0x35540a28d570d8e 0x343475b8c8b182e 0x188c2348cc701e6 0xa5451182db00b2)) (q (w 0x27ea663c49d112a 0x87c407880100ba 0x21e449482db041e 0x170428f88a293f7) (w 0x122c1ba837913f6 0x130c3bc8b5114a2 0x3a8c43c8c8b1782 0x1b3c548896312ce)))) (q (q (q (w 0x1643118469198e 0xdd41bc8bce93f7 0x35565c382ea998f 0x8842aa8b9d0b75) (w 0x355415f8b810d22 0x11a47cf8b8914b6 0x163414a8a2305b6 0x188c02c89fb04ae)) (q (w 0xea44ed4d55893a 0x35545c389b90916 0x4e21d4c9fb0b1a 0xc341c1840f013e) (w 0x2f041a489d11366 0x2cb416082c3096e 0xf645a886f91512 0x2e243f780f9079e))) (q (q (w 0x331c303848b0e0a 0x2284494896d12ca 0x188c2348963122a 0xa5451182db00b2) (w 0xf3e24e80f3112a 0x175a4e8c49d1a99 0xafc1748c190516 0xf3c4e889f901f2)) (q (w 0x95c14a8a2308d2 0x3cc311805913f6 0xa3c60c43cf8752 0x3e415f82e913b7) (w 0x39bc4718615170f 0xa54511846912ca 0x188c02c89fb04ae 0x35361e783a901e6))))) (q (q (q (q (w 0x2e1e0798623170d 0x274440186151029 0xf3c6a68b87028a 0xa5451184690752) (w 0x188c02c89fb04ae 0xf3e6f488a28753 0xea61d486cf1522 0x26e42458e2d16a1)) (q (w 0x5fc4008db5043e 0x2e2a4fdc5771d3e 0x8fa5c3c0070116 0x2e2e2f18b8713a2) (w 0x26e424583d907c6 0x3cdc55b8801043e 0x1ab42bb89fb04ae 0x27ee44a80590c46))) (q (q (w 0x1c5a6a6c1a5129d 0x3556470806d0396 0xea46a6cd4d10ed 0x8fa1d4c29513f6) (w 0x33b44b749fb970e 0xea61d4874499db 0xf8c2f18bdd13f5 0x31324fdc62307b2)) (q (w 0x2ad43864c4d869a 0x1274377470d8c46 0xa8c660868e8ddf 0x3cbc5d289309983) (w 0x2a141868c0a974b 0x2c9c1d587db0816 0x3c2a377c3970dde 0xb6c5378b4f1822)))) (q (q (q (w 0x18d45d74c11974e 0x221c2ab83970c66 0x3e231ac8811106 0x2eaa074c2c501d2) (w 0x31346934d57977a 0x4e403681d0989b 0x20403d870f1722 0xd2416182fd0e92)) (q (w 0x2ef451f8425069e 0x1fa424d80f31782 0x25d44c989971102 0x305c7b18c4d12ce) (w 0x1be43768a891422 0xfa43828b8913d2 0x288c16d86230b86 0x12745d28ba7052a))) (q (q (w 0x74670d88008103 0x2fd452583498056 0x25d624e8ba71252 0x2d043d88c251655) (w 0x30441cb8557057e 0x2fd653e8165169e 0xa544b483491315 0x2c143d64349893a)) (q (w 0x2f0470d87751002 0xd3414a887912ca 0x2f0431a84b4984b 0x1f6c3f28a1f1422) (w 0x124231ac49d174e 0x18d434586310c66 0xd242ab8c25072e 0x2e945fa8ba70c0e)))))) (q (q (q (q (q (w 0xa544ba834d1446 0x6a4197850c8693 0xb0c60e8b2b09c2 0x1dd459386e90582) (w 0xe5c5e0878b0c6a 0x25b444388b7133a 0x2e94511834d0692 0x26220d4c29512ea)) (q (w 0xac30388011c36 0x2fd40d48967132e 0x164234808112ea 0x2e945d382951446) (w 0x306a040c49d0752 0xe5c3f481890c6e 0x7444aa41a9893a 0x6a404186070056))) (q (q (w 0x25644ae8957129e 0x11a45d28081124e 0x2e9c14a8a2305b6 0x2aaa040c49d0752) (w 0xf1c11f417d82fa 0x9e40ba825e83a3 0x2d9418c817c82eb 0x21b451b849b084a)) (q (w 0x21ec43f887310ce 0x112407a88791106 0x2e4c1d58bbd0896 0x2a2444a846900a2) (w 0x2cb44f48a111712 0x20412b88f90fde 0xea45d3862300b2 0x127416d82951446)))) (q (q (q (w 0xd260bd896882fb 0xbac17481b51c59 0x113415f834718f2 0x2e24544846901f2) (w 0xb6c14a8a23174e 0xc643714491893a 0xe7425b87491746 0x126c2818ae5084a)) (q (w 0x21c4433887d146e 0x21e443d887f10e6 0x11a407b80f301ea 0x273c3d889e91422) (w 0x2e9c47c87ef165a 0x20b2270c49d05b6 0x18c6439850d8286 0x138424846339252))) (q (q (w 0x22540be86c70692 0x164040825711f2 0xa5451183a90c46 0xc6618c8b6482fb) (w 0x5f4248ceab12d9 0x20044eb8d8882fb 0x138624e89650056 0xac40089d708b5)) (q (w 0x1384303896d1306 0x95c0be89f900a2 0xea45d380590c46 0x95a0bec49d0102) (w 0x18fa270c0590c46 0x338451a868f049a 0x1c1c25e84e70342 0x126c2d884251282))))) (q (q (q (q (w 0x253c1cb8a370a72 0x1ec43e78b2d182a 0x273c3f78a5b1422 0x170c2348b8913d2) (w 0x14ac14a8a2305b6 0x15f444e89511226 0x13844aa8503124e 0xea44ac8ba70102)) (q (w 0x181c24e817d12ba 0x5f44ae84e112aa 0x3cc07c40818102 0x30741868ca082fb) (w 0x1e843748c0b0a5e 0xe5c3ed87e3150a 0x13861a68b270aae 0x18d6497861511b9))) (q (q (w 0x18de4c4861511d5 0x1a2e2ab8a2b0941 0x17823c5ceb7166d 0x1de425b86ed0652) (w 0x3cc1a684a116b2 0x188c4ed86528653 0x1f966dd88828fc7 0x22de742868b104d)) (q (w 0x22da4bac0191831 0x305c45bcb8101e6 0x278412b87e30bd2 0x288c02c862308d2) (w 0x1f8e04083a9052a 0x2f742ef81d10bc1 0x1b440041d18c46 0x3e6c5158bbc93b7)))) (q (q (q (w 0xafc7224a2b90e6 0x21e44408bfd0dde 0x185447646ef9106 0x18dc3458b379316) (w 0x2e2466082bf1c8a 0x287c54486ed0fb6 0x1bbc0798bbd0ef2 0x23e416d86231456)) (q (w 0x18d45f44637893a 0x24a4439802b177a 0x7c231ac49d05b6 0x2cb41c184e90b4e) (w 0x2d8c0bc871714a2 0x21b438287ef0fbe 0x220c43c802b0d26 0xe22d3c49d10fe))) (q (q (w 0x28940368779057e 0x200431a85a7177a 0x15442a481c10b2a 0x2e4c1d585d50c6e) (w 0x1e2c2f488f905b6 0x2ce46db40398c46 0x305c45b85a7851a 0x1e2c2f482951446)) (q (w 0x18dc2d38f568c6f 0xc2c1bc83710072 0x11a43f1889513f6 0xea414a8a2300b2) (w 0xe631180811d6e 0xea401c86cf1e7d 0x2044f083fc8073 0x50c41846378072))))))) (q (q (q (q (q (q (w 0x169c2928c970d17 0x22544a7863710ee 0xea431180810072 0x2065ba89a48073) (w 0x23e201cc0390e89 0x25a21d4c5771662 0x181c0be46379c7e 0x22020bec96510f2)) (q (w 0x14453e46ef984e 0x18dc3d647e3893a 0x259c6c78b711002 0xafc72288e2916f) (w 0x130c4b28cc10c2a 0x1f6c5c487e3116e 0x287c54486ed160a 0x3cc5e087790eea))) (q (q (w 0xb6c311846910f2 0x24a44b3834d0b06 0x10dc60c48b7893a 0x253c45b8a91143f) (w 0xc1c14a8a2300b2 0x22de1ef848b06ea 0x3eaa2bbc5770d91 0x25043a485e31dca)) (q (w 0x17bc1a983ab073e 0x2f045de84b50bd2 0x2a2450882c315e2 0x2e244f480f91266) (w 0x292c46e80f31a1a 0x225c49b893110e6 0xd94311892b121e 0x1b3c1ef80510916)))) (q (q (q (w 0x288c01c8415116e 0x11a402c82db052a 0x34345f840f9893a 0xe445b86cf0c46) (w 0x31344c9435380b2 0xb6c5c487e91512 0x2eca512c49d0d9e 0x30442ab83971682)) (q (w 0xd4c5128165169e 0x22dc367805101f2 0xa545118039082a 0x22dc1de849d08d2) (w 0x188c02c85770072 0xd4e609883a81f3 0x3e601c8a1f01f1 0x3b9409c805d02a1))) (q (q (w 0x31cc38186df0dfa 0xd3c1d58bc7096e 0x2f045de82c10586 0x2cb443c817d01e6) (w 0x27a43f78a890dd6 0x2adc4b688e31712 0x2454450892912ca 0xb6c311894f12c2)) (q (w 0x27e406682951446 0x33624e808d00a2 0x546493839712b1 0xe041b38ad70271) (w 0x2f0416082c3069e 0x262c47680f3147e 0x26744bc88af123a 0x289c43587e91106))))) (q (q (q (q (w 0x12d43758b891512 0xb6c4fc89e91422 0x1fa44ac417d893a 0xea45e7817d124e) (w 0x23402889f9019a 0x288c16d86230882 0x127408a8415052a 0x33421b8e7c819b)) (q (w 0xde407c862304ae 0x2254245830706ea 0x16401c83df091e 0x33dc400417d88d2) (w 0xd4a1b3c49d0056 0x50c14243538fd2 0x2f2c142c3530d26 0xb6c20a84370c62))) (q (q (w 0x1b3c511836708d2 0x188c12b80cd02fa 0x122c183837506f2 0xe41ef848f112a) (w 0xa5407c846900b2 0x3e6145870a819b 0xd9e00c817d9c5a 0xfe422083a9978e)) (q (w 0x33444a862300b2 0x264a066c03907be 0x287c06643bd9a4e 0x358413640cd8072) (w 0x2d82318c28304de 0x1bf65e386938756 0x1443b987d11111 0x160c14a8a2305b6)))) (q (q (q (w 0x24e44af8999069a 0xfe41d44703893a 0x2f3c4cf43a98c46 0x1c0c3b982570fd2) (w 0x110404683a900a2 0xb6c02c862308d2 0x24e420a82951446 0x25bc44a89871362)) (q (w 0xf7c2458379019a 0x3221d4c49d0072 0x3344b783a9086e 0x12b44c440398072) (w 0x5ac26a8c808193 0x333c42740cd89a6 0x16e21d4c929124e 0x22c2f344ad86ea))) (q (q (w 0x188c20687039a52 0x27bc16d8d568e17 0x2ef437747d1852a 0x100c27a46ef893a) (w 0x188c26984d5156a 0x163419e48b78d8e 0x3104246433d8ace 0x287e62c84c106f2)) (q (w 0x2ef2512c2ff14c9 0xf642464a2b8cd6 0x338a51fcb93198e 0x25b442a8965181a) (w 0x299624e866b05b6 0x109429c85630b61 0x126c1cb87e90a06 0x215c426885f10b6)))))) (q (q (q (q (q (w 0x1d8467183a910c6 0x273c4f4877d0f62 0xea624e82db0cd6 0x21e22b1c61511c5) (w 0x259c4a789290652 0x24dc19481bc9523 0x1b4c4ae86d31526 0x1b4449943299522)) (q (w 0x1b444c94ab7926e 0x1c342614ad7932e 0xbfc31185df0e1b 0x2f6426142ff8602) (w 0x255c6aa895495e3 0x27a43b087d1124e 0xa544f782db17fa 0x30d44fc8b31893a))) (q (q (w 0x2a44194802b15e2 0x11a42cd877f1002 0xeac31185770d06 0x1a8426b8c2b05fe) (w 0x164446803905a6 0xb4c6d342ff893a 0x16401c82ff111a 0x24a4369893685ff)) (q (w 0x37845eb85c08d43 0x228c3698e0e9523 0x1c36386870a95e3 0x72c7c386d312cd) (w 0x253a59cc2951002 0x28ac5a0c95d0da6 0x2ce40fb87131512 0x1a8454c806d02f2)))) (q (q (q (w 0x27e45988a931566 0xb6c3bf8c351002 0x2fa45154b318aee 0xb6c49388731496) (w 0x276c1a04a2b893a 0x29bc0b2834d1b1e 0x2e243f18d1d13f2 0x1bbc3ba8a890eba)) (q (w 0x353424e8ac105b6 0x17545988ac11456 0x27bc234870d0756 0x188c02c82950aee) (w 0x223461584890bf2 0x15de17f84d90072 0x1c3631188b90bcd 0xb6c37780f30de5))) (q (q (w 0xeac5a086f3893a 0x27c549806d0e1a 0x1dfc587880104e2 0x1c2456086a11b36) (w 0x13643f8857700a2 0x188c23489ef05fe 0x127401c829500b2 0x28946f78a3e84e3)) (q (w 0x188c2b3858d18b2 0x9469b42ff80b2 0x130418f8c570822 0x2992208c6230b26) (w 0x2b521d4cac10752 0x15de0bc8e3b13ca 0x1c264a788e112aa 0xf6424683650752))))) (q (q (q (q (w 0x287c4fc8b930756 0x11a417f8f45144a 0x2004295868305b6 0x188c01c827115d2) (w 0x22b462f830a85ff 0x188c2b3858d0f06 0x5ac26c84268753 0x220c5d1887e891b)) (q (w 0x2e8c497470d910e 0x4e403689371266 0x1bac596870d01e6 0xb6c33589e90fde) (w 0x2e8a386c49d1e8a 0x2554036839715a6 0x25744a7895910ee 0xc3425b870d124e))) (q (q (w 0x1034205870b013e 0x2b0414a88011e8a 0x10444fc80590752 0x121c169848d0616) (w 0xe457482ff0912 0x1c2e24e82710c46 0x5e4212831909d1 0x21e407a87e90a06)) (q (w 0x219c441887f10da 0x1124225888710f6 0x1fbc3b08b2d177a 0xb6c335863513d2) (w 0x12744fc8ac11e8a 0x104438583ab0e12 0xea4246830b0656 0xbfc244848705a6)))) (q (q (q (w 0x200416d805908d2 0x188c01c827115d2 0x1445e48ac085ff 0x1274311827105fe) (w 0xbfe00c814684e3 0x223418cc2d31dbd 0x1a5c2f1432b8072 0x3140ca808b0be6)) (q (w 0xc7c20784fd004a 0x6436386230a26 0x22c61c840e8753 0x177c69485e70d2e) (w 0x2ad461583a90986 0x1bca1d4c6c70c46 0xe4c079806d0002 0x27e45a78a6f09b6))) (q (q (w 0x29443768b051712 0x1bbc3bc87751512 0x3a7c1d483ab1456 0x170c234832b1002) (w 0x9c401c82db00b2 0x127414a89ef111a 0x1de46148a628003 0x1bbc3798c2b186a)) (q (w 0x1b41d584d90baa 0x641d48b390652 0x1a8454983191002 0x11a400086ad1532) (w 0x1a0c16d80590c46 0x27bc44682710072 0x66a6859b052a 0xba42f3828b1171)))))))) (q (q (q (q (q (q (q (w 0xeac55a8c1902fa 0xb6c4f487610fa2 0x2b0414a89ef05a6 0xba218cc49d174a) (w 0xb4c18c8c190e7e 0xca600c82928633 0x46a682d30632 0x9c402c862308d2)) (q (w 0x3e9a000c039111a 0x30640be8bd30d2e 0xe43638489052a 0xe4169832900b2) (w 0xcae00c868a8633 0x9c444683190001 0x46118c188003 0x601c888d05a6))) (q (q (w 0x17d45aa8e2d03a1 0xa5402c86230002 0x1a4c4bb40018072 0x30620e8c92d156a) (w 0xb4c5348c2b086a 0x4446803900b2 0xe628c8e788003 0x18043c242718986)) (q (w 0x292c3ee8ad88633 0x2f121d4c49d174a 0x6245b08b0b0bd2 0x18a2208c34d1712) (w 0x1042243cb49141a 0x2e742e04411893a 0x2e9c04044899bc2 0x266458988888103)))) (q (q (q (w 0x121a246c93910ca 0x2dbc43944878c46 0x5e440144e9909e 0x17c38b4629902a) (w 0x122c1838b708c6b 0x1a2e44a83df0882 0x3332349c58f1b5d 0x3adc645469798ca)) (q (w 0x1bce45c82b88ddf 0x2d22384c9ff150d 0x572385c1930186 0x37fc65c804701fe) (w 0x122c1ba868a8e1b 0x188c37783df086e 0x238c65788788d17 0x192a377c49d12ca))) (q (q (w 0x36d422d464b8f76 0x2d441ef84c317ca 0x16446fb89b90916 0x164311877f043e) (w 0x1aec3ae8e2e8f77 0xac46c8ea70c16 0x1eec4008f1911fa 0x23dc482834d0b06)) (q (w 0x1274000890d0d96 0x116a3e8c0011216 0x163c6da8bd9116e 0x112c38881f28fbb) (w 0x2e2435d8a891476 0x83c67d88011ace 0x122c1ba83791522 0x27e41d58895011a))))) (q (q (q (q (w 0x130c5b98b51178e 0x1f4416687dd02fe 0x3c6402c862308d2 0x1c4624e848f0f76) (w 0x3a9c7178cc31425 0x1b3c015837511b2 0x160c1a688fd0916 0x23dc482890d1002)) (q (w 0x25923e8c49d1e32 0x1b3c49c45638ac6 0x74c60c47e39252 0x130c5a887d10fe3) (w 0x188c00087bb0d16 0x1a2e247871100b2 0x87c2c889b90915 0x83c5668a4e8e23))) (q (q (w 0x122c1ba83791522 0x23245b988e1112a 0x130c4aa8b510e22 0x188c4ae86cb0fba) (w 0xb344af8f1900b2 0x123c000868b11f6 0x74c70a4711893a 0x1a2c47d87110f77)) (q (w 0x3072345c48f0002 0x28443d887db1a22 0xe5c2ab87a70f42 0x2a245504711893a) (w 0x292c15f8b890572 0xea624e8ba50752 0x259c4b48a7d0821 0x3e6c29847a192de)))) (q (q (q (w 0x1f465d289391262 0x1f762cb81851e79 0x165c191819109fd 0x3fc0ae82b6915b) (w 0x319434b89db93fe 0x279631b896e8d2f 0x2d6a4edc10313b5 0x6a2325c2390c96)) (q (w 0x182c2084a0d8106 0x242c40088d91d4e 0x23dc482890d120e 0x742509c081174a) (w 0x1c24149800d0e7e 0xba40da888f13b6 0x73a0e8c2cd05d6 0xf1c3878893005e))) (q (q (w 0x2d445e388ad0f1e 0x14cc25b816d03ca 0x155c270871116d6 0x241c48588fd069a) (w 0x11a447b8905121a 0x136c5d286230b86 0x2f5a017c59703d6 0x64427e85290436)) (q (w 0xbc16686970646 0x284a017c6230b2e 0x20447e88010056 0x2f8c3e841cf893a) (w 0x12740408ba51496 0x388c0bb8cf083cb 0x286c51d878d0896 0x1fbc35d816d1512)))))) (q (q (q (q (q (w 0x21cc46e81e51712 0x2e9448788971496 0x7420f2c49d0102 0x188c23482cd0e1a) (w 0x225401781cf0102 0x1640008f190d16 0x74624784690c46 0xe7c11281c503c9)) (q (w 0x10541d584b50752 0x2f41b28c5b0826 0x17bc31987f513da 0x1f7c3be87b10be2) (w 0x3e6c4998a4b139e 0x225c49c892d126e 0x136c5d289291256 0x71624e83230102))) (q (q (w 0x1e8462d80bd1291 0x16478c8ba50102 0x11020f2c4690c46 0x2e6420983df017a) (w 0x2e2439f8b8c8753 0x112c0f28a890882 0x1c2c2e181c501c6 0x16478c8ba50102)) (q (w 0xea41ec83ab08d2 0x127431188950646 0x7140f082ba838b 0x22fc4008005059a) (w 0x478c81cf0e16 0xbc311846900b2 0x3c64345848f112a 0x7160e880590002)))) (q (q (q (w 0xbac17481b508b5 0x73c16681c5116e 0x188c2348895005e 0x3c64247800100b2) (w 0x70468a402f8d16 0x12dc29485310436 0x1a5c0c888ad098a 0x71616686230b2e)) (q (w 0x23240158d971419 0x22544a78711038a 0x255c4ac895d0aae 0xbc493895f11f6) (w 0x402c84690102 0x1a2c5d28f19091e 0x3aa447e402f893a 0x23ea0e7c7f1038b))) (q (q (w 0x73c01741d18f76 0x23f2017c48f0002 0x11243ba86e9183a 0x242c481834d0a06) (w 0x23dc482890d120e 0x1e7a0e7c49d08d2 0x2b9c04d81e58516 0x112c07182b90de6)) (q (w 0x27e471e8b891512 0x2042618ba51aca 0x23721d4c49d059a 0x23aa220ce911c46) (w 0x2d8403689890e2e 0xae40e082250882 0x28ec22580e30576 0x1fbc35d8a891436))))) (q (q (q (q (w 0x38f45d588011712 0xb341d4831913f2 0x73c245830706f6 0x3c64247800108d2) (w 0xeac3458081174a 0x188c5a88bc7078e 0x127401784c300b2 0x17a43c28e30839f)) (q (w 0x253c0d48397175e 0x25542ab85030c0e 0x23ec4ab895912ba 0x2040e7892712be) (w 0x2e9478c800108d2 0x73e01784c30d16 0x236430a8c070821 0x31ba18cc6cd0c46))) (q (q (w 0xc64015880113ae 0x241c48186cd11fa 0x11a447b8905121a 0x57218cc49d174a) (w 0x17643c543a983aa 0xc62208c6231726 0x3c6424780010fe2 0x73c02c802f0d16)) (q (w 0xc660a1894e805f 0x40e7802f03a1 0xf7c5c5402f891e 0x95c47e83d907c6) (w 0x87c4dc848b112a 0x242c36580590c46 0xbc2ca8001121a 0x7460a18828839f)))) (q (q (q (w 0x23f4572886f02fa 0x188c2ca81cf112a 0x73e0008901005e 0x2e4c437801903a1) (w 0x23f431183d907be 0x10941098ed483a3 0xe5c3f48187048a 0xdd41bc8bcf120e)) (q (w 0x126c0e8848b06ca 0x28443d887cf165a 0x3a9c4f489cf0fde 0x240c649802b11b2) (w 0x162c44a825711fa 0x242c36581cf1002 0x23fc47a890d1446 0x11a4480889111ee))) (q (q (w 0xbc00080590c46 0xdc453d4187893a 0xb3468a41cf86f2 0xf8c2f1823d15ce) (w 0x73c245878307b2 0x16431181d70b2a 0x7460c3802f091e 0x9161ec83df1725)) (q (w 0x123c16683291791 0x188c01781d1030e 0xd8632e83608653 0x112c1d586010bc5) (w 0xb3423482b901c6 0xd9624e8623048a 0x21fc1bac1451029 0x3a440bc86ef0883))))))) (q (q (q (q (q (q (w 0x12743f78a1b04b6 0x238c6de88e884b7 0x96c40188f111da 0x2e341758273041e) (w 0x2a243d88365044a 0x27e40468b89139e 0x22fc40082cd11f2 0x514223425b893a)) (q (w 0x96c32e896f1112 0xbc12b8329112a 0x16424781870c46 0xb34149425b83a2) (w 0x123c12d80190653 0x122a0e8c1d1030e 0x247a12dc3070612 0x3e22183c3d907c6))) (q (q (w 0xf1c16680511962 0x8e41838601123e 0x1640c3808d03a2 0x23b20c3c49d091e) (w 0x1e2a0e8c98b02f2 0xd963118b930baa 0x2004460820f1b29 0x16343bf89b90a9e)) (q (w 0x127430a837106f2 0xba4147809a888f 0x112c34780e3057e 0x1e2c1d583c70bd2) (w 0x10545448a5b1726 0x241c46087e91712 0x23f430a86cf088e 0x288c46a890311b2)))) (q (q (q (w 0x423488f7121a 0x914245837b091e 0x61c5f9889504ae 0x12743118059005e) (w 0x5742d380088137 0x2e4c20883c7056e 0xb3463386231796 0x2cdc1a9896882bb)) (q (w 0xa144d386ee848b 0x91645f8633048a 0xa162538f3f12dd 0x105414283610489) (w 0x74c5e5880102ba 0x123c2348bf30136 0xbc12b8895030e 0x26e12d862300b2))) (q (q (w 0x122c64483e30f15 0x27ea0aec25b112a 0x22540c3848b1912 0x188c02c802f04ae) (w 0x18d4400435384b6 0xdee4dc821f100a 0x169c4148525192d 0x241c3f484150286)) (q (w 0xdc42a681c106f6 0x1854367835306f2 0x240c46c88fd10de 0x23dc4868a2311aa) (w 0x22540c3800108d2 0x188c02c802f04ae 0xd4e04d8e3d0d8e 0xdc44dc88611679))))) (q (q (q (q (w 0x3d2c5a8437b86f2 0xdee1bd848b07c6 0x2b1c1bc82211ead 0x188c1bd8c891362) (w 0x38b212dc6c704b6 0xd8412284150b4e 0xdc40e78b3d1002 0x96c142815d06f2)) (q (w 0x26c363835303a6 0x95c0c3848f08d2 0x26e3118059005e 0x26e42a48e7b0761) (w 0x73c1b883790b1a 0x30c59f8550848b 0x30e2438365197a 0x15146ff811d1695))) (q (q (w 0x123c65480c30c96 0x73c1b88379112a 0x26c183848b048a 0xbc0c3862304ae) (w 0x76406040c380b2 0xdc42a4854d0c62 0x16544e8815d06f2 0x23f4367802b1002)) (q (w 0x30a060c49d121a 0x30411c82cd1f12 0x95c04d82830496 0x402c8623030e) (w 0x232204dc02f091e 0x25545f98bc90aee 0x30e11082ea8183 0xf641f185e31172)))) (q (q (q (w 0xb344a98cc70916 0x30620aec257112a 0x574572832b02fa 0x95c4a780c10d8e) (w 0x188c43b8e3d112a 0x254c017848f00b2 0x26c470800111f6 0x26c47d848f0f76)) (q (w 0x1b3c01540c18002 0x253c24581cf1192 0x257c47d80c1060e 0x1274000802f0136) (w 0x600081c4805f 0xa4a04dc0d30249 0x291c60040c1859e 0x12745af415d859e))) (q (q (w 0x61e3ff8b8c82fb 0x61c00080c1005d 0x7160178001111a 0x73e16787ff14fd) (w 0x2fba0ecc2211d0d 0x38b45864245836a 0x32245aa84268497 0xb3c3a58a6906f2)) (q (w 0x17d400080590c46 0x23f202cc02f038a 0x27401741c58da6 0x24da000c0590002) (w 0x18444d0402f963e 0x181447840598c16 0x265a02cc05911de 0x266204ec9370b06)))))) (q (q (q (q (q (w 0xfc212bc9390b06 0x127409c425b893a 0xc1e24e844c8273 0x12d2195c49d0891) (w 0x12741fa4353893a 0xd9624e83f686c3 0x113a1b8c49d07e5 0x12741c3437b893a)) (q (w 0xe2624e8388870f 0xe2a1c2c49d0709 0x12745ae438b893a 0xf8e24e87408763) (w 0x273a1f8c49d172d 0x12744e943f3893a 0xfde24e870487eb 0x2e22208c49d0fdd))) (q (q (w 0x12744f44427893a 0x112624e86ba888f 0x2e42225c49d1895 0x12741b6444d893a) (w 0x113e24e8d1886db 0x327a243c49d1835 0x1274342448b893a 0x126e24e87de891f)) (q (w 0x1e1a253c49d1cd1 0x12741ee44b5893a 0x131624e8eda87bb 0x37b2292c49d118d) (w 0x127477a4529893a 0x153624e8d488a8b 0x356a2a8c49d149d 0x127466b4577893a)))) (q (q (q (w 0x18ce24e89948c63 0x3142015c49d0055 0x12740c44635893a 0x192e24e8a368313) (w 0x283a342c49d1c2d 0x1274758468b893a 0x14624e80508d77 0x2fa00dc49d0035)) (q (w 0x7c0c640bf893a 0x12763b08446831b 0x290c5dc856d0615 0x2e7c3cd46ef8cda) (w 0x1c163b683608de7 0x1c264178ac510d9 0xd92385c1790e49 0x1bc105470d862a))) (q (q (w 0x1c461468b7e8e1f 0x866b880210411 0x13a239fc61d0d91 0x249449c8927076a) (w 0xd3424f894489d3 0x25ac0a2881a893f 0x1b41c44741910a 0x34cc4238e448eeb)) (q (w 0xf4c03f87428f07 0x1e1e2c78b6c8f0b 0x10742238a1106a5 0x1be41fb478b8da6) (w 0x72c226479f8272 0x15fc10b89b68f43 0x79c37247bb9d66 0x1f7e236832a8dcb))))) (q (q (q (q (w 0x1fbe11b80890579 0x2cd23f8c67d19cd 0xed40be47f58bd6 0x37ac44347ff8cc6) (w 0x340048d349037 0x211e1488e86905f 0x218630c866d0bbd 0x1aa40bc822f0f81)) (q (w 0x1f0635786ad0d56 0x130a449c67116d1 0x8bc13044ed89da 0x23061868b16912b) (w 0x3764481855111b1 0x23261da8364918f 0x371a46ac58112cd 0xdbc5e948ef8ace))) (q (q (w 0x2a2c4c8491f8a92 0x3a623a80e8928b 0xd924a4c2d1056d 0x127c1c3496b8eda) (w 0x26266a38426893f 0x11c41bd84a31ee5 0xc5c1878a8908e6 0xd34254842716c2)) (q (w 0x265613f8e348947 0x268626884cb0915 0x26de0aa81590a69 0x12a44d082f10945) (w 0x109c58589b7076a 0x4e2251c65d069a 0xe0c1b244a980da 0xbb21c1c37b0272)))) (q (q (q (w 0x16340eb821f1b62 0x273e4f581389343 0x2e324e8cb3b0891 0x163c2df49d38516) (w 0x2c1422449db8a2a 0x1b341f987ec93d3 0x29d23f6c65b0aae 0x24c12149eb8872)) (q (w 0x27ee281848693db 0x111a506c1d70e4d 0xd344e84a0f8ebe 0xf2a4e8c5830cce) (w 0x2461ec84570122 0xf2e32d858507e5 0xdea1ecc58913c5 0x22141da8457869a))) (q (q (w 0x221643988771102 0x7d40fb8e550e61 0x199c50788b093c7 0xbac4ef82e89163) (w 0x188425f84f893bf 0x1c1422344f98d86 0xfca382c587062a 0x126a509c2db0cca)) (q (w 0x314a50fc6590bd6 0x16547234a258cda 0x1b1430f80509457 0x1b1c6e28d8a946f) (w 0x28fc5608050947f 0x25ec3de823715ce 0x1592523c7bd176e 0x10b4134436b86d6))))))))) (q (q (q (q (q (q (q (q (w 0x1f32134ca470f7a 0x1b0c106818d0082 0x1ef4216826904d6 0x63613487ef057a) (w 0x2fe05f82cf0101 0x99c72086c70b2e 0x9a43f7897b031a 0x1045738204831b)) (q (w 0x83615d82b712f6 0x349400f8acf0409 0x63415b8267041a 0x636134897b0fde) (w 0x1b0433980810035 0x2aec417401b831a 0x34cc05f408192f6 0x20410081fb1b16))) (q (q (w 0xba2040c01b085a 0x9aa040c081085a 0x1b0c10181fd1ad6 0x6e216801b0102) (w 0x9a469287bd04d5 0x206216801b0c3e 0x2b9c71b82a90409 0x9400f826b1172)) (q (w 0x9a44bd8081000e 0x7e00d861f085a 0x217c5148beb12b1 0xb344cf83db1b16) (w 0x1f1c3b0807315ce 0x264c33084b90b96 0x262c6bd8aeb1786 0x7c0ea800b12f6)))) (q (q (q (w 0xab4112899b1106 0x6c30f826b0556 0x31dc4e585e91266 0x9c3ee4025885a) (w 0x1942040c61f194a 0x9a404080251c9e 0x22e4216801b0c3e 0x6c30f826b12f6)) (q (w 0x1afc7204025885a 0x754005897b041a 0x187c135801f004a 0x7e3de842d0036) (w 0x14d2012c579088d 0x3dc443b408193d2 0x241a05fcc1f06c2 0x3dba0c6c95901e6))) (q (q (w 0x1a742b941fb8c36 0x8065cf83f683fb 0x80e308822f0899 0x8161418aa905d9) (w 0x28fa106c6c716fd 0x86c409820d0302 0x18846bb426992b6 0x1d2c29f8c008557)) (q (w 0x18842e885db0986 0xbdc297891a855b 0xf441df43db85e6 0x2fe21b2c36106ca) (w 0x165c54143bf85be 0x4245658d8c87a3 0x189c65641098016 0x3c140dc8a02885b))))) (q (q (q (q (w 0x14ec0a28e60889b 0x6b43d545658b52 0x16a60eb85950412 0xc6228dc51b0689) (w 0xb1c6ed87410cc6 0xba40198f1b14ce 0xce7998033059e 0x24e2163c06d0715)) (q (w 0x2b1a18cc96f0682 0x187c73245db9362 0x1d2e01589288d3b 0x1ef644186d510f1) (w 0x249205dc0bb1831 0x24d4498892f0fa6 0x1f1e55e8033124e 0x1f4e42086591079))) (q (q (w 0x23223eec60f0e81 0x163c6af47ef862a 0x1c145528370905f 0x99613282e8907b) (w 0x31a464c6d50055 0x326a063c0190956 0xb3c102492586ba 0x21e2132c265126b)) (q (w 0x38244b4499b9be2 0x76c35c49e99636 0x147c34e41db8d8e 0x39746e5469d850e) (w 0x22e4143869d04de 0xa1e13282390c3e 0x187c56182891aa5 0x22e44ca89748513)))) (q (q (q (w 0x39ba34ec2cf1c86 0x200434e808d0056 0x87c44d84c89407 0x132615486c71406) (w 0x25cc74285570bfd 0x2b6c0b987290c0a 0x22e445e88691c5a 0x89436386c50d82)) (q (w 0x17fc10d87f88bff 0x25d411c86c70036 0xba415f82a90992 0x28aa00dc69d011a) (w 0x12e44bb84c983ae 0x19043e787eb0b96 0x181421589731bea 0x135426b84f70056))) (q (q (w 0x228c7078e2b104a 0x22e44348e2d09e6 0x9cc131828104fe 0x1b1c362808d0036) (w 0x6e34e8239044a 0x18bc1418d45050d 0x6e362869d0036 0x222a131c1810399)) (q (w 0x31d43e68a2f1192 0x81416781dd14f2 0x35141368bdb04c6 0x1b1431782830fae) (w 0x1b4c01542058036 0x9ac72c81cc84c7 0x21f2135c01b0d8a 0xa1e1668859027e)))))) (q (q (q (q (q (w 0x233414380a505cd 0x260c4b186d30056 0x6c36286c104d6 0x87c6fb40a5840a) (w 0x534134426b8d8e 0x20d4369802b1bea 0xa04102898312c6 0xb8c15b4269814a)) (q (w 0x9fc360820d1d0e 0x383c1318df4841b 0x9a4106827f1146 0x6e00d8205014a) (w 0x2963638c2d0001 0x26540e682811831 0xbea102c6c114d2 0x1b045a885df08a2))) (q (q (w 0x9fc6c5420d8d8a 0x38b4131c21b0302 0x732106c69b041a 0x9a63638b7f05c6) (w 0x2a6c10685470fd1 0x9ac4bd8c6f05b6 0x1b041348a4308d2 0x3d7449684ab09e2)) (q (w 0x814169826304d2 0x53441242058036 0x275c707414d92b6 0xa1e0a18b80841b) (w 0xa041348def1355 0x1b0414388251846 0x1ba44eb84430d8e 0x15ec45e8c6f07ba)))) (q (q (q (w 0x209c0b98d890c0e 0x20044eb86451c5a 0x6c4008205041a 0x181c20489f084d3) (w 0x98e13188a28503 0xa1e481865f1321 0xa2614182890399 0x36242bd864b1d1d)) (q (w 0x5cc2788a8d117a 0x38b41448205041a 0x1b5400d8c6f05b6 0x275c0f58645104e) (w 0x35140e6417384c6 0xff4134862f0506 0x1b144eb81730956 0x2a020b9c26303d6))) (q (q (w 0x25d20e6c1ad048a 0x19ac4a7417382e6 0x3e1c59c81c4840b 0x1a840ee87e2838b) (w 0x98e3678888841b 0x1e7a134c39b0711 0x29c1b04289877e 0x3912171c41f056f)) (q (w 0x60474742fb926a 0x2fe417088c50813 0x10ae0b98050883f 0x10aa228c6af0fae) (w 0x114226ac6af04ca 0x23da20fc4d5083e 0x107e71e841f05b6 0x9bc13681811171))))) (q (q (q (q (w 0x114413f8e8e88a3 0x38f451b841f125a 0x2fe417088c50d5e 0x9b40c08ada85c3) (w 0xa0c3178a3704de 0x2c6c294441f80a2 0x28dc5618ae688a3 0x1443eb808b0506)) (q (w 0x144141840905da 0x17d46d34409883e 0x2b24593441f8cda 0x13c63a5880089ab) (w 0x6043df44098812 0x6e417644f384fe 0x13cc5408cb70a8f 0x1024142861f04fe))) (q (q (w 0x9fe7478409156e 0x2072204c08d00a1 0x2bc2279c80f0da6 0x19060ee85ff955e) (w 0x5cc13f8aaf1d1d 0x14471b8e8e84ff 0x6c00f89290daa 0x7e278827f059e)) (q (w 0x7c49486d51265 0x7c17d8408803f 0x2bea00fc27f0036 0x99413744ef89de) (w 0xa0c132c61f0fae 0x191617d827e89e3 0x191400f85ff00a1 0x16fa00fc27f0036)))) (q (q (q (w 0xeea13fc51f0b22 0x3a122ffc69f059e 0x1442788c7f035a 0x1d04330869f0d52) (w 0x277c64c40518bfe 0x17fc31586570c8b 0x18e2028c69f00a2 0xeec469862b890a)) (q (w 0x3de44b3889f0d3e 0x3d42325c7410cc2 0x18e234dc2430562 0x3e5434d82b9020e) (w 0x195c2b8848106e6 0x259c2ff869f0776 0x14444f87410cc2 0x73c60c45719ef2))) (q (q (w 0x1442ff869f1eaa 0x2c1b141cf8776 0x18ac7ca82430d36 0x192c2b8856d039e) (w 0x17fc34f83bb0cae 0x227c3a0866112ce 0x1a7c00d8f7900a2 0x31c231401b80a2)) (q (w 0x17e41e185e280a3 0x20143348816818f 0x73c0a286f6839f 0x390c4ef41cf8e5e) (w 0xd8e0e782cf1802 0x235c10d865b1d09 0x52c4b343bb83d6 0x4b22b8c85d102e))))))) (q (q (q (q (q (q (w 0xb342b8c5710cb6 0xae408385708bff 0x195c1b181cf1e32 0xd8e1b181cf0bfe) (w 0x15c63ec865b1459 0x22da263c4ab098d 0x189c45645ff8d82 0x18e63398b208c57)) (q (w 0xaaa325c5f510c1 0x19bc6f242ab8b26 0x1a6e2c78db48cc3 0x373234ec66d0d6d) (w 0x162c3ba469f8cf6 0xf6616e83d88d6f 0x9a2163c58b058d 0x185c17142698afa))) (q (q (w 0x1b162cb8d0285c7 0x1b62063c671018d 0x15ec55546d985b6 0x1dd630287b28e97) (w 0x386234bc6790d2d 0x182c0ba479f8cce 0x1ece36587f482eb 0x176a3e6c61f1665)) (q (w 0x187c66e45db9bee 0x1fae1468c3e8fb3 0x1c5a31ac6070c69 0x19cc0ae47178b12) (w 0x862c8802082bb 0x1ffa3fac66f181d 0x18243c547f98c1e 0x18963128ada8c13)))) (q (q (q (w 0x3ef23c5c093170d 0x185438545818b02 0x1ffe3028a1e8e17 0x422382c6130e09) (w 0x3242fd41098cfe 0x17ee64987368193 0xb5a0c4c6cd0311 0x15fc38d42d78c36)) (q (w 0x1c6e17a87848d9b 0x22c205fc3e9017d 0x186458c47378b06 0x3a632e80e88f0b) (w 0x1292251c5830945 0x1b4c0d444a58b0e 0x8d636982348353 0x15a270c66709c1))) (q (q (w 0x188c34e40578b0e 0x1d2e303874a8d3b 0x1e7a3bac6590ee9 0x1b4431a479f8b06) (w 0x1c5e16e87168c6b 0x16023fac58d0fe9 0x162438545818c2a 0x1b2e36587fe8e17)) (q (w 0x3223f6c5790fd9 0x15e40c440c995ae 0xb5e2c782d68313 0x2fa3ffc66f11dd) (w 0x184c39b40bf8c1e 0x128e30784a28e6f 0x8d20d4c57d0351 0x11b427042359572))))) (q (q (q (q (w 0x20d679c896e89c3 0x216648d866911e9 0x178a430c619140d 0x18e46be8091055a) (w 0x224a048c2cf0572 0x2cc38642ad8d8e 0xab41b986a48e1b 0x102a156c3c5098e)) (q (w 0xb0c69543738baa 0x14cc3d181f68817 0x10ac3208ac090d3 0x10ac0b984088857) (w 0x25fc0008b768813 0x24ea215c4d909ae 0x8ce24f83890466 0x220c43f8e5b0e95))) (q (q (w 0x3224fc875110e 0x1dd2320c8df1bde 0x21dc443888b876a 0x25646c389549127) (w 0x190244dc93b101a 0x732320c6c10d8e 0x73620482830c3e 0xa0c28c8cb703fd)) (q (w 0xa0c27d41ff8812 0x73227dc4090c3e 0x73617684fb03fe 0x7320ffc33709dd) (w 0xa140e6c4090506 0x1c1219bc40905f6 0x251c4c582db0cbe 0x3542277c907133e)))) (q (q (q (w 0x102244fc80f134e 0x6b427d48ad98da 0xa0c45681cd04ca 0x28ec44f41cd8812) (w 0x18946e5426587ba 0xa0c30f862f1742 0xa0c72c81cd0812 0x2ec69246258812)) (q (w 0x187c31287d704de 0x203a05dc4090506 0x2a0462a89670332 0x7c27888fd02e6) (w 0x25a420482830c3e 0xcdc400802b12de 0x9920ccc0bb039a 0xb6c209893d0fba))) (q (q (w 0x1f6447e817303fe 0x162c133823b046e 0xac4b78969003e 0x5bc0e683371002) (w 0x1024141861f1296 0x9b405b8c1883ff 0x6640c98a2f03fe 0x187c400802b0176)) (q (w 0x2de19b84090506 0x35142ca8e071b81 0x393413780b70c5e 0x2ee20482830c3e) (w 0x393405d8acf19a5 0x187c141862f1a8a 0x311c20480b709e2 0x187c3eb826f0116)))))) (q (q (q (q (q (w 0x13ea05dc4090506 0x2de05b80bb0302 0x2ee4b7865f11f9 0x6063098a0f1b0d) (w 0x320c9c67b17e5 0x6663178d45035a 0x60460c84371279 0x259468d805f05b6)) (q (w 0x25a44b7880f11fa 0x13ec40085a70056 0xbb40cc87d715ce 0x351400f88f905f6) (w 0x102430f82830c5e 0x2dc00581cd066e 0x5cc62a8a80816f 0x25a44b789a70bfa))) (q (q (w 0xa0c30f88010056 0x13c405b81cd066e 0x18bc6a287830812 0x2dc204861f0506) (w 0xc344e38cda82e7 0x14041c48651072a 0x17c38c86cd0ebe 0x203c70485fd113e)) (q (w 0x1024141861f134e 0x25a400f858b02de 0xac47e82db12de 0x2dc0b9818f1002) (w 0x102200fc337039a 0x13ea00fc01f05f6 0x7e00f88ad0442 0xc5430986e7194d)))) (q (q (q (w 0x139419c83f28057 0x38f205bc7910c26 0x1142d44173803e 0xdd479540459b22) (w 0x31a20c7c58712ca 0x1b140c281b91bf6 0x200431586c70c46 0x63c26086410b16)) (q (w 0x1a74185418f8956 0x36fc021856d13fe 0x16ec349831f0646 0x145410e8a97030a) (w 0x3a140ccc6c70c46 0x63c5d2817f12ee 0x63e2c585831002 0x24b40bf81991d1d))) (q (q (w 0x3a7c4008ba5031e 0x7fe07c8640839b 0x7344948143105a 0x7362558f2b031e) (w 0x16e211bc1db1b21 0x15a448f85bd1f5e 0x64286423b9466 0x3cac0c78929039a)) (q (w 0x6b41d289da831f 0xc0432085150556 0x31042ba83050956 0xc1425586c117a6) (w 0x31042ba41cd8d8e 0x1b1c18284ab17a6 0x197447942658d82 0x9b6061864084cf))))) (q (q (q (q (w 0x1419380c5081d 0x6413682a91a0a 0x190400f8d29008a 0x1b1c0e6878b04ca) (w 0x2e0c67f83010956 0x73636086230782 0x2694420873911e5 0x28c1f1426592de)) (q (w 0x9b6419896d04f6 0x8c01489fd01b9 0x7605e840f003a 0x1b04539819b1a29) (w 0x257a011c1d50d8e 0xb34564868f091a 0x740af8023057e 0x1f6c3c586c70032))) (q (q (w 0x27e4223876107e6 0x2342558f191c7a 0x1a3c1668ac8803b 0x8e132808d057e) (w 0xa4a014c26d10f1 0x1f3c3ed801d0046 0x38f469489f907e6 0x32ac0468309031e)) (q (w 0xf042ef83e70bd2 0x310425581cd1e32 0x33fc1808b830f16 0x7600f86c10c46) (w 0x8e4448c631729 0x44c087803b025d 0x3760378e068077 0x37422d81e31a25)))) (q (q (q (w 0x1c0058c190032 0xc24363801f1a52 0x188c1e08cab1882 0x37600e81cd0d82) (w 0xafc0cc87ed12d1 0x28bc42a8697001a 0x643b0862b17d6 0x238c53e8029088e)) (q (w 0x25bc4b3894f1252 0x894184818f10f2 0x177c2f48cab011a 0x12ac0e68f190782) (w 0x8e471e823d003a 0x188c3608b8301ba 0x2b9c68a40299882 0x125c089c2bf021f))) (q (q (w 0x38f411e86c70d82 0x4be4ff81d50472 0x143c4328a0b0d2d 0x4bc49c88891332) (w 0xa5404684470ec2 0x32097c2391c7a 0x13840b2815f8332 0x292c0c786c70c46)) (q (w 0x4bc3b98113169e 0x3c640c786c70d82 0x75411e82390956 0x1b04087411393fe) (w 0x43e0ea823d0d8e 0xafc3f6815f12b1 0x255c041895f021e 0xc2431589ff0226)))))))) (q (q (q (q (q (q (w 0xf042ef85e91956 0x38f400e84ab039a 0x1b045c180dd0472 0x760148c410c46) (w 0x1a4a041c3290a85 0x20a087c195035a 0x8e4014801d0032 0x188c5c18cab01ba)) (q (w 0x6e4689401d8d82 0x6cc6c140298d8a 0x179c20184f509fe 0x249c07988f681bb) (w 0x3cc22b411390e6 0x1b0431180dc825f 0x22e206ec5ff0d8e 0x22e20afc4f70a8e))) (q (q (w 0x1b1c27b815f0376 0x57e31180dd0bfe 0x57c45c8f8d1cb1 0x1c5a06ec0dd0bfe) (w 0x25bc471806d0cba 0x21e44a7892912ca 0x12ac727864082bf 0x6665028c1882cb)) (q (w 0x5942558641051a 0x704041815e82cb 0x8dc68280191002 0x5943008fa703b6) (w 0xa1406e801d0956 0x7c7d34083803e 0xf1c11e85e682bf 0x1fac30041658c46)))) (q (q (q (w 0x25d4022801d1f4e 0x1b1c25580830c82 0x2562022c01f0d82 0x11b44aa828113f6) (w 0x3d241fc8ab48107 0x257a0cdc6c10c46 0x98c43c41cd948a 0x270430a849c83b7)) (q (w 0x21dc43f886d1336 0x383a11bce3d1e32 0x36244518827046a 0x6d40db80de846b) (w 0x10141f987b1046a 0x188c5e389f907f2 0x37400e818f0d82 0x7c71e84ab1e32))) (q (q (w 0x8d61078045050a 0x228c413861508a1 0x1f2c74288bd1b12 0x83c11a82590372) (w 0x38f402280dd0c46 0x211c57e4235803e 0x1b1c0cd843716fe 0x27944e8419b8032)) (q (w 0xa144a7892912ce 0x267c0e68318847b 0x20c0d442599272 0xe1c1a6895d12b2) (w 0x2c6c12c886b00fa 0x27e4223875f047a 0x14c0e0806f0336 0x8d410582070086))))) (q (q (q (q (w 0x3740c786c7050a 0x38f425580451e32 0xe1a037c019003e 0x2034250834d0266) (w 0x109c54481451ec2 0x20e36784470ebe 0x2d8403f814b00ad 0x266c11b87fb069a)) (q (w 0x21c4433887710fe 0x3c64223875f0106 0x15e367807d1c7a 0x10dc7c18d630f95) (w 0x234224407f93f2 0x8743428c9d0eba 0x22f40e6881f00ba 0x1bf2041cf191112))) (q (q (w 0x3d84406821d04fe 0x15c1c6839912b6 0x1f471e80830d9e 0x20e36386c110d6) (w 0x2d844e186870c7d 0xaa41d584111806 0x2f1c046896d13a2 0x327428081c11ada)) (q (w 0x259c10e8d73040e 0x253c49488a312de 0x188c037807f0106 0x740c786c70d82) (w 0x12ac0228f1901ba 0x6414a801f1c7a 0xa143f5808c80df 0x1be0378c188107)))) (q (q (q (w 0x3962041c6c70105 0x736451819b835e 0x65e0cb826b1b05 0x65c0d981ad1ae5) (w 0x185402b41978d8e 0x21fc436888913aa 0x15e0cb829510e6 0x15c0a2819b12b5)) (q (w 0x63c255806f039a 0x15e00f804501ba 0x36dc0dc81b50331 0x1854236818880df) (w 0x22f46c483fd104e 0x1bc78c87cb1d0a 0x20020cbce3d0956 0x1fb40e582bf1c6e))) (q (q (w 0x27944b4861513a2 0x25bc4b388e311fa 0x253c49489651146 0x38f42558285032e) (w 0x1b1c3f588a2832f 0x20046b388c68333 0xfdc107821d14a2 0x38f43638083193a)) (q (w 0xd345108d288107 0x3a1400788bd1d1e 0x13643608e3d0106 0x1bc0a6419b9f4e) (w 0xff2037c19900fe 0x66403780830336 0x3e9c2f48601032e 0x11478c801f00ae)))))) (q (q (q (q (w 0x740c784ab0c46 0x2a24097404581ba 0x34a436983ab084e 0x2e047478c6f1c1e) (w 0x3a1400783fd1146 0x35e45c2405793de 0x1ce4411806f8032 0x3cc57a881b10da)) (q (w 0x33ec20889c30d8e 0x1ce4037882880ff 0x1fc46c890b1b02 0x2d8454489c306f6) (w 0x27bc36384270822 0x62037c34d19f6 0x2a4c36987e101f2 0x36e4104406f80de))) (q (q (w 0x50c41f801900ff 0x1b1c54986d30442 0x1fe10e807e8107 0x5364848b110f59) (w 0x20a446c87391215 0x1fc00c8801029a 0x10445138b0b1386 0x2c0f18083084e)) (q (w 0xeac2f38d29044a 0x33ec4f786c700de 0x12d2037c9f90d82 0x2e1442740839c3a) (w 0x8942f383ab199e 0x20b400c8d790106 0x104454489c30e72 0x1a8447b8937084e)))) (q (q (q (w 0x1b0403788dd0226 0x27e467d89ef0d8e 0x333c5c2885c80df 0x2c0f1807e8107) (w 0x20c1d58d2900ff 0x1ce441c80191af2 0x109c2088a891386 0x23ac48289970da6)) (q (w 0x33ec4f786c700de 0x37a037c9f90d82 0x78c02180838362 0x35c20a6c21d1af2) (w 0xfe4202814d0106 0x35e410e807f1a52 0x270c39c88310032 0x23844ae86d30822))) (w 0x63c05286c700de 0x1b0467d84ab13de 0x37c9f90c46 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,133605495619799),(1,14794586003383372562438),(4,15302197383),(6,15302197387),(7,15302197395),(8,80273610948624),(12,14966702233),(13,16242262139),(14,1094498969232007381),(15,183),(16,72846377850447738093035690),(17,104581381609640745281486940),(18,129359785614752224648192062),(19,14564253847),(20,9076838540035581362345),(21,272378244514514777173865578510),(23,1135043461780512846),(25,16242131067),(28,1121530463137849513),(29,66498963705999736903467154),(33,1071953480082833547),(34,1135040711928570071),(37,15906463915),(40,5071147160726345065525502102618246),(43,187094865597056655289761440011184017019377126342508606),(44,136355683680375),(53,138554169581598),(55,189339732078543082115431562514944473876281196962283617),(56,1425551),(57,139100771664026),(62,15704342625),(63,72846562335905072654131347),(64,2596450522304369891319141471076394),(67,138550948356126),(70,16913465473),(72,76473782561674064179978418),(77,56826339524344657906688140),(78,136355146301551),(82,133605629862103),(91,562188345500672327715674660165152550871102),(93,138550948356192),(95,103371201177185291808202822),(96,1139547057717428376),(97,16174776489),(99,9335160520410727620786),(100,931005871798913197877985361976),(102,9076870067985376002222),(110,1094501718212468951),(116,41543364942718668670308247054806638621),(124,11745435801),(126,1825580289944514897476308764278790),(128,8966117539901095518355),(132,8634076146022420430995),(134,981886983549706264),(135,623994626214580098034163835014),(136,1139547611231699122),(137,119859250315291),(150,16912711804),(151,856691383370994500845236084767),(155,102264782725178),(156,10551816850382935736334),(160,138546786852889),(163,1278104),(164,136349912072312),(168,1080983763846643793),(173,5030646720749273539746773452537990),(174,9335034388832083738770),(175,1099011914909606074),(176,124804368777350),(177,15975362285431414972430),(178,9224466535823470715027),(179,14905419600110310195234),(180,92918531571846),(182,194621209362531),(185,63),(186,93696215596104448922165270),(189,16107044961),(190,2596450522304369823761299306692634),(191,15705358447),(192,21270122666337997609209114745267953678),(195,139100771557529),(196,309521886412797395996427124798),(198,8855419042361449373723),(199,133605629812847),(201,1108014715849367727),(202,819750800968704134),(206,1035927981531652230),(210,119853277724703),(211,7627097171416302116710106792591401),(212,20771662187728113006100464118755090494),(222,1053910490579599466),(226,9150639005139001679915),(231,15704998011),(232,8855473083357954695207),(233,136901748301977),(236,132506453418155),(237,16912490526),(238,16980582641),(239,128655344124075),(240,128654538793098),(241,128655344099466),(242,842269898684211353),(253,1121528813870317752),(254,130307833176253),(255,1058468522609729689),(256,2596450522304369688633517128597526),(257,316949526537802161915496316954),(258,119855022604347),(262,16174293070),(276,102265051160634),(281,6774904233079321851655148395945998),(285,619042866205030569215010750669),(286,623994323983066612392106901546),(287,102266796662930),(288,133053390700723),(289,133053122240658),(290,76473745663680668939722921),(293,1139547611231715496),(297,127243722429311588778786836),(299,138554169589871),(301,12618104419557713788998),(302,11437499272096421175318),(307,1135007169910628406),(308,12322933991431280402446),(312,1121530463339176105),(322,16913399937),(323,1135033562417815654),(324,2596450522304369657095123986726926),(329,136352059801752),(336,11585104750433446281258),(337,11585104750433446281242),(338,11585104750433446215706),(339,11585104749883086422042),(342,5132068673194577446615333448900796),(347,103367511405016790554042393),(355,12322780866295170981919),(362,119857236893723),(363,623997044324487282064853745838),(364,131956831281248),(365,516155),(368,639039),(369,12618009843414642122777),(375,12617851047),(380,12027736546106740891654),(382,282280555275775397087943393298),(383,14966702236),(387,12765696388745191309338),(397,12027664488512367419398),(398,12027736546106405347334),(400,12550799517),(402,747786512751789624077268008974),(405,12765696388745191374922),(410,7416487435122425118868),(412,9298194943326745714759),(413,1094495120404390089),(414,1139543212648112304),(416,12322934001327489499150),(420,1966192),(424,126454307012705),(425,12987084341976316444752),(426,12175256455500821782538),(427,8855491099955487432747),(432,12618104419557713690646),(433,15704932475),(434,6937420967582946143707958096347154),(435,15235539097),(437,307042983687451524422865059874),(438,12322920488329584156742),(440,12618104419557713788950),(441,609140555000998550285863018694),(442,126450683093023),(445,12765696388194831515674),(446,981886985562972214),(449,31608786724013025220750873899685824830026885054486),(450,12322920481182758551622),(451,12322920481182758551566),(452,12322920481182758518798),(453,12322920480632667160590),(457,94904624852840169098043423),(462,111225787599531549473382477),(467,1966289),(468,842269349062525062),(470,2028466291749516060052333485178886),(472,37783396492997435614281784),(473,85768417165343),(477,1135035760837517435),(478,856727051368718100774339076155),(479,516151),(484,131953073061937),(485,124826313804708163722133551),(486,73148535482366097423524041),(487,16712081504),(488,9335160513813859229871),(492,11142297321521979711530),(493,13356496618756112220227),(494,15643401989337891323963),(496,1035947773545898086),(497,2596450522304369688634067220054038),(504,2596450523211064165938328320229401),(505,15237587132714522099774),(506,2596450523211359444474287360557112),(507,15938563407515485061182),(511,7505115550093248009750285254524978),(517,940873120095352198417707655213),(520,15495841549746455822398),(525,119989577382464785461379138),(527,9335174031211019190460),(531,15348267597156779409470),(533,1139536614437609586),(534,1139539913844965591),(540,1121521666105114777),(542,136354006221005),(544,15435874401),(547,15790989454925808648254),(548,15643415502336132235326),(549,6775141881294957427093696311558214),(550,1139543212648169641),(551,108505815185859775874834502),(554,9335174031210683580598),(572,122408351372412926619615298),(573,102258474082319),(575,1026942225773822109),(579,37783285803524145908678718),(580,9150670557826466250928),(581,2596450522304591288283421685203006),(583,36876702132791713634910270),(584,2031736),(586,1099011914909573335),(588,100949106403997718168330257),(589,2596457951153826611659595391402046),(591,108208011521560239841525790),(592,12765628834750780792858),(593,2596457949037800486361735711146015),(594,562165413741641321675455296180960576946210),(595,37783396492997435882717244),(596,86441110967258649601458198),(598,8892402629997261201613),(605,194620672491619),(606,194621209395299),(607,16242262243),(609,15705358563),(610,37783285803524145505853482),(611,1094495670428688586),(612,1062978719843836079),(618,940910600227007776967636115516),(622,11585406552635603378226),(623,125356741959815),(628,104581381537580950206963790),(630,131407344902371),(631,41875550215046828862761296604397428758),(633,16644055056),(636,9113745542284175786150),(651,9187573052624927908041),(653,69823436013043914066174088),(658,38689980141187678482087983),(659,1135039055748030576),(660,37783285803524144297918512),(662,1278049),(668,13577312604388730871887),(669,133053390217246),(673,10470228065),(674,11693407055853687609605208276125465695437935886367),(678,2596450522304369688629668636606502),(680,38690127697123120131727374),(685,111230473072524620821037086),(689,126456051982432),(690,16241868923),(695,138554573168874),(696,9298212935736029659259),(697,138554371817693),(699,255041945181199821217651351566),(704,108203104088588605979025455),(716,1117010367815032890),(718,309521584070648515997811310680),(719,1026942225639629000),(720,136349643120727),(729,132502963740840),(730,132507057856700),(740,916112505662633731795905634391),(747,11275083807),(749,1085498366912831664),(758,4505254168279410255556399132841752717999538210),(761,132506990731433),(765,7626800101776549144912080545464376),(768,138555110105300),(772,302093943650396725571251470398),(788,1035927973007777808),(792,316949526648482626907777875994),(793,38689869474234035106930714),(794,36876702119275416187813944),(795,1080992561818869856),(796,139104597278907),(800,129207583326376),(802,9224462033321543033014),(803,163354646046384696539016463816118745096239),(805,1139547611231699154),(816,1139544862318485692),(837,2596450523211359417449391061450808),(845,1135039612953878697),(847,8670969634721742692491),(851,8412719703144071921750),(859,12322785372643577421855),(860,76171182144862937689841834),(861,1540348728224276502),(869,37783396492997436956704830),(875,14351864145614343323654),(876,32340979549720044529565710),(877,14499438098204019736582),(878,14647012050793696149510),(879,14315123789751604543522),(880,14942159955973048975366),(881,15089733908562725388294),(882,123616354679158742884614178),(884,3481969),(885,3514655),(886,3547451),(887,76473745663681218024734920),(889,108505446021267780706549782),(891,128655343706142),(892,3547423),(895,9335052420824926757018),(896,14647165183078376472610),(897,619044377546731985943639015575),(898,316949526094981240349438492694),(899,3187043),(900,117659959230487),(901,31131869222130632009891854),(902,846786653983299877028682457119),(903,8781442908838572408966),(904,9187550530775413031087),(907,38690127697123120064577550),(909,2028471242300489109506482273075206),(911,34714767716475112885402438281566097306805923577890),(912,3187015),(914,2393596696664114799487050347364366),(915,1139543212648317098),(916,76171551088753261007356074),(917,3547447),(919,128655343706208),(920,1080966169043017775),(923,316944992623171196288982704190),(924,13872496542762679066649),(926,3350845),(927,1126036812014010583),(928,1982578),(929,2028448957264014187361744988487686),(930,2064508),(931,14942313105852063088706),(932,15052993570294320398402),(933,13208413754460270542886),(936,10469769247),(938,11142315338119512449038),(939,3023183),(942,3481935),(943,3514703),(944,3514715),(947,3383639),(948,3449175),(950,3514711),(952,1085498367919587497),(954,13651153631026661179442),(955,8670969634171383144587),(957,80273610948638),(959,1126035162947895471),(960,14020088512500852293692),(962,626472924476808980763803721880),(963,1121528813870252208),(964,1080983769819603056),(965,74357424381469331073425555),(970,2941263),(971,3481959),(975,13355924648408021327914),(976,2596450522304369891297699383599130),(977,2973999),(978,2974043),(981,1058448728514674830),(982,109411771653779054783848495),(983,102261091418143),(985,113643639274792352479641625),(987,16980074664),(988,1040456869993603239),(989,11142342353119804121105),(990,16107184158),(991,131953744789671),(992,21436154476303134535663187721095340074),(993,3449203),(995,916148777717380262761916383282),(998,1121532109519282346),(1000,896344759624742105435148501034),(1001,1135040157205880856),(1002,100954456558775988602462255),(1007,104576695632176337960714314),(1009,16912490574),(1010,1080992561818869790),(1011,5132063720829920483788770913157320),(1012,302093037066712479041694851134),(1014,37783285817038243526852668),(1015,846786654426093797340089016342),(1016,1058448728716075162),(1017,316947410474810426097557692478),(1018,9335137998015014060236),(1020,316947410733069348378386087962),(1023,76473450479740094089068732),(1024,1425454),(1040,1139543212648358057),(1042,11275534360),(1043,16107503728),(1047,9187586566722344992934),(1050,138554169581664),(1054,3813756860499642786694694429763299813716639766),(1064,131946630225967),(1068,128655343706179),(1072,9335178538109382574258),(1076,20272958268203758727243894502803685390),(1077,794702),(1090,856727655831627913586148622362),(1093,111830250545370408986271794),(1094,156),(1095,12550848575),(1097,916150590515340939752727003166),(1098,767558491911644794567489011734),(1100,80273610948686),(1101,827016490278295077662042480654),(1105,1376352),(1106,316949526353235657380768178207),(1108,684613670324084766),(1113,131944684052510),(1114,626470506440711321818253205680),(1116,15302287528),(1118,16912810108),(1119,12215238719),(1120,8781695141208056717351),(1123,50183103494236468530076297548616032270),(1127,1058442130840731787),(1128,128654538301536),(1129,139104060407995),(1130,128650310377568),(1138,138554170097787),(1139,16443138216),(1148,16108011631),(1156,11585037196439035723823),(1163,11437499272096421175334),(1170,75566793013024717276528779),(1184,14315123807345938333762),(1185,15368724511),(1186,1135033564565299302),(1188,9335178504020159709341),(1190,1135024762164027481),(1197,1376272),(1205,15827837887833084313622),(1220,2596450522304591288283420611297330),(1222,128658296397854),(1229,138553095594014),(1232,1085496718114906287),(1233,9224480055968939597971),(1235,95665095704625),(1236,12322934001327489499206),(1238,138546720129083),(1239,13208400242012188368931),(1240,125359158403281),(1241,108203325463028289376108614),(1242,131956831797359),(1243,13355992209000575352867),(1244,1085498366912733360),(1245,2941231),(1246,1117019159009239136),(1247,1135009368933523471),(1248,12766200791903456444442),(1249,3449209),(1250,837722313356206107),(1251,1094503917638443206),(1252,1026940026482163865),(1253,134706416558269),(1254,8486484160886587252763),(1255,11179006148889060491278),(1256,316948317353714637049302597674),(1257,102815679881369),(1258,131947905556510),(1260,9076622340864785834134),(1261,1085494517749383337),(1262,5030646720749273539747878333382854),(1263,15302361259),(1264,136904701575337),(1265,6125881982250684582245295167160334),(1267,8855419025868775497821),(1268,1966161),(1269,76473745663674070125183129),(1270,133055068422323),(1271,128657491705979),(1273,131957100691567),(1274,136354878636151),(1275,136353804632183),(1276,136354878374007),(1279,1094477525801844870),(1280,75566497648920365718945963),(1282,1121523864993988761),(1284,76473782548160517928403146),(1286,9335137998015013806255),(1287,12359895057215832047678),(1288,3514721),(1289,15237587130515297517627),(1290,16644243576),(1291,16174743721),(1292,619037123106321038637456900247),(1293,3449143),(1294,136353804386393),(1297,138553096355963),(1298,1139544312361312478),(1299,3416379),(1303,80273610948704),(1304,138550948855964),(1306,2535581007851665260734022372622370),(1308,1094495120471548102),(1309,3481903),(1310,614092617278964055144870387910),(1312,119859250683934),(1313,139105000005852),(1316,86744781268204455561838614),(1318,2072760),(1320,3547439),(1321,2810191),(1322,1139536064883155144),(1323,1117010367546597430),(1324,2596440612436530882431597146218518),(1325,3416445),(1326,9298240006267967332527),(1327,131957099716638),(1328,15436284006),(1332,139105000005820),(1333,15906201768),(1334,1819518574713471015),(1335,136351656632350),(1336,16107036702),(1339,1139548157229023386),(1342,136351656632416),(1343,132503769120943),(1346,3383631),(1348,3416411),(1350,138550948724859),(1351,1139547611231748312),(1353,16644055070),(1354,73148793777319922036564137),(1356,136351656714294),(1358,83568722632727),(1359,896305464738879200474060775471),(1361,15435948062),(1363,15704383518),(1366,1053905541636317214),(1368,8080597228530393317516),(1369,136354877939814),(1375,1035930179346415643),(1376,16644964481),(1383,125356205269127),(1384,8486484158686758821927),(1386,91282754799894084226244646),(1390,886400735498758529246915125295),(1391,1135043453391888414),(1392,3416435),(1393,747749033136291575730863915022),(1395,1026919133210861714),(1396,1139545961427353775),(1397,16242229475),(1398,114852565098911132447154205),(1399,9224444022773874122891),(1400,16644374657),(1401,1085498367919358128),(1402,85768014356507),(1403,1139544862318485724),(1404,916112505662629218849355423799),(1406,7969961814928823361671),(1407,52779712503823),(1408,1139548157295632477),(1409,8191345281055680061587),(1410,3481963),(1411,684613669787197518),(1412,601708682971479263127449272524),(1413,3416427),(1414,9335174031210213818536),(1418,11437733490063571353655),(1422,9335137998015013798062),(1425,61149619874772371525765829904198123600),(1426,7416487435123968778406),(1427,14020088508102268911676),(1428,1094495120404332698),(1429,13577366650333239574576),(1430,3449191),(1431,8966144560948835467414),(1440,136354072633434),(1441,1507377),(1442,2028404386284037923462673126735878),(1443,32040297801453765893636102),(1444,1094477526070509718),(1446,9335137998015148269772),(1449,74357904041855093361516698),(1450,1121531563521802409),(1451,9076798001593970139286),(1453,1094498968359362743),(1456,316948317316753594907674402878),(1457,309520677191744295698673778750),(1458,2028466290842674116885172300431366),(1459,9076870067984033980582),(1460,75566497802060897743159500),(1461,13356005721448725102666),(1467,1139544862452711644),(1468,12765709902292852490266),(1469,9335124487216131956941),(1470,1126002722589614234),(1471,1071982067452338344),(1472,1376286),(1473,9224480055968940073138),(1474,16980050077),(1478,12550865053),(1479,11437373169657520209951),(1484,9076798002144061571207),(1485,466993),(1489,13208413754460270772294),(1490,16108044399),(1492,9187550532427432263849),(1494,16711622686),(1496,74357719601440902302318792),(1498,1121530463808970968),(1500,1139547611231781084),(1501,129208119345182),(1503,1094503917571219669),(1507,623997346814250652546679603410),(1508,1108019115171078366),(1509,1126035162948002014),(1510,1139548160517701789),(1511,614091105974102072920221810888),(1512,1139544312226996437),(1514,1126002723126485146),(1516,1126033513680527582),(1519,134702188167317),(1520,76171219038350535755956428),(1522,9187573055923462799573),(1523,16617114724944771795730637837180223498),(1526,41875611087041695966602178139214209178),(1531,623997346814250652546679644370),(1532,516126),(1533,9224371956933028634651),(1535,316947410622438421332469669935),(1536,139100771729578),(1537,12617908281),(1538,8781442908838840983698),(1539,12483739711),(1540,2028466291749552967052931537059858),(1541,12322906976431257542726),(1546,13577366650333038239821),(1547,78),(1548,152),(1552,1126003273485410331),(1557,1139536064882999453),(1558,133606636478679),(1559,8597155617034575487126),(1560,1376287),(1561,1974449),(1562,1085494518957662409),(1563,13355929156955920621615),(1565,623996742166823858302160109778),(1566,66800715464475091397607563),(1569,11437373169657520111647),(1570,499769),(1572,127243907148985244444270679),(1575,139100838912153),(1578,133606435250398),(1579,9076870067985174831270),(1582,75566792792319196128297106),(1583,626472017708697830293858042057),(1584,1094498968963571890),(1585,9298140900131283918875),(1587,1058449279075721355),(1589,136128068501605072126751667825461470355474),(1592,123315045737123898500644930),(1596,623997346519066714172261376202),(1597,6936818044912077586578),(1598,1139545961628680379),(1600,609138438975003871658447847592),(1601,1121531563520761913),(1602,1126036811812757726),(1603,1117027411990913211),(1604,1121521666105204940),(1606,16711549081),(1607,1108018015256690907),(1608,1121525515335483611),(1610,9224493566767822160050),(1611,1121531562716496025),(1612,9224462011331243327658),(1617,1139547610694869214),(1619,12322888959833724805134),(1625,76473745663678469782593736),(1626,76473745663674071132086487),(1627,1139547611231748280),(1629,73450582456316567458594962),(1631,11585118260682304167978),(1634,124524082331790108523298904),(1636,12618090910408166268950),(1637,29922832695026112912244742),(1640,138548935098399),(1642,2974031),(1644,596759038582136555363808968904),(1645,138554908754137),(1647,1117024664621359281),(1648,2535600817311215543840439949131810),(1650,76473745573595479300038825),(1652,2535600816102142132265419658395682),(1653,837769594638655542),(1654,16912449567),(1655,123615100291544634567647238),(1657,1126020315916615837),(1658,109416531346112680586731562),(1660,1490998),(1661,1974335),(1662,1085498367650955439),(1663,9224480055968940105941),(1664,12617969311018801094687),(1667,9113750042584395628682),(1668,11812544665),(1669,1049465169229701254),(1671,10201333791),(1675,9335137971074227364009),(1679,130870278536229392593797134),(1680,14027415752),(1681,5071166968674295379304952085299338),(1682,98416425255046),(1684,619044377546731985943639015570),(1686,74357424408490929508499590),(1687,1139547611231781052),(1688,111225898279992691517685777),(1691,609138438938087850119729102982),(1692,1053944573828915243),(1693,619041959399944847107890200714),(1694,8523422700980582056135),(1695,1139544312361238743),(1696,11437526291494759424041),(1697,111829918476942290041921591),(1698,135255299653752),(1701,9298212957725321977899),(1703,13060772240176380764199),(1705,1121531562515153048),(1708,9076870067985174356103),(1710,1035927976296177703),(1715,385039),(1718,76171551124786456609702066),(1719,2393596706639118028016075976294470),(1721,9298244511517399384240),(1722,74357719596934553090179206),(1724,8781704123665549222057),(1727,133056342974542),(1729,15302197415),(1730,224308023312483),(1731,100949475365900790123339790),(1732,15436415078),(1734,75566497802060347382907018),(1735,1126033513009365167),(1736,8670987648018593210506),(1737,119859250683982),(1743,108202661326189092844003375),(1744,819711762869313590),(1745,6936818044912077586583),(1746,2028466291749516073564784185065478),(1747,9335178535360402374844),(1749,12550864926),(1750,12685107230),(1753,74357719596934550540116103),(1758,111225640025575111036100625),(1759,8781704123664945242278),(1761,108202698242195238399959087),(1764,111829881506892948957519927),(1768,224308023345251),(1774,1121528814205984944),(1775,247607957310063223079140941863),(1777,1139547607473193129),(1780,16712081577),(1785,1094503917571219657),(1787,132507124932784),(1788,1135033558256771143),(1790,614092617278964055144869986470),(1792,9298276032309361516649),(1793,75566645439072129009533102),(1795,1071982067519447182),(1798,609133602681357536392710799494),(1801,103371201321300480420937750),(1806,132503500611645),(1808,21270102388880153671922322583323131918),(1809,422000315732401271932901431418968512651291),(1810,4192710258614144095408718211193115768867061794),(1814,1859752),(1817,9150404784419448447030),(1819,136901815558313),(1820,930969599633477189230731780152),(1825,139103590383803),(1828,103367622207080622914215958),(1832,9224430507025579237546),(1835,62127843033105),(1837,126449676247070),(1843,119859250683920),(1845,127005338452137),(1846,71939166783244619765596315),(1848,1126035162746544343),(1855,1094495120404078731),(1857,1139544860909068476),(1859,15302221992),(1864,1035927975088218151),(1865,19608344260406571403115382104710758414),(1866,128658296397871),(1867,981870484633411611),(1871,15704383535),(1872,8486484121854260568154),(1878,767558489956276409755230191635),(1883,136905708314840),(1886,109412398870107956040917039),(1889,222109000056931),(1891,5030646720749273539746775398924430),(1892,123617129618052973334986786),(1893,4237642504635109554163058745624980222785298480),(1894,12349472829),(1895,128452869835063674763231274),(1897,1753174),(1899,4990069519723467428907654363594919),(1900,117570471193471488694116358),(1902,619044377546731990343564542098),(1903,16174776495),(1906,117570471175457090184601610),(1909,1071953480082866191),(1911,59822521210100598451419113466395688998),(1918,9335174031210683621558),(1920,122406174417886809864421391),(1921,116010960470195),(1922,1139543212648169648),(1924,9076888082933775646886),(1932,138554170359931),(1942,7449870383),(1946,104576695600647841765384221),(1947,15435948079),(1952,126456051982423),(1953,75264709168094750700929176),(1954,16107036719),(1959,4990062092083231716626004968849575),(1964,1121531563521417305),(1969,579421829565624924151323582526),(1973,13872528070710259392600),(1976,8043744286519219970071),(1978,91280208662807758382612494),(1983,1135039059975954544),(1989,7969822193993452159111),(1996,886400735498758529248056172582),(1998,126458199982199),(2003,9003105606939492958390),(2006,126456051982451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570697 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa942dd81c10041 0x1bb453f82bf0d32 0x34a41d5837b0ef2 0x1fe6bc821d00fe) (w 0x1b405189cf03ed 0x20044198d5d0396 0x3cc1a6807f0032 0x24a44b388e311fa)) (q (w 0x15c0378879129e 0x63c36386c10c46 0x12ac4f785c30856 0x3e9c2fa89f919f6) (w 0x1be00f80dd008a 0x1be03785e902bd 0x1c0a03fc3f919c9 0x20e3608623080a))) (q (q (w 0xfd471c84b10779 0x270c2138a890bf6 0x34a20a6c9ef0822 0x221a03cc2fd00f2) (w 0x24da0afc87f1c72 0x25b20cbc92f1c72 0x12820ccc9651c72 0x38e44aa80f30962)) (q (w 0x270c2138a8907ea 0x11ac03c419b8822 0x12841d583d30622 0x2574079812f1816) (w 0xe5c0cd898f1302 0x170c0af81970332 0x111c3af84271512 0x301c4fc84111386)))) (q (q (q (w 0x262c0a6899c80f3 0x17ec03c89691266 0x10444e186c10192 0x27bc5608c0713f2) (w 0xef45c289e680f3 0x3264b489071266 0x1b0400c80f900ad 0x3e9c2fa8c0713f2)) (q (w 0x16c4281835080af 0xe5c59182d31686 0x2b044fc83f30f62 0x5361398c0713de) (w 0x2e145ef83350f15 0x20cc2f38d29081e 0x123c13d83ab082a 0x259c47188fd025e))) (q (q (w 0x53443c894f12ca 0x32404180a50d82 0xfa4311807904e6 0x63c4fc84271512) (w 0x17d44f78ac1180e 0x522041c4ab0bd2 0xe5c02b8b2305a6 0x294360808312da)) (q (w 0xfcc3d885c30856 0x188c03c82730192 0x27e42138a8907d2 0x2b04603818f01ba) (w 0x3e9c2f485f513de 0x12ac022806f003e 0x24a45c283b280af 0x1e4139805710e6))))) (q (q (q (q (w 0x7c7d385e90bea 0x12ac31183e900de 0x15e02280dd031e 0x18c2037c1ff0031) (w 0x150a03ccaf50cd6 0x2e14255805700de 0xa2c320406f808a 0x150c16982928107)) (q (w 0x11402b806f0106 0x2e143a8406f8956 0x10444e18e3904e6 0x23f44b4896d0cd6) (w 0x1bc43c894f12ca 0x1140c784ab1582 0x17a406e89f9180e 0x8ec3fa406f9f4e))) (q (q (w 0x20c00f806e8107 0x1142e1842b00ae 0x1be36086c70956 0x192c22a807f1619) (w 0x114215805700de 0x2d5202bc4ab0b86 0x17d43258b0d07f2 0x170c022842b0c46)) (q (w 0x29431c406f8956 0x57203fc057008a 0x59402284ab13a6 0x1fc2ec86c100ae) (w 0x12ac0ae80448107 0x326360805702ca 0x20c06482d10525 0x17640378057008a)))) (q (q (q (w 0x27645a4408380fe 0x101403f85d90106 0xe9203fc0570c46 0x16ec2df856d0666) (w 0x32634c82ea8107 0x1b0431185df008a 0x11405281b511a6 0xb9a052c05700fe)) (q (w 0x30402240dd95ce 0x1fc037805716b6 0x6464380dc8183 0x179c2ef80a50182) (w 0x594037862300fe 0x11421580570d82 0x7600e84ab0b86 0x22e474389490d4d))) (q (q (w 0x10ac02b801d0d82 0x12ac2e183e9008a 0x11600f8c06803b 0x14bc02bccd5070d) (w 0x1fe57f887880df 0x24ca052c46d1271 0x3062060c88300da 0x2b4200ec01d06ce)) (q (w 0x3764a2817904ce 0x4be43b865d1111 0x249a01dc03b0251 0xc5412d40a5814a) (w 0x254c33389768293 0xba41458292829b 0x18e416788b90bea 0xcc1b182391e32)))))) (q (q (q (q (q (w 0xcc000814d13de 0x15245358552829b 0xe243ca874a82bb 0x5962c287a082bf) (w 0x63e47480b310fd 0x1ac435480a714b1 0x66667588f2832f 0x195c0ee8bcb11c9)) (q (w 0x2a320cdc5650c32 0x186432885db036a 0x6c62b288e50b1a 0x7361ef89b119b1) (w 0x23942c681b109b2 0x124c1bc84ac8363 0x3adc327847f0bee 0x288c2b286190362))) (q (q (w 0x2a320d8c8e50b1a 0x12520d8c1b10a3e 0x35120ffca5509a6 0x29540ff8d53051e) (w 0x7fe30c85f50c5e 0x8764a9866b1201 0x253c0a5c14b1ccd 0x7fc10e8c2b10a6)) (q (w 0x23f211ac66b0aca 0x30ac11a884b0296 0x8762b281ff043a 0x17d430c8b550495) (w 0x92a11ac3030aca 0x10ec2198f43051a 0x15942fa8619046a 0x92a10ec21d0606)))) (q (q (q (w 0x20a211ac3030522 0x3a4a11bc8410cbe 0x8e635886b30d6a 0x8ee4c2865f11fd) (w 0x96610e85231519 0x12dc26084e5050d 0x98e47286b10d66 0xce476984331471)) (q (w 0x288c2b2830d138e 0x26b447b426591ca 0x159430c865484cf 0xe5c277426b84b2) (w 0x2ec76980a7032e 0x10ec2198df3046e 0x1594354826b082a 0x994472819b08d2))) (q (q (w 0x65e10e826704b2 0x8740cb801f0331 0x261c23f8a30832f 0x8740cb8a230cbe) (w 0x240423f82288333 0x87451180bb0332 0x50c0434197832e 0x65c1478199846e)) (q (w 0x2ea0cbc21d0176 0x2a320cdc0870f5e 0x8d44f542298522 0x8de1cb8906846b) (w 0x96608681431481 0x10ec615814b1095 0x92c5aa88fd04b2 0x66c2fa89010c32))))) (q (q (q (q (w 0x8d4414414b8aca 0x7fc47e886f0286 0x66c480814b0902 0x66405d414b8aca) (w 0x120c0964199843a 0x2ea40ae419b8872 0x14740d8415d8982 0x106c3a941b1843a)) (q (w 0x1df43af844b06a6 0x98c05b8799089e 0x3dfc63c8397096e 0x8a432a85010362) (w 0x195c0ae82870672 0x186435986b50d52 0x7476986c708d2 0x8ec472866b0cd2))) (q (q (w 0x114c0a5865f1246 0x65c51180bb04ce 0x66c0cc8565043a 0x87451189870332) (w 0x201205bc14b0cbe 0x2ec0a2881f0cbe 0x5842f3414b810e 0x10342308d250112)) (q (w 0x131c1e28b9906be 0x1bcc2734089803a 0xf841be80a702f2 0x8fc0478465021a) (w 0x1ac435986b50cae 0x81c400801f044a 0x12dc29e853f10c2 0x6cc21f878507ae)))) (q (q (q (w 0xcfc32681b90a32 0x7476986c70a02 0x2d545dc856b0872 0x17d405b8a430496) (w 0x159430c86570296 0x4341468cb6821b 0x195c05b8a430496 0x4360e785650296)) (q (w 0xa343c285370d91 0x290c5aa84391912 0x43430c86570bea 0x52c5dc81cf0ad6) (w 0x290c12580b70aca 0x195c2b280b70296 0x34046d0818e816f 0x96c72d837104b6))) (q (q (w 0x242c335895c821b 0x3e460c415d816e 0x1c242118704831f 0x65e4118bf910ea) (w 0x66602f82170aed 0x212a0cdc34d070d 0x3a5c47d80e715ea 0x6ce2fa8b548363)) (q (w 0x8ca0ffc1cb0c61 0x262210ec9f5141e 0x8a61da87f91842 0x8ce44384231045) (w 0x1960e480650e2d 0x139a056c0ad1d59 0x1e1a0d1c1ab0346 0x92a11acddd06ee))))))) (q (q (q (q (q (q (w 0x268a0d9c1b31d6e 0x383211dc4c10cea 0xf0400e8b8319fe 0x96e33c8bd884b3) (w 0xf62131c69b1c59 0x1d7c1c542658396 0x9ae4ff87f084cf 0x9b6255801d0065)) (q (w 0x24445c82451bc5 0x37cc18540918bea 0x11b43044245977e 0x3cc1bd426f8cba) (w 0x25f42e4893e84ff 0xcc26884cb12a2 0x2074445881e8503 0x81447e4283901a))) (q (q (w 0x20c432e8840840b 0x1b4c36781bc8523 0x9632d8024837b 0x2e62155c57d109d) (w 0x64476342d197ee 0xe5c42742fb9ab2 0xd4c2d286ca85fb 0x181432c83f30efa)) (q (w 0x16bc12686e48603 0x91c2f643038d1a 0xc0c2ab856119d2 0x1424638847905fa) (w 0x215c247863d0356 0x11dc2f5884d108a 0xfcc3ed87cf0f62 0x181436884110f86)))) (q (q (q (w 0x3b2442442478cb2 0xc0c2b082fd803e 0x10a42578c71034e 0x1ec43e787db048e) (w 0x2134422885707e6 0x17ac32c86050da2 0x212c16182fc834f 0x69a123c84510ae)) (q (w 0xaac1d841a78556 0x218c0d384b110c6 0x9242f641a790aa 0x18fc71c850b19d2) (w 0x17ac32c86050da2 0xa5416442498ac2 0x1cf4124824d048e 0x15842af87490e8e))) (q (q (w 0x104425386cb0f86 0x1b44426884510ae 0x19642f586050312 0x10a415583f30f9e) (w 0x218c30286d1084a 0x6260d388550cb2 0x16741f983011989 0x1b4442a81a70312)) (q (w 0x218c2f586590c0a 0xf647808ec28313 0x5b20d3c1cb0eaa 0x59c3838f010e2e) (w 0x69c10982150dbe 0x220a0d3c1cb1d7a 0x30d2123c889090e 0x2f84185833306e6))))) (q (q (q (q (w 0xc2c28b858f003a 0x32245f28bb5151e 0x14442c78df7046a 0x360c716882e846b) (w 0x7ec75b81b50493 0x1bbc260826283f7 0x14442c780cd039a 0x8d40fd8433085e)) (q (w 0x3b4c30186110e82 0x13da0e6c2550c2e 0x14442c781cd1dae 0x3b4c3088741046a) (w 0x87c30182550c2e 0x185c7698603046a 0x29f20e6c6110e82 0x9540fdc81d028a))) (q (q (w 0x73630581cd110e 0x734155c44112c9 0x5144b241cd8c2a 0x1df454283848593) (w 0xc0e30a82aa85fb 0x34c2182c67d1795 0x6ec5bf43098eae 0x6ee2c88df705da)) (q (w 0xc460aa81590a61 0x2f5218cc67314ed 0xd82191c67f020e 0x35ca193c315083a) (w 0x9ec12f432983f2 0xcd633e8c988667 0x2bda15bc423056d 0xcf43ff4337916a)))) (q (q (q (w 0xedc05583828673 0xcfe2888d728157 0x8219cc3391e09 0xc2413440218b6e) (w 0xc26079813884d3 0xd4608c81170f01 0xd8630285eb0fd9 0xd9e2c8821f1ae5)) (q (w 0xd4a17ec2fd06a5 0x15121b8c46b071e 0x69a1b9c5850396 0x2c141178227045a) (w 0xfdc224837314a2 0x31843a041a78b0a 0x20fc0ee883a86ef 0x26221c1c6d30daa))) (q (q (w 0xe3e117820317f6 0xe0e36783831081 0x34fa1cac24d0dbd 0x86c3db4399803a) (w 0x238a1d2c2cf05d6 0x20ca1dec8ed0daa 0x3bf404843838706 0x19cc00f85f51b4e)) (q (w 0x2460ee82cf1c86 0x7c0488e430c89 0x253a1e0c673059e 0x13da1e3c9590daa) (w 0x66449443d38c36 0x2594471880f12d2 0xa4a0ccc9e91196 0x313c16783c1003e)))))) (q (q (q (q (q (w 0x1b5469c4293859e 0x20040e281dd06ae 0x259c36a81bc838b 0x23f43678d4a837b) (w 0x6f40e581eb038a 0x228c36788bc838b 0x7741e0cde906af 0xbac0da87b687af)) (q (w 0x2341efc2cf05d2 0x107c64c43e787ae 0xa145608673059e 0x70400f81c507ce) (w 0xf9e33c8740838b 0xfa64b286cf1321 0xd5a12dc25b0e81 0xfd61478a050a3e))) (q (q (w 0x20ca1fcc08d1082 0x2341fc86cf07ea 0xf644dd858087eb 0x238c36788f287f3) (w 0xfbc76943fd803e 0x19442e784eb0c3a 0x1aa425c83f90a02 0x2cb43898ae10d5a)) (q (w 0xf6438a8a1b04c2 0xfbe0bc86af0d56 0x2bc2201c22106ad 0x884201840583ba) (w 0x782204c2850807 0x19cc64c82430016 0x107c120841f003e 0x100c0f5801f1582)))) (q (q (q (w 0x832201c2eb0812 0x10260ee8a9300da 0x10240ed806d0fc5 0x23f4369890a8813) (w 0x103e169888c881b 0xfd4769441b8806 0xfa438580a30166 0x8940e283570d36)) (q (w 0x102420d81db07fa 0x130c01c8e2c8147 0x90404985f50c96 0x2b0414282cf047e) (w 0xe620180a3003e 0x286c1ec8b9b122d 0xa8439a87331476 0x24e0bc86a9045e))) (q (q (w 0x34da051c3c10119 0x179c3a041db800a 0xf061cc82928483 0x3b4c1a38b291681) (w 0x329c1c3819b01c6 0x1c64513875f054a 0x13cc02f81f70e26 0x1abc35686a9071a)) (q (w 0xfa600f8a9902f2 0xfa42e085210911 0xafc2f98ab30442 0x6f406182cf081a) (w 0x28c0ee81c5041a 0x7c0498a9887eb 0x24c1fa87408127 0x103415f85f31566))))) (q (q (q (q (w 0x7740e280c3059e 0x3242f040938146 0x24c11080390d86 0x136c26180a30cda) (w 0x1eb41e18b408187 0x1e4c2fc8b0b0bca 0x14042908dc30fce 0x77400f8a990b7e)) (q (w 0x136c336822102d6 0x30c1cc8ed307d2 0x8340ee8039038a 0x28c0498555037a) (w 0x2a4a061c4db0986 0x28740a440c980da 0x179c17383ab0516 0x14041c685bf0d86))) (q (q (w 0x31847698dc3194e 0x1da4596875f1682 0x21a438a8719069a 0x1aac35480c903ee) (w 0xe40e286af0d5a 0x155411081bd041a 0x2a640bc866d0126 0x130c00f80a303ba)) (q (w 0x30c20643e989b6 0x7741f482bf059e 0xbfc23140c38146 0x7ac1a3834d1682) (w 0x1ba17fc66d03ba 0xa9407182ff0192 0x12dc29887a90dda 0x7f416986990bc2)))) (q (q (q (w 0xe40e286ad0d52 0x24c2aa81bd041a 0x276c1c686210cda 0x163c1e0840d0442) (w 0x28c0ee80c31566 0x1aa402b853280df 0xbbc5b340578d5a 0xd345a080c70616)) (q (w 0xe40e280c900ae 0x15540b581bd041a 0x18842c780930ada 0x30c55989db071a) (w 0x15e11080a303ba 0x15e02b82bf00dd 0x32436c88c10711 0x163c28a89db071a))) (q (q (w 0x2c1429884b91566 0x8bc15087350eba 0x1aa415f82cf081a 0x7c0ee8a990d5a) (w 0x6bc173406f8442 0x20a061c4f509f2 0x1e8c29840838442 0x1aa40bc84b903ee)) (q (w 0x30a063c6af0d5a 0x2acc2c785150106 0x12fc03780c9018e 0x24c2aa80570e82) (w 0x6f410681c50442 0x7c05181dd1532 0x1be242888c80af 0x15e05180570809)))))))) (q (q (q (q (q (q (q (w 0x2702041c62718f9 0x1d02049c87715ea 0x280460040a3944a 0x23f2063c6bf0187) (w 0x2152064c9070daa 0x1bfc0b5c85f0daa 0x1ef41c980e5078e 0xa9c2e680e30756)) (q (w 0x107c3a080c9045e 0x1aa40de8ac1077a 0x17a4363801f0d56 0x289c35f80571b4e) (w 0x83c0f9871315c2 0x31c35681c50d5e 0xa140f5803905d6 0x2d1415040c780ae))) (q (q (w 0x171c64a8740835f 0xa120fec3ab096e 0x2d0c0f942a580ae 0x1abc35687351476) (w 0x15c56042ef838a 0x4442768cb685ff 0xbbc150822f0e82 0xbfc14783bd0192)) (q (w 0xe40e2801f0d52 0xa9416782bf00ae 0x1b5445142ef818e 0x4ec3de42ff904e) (w 0xb4c02b816b0706 0x31e17780c7054a 0x7cc314821703a1 0x7c35786ad03ee)))) (q (q (q (w 0x30209dc057038a 0x1ef402d880f0daa 0x31e02b80c702d7 0xfba061c6730185) (w 0x191c3e082730bd2 0x14d429882f30b46 0xfe438984cd1616 0x1ab435483d90972)) (q (w 0x262a152c22f0c5e 0xf4a177c9650daa 0xba21c9c61b1e9e 0x3cc3de43c18c92) (w 0xf046d38671078e 0x7ac01c80c30192 0x15c0b543c180ae 0xa9c39a8a3b03e6))) (q (q (w 0xa9417783930782 0x1ab435480c9045e 0x31c0e2801f0d5e 0x107c25f8741041e) (w 0x7ac01c80c300ae 0x7c1de81bd05d6 0x7c1de40c380ae 0x186c06643bd80ae)) (q (w 0x85c3a082a512e6 0x25ec48088130222 0x7ac00f84d312ee 0x31c02b8039038a) (w 0x3361de80c3059e 0x4442fa82710495 0x28402a8cca8497 0x172c10882750026))))) (q (q (q (q (w 0x7c448b826103ee 0xf4c328816f0bd2 0x1aac354861b0a32 0x31c0e286af0d5a) (w 0x4e146819f045e 0x14c4108827506d5 0x12e415286470a6a 0x247440c801305de)) (q (w 0x1ab435488af12f2 0x6f43178057038a 0x4c1774055833e 0x1b544d3880f054a) (w 0x15c0e281eb00aa 0x5ac09d4013837a 0x10dc5d8405580ae 0x186c5d485190876))) (q (q (w 0x1f0c009838300aa 0x1ccc51d8b051436 0xbfc11782a10e6a 0x92c3a084bf0192) (w 0xe40e286a9019a 0xafc34180c700ae 0x2b041de80c3059e 0x4e02b828500ae)) (q (w 0xc2201cc28d06ad 0x12ac647405580da 0x28614682fe80af 0x2932061c0011771) (w 0x31e1eb82850142 0x4c046882115e1 0x2d02064c0c71582 0x2a240718459060e)))) (q (q (q (w 0x239c70187130632 0x11a4107822107b2 0x29a435283390cc2 0x7c54c81eb0d52) (w 0x7040648ab30ace 0x163450483470e4e 0x31c046866f1582 0xb3c58e40cd8026)) (q (w 0x2b0400981eb019a 0x153a066c0c7011a 0x834690805f1eea 0x139c3cd8a5109e6) (w 0x11343b8833d0a02 0x1ab43558e2d0442 0x159c337858d0d5e 0x5e45608013011a))) (q (q (w 0x7c0638a991566 0x4e06480cd096e 0x4c4008edf1581 0x200471b82fe818f) (w 0x31e06381dd0026 0x28617681dd0141 0x2845788d171581 0xb3c009880105da)) (q (w 0x17443a040a1818e 0x32602e8d86818f 0x28410f821b05fd 0x35ca050c0131002) (w 0x28404640cd8376 0x28401c82ec811b 0x4c400821f011a 0x122a009c0a1050a)))))) (q (q (q (q (q (w 0x2c142978b610d0e 0x4c1a681730892 0xd8c4ff801a8073 0x2002046c00b000e) (w 0x196c42040a18fe2 0x74048413b9072 0x641dd8c8c8123 0x1ac41a81430276)) (q (w 0x2562035c0b70122 0x220c4c9899f0946 0x1c92048c01302e6 0x4ee0aa815702a6) (w 0x4c239855f0935 0x3c41a7837a82d7 0x2ae07680aa833f 0x8020ddcc09070d))) (q (q (w 0x80c308822f03de 0x3a420dec01305ba 0x24e202fc62900be 0x22a444341c58cba) (w 0x7c61e2874083df 0x1d02100c6770e81 0x18643a0420d8c46 0x92e2f087408423)) (q (w 0x1d02138c5e30e81 0x13043a042758cea 0xa964ff8740850b 0x1d02177c5c3097d) (w 0x17543a042ff8bba 0x90e2e1824286af 0x1d021b5c66d0e81 0x4c32143838bea)))) (q (q (q (w 0xf06009863c877b 0x1d021e2c0130c7d 0x4c2d743c38786 0xf4e00985aa878f) (w 0x16b21ebc0130d21 0x4c34643d98026 0xd4e009835287d3 0x1d021f7c5c30d01)) (q (w 0x170c31643f58c42 0xff62e9874087f3 0x1d02201c0130b61 0x170c57544059652) (w 0x10365a987408813 0xf8a20dcbc70e81 0x2ddc3a043e38026 0xfc600983f0883f))) (q (q (w 0x1d02211c0131149 0x271c3a044259876 0xfce00983f28853 0x10421fbc01307ed) (w 0x4c21344118026 0x10ae0098446884f 0x1d02217c0130891 0x170c1e6443397a2)) (q (w 0x10e651c8740879b 0x1d0221fccb50e81 0x4c3f9444197b2 0x112662a8740888f) (w 0x1d02080c1010e81 0x170c4e5444b9976 0x113e009848a889b 0x1d02088c1110e81))))) (q (q (q (q (w 0x12543a044519ada 0x11566c7874088a7 0x1d0222bcd2f0e81 0x39fc3a044599a52) (w 0x1196659874088b7 0x1d02235cc2d0e81 0x2cbc3a0433b8676 0x120e0098e2088f3)) (q (w 0x1492243c5c319b5 0x3b743a044898026 0x123677e87408917 0x3d8a247c0130a99) (w 0x4c7b544938026 0x125e0098550892b 0x2ffa24dc0130c61 0x4c319449d8026))) (q (q (w 0x12be2e18d7e895b 0x1d0225acbc90e81 0x170c1ff44bf97da 0x1306009868a87ff) (w 0x2a52265c5c30a75 0x268c3a044cd8b86 0x1662e1805889a7 0x1c5a000c0010e81)) (q (w 0x131c3a044d98026 0x13865848740898f 0x3a20bec01302f9 0xba074c7410026) (w 0x4c3fc402f8b86 0x13be2e18f0889db 0x231a278c5c31931 0x192c3a044f38026)))) (q (q (q (w 0x80e009820289f3 0x128a27dc0130e09 0x4c04044a38026 0x13fe00989d08103) (w 0x284a286c5c31109 0x4c1e5450f8026 0x145e00987368797 0x146600985c31079)) (q (w 0x1d02144c0130511 0x170c3e342ad855a 0x147e2e189248a3b 0xca290c5c318b9) (w 0x170c00d40338b86 0x14962e187d28037 0x602299c0131311 0x4c20541818026))) (q (q (w 0x876009821c8817 0x65a044c0890e81 0x4c0b241978026 0x7600e874082cb) (w 0x8a229ac5c30ac9 0x4c03c42298026 0x196009806480f3 0x1d020ffc01303fd)) (q (w 0x9143a0423b8476 0xc060098300848b 0xa0219ac5c30669 0x6cc3a042818b86) (w 0x9ae13587408367 0x27b212cc2590e81 0x8d43a045378b86 0xb461688740846b))))))) (q (q (q (q (q (q (w 0x9a2012c0130049 0x4c76542698026 0xbf600982fc8a77 0xdca1b8c01306e1) (w 0x4c0d343738026 0x4e009838e834f 0x1d021c7c3990e81 0x1ac3a040c38186)) (q (w 0xe666b389e280d7 0x3362c8821f0199 0x14f647b85831209 0x24c421784b91d9d) (w 0xb860bf82e1125e 0x2c1427f8ea10a61 0x12bc17044b9885e 0x253c20e895c85c3))) (q (q (w 0x195c0b984b8895f 0x35ca25cc1c10aaa 0x7c10f80431a16 0x15bc2a1c0050d7e) (w 0x19c40f181df0a8b 0x12e62a084b90cfe 0x5fc25c801f1f59 0x15540e0854105c2)) (q (w 0x11b44b342e18cae 0x19cc4cc81730d96 0x277a25cc67f12ae 0x1526157854789ae) (w 0x3cc101801f11d5 0x152448289571102 0x5fc32b81c105c2 0x19c42a2417f8a82)))) (q (q (q (w 0x15240ef81e302fe 0x1334535417f8a82 0xb862a082ef0d7e 0x286c02182731629) (w 0x2e94399821f14fe 0x22040798203054e 0x241400f88eb045e 0x195c339869503be)) (q (w 0x15044ab81c10d7e 0xb5c25c8996854f 0x200474f801f05de 0xa9c1f7856f03aa) (w 0xa9e2a0817f0aaa 0x13dc2db8db30e1d 0x15bc17786bf0d7a 0xa9c0f081e30ce6))) (q (q (w 0x29aa25cc54102fe 0xa9c0f084b9030a 0x3872153c54102fe 0x245c15084b984e6) (w 0x151639586ed099b 0x265c2a4c7750f92 0x87c021833f02de 0x26640e086bf0cae)) (q (w 0xb841d588eb045e 0x15cc2b7804708be 0x19c40f181df120a 0x150436082a70cfe) (w 0xcfa153c17f0096 0x1afc35e882f03f2 0x1af419484f683f3 0x15141fb43298d7e))))) (q (q (q (q (w 0x95c47982db045e 0x8bc2664257921a 0xf1425c83e8867f 0xcfc71988f10973) (w 0x1cac37689c30fb6 0x1641fb841107e6 0x23741178548867f 0x27619f8583013a)) (q (w 0x17ac4e187db0971 0x14f4485841107e6 0x95c0228059013a 0x14042db804302de) (w 0xeac0fc80590652 0x15cc2b7845f05c2 0x1afc32b86c107de 0xbbc02581c10aaa))) (q (q (w 0x77c02382a702fe 0x1a542a340438a82 0x16d427b40438086 0xbbc35f86bd021e) (w 0x754157800502fe 0x150402186730ade 0x12e2c288008087 0x29aa021c01f0085)) (q (w 0xbbc0f083290a2a 0x78c339856f02fe 0x36fa021c5410086 0x135c35f87b9043e) (w 0xdac1f3856f03be 0x78c2a185410086 0xdac2a0856f03be 0xf1a021c04307ce)))) (q (q (q (w 0x276441887913aa 0x592087ca490271 0x15541f4417f845e 0x1da420841e3857e) (w 0xe8a0fcc60f1992 0xdbc5b48089169a 0x834263833b03e2 0x27dc02c80008113)) (q (w 0xa9e1428a5c84af 0xce2157c05b092d 0xa2c00642e1843e 0x28bc0a280108653) (w 0xcee19482e88023 0xcfe4b1894310f9 0xbac17481b51701 0x3e45c041b585a6))) (q (q (w 0xe8e20e863486df 0x34da1e3cbad110d 0xfbe31380051a7a 0x15fc0dec1bd0511) (w 0x12e603a875488bf 0x131e429813f129d 0x7d222fc61108bd 0x3b9436f8171042a)) (q (w 0x7ca266c57f026a 0xa5c12682cb03ce 0x12ec53685ca89af 0xa8424481c30a2b) (w 0x1b843c6873b09ae 0x4cc075817902ee 0x117c1f1826101de 0x1bb43958a51045e)))))) (q (q (q (q (q (w 0x15fc20887c307ee 0x172a26bc6650c22 0x93412889171a9e 0x72437084cd0f1a) (w 0x59425682030386 0x135c05780a90262 0x1044528872b0f86 0x1994308857f07ee)) (q (w 0xf540a440a9845e 0x2be3b38397094a 0xddc269808b08f1 0x4c610682010896) (w 0x80e19883131365 0xae409480850485 0x4a60b9823c810b 0x36a11ec7c30821))) (q (q (w 0xed4299402d805a 0x13b43448532849b 0xed432c8611095a 0xcc0fc4251845e) (w 0xc4e3ae842e8573 0x13da17ec39705f9 0x85c15743318b26 0xdde46a8964855f)) (q (w 0x205a1eac96b0855 0x112e40188150b02 0x91a252c94d1349 0x22043fd88831cae) (w 0x6ce10881b2848f 0xc2645983090e61 0x2052008c0110ef5 0x69c40f42c98592)))) (q (q (q (w 0x201c40887fd102e 0x26c17444cd900a 0x134e3d788fc8137 0x33e40bc8261045e) (w 0x3eb42088a1b0592 0x5e444a42c98066 0xb2443f886d10de 0x3eb401984111436)) (q (w 0x180411f82708593 0x4ac09283e504e3 0xec169827087cb 0x15ba138c01f0002) (w 0x135e01d837f05a6 0xd4c31b86cb12d9 0x135c2348c2b0046 0x284416488011ca2))) (q (q (w 0x23e4204842b0ec2 0xe9c022801f13f2 0x8e19f803313d2 0x28f40d685970329) (w 0x147c66f82ef09de 0x7c08e837905ca 0x21ba0cac047000a 0x3d146b384ad0512)) (q (w 0x20040c288ce86f3 0x164c3948e2d06f2 0xec26b82bf05a6 0xcc0118059032a) (w 0x105400f827119f2 0x12402080e3009e 0xe9c0818047020a 0x13f416482748047))))) (q (q (q (q (w 0x20043df84d71e8a 0xba466f8e07023a 0xe9c01186bf05da 0x1240828103008a) (w 0x10c421b801f0082 0xcfc4e4804f086a 0xd4c184894e8047 0x1bac5088a5103e6)) (q (w 0x13421583f70382 0x20040388f451ace 0x105407c89e9008a 0x7c21b825708d2) (w 0x288c09384350b3e 0x341668ab105a6 0xcfc4e4804f024a 0x35406c84010046))) (q (q (w 0x32c04f802707f6 0x8e00f8005018a 0x10ac089875f0711 0x1147a28d6706f2) (w 0x6dc17640278c22 0xea020c0e10077 0x7c00280c501ae 0x12619f800c808f)) (q (w 0xca40704047808e 0x7c00280c5008e 0xb22023c33f0046 0x29441fb40d5879a) (w 0xbbc1f78fad09e6 0xf9206bc33f1002 0x2df437f803f192e 0x7c4202820d08b6)))) (q (q (q (w 0x26a06cc01f0402 0x1afc06b403f807e 0x13c090869f00a2 0xd12028c535000a) (w 0x77c1d3867b1432 0x144095804d08fe 0x3641218323007e 0x6e4107809901a2)) (q (w 0x22fc4008f450032 0x34c172800d0436 0x16201fc33f003e 0x14600f8603192e) (w 0x4aa04dc01f1b45 0xc2a06bc04f187a 0x70404d80d701aa 0x1441fb8a5103e6))) (q (q (w 0xcfc04f801f0066 0xe2474881f480a3 0x10ac1fb875f14a2 0x364c0bc815e81ab) (w 0xdf41f0878902ba 0xc3418f89f901aa 0x27a404d830b068a 0x325c01e804f074e)) (q (w 0x144000820d0256 0x647a28d67007e 0x86c45f880100e2 0xb94107800d0372) (w 0x34406980230196 0x1406280470132 0x288a000c33f003e 0x101c06a865708c2))))))))) (q (q (q (q (q (q (q (q (w 0x28141a289f9061a 0x3600f820f0372 0xf61b1869f1445 0x112c0e881ed0f75) (w 0x10e41cc84f3048e 0x10445968d670d3e 0x1147a283f714a2 0x5e41848ad4807f)) (q (w 0xfc67c82ab092e 0x10ac1fb86eb14a2 0x6fc280852313f2 0x7c0ce800d164a) (w 0x1241698005013e 0x1144008d671e8a 0x644f483a7059a 0x3418f851a801b))) (q (q (w 0x132006c3a70092 0xfe34f835b03be 0x13e537860b03f5 0x10ac3af8387182d) (w 0x77c0268347009e 0x20046b38f4500e2 0x9a027c9e9008a 0x14fc22889dd061a)) (q (w 0x164c026837f0086 0x189c4f0804f06ba 0x33e41d380711002 0x9e19f801f13d2) (w 0x1bac528805515a9 0xfdc459873110a2 0xc0c24b81790856 0xfc67c80270556)))) (q (q (q (w 0x359c01e800d0616 0x200403880191e8a 0xb4c15f809f003e 0xcfc16680450092) (w 0x34c01180cb01f2 0x14062809901a2 0x12400f82cd047e 0x11c000811f0246)) (q (w 0xa2445983248003 0xfdc52888011ace 0x102006c045174a 0xcfc024811b0652) (w 0x9c19f833a804f 0x1406280230002 0xa2c50b4001803e 0x31400080490047))) (q (q (w 0x347a000c01f000a 0x3cdc24783f700be 0xf619f830a804f 0x109201fc33f14a9) (w 0xcfc0074041867e 0x2619f8008801f 0x22e2021c33f087d 0xcfc6914045867e)) (q (w 0x13619f8ace808f 0x1192027c33f16fd 0xcfc23c4051867e 0x17e19f8e8680ab) (w 0x762038c33f09c1 0xcfc5e74099867e 0x31619f87108137 0x360a065c33f1341))))) (q (q (q (q (w 0xcfc4ef40d1867e 0x35619f84de81a7 0x92206bc33f0489 0xcfc19b40d9867e) (w 0x41619f833881c3 0xb82044c33f0111 0xcfc194411b867e 0x47e19f8130823b)) (q (w 0x13a053c0a70665 0x228a090c2ed1af2 0x14ea091c2ed0436 0xbb4174820f057e) (w 0xa2c687412584e6 0x48e09188791146 0x87c17582cf0199 0x49e0dd8388819b))) (q (q (w 0x140443f83f509f9 0x13040b7830d09c6 0x9ec05382b71c92 0x1cac12a88230e12) (w 0x182c215876d07ee 0x18bc43a823317f2 0x30641478daa814f 0x1874738412b90de)) (q (w 0x57613182d68263 0x57e48880b30d75 0xbc40c2c2c7121d 0x6563af887105e6) (w 0x182c16e865b0856 0x230a0cec1eb0096 0x676491819d019a 0xf9c220801d0526)))) (q (q (q (w 0x160c48741bb8a56 0xbdc2f5844f037f 0x14ac00d860b05ea 0x113a0ecc1bb077e) (w 0x243c2c184931602 0x248c14982cf0956 0xbdc36083bf03b2 0x6ec00d860b05ea)) (q (w 0x20c14941bb8a56 0x163c0dd819d0107 0x38b4640419d8a56 0x774288869b06ce) (w 0x9540ce89210c36 0x2020cec52b0b1e 0xbcc400804b0396 0xb6c295885905ee))) (q (q (w 0xe2c48741bb91ea 0x1d7c0e0820900a6 0xbcc178842b0102 0x21642c781bf05ee) (w 0x6ec10f82db0a56 0x6760ce88f5039a 0x1d7c0e08eeb0715 0x21640e6842b0102)) (q (w 0x14ac17b82f305e2 0x7448841bf8b06 0x16ca0ecc6110c2e 0x20ac0efc21f01f2) (w 0x20aa0fdc9150286 0x24540fd80190286 0x87c07c804e83f7 0x163c48a81431056)))))) (q (q (q (q (q (w 0xbdc3328af88467 0xc4c163423f85ea 0xbc448782458b16 0x8cc46182df05e6) (w 0x2c744914247839a 0x246c14282470cbe 0x91e14a8233033a 0x92617a82f304fd)) (q (w 0x1f140c2c75d0309 0xbc40e68247047e 0x73611988c305e6 0x91617982f10489) (w 0x244428883930469 0x182c30b82851242 0x163c12a86030c22 0xc1211ac19d1236))) (q (q (w 0x73447a81fb0c4e 0x1daa0cec19d1236 0x244405986bb030a 0x8cc4618235033a) (w 0x61643882f305e2 0x67617a82f30fbd 0x201a0e6c66b0491 0x1dac3ae838b00ba)) (q (w 0xbcc17880b30d76 0x24642c389110c2a 0x7ee4878871030a 0x7ec106801d0efd) (w 0x161c487401d84ea 0x199411f8ae1084e 0x7448c861503f7 0x8467e4233830a)))) (q (q (q (w 0x8cc47a81d70992 0x74204858d04aa 0x7ec47a4021830a 0x161c189838483f7) (w 0x28344918659121e 0x102448c82f305e2 0x7401081fb071a 0x760c289190c2a)) (q (w 0x243c010c2c710e1 0x13ac0ca879883f7 0x16240bc82f105ee 0x246430a801d1186) (w 0x1d7c010401d830a 0xbcc01041958f32 0x5e427587990ebe 0xbc417b88c30b12))) (q (q (w 0x243c0c289190c2a 0x761df801c830b 0xb6c0df4233819a 0x246c10f823311ea) (w 0x6144878591003a 0xbdc1788adc803b 0x61600e891d0afe 0xbdc32c85eb089d)) (q (w 0xbc401041bf85ea 0x10c038423385e6 0x107c06184330902 0x1d64585852f0aaa) (w 0xbdc17983830466 0x612021c90f0afe 0x246c2c989190c2a 0x1d6c5858b2d16d6))))) (q (q (q (q (w 0x247417b82f30eb2 0xbcc17881fb003a 0x7ee12288708187 0x11a420a82fd1229) (w 0xab423e848100e2 0x24642c9801b029a 0xbcc17881fb030a 0x2cb435f857f05ba)) (q (w 0x7448e82330eb6 0x164c021891a80e3 0x184430589191242 0x247403886b10c2a) (w 0xa4c167890f003a 0x1b22021c0c31246 0x2d8c48a40718422 0x8d617a82f30187))) (q (q (w 0x21c441581431229 0x1c449042458032 0x10bc20e8659048f 0x26a41cb875d1ade) (w 0x245417a82f305e2 0x248c12280430cfe 0x243c48886170526 0xb7400e891d0afe)) (q (w 0x30c48942459186 0xa4c30b8923048a 0xb7417a82f31222 0x7448e88c30afe) (w 0xe3c01981fa8187 0x15fc48982351246 0x1d6c5968184846b 0x12ac04182331232)))) (q (q (q (w 0x247416e8043046a 0xb4412c4233803a 0x246414287770082 0x2cb401281851236) (w 0x24544d4875b0ebe 0x248c0df820d03e2 0x12ac39f89210466 0xbcc17882350cfe)) (q (w 0x7448e857f05ba 0xf9c12340258086 0x94308860b03b2 0x230c021890f0186) (w 0xa1454f891a804b 0x2c2c0e68913023e 0xbc416387591512 0x21c447a82f705e6))) (q (q (w 0x9435883030c22 0x230c00e891d0afe 0x19ac0fd404184aa 0x6540c240439226) (w 0x10c08f82851232 0xb7412a82f305e2 0x6ec48d88f51186 0x8f2021c0250082)) (q (w 0x104021823f0cca 0x2474461857f05ba 0x9601288f5003a 0x185c020c15f10e1) (w 0x1d7401040439222 0xbc401280430ed6 0x8648788c305e6 0x1d74012c9a91229))))))) (q (q (q (q (q (q (w 0x243c17982f1085e 0x247448c857b05b6 0x1d7c01240c3803a 0x24845d1879902bf) (w 0xbc447a80c3016e 0x247448c82f705e6 0xf6a061c90f003a 0x5bc02985a50f56)) (q (w 0x1394275838b070a 0x10bc596875d160a 0xbdc17982f10822 0x247448c857b0042) (w 0x616061890f003a 0x6c01985950261 0x165403841318cae 0xe0c49141958042))) (q (q (w 0x130c0a6865b08a6 0x248409881951236 0x26a43ad8b2d1746 0x61432b826d122a) (w 0xbdc17982f1077e 0x7448e89190042 0xbc40af4131921e 0x243c00e891d05e6)) (q (w 0x1d6c3b4804082bf 0xbcc3d580530716 0x4c4061890f0042 0x57c3cc84eb02de) (w 0xbdc00e891d0af6 0x223a020c91905e2 0x10448d413184aa 0x247417b82f316d6)))) (q (q (q (w 0x1060af87a7003a 0x30c02083a51245 0xe9401040418042 0x199447a86591246) (w 0x6160688dfc8187 0xa9c0eb848d0052 0x65614283f50b2e 0x243c17982f10049)) (q (w 0x47c021876b0eba 0x65447a866b1226 0x7448e8255050a 0x42c03940258042) (w 0x42e01082a50752 0x24540218a531351 0xbcc1788d8d0956 0x10e487801d123a))) (q (q (w 0x10c158804d040d 0x140c882fb05fe 0x841fa85970216 0x1ac0514043803a) (w 0x196c48989230086 0x21641b1808d0cce 0x195c06180251236 0x9601080410b2e)) (q (w 0x10616d813111e9 0x2474215857d121d 0x57c0128041003a 0x7643088070804b) (w 0x24642cb860b1242 0x8601080250c2a 0x244c5b587a50339 0xdac100891b1246))))) (q (q (q (q (w 0xbdc179802104ea 0x1844358801d123a 0x34ea00ec915004a 0x7c46d402186b2) (w 0xa4c4b7401d803a 0x7e42f48c82804b 0x106308853307c6 0x10e1f3867d05dd)) (q (w 0x2222035c51309f9 0x196467640c38282 0x932085c6591112 0x140c1de41318cc6) (w 0xc41b687428283 0x2d94241832b06f6 0x741da84210832 0x3e64453415f82e6))) (q (q (w 0x1fea0c8c15302b2 0x745f3419d8932 0x220c09e88188377 0x8ea0e6c85f037f) (w 0xafc15041d987ea 0x81c26e82e483f3 0x8ce145882683f7 0x24cc4c98ba50335)) (q (w 0x10ac3af81268337 0x304144412782e6 0x7d211ac8831e8a 0x5cc0f941f582e6) (w 0x7de0b981f683e7 0x97a09cc1730271 0x5cc130423b82e6 0x8fe0b983b0847b)))) (q (q (q (w 0xfc2122c17307c5 0x5cc1f9424782e6 0x9360b987e88493 0x104212ac17307ed) (w 0x5cc213425782e6 0x97e0b9842a84b3 0x1b72130c173085d 0x740014263803a)) (q (w 0x9b600e86e08007 0x1d1a138c01d0dc5 0x744a0427f803a 0xa9e00e86d6854b) (w 0x28d2155c01d0db5 0x5cc22342ad803a 0xb1e00e8ce0856f 0x3892164c01d19dd))) (q (q (w 0x5cc25342cf803a 0xb6e00e8c7085a3 0x3c0216ec1730a51 0x7477242df803a) (w 0xbc600e8b4485c3 0x377a179c01d1db1 0x5cc24742f5803a 0x3f600e80fc85ef)) (q (w 0x5f217dc1730981 0x5cc0d4417d82e6 0x5d60b981748353 0x182217ec17309d9) (w 0x5cc27d42ff82e6 0xc2e0b984a28613 0x13fa040c1730101 0x5cc1e5431382e6)))))) (q (q (q (q (q (w 0xc960b98516863f 0x14ca194c1730a31 0x5cc0c0432b82e6 0x8760b9821c8303) (w 0x8a2056c1730159 0x5cc180422982e6 0x9be0b9826e8603 0x69a0c4c1730311)) (q (w 0x5aa0d3c01d02e6 0x740d7416b82e6 0x4e0b98012835f 0xd82055c1730155) (w 0x741b9433382e6 0x9e0b98026866f 0x43a19cc1730745 0x5cc1ea410f82e6))) (q (q (w 0xcfe0b984a88677 0x2a21a2c17315c5 0x2ba054c01d02e6 0x5cc128401d803a) (w 0x9460b984cc815f 0xae2020c1730081 0x5cc09842b982e6 0x23e40ca8ba48263)) (q (w 0x6005800082e7 0x5220cac3e708a9 0x185c05641498c26 0x36630d80d8815b) (w 0xae202bc61d00ad 0x161c01542b98886 0x6062c381808057 0x1fba193c607064d)))) (q (q (q (w 0x18440bf435b8c1a 0x4367a0810c82ff 0xe2180c59d0601 0x183c11440398b06) (w 0xa5e14b81f28453 0x94640c82510ff5 0x1fec43f8dbd110d 0x27542ad435d9106)) (q (w 0x51444188811166 0x3eb408f8f9c86c3 0xa8401a82a286cf 0x24dc13d882c806b) (w 0x20642be88088547 0x21aa1b5ca71028a 0xdac0ef88010b16 0x3e44ad436b9832))) (q (q (w 0xde6142845886e7 0x4cc66484b105f9 0x99c12f437f826a 0x99e2c38613062a) (w 0xe0e60c81230031 0xe1607c85d706dd 0x6660c80190706 0x8f21c1ca1b04ad)) (q (w 0x8bc3088917019e 0x12b46228244819f 0x8f21c3c611045e 0x134436f43898e56) (w 0x70c0e485cb054e 0x8fa1c5c155045e 0x11d40c4427b84f6 0x9521c6c62f05a2))))) (q (q (q (q (w 0xe262b18d5d0712 0x626432818910bd 0x8d422f847b0511 0x5a21c7c6111e8a) (w 0xa220b4c0bd0002 0x5dc36f82f305c2 0x7d40e481c302e2 0x72612a8a5103e6)) (q (w 0x2f406a802d0011 0x2e40008010805b 0x2e02000c88d1832 0xb8614580b99862) (w 0xea1c9c36b1e59 0xe6660c800f0516 0x44024811d0075 0xee60c802d0732))) (q (q (w 0x401d82e101b5 0x42016cc19005a 0x3424004c0090092 0x306401680971866) (w 0x5a4617403b911a 0x10dc30e8c97051e 0x306401680970012 0x2f400040db911a)) (q (w 0x6dc02440019832 0xb404b801105da 0x306400080df111a 0x4457e80088023) (w 0x223460c802d012e 0x17c416082528023 0x95c13b82270093 0x25a447e857f0392)))) (q (q (q (w 0x182c450896110f2 0xb404b8008817b 0x2f206fcc19111a 0xd8412840bd80b6) (w 0x21e405e880e823b 0xbd413b8048817b 0x95c3fd88050392 0x29440f9815503ea)) (q (w 0xcc2024c60b04aa 0x2eec34385cb096e 0x2741a982f50c4e 0x5141d0886f10fe) (w 0x125c0f981f50092 0x2f40bd811d1ace 0x1f3c52887c3092a 0x95412b877d0f62))) (q (q (w 0x6e40d683930492 0x1054248860b041e 0x33e417686830296 0x25406d8011003e) (w 0x20044468b8d005a 0xec60c80df01f2 0x4414580088023 0x223460c802d012e)) (q (w 0x259421689668013 0x4600c857b0af2 0x64004842d0e89 0x23f40b18254805b) (w 0x16c024c9670e5e 0x203c0918801134e 0xc340f88412812b 0x2a411c8205041a)))))))) (q (q (q (q (q (q (q (w 0x16c10b82af02f2 0x228400081150032 0x259447e880f12c2 0x4404a802d137a) (w 0x243a2818710f2 0x12443058c19111a 0xec4b4801f19f2 0x48c400400181b6)) (q (w 0xbaa000c0010023 0xa2c00083850446 0x223416982e90076 0x660c80090e8a) (w 0xde2004c2d50959 0x79c1eb402d84ea 0xf4c1ec81670966 0x17bc1ce82c704fe))) (q (q (w 0xbfc34383d28077 0x9dc1e0803b073e 0x296c3d887cf04f2 0x107412c824905f6) (w 0x27bc1498f188077 0xa94390831c812b 0x2761008454812f 0x8f204ac14d0129)) (q (w 0x8940fe40a9845e 0x2f60bc8d9f047a 0x24da06dc48510a9 0x265c44389a50616) (w 0x374410140df92ba 0x21da0a5cda504e2 0x21d443f8873056e 0x58e2f48e82829b)))) (q (q (q (w 0x59e15c8329124d 0x253a0b4c07d12cd 0x2cc0544187938a 0x22041da80388153) (w 0x21d455688771112 0x3e405c40398066 0xea0dbcc19035b 0xe5c19241c98a06)) (q (w 0x25744ce898f132e 0x2cc67c41e7926e 0x12f4138878e83eb 0x7160e2892683fb) (w 0x255a101c4951301 0xe041374223834e 0x9cc1e2423996f2 0x5c20c809684a3))) (q (q (w 0xcec15c8139065a 0xda412a86f9067e 0xed412f876106f6 0x764016401785fa) (w 0xa141fa840d0786 0x165c400402d8032 0x15602a8ed2812f 0x17a429884b70495)) (q (w 0x19a40e3840b0aba 0x92e14c823c83b3 0x94e0e3855d0a61 0x71e0e381e90a61) (w 0x9e600c86ff10a9 0x9fe57b83571639 0x15604f80b300a9 0x642b38c5f0135))))) (q (q (q (q (w 0x348413f845c8137 0x80419e8f05007e 0xfc044427f8032 0x8340f88b570136) (w 0x3b4a01fc0190402 0xfe04f803f03ea 0x2ac1ad80b102bd 0x1d7c37582b7062a)) (q (w 0x22612f87610eda 0x18c18484210759 0xdec133813500d2 0x31aa031c0011da6) (w 0x11140a4833b0842 0x2ac239847100c6 0x97c3b086eb0eda 0x1a60008ed3062a))) (q (q (w 0x12841a6836d00c5 0x26e0008ed3062a 0x4e41d680150e95 0x561f6842107d6) (w 0x4d4058814b194d 0x64404d8309069e 0x2cb412f87610ebe 0x476983b704ae)) (q (w 0x30541a780150137 0x9243d880011da6 0x2cb428189af0dd6 0x1d84183817d04ae) (w 0x26c031401584be 0x107404483710292 0x9243be80011da6 0x18e12f87610eda)))) (q (q (q (w 0x1ec43da801d1891 0x8dc47b401d883a 0x27e63c84628137 0x2c62b38b7b15e5) (w 0x56445584c51175 0x1f4397413582aa 0x7dc14d823c8293 0x14010414b8d62)) (q (w 0x5bc62b8d75007a 0xa14016811f0296 0x7c33481490b26 0x1640083f50402) (w 0x1a7c44c818b01a1 0x8600c84850202 0x30da068c3730fed 0x40647e896f0c6e))) (q (q (w 0x26dc04082711b09 0x20612c8b0b0396 0x52e494857d12d1 0x35a0aacb07126d) (w 0x1f402440d7887a 0x86c05c40498eaa 0xe2a0afc2ed0173 0x1f0c0f987550976)) (q (w 0x199412a8a5104ae 0x7b40fc82e48317 0x93c2e54191841e 0x6443aa818b0976) (w 0x5dc0b882c90f1e 0x1bb4139813b0152 0x3ac50d87c314a2 0x95c12a82450266)))))) (q (q (q (q (q (w 0x136c332822f071e 0x7c67c80b30c2e 0x62e7a280011da6 0xc5c68083690e35) (w 0x1db4211824d061e 0x7b601b861704be 0x194c11885e90655 0xc5c30d828f01fa)) (q (w 0x1adc20a859907d6 0x1d7c1a0803703da 0x4dc29a838f04be 0x11ec47e8397027e) (w 0x23fc44888f7120e 0x2cc30b8f450316 0x4769801f19f2 0x914139815e806f))) (q (q (w 0x2cc30b8665045e 0x4769801f19f2 0xdac0a540fd89a6 0xdc40080fd026f) (w 0x105c093414b8886 0x23f404d82b901da 0x23fc44888f708f6 0x3d140c58037071e)) (q (w 0x7c67c80b30c2e 0x52c01980011da6 0xdc07e8800806f 0x1e3c28a4037826e) (w 0x3ac16481c304da 0x12b448480350542 0x1bb412b87c3045e 0x5dc0a9866504aa)))) (q (q (q (w 0x6f40998296806b 0x200401ac191006a 0x1bb413980a902be 0x9541228a1b14a2) (w 0x3b4c059861704ae 0x33e411786650002 0x1f4468409b803e 0xe4c400404b8096)) (q (w 0x13a03ec4db0136 0x289c15081c11cd6 0x9cc15f825d0e46 0x1f410f815f05d6) (w 0x33e40598665045e 0x163c0008ed3003e 0xd201bc4d3006e 0x9cc12a86ed14a2))) (q (q (w 0x2a411780b3048a 0x185c33282571436 0x7c67c80011da6 0x1f606a82e4806b) (w 0x2e3a04dc6690291 0xbc40d782f3072a 0x215c0d0821302ee 0x3bc09d81f3068a)) (q (w 0x286c059813301ca 0x9543768a5104ae 0x72c0008ed30c2e 0x4ec4a8822281ab) (w 0x4cc079818d18c6 0x476980b30c2e 0xbc41398b8e81db 0x854109817705ca))))) (q (q (q (q (w 0xd144a882d3041e 0x3bc0c680ed0092 0x95c50d813301e6 0x3b4c30b825514a2) (w 0x5a400f8cf90002 0x3cc0d2818681db 0x50c0a280d081fb 0xa920a4c12301a3)) (q (w 0x34041a584cf082e 0x1f440808c37061e 0x119c0b683650756 0xb241a3878f0eca) (w 0xd140bb808105e6 0x4cc07780eb0276 0x5a40e580b301c6 0x954528825f0eda))) (q (q (w 0x3b4c30b82591616 0x6410084430002 0x24ac0d389388203 0x40411a833f026a) (w 0x97c37581690166 0x4060008ed30c2e 0x118c24280d50399 0xd140bb8081068e)) (q (w 0x38c09980ef01d6 0x3b4c30b825514a2 0x35600c82010002 0x2cc26d8101001a) (w 0x26c0b48801006e 0x33e40008ed30c2e 0x3b40d84101803e 0x40400680ed8136)))) (q (q (q (w 0x33e405986170136 0x20040008ed3003e 0x27e00c809e801b 0x5bc11e829903ed) (w 0x27c1ac803d18ae 0x164c05980e30266 0x95452882571436 0x27e0008ed30c2e)) (q (w 0x27c080cd670511 0xa1440083f50166 0x4769861704ea 0x34dc1a18f8a813f) (w 0x34041868a1d0852 0x9cc12083ab0676 0x5bc11e823b044a 0x2dec06b803d18ae))) (q (q (w 0x1db450d809f091a 0x2cc30b825f04ae 0xa140008ed319f2 0xb41fa859304ea) (w 0x29443958004813f 0x106c1d58d010ede 0x33e405989bf094a 0xfd40008ed3003e)) (q (w 0x197c05b8801006e 0xa7414f8724800b 0x3b4c05986170266 0x28ec0fb40d78002) (w 0x43c09c829b0dea 0x1fc01083b2821f 0x5bc06b810f00da 0x145bd803d18ae))))))) (w 0x2cc30b802d013e 0x20040008ed319f2 0x342c98275050a 0x1600f803707ea))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,215),(1,1805962143481282566),(2,594281042403576946266787504159),(4,65892213071122721715740727),(6,594281949540663515007697772575),(7,1376403),(8,786478),(9,2787895357116365719928943658884001375063564330),(10,1409989444846706267841311132618291012172505020402013298714),(11,11145299340365032924443149077004114021463477141526),(12,223),(13,15704481907),(14,502276880542348036640327637670635342782498),(15,183),(17,16174620825),(18,117660294545504),(19,69519949792188036769243178),(20,9076838540035581362345),(21,31435871731116696058249230),(23,1135043453391888462),(25,14630740083),(26,4243246588991260450847),(27,127006076198943),(28,5111746641952959411752182684966942),(29,1393962652810188404703934169537581915386077218),(30,14228750536),(31,42041866001037801908792351453073367063),(32,338962113688863826875970068935904906854422),(33,16846184635),(34,1466536),(35,619037123106330050234825261194),(36,6125867112460594565110772581916686),(37,15704899695),(38,11879702663),(39,130853696299176),(40,9335174027361318928498),(42,8080367521303252688919),(43,1121528814138777815),(44,136351656632435),(47,1401000),(49,21010446546805113751181749251010944666575808225306),(50,36876037883342183842832395),(52,11419342051821063350470067536162763397494074499098),(53,74357830308926940645998758),(55,16980353243),(56,1126036812014010482),(57,139100771664026),(60,47152460892017924084555818),(62,103365905424519),(63,6442835983),(64,1360506089331284964529885145927555652224368646),(65,1139541563112407227),(66,619036517499586986965376122995),(67,138550948356126),(68,1360510173384403433159866327768882421826863135),(70,128655411011707),(72,623994323983066610743913406543),(73,104580717454762406530474014),(74,15705260155),(75,16040910894),(76,16174686379),(77,128655343706171),(78,1040453574411542642),(80,1058448728715903022),(81,1139541563112407154),(82,1135026959375114318),(83,4827743369949594399563030559383582),(84,767558491911757384558173274143),(85,57496048109920639436951885544794873875),(86,11437373171306787553299),(87,309519770497352560928461611034),(88,76473450493254742402883760),(91,16711630971),(92,1450159),(93,138550948356192),(94,3992255382215388986484500770808938207860088854),(95,103371201177185291808202822),(96,131948911910927),(97,16912449561),(98,1121527161515540655),(99,135806129561714),(100,100949475365900790123454481),(101,132506923262127),(102,132506856153263),(103,11437499272096353927193),(104,11744845855),(105,1540267),(106,23112671027826352531017638631959170435037744324635),(107,304566497301206474445795090459),(108,136905372786856),(109,1139532216457232412),(110,76170813119880326979903527),(111,76171477274744365570220119),(112,626471413245801540925246644400),(116,5071211505195531821111457121525789),(118,4868357726708106312937100831612955),(124,11745435801),(126,981886977307828251),(128,302093036955842838672250716182),(130,1139543212648005808),(132,8634076146022420430995),(133,16912441459),(134,12618608874393092939858),(135,167438532869250701483889244315114698620942),(136,1139547610090455154),(137,119859250315291),(141,1139543212648005807),(142,61149599567608198254690246690708316207),(143,8338914727845095194738),(144,1071985366658318511),(145,1433696),(146,7708226811039982214491112785936441),(147,1360506088666468102922776332845163653019877390),(148,76171182126839186083020842),(149,16710582302),(150,16912711804),(151,138553095839774),(152,35667591841231097664561202),(155,1966191),(157,35667370210051597132808206),(160,113643491687327865483493432),(163,1278104),(164,1433631),(166,8486484176280622923806),(168,1080983763846643793),(170,1116976276444995662),(173,5030646720749273539746773452537990),(174,76171514199766513923571886),(175,1507503),(176,124804368777350),(177,1139531666702172277),(178,36876591411765184360210458),(179,56829162313792727170708881572274823190),(180,1917034),(181,309521886412797395996628443213),(182,194621209362531),(185,8855279428578206171247),(186,11437526317883373985814),(189,16107044961),(190,36876591425294127935930394),(191,36876480731300742438445082),(192,36876406926325443863912462),(194,74962477695186041887801512),(195,981886979790856219),(196,9298276037809067155484),(198,8855419042361449373723),(199,1433769),(201,1108014715849367727),(202,1040453572264058994),(203,529893348547294927373883531294),(204,8855473083362115846231),(205,100954161428880808236154894),(206,100949106403997718168330270),(207,104576584812092060111986699),(209,108203214782563297027104809),(211,170161456581009091720979981990146307538975),(212,2535603294400404419689998061371471),(214,1433753),(217,139104932790386),(218,16979828766),(219,175),(221,2028456387322359838346022978994186),(223,16107044893),(226,138553095839822),(227,896305464738879200473054060589),(228,1393962652810188404703934132644093767966973986),(230,16107405424),(231,15704998011),(232,8855473083357954695207),(233,136901748301977),(236,517289350357847253121635485988092060852269),(237,609138438938087850119729102987),(238,16980582641),(239,16174669977),(240,128654538793098),(241,14020592953043184468084),(242,842269898684211353),(243,614090803668837668365634642007),(247,1116976276981882910),(249,11142328842871013457934),(251,11142328842320922066958),(253,6369265930622406098538379128299570),(254,34458297014635613919461382),(255,302093036956077033001578782746),(256,16846119026),(257,1693489807252824152),(258,119859250684000),(262,16577650802),(264,16712130674),(270,41210814522697958975097109449846415374),(276,41542188424310558752676741256181407831),(281,131953811726448),(282,594248095448416812934851936278),(284,57491646418512806508072303291229487119),(285,11437512781245968597014),(286,11437512780695877238806),(287,4612231017211601027128),(289,100067571810419),(290,36876591425274334310449174),(291,36876702105755818997989401),(292,227057339383918),(293,767558489845577924317393674262),(296,13872784775889019633768),(297,896306371875979284963266093101),(298,237502699847790),(299,230905630081134),(300,228706606825582),(301,1085494518688997490),(303,235303676592238),(304,233104653336686),(305,1787947744971800582),(306,91277847448039477437923375),(308,34155991682703462462791694),(309,71031291772857637833588850),(311,37783396470472290853380176),(312,1841990940500246534),(314,16846250098),(316,9335038905074483724316),(317,37783396492997435614224409),(319,626470506329990305735010271346),(320,13651572516919498924133),(321,916151800548384033569820262416),(322,129208120270962),(323,1135033562417815654),(324,302093036955842829875822116878),(328,1135026963066347544),(329,16980295867),(337,1116976275706552375),(339,1751918947952836614),(341,1769933346462318598),(342,309519165997517732022256468002),(343,36876406926307849530499089),(348,4243246582945892982806),(356,15089702383366206349318),(359,511805451490984386646572047264783700131874),(360,4612231017211601059900),(362,119857236893723),(363,623997044324487282064853745838),(364,131956831281248),(365,15053106169082507141192),(366,4612217505313005895728),(367,14942074387581001416719),(369,12618009843414642122777),(375,15705333875),(376,247605841542286926641138581510),(377,14351832620417824284678),(379,36876591425269935727001638),(380,12027736546106740891654),(384,309521584070648512699276427352),(385,15436013623),(386,1108018015256690875),(388,4501469473131100495894),(389,37783175096029308653264927),(392,13355992209000642732067),(393,4353918048985189834794),(396,139100771729562),(397,12027664488512367419398),(399,1860055373500473391),(400,12550799517),(401,120409074057373),(403,103367622153040725921095702),(405,36876591452328371358941234),(409,4612231017211802509372),(410,8670816494189987315827),(411,20771581023421935140757281818489929759),(412,36876702119275416791998520),(413,36876591425291378552782870),(415,10551893420373029634070),(416,12322934001327489499150),(418,91277958146518317667762190),(420,1966192),(424,14020088512500851777563),(426,12175256455500821782538),(430,111230326070596804926627870),(433,15704932475),(434,6937420967582946143707958096347154),(435,8486520207831186456695),(437,909409),(439,11745304606),(442,126450683093023),(443,128658296397920),(446,981886985562972214),(447,846785747547234624033347854351),(449,170982246367342),(451,36876480744811541320384534),(452,4665404855890480290246141160054806),(454,386275075653531644854885113916),(477,1135035760837517435),(481,120410819158130),(483,12416122910),(484,131953073061937),(487,16712081504),(488,9335160513813859229871),(491,14020088513050138345532),(494,15643401989337891323963),(495,2072763),(499,16845856882),(500,14020088513050675347516),(506,16577781874),(508,9150697576126098096243),(510,135806129430642),(511,7505115550093174195750185911320626),(513,13577312605488242360368),(516,15436898419),(517,114852565098911132379734061),(519,2072765),(529,36876296178307006592376863),(548,129208120230002),(550,134705007009907),(555,1139547610761625714),(565,130856582307954),(579,138554908549235),(580,4353913519544891490351),(581,619044376919506660838981386354),(584,2031736),(587,4501469454986541129742),(588,100949106403997718168330257),(589,36876591425276533602074650),(590,34760565381070958293868591),(591,108208011521560239841525790),(594,1135043459901522009),(599,1117012560395837527),(602,1108018015256690802),(604,91277847348960285166002193),(607,41875550234860217680455808163259826290),(609,15705358563),(611,119857237147679),(613,102262836715550),(617,12482723871),(618,940910600227007776967636115516),(620,4501469454986473979918),(628,104581381537580950206963790),(632,9224218816401273864307),(636,1139547610090717298),(646,856725237389260524556575293466),(647,1860051525008474171),(654,916146359718113035512695078962),(656,75564763627946491797192819),(658,1134990677236408344),(659,1135039055748030576),(662,1278049),(667,116010692010099),(668,13577312604388730871887),(696,9298212935736029659259),(704,108203104088588605979025455),(720,136349643120727),(788,1035927973007777808),(845,1135039612953878697),(859,12322785372643577421855),(860,76171182144862937689841834),(884,3481969),(885,3514655),(886,3547451),(891,128655343706142),(896,14647165183078376472610),(900,117659959230487),(901,31131869222130632009891854),(902,846786653983299877028682457119),(911,34714767716475112885402438281566097306805923577890),(917,3547447),(924,13872496542762679066649),(930,2064508),(938,11142315338119512449038),(943,3514703),(944,3514715),(948,3449175),(950,3514711),(954,13651153631026661179442),(959,1126035162947895471),(971,3481959),(975,13355924648408021327914),(985,113643639274792352479641625),(989,11142342353119804121105),(993,3449203),(998,1121532109519282346),(1000,896344759624742105435148501034),(1002,100954456558775988602462255),(1010,1080992561818869790),(1024,1425454),(1040,1139543212648358057),(1042,11275534360),(1064,131946630225967),(1077,794702),(1094,156),(1097,916150590515340939752727003166),(1101,827016490278295077662042480654),(1113,131944684052510),(1118,16912810108),(1148,16108011631),(1186,1135033564565299302),(1197,1376272),(1222,128658296397854),(1229,138553095594014),(1242,131956831797359),(1244,1085498366912733360),(1246,1117019159009239136),(1247,1135009368933523471),(1254,8486484160886587252763),(1257,102815679881369),(1268,1966161),(1273,131957100691567),(1275,136353804632183),(1276,136354878374007),(1290,16644243576),(1293,3449143),(1294,136353804386393),(1309,3481903),(1312,119859250683934),(1318,2072760),(1320,3547439),(1323,1117010367546597430),(1326,9298240006267967332527),(1327,131957099716638),(1328,15436284006),(1348,3416411),(1358,83568722632727),(1361,15435948062),(1363,15704383518),(1375,1035930179346415643),(1384,8486484158686758821927),(1390,886400735498758529246915125295),(1391,1135043453391888414),(1396,1139545961427353775),(1398,114852565098911132447154205),(1399,9224444022773874122891),(1409,8191345281055680061587),(1410,3481963),(1413,3416427),(1422,9335137998015013798062),(1427,14020088508102268911676),(1429,13577366650333239574576),(1430,3449191),(1441,1507377),(1443,32040297801453765893636102),(1450,1121531563521802409),(1470,1126002722589614234),(1472,1376286),(1474,16980050077),(1479,11437373169657520209951),(1490,16108044399),(1494,16711622686),(1501,129208119345182),(1510,1139548160517701789),(1514,1126002723126485146),(1536,139100771729578),(1537,12617908281),(1538,8781442908838840983698),(1548,152),(1561,1974449),(1563,13355929156955920621615),(1569,11437373169657520111647),(1587,1058449279075721355),(1597,6936818044912077586578),(1598,1139545961628680379),(1602,1126036811812757726),(1606,16711549081),(1608,1121525515335483611),(1617,1139547610694869214),(1631,11585118260682304167978),(1636,12618090910408166268950),(1637,29922832695026112912244742),(1640,138548935098399),(1657,1126020315916615837),(1658,109416531346112680586731562),(1660,1490998),(1667,9113750042584395628682),(1675,9335137971074227364009),(1686,74357424408490929508499590),(1693,619041959399944847107890200714),(1696,11437526291494759424041),(1697,111829918476942290041921591),(1710,1035927976296177703),(1715,385039),(1732,15436415078),(1734,75566497802060347382907018),(1736,8670987648018593210506),(1737,119859250683982),(1743,108202661326189092844003375),(1745,6936818044912077586583),(1750,12685107230),(1761,108202698242195238399959087),(1764,111829881506892948957519927),(1780,16712081577),(1788,1135033558256771143),(1792,9298276032309361516649),(1801,103371201321300480420937750),(1809,422000315732401271932901431418968512651291),(1814,1859752),(1837,126449676247070),(1843,119859250683920),(1845,127005338452137),(1846,71939166783244619765596315),(1864,1035927975088218151),(1866,128658296397871),(1871,15704383535),(1894,12349472829),(1897,1753174),(1911,59822521210100598451419113466395688998),(1921,116010960470195),(1932,138554170359931),(1946,104576695600647841765384221),(1947,15435948079),(1954,16107036719),(1964,1121531563521417305),(1976,8043744286519219970071),(1998,126458199982199),(2006,126456051982451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570697 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xd1c18681db1a75 0x61c0a883410d6e 0x4cc079818d0226 0x1d7c08085931002) (w 0x33e4059861704be 0xfd40008ed3003e 0x3413a82851002 0x399a006c005006e)) (q (w 0x140068205028a 0x3600c809c800b 0x8f4139816f03f5 0x1bb412b8a1b048a) (w 0x9cc766402184aa 0x4dc0a48004805b 0xc34035803c800b 0x118c1b283c31372))) (q (q (w 0xb241a3876508ce 0x83c0b781770102 0x3ac09d8049068a 0x136c071813301de) (w 0x5a42c783f50166 0x954528825f0eda 0x110c0008ed30c2e 0x2cc08080190402)) (q (w 0x26c00280371002 0x33e40008ed30c2e 0x5b40e3403d803e 0xb2438e878f0432) (w 0x5140d0817705e6 0x61c09d8049068a 0x29440b480b30266 0x185c12c8b0b04aa)))) (q (q (q (w 0xf408080011da6 0x2cc30b84db0136 0x4769801f19f2 0x2004002859b006e) (w 0x1401b83f5096a 0x12a01ec1490032 0x1401b83f5096a 0x48201ec019007a)) (q (w 0x163c01e821f096a 0x6401b83f5000a 0x12145e6400589a6 0x5e405440378ce2) (w 0x47698cf9006a 0xd612b8a1b003e 0x144f9801f1f5a 0x69c4c8403d8136))) (q (q (w 0x33d4231404992e2 0x1ae00c8485006e 0x27610a821305e1 0x4ec024c0491315) (w 0x8ea04fc1cb09b2 0x9940bc820f1806 0x55c15f80490153 0x27c099816503fe)) (q (w 0x95452882571436 0x352024c01f19f2 0x27e0e5813309b2 0x2041b282f906a9) (w 0x2a43b187530e9a 0xafc00182630556 0x19c0308157045a 0xcfc144816503fe))))) (q (q (q (q (w 0x33e40598049013e 0x1bac3b68a1b14a2 0x3b4c12f825704aa 0x7c221811f06ce) (w 0x26c00289f30986 0xe400803d02d2 0x4fc61b85590595 0x1cec4b2898b02da)) (q (w 0x1a0c16f80a90f1a 0xafc50d8a511616 0xa240ab8227045a 0x95c12a82590092) (w 0x3e74059816503fe 0x47698cf901da 0x7c400803d0006 0x5a404d800513e6))) (q (q (w 0xf605983868007 0x57c147828d1049 0x1240d68a148093 0x3b4c0af82730672) (w 0x20ea040c1430002 0x50c040815f0466 0xc0918145102a 0x1a8a001c0050136)) (q (w 0x36c13c82d307fa 0x61c05d88550326 0x20600c80e30cae 0x8204fc15903f9) (w 0x33e405c802186d6 0x165400f80011f3a 0x8bc0008ed30166 0xd205cc01f19f2)))) (q (q (q (w 0x3e7405c8801136a 0x21aa05cc01f0002 0x1db41ba8491064e 0x3e7476980b304be) (w 0x1c400f8cf90002 0x1405c80d58b2a 0xdac00c80030cf6 0x5e412584d881b7)) (q (w 0x2cc099881501d7 0x20040a28cf91da6 0x36c4da82571436 0x1400f80011f3a) (w 0x68c281827c81db 0xb7c04f872d09ce 0x8f411d80ad044e 0x8d449788971d22))) (q (q (w 0x95c5968a1b003e 0x19c12f86eb067e 0x3be059828900c2 0x36c40089b501da) (w 0xc29581430172 0x476980051f3a 0x203a05cc01f19f2 0x24a412f875f0192)) (q (w 0x47ce89651da6 0x4cc07540c9803e 0x36e0008ed30166 0x2e416c80c912d1) (w 0x3f401e40b9800a 0x405c8cf91da6 0x2e407e403d803e 0x126c016823a8193)))))) (q (q (q (q (q (w 0x82410581c102de 0x3b4a016c2571436 0x352075c0010392 0x200206ac01904ea) (w 0xf406480d501de 0x147ce80030a56 0x7c67c80011da6 0x100a064c36b0286)) (q (w 0x83c4de880f00ea 0x33e42ca802d00e2 0x47ce82490f62 0x640298275003e) (w 0x70c0d182f0805b 0x8b411d82f7013e 0x35740338061013a 0x2cb401688010712))) (q (q (w 0x95c01e82891436 0x259416c8969030e 0x14ac05c80c912c2 0x2cc0028f9d0006) (w 0x7c67c80011da6 0xf631480d6805b 0x140a280d11002 0xb4359801f19f2)) (q (w 0x204385880080a7 0xa7414f805312ca 0xc002813301ca 0x33e40008ed30166) (w 0xe0168665003e 0x3e743148d67021d 0x476980b3000a 0xc359801f19f2)))) (q (q (q (w 0x51401681b71002 0x357403f810e80a7 0xc0db880100a6 0x3e74059802d0d66) (w 0x7c0008ed319f2 0x19c40354003800a 0x2afc19b8991005b 0x54c568817912e2)) (q (w 0x8bc07180f31c46 0x286c0e5801f02fe 0x2c2c12a8a5104ae 0x14e002830304b2) (w 0x1ae11582c10911 0x24a203acf371001 0x11ac50e8ed30612 0x144b281df00e2))) (q (q (w 0x7c47180550402 0x48202ac0190b1a 0xc040c591043e 0x20040258052813b) (w 0x7c67c8169013a 0x3e7410f802080a7 0x476980b3000a 0xd2010c01f19f2)) (q (w 0x3e74010880100ea 0x33e411780050002 0xc029858d003e 0x8640b682528043) (w 0xb244c8871d0f1e 0x5c40bb802d05e6 0x7cc1a28abf139a 0x38c09980db0276))))) (q (q (q (q (w 0x72c67c8ed30166 0x95452882571436 0x47ce82591616 0x205201ac005003e) (w 0xd40ff82bf0152 0x95c12a8a1b14a2 0x5a404088010096 0x147ce80030b36)) (q (w 0x33e40008ed30166 0x860108145003e 0x163410f818f009d 0x286c06d8814806b) (w 0x33e40008f9d04ae 0xd44008145003e 0xdac0018021000a 0x2cc7ce81008097))) (q (q (w 0x7c67c80011da6 0x2004025836b00a7 0xc0028021006a 0x2a415f849a8043) (w 0x286c52881cb01b6 0x48c12b82551002 0x2cc7ce837702d2 0x7c67c80011da6)) (q (w 0xf3c1fc404b92ca 0x1400f877f00aa 0x36a02ac0190cf6 0x15440085890706) (w 0x33e400180e3030e 0x259400f80011f3a 0x15600280210096 0xd4400858900a5)))) (q (q (q (w 0x844b2804b00aa 0x43a010c003000a 0x1acc14389bf02f2 0x1b408740358d62) (w 0x1acc1be8d9315a2 0x2c2025c66b0d62 0x1dfc08d80e1018e 0x14e00c858d043e)) (q (w 0x357403f803f021d 0x215407280531002 0x81405d8567006e 0x195c002801f11c6) (w 0x2dc33286b10d66 0xfe00180210136 0x1401e405381a2 0x33e40a280210d66))) (q (q (w 0x14c400801f007e 0xd4619827e807b 0x2cc33280050096 0x7c67c80011da6) (w 0x8404d80531002 0xe269803d0006 0x24dc15181550281 0x3722002c933125e)) (q (w 0x1f92010c0b5168e 0xd6444801f02ba 0x87c1768d17009d 0x2e0201ec58d163a) (w 0x1ce4411803f8046 0x143c3e7888715be 0x674400404b8c22 0xb8c4118c8d043e))))))) (q (q (q (q (q (q (w 0x12c02b8ed31cb6 0x21fc12f875f0eda 0x21bc43c84cb10e6 0xf430880031546) (w 0x314176404f8812 0xf2029c58d043e 0x36201ec8211c5a 0x2f419d40559bd2)) (q (w 0x194056809f016a 0x14ac0bc83151b3e 0x2cb412a872b04ea 0xfc0cb405784ae) (w 0x1bdc439888710fe 0x1d60ee8003003e 0x122400982bf02c5 0x19c41e888010396))) (q (q (w 0x64117861b0c22 0x44478184f88027 0x221c0f7827a80ff 0x6463e409d9046) (w 0x2a600c8c84813f 0x2c0a058c0190891 0x6402340b98032 0x2ee00c8d2c808f)) (q (w 0x328a05ec0191b19 0x6425f40c58032 0x32600c8ae8818f 0x28a068c0191921) (w 0x6408440a38032 0x35e00c819481ab 0xc1206cc01904b5 0x6404140db8032)))) (q (q (q (w 0x9d400c80708107 0x22cc6b384968033 0x9d410880e880e3 0x210c16288770012) (w 0x3860b0815a8013 0x2002072c5951001 0x60c40040e983ae 0x3be103880081db)) (q (w 0x2002079c1eb03c1 0x7ac4da40fd83aa 0x43e10d88008213 0x2002026c04d1001) (w 0x36444004111980a 0x46e73688008227 0x200208fc1eb05ad 0x3e440040c98192))) (q (q (w 0x32e065880081f3 0x200206ac1eb01a9 0xeec40040d781ae 0xa601488008243) (w 0x2002091c26b1001 0x7ac0cc413394ba 0x3360668800826b 0x200209bc36f1001)) (q (w 0x34400413982e6 0x4ee0f583c8801b 0xd20a0ce6b1001 0x124400403583d6) (w 0x14e02988008093 0x20020a4c15f1001 0x476940818102 0x5460bc849e8297))))) (q (q (q (q (w 0xec59688890192 0x7c1fc84cb04ae 0x219c0a586170002 0x220c281857b10f6) (w 0x326001887f110e 0x15540a9c0370a59 0x185c439801d0a72 0x220c281814b10ce)) (q (w 0x324221887f110e 0x3aa00ec00310f2 0x52c30b8889010e 0x3262bd887b10ce) (w 0x1ec4139835d0291 0x7452082490672 0x185c441857b0192 0xc43c888710fe))) (q (q (w 0x159c0a9401d8296 0xfa064c00310f2 0x21cc0cb81538006 0x21c443887f003e) (w 0x4001801d0192 0x32656f8d42810f 0x21dc5208153014d 0x742c68aa3010e)) (q (w 0x760018001110e 0x1c2043cbad0291 0x21c001887f016e 0x21ca038c003003a) (w 0x13c038405780ae 0x74038858d0032 0x53c24c886a8033 0x3dc05a82a70df6)))) (q (q (q (w 0x8bc05780cf047a 0x2b412f875f10ce 0x1cac43f805302f2 0x45443b80b704aa) (w 0x2a8c43780190012 0x1c40ee888910f2 0xc0a58617003a 0x2a8c038805300ae)) (q (w 0x52c30b801d016e 0x26001887f10de 0xce413981510291 0x21fc43c80011106) (w 0x185c4c68257165a 0x21bc004809b0296 0x1d200cc003110e 0x7600480190002))) (q (q (w 0x7a416182db07ad 0x14142838ccb04e2 0x370c6cf8065197e 0x2d404081cb04ca) (w 0x21cc086832700f6 0x219c00f801d1112 0x1f6c440887f10f6 0x9543768a510492)) (q (w 0x263412b8b2d0ed2 0x21bc004809b0c2e 0xc43c8887083a 0x1fa00cc0190296) (w 0x2d0c132401d803e 0xb8c411828f0292 0x29443b480191cb6 0x26c4c6825504ae)))))) (q (q (q (q (q (w 0x21e443f80091102 0x52c30b800310de 0x225c07589388013 0x185c4958933126e) (w 0x10200cc9290296 0x4dc54e4041876a 0xdac027c617048a 0x524139822f0296)) (q (w 0x2c4001886f10f2 0xc05884cb0012 0x297c02740538012 0x52c051822f0102) (w 0x14c0048097039e 0x524139800310de 0x15e0018aa6809f 0x3443b8137014d))) (q (q (w 0xf1c04b841d047e 0x9cc027888900ae 0x52c00080030292 0x14c0088009039e) (w 0x2e041458a4c801b 0x220c2bf82471046 0x8bc006814b007a 0x245dd84cb10de)) (q (w 0xab201ec003110e 0x1f6c13b8125075e 0xcac37481ab0a12 0xf7401d8249047e) (w 0x107411786170afe 0xdac025404f8296 0x222456f804f1106 0x21bc0068887007a)))) (q (q (q (w 0x132c43c887b10ce 0xf600180091776 0x3dc07a87c30041 0x15fc0be82570082) (w 0x21dc4cd8883076a 0x186c0688055018a 0x136c0a58617007a 0x8bc2958867001a)) (q (w 0x245dd84cb10de 0xc43aa40218006 0x1bc417280fb041e 0x8fc38083b904e6) (w 0x2b7c035840b0eea 0x219c221802d1112 0x9243ed81cb10f6 0x95c3e1825514a2))) (q (q (w 0x38c44382591616 0xb64218489057e 0xb443b81b50191 0x12246a081171086) (w 0x1cac0b4822f02fe 0x3a7c12b87c304aa 0x21e4443841d0c2e 0xc0da402d8296)) (q (w 0xc600188790a5a 0xb0c0ec82250911 0x220c34d8b80807b 0xfd4100803d0e3e) (w 0xb43ed88671112 0x1ec40b4888709b6 0x3a7c12c8b0b0492 0x1bdc018814b0c2e))))) (q (q (q (q (w 0xc006886f0042 0xc4c439402d8012 0x210c23780928063 0x185c74f82591512) (w 0xf643b814b10f2 0x9bc3fd80770971 0x21dc01e81b51112 0x21e44378887005a)) (q (w 0x3a7c12a8a5102d2 0xc01086f7001a 0x4a016c14b0c2e 0x10ec0a3401380de) (w 0x30dc2aa8051006e 0x4c00e81b3096e 0x2c2c0b4886f0012 0xc37b8e9f04b2))) (q (q (w 0x472009c14b0c2e 0xd461b84b7023e 0x5a443c801f0026 0x2c2c12487b110de) (w 0x1bdc0068e9f04b2 0x52c30b80030042 0x2e12009c009005a 0x10416a8a9d051e)) (q (w 0x21dc0a5822f02fe 0x6d415f8078806f 0x12dc61b855508ae 0x5a40e58037003a) (w 0x3a7c12c8b0b10de 0x185c01086f7001a 0x24016861b0296 0x76001801310ee)))) (q (q (q (w 0x21dc00e80350061 0x5a40e5802d0026 0x185c001886f0042 0x33e400680090296) (w 0x60440f4003803e 0x66a004c9911272 0x59a006c9590182 0xa009c25f0eda)) (q (w 0x23c121401d852a 0x4cc00180731802 0x8600180e90812 0xc149820d013d) (w 0xd7c063402d81ca 0x46c07681230142 0x394716810f01de 0xb4001813301d2))) (q (q (w 0xa010c01f0042 0x19fc679402d87be 0x50c02440318006 0xa01bc011006b) (w 0x3a4001403d8cfa 0x12608380028083 0xa025c2b10005 0xacc001404f8206)) (q (w 0x14e166800280a3 0xa02ac0ff0005 0xaf400140578576 0x1ae15a800280cb) (w 0xa037c67f0005 0x3f4001407187ce 0x1de154800280eb 0xa03ccc670005)))))))) (q (q (q (q (q (q (q (w 0x1ae4001407b8172 0x1ce039800280ff 0xa040cda30005 0x74c00140878226) (w 0x24e6d68002811f 0xa04dc1e50005 0x2df4001409f89e2 0x28e4e980028143)) (q (w 0xa053cbd50005 0x35400140ad8196 0x2d63e68002815f 0xa05bc0d70005) (w 0x8a400140b98a42 0x31606c80028183 0xa063c3350005 0x36c00140c98632))) (q (q (w 0x33e09980028197 0xa068c3230005 0x23400140d58526 0x2160428002811b) (w 0xa06bc3210005 0x7409540cd819a 0x20e0418002803b 0xa012c0250005)) (q (w 0x4e400140438086 0xe63d800281b3 0x168420e809b10c5 0xeac02f810d021e) (w 0x4403a806f017a 0x26c024852c8137 0x14b204dc0110296 0x1f442040bd822a)))) (q (q (q (w 0x15c4061812100ee 0x97c04683630cb6 0x4405e809b0eda 0x3e74010816913e6) (w 0x1d601680750002 0x211442b865b01d5 0x734096886310b6 0x4406a8031017a)) (q (w 0x1d40b4800113e6 0x47ce802119f2 0xde01b801c8043 0x24da010c01f0042) (w 0x1074443898f0e1a 0x27e4769810d14ae 0x334056802080eb 0x3dc400940218042))) (q (q (w 0x1d420e83b5029a 0x1db400880010296 0x102406789f304be 0xb4248803313f2) (w 0xc9c00240138042 0x44fc8a610e12 0x17a002ccf90296 0x52c0f3800501f2)) (q (w 0x92412f87cf0eda 0x27e401080411e32 0x14b203ac8f9005a 0x4c03880750142) (w 0x704020812880eb 0x106416783e880fb 0x5d418482770c76 0x8940a580b3171e))))) (q (q (q (q (w 0x1f402b8065057e 0x92439587cf0fb6 0x25bc4a7865d04aa 0x25b44b288a11252) (w 0x1d4471896910f2 0x4c038802d11f2 0x21a009c9f90042 0x1c601e80e515de)) (q (w 0x124471680f90009 0x1db412487cf00e2 0x1647c89f904be 0x3ac4aa8239125d) (w 0xa246fc85570622 0x97c3b080b30846 0x52c20e8261160a 0x21fc075888880eb))) (q (q (w 0x24ca03ac07510ce 0x262c441895900c6 0x10741018075115e 0x1f3c002816903ce) (w 0x52c47c80e30492 0x44fc8cf901aa 0xa4407c8e2c800b 0x25409780710286)) (q (w 0x8400080d5000a 0x22400a40058026 0xb44b7865d00d2 0xb644a789290296) (w 0x25b44b289611142 0x38c002896910f2 0x1601089f90026 0x4400280350039)))) (q (q (q (w 0x1952009c0ad000b 0x4c0664015816a 0x2692002c01f000a 0xc4a009c95d0cba) (w 0x222443988770fca 0xccc476401d9102 0x8647888eb11e6 0x21ca01ac6bd013d)) (q (w 0x202a01cc87f0072 0xe6c10e40638506 0x2f40c4406980ba 0x25c041801101a2) (w 0xed4059833a80e3 0x3b4c05f84af14ae 0x1d602c825f0eda 0x624043c05301a5))) (q (q (w 0x25c0418011017a 0x22600280b7000a 0x1af402180290309 0x1404b808900ca) (w 0xa403b80d28053 0x50400780b88087 0x504022400f800a 0xa60218029000a)) (q (w 0x10e01480410199 0x334021803d001d 0x1401480c50052 0x12c0388004801f) (w 0x5141bf880c8053 0x2e9402c807d0296 0x143405982890082 0x1db43b080830052)))))) (q (q (q (q (q (w 0x52c67c8ba504be 0xd8c0718005012e 0x10402c800f0096 0x42014c041019a) (w 0x10e02480118a5a 0x203202cc0970105 0x1f4402e81690f3e 0x70402a848b096e)) (q (w 0x400283f500a2 0x2cc1448261160a 0x10402583630296 0x36402c801d01c6) (w 0x44fb8cf90382 0x14008800f0086 0xa406280410052 0x13c070401d800a))) (q (q (w 0xa6002809700aa 0xa601480530069 0x154014804d0221 0x740088005012e) (w 0x2b4066400f801e 0x2dc002400f801e 0x1601b801f001e 0x22cc0e887bb0c51)) (q (w 0x28ec6b3802703ee 0x34a007c10904c2 0x42c0074011881e 0x140e080111f5a) (w 0x11a41688008801f 0x4241a4807b0faa 0x4f444940099ace 0x1f0c0048283025a)))) (q (q (q (w 0x42412f82570ebe 0x85c13440098312 0x207c49c8e011bf2 0x359c00486590a4e) (w 0x14dc04580bb1da6 0x1b0c15f8007044a 0x31c05080b900ca 0x1024002803d00fe)) (q (w 0x2600780731f5a 0x255a008c4d502d1 0x207200ec333071a 0x9e443898f055e) (w 0x26444cc8e010b01 0x6fc00d8027003a 0xafc02980210312 0x42400d82610f2e))) (q (q (w 0x2e4057801d9f5a 0x1472010c073013e 0xffc01c806300d2 0x89429b80070176) (w 0x7403580030102 0x1f0c01086bd00de 0x3eb4004801b04ae 0x3c03980050212)) (q (w 0x2d5429180468007 0x2c03d844d0ca2 0x17a47ac810c8013 0x13a444d8131076a) (w 0x97c3af876d0ec2 0x3b4c6b380090066 0x14dc045828d0176 0x1b0c0228007044a))))) (q (q (q (q (w 0x31c05080b900ca 0x3eb4204803d00fe 0x2232003c0730212 0x42004c00f0142) (w 0x4b415f82490fb6 0x4247d6801b00a6 0x1942008c053039a 0xb9c0dc8015090e)) (q (w 0x440358045051a 0x1c00486bd00de 0x1400780730006 0x41400580f28007) (w 0x32420780990486 0x78c02b400780e6 0x310a004c03d0a96 0x3bbc197831b0356))) (q (q (w 0x5e42c48add09ce 0x41fc80ca8017 0x13640e08064801f 0x17c0044011807a) (w 0x2c2e2858d1bd2 0x77449c879d0e9e 0x1b403082df04e2 0x3c317801100ce)) (q (w 0x8f40ab82250462 0x95c3ed87971436 0x16240bc824904c2 0x2cc2cd8fad000a) (w 0xc204814b19f2 0x32c6f483f88013 0x400180091b12 0x9cc5a184968013)))) (q (q (q (w 0xbb4110895a8017 0x8ec139800b00b6 0x52c67c80b302f2 0x1474a82571436) (w 0x9cc3d9400b9f5a 0x37a41768837131e 0x26446c482210046 0x9243e7800b01aa)) (q (w 0x3eb400280091d2a 0x260a580010006 0x2e5c08de9001d 0x2c440849d10e5) (w 0x52c67c800910fe 0x1492004c003000a 0x1c06188bd0046 0x1400180090cb2))) (q (q (w 0x1e01e80a88007 0x3322004c0490109 0x210a005c95f094a 0x21e40498aed0012) (w 0xb440f400980de 0x19640008025028a 0x460438030801f 0x25b44948351067d)) (q (w 0x446688189027e 0x1c67c80b3005a 0x9243ed825f0dd6 0x3d140a5860f001e) (w 0x3cd40c4400f800a 0xa0a00ac14b098e 0xcfc07180a7044a 0x1f0c12f86eb0166))))))) (q (q (q (q (q (w 0x52c307803304ae 0x760a2800101aa 0xbc49380a50181 0x354019814b003a) (w 0x6ea00ec0530002 0x2ac078841902d6 0x253c70985eb002e 0x25a44b689291142)) (q (w 0x3540058015003a 0x1bac67c80b300ea 0xa0412f87610eda 0x3d1401982570f86) (w 0x2e000814b0c1e 0x10640dd8391024d 0x2ac036833b033e 0x24e445d83b50572))) (q (q (w 0x1bac4af899f134a 0xcc12f87610eda 0x2a00acf450c1e 0xf400284db001e) (w 0x3444464007800e 0x1c00280af0486 0x22340478c18801f 0x257c0738864802f)) (q (w 0x21741858852803b 0x46459389568043 0x7401080e7022e 0x42748091067e) (w 0x1f6c12f87610dd6 0x52c307801b0492 0x1404128401d9e8a 0x1af435f84f505d2)))) (q (q (q (w 0x136c03a800b061a 0x542f582490f9e 0x95c3e1828101aa 0x2cc0008f450c1e) (w 0x74029814b19f2 0x3c00b80d501be 0x52c67c80b30002 0x1c00d82ef000a)) (q (w 0x2e008888c800f 0x2234007cc3301ad 0x1244464007800e 0x402008c0070006) (w 0x2cc30780110066 0x1479b814b19f2 0x7c003800301c6 0x253c075895c8007))) (q (q (w 0x1e44e895512b2 0x266c23b82cf0011 0xc04285827708d2 0x1f3c3ed803b047e) (w 0x219c307857f0492 0x196400f8cf910f6 0x406a8adf1112 0x52c00b8887083a)) (q (w 0xfc04e400990f2 0x5c004888306d6 0x222400f8cf910f2 0x14001800101aa) (w 0x9409d8b2a8007 0x85c16e400992d2 0x2c2008c95f101a 0x140c01540038006))))) (q (q (q (w 0x144a280dd0026 0x71400c4013803e 0x25440034015925e 0x54137817b0026) (w 0x33e43a28491026a 0xc00b89f90296 0xb400f8f4513d2 0xe0028d670016)) (q (w 0x28c03c8e2d1a0d 0x32c60c805301a6 0xe0058003111a 0x44428846d0351) (w 0x27a40068b2b0012 0x1d1418f87b10922 0x27dc12f875f02d2 0x3a7c00b801f0002))) (w 0x2c0018f19000a 0x446800f005a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h16 h72 h79 h86 h90 h95 h96 h97 h103 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570697 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3900 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1167,Z2206,(R Z3017 u90 90)⟩,⟨⟨(R u1 Z426 1),(R Z3976 u79 79),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 Z1426 96),Z2363,Z3175⟩,⟨⟨Z651,Z4058,Z651,Z651⟩,(R u98 Z1736 98),Z2647,Z3489⟩,⟨⟨Z948,Z4149,Z948,Z948⟩,Z1962,(R u63 Z2817 63),Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3918,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1226 96),Z2231,(R u127 Z3055 127)⟩,⟨⟨Z515,(R Z3999 u112 112),Z515,Z515⟩,Z1469,(R u63 Z2396 63),(R Z3225 u128 128)⟩,⟨⟨Z715,Z4099,Z715,Z715⟩,Z1782,Z2692,Z3566⟩,⟨⟨(R u18 Z971 18),Z4165,(R u18 Z971 18),(R u18 Z971 18)⟩,Z2031,Z2865,Z3801⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3939,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1283 u90 90),(R Z2275 u112 112),Z3094⟩,⟨⟨Z554,Z4018,Z554,Z554⟩,Z1507,Z2525,(R u127 Z3255 127)⟩,⟨⟨(R u16 Z782 16),Z4117,(R u16 Z782 16),(R u16 Z782 16)⟩,(R u98 Z1840 98),Z2735,Z3620⟩,⟨Z1023,Z2093,(R Z2911 u128 128),Z3835⟩⟩,⟨⟨⟨Z314,Z3958,Z314,Z314⟩,Z1367,Z2325,(R u63 Z3135 63)⟩,⟨⟨(R Z617 u80 80),Z4040,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u63 Z1573 63),Z2602,Z3325⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4133 u112 112),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R (R Z1900 u97 97) u103 103),Z2768,Z3697⟩,⟨(R Z1072 u86 86),(R u98 Z2157 98),Z2960,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3906 u72 72) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1179 u95 95),Z2214,(R u63 Z3024 63)⟩,⟨⟨(R u65 Z443 65),(R Z3980 u79 79),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1430,Z2375,Z3196⟩,⟨⟨Z663,Z4062,Z663,Z663⟩,(R u98 Z1742 98),Z2664,Z3496⟩,⟨⟨Z952,Z4153,Z952,Z952⟩,Z1983,(R u63 Z2824 63),Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3924,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1239,Z2240,(R u127 Z3062 127)⟩,⟨⟨Z524,Z4006,Z524,Z524⟩,Z1478,(R u63 Z2402 63),(R u63 Z3232 63)⟩,⟨⟨(R Z720 u80 80),(R (R Z4105 u103 103) u112 112),(R Z720 u80 80),(R Z720 u80 80)⟩,(R (R Z1798 u97 97) u103 103),Z2699,Z3578⟩,⟨(R u18 Z983 18),(R (R (R Z2062 u72 72) u103 103) u112 112),Z2873,Z3809⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3944,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1293 18),Z2297,Z3112⟩,⟨⟨(R Z561 u79 79),Z4024,(R Z561 u79 79),(R Z561 u79 79)⟩,(R Z1521 u32 32),Z2541,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨(R u16 Z790 16),Z4121,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1854,Z2747,Z3641⟩,⟨Z1037,Z2109,Z2933,Z3841⟩⟩,⟨⟨⟨Z318,(R Z3962 u79 79),Z318,Z318⟩,(R Z1388 u95 95),Z2329,(R u63 Z3139 63)⟩,⟨⟨Z628,Z4044,Z628,Z628⟩,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2619,Z3335⟩,⟨⟨(R u82 Z901 82),(R Z4137 u112 112),(R u82 Z901 82),(R u82 Z901 82)⟩,(R u34 Z1910 34),Z2782,Z3719⟩,⟨(R u18 Z1089 18),Z2170,Z2965,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3910 u72 72),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1185,Z2221,(R u63 Z3031 63)⟩,⟨⟨(R u65 Z450 65),Z3985,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1440,(R Z2379 u112 112),Z3201⟩,⟨⟨(R Z668 u79 79),Z4081,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1752,Z2678,Z3536⟩,⟨⟨Z962,Z4157,Z962,Z962⟩,Z2014,(R u127 Z2841 127),Z3784⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3930,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1251,Z2253,Z3073⟩,⟨⟨Z530,Z4010,Z530,Z530⟩,Z1490,(R u16 Z2448 16),(R u63 Z3237 63)⟩,⟨⟨(R u16 Z725 16),(R Z4109 u103 103),(R u16 Z725 16),(R u16 Z725 16)⟩,(R u34 Z1811 34),Z2722,Z3591⟩,⟨(R u82 Z999 82),Z2068,Z2884,Z3826⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),Z3950,(R (R (R Z296 u66 66) u72 72) u86 86),(R (R (R Z296 u66 66) u72 72) u86 86)⟩,(R u18 Z1306 18),Z2303,(R Z3119 u128 128)⟩,⟨⟨Z593,Z4029,Z593,Z593⟩,Z1536,(R u34 (R u18 Z2561 18) 34),(R u63 Z3269 63)⟩,⟨⟨(R (R u16 Z803 16) u32 32),Z4125,(R (R u16 Z803 16) u32 32),(R (R u16 Z803 16) u32 32)⟩,Z1868,Z2751,Z3661⟩,⟨Z1046,(R u34 Z2119 34),Z2940,Z3859⟩⟩,⟨⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z3967 u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,(R Z1393 u95 95),Z2335,(R u127 Z3153 127)⟩,⟨⟨Z633,Z4048,Z633,Z633⟩,(R u34 (R u1 Z1663 1) 34),Z2632,Z3445⟩,⟨⟨Z922,Z4141,Z922,Z922⟩,(R u98 Z1936 98),(R Z2802 u86 86),Z3733⟩,⟨Z1151,Z2191,Z2978,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3914 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1208 u32 32),Z2226,(R u127 Z3045 127)⟩,⟨⟨Z498,(R Z3994 u103 103),Z498,Z498⟩,Z1464,(R u63 Z2388 63),Z3221⟩,⟨⟨(R u16 Z675 16),Z4091,(R u16 Z675 16),(R u16 Z675 16)⟩,Z1765,Z2682,Z3542⟩,⟨⟨Z966,Z4161,Z966,Z966⟩,Z2020,(R Z2855 u103 103),Z3791⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3935,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1274,Z2265,Z3086⟩,⟨⟨Z542,Z4014,Z542,Z542⟩,(R Z1496 u95 95),Z2499,(R u63 Z3245 63)⟩,⟨⟨Z750,(R Z4113 u103 103),Z750,Z750⟩,(R u98 Z1829 98),Z2729,Z3596⟩,⟨(R u82 Z1009 82),Z2080,(R Z2906 u128 128),Z3830⟩⟩,⟨⟨⟨Z307,Z3954,Z307,Z307⟩,Z1361,Z2311,(R u63 Z3125 63)⟩,⟨⟨Z601,Z4034,Z601,Z601⟩,(R u63 Z1568 63),(R u98 (R u82 Z2587 82) 98),Z3318⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4129,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1886,Z2757,Z3682⟩,⟨Z1065,(R u98 Z2148 98),Z2948,Z3868⟩⟩,⟨⟨⟨Z406,(R (R Z3972 u79 79) u112 112),Z406,Z406⟩,Z1403,Z2343,(R u127 Z3163 127)⟩,⟨⟨Z639,Z4054,Z639,Z639⟩,(R u34 Z1719 34),Z2643,Z3467⟩,⟨⟨Z935,Z4145,Z935,Z935⟩,(R u98 Z1948 98),(R u63 Z2808 63),Z3741⟩,⟨Z1156,Z2197,Z2997,(R Z3896 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3901 u72 72),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1168,Z2207,Z3018⟩,⟨⟨(R u65 Z434 65),(R Z3977 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1427 96),Z2364,Z3177⟩,⟨⟨Z652,Z4059,Z652,Z652⟩,(R u98 Z1737 98),Z2652,Z3491⟩,⟨⟨Z949,Z4150,Z949,Z949⟩,Z1971,(R u63 Z2820 63),Z3761⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3919 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1231 u72 72) u86 86),Z2233,(R u127 Z3056 127)⟩,⟨⟨Z518,(R Z4000 u112 112),Z518,Z518⟩,Z1470,(R u63 Z2398 63),(R Z3226 u128 128)⟩,⟨⟨Z716,Z4101,Z716,Z716⟩,Z1792,Z2693,Z3574⟩,⟨⟨(R u18 Z972 18),Z4166,(R u18 Z972 18),(R u18 Z972 18)⟩,(R (R Z2058 u103 103) u112 112),Z2870,Z3803⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3940 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1285 u90 90),Z2276,Z3096⟩,⟨⟨Z558,Z4020,Z558,Z558⟩,Z1509,(R Z2537 u97 97),(R u127 Z3257 127)⟩,⟨⟨(R u16 Z784 16),Z4118,(R u16 Z784 16),(R u16 Z784 16)⟩,(R u98 Z1841 98),Z2736,Z3632⟩,⟨Z1025,Z2096,Z2912,Z3837⟩⟩,⟨⟨⟨Z315,Z3959,Z315,Z315⟩,Z1369,Z2326,(R u63 Z3136 63)⟩,⟨⟨Z618,(R Z4041 u112 112),Z618,Z618⟩,(R u96 Z1643 96),Z2604,Z3327⟩,⟨⟨(R u18 Z890 18),(R Z4134 u112 112),(R u18 Z890 18),(R u18 Z890 18)⟩,(R (R Z1901 u97 97) u103 103),Z2778,Z3703⟩,⟨(R Z1074 u86 86),(R u98 Z2160 98),Z2961,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3907 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1180 u95 95),Z2217,(R u63 Z3025 63)⟩,⟨⟨(R u65 Z446 65),Z3982,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1437 96),(R Z2376 u112 112),Z3198⟩,⟨⟨Z664,Z4063,Z664,Z664⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2665,Z3500⟩,⟨⟨Z953,Z4154,Z953,Z953⟩,Z1984,(R u63 Z2826 63),Z3765⟩⟩,⟨⟨⟨Z139,Z3926,Z139,Z139⟩,Z1242,Z2242,(R u127 Z3063 127)⟩,⟨⟨Z525,Z4007,Z525,Z525⟩,Z1479,(R u127 Z2420 127),(R u63 Z3233 63)⟩,⟨⟨(R Z721 u80 80),(R Z4106 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1799,Z2700,Z3579⟩,⟨(R u18 Z985 18),Z2064,Z2880,Z3813⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3945,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1297 18),Z2299,Z3113⟩,⟨⟨(R Z564 u79 79),(R Z4025 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,(R Z1526 u32 32),(R u34 (R u18 Z2551 18) 34),(R u63 Z3265 63)⟩,⟨⟨(R u16 Z792 16),Z4122,(R u16 Z792 16),(R u16 Z792 16)⟩,Z1855,Z2748,Z3642⟩,⟨Z1038,(R Z2112 u97 97),Z2934,Z3848⟩⟩,⟨⟨⟨Z319,(R Z3963 u79 79),Z319,Z319⟩,(R Z1389 u95 95),Z2331,(R u63 Z3140 63)⟩,⟨⟨Z630,Z4045,Z630,Z630⟩,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2620,Z3337⟩,⟨⟨(R u82 Z909 82),(R Z4138 u112 112),(R u82 Z909 82),(R u82 Z909 82)⟩,(R u34 Z1911 34),Z2787,Z3721⟩,⟨Z1129,Z2172,Z2966,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3911 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1186,Z2222,(R u63 Z3035 63)⟩,⟨⟨(R u65 Z452 65),Z3986,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1444 u90 90),(R Z2381 u112 112),Z3211⟩,⟨⟨(R Z670 u79 79),Z4083,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1754,Z2679,Z3538⟩,⟨⟨Z963,Z4158,Z963,Z963⟩,Z2016,(R u127 Z2843 127),Z3786⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3931 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1254,Z2257,Z3074⟩,⟨⟨Z531,Z4011,Z531,Z531⟩,Z1493,(R u16 Z2450 16),(R u63 Z3238 63)⟩,⟨⟨(R u16 Z726 16),(R Z4110 u103 103),(R u16 Z726 16),(R u16 Z726 16)⟩,(R u98 Z1826 98),Z2724,Z3593⟩,⟨(R u82 Z1000 82),Z2070,Z2886,Z3827⟩⟩,⟨⟨⟨Z300,Z3951,Z300,Z300⟩,Z1311,Z2304,(R Z3120 u128 128)⟩,⟨⟨Z594,Z4030,Z594,Z594⟩,(R u96 Z1542 96),(R u98 (R u82 Z2577 82) 98),(R u63 Z3270 63)⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4126,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1872,Z2752,Z3665⟩,⟨Z1048,(R u34 Z2122 34),Z2941,Z3860⟩⟩,⟨⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z3969 u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,Z1394,Z2337,(R u127 Z3154 127)⟩,⟨⟨Z634,Z4049,Z634,Z634⟩,(R u34 (R u1 Z1666 1) 34),Z2633,Z3462⟩,⟨⟨Z924,Z4142,Z924,Z924⟩,(R u98 Z1937 98),(R Z2804 u86 86),Z3735⟩,⟨Z1153,Z2193,Z2990,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z3915 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1213 96),Z2228,(R u127 Z3049 127)⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z3996,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,Z1465,(R u63 Z2390 63),Z3222⟩,⟨⟨Z703,Z4093,Z703,Z703⟩,Z1768,Z2683,Z3543⟩,⟨⟨Z967,Z4162,Z967,Z967⟩,Z2021,Z2859,Z3792⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3936,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1277,Z2269,Z3087⟩,⟨⟨Z546,Z4015,Z546,Z546⟩,(R Z1497 u95 95),Z2511,(R u63 Z3247 63)⟩,⟨⟨(R u16 Z778 16),Z4114,(R u16 Z778 16),(R u16 Z778 16)⟩,(R u98 Z1836 98),Z2730,Z3603⟩,⟨(R u82 Z1011 82),Z2083,(R Z2907 u128 128),Z3831⟩⟩,⟨⟨⟨Z308,Z3955,Z308,Z308⟩,Z1363,Z2313,(R u63 Z3126 63)⟩,⟨⟨(R Z612 u80 80),Z4036,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u63 Z1569 63),Z2594,Z3319⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4130,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1887,Z2761,Z3683⟩,⟨Z1069,(R u98 Z2151 98),Z2953,Z3873⟩⟩,⟨⟨⟨(R u1 Z421 1),(R Z3973 u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1404,Z2345,(R u127 Z3164 127)⟩,⟨⟨Z640,Z4055,Z640,Z640⟩,(R u34 Z1723 34),Z2644,Z3469⟩,⟨⟨Z936,Z4146,Z936,Z936⟩,(R u98 Z1949 98),(R u63 Z2811 63),Z3756⟩,⟨Z1158,Z2200,(R Z3013 u90 90),(R (R Z3897 u72 72) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3902 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1176 u95 95),Z2209,(R u63 Z3019 63)⟩,⟨⟨(R u65 Z440 65),(R Z3978 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1428,Z2365,Z3185⟩,⟨⟨Z653,Z4060,Z653,Z653⟩,(R u98 Z1739 98),Z2655,Z3493⟩,⟨⟨Z950,Z4151,Z950,Z950⟩,Z1979,(R u63 Z2821 63),Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3921,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,Z2235,(R u127 Z3057 127)⟩,⟨⟨Z519,Z4003,Z519,Z519⟩,Z1471,(R u63 Z2399 63),(R Z3227 u128 128)⟩,⟨⟨(R Z718 u80 80),(R Z4103 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R Z1794 u97 97) u103 103),Z2696,Z3575⟩,⟨⟨(R u18 Z974 18),Z4167,(R u18 Z974 18),(R u18 Z974 18)⟩,(R (R (R Z2059 u72 72) u103 103) u112 112),Z2871,Z3806⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3941,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1286 u90 90),Z2281,Z3101⟩,⟨⟨(R Z559 u79 79),(R Z4022 u103 103),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1510,(R Z2538 u97 97),(R u127 Z3258 127)⟩,⟨⟨(R u16 Z786 16),Z4119,(R u16 Z786 16),(R u16 Z786 16)⟩,Z1850,Z2739,Z3635⟩,⟨Z1027,Z2102,Z2921,Z3839⟩⟩,⟨⟨⟨Z316,Z3960,Z316,Z316⟩,Z1370,Z2327,(R u63 Z3137 63)⟩,⟨⟨Z621,Z4042,Z621,Z621⟩,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2615,Z3328⟩,⟨⟨(R u18 Z896 18),(R Z4135 u112 112),(R u18 Z896 18),(R u18 Z896 18)⟩,Z1905,Z2779,Z3706⟩,⟨(R u18 Z1081 18),(R u98 Z2161 98),Z2963,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3908 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1181 u95 95),Z2219,(R u63 Z3029 63)⟩,⟨⟨(R u65 Z447 65),Z3983,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1438 96),(R Z2377 u112 112),Z3199⟩,⟨⟨(R Z666 u79 79),Z4064,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1746,Z2671,Z3506⟩,⟨⟨Z960,Z4155,Z960,Z960⟩,Z2011,(R u127 Z2834 127),Z3773⟩⟩,⟨⟨⟨Z175,(R Z3928 u103 103),Z175,Z175⟩,Z1247,Z2243,Z3068⟩,⟨⟨Z528,Z4008,Z528,Z528⟩,Z1480,(R (R (R Z2430 u79 79) u103 103) u112 112),(R u63 Z3234 63)⟩,⟨⟨Z722,(R Z4107 u103 103),Z722,Z722⟩,(R u34 Z1801 34),Z2710,Z3586⟩,⟨(R u82 Z997 82),Z2065,Z2881,Z3817⟩⟩,⟨⟨⟨Z244,Z3947,Z244,Z244⟩,(R u18 Z1299 18),Z2300,Z3117⟩,⟨⟨Z565,Z4027,Z565,Z565⟩,(R u96 Z1529 96),(R u34 (R u18 Z2557 18) 34),(R u63 Z3266 63)⟩,⟨⟨(R u16 Z795 16),Z4123,(R u16 Z795 16),(R u16 Z795 16)⟩,Z1866,Z2749,Z3644⟩,⟨Z1039,(R Z2115 u97 97),Z2935,Z3854⟩⟩,⟨⟨⟨Z320,(R Z3964 u79 79),Z320,Z320⟩,(R Z1390 u95 95),Z2332,(R u127 Z3151 127)⟩,⟨⟨Z631,Z4046,Z631,Z631⟩,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2621,Z3339⟩,⟨⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R Z4139 u112 112),(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90)⟩,(R u34 Z1916 34),Z2793,Z3722⟩,⟨Z1130,Z2174,Z2969,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3912 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1189,Z2223,(R u63 Z3036 63)⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,Z1447,Z2382,Z3212⟩,⟨⟨Z671,(R Z4085 u112 112),Z671,Z671⟩,Z1763,Z2680,Z3539⟩,⟨⟨Z964,Z4159,Z964,Z964⟩,Z2017,(R u127 Z2847 127),Z3787⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3933,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1259,Z2258,Z3079⟩,⟨⟨Z532,Z4012,Z532,Z532⟩,(R Z1494 u95 95),Z2456,(R u63 Z3240 63)⟩,⟨⟨(R u16 Z729 16),(R Z4111 u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,(R u98 Z1827 98),Z2726,Z3594⟩,⟨(R u82 Z1007 82),Z2076,Z2897,Z3828⟩⟩,⟨⟨⟨Z303,(R Z3952 u112 112),Z303,Z303⟩,Z1341,Z2307,(R Z3122 u128 128)⟩,⟨⟨Z595,Z4032,Z595,Z595⟩,(R (R Z1551 u86 86) u90 90),(R u98 (R u82 Z2583 82) 98),(R u63 Z3272 63)⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4127,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1874,Z2753,Z3670⟩,⟨Z1063,(R u34 Z2125 34),Z2946,Z3861⟩⟩,⟨⟨⟨(R u16 Z362 16),(R Z3970 u79 79),(R u16 Z362 16),(R u16 Z362 16)⟩,Z1397,Z2339,(R u127 Z3161 127)⟩,⟨⟨Z637,Z4051,Z637,Z637⟩,(R u34 (R u1 Z1668 1) 34),Z2641,Z3464⟩,⟨⟨Z926,Z4143,Z926,Z926⟩,(R u98 Z1942 98),(R Z2805 u86 86),Z3738⟩,⟨Z1154,Z2195,Z2992,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z3916 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,Z2229,(R u127 Z3050 127)⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z3997,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1466,(R u63 Z2392 63),Z3223⟩,⟨⟨Z707,Z4095,Z707,Z707⟩,Z1769,Z2690,Z3545⟩,⟨⟨Z969,Z4163,Z969,Z969⟩,Z2025,Z2860,Z3799⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3937,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1280,(R Z2270 u112 112),Z3092⟩,⟨⟨Z547,Z4016,Z547,Z547⟩,(R Z1499 u95 95),Z2512,(R u127 Z3253 127)⟩,⟨⟨(R u16 Z779 16),(R Z4115 u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,(R u98 Z1837 98),Z2732,Z3604⟩,⟨(R u82 Z1012 82),Z2088,(R Z2909 u128 128),Z3832⟩⟩,⟨⟨⟨Z309,Z3956,Z309,Z309⟩,Z1364,Z2323,(R u63 Z3127 63)⟩,⟨⟨Z615,(R Z4038 u103 103),Z615,Z615⟩,(R u63 Z1571 63),Z2596,Z3321⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4131,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1888,Z2762,Z3684⟩,⟨(R Z1070 u86 86),(R u98 Z2152 98),Z2958,Z3874⟩⟩,⟨⟨⟨(R u1 Z423 1),(R Z3974 u79 79),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1420 u32 32),Z2361,(R u127 Z3165 127)⟩,⟨⟨Z643,(R Z4056 u112 112),Z643,Z643⟩,(R u34 (R Z1729 u2 2) 34),Z2645,Z3472⟩,⟨⟨Z937,Z4147,Z937,Z937⟩,(R u98 Z1950 98),(R u63 Z2814 63),Z3758⟩,⟨Z1159,Z2201,(R Z3015 u90 90),(R Z3898 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3904 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1177 u95 95),Z2211,(R u63 Z3023 63)⟩,⟨⟨(R u65 Z441 65),(R Z3979 u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1429,Z2374,Z3194⟩,⟨⟨Z654,Z4061,Z654,Z654⟩,(R u98 Z1740 98),Z2656,Z3495⟩,⟨⟨Z951,Z4152,Z951,Z951⟩,Z1982,(R u63 Z2823 63),Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3923,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1236,Z2239,(R u127 Z3061 127)⟩,⟨⟨Z522,Z4005,Z522,Z522⟩,Z1473,(R u63 Z2401 63),(R Z3229 u128 128)⟩,⟨⟨(R Z719 u80 80),(R Z4104 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R Z1795 u97 97) u103 103),Z2697,Z3577⟩,⟨(R u18 Z981 18),(R (R (R Z2061 u72 72) u103 103) u112 112),Z2872,Z3808⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3942,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1290 18),Z2294,Z3106⟩,⟨⟨(R Z560 u79 79),Z4023,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1519,(R Z2539 u97 97),(R u127 Z3260 127)⟩,⟨⟨(R u16 Z788 16),Z4120,(R u16 Z788 16),(R u16 Z788 16)⟩,Z1852,Z2744,Z3639⟩,⟨Z1032,Z2106,Z2932,Z3840⟩⟩,⟨⟨⟨Z317,(R Z3961 u79 79),Z317,Z317⟩,Z1381,Z2328,(R u63 Z3138 63)⟩,⟨⟨Z622,Z4043,Z622,Z622⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2616,Z3333⟩,⟨⟨(R u18 (R Z900 u2 2) 18),(R Z4136 u112 112),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u34 Z1906 34),Z2781,Z3716⟩,⟨(R u18 Z1087 18),(R u98 Z2163 98),Z2964,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3909 u72 72) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,Z2220,(R u63 Z3030 63)⟩,⟨⟨(R u65 Z449 65),Z3984,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1439 96),(R Z2378 u112 112),Z3200⟩,⟨⟨(R Z667 u79 79),(R Z4079 u103 103),(R Z667 u79 79),(R Z667 u79 79)⟩,Z1751,Z2673,Z3525⟩,⟨⟨Z961,Z4156,Z961,Z961⟩,Z2013,(R u127 Z2837 127),Z3774⟩⟩,⟨⟨⟨Z194,Z3929,Z194,Z194⟩,Z1248,Z2252,Z3071⟩,⟨⟨Z529,Z4009,Z529,Z529⟩,Z1482,Z2446,(R u63 Z3236 63)⟩,⟨⟨(R Z723 u80 80),(R Z4108 u103 103),(R Z723 u80 80),(R Z723 u80 80)⟩,(R u34 Z1802 34),Z2721,Z3589⟩,⟨(R u82 Z998 82),Z2067,Z2883,Z3823⟩⟩,⟨⟨⟨Z282,(R Z3949 u103 103),Z282,Z282⟩,(R u18 Z1303 18),Z2302,(R Z3118 u128 128)⟩,⟨⟨(R u16 Z571 16),Z4028,(R u16 Z571 16),(R u16 Z571 16)⟩,(R u96 Z1530 96),(R u34 (R u18 Z2560 18) 34),(R u63 Z3267 63)⟩,⟨⟨(R (R u16 Z798 16) u32 32),(R Z4124 u112 112),(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,Z1867,Z2750,Z3651⟩,⟨Z1044,Z2117,Z2938,Z3858⟩⟩,⟨⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z3965 u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,(R Z1392 u95 95),Z2333,(R u127 Z3152 127)⟩,⟨⟨Z632,Z4047,Z632,Z632⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2630,Z3341⟩,⟨⟨Z917,(R Z4140 u112 112),Z917,Z917⟩,(R u98 Z1932 98),(R Z2801 u86 86),Z3724⟩,⟨Z1141,Z2185,Z2977,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3913 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1192,Z2224,(R u63 Z3037 63)⟩,⟨⟨Z486,(R Z3993 u103 103),Z486,Z486⟩,Z1455,(R u63 Z2385 63),Z3220⟩,⟨⟨(R u16 Z674 16),Z4088,(R u16 Z674 16),(R u16 Z674 16)⟩,Z1764,Z2681,Z3540⟩,⟨⟨Z965,Z4160,Z965,Z965⟩,Z2019,(R u127 Z2850 127),Z3789⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3934,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1273,Z2259,Z3085⟩,⟨⟨Z541,Z4013,Z541,Z541⟩,(R Z1495 u95 95),Z2488,(R u63 Z3244 63)⟩,⟨⟨Z735,(R Z4112 u103 103),Z735,Z735⟩,(R u98 Z1828 98),Z2727,Z3595⟩,⟨(R u82 Z1008 82),Z2077,Z2898,Z3829⟩⟩,⟨⟨⟨Z304,Z3953,Z304,Z304⟩,Z1357,Z2309,Z3124⟩,⟨⟨Z599,Z4033,Z599,Z599⟩,(R u63 Z1566 63),(R u98 (R u82 Z2586 82) 98),Z3317⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4128,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1877,Z2755,Z3680⟩,⟨Z1064,(R u98 Z2145 98),Z2947,Z3866⟩⟩,⟨⟨⟨(R u16 Z373 16),(R Z3971 u79 79),(R u16 Z373 16),(R u16 Z373 16)⟩,Z1398,Z2341,(R u127 Z3162 127)⟩,⟨⟨Z638,(R Z4053 u103 103),Z638,Z638⟩,(R u34 (R u1 Z1669 1) 34),Z2642,Z3465⟩,⟨⟨Z934,Z4144,Z934,Z934⟩,(R u98 Z1943 98),Z2806,Z3739⟩,⟨Z1155,Z2196,Z2994,(R Z3895 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z3917 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1217 96),Z2230,(R u127 Z3051 127)⟩,⟨⟨Z512,Z3998,Z512,Z512⟩,Z1467,(R u63 Z2394 63),(R Z3224 u128 128)⟩,⟨⟨Z714,Z4097,Z714,Z714⟩,Z1780,Z2691,Z3553⟩,⟨⟨Z970,Z4164,Z970,Z970⟩,Z2028,Z2862,Z3800⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3938,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1282 u90 90),(R Z2271 u112 112),Z3093⟩,⟨⟨Z548,Z4017,Z548,Z548⟩,Z1500,Z2513,(R u127 Z3254 127)⟩,⟨⟨(R u16 Z781 16),Z4116,(R u16 Z781 16),(R u16 Z781 16)⟩,(R u98 Z1839 98),Z2733,Z3613⟩,⟨Z1021,Z2089,(R Z2910 u128 128),Z3833⟩⟩,⟨⟨⟨Z310,Z3957,Z310,Z310⟩,Z1366,Z2324,(R u63 Z3128 63)⟩,⟨⟨(R Z616 u80 80),Z4039,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u63 Z1572 63),Z2598,Z3323⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4132,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1898,Z2767,Z3686⟩,⟨(R Z1071 u86 86),(R u98 Z2154 98),Z2959,Z3875⟩⟩,⟨⟨⟨(R u1 Z424 1),(R Z3975 u79 79),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 Z1425 96),Z2362,(R u127 Z3166 127)⟩,⟨⟨Z650,Z4057,Z650,Z650⟩,(R u98 Z1735 98),Z2646,Z3488⟩,⟨⟨Z941,Z4148,Z941,Z941⟩,Z1955,(R u63 Z2815 63),Z3759⟩,⟨Z1161,Z2205,(R Z3016 u90 90),(R Z3899 u72 72)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
