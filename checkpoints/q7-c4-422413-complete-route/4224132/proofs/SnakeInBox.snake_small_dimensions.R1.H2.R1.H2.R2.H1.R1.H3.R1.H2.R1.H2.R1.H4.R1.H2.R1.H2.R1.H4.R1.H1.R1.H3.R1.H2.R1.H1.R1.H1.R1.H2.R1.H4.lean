import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2554808 : Store4 := (node (node (node (node (node (lf 90119) (lf 1400875) (lf 120410953375891) (lf 3490127)) (node (lf 25840603750407) (lf 92487031319405306755432466) (lf 120410617757850) (lf 9664692240)) (node (lf 819738705199775878) (lf 1414162721943142426) (lf 1657386792527921232) (lf 14362632278)) (node (lf 35736342749209) (lf 15638012103) (lf 3424537) (lf 786499))) (node (node (lf 2617434119) (lf 3288703019) (lf 14295916693) (lf 3473761)) (node (lf 7674638256168252850312) (lf 3825639445) (lf 1585320401323098192) (lf 10201563160)) (node (lf 7969822190145161576596) (lf 68723570860061) (lf 13724904574675183108148) (lf 11677581358)) (node (lf 417827) (lf 119860459298954) (lf 3309861) (lf 14362124374))) (node (node (lf 900812294115631238) (lf 1433647) (lf 118761685926086) (lf 3506545)) (node (lf 14161240211) (lf 3691405335) (lf 6912794663) (lf 10469900316)) (node (lf 102814874558603) (lf 680003) (lf 16443449529) (lf 12214599734)) (node (lf 1876149) (lf 14027432077) (lf 3522871) (lf 917600))) (node (node (lf 13624369291) (lf 35737416622097) (lf 14564368537) (lf 3506557)) (node (lf 17044108140551) (lf 35737953558553) (lf 1049465172316979368) (lf 917534)) (node (lf 8117288054694580748428) (lf 118210990497927) (lf 3293443) (lf 12483166266)) (node (lf 8486322021408760414342) (lf 53331750412305) (lf 3195205) (lf 16241361010)))) (node (node (node (lf 9518817198302440800262) (lf 102816082665643) (lf 981902380739747986) (lf 3178841)) (node (lf 96216999387271) (lf 102816485367955) (lf 68725987057755) (lf 95667712540696)) (node (lf 48932092846103) (lf 846779546229620890) (lf 1990771) (lf 15435874339)) (node (lf 53330676293663) (lf 15638143177) (lf 3490077) (lf 1015875))) (node (node (lf 13355786375) (lf 7315267629) (lf 14832803989) (lf 3178857)) (node (lf 1812127763) (lf 12685058227) (lf 16309346531) (lf 95667980976156)) (node (lf 17044376608787) (lf 95509714816837451367415836) (lf 942183) (lf 11677769774)) (node (lf 1859747) (lf 7315497035) (lf 3162411) (lf 133055269191766))) (node (node (lf 1812062219) (lf 1360113478899417102) (lf 1777753) (lf 3342709)) (node (lf 10182981059645553156114) (lf 101717107957911) (lf 127008828350631) (lf 11677319198)) (node (lf 120409073868939) (lf 11953940565911115726914) (lf 15638143161) (lf 12214730806)) (node (lf 100617059377319) (lf 8707854109071898132620) (lf 3506491) (lf 15436914790))) (node (node (lf 86321394720907) (lf 62126769446953) (lf 50033349713947) (lf 9663922192)) (node (lf 47830836371475) (lf 101717107974297) (lf 15839543466) (lf 11678277678)) (node (lf 8117414157133615890572) (lf 126457260597382) (lf 3514795) (lf 639040)) (node (lf 7046832169) (lf 62128917192721) (lf 3342661) (lf 7046832169)))) (node (node (node (lf 1204363) (lf 12550774955) (lf 5973385299) (lf 3391835)) (node (lf 82209907429036952849072140) (lf 133602945163411) (lf 68725987057741) (lf 10201096216)) (node (lf 84628054252200188107210772) (lf 846779546229620890) (lf 7718199347) (lf 16241279011)) (node (lf 53330676293661) (lf 50033081294923) (lf 3440927) (lf 827470))) (node (node (lf 11208417415) (lf 12684992683) (lf 5973401671) (lf 3244397)) (node (lf 82814444134824463330082835) (lf 12416622741) (lf 958565) (lf 10469531676)) (node (lf 50031738724379) (lf 103915929829532) (lf 843831) (lf 133052584837166)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 3359023) (lf 15369715802))) (node (node (lf 5033385995) (lf 96768768688294) (lf 53332287332377) (lf 3277175)) (node (lf 99516339626131) (lf 101167352135846) (lf 127008761233574) (lf 548894)) (node (lf 981886983751221386) (lf 1745101) (lf 1711436585663037500) (lf 12482797626)) (node (lf 127005875314855) (lf 1504246261309063182) (lf 3375425) (lf 16242221170))) (node (node (lf 112710479126669) (lf 97318323159184) (lf 1558295504352788506) (lf 9664200720)) (node (lf 84023517546404981246148614) (lf 12416639129) (lf 68727060930637) (lf 12483584058)) (node (lf 1288047087694594062) (lf 4899528713) (lf 3457297) (lf 1876032)) (node (lf 12416524455) (lf 63228026183699) (lf 3424585) (lf 12416524455)))) (node (node (node (lf 4764803079) (lf 11745452171) (lf 7852433429) (lf 3318163)) (node (lf 6493974569610265067656) (lf 8929061900174174208146) (lf 121510666338508) (lf 10201333784)) (node (lf 119307280507029) (lf 35738222026797) (lf 134156727894194) (lf 100067235512366)) (node (lf 10805805208) (lf 14698520779) (lf 3178789) (lf 16241279054))) (node (node (lf 9740205152083657170950) (lf 15906250925) (lf 119311441748167) (lf 3375473)) (node (lf 10403111059) (lf 1499191) (lf 2007269) (lf 10469769244)) (node (lf 50029859659787) (lf 1441187618913386528) (lf 2007257) (lf 12214362166)) (node (lf 1482921) (lf 15906480331) (lf 3522863) (lf 14630748250))) (node (node (lf 10403045515) (lf 96218677297294) (lf 119311441764505) (lf 3219847)) (node (lf 954862087250813074) (lf 100617260679318) (lf 13282128667113555558440) (lf 786462)) (node (lf 85837127663781805736280076) (lf 56630151028807) (lf 3187075) (lf 12483035194)) (node (lf 127005338427527) (lf 53331750412365) (lf 3506497) (lf 133056342933606))) (node (node (lf 43432789811215) (lf 32439284424723) (lf 120960977617098) (lf 9664462864)) (node (lf 118207768879239) (lf 1531963) (lf 15906480301) (lf 1335363)) (node (lf 18144022470681) (lf 5973286921) (lf 3326229) (lf 1015872)) (node (lf 11879653513) (lf 118211795902611) (lf 3342667) (lf 11879653513))))) (node (node (node (node (lf 286727) (lf 32438747488267) (lf 133605092909203) (lf 3539279)) (node (lf 43432789794823) (lf 102816619602099) (lf 1810525) (lf 85772107743256)) (node (lf 963853893275631750) (lf 103916399648923) (lf 1657386792527921200) (lf 14630469667)) (node (lf 53328528793625) (lf 13490512009) (lf 3522841) (lf 15435874371))) (node (node (lf 4764917767) (lf 4094009387) (lf 14832836821) (lf 3490145)) (node (lf 7674638256168252833928) (lf 7852204085) (lf 1585320401323098144) (lf 10469228572)) (node (lf 7969822190145161576584) (lf 68723839311925) (lf 16443662549) (lf 117659421818926)) (node (lf 1368227) (lf 1679437) (lf 3326245) (lf 15369683030))) (node (node (lf 900812294652502150) (lf 26941189349391) (lf 118761685926038) (lf 3539313)) (node (lf 14161436819) (lf 3691307031) (lf 128108608643271) (lf 133051376877596)) (node (lf 120407060603019) (lf 598083) (lf 1908953) (lf 12214640694)) (node (lf 1026919682631073954) (lf 15906611405) (lf 3211577) (lf 16241279072))) (node (node (lf 13624500363) (lf 62126769446959) (lf 14564270233) (lf 3539325)) (node (lf 30238650343447) (lf 35737953542169) (lf 15906660523) (lf 16241279006)) (node (lf 8117414157133615939732) (lf 127007083520135) (lf 3326211) (lf 133053390143546)) (node (lf 3825541159) (lf 62127843434513) (lf 3227973) (lf 3825541159)))) (node (node (node (lf 1138823) (lf 96218878664843) (lf 1089988771796639890) (lf 3211609)) (node (lf 79174434898054) (lf 133603213615283) (lf 53332555816989) (lf 100065759117336)) (node (lf 48932092846089) (lf 103366643826858) (lf 7852679251) (lf 15436374118)) (node (lf 35736342732825) (lf 15638012041) (lf 3522845) (lf 14362001486))) (node (node (lf 10134610055) (lf 7315365933) (lf 16443416725) (lf 3211625)) (node (lf 3422740499) (lf 12148170901) (lf 1089997568963535010) (lf 100066027552796)) (node (lf 17044376608779) (lf 103916399665309) (lf 942167) (lf 15369355310)) (node (lf 368675) (lf 6241787981) (lf 3195179) (lf 14362312790))) (node (node (lf 2885804043) (lf 1360113478899384334) (lf 53332287348821) (lf 3162487)) (node (lf 86321931657363) (lf 101717107859607) (lf 127558852821190) (lf 12214255646)) (node (lf 837755303000948874) (lf 1679561) (lf 134155989614776) (lf 133053121708086)) (node (lf 96218610196615) (lf 44535523139599) (lf 3522875) (lf 917605))) (node (node (lf 95117487743115) (lf 62126769446929) (lf 1558296054712647754) (lf 95667175669776)) (node (lf 30238650327047) (lf 12416639157) (lf 15839346858) (lf 12214255651)) (node (lf 18144022454287) (lf 1646665) (lf 3547567) (lf 14362001472)) (node (lf 7046897705) (lf 14027423944) (lf 3162439) (lf 7046897705)))) (node (node (node (lf 1335435) (lf 11611234443) (lf 6241853525) (lf 3473755)) (node (lf 82209907429036952849072136) (lf 133603213598867) (lf 68725987057693) (lf 10201186328)) (node (lf 84628054252200188107210760) (lf 102816283967642) (lf 134706483585203) (lf 16241680498)) (node (lf 53330676293657) (lf 50033081278475) (lf 3473695) (lf 1876046))) (node (node (lf 13355901063) (lf 15906218155) (lf 5973401623) (lf 3309933)) (node (lf 10403094675) (lf 16443187381) (lf 1876195) (lf 10469621788)) (node (lf 32437673615379) (lf 35738221944865) (lf 712759) (lf 11677958190)) (node (lf 1417379) (lf 7315496973) (lf 3408175) (lf 126458467762266))) (node (node (lf 10403029131) (lf 792729753094504590) (lf 53332287234073) (lf 3342711)) (node (lf 117108525670547) (lf 101167352135830) (lf 1908841) (lf 639006)) (node (lf 1286173) (lf 1876173) (lf 1711436585662906428) (lf 12482887738)) (node (lf 127004935774343) (lf 1504246261309030414) (lf 3408193) (lf 1015909))) (node (node (lf 918828892453707914) (lf 1466419) (lf 121510733439179) (lf 9664315408)) (node (lf 100615582834835) (lf 12416622745) (lf 68727060930605) (lf 524323)) (node (lf 1288047087694561294) (lf 5973352521) (lf 3522833) (lf 15435874368)) (node (lf 11342766217) (lf 102158438002440724053245970) (lf 3162443) (lf 11342766217)))) (node (node (node (lf 1543626759) (lf 12550758539) (lf 14564368595) (lf 3375457)) (node (lf 7674566190327676371080) (lf 1482805) (lf 121510666338460) (lf 126454038577176)) (node (lf 88520954929289) (lf 35738222026781) (lf 134156727763122) (lf 102266258800686)) (node (lf 10805772432) (lf 120410282221707) (lf 3195173) (lf 1015886))) (node (node (lf 84122371432583) (lf 12684992653) (lf 119311441748119) (lf 3408241)) (node (lf 12013723795) (lf 3825655859) (lf 1892455) (lf 10469810204)) (node (lf 50031738740763) (lf 1441187618644951072) (lf 2007225) (lf 12214452278)) (node (lf 1876137) (lf 13758980237) (lf 3162419) (lf 827488))) (node (node (lf 11476787339) (lf 1450033) (lf 14564384969) (lf 3375485)) (node (lf 954862087519248530) (lf 1515577) (lf 15638257865) (lf 827422)) (node (lf 121506572181645) (lf 43435608825863) (lf 3195139) (lf 12483076154)) (node (lf 127005875298439) (lf 62127843434573) (lf 3522881) (lf 15436054630))) (node (node (lf 43433863553039) (lf 63225878470707) (lf 990912328639266970) (lf 126453501706256)) (node (lf 118209782161559) (lf 1414163272303001642) (lf 130307430383788) (lf 639011)) (node (lf 18144022470673) (lf 99135754527527676485877768) (lf 3162391) (lf 639043)) (node (lf 15637815465) (lf 133605361361107) (lf 3359055) (lf 15637815465))))) (node (node (node (node (lf 548871) (lf 10994466657705893576714) (lf 133605361344659) (lf 3162451)) (node (lf 43433863667727) (lf 100617462112403) (lf 53332555817045) (lf 10200793112)) (node (lf 1253401) (lf 103916399583387) (lf 1657386792527724592) (lf 14631067738)) (node (lf 35736342749201) (lf 14564335817) (lf 3375389) (lf 917571))) (node (node (lf 9597689991) (lf 4094042157) (lf 16443449557) (lf 3514795)) (node (lf 1204243) (lf 7852236853) (lf 1585320401323032608) (lf 10469269532)) (node (lf 7969822190145161560200) (lf 68723839311917) (lf 16443662517) (lf 119858445107246)) (node (lf 1400995) (lf 5436448843) (lf 3162407) (lf 126458199326806))) (node (node (lf 1138699) (lf 26941189316623) (lf 118761685827734) (lf 3277173)) (node (lf 7748434236364146507923) (lf 11437233557518980268054) (lf 128108608643239) (lf 10469998620)) (node (lf 120409073885339) (lf 630857) (lf 1908921) (lf 15369420854)) (node (lf 1368103) (lf 14832738445) (lf 3359035) (lf 1015904))) (node (node (lf 7453250302387237781643) (lf 62125695688721) (lf 1794139) (lf 3383707)) (node (lf 47830836387863) (lf 35737953443865) (lf 15235375275) (lf 1015838)) (node (lf 8117414157133615939724) (lf 127008023044231) (lf 3350935) (lf 12483264570)) (node (lf 7046766631) (lf 62128917192781) (lf 3260741) (lf 7046766631)))) (node (node (node (lf 1204359) (lf 11745468587) (lf 1089990970819895442) (lf 3277145)) (node (lf 95667109314694) (lf 102816619585683) (lf 68725718605853) (lf 102264782405656)) (node (lf 84626873552489231146975240) (lf 103366643826842) (lf 7852679219) (lf 917539)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 3359007) (lf 14630469710))) (node (node (lf 11208351879) (lf 7315234829) (lf 1761367) (lf 3309929)) (node (lf 3422773267) (lf 16443154611) (lf 860261) (lf 102265050841116)) (node (lf 32437673631771) (lf 103916399599773) (lf 942135) (lf 126455514972206)) (node (lf 434211) (lf 7315529805) (lf 3244331) (lf 14630518874))) (node (node (lf 5033287691) (lf 1360112928808026126) (lf 53332287348809) (lf 3211639)) (node (lf 99516071190675) (lf 100617327796375) (lf 127558852821158) (lf 12482723870)) (node (lf 981870491076804746) (lf 1745097) (lf 68726792364093) (lf 12214829110)) (node (lf 127005338443943) (lf 43435743043599) (lf 3326269) (lf 1876080))) (node (node (lf 95118293049483) (lf 97318524526737) (lf 1558296054712647706) (lf 100065222246416)) (node (lf 47830836371463) (lf 101717107875993) (lf 15168258218) (lf 12215148598)) (node (lf 17044242358287) (lf 5973286983) (lf 3383707) (lf 14630469696)) (node (lf 7046766601) (lf 1728595) (lf 3211591) (lf 7046766601)))) (node (node (node (lf 1335443) (lf 102816082649227) (lf 7852466261) (lf 3490139)) (node (lf 114908697043081) (lf 6863008549520194945170) (lf 121510733455517) (lf 117657945423896)) (node (lf 84122774184073) (lf 1548349) (lf 133605898215603) (lf 1015843)) (node (lf 53330676293649) (lf 12175202411205714526218) (lf 3490079) (lf 15435874382))) (node (node (lf 13356032135) (lf 12685025453) (lf 5839151127) (lf 3342701)) (node (lf 12013707411) (lf 12685058197) (lf 1908965) (lf 117658213859356)) (node (lf 50029859659795) (lf 1441187618913452080) (lf 1684408939645157430) (lf 102266795671606)) (node (lf 1482915) (lf 14027432139) (lf 3457327) (lf 14630649946))) (node (node (lf 11476770955) (lf 96768768688270) (lf 12691760790363645214744) (lf 3449251)) (node (lf 99516339658901) (lf 828762948696850582) (lf 62129454243913) (lf 14362001438)) (node (lf 51131384569877) (lf 125358554317000) (lf 1711436585126035516) (lf 117660227125306)) (node (lf 100617059360903) (lf 1504245711217672206) (lf 3440961) (lf 1876092))) (node (node (lf 1171471) (lf 32439284441139) (lf 121510733373595) (lf 117657408552976)) (node (lf 118207768879251) (lf 12416524441) (lf 13429734148748914294828) (lf 1335360)) (node (lf 1288046537603203086) (lf 7047094345) (lf 3424531) (lf 917568)) (node (lf 15637749927) (lf 120410953392339) (lf 3195211) (lf 15637749927)))) (node (node (node (lf 2617368583) (lf 6862972516324592599178) (lf 14832804051) (lf 3408225)) (node (lf 7674638247921714299016) (lf 3825639475) (lf 121510666272924) (lf 10201464856)) (node (lf 6789122479188201341064) (lf 68723839311931) (lf 133605831098546) (lf 11677466670)) (node (lf 319523) (lf 13758980235) (lf 3227941) (lf 119861129461846))) (node (node (lf 92919001391241) (lf 15906349229) (lf 119311441649815) (lf 3457393)) (node (lf 14161207443) (lf 3825655847) (lf 7047274567) (lf 15369207836)) (node (lf 102814874558611) (lf 581699) (lf 16443580633) (lf 117659958689846)) (node (lf 1482925) (lf 14832771277) (lf 3309875) (lf 1876064))) (node (node (lf 13624270987) (lf 35737416622125) (lf 119311441666201) (lf 3391869)) (node (lf 1237015) (lf 35737953558581) (lf 15638257833) (lf 1875998)) (node (lf 121508719730837) (lf 98531217821732469624815622) (lf 3227907) (lf 15369453626)) (node (lf 6715398561535624495238) (lf 53331750412361) (lf 3547567) (lf 16241279088))) (node (node (lf 25840603750411) (lf 63225878437907) (lf 120960977617050) (lf 9664593936)) (node (lf 118209782145171) (lf 1414163272303001626) (lf 62129722695729) (lf 1335374)) (node (lf 35736342749213) (lf 14027399367) (lf 3211543) (lf 14362001475)) (node (lf 15637881001) (lf 133604958691475) (lf 3408207) (lf 15637881001))))) (node (node (node (node (lf 155659) (lf 10994520700901422022666) (lf 1089990970954121427) (lf 3342675)) (node (lf 96216999387275) (lf 133602945179827) (lf 53332555817037) (lf 10939990040)) (node (lf 31337759301641) (lf 102816351084699) (lf 1657386792259289136) (lf 1335392)) (node (lf 53328528793617) (lf 15638077641) (lf 3391773) (lf 16241279043))) (node (node (lf 11208302727) (lf 3288702989) (lf 16443482325) (lf 3539297)) (node (lf 1543675923) (lf 12416622771) (lf 1585320401054597152) (lf 10940022812)) (node (lf 1269787) (lf 68723839311901) (lf 1103514964915290292) (lf 11677728814)) (node (lf 1466531) (lf 6241755211) (lf 3211559) (lf 14362214486))) (node (node (lf 1006739467) (lf 1360113478899417126) (lf 118211594469526) (lf 3309941)) (node (lf 29138736029715) (lf 101717107957927) (lf 128108608413863) (lf 1335326)) (node (lf 120409073868947) (lf 696393) (lf 1777849) (lf 126456051843126)) (node (lf 88859811120682653817520134) (lf 15906480269) (lf 3391803) (lf 15435874405))) (node (node (lf 1155085) (lf 62126769446957) (lf 51133398212635) (lf 85771570872336)) (node (lf 47832447000599) (lf 11511025036863824265240) (lf 15839543498) (lf 11677319203)) (node (lf 8117414155484147122316) (lf 117661167575174) (lf 3482023) (lf 548928)) (node (lf 3825606697) (lf 62128917192777) (lf 3293509) (lf 3825606697)))) (node (node (node (lf 1335431) (lf 102815948431499) (lf 1744981) (lf 3359067)) (node (lf 26940249612303) (lf 133603213631667) (lf 68725987057749) (lf 10201071640)) (node (lf 84628054144109948558278664) (lf 103366643761306) (lf 64329148424243) (lf 1335408)) (node (lf 35736342732817) (lf 1663051) (lf 3408159) (lf 786510))) (node (node (lf 13355835527) (lf 11879686315) (lf 5973401683) (lf 3342697)) (node (lf 5570256915) (lf 12685090997) (lf 893029) (lf 10469507100)) (node (lf 50029859676187) (lf 103916332548268) (lf 843863) (lf 11677859886)) (node (lf 368681) (lf 5436448781) (lf 3309867) (lf 14630559834))) (node (node (lf 2885902347) (lf 96218744414351) (lf 53332287348761) (lf 3252619)) (node (lf 117108257235091) (lf 828762948696850582) (lf 127558852591782) (lf 524318)) (node (lf 8043618171440365453450) (lf 1876169) (lf 1711436585663037532) (lf 12482773050)) (node (lf 100616656707719) (lf 1504246261309063238) (lf 3350935) (lf 16241279077))) (node (node (lf 95118293082253) (lf 97318524493969) (lf 1558296054712582170) (lf 102264245534736)) (node (lf 47832447049751) (lf 12416639145) (lf 1941613) (lf 12482723875)) (node (lf 1288047087694594070) (lf 7047028807) (lf 3211529) (lf 786496)) (node (lf 11879653543) (lf 63228026200147) (lf 3342663) (lf 11879653543)))) (node (node (node (lf 89070240874630) (lf 12550791339) (lf 5973385237) (lf 3539291)) (node (lf 114910844559497) (lf 8929043885775664726162) (lf 121510733389981) (lf 119856968712216)) (node (lf 101715094462613) (lf 35738222026805) (lf 134156727894226) (lf 1335420)) (node (lf 88521223381137) (lf 12175256454401242972170) (lf 3522847) (lf 917582))) (node (node (lf 40133852209159) (lf 11879686285) (lf 5839052823) (lf 3285391)) (node (lf 14161191059) (lf 16443220149) (lf 1941733) (lf 119857237147676)) (node (lf 32437673615371) (lf 1441187618913452064) (lf 2007273) (lf 12214337590)) (node (lf 1417385) (lf 14832738507) (lf 3506479) (lf 133055537627226))) (node (node (lf 13624254603) (lf 96768768655502) (lf 14564384981) (lf 3187075)) (node (lf 117108525703317) (lf 101167352037526) (lf 62129453998121) (lf 14630469662)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 3162371) (lf 119859250413626)) (node (lf 127005875364007) (lf 1712209) (lf 3473729) (lf 15435956326))) (node (node (lf 25840603766799) (lf 63225878454323) (lf 120410684874907) (lf 119856431841296)) (node (lf 100615582834823) (lf 833265998702641304) (lf 13429788191944442740780) (lf 548899)) (node (lf 1318945) (lf 7047159881) (lf 3277077) (lf 16241279040)) (node (lf 12416589993) (lf 133605092925651) (lf 3244363) (lf 12416589993)))) (node (node (node (lf 4764852231) (lf 1417261) (lf 16443416787) (lf 3440993)) (node (lf 7674638256168252850316) (lf 4094107701) (lf 121510263619740) (lf 133051108442136)) (node (lf 7969714099905612644488) (lf 68723570860085) (lf 2007157) (lf 11677491246)) (node (lf 352291) (lf 14698504331) (lf 3260709) (lf 14362083414))) (node (node (lf 110511187435657) (lf 15906218125) (lf 118211661586583) (lf 3482023)) (node (lf 12013756563) (lf 3825655831) (lf 7047274535) (lf 126454307012636)) (node (lf 120407060603027) (lf 614467) (lf 16443580601) (lf 119858981978166)) (node (lf 1876141) (lf 15906513101) (lf 3359031) (lf 15435874400))) (node (node (lf 11476885643) (lf 35737416622121) (lf 14564384921) (lf 3416479)) (node (lf 17044108140563) (lf 35737953558569) (lf 15638012073) (lf 15435874334)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 3260675) (lf 126456320278586)) (node (lf 8486285992611741450374) (lf 62128917192783) (lf 3178821) (lf 1015920))) (node (node (lf 43432789794827) (lf 92487031301390908245950482) (lf 120960977551514) (lf 133050571571216)) (node (lf 118209782145159) (lf 1414163272302936090) (lf 62129722499121) (lf 14362001443)) (node (lf 53328528793629) (lf 14564270279) (lf 3277079) (lf 14630469699)) (node (lf 15637749897) (lf 133605361377491) (lf 3457359) (lf 15637749897))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c723f1c4af09ed 0x19c23f2c26504d6 0x1f963f2866b04c6 0xd523f3c3df079d) (w 0x1dc1244385870a 0x1fae332858c8fd3 0x1fbe0b787ed8ba2 0xce23f8c6650ba1)) (q (w 0x4ec0b747f38fda 0x176e2b585da8feb 0x165419d85690bb1 0x1fe609d87588fef) (w 0xd523fdc4a90995 0x19942d847fd88ba 0x20060c484a68fff 0x5cc401c7eb0c35))) (q (q (w 0x171633285c4900b 0x201e37083e90cd1 0xb4a2d8c7f10b61 0x199431c480985b6) (w 0x3cc14882d29017 0x165e2b58596901b 0x13dc2f1864f0c61 0x85c12c44f78692)) (q (w 0x204614782d2901f 0xcea409c7ff0c71 0x18fc2c9481584c6 0x37416948178b6a) (w 0x206e07c84449033 0x62440ec13b02e1 0x6240c28678903f 0x208e0ec84ce9043)))) (q (q (q (w 0x20960d38293002d 0x9fc2cc86570b75 0xc7419a427f8362 0x95402e84ea866b) (w 0x209e40b81708b77 0x1742414c2a70529 0x75c266482b8b8a 0xce43f68172905b)) (q (w 0x197432f861c905f 0x20ce38080169063 0x188a41ac56d0cb5 0x20e62ec88378c4a) (w 0x18fc2ff483b894a 0x180631286008bff 0x20d42c6483d8b6e 0x20fe40184a4906b))) (q (q (w 0x210632e865f0ba5 0x210e09f8143002d 0x186c422c6650c1d 0x21262b485c8908f) (w 0x163c2e3c65f0b8d 0x212642486149097 0x213637888430ead 0x504382c705002d)) (q (w 0x21364268145027a 0x5a427c8450cb5 0x1bd400b48518e2e 0x1c1e38380168deb) (w 0x17a2378c6f1002d 0x214e2d183490aca 0x11023fec4590ff9 0x20e419c485587fe))))) (q (q (q (q (w 0x16d62b385b490af 0x16fa42cc5d70496 0x9cc17e45bf8cca 0x1636405858c90b7) (w 0x21763b585330e6d 0x217e36585330da9 0x16e2376c6ed002d 0x82c12a45b98ad6)) (q (w 0x218e299874c90c3 0x1972432c1d705b1 0x15a42ca48678cbe 0x170c32c859a8ad3) (w 0x1c040e145958362 0x177c1a445c38f46 0x1f5438b81c28e03 0x6c42b285a28e2f))) (q (q (w 0xd2415085e90acb 0x5c02c82588543 0xc3c18580bf058e 0x12e428c45a38412) (w 0xc2a434c4b30fab 0x21b6186886b80be 0x110a437c7ff0c35 0x69c16c48718802)) (q (w 0x85c12848738346 0x21de10b84ea90eb 0x21e63b5852b0eed 0xce243dc4a909d1) (w 0x19942fd485990b2 0xf4c43fc61b10fb 0x220e32f86109103 0x164a442c4a90a39)))) (q (q (q (w 0x22261e988878bfe 0xad4214815d01b5 0x576444817281b7 0x962214c1d7099d) (w 0xc6c362488983ae 0xc6c3b1488b863a 0xc9c399488d8d86 0x1fdc0b9488f8d52)) (q (w 0xb9e2ca82e69123 0x5a2cac6e9002d 0x1bf400b487390e6 0x12cc25c85168dfb) (w 0x225610a82549127 0x225e125881702e5 0x116622c83f90885 0x1ea20efc1a303bd))) (q (q (w 0xb4a44cc52f0a52 0x18f244dc0f3051a 0x227e283889d8ace 0x1eb2450c06109d5) (w 0x228e35c87c5091a 0x2296118823d09d5 0x229e25b83bf09f5 0x22a602a805b0131)) (q (w 0xe32455c28d0619 0xabc186438d83fa 0x20ac17e48ad854e 0x195c2ab482b866e) (w 0x6c40048599115f 0x9242d883389163 0xb3e13982ce9167 0x155e2ac85570011)))))) (q (q (q (q (q (w 0x172a2acc41d093d 0x12cc255456b8ad6 0x171432d44ab8352 0x17c03084ec8b97) (w 0x22de2778550916b 0x22e602d805d09d9 0x141c405c80b0bf5 0x159e2b385d69177)) (q (w 0x18f245ec20104b1 0x51c23e45678ace 0x8c411a82548c7b 0x9ee13d82fc917f) (w 0x1812409c8130491 0x17ca302c5df0cae 0x98433e45f38cae 0x90413188c18e5e))) (q (q (w 0x23063f288c09187 0x1aba462c3ff0901 0xd422348c78642 0x108c1aa48c98062) (w 0x23360de82709197 0x1412467c41d06a9 0x7c40ef48139026 0xb64469c2d311a3)) (q (w 0x1a1e343801691ab 0x15b62b6865b0aa9 0xd2400488af0bbd 0x9d413c88b08bbf) (w 0x9e614782d884eb 0x6c2457c28f0625 0xb84344485390a6 0xdfc1b348d78e32)))) (q (q (q (w 0x236e42b84a291b3 0x126e24d83510939 0x190224ec3e9094d 0xffc22148dd8c4a) (w 0x206e3fe881a91bf 0x11f4470c4270a2d 0x200c25148e387f6 0x11e4093848302de)) (q (w 0x11f2472c3ff118a 0x5ba473c481076e 0xa3c28e48e981ca 0x23b626484aa91d7) (w 0x177a477c65f0b1d 0x145a478c3910726 0x212c17f48f38952 0x23de193833691eb))) (q (q (w 0x15b6235856d0c1d 0x23e601483830085 0x184247dc4330945 0xadc185461191de) (w 0x200c25348ef855a 0x5ba47fc17111fb 0xfd41d04901825a 0x94021490386aa)) (q (w 0x11ba482c0a3013e 0x211c25149078912 0x2374311490988da 0x242e147851891bb) (w 0x174c19b82e308a9 0xc8c2aa865d0cbe 0x19642d0860b0362 0xd242f385e10c32))))) (q (q (q (q (w 0x12941998554921b 0x243e1ff87248667 0x129c488c87f079d 0x245647e816e9227) (w 0x1b2248bc3df0a01 0x14c438c49198306 0x247603480649237 0x1c8a48fc21b115d)) (q (w 0x7bc0ef49218a5e 0x2496490872c9247 0x249e0e782ed05ad 0x145a2f4c5e90691) (w 0x24ae25489298a46 0x1412496c4570881 0x86c41243338666 0xa54008821c925f))) (q (q (w 0xda449689209263 0xda4220492d8e5a 0x172e2e585549267 0x52438d832105fa) (w 0x49c13980bf002e 0x210e37488430d52 0x23da49ac80302dd 0x170249bc6270bb6)) (q (w 0x3fc22145c18bba 0x24e6298871908ae 0x24ee22080330885 0x152a49cc9390e59) (w 0x249249ec68905e2 0x128a492c92d1272 0xc8417e492d926e 0x140446e84a0926f)))) (q (q (q (w 0x24fe185871a9273 0x24ca495c92b1249 0x27c33549339276 0x1d4047817704b6) (w 0x250648d872c811f 0x2452401c80302e1 0x1a2436481830276 0x111c224845f01ba)) (q (w 0xb5a4a1c71b0882 0x250c1b480350066 0x248439083df05de 0x2504143828f0386) (w 0x1cb4397872b0dd2 0x1f940f980a2928b 0x14940e182ef05a2 0x1294282817704b6))) (q (q (w 0x18ec48d872107be 0x153c32e865f0c3a 0x1ba44a2851b0a3e 0xf1c27c83bf09de) (w 0x1ccc244872d0e5e 0x2516395892b06aa 0x77a4a3c3df0a09 0x252616882d30062)) (q (w 0x1c924a2c9450e4d 0xf0c1dc894508f2 0x2516395892b06aa 0xd40e8892f1261) (w 0x70c26e84cb099a 0x145c28e84ed055a 0xee427c89450952 0x1cac374892b06aa))))))) (q (q (q (q (q (q (w 0xc742e582fa9257 0x1c6c100871d0b97 0x9cc28a828f09da 0x1292498c92b09de) (w 0x6242368945908e 0x624364494b8276 0x197c30e84a5129b 0x122428f854f0cba)) (q (w 0xc7449f494f8e3a 0x134c49e493f862a 0x129428084490326 0x197c30e863b0942) (w 0x138c49f85550cba 0x24c438e894f0a32 0x12244a0872107be 0x18ee39784ef0e66))) (q (q (w 0x19761aa83f71241 0x1c9a498c30f0e35 0xee432e463b8c76 0x1cb4495872b0c76) (w 0x1976077816e8c77 0x18ec39283ff1241 0x20a231dc72d1256 0x147c28c854b058e)) (q (w 0x198400b854f0436 0x133431283650872 0x128426986230996 0x122439083df1272) (w 0x1c941dc84ed0e66 0xfdc20183ff06aa 0x24ac277872b0dd2 0xb4a414c63b0952)))) (q (q (q (w 0x14ec2048939817a 0x13b249ec41f0a26 0x15b62b68233071e 0x1c6c1a8831d09f6) (w 0x1464061828f0812 0x1194244871d127a 0x1c641f684ef0e56 0xb624a0c7230a66)) (q (w 0x76c14784d10066 0x11fc02f8017043a 0xee41e184f909da 0x12a41fd840506aa) (w 0x1c944a08732929f 0x1c8c2998719129e 0x24ac39586e91052 0x20a6397863b0952))) (q (q (w 0x99c0f484151219 0x1404282854f06ee 0x188c31286410cc2 0xf7c38e894d094a) (w 0xfdc1aa83a30e42 0x1ca4373871f0e46 0x122449584ef0e56 0x70c18e856c83d3)) (q (w 0xa3c14384dd0e36 0x24f438e85190a96 0x113c38c868905e2 0x12240f4842d0a66) (w 0x13bc39586e908ca 0x18ec254892b07da 0x14cc38c41e98892 0x1ba41ff894f0e46))))) (q (q (q (q (w 0x15b631d892b0e56 0x1cbc41481e90e65 0x7a6393856d0e4a 0x15b626e81d10999) (w 0x18ee29282870a31 0xd9a2f1c5e30691 0x132c320c4cd006a 0x243609d86c89053)) (q (w 0x49c48c89150d91 0x250c223891f01ba 0x11243748369002e 0x1c64499845f0d12) (w 0x1c7248cc72d0a62 0x2462495c2fb063a 0x1c641b4844701fa 0xb5248cc72d0a62))) (q (q (w 0x13aa16ac51b0a82 0x1f9c1008541871e 0x19942e485fb1256 0x1284311861b0c4a) (w 0x9cc39983df0912 0xd5c13c871b05aa 0x246446480ff088e 0x1cb40f485310e32)) (q (w 0x24cc224872107be 0x37447242d58e5e 0x11241b484470d92 0x23dc38e45fb9266) (w 0x232407f82d705b6 0x1cb429887190bf6 0x24cc22f8689031a 0x128431186250bb2)))) (q (q (q (w 0x1c8449983df0892 0x120c24b86a90e66 0xb54392839908f2 0x1c9c397872b06aa) (w 0x138216ac72d1242 0xa1c28d44e183ea 0x179c1a445fb8a4a 0xf4443f84a48bcf)) (q (w 0x181630283488c47 0x1852332c881094d 0x249416a46158c4a 0x22060a4848085ab) (w 0xe82307c7f10c1d 0x1fc627484e700c6 0x232422180bb002d 0x14e429b84cd1052))) (q (q (w 0x18c374851d0a2e 0xb5443d84a909ce 0x1e40b842d583d2 0x2396170833a8dd3) (w 0xa6248cc0610741 0x68c0ee4299834e 0x149e25c852683bb 0x87214bc1a7052d)) (q (w 0x68c0f0421d834a 0xa560d3829483c3 0x81227dc4b709f5 0xcf41ae4205833e) (w 0xe5e19f839686bb 0x81a1cac33f0729 0x12b426c4207833e 0x1486258852089b3)))))) (q (q (q (q (q (w 0x13d2140c1a10501 0xd041f944f5895e 0x71e0ce81c687e7 0x249a22cc0f508b1) (w 0x68413f492581ee 0x23c619f88f084ff 0x222d1c1b30b45 0x158c00445618ac2)) (q (w 0x156e2ad80088ac7 0x222aec55d0011 0x15d405840098abe 0x157e2cc81b08163) (w 0x6c22bac59b0361 0x167c0d845998b3a 0x6c62d081b08b37 0xd222cec5e10691))) (q (q (w 0x17c41bd43498bca 0x167e328853486f7 0x14d22d0c64d0a69 0x192c29a45e18ca6) (w 0x161e32f85868a6b 0x2c22c0c6550b01 0x19541bd40b18caa 0x15c631f857086f7)) (q (w 0x15ca2c4c6250b11 0x17742c145738bba 0x162e2ee858a8b07 0x15ea2eec6570bd5) (w 0x195c2d2457b8cae 0x16a632b85a88b4b 0x16aa29ac6570a69 0x19642fa45ab8cb2)))) (q (q (q (w 0x156e32c855a8bcb 0x16722bac6590ae9 0x193c2ae459d8cb2 0x166632785988abb) (w 0x222f1c64f0bc5 0x18dc2cd40098c6e 0xd2631b83488b37 0x179a2b0c6190ac1)) (q (w 0x173c2bc45e78c32 0x17362e785cc8af3 0x5a2b1c5cf0ac5 0x6d400b41a38346) (w 0x6a60d48016836b 0x5a0d2c1a5002d 0x6cc00b41a7834e 0x173e37c80168367))) (q (q (w 0x5a2f5c6c7002d 0x1c4c00b45f18e16 0x186638780168beb 0x70a00bc6a7002d) (w 0x4c0e1400f801e 0x5600a81c28027 0xa520e1c05f1141 0x4c449b462583b6)) (q (w 0x9e01381de8c6f 0x18fe009800f034d 0x192e00680bd11a9 0x16f2326c5670a09) (w 0x71416b45bd8ac2 0x194620e88e08c9f 0x194e28c841f0a39 0xf5432ac88702e1))))) (q (q (q (q (w 0x196619285648caf 0x197e3f2888f0671 0x4c42aa884f08dd 0xce2353c321091a) (w 0x1412363c31d0ace 0x30c20446f9913a 0x1c3e18a85548e17 0x1652326c64d0671)) (q (w 0x1c4e0098015001e 0xf42427c3ed0a35 0x1e41f186558caa 0x202613988089143) (w 0x238607e80ff0b29 0x1aa418e81450e35 0x111a493c8f7066e 0x219c2a9492b86ca))) (q (q (w 0x23c61f888f0926f 0xf3a49ec46d08de 0x1844236494186ae 0x253e3f683369287) (w 0x11024a8c16f0d91 0x8cc27d49419282 0x11124aac4ed12a7 0xb40d1495781ba)) (q (w 0x2066139881892b3 0x18ca4adc5e70c59 0x18ce11584f50bce 0x110c49d80b90b29) (w 0x2e4030859492bb 0x110c49d847908fa 0x214a4b0c3f512bf 0x18da429c4f309e2)))) (q (q (q (w 0x49c0b746378ad6 0x25961f6844292c7 0x259e19d85670a0d 0x25a6097848d08d9) (w 0x362325c0c30c95 0x25ae0b481650166 0xfca4b6c02f088d 0x1cac3894347868e)) (q (w 0xfce30283f28e27 0x11aa302c01f06b9 0x12a41f684e7071e 0x25c60f4896f85aa) (w 0xf441e785ed0c09 0x64c19b45ed8b3a 0x110405e840c92e7 0x6c49e4975888a))) (q (q (w 0x18c427a493d82e2 0x18c61f6846c89eb 0x24f609d893d0fe9 0x13424bbc35f0995) (w 0xf3a4bcc36503b6 0x139a302c3d10c0a 0x3ec222497b8952 0xeac1d383ce92fb)) (q (w 0xd541fd82d48757 0x50c2ca497f8e56 0x260623c847f0802 0xf4c1e7804d072d) (w 0x260e1dd809a809b 0x25424c2c0ff1255 0xffc4af495181ba 0x18be2b2862e92bf)))))))) (q (q (q (q (q (q (q (w 0x127a4bfc39912fd 0x128a4c3c8c50286 0x262e2a989899062 0x11024c6c8390945) (w 0xb541af87fb0712 0xd2c1a68986931f 0x261e1ff82d5073e 0x26460a4839f08fd)) (q (w 0x7a4119834b09f5 0x264e254897b09da 0x16540ed836309a1 0x13324cac4a90522) (w 0x1fc24cbc4d10702 0x2666254897b076e 0xa5a4cdc3650889 0x2676189830f0552))) (q (q (w 0x23124cfc83f02dd 0x50418749a1873e 0xb4a4d2c21b1347 0x216a4d3c0b9017e) (w 0x26a623e851b024e 0x26ae1d080110811 0x1c740c7865f0e39 0x14020c7c66b0d52)) (q (w 0xf6e1ed865f89e2 0x19ae1a6835f12e9 0xb424b2c0dd12c9 0x259423649ad851e) (w 0x250e4a1816e92cb 0xcda324c5650c91 0x12541aa49af85b6 0xf0c4a949b1892e)))) (q (q (q (w 0x8124a9c4e709da 0x1c024d9c5990b5a 0x11124dac04d0be6 0x256c26c49b786c2) (w 0x202e405850492b7 0xc8425288310aa9 0xd40ee48318926 0xa624dcc4cd0996)) (q (w 0x26ee16c82d7054e 0x26f61af845b0889 0xd524dfc39906a9 0x25da4e0c45b08ae) (w 0x3fc4cd497789b6 0xd7c20084409387 0xe641cf83550b2a 0x13bc41849c58e56))) (q (q (w 0x16540a481c30e36 0x11fc4c084010d52 0x1c644e189c508f2 0x1c9439889610a5a) (w 0x2586391872707be 0x6c444782670671 0x1fc0ed85611302 0x235c17180df01c2)) (q (w 0x5bc0b884cf05ca 0x165c21c8127124e 0x189c23c847f0bb6 0x117c40083990d12) (w 0x258422485431382 0xf7c0c4852b0e46 0x1ca4395872f0e3a 0x1c9c39886e70e3e))))) (q (q (q (q (w 0x235e39987250d92 0x249e265837f1051 0x118e231846106a9 0x235c4b0c5290e59) (w 0xef41c248d78e62 0x62438e43858846 0xe3c23989409303 0xc7442189309283)) (q (w 0x13ec2aa88a5127e 0x1ccc27783c309c6 0x2572271c9530906 0x154a421c4810386) (w 0x1c6c18e82fb0a1a 0x210c20085950436 0x250427184eb0402 0x1c8c38c89c30e3a))) (q (q (w 0x21f4433852b0a5a 0x189c30d861d0ad6 0x1ccc3988981094a 0x138e39783df0906) (w 0x28c02d80250119 0x223c19c825b013e 0x60c38e8199031e 0xf1424b868909d6)) (q (w 0x270422f83990786 0x14ac31387230bb6 0x138c22483850942 0xf7c24187310e56) (w 0x1cc44b087270e5e 0x9639286c911ae 0x11f20c7c31d066d 0xc7419c44e3827e)))) (q (q (q (w 0xc3c05f82969087 0x14ac39848d78616 0x107c263854a9263 0xbc4221844505ae) (w 0x2694046493f81f6 0x223c021809d0e36 0x8e411f87e5063a 0x14142aa81b7047a)) (q (w 0x1cbc39984ef09f6 0x114c1bd408d8e3a 0x155427e8107079a 0x207c49e8907066e) (w 0x4ec18e88430fea 0x189c2cb85db0c3e 0x1874433861b108a 0x41e24483df094a))) (q (q (w 0x269409388ab0b29 0x142c18a888f08da 0x1c64399854f0aaa 0x25940b744fd8a5a) (w 0x11041ab87e6911f 0x312455c3ed08d2 0xfe406980fd051a 0x1c6c275821b0b2a)) (q (w 0x24fc344808d020e 0x1cac1aa83eb081e 0x188444e86e70e52 0x1194335861d10ce) (w 0x49c294872d1386 0x11ac1c7812f0d52 0x1c64364888f1156 0x21f431385970a5a)))))) (q (q (q (q (q (w 0x129430d88450e62 0x1ccc244872f07be 0x1c8c38e894d004a 0xb62046c7271262) (w 0x41e07e80d3851a 0x13ac264821b0b2a 0x25d427e84ef09ce 0x23409d83510e36)) (q (w 0x223c455846b071e 0x1cb438c89c30d92 0x211443385290a5a 0x186c30e859710fa) (w 0xf7c4a684a50c4e 0x24c4391872f0e3a 0x1ccc244873108ca 0x149a046c727004a))) (q (q (w 0xf4091440f856e 0x19ae363850689fb 0x322354c3ef11e1 0x5ac089810f053e) (w 0xdc406e86c9025e 0x111c2a985770e02 0xfbc1f880090aae 0x7c02483ed0a16)) (q (w 0xf44483846b06ae 0x21f44228867079e 0x189c30d861d0b06 0x1b9c38f87290942) (w 0x12629587230912 0x1cc2087c3df0e5d 0xdea024c4490092 0x166401b835b09ae)))) (q (q (q (w 0x8142d6855d0bc6 0x154c18084f3063e 0xfc428884690a9e 0x1c7c394850b07de) (w 0x11b201bc3930dce 0x27041d18037121a 0x1c8c22f86890e56 0x15ac30f87310a56)) (q (w 0x219c30d88450c4e 0x9424484a10c3a 0x139a01bc08d0892 0x13bc16b84470992) (w 0x142c234854f12a2 0x1c64295872307da 0x1c4a089c38f0a5a 0xb5c16981d10506))) (q (q (w 0x5ae10d821111c2 0x13ac18784ef0e1d 0x44c236812702d6 0x1c7401b81930e36) (w 0x189c2cb85470e5e 0x1874433861b108a 0x1241c784490942 0x12242968719021e)) (q (w 0x27041d1845f0d12 0x1cac398852b0e46 0x1c9c3998025011a 0xb52012c73112c2) (w 0x12a41bf89270872 0x211423540378ff6 0x1284273861b071e 0x1cbc16983df0a2a))))) (q (q (q (q (w 0x1c6422484890a8e 0x10ec1f681e90a62 0x14bc391845b05aa 0x942a180370e5a) (w 0x1c8c22d82d5121e 0x150c01b872d0a5e 0x23c2524037804a 0x227430e83d10a0e)) (q (w 0x220c1dd83b50bfe 0xf7c1c787f10c26 0x1cbc4c981e912de 0x122423284a909b6) (w 0x1102024c4d30e66 0xb4a046c2d50702 0x1c6c147891f11c2 0x1b2444781270276))) (q (q (w 0x189c30d8597108a 0x1c741ef894d094a 0xdc01285450e5e 0x14c438c87330912) (w 0x248401280490e5a 0x12601280490e5a 0x23e14782110615 0x238418a89af05a5)) (q (w 0x1c6c147891f061a 0x1b2444781270276 0x25c2087c845004a 0x14c439687fb06be) (w 0x165c422810f0e32 0x1294313861b0bb6 0xcca087c025129a 0x13bc43386210c72)))) (q (q (q (w 0x1fc42fe85ff10fa 0x20a41c7834b0fce 0x1fec254899306ae 0x43c391852f0e5a) (w 0x124397871d07be 0xdc01284650912 0xffc04640498e66 0x136c4bf8992811b)) (q (w 0x234391852f0e5a 0x1cb4470891a811b 0xffc4c3898f0886 0x101428e410f92be) (w 0xe7c2ca89950227 0x133441481db1326 0x14bc38c872d0952 0x23408787230a66))) (q (q (w 0x1ccc01b80490e4a 0x5ba012c0250e4e 0x374223403781c6 0x2360a181608093) (w 0xc32087c3bd06a9 0x1c2c28c416b851e 0xa3c4a441e98a2e 0xc7e254897685ab)) (q (w 0x11fa199c2330439 0x4ec0ba435b9362 0x33e06780c486e3 0xdee13382690ac9) (w 0x9fa1c9c0ef02e5 0x191c29043a3853a 0xedc46543ef8bce 0x11a632485208873))))))) (q (q (q (q (q (q (w 0xa96152841507dd 0x110a1f7c149123d 0x24a226bc40301fa 0xa942a7455d87ee) (w 0x51c24042a58aaa 0x100c2214577880a 0x165615482948b07 0x233a30fc2930625)) (q (w 0x23742534647876e 0x138e20284e28c93 0x141a344c41b0819 0x212417f46c791ba) (w 0x1c2e13982d08dcf 0x68a012c0250e41 0xc3a387c031017a 0x105c1504713842a))) (q (q (w 0x55c0f38227075e 0x624365422782b2 0x105e249892c8543 0x1c6e193849311b5) (w 0x111c22483570cc9 0x85c18947218886 0x122441d88428e4b 0x1ca625484ec8e4f)) (q (w 0x952395c3210aa9 0x1cbe043872d8432 0x1cce09981370ac5 0xc8c19b82a30aa5) (w 0x134427282588547 0x4e42b0484983b2 0xb8c19b488f826a 0x97c0d848ab862e)))) (q (q (q (w 0xaa418948cf84ba 0x4c37648dd861e 0x23860078745002a 0x23c6212841b0a2d) (w 0x192486c08904ad 0x85c187490f8432 0x23c625488f09237 0x23b2490c61b1001)) (q (w 0x30423c48ed8a12 0x211c235492788fe 0xee41d0492d8946 0x24f6276893189d2) (w 0x238243fc87f07a1 0x4f40b148e18e8a 0x27c0fc88f8927f 0x34449f41f98136))) (q (q (w 0x594059816881a3 0x7fc1c589048167 0x7d40f041698146 0x24161ef873a91f3) (w 0x24fe4bd84a912a9 0x250637688250225 0x253614585250a31 0xc2a4a8c1cd04a1)) (q (w 0x9424aac30f017e 0x5c24aec255005a 0x151c222495f825e 0x117c34c496185ae) (w 0x1c3c222496585c2 0x108c23e496f8882 0xaa4198497186aa 0x11124c0c23512ff))))) (q (q (q (q (w 0x2ec0d349878d12 0x11fc20e810e931f 0xab414a410f8902 0xda24c9c51d0a2e) (w 0x2656223844306fe 0xffc28e49af8802 0x145c156851c938b 0x88c45849c787fe)) (q (w 0x271c14a851c9163 0x8544ce49c787fe 0x25c647389709393 0x9624e5c1d705ad) (w 0x7724e6c1a50346 0x77626584d103ea 0x13ea4b2c9650e81 0xccc27349cf8786))) (q (q (w 0xe24267433389da 0x239613188e493a3 0x13ea2d8c5b1048d 0xbc26849d3847a) (w 0xd7c4b849d5805a 0x11124b8c4470886 0x107423f49d786be 0x15624ecc8810816)) (q (w 0x13ac23f84810786 0x276e05e851a8ab3 0xee627483b909d9 0x27763d3852f0fad) (w 0x1ee03d80850cd1 0x1ec36980770ce5 0x1dcc298873693bf 0x1cec298879493c3)))) (q (q (q (w 0x1d0429887be93c7 0x19e41f1850693cb 0x14c43eb49e78f1e 0x21fc25349e98e92) (w 0x61c338487f87be 0x1b7a4f5c76f0d9e 0x1b524f6c6d50a5e 0x14c439e49ef810a)) (q (w 0x14cc3a349f18a5e 0x140a4f8c9f10f4a 0x4b435949f3913a 0x1b024fac7530da6) (w 0x27de3b086e1025a 0x22424fcc4930945 0x14cc3ce49fb81c6 0x14c436f49fd8e7e))) (q (q (w 0x14c43a649ff8d96 0xf7c1e84a018fb6 0x281613187689407 0xee427684771231) (w 0x274c1874307860e 0x1b3a48cc3b909d2 0x24624e9c769010a 0xc1e28c8517060e)) (q (w 0xe3c277880b0fcd 0x202e1ef84ed09d2 0x1f44009800f0be9 0x4c00786f0940f) (w 0x68c1284a098eba 0x282e009800f034a 0x3a506c6dd0025 0x28342f54a0f8dba)))))) (q (q (q (q (q (w 0x1640454a0d941e 0x94402c8958941f 0x54504495984aa 0x28464aa89589413) (w 0xc3a505c0151415 0x284e1048a119422 0x2832505c6dd1416 0x1bd2506c6dd002a)) (q (w 0x8e42744a15802a 0x3c0098a14942f 0x3dc16c4a158ee2 0x265c1b34a1983aa) (w 0x287625484d09437 0xc2a50fc4a90999 0x7c41284a21855e 0x10742044a2383ee))) (q (q (w 0x289e1068258944b 0x28a610488bf061d 0x1e5a510c2a71441 0x1b12515c3e107d2) (w 0x2652516c4890916 0x75416c4a2f8806 0x1adc24987b89463 0x1744624a2d945a)) (q (w 0x28d610b8a209467 0x213a49ec2171279 0x28b4451484f8a3e 0x28de10b89549147) (w 0x28e6221893b0201 0x28ee4ea81d904ad 0x13aa0e5c1cb1219 0x65436c4a3d8402)))) (q (q (q (w 0xac0188256947f 0x290e1198a0c9483 0x8e40db81bd1415 0x50c23f4a0b847a) (w 0x1a8c523c39f148b 0x120c24484930dae 0x13a403184e69493 0x29361ef84a49497)) (q (w 0x1b8a527c03f023d 0x6401c4a518a56 0x24c25383d306f2 0x1840a5401987c2) (w 0xde60a2847c8073 0x10344ba800d06d1 0x28fe51f866894a7 0x1fea52ac4890dad))) (q (q (w 0xcca52bc38906fe 0x7440e682950022 0x1474292892f141a 0x1332199c4a90a2e) (w 0x59c3514a5989ba 0x13ec353823f047a 0x1022353c6e509de 0x17aa52dc367001a)) (q (w 0x296a52ec3650806 0x17aa52dc3550732 0x26ae4d58405073e 0x1b6436782631015) (w 0x277c12d809c9017 0x1b6252fc24d048e 0x19a403d83d307c2 0x26ac49f407b813a))))) (q (q (q (q (w 0x24fe291834b06c6 0xee44bd84dd1485 0x24fc1aa8a5b1052 0x148c25486dd14ba) (w 0xd4199493f8a4a 0x8cc50684dd099a 0x872199c4a912f6 0x133401a81cd125e)) (q (w 0x290e2548a0d09ba 0x26e401a82910bd5 0x18dc3014a5b899a 0x1b640b387e70d46) (w 0xd5c2f580bf016a 0xa5205ac2730da6 0x2d4006803305ae 0x1b3452d84c70a7e))) (q (q (w 0x6dc1188211041a 0xeec36b86e11486 0xccc1c78399076e 0x148c36e83550772) (w 0x2d6254851d0a4a 0xa44199c5330d95 0xd7c1b186d50bd6 0x12a449f851d016a)) (q (w 0xa1c19940b58dca 0xb5a199c4a90a32 0x30c14a86378a8a 0x12a441485170a32) (w 0x24fc1088306927f 0x20a426e8333141a 0x17ac1b180350066 0x146452e80c30daa)))) (q (q (q (w 0x2d625480b50a2e 0xd5c12a880b0d91 0x13a411c88b90da6 0x12a405a82130dc2) (w 0x24bc2e586cc860f 0x13bc1dc8a490402 0x292c27d86d90d9e 0x1b942548273060e)) (q (w 0x297a183c0b50016 0x7bc0f9807b107a 0x15450688a70d92 0x1b4c10082330432) (w 0xd7c4d5407b838a 0x1b7427683b906aa 0x194c28e80b50016 0x1ea199c4a9060e))) (q (q (w 0x18c4bd88b906ae 0x84c50684dd099a 0x146429280b50666 0x283203dc4a9060e) (w 0x86410981dd0c76 0x12a426881f50016 0x17aa05ac07b0ff6 0x146410e80c303b2)) (q (w 0xc1e292894d0a2e 0x13440fa8233141a 0x2d403d87fb0952 0x13440de83068667) (w 0xc1e05a807b0952 0x3429f82d303b9 0x83420f85130812 0x1fec0fa8307141a))))))))) (q (q (q (q (q (q (q (q (w 0x12a403d84d10e1e 0x18942f54363816a 0xd8a29fc0c30a27 0x14f41aa839912de) (w 0x14fc28c865309b6 0xccc4bd80b50dba 0x7d41838a0d0422 0x1ec3fd84a909a2)) (q (w 0x3414881dc8667 0x14720eec4d10a26 0x83410881dd0666 0x7d405a8307141a) (w 0x1ec3fd84a909a2 0x75c5058294816b 0x157442f41f5837a 0x1ec3fd84db06aa))) (q (q (w 0x1b7425480b50772 0x77403086a6860f 0x1b5c183828f0d9a 0x145c0fa83fb0842) (w 0xd5429186510ca6 0x1b7427d81bd09b6 0x13a403d84d10ff6 0x2d4276838f0772)) (q (w 0x136c1aa41dd8952 0x30c28b852303eb 0xee403d87fb0dba 0x7760ee84a9016a) (w 0xee40ee865303e9 0x12a403d87fb016a 0x1840a8407b8dba 0xb44044898e816b)))) (q (q (q (w 0xa620eec25705ae 0x113c3c541f58186 0xe0449943078d26 0x113c3e143338882) (w 0x16c12843638d3e 0xb4405d82988a27 0x8642dd453d85ae 0x144e28982568a7f)) (q (w 0x1b7c2ddc07b0dc5 0xde0bc80368b97 0xc341878215131d 0x120c23e88a28c4b) (w 0x167400281c68d4f 0x1364314862b0b4a 0x28fa002c4ad03ca 0x85c47746c99042))) (q (q (w 0x2086042873a9017 0x24143a448298e32 0x229e06a812490bf 0x21fa482c3df094d) (w 0x109c207487f810a 0x138625a84e0881f 0x342364c6c913d5 0x5431f40d18656)) (q (w 0x24be07f8a308c7f 0x1c6a1f9c34107e5 0x12bc429471b8322 0x24fe00889c890a7) (w 0x25b23aec75d1411 0x7544dd496d8056 0x2c006814a9357 0x1fec25486409393))))) (q (q (q (q (w 0xd426388f88c83 0x27ae1b4844491f3 0x6ca504c02b05ad 0xa1c1488a150416) (w 0x282e02f89588417 0x12aa506c20d04a1 0x18c10e4a318a2a 0x136210ec4e909ce)) (q (w 0xf8c3c7462f8c5e 0xee427d4a3f8cf2 0x544e64a4389d2 0x286e50d84d09493) (w 0x22a52dc0b90299 0x297612b85130056 0xc321c5c38b0085 0x3ec1694a5f8172))) (q (q (w 0x4c00a81a894c3 0x18fa531c4b3001e 0x540d14a658506 0x149a534c01314cf) (w 0x1e439d441f883e 0xc3c030814c94d7 0x13bc43b4a6d92aa 0x29c610b8a1094df)) (q (w 0x24ea539c3ff0a2d 0x3842b14a7587fe 0x29e60a2847e94ef 0x246253dc39f1101) (w 0xcb45324a7d8956 0x96253fc313061e 0xa3c1854a818112 0x2a1605c83129507)))) (q (q (q (w 0x29944a481db05a1 0x26b401882d2950f 0x29941694a89851e 0x17aa545c031039e) (w 0xdfc4654a8d80b2 0x2822465c443088e 0xa0c2934a09805a 0x16445f4527851e)) (q (w 0x75412c4a8f8626 0x2a3e547830a9523 0x2a32549c28d0615 0x22e44074a8d8056) (w 0x285e50b8a42952b 0xb4254bc0fd05a5 0x7445324a9983ae 0x154a54dc2d305ae))) (q (q (w 0x2562427c46d109e 0x288c5314a9d828e 0xbbc5314a9f9442 0x18c4624aa185d6) (w 0x10dc0b94aa380be 0x25561048954954b 0x2a9e00a800f0349 0x54009800f0df9)) (q (w 0xa141684aa98f26 0x2ab609686b69557 0x2ab2557c171103a 0x14c43ec4aad8276) (w 0x3bc07186949563 0x5400787069567 0x4bc3564ab58026 0x1a2c072873c956f)))))) (q (q (q (q (q (w 0x1ef455a4ab39566 0x21be4378248956b 0x4c00a800f0be1 0x545034ab98f92) (w 0x92441e83d0940f 0x239c465847c9577 0xe2442a48cb87fe 0x130c19943898702)) (q (w 0xd5421c865110aa 0x11f447388c50712 0x214402433387fe 0x2141ea4389949a) (w 0x2afe0be86d8957b 0x86c2768a310625 0x23aa518c8810292 0x15dc202831309ca))) (q (q (w 0x14ec4854ac1828e 0x1b64042878e9587 0x2b1e1008246958b 0xffc4b688c9101d) (w 0x2b2e13183389593 0x2b361708181066d 0x8124aeca1712b9 0x2b3e17d82fd009e)) (q (w 0x2b4614889db05a5 0x13ea4edc98f13b5 0x79426c4ad3878e 0xbac0804ad5897e) (w 0x2b5e008800b05e6 0xdc256cc085112d 0x14cc3d44371810a 0x1f943ba4adb8a5a)))) (q (q (q (w 0xa3c28d47e59186 0x2b7605d84429187 0x1b9c2374adf8186 0x2b8e1ef878a95c3) (w 0x62436a4ae58a0a 0x2ba624785e695cf 0x176c575cae70671 0x1966191865895db)) (q (w 0x1d5410b8a171421 0x141a577c315063a 0x2b9c19d4af195c6 0x20cc4928a8695e7) (w 0x1e8c2748a4b0422 0xf9432f49259136 0x285c11e8a108cbf 0x2a1e10b84e91486))) (q (q (w 0x81a57ac2930225 0x123c2f44af78096 0x8045214af98922 0xe7c2764afb843e) (w 0x91c57b824a95fb 0x2ba62488ae895ef 0x13a2525c4ef1495 0x13bc57fc5c3041a)) (q (w 0x95c0178a1a9603 0x6f45214b0389a2 0x30c17d82950402 0x2c1628c851704e6) (w 0x2c1e0ed80f705ad 0x1cf434a889b1066 0x15944d282df05ca 0xc8c19383250d6a))))) (q (q (q (q (w 0x2bcc16d8339062a 0x2c2657386ff0f42 0x20ca585c5090a79 0x272c0eb8a410a26) (w 0x92400e81c6961b 0xddc253401d848e 0xb42280c3e70a02 0x2baa587ca650a8a)) (q (w 0x292c2814aeb8ba2 0xb4401984d3131e 0x292e26884cd05ae 0x2bda4f7c9ef0f15) (w 0x1e2a57dc24715f6 0x15145254b119406 0x170a525c82d03ae 0x14ec29282d10392))) (q (q (w 0x83417d82730a32 0xe3c5884b138402 0x285c12a84ed00ea 0x292c3d288991626) (w 0x175c2e2887d113a 0x2bbc3aa83390ba2 0x1e7c57387ab150e 0x2a3e10a8a8e9497)) (q (w 0x2bfa525ca4b0ed5 0x154426684ef039a 0x2c1428f85370a4a 0x219c2988adb0f4a) (w 0xce42e885d30b8a 0x1cf45438aef0eaa 0x2bbe3cf8ae70f56 0x2bfe186813d1065)))) (q (q (q (w 0x292e3b58a4b15dd 0x27be18e89ef1165 0x134c25f84cd0f49 0x22741238af1038a) (w 0x8042e885d70ffe 0x2262577c4ef09d2 0x91c00e81c5135a 0x214a00ec2b90ffe)) (q (w 0x186c251845308a2 0xb942af85a5003a 0xc8c2a689250d2a 0x2bbc579833905b6) (w 0x13a410089ef0eaa 0x1e843be84ef09e6 0x1e7c57387230dfe 0x175c44e8ae48d2b))) (q (q (w 0x514483879c90a7 0x13b448c838f024e 0x169400e49258f3e 0x80412381e30abe) (w 0x1e843ff8845124a 0x128a4f7c2db0dfe 0x2ba42f3854f082a 0x14140f583e50362)) (q (w 0x18e432d85010a06 0x1d5435a89ef0c36 0x210c1918327064a 0x1a544298af30672) (w 0x1e843be879f15ce 0x292c3b587230dfe 0x1406526878a882b 0x91c15e8aef15e5))))))) (q (q (q (q (q (q (w 0x1e7c27784e90402 0x2b1c52145e78ffe 0x26e426681b7038a 0x140c57686428d2b) (w 0x1ffc2f3869509a6 0x14c43d2879f0e46 0x179e3cf8aeb0e7a 0x249426e82110b85)) (q (w 0x1c8c3ff88450d2a 0xd44128afe8d2b 0x170c26e84cb099a 0x16cc44189250422) (w 0xaf42af85a915f6 0x1a542e88af305be 0x14c456d87a5129a 0xc943aa86b5134a))) (q (q (w 0xc54191831d064e 0x1bfc3d0879f0bce 0x1dac20a873d0e46 0x5ba20ac7ab1496) (w 0x26d43c544cb81ba 0x32406e810c8b67 0x9f40f581ed05b2 0x136422a827304ee)) (q (w 0x18b42bc860b159e 0x2ba457c859d0b5e 0x13cc1bb8493091e 0x141425384a509e2) (w 0x17542c0831d0cd6 0x176441b85d7113a 0x137458740c99086 0xd5c43b84290472)))) (q (q (q (w 0x1d450183d3071e 0x85c40782510f16 0x2b9c57180c90eaa 0x226425581d70f3e) (w 0x1e8c3d0877d0f52 0x326391887d0b8a 0x16ca086c20d1541 0x12f42788277891e)) (q (w 0x19ac28284a509aa 0x15e63d0877d0e4e 0x20dc2eb889d0f4a 0x1e7c57388430bb2) (w 0x16ce3cf8ae30952 0x12f4278848904ed 0x141c28284a509aa 0x20dc57187a10efa))) (q (q (w 0x9de2eb85d9113a 0x85c54183150672 0x1e7c57385b30eaa 0x21f406484a90f4a) (w 0x12a43d240c98e46 0x1e2a26ac53115b6 0x177410183970c0a 0x178c38082470bee)) (q (w 0x13c41bb848f000a 0x19ac28284a7094a 0x1ffc3d0877d0e4e 0x20dc2eb889d10fa) (w 0x1e7c57388430bb2 0x226439e80c915c6 0x2bda101c4d50f3e 0x123c57480050b5e))))) (q (q (q (q (w 0x129427884f306ee 0x20dc2838505094e 0x16ce2eb85d9113a 0x1e2c026c36d0099) (w 0x1294244849115f2 0x17e43d0877d094e 0x71c00082068b87 0x169457b801d0003)) (q (w 0x7ac2cc855f0b5a 0x170c310889d0a0e 0xcec191832505b6 0x1df42d98b090672) (w 0x21f43ff86ff0f42 0x1d543cf8ae70e7a 0x12ac3cf820315c6 0x135439e80c91132))) (q (q (w 0x227443e8578803b 0x210c2ec88370bae 0x1e7c57387a515c6 0x6a2064c01d0952) (w 0x21b44088a8914be 0xce419d831505b6 0x3243aa8277051e 0x12a43d2879f15ce)) (q (w 0x135439e887d003a 0x7620a876b0f56 0x1292064c4050c79 0xce457185050a9a) (w 0x1dac3d5879f15ce 0x7431c861b0ba2 0x71e1d884f6803b 0x1542101c8b90e59)))) (q (q (q (w 0x2c1428f85251602 0x7340eb873d15b6 0x171417c87ab1606 0x9de2e988670ba2) (w 0x83417d8aa10e15 0x1cf40eb82510402 0x17442e2827709aa 0x1e7427186b484ef)) (q (w 0x105624184890926 0x138e2aa84ff0949 0x171441b865b082a 0x16642d68acf0b92) (w 0x1cf456d82bb05ba 0x2c0c0ec81d71066 0x96c37f87a10406 0x1e7c573826904ce))) (q (q (w 0x1eac18e82630e46 0x2c34555853c89ef 0x1354254873d03ae 0x9dc19b82db09ee) (w 0x1c8c3cf8ae704b6 0xc7417c801d04c6 0x155213bc7ab0ed6 0x13a441984ef082a)) (q (w 0x17144338b1312ba 0x1eac3cf85d10ba6 0xa4449c851c89ef 0xb6c0ee81d51066) (w 0x2b9c10184f7066e 0x13de3d5831d0f3e 0x944289810d03b9 0x21c034890e821b)))))) (q (q (q (q (q (w 0x1ad44198143073e 0x122424984150f3a 0x219c41b84e283bb 0x6a2271c5d30bb2) (w 0x13bc28f853f15a2 0x140227fc5550aa6 0xb6c27f8661106e 0x7540ee84e3066e)) (q (w 0x226439e84f7021a 0xc7413b87a50a62 0x1eac135867504b6 0x98c391879f15ce) (w 0x200a086c76b003a 0x105430f84a5024e 0x1b540d484ab07be 0x1d404381d70f16))) (q (q (w 0x94412a873d03aa 0x1d54543821709aa 0x1e7c3d58ae7021a 0x19d4131872304b6) (w 0x763b5801d04d6 0x2182086c0871129 0x122425241dd810e 0x10562b18af884ef)) (q (w 0x13562b185ef06b9 0x95a271c39f1461 0x1e9a27bca0903aa 0x4dc2ab401d803a) (w 0x14060e68a5889ff 0x102227ac59909e9 0x213a204c51d0ca6 0x29322a6c8671106)))) (q (q (q (w 0x15e63f585518c36 0x155a13bc3e904ed 0xdcc2ef45a58106 0x11c20c80a70036) (w 0x128c2528553075e 0x5640ab817102de 0x16242b488370cb6 0x124c17e85c90b8a)) (q (w 0x267a023c321025a 0x5c2053c13b0912 0x4b417e43af8fd6 0xcdc15d82fc8b13) (w 0x4ce09984fe8b67 0x158227fc4890aa5 0xa5203ec08100fa 0xdd426c40818186))) (q (q (w 0x89411585050a06 0x170e55986d4844b 0x15322eac8170491 0x286a2efc4890276) (w 0x216c2ef45e78952 0x182c22a45df8276 0x8e4275460b8b3a 0x2b41d1461f845e)) (q (w 0xf3a330c2ff05f6 0x17a41cb835907ba 0x29044c746758bf2 0x75c4e582d10a26) (w 0x1fd440c82fc8d2b 0xce42e887eb0b8a 0xabc16846ff8276 0x21440e470b8552))))) (q (q (q (q (w 0x14f60e4853c8e47 0x2382140c5bd0501 0x129a2dec32b065a 0x8544d1473d900a) (w 0x1e7e21883d28eab 0xcc23d0c357099d 0x200e18683130462 0x932402c0dd12c5)) (q (w 0x1aca40bc173102e 0x85c0124819810a 0x213e12b80249067 0x96c03a81c5048a) (w 0x6840568280848b 0x128c21a8934815b 0x10cc4a142819212 0xf4a140c281085e))) (q (q (w 0x186c2cb887d154a 0x10c40ae48538c4e 0x57642984a70866 0x1aca218c4f909d5) (w 0x85c54044f9864e 0x218629586c290a7 0x19f244ac2110861 0x243e515867307be)) (q (w 0x149a492c4dd099d 0x137c1aa495d884e 0x268e136825492c7 0x208436549ef8412) (w 0x28ae0e287a09043 0x10b455980e70d09 0x28c6042817281cf 0x72412b4a4181ca)))) (q (q (q (w 0x4c5534a4b84de 0x2a060e9899694b3 0x281a449c8930fa1 0x98c4a34a078fa2) (w 0x2a961cf84ea928f 0x2932553c1a305a1 0x98c363c3df0d8e 0x295652a86e4958f)) (q (w 0x17443ff82c30495 0x1b0419387de8587 0x1b0409787b4959f 0x293441c881495c7) (w 0x14c429685ca95cb 0x1292573c6cb0b97 0x49c1d74ae98906 0x4ec14043af8ba2))) (q (q (w 0x71416d82d68503 0x177a575c24b0676 0xbfa576c5c7063a 0x17642e483390486) (w 0x662b780188487 0x153c2a983ad0c65 0x15be19180ac875b 0x18ce19b8815159d)) (q (w 0x2d2577c07102c1 0x2a9a059c3c90166 0x12241404aa7834e 0xe5602883948503) (w 0xaf615e82bf15b1 0x13f2161c2c31121 0xd9426744fd85da 0x15f62be80f095e3)))))))) (q (q (q (q (q (q (q (w 0x2bce0cf819d0499 0x1fac2e385d10b65 0xa1c53045b38b1e 0x2cc0b24afb85d2) (w 0x11bc354846c8167 0x2bfe41c8a4c8d53 0x5a431c8630f55 0x2c06009800f002a)) (q (w 0x22643d2852b0fb1 0x1f6643086b48f4b 0x118623080d70241 0x4c00780150c31) (w 0x9e0f9802690c3 0x2266197823b02c1 0x1aba581c5310ee5 0x50437a4b0582fe))) (q (q (w 0x2c361178a589613 0x4c00a852d0be9 0x1b2a587c8e1001e 0x1d1a588c6e30a5a) (w 0x1d2a589c52d0a52 0x5c2558cb131562 0x542044b15825a 0x20fc4af4b178c7e)) (q (w 0x18fc2044b198916 0x1d9440e86e49637 0x1d4c04286cc963b 0x2c860bf8900963f) (w 0x204a10ec4b70439 0x2942409c20109de 0x64c3ba4a5180f6 0x60c3474b238d3a)))) (q (q (q (w 0x64c3424b258312 0x14c434d4b278312 0x298c58d4b298d16 0x296c1694b1b802a) (w 0x60c0bf86829657 0x1a140c686a2965b 0x1f344304b2d965a 0x1ca4119897a90c3)) (q (w 0x2cc6244879a965f 0x2cce35984930f35 0x2cd63ef84930d81 0x1e763ce852f0f65) (w 0x2cde3d5852f0fb5 0x120259cc02b04f1 0xd44ca4b3b8172 0x1ee259ec2d7088e))) (q (q (w 0x3fc0d44b1d963a 0xf8433f4b3f81fa 0xf7c39e43e18f32 0x14a43eb473d810a) (w 0x1e625a0c7dd0faf 0x13b25a1c7950a52 0x3c5334b458436 0x10f446c4a678026)) (q (w 0x4bc3ab443d8066 0x13041e948d98d5a 0x18e42dc887d0496 0xd40ef44c18c86) (w 0x24043fa86b683bf 0x209e4138248968f 0x1b52580c6bd1601 0x113c3d34b498a56))))) (q (q (q (q (w 0xfa43604b4b8d3a 0x14bc35a4b4d8cce 0x113c35a4b4f8d7e 0x7fc1c54b518d06) (w 0x2b4e11f8ad28717 0xcca3f2c2410fc9 0x9b40ee4333896a 0x39e15c80e683bb)) (q (w 0x2b0252fc0bb14bd 0x344ed4ac18526 0x18be256862e93b7 0x71a27ac4af09e9) (w 0x5fc02341c7895e 0x8960d78224808f 0x2a320d0c1a104e9 0x64420b42758172))) (q (q (w 0x2a360bf8b18882f 0x261e4b6802f130d 0x2cf2119c23314b1 0x257a0fac2d303ea) (w 0x1ee4362807702f6 0x290a0bdc6e50d02 0x72443a4b19847a 0x2d4e14681a690eb)) (q (w 0x1ae25aac4ab09d1 0x1e43cc4b5782f2 0x255e1ab895696b3 0x14f25adc20105fd) (w 0xffc23c453d8372 0x1626190858896bb 0x6925afc28d152d 0x2d86186886d0172)))) (q (q (q (w 0x2d8e08180b90c49 0x26825b2c20914b1 0xa4454b49a18286 0x9544ac8a3296cf) (w 0x6945214a339546 0x21c607e88709487 0x2da65928b270d9d 0x234e14788d304f1)) (q (w 0x2dae14680fd11a9 0x2626244898909fd 0x2db616c80c31375 0x69a5b7c3df0ed1) (w 0x2dc6186828d134a 0x5fc357813d1611 0xc544594b098d9e 0x22ce189830d0402))) (q (q (w 0xc3c186828d0349 0x2dd60a086a296e7 0x141a2d8c5b10671 0x65c08e46498c92) (w 0x2c14367411d8196 0x2dde0428794960b 0x2bf25bcc0850f2d 0x96c4ac4afd8432)) (q (w 0x6440c486a296f7 0x6242f54b05960a 0x1da40c486d296fb 0x1dcc0c486de96ff) (w 0x2e0e5be86f49703 0x2c14584813d16f9 0x2df615581669613 0x37442286311329)))))) (q (q (q (q (q (w 0xf7c526899f0c36 0x44e1488112970b 0x10341a6841b13d5 0x285c10149eb932a) (w 0x1c4c5b942038432 0x24e606189388e27 0x285e3bc84930d5d 0x2dce05f80c10a39)) (q (w 0x2c225c3c4231265 0x1262584cb050282 0x3f44654b898ca2 0xcdc40482fc9717) (w 0x1a4a404c5d90b92 0x7dc5b24b8d8302 0x261a5b2c25704b2 0x6fc10e4987801a))) (q (q (w 0x5244ec421d8966 0x3f44d749d98022 0x18f6200863c935f 0x1b4c35985890ea5) (w 0x2e461cf8478971f 0x24aa326c4ef0c99 0x39c2e1492b81ba 0x6a40d98a4281cf)) (q (w 0x28411b80728b87 0x2dc06c40738136 0x290e56984ea846f 0x1d343a4866b0e69) (w 0xbc015844495a7 0x2e5609d846c9727 0x1e3a5cbc0790d01 0x6243b64b7f96fe)))) (q (q (q (w 0x1da40ca86729733 0x2e6436b41958f1e 0x1a3c0bc86ce9733 0x60434141798d5e) (w 0x4c41908ae09737 0x28ae515824a8263 0x2b8656680e30fdd 0x12625cec85b0a99)) (q (w 0x19825cfc34b069a 0x2e862ed818f0ad6 0x2e225d1cb990f59 0x26664cc84a90786) (w 0x109c2b5885b0a35 0x155424c8663083a 0x198e24184ef0786 0x17442e985c51739))) (q (q (w 0x17443f5872290b7 0x1b9c5ca4b89804a 0x14c439f46e78276 0x2e9630e8a4c973b) (w 0x65c090815b013d 0x42433983d70d26 0xb6c12d807501ba 0x1fd42518277094a)) (q (w 0x18740c78843103e 0x4ec576885b0b1e 0x1da43698b7f063a 0x56e241878f0f2e) (w 0x2e8213bc2f114c1 0x2934393862704d2 0x2da4393826707be 0x1b642e583df04ee))))) (q (q (q (q (w 0x1b9c57386e10db6 0x13ac27382010a2a 0x107424c83c3076e 0x1424241893307da) (w 0x126c0ad8b9f1332 0x191c51e86e68b97 0x4ec331893307da 0x120c2e587710d9e)) (q (w 0x29322e5cb9f1332 0x145430d8277164a 0x191c5ca8953108a 0x14c439b893307da) (w 0x1dd436787730ede 0x56c2e5831d0ee2 0x120c4cc849b173e 0x126e2e385de82b7))) (q (q (w 0x28f433045cb8b1e 0x210c0c7826904ce 0x189c29885db0ad6 0xc743da87af094a) (w 0x12641e18b990eda 0x120c499841d0c8e 0x26643d987b10a12 0x1e343d683df173e)) (q (w 0x1b920adc15b0f6a 0x24cc1ef83ed1296 0x1ee42418b9f0f8a 0x56c3ef87790f36) (w 0x5f45cd415b9332 0xbec15d86608bbf 0x15540f38229147a 0x176c2b58867031e)))) (q (q (q (w 0x262c313861d0962 0x191e18e84a311b6 0x14fc27b8b670b85 0xb6c3e08263004a) (w 0x1d04421818f04b6 0x4ec0c08ae110b6 0x1dbc36c8699063a 0x12641e184830f5a)) (q (w 0x191a330c45f0846 0x120c22483b70786 0x1cdc2a38b3c8c8f 0x2e5429880dd07da) (w 0x1db436787730fea 0x186c2cb88450c8e 0x19845b484a30c4e 0x1424241899908be))) (q (q (w 0x56c21184990892 0x1e341ef87b48c8f 0x198e5ce87b28cc3 0x19ce3d687230db1) (w 0x17ec5258a270e2d 0x1a0401283ed03aa 0x1ba43918b9500ea 0x1b9458e813b170a)) (q (w 0x189c2cb87b90fbe 0x64c251861b108a 0xbe43cd85310e9a 0x1124241845f0d42) (w 0x1f143bc89990fb6 0x206a0adc64702b6 0x2afc35c464786c2 0x147236dcb050ede))))))) (q (q (q (q (q (q (w 0x1b9e22189930176 0x1ec606580f5023d 0x9240dc0ff136d 0x21142a8485b8432) (w 0x1a140c586a28aa3 0x1e6a0bcc1790bbe 0xb843a4418b89f2 0x14c435f44f98d3a)) (q (w 0xa2c104863e8bbf 0x252e56e8a388517 0xa2e187828b0619 0x1b32486c1d91219) (w 0x26de3a787590312 0x208a51ec13d0351 0x734492482386ca 0xd940ec84d0924b))) (q (q (w 0x64c4c688e489a3 0x1da43cb873b0d26 0x50451e48e58f1e 0x50409e86fc931b) (w 0x98c04289fa947b 0x1f044b286d90d32 0x28c24b2c76f0e82 0x1d24370869d01c6)) (q (w 0x1a640c0896493f7 0x29324b2c76f0db2 0xc545084a61906e 0x21da508c33704b6) (w 0x2e1a55fc3c3076e 0x14c439a4add883a 0x26640ad8aed8ebe 0x21be042886e960b)))) (q (q (q (w 0x6244598127104d 0x98c4f28ae7010a 0x14544f089e313d2 0x2c7610080251266) (w 0x2c9c573886f1499 0x27a44f0896504c6 0x2c74224845f11ca 0x13ac10080250906)) (q (w 0xf0c5828abf09ce 0x266456e8499076e 0x2c7c124486f973e 0x75455348e584c6) (w 0x2cfc439496585ae 0x23940128219125e 0x80449984d70a2a 0x2cfc4b24ae78e9e))) (q (q (w 0x12fc32449658432 0x25940128263048e 0x11242a3853915a2 0xf7c31385b915ce) (w 0x1d644db8761149a 0x120c3a9875f0e9e 0x804273886f02b6 0x12641db83c309d6)) (q (w 0x56e5cf899915ba 0x86c5508b3f1021 0x139c275815b112a 0x2b7424c83c3076e) (w 0x56e4378999173e 0x2242437c219167d 0xcea44ac07904d6 0x6443e049659422))))) (q (q (q (q (w 0xa843a041918d82 0x26660a0815e8543 0x28460b5805f1505 0x56c4998add14a5) (w 0x24bc07e81a495bb 0x9cc4154ae785b2 0x75c4e582d905b6 0x69c0158258960b)) (q (w 0x2a4258ec28d059a 0x9540124a918056 0x2acc07386ca964b 0x4c6246813081cf) (w 0x2ace0f48525162d 0x2cf635f83210ebd 0x2ade0b787f5156d 0x13b25c2c07902e5))) (q (q (w 0x18ba536c21714da 0x2e1e28385050456 0x20524c3c02b130d 0x1f0a161c2630586) (w 0xaf41614b998312 0x154a161c08504c6 0x4a42d24b9b864e 0x5bc0b9855f0256)) (q (w 0x20aa094c2bf05ba 0x16cc48082c1057e 0x1d8c361888d025a 0xb064ab83d28257) (w 0x65c33f8079112a 0x20dc25284930d86 0x117c2e885d910fa 0x1f840bb877715b6)))) (q (q (q (w 0x1e643ee87c307be 0x1b0c0cb867e8b4b 0x169419d88f704d6 0x1f843ee81770eee) (w 0x124c41f81288b4b 0x15d400c412985be 0xc942b885ff0c36 0x2e1441785930fd6)) (q (w 0x215a00cc07904d6 0x124c09484a504ce 0x19fc0cb86c3064e 0xafc16e82df0032) (w 0x1c443c387cf0b4a 0x1f840bb8777020a 0x1e643ee87c307be 0x27bc33f45a58dc6))) (q (q (w 0xf4c135876300ea 0x176c43e833b031e 0x2912415c6270c36 0xfd42fa83550736) (w 0x122436187b70802 0x20ac25284830926 0x1f4416d82f5161e 0x941ef835f06ae)) (q (w 0x2ac456d87dd0586 0x1e6415c8b110eee 0x17d413685129057 0x2dc47c8b0f0082) (w 0x48c090854b03fe 0x16943e8841f1056 0x94222835f1336 0x117c22187dd0586)))))) (q (q (q (q (q (w 0x2c443bb8ab115b6 0x4aa415c7990572 0x35415a85f510da 0xbcc09082ab019a) (w 0x117c558899b1056 0x2c442d2877715b6 0x2bfc3ee40cd8572 0x232095c799066e)) (q (w 0x122436187b700da 0x2662046c4830926 0xc74361876300da 0x2340958315064e) (w 0xbcc17a8117161e 0x1ddc15c87d105b6 0x3e407a85f50b4a 0x1892036cadb019a))) (q (q (w 0xc7436187630282 0x1892046c315064e 0xb7c00c41178656 0x120c034812b0cfe) (w 0x1c443e7816302be 0x23406e85a5020a 0x2c443ee82c3004a 0x3e407a85f50f32)) (q (w 0xae456d8777019a 0xad603481608557 0x152c26d80411362 0x29c3db82ab056e) (w 0x3743e881170ec6 0x33407c80f50bea 0x1f74161802507be 0xae458887771562)))) (q (q (q (w 0x35414d81b90f32 0x117c03685a5114e 0x12243db404195b6 0x1040938143133e) (w 0x3d42fa80dd1622 0x1f741ef80cd01f2 0x1063cc82b915b6 0x188427982670df1)) (q (w 0x124c0958a4d0252 0xf7c38887870f9e 0x96c397406d8f32 0x176c33f8339022f) (w 0xb7416f86270032 0x1c443e7812b149a 0x9404680dd020a 0x1e6458887dd0586))) (q (q (w 0x33407c80f50bea 0x6615c8adb0eee 0x264136826f161d 0x1a40438161022a) (w 0x1e4135882e8253 0x50c094867f0257 0x6424184890f6e 0x23403686c30082)) (q (w 0x17d43ee82c3004a 0x33406e80f501f2 0x1ddc56d87990fa2 0x1f0c15c8b110b4a) (w 0x2e6458840198fc2 0x6615c87770032 0x10622884530bd1 0x129c5268659074e))))) (q (q (q (w 0x174430d83d1159a 0x164c3f582690bfe 0xf7c07181731122 0xeac020406d85c2) (w 0x2b342538a4d0cb2 0x2361ef85d10c36 0x2b44f7829b161d 0x5bc16281a10ec6)) (q (w 0x73404687eb0b7e 0x99c134824504ae 0x9455887d104b6 0xb8444a867f0586) (w 0x20c03f807501c6 0x1f843bb8b6900da 0x6434f87c30fba 0x1e643e787870e22))) (q (q (w 0x102046c2b91622 0xea443b87630e66 0x1e1c3e7850509de 0x129c321838f0e22) (w 0x176c3f5883702de 0x33619d85d10bb2 0x63c0b7856f0589 0x176c2cb85c1159a)) (q (w 0x334122808d0c06 0xb841ef80e3079a 0x20c03f82c3004a 0x1f843bb8b6900da) (w 0x6434f87c30fba 0x1e643e787870e22 0x46c2b91622 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6044886001461046055642087851098151),(2,31738066279019207557824551),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,702641815480746012),(12,133051175551031),(14,1753174),(18,1425454),(19,126455515504777),(27,10551785325185745502233),(28,914332989407846546),(32,123314123386405014953541657),(35,2535548817783202240660741470543901),(36,118211594469399),(38,827043685943567028159850840137),(54,11419241669880461288971848434728664770733517512718),(57,515044717463179285298995609736),(61,16309346334),(62,122406174417886809864421391),(64,950361788171845811),(70,133048557985847),(71,1094478076094898349),(83,309514329630138465305336471574),(86,282270278373146871828672757766),(88,127242468005662085500534803),(89,39216688545572550453213186462837874828),(90,981896331680506002),(100,1094495670428459155),(103,64383048328715367900954771),(104,8117409665079062012051),(105,842273746773524627),(109,121508719665298),(115,117659959230487),(131,968376736504135827),(134,842269899086766219),(135,8412701700842472407194),(137,1094498968963309715),(139,96216999354417),(142,55616380669045303061651592),(149,279798327561780294207553060881),(152,4612095886679368613917),(153,117570471193471488694116358),(173,133605495619799),(174,29319661219454985995280398),(180,70427603630808318149271692),(181,1094478076094898330),(188,10470228001),(189,10552519480652201951279),(197,85767141990461),(199,11806479192865622130720),(200,85769423691809),(202,9664315425),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(216,14905419600110310195234),(217,95117554827398),(218,99515601338502),(225,15838961803),(227,37480722217142522764345388),(229,792729753027223687),(238,96218878451851),(239,1035937327380496551),(240,1035927981128999046),(244,9003105606939157643476),(250,599232500181689616621871988886),(252,62871485144761566481203340),(257,15168037003),(258,1342097980676988938),(259,1342104577746755594),(261,601694174053664785228046057536),(270,15369453742),(274,13578424996245335941165),(275,212523165492200682788326650029407069528578917757329434),(281,1067478468093370536),(283,954879131560116373),(289,1059696320886729280101571313679),(290,3288653839),(314,85222285762590),(315,118209782366361),(316,1094477526070509718),(317,11585073225236054728730),(319,282280554095039643588122443794),(320,37782510941182860168790047),(325,73450656103665879947215002),(330,837769598330101906),(331,1089971177462849682),(332,1089973376486105234),(336,100059920646177),(337,114859759342597481028821024),(338,63140865383266934065693321275441217602),(346,66496823744058005491163275),(350,23878388113937700028153887),(352,100953275899579284265820174),(353,34155069282441135797829663),(359,828762947891413043),(362,73450729886136926427529384),(371,247605237042488134778759692312),(387,963853889651286094),(399,133606166683849),(409,1094502817254269082),(410,11806479192865622130736),(419,12470512451469747757074),(420,14794739153262386675778),(429,8412701696994047139994),(430,12027736550504451858438),(433,1089954680358510679),(440,86441553765684210439544854),(444,990912328639144093),(445,123616834470152191827386402),(450,125359158403281),(452,279803768724178316658479456278),(453,128103306305670),(454,65289669010057027776749704),(457,10551929453568162258958),(458,1486230763086635035),(459,1486237360156401674),(465,282280554205729115229634494482),(470,63140865388219903148654454255768895554),(471,1445740694684819470),(476,15168282794),(493,13577366650333038239821),(496,1089950282312065105),(503,1094495118525128843),(505,282280555275775397087943393298),(516,8966135553199758000274),(519,134706416558269),(522,20771215915288153484462596383238602758),(523,4612122915974116999197),(527,134706416476340),(532,1044962120432017583),(536,112713499254954),(540,1026942225639629000),(542,14564253847),(556,118211795427475),(560,7859141725703172726934),(561,125358889861273),(564,289712427268365146958739079202),(589,1032515439619671655611281924127),(590,12987016787981636993041),(597,16242229475),(608,111527207249060129654824974),(613,1288112508703596570),(616,1040455773166362759),(618,2069018727022511956627962493747206),(619,1094493471136735379),(620,1621353597059530792),(624,128108541313191),(625,126458535567499),(634,33853944681719847509622818),(635,828762948562706567),(636,819738702581866553),(637,15906472108),(638,65288746528717261354746001),(639,14020088509750865256508),(640,127008761045161),(649,96768768655499),(656,1675403390463148084),(659,1103498469489172659),(666,1751962934055714870),(670,8929061902373466005673),(671,129754184671371),(672,15839084619),(678,1032515441575152628765896966170),(680,12802549347244810297376),(683,14351864145614343323654),(684,986399380478328986),(685,14499438098204019736582),(686,133605831139541),(687,14315123789751604543522),(688,14942159955973048975366),(689,15089733908562725388294),(690,15089887040847405711394),(691,3023169),(692,3514655),(693,3547451),(694,127008761110697),(696,3481873),(697,3547409),(698,14499591230488700059682),(699,1094495119531794579),(700,10588940058399664103456),(701,3186967),(702,118477903405421912725274630),(704,3449113),(705,1094493471136465043),(707,3416349),(708,11585118260681968443421),(709,3547421),(710,3023135),(714,851282596369686674),(715,3547423),(716,14647165183078376472610),(717,14794739135668052885538),(718,14499591248083033849922),(719,1801502529956790326),(720,1765473732937826358),(721,56826413437437686706446470),(724,3186987),(725,3219755),(728,19647258394225192691089440),(729,86742825904327642453377050),(730,3481903),(732,3547439),(733,15503081502),(734,6973711533059362496566),(736,3547447),(737,9799024774),(738,3383611),(739,3416379),(741,710651029405472784137509625887),(742,3350845),(743,80273610948675),(746,1292559484488859662),(749,3547457),(750,3187015),(751,126454306627612),(752,1837531326975754294),(753,14647165200672710262850),(754,3219787),(755,1094501717406695558),(756,15052993570294320398402),(757,80273610948638),(758,454634191891773956306766173656031850725442),(760,1035908187906162790),(761,3187019),(762,1089951383434608754),(765,133604757135541),(767,3481935),(768,3514703),(770,827042477460455760500823244872),(773,247614909629780805311978291224),(775,2842945),(776,2842911),(778,3514715),(780,80273610948720),(783,13557440685),(785,29319845686895725909377038),(791,31738066224962816010682402),(792,1558361475721682970),(793,11806618804453869215776),(795,128105386918038),(797,133605830877365),(798,990912328974688403),(799,1026919683100868776),(800,1094502268303753416),(803,8412683683695116361863),(804,34155991763778153507848224),(805,1035943925054292115),(806,71633024136651145304473632),(807,101167351906343),(808,133605831188693),(809,133605831123122),(810,24181431311140196295327758),(811,23879015370781403396653070),(812,123617277192009961460531234),(814,10551929453568162258970),(815,13577366650333038387277),(816,119853277724753),(817,126458468417626),(818,29319698112943135964528654),(821,309519165813032273038830600224),(825,86446239315251122252668960),(826,555396320173131399113672140928788847935498),(835,684627416971264024),(836,1089990971155439762),(842,1040432681274704047),(851,115459191160925),(852,57491443542417847953778846112267059206),(867,34155991763780352463994912),(868,1179681),(877,1277985),(883,73450582442805770187129014),(884,10551893412126692425745),(886,819735405792378934),(888,837749804301860922),(890,80273610948672),(894,80273610948686),(895,3732416480631746550397719739105311),(896,14315123807345938333762),(898,981864992377716826),(899,80273610948704),(901,103916131229862),(903,116009685147786),(905,6936818045462168944774),(907,98967590600828),(909,4612122915974116933661),(912,532377691032703401500782886926),(913,86441553765684210439553055),(914,102816284008602),(915,309514329630138468605683433504),(916,133606166577322),(917,14020088505352482938909),(918,96768768458891),(919,96768768483467),(921,123615100291544634567647238),(926,279803768576604364068803043350),(938,846779546028187787),(942,837768498281513018),(974,126458468679770),(975,12322825909438941618190),(976,127558852329543),(978,16242229462),(984,65289927079803932852248712),(1002,133606032556210),(1003,15435980912),(1004,133055269535772),(1009,1639378441399271468),(1010,9664077871),(1011,12322934001327489499206),(1012,11142049619144025038865),(1013,3383583),(1014,2629919),(1015,1445673074652561430),(1016,129757540466892),(1017,1292568831210160160),(1018,10551947470165694996502),(1019,1292568830941724704),(1020,837722313356206107),(1021,133606233923782),(1022,1026940026482163865),(1023,3383599),(1024,12986944725439260139551),(1025,842272098311438490),(1026,1288114715712815135),(1027,79171347423262),(1028,1059731987518848873676346228762),(1029,134702725243055),(1030,1094475876802961555),(1031,102816082608270),(1032,1094477526137757846),(1033,71635164107590728847581198),(1034,11806425149669892284448),(1035,14206428078128464511811598),(1036,702587382473654287),(1037,972895730502393991),(1038,10551947470165694996494),(1039,86441775180659589822799886),(1040,100059182391311),(1041,1044962121572802695),(1042,1094477525801844870),(1043,14508844018487257410519054),(1044,819750793317179407),(1046,1044962122311065775),(1047,19647258394216945615552526),(1048,37782916796570231252451357),(1049,12550758446),(1050,3121439),(1051,3514721),(1052,2892097),(1053,1445708812874547232),(1054,2744623),(1055,1292586425543950368),(1056,3121473),(1057,11806479192865622065184),(1058,3383643),(1059,2892123),(1060,8523310101641565421703),(1061,2580767),(1062,707150362641645626),(1063,96768164479022),(1064,80273610948732),(1065,842269348726972551),(1066,1094495120471548102),(1068,19647258394225192422604814),(1069,11476754478),(1070,14362787904),(1071,100062068351030),(1072,98967590600816),(1073,14362787964),(1074,1040432131183337622),(1075,3416445),(1076,16309330098),(1077,846779546229497995),(1078,103366643826827),(1079,8375790184001080483991),(1080,986407080079843475),(1081,824241204979908742),(1082,842273747444818089),(1083,129755929600175),(1084,16242098240),(1085,133606502359210),(1086,3383631),(1087,279803768576604378913216659487),(1088,986403780672577675),(1089,3416411),(1090,133606166642866),(1091,2744607),(1092,1040432130981970062),(1093,85766269542459),(1095,122407096840658888262115334),(1096,19647110820264355939139598),(1097,15369650290),(1098,279798327561762279809043578897),(1099,14508844000472858901004302),(1100,544750745893543643508466991252),(1101,842274297670213779),(1102,3481969),(1103,1914091971019407408),(1104,34155069322960886986653713),(1105,14631010397),(1106,13557538989),(1107,65288783476248604570755208),(1108,6494024117452704669832),(1109,11806208973589042167833),(1110,102816753819802),(1111,1094477526070542490),(1112,16616688737389691836617105506075492358),(1113,463043377573595008880301309966),(1114,15167873163),(1115,1711498158918238268),(1116,15167774859),(1117,1508768004556062768),(1118,96218408665131),(1119,103915594293390),(1120,95667175825457),(1121,1099011913835569335),(1122,1094495120404332698),(1123,702630265642000443),(1124,118211594215559),(1125,8966144560948835467414),(1126,99517681959056),(1127,122105197422654854925770786),(1128,1035929630799093894),(1129,73450729886136376067539078),(1130,8486326530506415587462),(1131,8929070911221921120426),(1132,8043618171433854951451),(1133,29319845722916825407553568),(1134,102816485294234),(1135,1094495120471548054),(1136,819754099772031030),(1137,1094498968963555482),(1138,91280762078642418556985386),(1139,120410617782426),(1140,10551929440923711389721),(1141,1094498968359362743),(1142,124807925784691),(1143,134702725243050),(1144,133606166700245),(1145,134156727935186),(1146,1292566082363932698),(1147,11806479192865420607517),(1149,12986944727638752886807),(1150,1292586425275514912),(1151,29319698112917294823981070),(1152,10551803340134145040406),(1153,68916704768357243251392650),(1154,12987016787981637378080),(1155,12765709902292852490266),(1156,29319845736440270149648410),(1157,1099011914909311159),(1158,1040428282691068039),(1159,9664471121),(1160,1589814654229102662),(1161,29319698112943136233275424),(1162,29319698112917294823981078),(1163,13577312604388730871887),(1164,124257364689050),(1165,103366643802266),(1166,61057026490673648194666635),(1167,1094477526070411403),(1168,15200554014284406333471),(1169,1035925232752582790),(1170,127006881996969),(1171,120960977551507),(1172,133605831123154),(1173,1040449725516537879),(1174,29319845736440270149992480),(1175,968374537145409671),(1176,1017933376177651850),(1177,1035946675981140168),(1178,1589788262728417302),(1179,1878069771875614780),(1180,116010826260627),(1181,118761685926023),(1182,1017933375103950986),(1183,8929066404873044705419),(1184,601707171482019217629267410998),(1185,27808651527870649867649046),(1186,1562802403186180128),(1187,111225344855148633803726895),(1188,8486331036855090659496),(1189,7969961829223347151000),(1190,133605830910133),(1191,1292568831210225696),(1192,1040428282691272873),(1193,15168413898),(1194,846779546028318867),(1196,792729753094414482),(1197,259998239548057189669654773800),(1198,1103503417291497651),(1199,10551947455322220896270),(1200,968382783818088598),(1201,1049464071731642537),(1202,96720965439677298989531168),(1203,34155991687204313848217632),(1204,12765709898993713274909),(1205,544757697290793403921059741836),(1206,118211594018951),(1207,972895730300936330),(1208,69823878784448976383066262),(1209,11806353092076122865689),(1210,8929206035155875692742),(1211,127008761372873),(1212,1040455773166428295),(1213,133606502359242),(1214,972895730301067417),(1215,103915862720668),(1216,103915862761628),(1217,62871706699349633019265160),(1218,1040449725516931207),(1219,1089990971020664967),(1220,37783211944481459865616416),(1221,37783211944482009621430304),(1222,1022419930287661190),(1223,98416425255046),(1224,120960977428619),(1225,8966135548799832473746),(1226,1035946125889290374),(1227,127008761258150),(1229,1040450275608019079),(1230,8929066404872709161106),(1231,29319845686869884500394006),(1232,1094495120403964043),(1233,788225053955334286),(1234,103366643654795),(1235,101167351947411),(1236,777500098112323837167787278395),(1237,73146875099735434166681735),(1238,1094477526137757862),(1239,8486488680434569994374),(1240,1026942225773822109),(1241,247603725590029681966163705866),(1242,55497297287835200326191574136708972610),(1243,12482723873),(1244,8560329705972183711912),(1245,8929061901822569136274),(1246,127008023060630),(1247,1026941125792456904),(1248,125358889951436),(1249,1040450275608289415),(1250,1094498968963571890),(1251,73450582456316567458594962),(1252,102265051635847),(1253,1040432681274695830),(1254,788210208669253766),(1255,15906611372),(1256,1040450824424702118),(1257,4295352335),(1258,127008760782983),(1259,1040450275608436886),(1260,8929210537655118815371),(1261,1099011909875818634),(1262,15436791920),(1263,9664061455),(1264,15436529728),(1265,15436529742),(1266,15436529760),(1267,13577452218725958418480),(1268,15436529776),(1269,73148498570861897797746822),(1270,15436791838),(1271,842269349196734606),(1272,15436791990),(1273,1914091971288039472),(1274,102265051004955),(1275,102265051283483),(1276,12987070831177165439005),(1277,86444911401897537581735968),(1278,119861130215514),(1279,15436529694),(1280,15436529788),(1281,12322934001327489499150),(1282,62127641862191),(1283,1089970077414260850),(1284,101167351849095),(1285,792729752087707787),(1286,96768768712870),(1287,85221816000646),(1288,1094478076094898315),(1289,846779546095444141),(1290,98967590600768),(1291,85768417288256),(1292,824256600088977543),(1293,1040455773099180166),(1294,133606166544550),(1295,133606233923750),(1296,102816753819818),(1297,101716571013289),(1298,995415378779332754),(1299,96218878623886),(1300,842269349196808334),(1301,91282459710525253729247246),(1302,119857237205085),(1303,8966153565944704819334),(1304,10551893420373096783894),(1305,73450324183863695800156299),(1306,102816753819823),(1307,103366643802259),(1308,7969961829223346929810),(1309,1040455770549117063),(1310,842259452384034894),(1311,79172421288017),(1312,86441406191725022686732313),(1313,13557383309),(1315,120960977182859),(1316,564555066033151200969620537478),(1317,824254950418817166),(1318,12987016787981905813536),(1319,65289410570967669760229521),(1320,15502860318),(1321,599232500292505206097327055048),(1322,119853277749278),(1323,133606166700233),(1324,1026919682631098536),(1325,981870491076845706),(1326,792729752825946256),(1327,103366643605651),(1328,15827815375333176762400),(1329,124806650757288),(1330,8412557571359201657000),(1331,1026919682631073959),(1332,8412526040113757872262),(1333,819684821075894287),(1334,8338910209402127900828),(1335,111063225196653),(1336,103366643810479),(1337,1099011914909573335),(1338,1094495120471548039),(1339,1012654900665982928595003260938),(1340,990912328102273181),(1341,120410617634955),(1342,1089997566211604634),(1343,68915671624569631903293594),(1344,1040455772226789511),(1345,1094478076094898346),(1346,842270998262898835),(1347,15168135343),(1348,1094477526137757831),(1349,68915671629080378624761991),(1350,3579078221848289452046),(1351,842270998598623371),(1352,824254950485975175),(1353,846779546565165203),(1354,1017916331868340363),(1355,968375087236792467),(1356,1040432681274720431),(1357,69823878640316744065187990),(1358,8080516174183870578843),(1359,8375664084311025746090),(1360,124806986391724),(1361,1094495120404078731),(1362,129757070311563),(1363,828762946549137542),(1364,98967590600782),(1365,828762948898177171),(1366,981870484633411611),(1367,86446239585456102966550542),(1369,601707776203323071161389383848),(1370,98967590600800),(1371,86445058993852977741291542),(1372,1035926881885814886),(1373,24181431311148993462222862),(1374,12322780866295170981919),(1375,121509793718447),(1376,1094495118525128851),(1377,1094498966815842487),(1378,6442835983),(1379,279805884528888647386187292704),(1380,8966104026351287001223),(1381,11806425149670160719904),(1382,11806208974138932191257),(1383,85769423691837),(1384,1099011912090706067),(1385,460568704576237018929451892768),(1386,197919140020263),(1387,101716973510795),(1388,23878056036510077672480790),(1390,8486497689285307326664),(1391,118761685672083),(1392,19647258425742143007178777),(1393,981870488190181403),(1394,279803768724178326555694850080),(1395,64986515114354248252702858),(1396,1585388571379499040),(1397,6491118844266153468700924303376398),(1398,126456320933946),(1399,66498483964537087903039633),(1400,1044962121572728967),(1401,166029410197518),(1402,1094498968963342483),(1403,91284893901607603404111910),(1404,123315045737123898500644930),(1405,1094492919233421465),(1406,124259512213643),(1407,11843318655411913613344),(1408,810742502202245148),(1409,15435563063),(1410,4685689757393953241241532473016346),(1411,1040432681274515591),(1412,842258351462817825),(1413,6863017558368784269427),(1414,1026919682966642856),(1416,16241836062),(1417,15436529779),(1418,10551803340134145040398),(1419,601707776203323071159241900200),(1420,130307296043178),(1421,73450656238788712510881960),(1422,56524034381555443589898378),(1423,102258474082319),(1424,10551974491763392094230),(1425,83570400698401),(1426,96768432914478),(1427,83569393803297),(1428,126456052252696),(1429,65893246395073013950406794),(1430,85772108308513),(1431,133606166577325),(1432,53332555817038),(1433,85768417288270),(1434,85769423954013),(1435,15436791932),(1436,8965959893569615552647),(1437,986403780672282771),(1438,8486340029207381065789),(1439,1022435325195247754),(1440,16242229360),(1441,16242229326),(1442,124258371461259),(1443,86446239585456102966550550),(1444,14362239006),(1445,963853890657984601),(1446,702640713217220636),(1447,126458199769116),(1448,7895909108658951888924),(1449,842273747645841542),(1450,133056746537130),(1451,702614320642777113),(1452,1089933784066957327),(1453,1414224295265525786),(1454,1094495670428688586),(1455,968376736571383955),(1456,6936818042713121415302),(1457,64684468167423723425685638),(1458,68915671633582329186009230),(1459,1094492919300546707),(1460,10201341985),(1461,69521167570066619963170950),(1462,8929174493463661822102),(1463,62128917192768),(1464,6936818045460960985222),(1465,133605830647955),(1466,842258351797813276),(1467,1035883992542601231),(1468,61575805526031),(1469,788223403681267761),(1470,66497856869826268782346380),(1471,639009),(1472,126450683093025),(1473,657601420891791393),(1474,10551893412126692392977),(1475,61146779970955291979548794257175543842),(1476,97022716900882642953830431),(1477,73450656243292862095245459),(1478,684590028676145183),(1479,11585393033590585540658),(1480,120960977617035),(1481,118761685377159),(1482,12765561280206010277919),(1483,648586521364127759),(1485,14020088509750529499165),(1489,14630469665),(1490,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2554808,get4 s2554808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2554808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8c12280ad0589 0x2b340c7833b02de 0x38c2ed85970b82 0x12442f640ad85c2) (w 0x129c526845108a6 0x23405686030c4e 0xf7c036807f0106 0x1f743f0877716d2)) (q (w 0x1e1c3e78b110f86 0x14cc29882b90e22 0x6600c869f0f32 0x96c036c6950049) (w 0x1b2056c2db011b 0xcda036c25b04ca 0x2b619c8acb015a 0x8ac0f1829f05cd))) (q (q (w 0x140c12583390676 0x1fac44e85b50ba2 0x2832066c2630b26 0x9bc34a412984da) (w 0x75c0948a0705de 0xf4a094c0190e96 0x7142d841a18f42 0xaae0fb8874848b)) (q (w 0x5ca162c83d07a5 0x1fac43e82dd8582 0xbce042879885cf 0x1dda1d4c285152d) (w 0x7b44ad43ab84c6 0x141c04984a50762 0x22742b8861b0a0a 0x61c0b985930fd6)))) (q (q (q (w 0x19fc0368b5907d2 0x1f743e187870f9e 0x1e9400c874b05e2 0x3dc10c898e80db) (w 0x75c44489cb05a2 0x1d2c3cc8085004a 0x1dda0c3c7a50032 0x2320f6c7c30312)) (q (w 0x1f82046c3391596 0x29941e6c7631086 0xb4412d826d04de 0x1ddc17881d70d2a) (w 0x13ce3e880190e96 0x1414f83e5170d 0x225c066881503ca 0x23427987310756))) (q (q (w 0x164c3f5889d0ba2 0x1f7438887cf02e6 0x1f0c3bb81ed05e2 0x61a046c0190e96) (w 0x1b8c036808d00ea 0x112c227844d0a5e 0x10b43d284330f86 0x643a5836305e2)) (q (w 0x12941d8850480db 0x2361f2861b0c72 0x5c401080a901e1 0x1ffc17981730496) (w 0x15ec1a4808d0fd6 0x41422a86090c1a 0x62403687870f9e 0x1f0c37180190eee))))) (q (q (q (q (w 0x61e17986e2819b 0x17a417286590fc1 0x174404688151596 0x1ddc38887870f9e) (w 0xf9444f408d8f86 0x18a438085d715aa 0x42402785570676 0x5c412480df01c2)) (q (w 0x1ffc0c381730496 0x33434f808d0fd6 0x62438887870f9e 0x2363e186e30eee) (w 0xf4a066c3df0f31 0x121c2524187810a 0x2343ee41e587b2 0x110c156841e811b))) (q (q (w 0x281a0f6c54b05a6 0x3f42fa42ad841a 0x24c08584a685cb 0x9ac44a85710c36) (w 0xf843cc85930fd6 0x1d404381730cfe 0x245a049c7770f86 0x24c396410b897a)) (q (w 0x2da407f80fd0bea 0x1b8c07d869f0f86 0x643a586950f4a 0xfaa179c7dd01ba) (w 0x12ac1014349876a 0xec600c874b0d2a 0x7d222ac8871405 0x68c5af82d3050a)))) (q (q (q (w 0xbcc16b81d50762 0x643a586950f4a 0xb9607f82e483eb 0x1d8c1ef866b0fc1) (w 0x8bc2698a650fba 0xcc5488429124a 0x1e940eb82d1131e 0x643a587d105ca)) (q (w 0x1b8c0c481f504b6 0x8be3cc87c30eee 0x5cc1f087eb1241 0x8644448075010e) (w 0x1d2c3d487a500da 0x1ddc37181890032 0x86444442f38f86 0x1b8c0c487dd0126))) (q (q (w 0x3ec34f87c30eee 0x1d2c06e822f05e6 0x80c11740938032 0x17d2049c0930956) (w 0xb5c0ea83a90406 0x24c4e587a50956 0x7b2117c0190e96 0x141c25384d30892)) (q (w 0x175c2ec889d106e 0x1f8419386c285e7 0xb4c00882990eaa 0xfa41798339046a) (w 0x8bc503826d0cfe 0x1e943ee82d70392 0x643a580931396 0x1b8c0c481f504b6)))))) (q (q (q (q (q (w 0xf321d8c7770f86 0xbcc1d881a316be 0x281c136867f07d2 0x7543d287dd045e) (w 0x24c16b89cb0392 0x7d412d86e30312 0x643a587770f86 0x24c17581288127)) (q (w 0x4a63d280190e96 0x224433f826b0fb9 0x289c37180750252 0xb6c16c80dd05ca) (w 0x64c17782eb140e 0x1d2c04982f10d3e 0x7d63bb87c30032 0x7d2117c0df0ac5))) (q (q (w 0x75404982eb0532 0x7d600c874b0bea 0x1d2c17782eb0559 0x1e62156c0930032) (w 0xbce24482e5949a 0xd8c24e81290cfd 0xbc434f81930f52 0x1f0c00c874b0126)) (q (w 0x2a92094c7dd0eee 0x9ac1f4850509de 0x21c40fa81dd0cfe 0x20dc17987b70252) (w 0x63c2eb85d9113a 0xbac50382db0ec6 0xbc434f819305de 0x1ddc3e180190e96)))) (q (q (q (w 0x1f843ee80930a8e 0x51453f4129855a 0x1b0c24982e483eb 0x20dc17987b703ea) (w 0xab409489650bb2 0x1a7c0c987dd0fc2 0x24c16d82ef05e2 0x1d2c3bb87c30fa2)) (q (w 0x7dc29e40938032 0xab60c486e28253 0x1f0a172c5d502e5 0x1e62179c777055a) (w 0xbcc371806d0e7a 0x1f0c049873101ba 0x2321b1c7a90fba 0x1cc43e1845308a2))) (q (q (w 0x1cf43ee408d8126 0x37404987310f32 0xbce17987c30dc6 0xbcc04683ab0fb9) (w 0x1d2c1b180fb0d3e 0xbce04987310032 0x13c01081e31161 0x5c412582490152)) (q (w 0xa7c2cb85b902e6 0x84027856286c7 0x5c412582490152 0x2143f587ff1462) (w 0xce41b186028043 0xd5c2e881870676 0x1e1c3e7844505ce 0x112417987770e22))))) (q (q (q (q (w 0x1cc4042806d0f52 0x2652036c6e30126 0x1f8a173c00d0c96 0xbe457b43b19086) (w 0x193c04987310756 0x16a431a83b10ec6 0x2e1c2af8565068a 0xb6c14f81eb0456)) (q (w 0x227419d83390a0a 0x189c31085db0b72 0x1c443e78649094e 0x1ddc3e180190e96) (w 0x1cc43ee83ab05e6 0x7ac31743458126 0x1f0c066834483d7 0x1b2066c4bb0fba))) (q (q (w 0x1f741d587c307be 0x1e6406680930e62 0xcec1b1833880db 0x16e457540cd8bb6) (w 0x138431b43458bb6 0xbc422281ed0702 0x189c253436388be 0x1b8c0468085019a)) (q (w 0x1ddc38887870f9e 0x1e641ef87310756 0xd8c34f87dd0f86 0x24c179806d0f4a) (w 0x1ddc15680190e96 0xe14051406d8f86 0xefc275408d823e 0xab60088a0a8127)))) (q (q (q (w 0x1992179c0850cad 0xc9c565436387be 0xec623989528757 0x1fa21e6c26311b5) (w 0x1224235426584ca 0x11ce1468a8487c3 0x1bd224ec4ab1279 0xa340d144f381fe)) (q (w 0x15be16b82d303aa 0xb4a2b8c2ef05a5 0x8ec051457b85d2 0x184423845a5846a) (w 0x4c0078a488b53 0x170640780248b7f 0x1dba203ca53080d 0x20722eacb690302))) (q (q (w 0x1d5a2d4c13b0b52 0x2b822f6cb47156e 0x98c4b345f58302 0x183613585048c13) (w 0x268a312c48d0a99 0x6044744629841a 0x192e21a816e8c6b 0x582327c4890945)) (q (w 0x49c14546578196 0xce415f831502de 0x19fe2ed85970676 0x253234fc23d10f5) (w 0x8e443d46e38952 0x7ec03a81a08df3 0x6860e6895104b2 0xa5a0e6c4891499))))))) (q (q (q (q (q (q (w 0xfa425240c38186 0x112c22685e887d3 0x11e401c847c8e23 0x218415782d28073) (w 0x1cb60e487cd14ca 0x1fac0b88075117d 0xb4c16d88f70ba2 0x49c18186e102fa)) (q (w 0xcb436087750fbe 0x22bc5aa47318e5a 0x1cb411e82310e62 0x754389472d83ae) (w 0x50453647318e5a 0x1cc405f86190292 0x2a0c0eb84ab03aa 0x50430c474b8e5a))) (q (q (w 0x8243a54755827a 0x1d2e39682090616 0x21ac30c82171525 0x7243e6874b14ca) (w 0x1cb60ea87310e5a 0x272c398c4ab1529 0x21823a5c72d04f2 0xabc1288a23046a)) (q (w 0x1d2c10a872d0ec7 0x96402c87128e97 0x1cb410a874b0016 0xc3a2b7c56f0e97) (w 0x17443f586e9024e 0x9443b1825b0676 0x1b840c2879705b6 0x1cb45b280890cfa)))) (q (q (q (w 0x18643e6856f0506 0x85c3ba874b051a 0x21822b7c72d05b2 0x2182174c2e905da) (w 0x21c13842ab8556 0x854176c51304b2 0xac0838b628e5b 0x16418441078ade)) (q (w 0xac08381b5042a 0xabc2b782c90596 0x15bc16582ab101e 0x1d8c185410785d2) (w 0xb2c16481070412 0xce2083c2d10ade 0x96c3ba817d0fde 0x49c370831512b2))) (q (q (w 0x41c0ea87550d82 0x15bc23980dd0626 0x1b840c2882e820f 0x21c12d867d0eea) (w 0x9641288b1d00ea 0x37418a8107059a 0x16458e41078ade 0xc2c18782cd04b2)) (q (w 0x41e10b856f020e 0xaae07e80ff0c31 0xba63da813b0ec1 0x1622123c263048d) (w 0x14a403643099096 0x19f61cc835a8adf 0x2b2a2b3c567128d 0xed44c1474b8ba2))))) (q (q (q (q (w 0x159e2b38aca8ec7 0x2aea3bbc197149d 0x7bc40747878402 0x12723ccc21704aa) (w 0x85c137808712a2 0x4f40af449d8f32 0x96c131884e8f43 0x9ac3f986e88f53)) (q (w 0x4ae0c2812a8f6f 0x1cc23e1c56f0f7d 0x13ea398c2cd051e 0x152c275852706a2) (w 0x1cc449284dd087a 0x17410a82c9036e 0x144c11a872c8e63 0xac39882cd0e26))) (q (q (w 0x60c34d402b80b2 0x1b6234dc6df0f7e 0x17565b486990baa 0x1c4e19c884109fd) (w 0x74396c52b00d9 0x1cc65a980ff051e 0x24a3e7c52b0ed5 0x118c0814093876a)) (q (w 0x50453f44639382 0x1f765a587c08fa3 0x1b4c3b4818b105d 0x1dd456783388fc3) (w 0x1e6c1d587688fc7 0x1de23f4c7970d66 0x1e5a3f7c7df04c6 0x2b1c36747f3940a)))) (q (q (q (w 0x20ae37086d30db2 0x1cf43f5874b0edd 0x2954415474b9462 0xe245a1482b8db2) (w 0x17445658772907b 0x210651887eb0ade 0x1e343c784891079 0x20ac5a088410f36)) (q (w 0x219c2a9817a907b 0xf5430185fd0b2e 0x16943f289df0fc2 0x22940218199071e) (w 0x133c1ab836701f6 0x228c4bf81b714fa 0xc5416680dd051e 0x28c4367417b8606))) (q (q (w 0xc0e2ed85970672 0x2af21b3ca550db1 0x1c4a1eaca31110e 0x1b9436b85a584c6) (w 0x210637086d90d9e 0x1e3c3b485a50f19 0xf522d2c7970f36 0x7422083570a82)) (q (w 0x13ec42085a50e5a 0x37418a817b065a 0x14dc29c851f0016 0xd445c8834d07d6) (w 0x1cc4141841f0a4e 0x1f8a0bdc28f12ba 0x61c3f2890f147e 0x11040cc835703f2)))))) (q (q (q (q (q (w 0x17fc2e8801d01f6 0x5bc2c987eb0e5a 0xc9c42041f981ba 0x14de36786a30dca) (w 0x7e43b4818b0b49 0x16402981410a6e 0x5ec18741f9824e 0xfac4ae8b9103f2)) (q (w 0x107c293834d06a2 0x1cc428f85390506 0x5ee398821b051e 0x1b6c36481410569) (w 0xac12c41f982ee 0xae39882cd042a 0x12d441e84dd14fd 0x107e187831509a6))) (q (q (w 0x152c21e84cf14f9 0x37423f841f0a6f 0x1d2c5a04541804a 0x1b641e686ce8b4b) (w 0x16945a143cd8dc2 0x112421e84cf079a 0xc5406e841f0a96 0x258c53f43cd861e)) (q (w 0x125421d854b096a 0xf3424b888113b2 0x17401285410906 0x22944bf43cd80b2) (w 0xb24147817b079a 0xac02e8025059a 0xf363988059061e 0x35c08c85270a95)))) (q (q (q (w 0x115c2a541198592 0x46408180d90856 0x2c1648283051a 0x137453e40d98e62) (w 0x7e406c84b514fe 0x1b6c3988059051e 0x2b7408140d9879a 0x13740ff835b024a)) (q (w 0x12d42a18a7f09be 0x103c29b830f01b6 0xf340bb86db01b2 0xa3c02e8059061e) (w 0x2c16682c9051a 0x12ac45a40d98e62 0x10f426784ab1232 0x5ec21581f881b7))) (q (q (w 0x94398895d0a4e 0x7ec04c41038056 0x50453f806903fe 0x12d40bb86db0d92) (w 0x107c26e84e28233 0x46425a802514fe 0x243c51f87c0824b 0xc0c30183d102f7)) (q (w 0x7e63f289df0fc2 0x6620ffc3870691 0x7fc04f809d0236 0x8ec032838f03f2) (w 0xc54092898112fe 0x9406e828f061e 0x1cc406c81190056 0xf5c28387e28237))))) (q (q (q (q (w 0x49604c809b04b6 0x1f943f18a4d13cd 0x3ec1c58199024a 0x174430d801d0fd2) (w 0x164c3f5872d113a 0x504451882b02de 0x46c093814900a6 0x37414784d30232)) (q (w 0xac01287310016 0x36c2a5402b81b2 0xb34164828f0056 0x1b22015c1030e62) (w 0xaa029c1770132 0x228a015c7310436 0x246206cc1490282 0x13a206dc21b116a))) (q (q (w 0x192c4b44103842e 0x46642287eb025e 0x1ee39685d100f6 0x2a0c147805f1655) (w 0x210c18a86ad02d6 0x18cc1318acb05b6 0x233c122411b8d82 0xc54385829b0402)) (q (w 0x5ac40188af00fa 0x5cc0938135051e 0x17443f588e90bda 0x1aec35180e50236) (w 0x1a0c35786a50d62 0x1cb429981790d56 0x1ec36f407d88ca 0x1ee29785d10232)))) (q (q (q (w 0x166c38680ad0dd5 0x106425885210c8a 0x2e6c1518555045a 0x161432d815902ae) (w 0x14cc528812f0232 0xce40f3848d0a56 0x11a2072c8f7064e 0xa8c2aa822d0832)) (q (w 0x196c0ac81571736 0x1f1c09781190b0a 0x79c07287090dbe 0x14ac19388f70672) (w 0x1d3a072c48d0a5e 0x8041c7890b0262 0x147c43d897b0952 0x12342aa855309de))) (q (q (w 0x4be2548b72824b 0x1d3c0b58a11029a 0x196c09283150642 0x1cdc36787730232) (w 0x14cc0a9807b01ca 0x1ee232852f0e5a 0xff420e80b502cd 0x12a447981e90842)) (q (w 0xfb44e985a8816b 0x11c2072c38f0d9e 0x15a430a816f086a 0x147413983010b92) (w 0x943a7813b01ca 0x1b3c100820d0422 0x10b458b8b2f071e 0x12a431d856d0ee2)))))))) (q (q (q (q (q (q (q (w 0x1dcc23285330e6e 0x92072c72d0a5e 0x20b43b4835705e6 0x4ec1aa84db0ff6) (w 0x23c05a874f0a46 0x13a41dc823f047a 0x2c5c597838f01ca 0x10b4254856d0c76)) (q (w 0x14cc39b84650e5a 0x14bc3b986cf0ee2 0x23a05ac07b0d5e 0x46639680e5865a) (w 0x4964328a8f14b5 0x174416987eb0995 0x9403e811b05e2 0x1a8c4018127024a))) (q (q (w 0x2d403d84650232 0x1f6396828f037a 0x1cb421680e5169d 0xe5203ec07b00fa) (w 0x178c235846d0bee 0xf941f3844b085e 0x189c25284a3149a 0x14cc3a187390c2e)) (q (w 0xe2439d40e58912 0x5bc093828b004a 0x1cb43a480e50b2e 0xcb436581bf036e) (w 0x1d04244807b0d56 0x33208cc53300fa 0xa8c2af802504be 0x176c43385570516)))) (q (q (q (w 0x1874028812702da 0x23ec49689090c4e 0x3a421980ed086a 0x2d43a084890232) (w 0x87c0df81b70e5a 0x1d0c37587390d96 0x14cc03e86ab065a 0xdd40f5407d80f6)) (q (w 0x169c2d6800081d3 0xc8c0f185750b32 0x205456582e5112e 0x5cc3f585d104c6) (w 0x25342808b168003 0x27c4232872d0952 0x3b62998745085a 0x98c06680e50e81))) (q (q (w 0x1d0c37587390d96 0x3b401287490a66 0x1d43cc40e58a66 0x2382076c5331052) (w 0x27c407280ed0dc6 0x1cb4299842d0d96 0x2f42b88ab281cb 0x23ac20486530972)) (q (w 0x2632076c28f1216 0x203c3928b4f03aa 0x1cb4147842d0952 0x12a45bb86de8233) (w 0x1b02092c72d0a5e 0x16c452c82630656 0x80418a81c503a2 0x46409280248263))))) (q (q (q (q (w 0x174408d411980ea 0x5cc0eb87eb004a 0x263406e8b4f0d46 0xa3c2168a8905a6) (w 0x3b408c8aa10e5a 0x26b208dc42d0e5a 0x3b408d81259542 0x296208dc42d0e5a)) (q (w 0x1b7a0a6c1f1115a 0x37401288170262 0x7140a682d3042e 0x5ac4578201024a) (w 0x3b425981190236 0x10b403e80e5051e 0x1ec232852f0e5a 0x12a43af407b816a))) (q (q (w 0x1f6396807b0a5e 0x33431381cd0eb1 0x1bbc3668753163e 0x94131875b0ea2) (w 0x14bc3af8761105a 0x289a072c5330e6a 0x3b60eb8a1b13aa 0x10dc55e838f165d)) (q (w 0x2c7c06680010c06 0x1d4c076802504c6 0x39426e875d043e 0x1d6c03e87610c76) (w 0x1d7c36686ef0ea2 0x14cc216807b0e6a 0x605a852f0e5a 0x14bc36f82810f7d)))) (q (q (q (w 0x1f605f81a480f7 0x14bc3ce807b0fb5 0x2d6184890080f7 0x3965ca850f09fd) (w 0x171c441886705fa 0x122440e813b0b1e 0x46e26384e08233 0xb62092c02b05ad)) (q (w 0xa3c4ed8ad1029a 0x3040b588af0462 0xcc13c41539186 0xb459c4157806a) (w 0x8c41778aa8805b 0x22bc0b588ad02cf 0x17443f58635024e 0x6044078025102a))) (q (q (w 0x3fc349878b0da6 0x2a2416d827901ee 0xb63b48797005a 0x105c047832d0d65) (w 0x2aa44b7879b060e 0xbac2a382f10f1e 0x2a2416d81570016 0x2e01681cf0ed2)) (q (w 0x29a454781530365 0xa3c46882eb0a76 0xb60f887930016 0x1a7a0a9c4a91215) (w 0x23a0f1ca11041e 0xacc53482110d3e 0x2c0f8802d02a6 0x8c452f402d8f26)))))) (q (q (q (q (q (w 0x78c37e41e988e6 0xb4169800b03d2 0x2d8447741e3851e 0x2c0f18aa9056e) (w 0x744147802d05a6 0x2dec012415382a6 0x1fac2e88acb0672 0x1acc369817d02de)) (q (w 0x11cc1898127147a 0x5f606e8769051e 0x6560bb88a90329 0x1bf44068b8d0da5) (w 0x248c13185b1032a 0x80410b8025004e 0x1e5c005831502fa 0xb416981c50ed2))) (q (q (w 0x1bf2013c153051e 0x9c0a9c86d14be 0x2c147802d05a6 0xabc0b3817c804f) (w 0x9e44d68153062a 0x2c1478797004e 0x53453187d48017 0x7c414788af0462)) (q (w 0x297c0d24027855e 0x9c0b5402d9506 0x9e14782d305b2 0xb420a6c3051539) (w 0x270440d4125824a 0xbbc092415386aa 0x12dc1194167839e 0x66296801882fb)))) (q (q (q (w 0x2daa0cac01113b5 0x344d741e3801a 0xb6508802c83f3 0x26ca0ffc34b0c8d) (w 0x85c12a421f833e 0x7fe1a781fe845b 0x28ca119c1851129 0x3f4173423b8022)) (q (w 0x91622f8a74847f 0x5ca141c0850049 0xe0408d42b388aa 0xade5cb86e48237) (w 0x1afc3ed80b50dbd 0x1eac05a86d48593 0x2d6164852f0d6a 0x124c23f884d0d59))) (q (q (w 0x1d7a164c4650906 0x6ca173c52f00f6 0x1a62179c0ff01fa 0x5c2181cb2d16ae) (w 0x174a182c46d0c22 0xc1e18e88430936 0xc2618e85cb103d 0x58a191c4fb0fe1)) (q (w 0x27bc01243499132 0xdd62a8846c869f 0x1b3437287270d9d 0x23d455743818dae) (w 0x22d40a84387955a 0x100c149851c8717 0x54602c8150872b 0xf3600680110115))))) (q (q (q (q (w 0x277c012820904b1 0x2141a7420980ea 0x82603a8209069f 0xf5e0bb81650db5) (w 0xf964ef87e5104d 0x1b3c370826b0cd1 0x4721c0c38107fb 0xf7c359411d81ea)) (q (w 0x105e3fe87b0881f 0x31220ccb790dc1 0xc9c3b240c581ea 0x1e3220ec88b0d5a) (w 0x5f4276441f9662 0xec428b417d89ce 0x10865b787748763 0x10c2215c3df0ec1))) (q (q (w 0x6a428e4431841a 0x110c23e898f0172 0x2d741ff893b073e 0xbb610c82ec886b) (w 0x128c25383dd15f1 0xa8c114855e8877 0xce419b81e70aaa 0x112e1cc89c0887b)) (q (w 0x11563e48b5d086a 0x2ec0d389c114e9 0x231446588e7073e 0x146c13982fd024e) (w 0x115424185530a3e 0x219c2e387c907fe 0x19ac1bb8af888ab 0xf7c0108a4d120a)))) (q (q (q (w 0x176441b85d104c6 0x87a234c31d1596 0xbf417d804f0442 0x9fc003821e809f) (w 0x87e1b98226800f 0x1e82113ca8911a5 0xac408f427f8196 0x2ab446c42b18246)) (q (w 0xd3e03a834e85f7 0x1eda1b9c05d0791 0xf8c3064185830a 0x12561788b06891b) (w 0xcdc252821f0945 0x161c2e8861b0672 0xc6e18d858f0fd6 0x28ba258c8c502b5))) (q (q (w 0x20e405644c7801a 0x120c1f444df8946 0xffc4b643e9906e 0x143e412872489c3) (w 0x13b6273881309d9 0x14864788a5706a9 0x332238c13b08e1 0x49203bc26100ee)) (q (w 0x6243e042618a8a 0x1fb43fa45238dc2 0x344d54527831e 0xb9e173801c8a6f) (w 0x9a2a0c2630c91 0x23ac20480c1017a 0x151c26b4551851e 0x96c509455f96ce))))))) (q (q (q (q (q (q (w 0xcec18a841d004a 0x1afa2bac3370c66 0x16660ed85858ade 0x165c4e5828302e1) (w 0x293400e862713d6 0x5c0a480d90a56 0x1b0435c86b30b32 0x1b6c351802b024a)) (q (w 0x1666093828f0d86 0xc3c18a881910b1 0x5c012820f04c6 0x1af40ed89cb1536) (w 0x166401581c50d5e 0x1b6c35186c1024a 0xae1478585051a 0x944a486db0261))) (q (q (w 0xc4c0dc81bd042a 0x49435786bd1006 0x267a098c02b10da 0x2c245ba80d9081e) (w 0x1b0435c8131024e 0xac169803101ba 0x17ec39640d9824a 0x7a452f86b50662)) (q (w 0x36400b870f16be 0x49401582d30062 0x2d4426f8b4e8057 0x1ae41698a9701e6) (w 0xac357841d0d82 0x1afc22484de81b3 0xa443ec856f15be 0x107436086b901b2)))) (q (q (q (w 0x1a9c36d802b0d5e 0x2a9a06cc9a71272 0x96c01281d5055a 0x174436d83391596) (w 0xb5c13982fd0b8a 0x1abc20e86c105a6 0x49c06c802b0d5a 0x96c15680248263)) (q (w 0x1a8a0f4c3391596 0x7a42e887eb02de 0x1abc20e86c1002e 0x37409380d90056) (w 0xac4e486db0262 0x1c9c2ac86b68263 0x1ae43338b4d04d6 0x85635786c50d82))) (q (q (w 0xa3635984690049 0x17402d8215010e 0x1ae435886a50d76 0x85635786c50d82) (w 0x1a8c10a8a4300c9 0xac35681310db6 0xa4623486b280cb 0x1aec03282190519)) (q (w 0x1b1436086b10d4a 0x1ae435786db0d46 0xa42032c02b0d5a 0x1b0435886a50d76) (w 0x1b6c01586ad0d8a 0xa3635186b90d5e 0x1adc5a783ff0bf5 0x96c35f86ff0ade))))) (q (q (q (q (w 0x77412a88890026 0x18c14680251496 0x85420e86bd00ca 0x4c435786db0d46) (w 0x11fa031c02b0d5a 0x1adc2ec839f07d2 0x199c13586ff1086 0x107436286c100c6)) (q (w 0x4c436d802b0d5a 0x18e35186b90d5e 0x1f6405a84d3143d 0x37407f82730cd6) (w 0x13dc16b82d104b6 0xf7c234802503aa 0x1a8c03180170d66 0xac35680d90db6))) (q (q (w 0x1ae435886a50d76 0xae35786c50d82 0x9442484bd0d7d 0x11a403a83570cd6) (w 0xe3c3598a030fce 0x129435b848308fe 0x1ac435286bb0e4e 0x174443e86c10d72)) (q (w 0x1b1442185d9106e 0x103c17c89c90d5e 0x1052031c6c10d72 0x20c482807f06da) (w 0xe3c3598a030fce 0x1a9435d8483124e 0x1b1436086b90d62 0x29343594065814a)))) (q (q (q (w 0x174443e8065016b 0x1abc42185d9106e 0x19635c86c10d8a 0xbec183827b0d85) (w 0x18c00b80650d6e 0x1ae442185d10b8a 0xc7417c802b0d56 0x17b2031c6af0d8a)) (q (w 0x174c2c7818f057e 0x1adc29686c30936 0xbe401586ab0d72 0x19635786c5063a) (w 0x36607a845f11bd 0x364098c5330d69 0xac35585f50d06 0x19435786c5063a))) (q (q (w 0x152c199813081b3 0x239c24f8423084e 0x101406c812708fa 0x366032802b0d56) (w 0x36401580190d55 0x5c48685de81b3 0x9ac012866701b2 0x1b04031825b04c6)) (q (w 0x1a8c357802b0d56 0x1c9401240638db6 0x28b4064801881b3 0xac35586b90906) (w 0xc5456580d88193 0x4c635786c1061a 0x176c09888250031 0x1ae406484a50c4e)))))) (q (q (q (q (q (w 0x1b6c006802b0d56 0x1b02031c0630d5a 0x4c635c80c9881e 0x14e4221406380c6) (w 0x14cc00c801d0a36 0x18c05f80b90182 0x1fea00cc02b0d56 0x25bc50e40638a86)) (q (w 0x1afc00b836500c6 0x14b4298801d0d86 0x64031c6ab0a66 0xd1c30240198056) (w 0x2bc2b185ef0c0e 0x2152057c90708d6 0x2ba10ac39b1382 0x7c10a86b71146))) (q (q (w 0x21141e78a0306ae 0x1ac435286bd10fa 0x1ae41ef80450d8a 0x1a9a00fc38f0d86) (w 0x2932057ca2d07fe 0x7c30d80af0db6 0x6436086b900c2 0x14cc00e85310d66)) (q (w 0xac355852d0d86 0x96c137867e803f 0x7a44624215821a 0x85420e86ad00ca) (w 0x1af435182c3004a 0x176c00f852d0d86 0x7436d8a4d0c4e 0x6401586ab0a66)))) (q (q (q (w 0x1ae435986c10d5e 0x1234277897a8033 0x188444e80190cce 0x1b0c36086b3149a) (w 0x7c29886bf0a5a 0x1abc01586ab0db6 0x2d7451640198d72 0x1b0c00f80190906)) (q (w 0x1ae4299852d003a 0x2c9200cc02b0d56 0x28b200fc25b04c6 0x434333402b873e) (w 0x96c13580250d5a 0x1b0419d8633031e 0x6416d86af0d8a 0x176441b80b480cb))) (q (q (w 0x1ae436d8065016b 0x28d400c41e98d82 0x1acc1198666842b 0xbdc07181f70396) (w 0xb6c35786c10d56 0x15d20e5c6830032 0x8ce58086b315fe 0x1abc36086b905de)) (q (w 0x8ca12ac01905b6 0x1ae412a81cb05ea 0x6416d86af0d82 0x72e35186db042a) (w 0x72c00b88a512a9 0xcc451b423383d2 0x8540e580170466 0x2b9435941cb83d2))))) (q (q (q (q (w 0x1abc00c82db0d72 0x1b6c36081cb004a 0x1ae405a83368397 0x107400c82db0d82) (w 0x2d636d81cb0d5e 0x17443f5834f02e1 0xbbc00786b30aea 0xb6c35786bd05d6)) (q (w 0x5c36d81270032 0x11fc493814b0d46 0x2d424186b9145a 0x1ae4516892700c6) (w 0x1b0a00bc0b50906 0x3c400e827b16ba 0x158c2bf80410e22 0x200400d80ab0012))) (q (q (w 0x20dc0b8816f05fa 0x17442ec87eb0b8a 0x1a8c20e86ad00ca 0x1aec02281490262) (w 0x124435786b10d4a 0x28b423f81270d8a 0x1b6c05a84830d72 0x1a8c37486b28013)) (q (w 0x9ac19d85d10fd6 0x1b6c00480170cce 0x120c516847f024e 0x1abc36086b9016a) (w 0x2c02004c01905b6 0x8544f78b6503e2 0x199c03a8085004a 0x1af435988a10caa)))) (q (q (q (w 0x1a8c1c780190d82 0x1b0435c840f0012 0x21f41048a02802f 0x2c042ba85d10d66) (w 0x1b0435c82ef058e 0x241c782db0d5e 0x5c09388ad1006 0x18e35180190db6)) (q (w 0x2be06480af0949 0x14cc00e8adf052e 0x151c35c85d9106e 0x5c09388ad1006) (w 0x18c35580190db6 0x9418a8a70802f 0xcec319833704b6 0xb6c35786db002e))) (q (q (w 0x26a436140178032 0x53c13d847508ee 0x2400c853b024e 0x5c35686af083a) (w 0x14cc057801c80c7 0xcdc2ec88370d72 0xb6c3578017083a 0x6542c140af8032)) (q (w 0x2d403180ae816b 0x14cc296801d0d86 0x17442e285470a76 0x1abc00b841d066e) (w 0x1b6c355801905b6 0x25bc179896080c7 0x1f9c482835716a2 0x241c785470d82))))))))) (q (q (q (q (q (q (q (q (w 0x64c17582ef1602 0x176441b85d110fa 0x18c178868312e6 0x107400c82db0d72) (w 0x5e35986af002e 0x20dc359802b1499 0x5c36d80650bb2 0x2635c86c10012)) (q (w 0x241200bc1b91199 0x13a200cc8151072 0x14e4479402b9632 0x196254806c80c7) (w 0x1872057c31d0b65 0x24ca05acb3d08aa 0x3261a6845707ee 0x120c24b80b50941))) (q (q (w 0x27041cc87db16ba 0x1e541ef87c90892 0x1b417c89e90a62 0xae4299801d0a5a) (w 0x29341c78910816b 0x3d409f869b0962 0xd2c24f89a10be2 0x10d449983570906)) (q (w 0x2d446f885514ea 0xffc4f4879507be 0x1b415c8533003a 0x32429887bf0a5a) (w 0x14b40368533003a 0x3c65c087be816b 0xaec02741318a62 0xcdc1518acb04d2)))) (q (q (q (w 0x1f1c4f4831d0e4e 0x2d433184890a62 0x15ac43387730572 0x2934313861d0bb6) (w 0x1efc1ef84890262 0x1e5433189e90fb6 0x2d615c80b50a62 0x53e42283ed1729)) (q (w 0x65614a859516f9 0x188a0e5c5431045 0x120423e838f0906 0x186c574847883d3) (w 0x5c432a87eb071e 0xb4a0f4c1e9024e 0xa9c432420985e2 0x8be1178040842b))) (q (q (w 0x241a119c1d701a5 0x214a12ac8430c1e 0x8d454f427b83b2 0x75c1288a990616) (w 0xf4426988ba851b 0x19c401783e3099e 0x187c13685a3071e 0x1dc40fb8a65046a)) (q (w 0x94412d880f00ea 0x85c3ba81d70ed2 0x1bd2148c1d7024a 0xa3405c8a91116a) (w 0x85c14888650e4a 0x94430f8270851b 0x21c54c8a2303ae 0xa4637a888900ba))))) (q (q (q (q (w 0x22e008826d0115 0xa4404582eb1429 0x75c44482511446 0x221443c408b9532) (w 0x1bd405e81d715ce 0x22e432808b0432 0xcc4978a1d10f1 0x22e0eb88650116)) (q (w 0x94451d81fd0415 0x285205ec1d70d2a 0x2f40fd8b0d0df2 0x1dc450f84a9050e) (w 0x263a05ec08b03ae 0xa9c4dd8a0905da 0x75c3b8863f050a 0x7ee14680bd0116))) (q (q (w 0x6f413683cd0531 0x4a4045888903f6 0x26ea0fdc28d017a 0x864586828509e6) (w 0x75c3b8812903f6 0x7ee05e808b051a 0xa9c10682ef0c7d 0x21e40fd869504a2)) (q (w 0x75c3b8808b017a 0x9cc54c408b8e3a 0x1e41608b84817b 0x7f650e806c83f7) (w 0x82e24284870e01 0x17f4441842f08d5 0xa364e2806c850b 0x19b2148c49b00d9)))) (q (q (q (w 0x1474036429594d6 0x13a41c787868533 0x131c03642ad89ce 0x4ec18e82fc8583) (w 0xbce1958a62858f 0x1b217ac0871239 0xffc03642f790f6 0xa1e143806c860f)) (q (w 0x1b2185c52500d9 0x145c036430d8a32 0xd3e28d806c868f 0x1b21e7c82500d9) (w 0x142414b43e38a2a 0xfa6284840c852f 0x1b21fbc3f700d9 0x142420543fb87f6))) (q (q (w 0x1016202806c87ff 0x1b2201c40300d9 0xa4c036428f851e 0x102e462806c8527) (w 0x1b2206c5090955 0x238c036440f91d6 0x108e48f806c882b 0x1b213cc27900d9)) (q (w 0x14244ba44278bf6 0x11563fd806c885f 0x1b2234c65100d9 0xc7c03644798aba) (w 0x12164bd806c863f 0x1b2246c85500d9 0xb54036449b89ae 0x12a62bb806c85ab)))))) (q (q (q (q (q (w 0x26ea255c9c700d9 0x253403644c78a12 0x137e284893e89af 0x1b2274c94100d9) (w 0x29d403644f38c82 0x145e539806c8a2b 0x1b228cca8900d9 0x2a0c036451b9216)) (q (w 0x14964d6806c8a3b 0x1b2047c08f00d9 0x2a8c036453b9326 0x1576408806c8ab3) (w 0x1b22b7cac900d9 0x232c03643338666 0x15de561806c8aeb 0x1b22bfcac100d9))) (q (q (w 0x18ec036458395ea 0x1026204806c8b0b 0x1b22a6c54d00d9 0x203403645958e52) (w 0x168e57d806c8b33 0x2d0a2d2c5090f49 0x142429e45a78a12 0x16a6469806c8a7b)) (q (w 0x261a089c11300d9 0x14245b645ad8a12 0x172628489ea8b67 0x1b211dc23b00d9) (w 0x2dcc03645cb9716 0x56e0ad806c8bbf 0x1b22f6c6e700d9 0xa2c03645ef96ba)))) (q (q (q (w 0x17ee457806c8517 0x7b2094c5090251 0x2c6c03641ed8a12 0x181e28488d68c0b) (w 0x1272203c509080d 0x287c036449d8a12 0x5ae0b5806c8c1b 0x1b2308c5090f85)) (q (w 0x1894036400b8016 0x9e013806c8c2b 0x2672016c02d00d9 0x142434446238a12) (w 0x916122806c8c4b 0x1b231dc86900d9 0x24a4036415782ae 0x10d621a806c8c83))) (q (q (w 0x1b2258c4b100d9 0xe5403646459342 0xec61d8806c872b 0x1b2113c22700d9) (w 0x4bc03643098612 0x1486290806c825f 0x1b229bc5090a6d 0xfbc036450f8a1e)) (q (w 0x191e46f806c87df 0x1b2061c5090185 0x32403645098abe 0x15462a8806c8193) (w 0x1b2031c06300d9 0x179c03644e189c2 0x1b6442806c8abf 0x9b6137826d0025))))) (q (q (q (q (w 0x140a2f3c56b16b5 0x244a074c50501d2 0x14b439a464987be 0x941d587368c97) (w 0x1d343a48abf0ca3 0x189c2ed87451382 0x117c345818d0946 0x1d0422484830d56)) (q (w 0x1bb431e873e8ca7 0x2114086890d12d2 0x262c30d866d0a16 0x124c4fc825b04d6) (w 0x2c4c3a683270e36 0xc0c32986ab0892 0x1d243a086cb08be 0x19443a4410d8e6e))) (q (q (w 0x1d344fc86270bb6 0x117c3458741031a 0x43608686ab0892 0x15ac28685890d95) (w 0x27e424986271316 0x11240c6874d0642 0x1d0408687350d56 0x43422f868a821b)) (q (w 0x636295801c821b 0x27041ff410d821a 0x5940b183bb016e 0x106c08681450e8a) (w 0x5841dd89c0816f 0x106c05b832b046e 0x5143a28a7906f2 0x116c4d840b7821a)))) (q (q (q (w 0x4343a2818d016e 0x1ff422e867c816f 0x2dc08681450e8a 0x117c0c640b7831a) (w 0x9400b8a70846f 0x1bac3a1866d00ee 0x1bb203bc7370e72 0x49c0a0816f1256)) (q (w 0x189403b807102ca 0x165c589810d01a2 0x1d344e0864f0c4e 0x1d0422480b70e7e) (w 0x230439b40778e8a 0x5ec14a809110ee 0xeec1e380710cda 0x43403b896b00ce))) (q (q (w 0x270432786270ae6 0x11243a684570e8a 0x1a2c295801d0306 0x19e3a080b70e7e) (w 0xe3c5658a6f0049 0x1cdc285892d0e92 0x122418a89890aaa 0x187443386270bb6)) (q (w 0x5a426740778c9e 0xd5c12d866d038a 0x61c1248265049a 0x13ac0128201010a) (w 0x1d2439d83df10ee 0xe141e183b7078a 0x21f44e0807700ce 0x189c30d8b130b72))))))) (q (q (q (q (q (q (w 0x14ac00e874d0c9e 0x1cfc11b868b0306 0x1d042248745016e 0x113c47e40678d96) (w 0x186c25040779482 0x2de15087368123 0xd3a068c235065d 0x16f448d416984e6)) (q (w 0x1fac43e81fa8493 0x99616d889083f7 0x72150c065150d 0xdfc4e843038a66) (w 0xcbe27784ea864f 0x2b2c13189f30bad 0x177c05d8574870b 0x1d221ddc4ab051a))) (q (q (w 0x24d44fc43c787be 0x1aac09386cb0e9a 0x37405b837908fa 0x1d042248307088e) (w 0xde63a283bb091a 0x270428a8a7b0dd9 0xa34149830711ce 0x26a149c7450776)) (q (w 0x111c01482950332 0x5bc0b880dd00ea 0x186c3f586cb016e 0x145412284490946) (w 0x127c27483bd078a 0xa4c09381450292 0x1d141dd8307016e 0xa63a084690906)))) (q (q (q (w 0x1cec3a083c71225 0xd5c27485150892 0x11f41bc838f0292 0x2dc1dd80290bde) (w 0x112a014c3070e8a 0xa4e28a85ef0e8a 0xd3c1bf8425137d 0x2e405f84470c8e)) (q (w 0x11f403082930dda 0xa4e18387450bde 0x262c17e851f02d1 0x1d3405b87350642) (w 0xa54429871882d3 0x2dc1ab83631042 0x267c02486cb0e76 0x5240d486cb1192))) (q (q (w 0x12c409381690952 0xc1c4d884390d56 0x15ac1ef84830052 0xa4c3a089050c4e) (w 0x2dc224873b0e8a 0x1d32024c74908b6 0x13bc2c788670e56 0x1b2c35584eb1202)) (q (w 0x29ec32285590e6a 0x2dc23a80b90dda 0x37428a82930906 0x5a618380490c8e) (w 0x128c52684510759 0xa5630d865b094a 0xa5443e87e70e91 0x2dc39c87430e9a))))) (q (q (q (q (w 0x1cec1ab82930906 0x1234032836906d6 0x6a407a868b071e 0x263c1a7851f0052) (w 0x191c0b4840b073e 0x1d0418380490a2a 0x14ac4e0801c8053 0x28ac1e940498e8a)) (q (w 0x98c066416990fa 0x1d0c39b86cb1042 0x241431387390dd6 0x1c643a08449016e) (w 0x922149c73b0e92 0x2a1c13d81a1131a 0x241430d887d042e 0x1cec589874907be))) (q (q (w 0x434224819b016e 0x19c11b82930e82 0x4fc0a186ec80cf 0x686244874c8337) (w 0xbf418082230409 0x16bc0d08b950a22 0x37c2b588450ac2 0x241448a86270c36)) (q (w 0x20c03f874907be 0x2dc39c86eb0e76 0x63422f868b0276 0x90436580670e6a) (w 0x68614984490e82 0x4ec0d0885f11fd 0x1b2c3a080b70892 0x1cda0d0c0670e6a)))) (q (q (q (w 0xf22102c0b71086 0x13c1cc850d116e 0x9ac33680710e86 0x1cdc455831d04d2) (w 0x1a2c120874d040a 0x15ac086849708be 0x176c3a4861d10ce 0x63442f84a70c4e)) (q (w 0x112405b80490526 0x1cd40d0873f0e82 0x72c0cd404f80ce 0x2c4c02783b5021e) (w 0x434149834b0e8a 0x6340d0873f0092 0x107446387788093 0x19e41687c8809f))) (q (q (w 0x9415680850db9 0x43625b84b30206 0x70431d80811125 0x43e07f85368103) (w 0x14b429480670e89 0x1fc2033c4b50966 0x2ae429787a30a2e 0x8740338081105a)) (q (w 0x12e40dd84b30382 0x12dc25a8353037e 0xbc422f81ec80cf 0xf7c086408181f6) (w 0x98c03387bd0f26 0x6fc0e081bb142a 0x12cc08180250f9a 0x1c1a033c067096e)))))) (q (q (q (q (q (w 0x1840b041039706 0xb34204405780ae 0x65e0cb82b4821b 0x13e027841d0e9d) (w 0x6860bb80570db5 0xb420ddc0b515d9 0x29c3a641bf85b6 0x2dc3a0873f0e6a)) (q (w 0xfa40ad41c18d96 0x19c4e08a388397 0xd4424b81ca840b 0x8de0338354843b) (w 0x240a124c0670ff9 0x19c00a427b80ce 0x4e0338012802b 0x2702007c067001d))) (q (q (w 0x19c4d8429380ce 0xad6033863e855b 0x29fa180c06712e1 0x19c545435380ce) (w 0xde6033857486ab 0xd6a1bfc06714b1 0x19c2e5435b80ce 0xa2e033828a875b)) (q (w 0x16fa046c0670119 0x19c30243c580ce 0x7d603381f4878f 0x1f421e4c0671619) (w 0x19c53343ff80ce 0x106e03384628817 0x14820a9c06702a5 0x19c136441d80ce)))) (q (q (q (w 0x105e033841684db 0xce2033c0670775 0x4921ddc6cf07fa 0xff60de82eb06aa) (w 0x11c2212c5330ef9 0xf8221cc341067e 0x1e0a1a0c341067e 0x1f9c3bd43e18a62)) (q (w 0xd940e981fc8897 0x86c10881a506fe 0x11e41ca82370772 0x14cc3be84d7063e) (w 0x74e29683e100ca 0x1dfc1f0c06500cd 0x2af42fe88830872 0x1b443a8833f067a))) (q (q (w 0x1c7c0e981bb0a5a 0x74e3bd84250572 0x10962ff87e70f01 0xd0430985ff0895) (w 0x1e1419f833d0f12 0x19415080668897 0xae4225877f08af 0x1e0c299877d0a5a)) (q (w 0x74e3c081d30a62 0x265c11b83fb0c81 0xe641cf85cf03b6 0x44c2b6858502fa) (w 0x1df4297878300ca 0x5f21fdc1d30e72 0x44c2b685cf073e 0xc1c213898500ca))))) (q (q (q (q (w 0x1ac2225c1d30e72 0x191436887511642 0x26542e780dd07de 0x1ce40fc83070f02) (w 0x64c324446383a6 0x145412284490d22 0x1e043b3833f067a 0xfea0c9c78507f6)) (q (w 0x1f9c301859708c6 0xcf43c2833f0f02 0x1dec1fd844b0326 0xd0424489448327) (w 0x1224422809087f7 0x49c0b540918682 0x2c9c1fd416b862a 0x2c3c0878907be))) (q (q (w 0x64c3bf876704ee 0x74c39c828f0f0a 0x122414280908683 0x1e043c487e707be) (w 0x1dfc19f833d0016 0x74c39c87850326 0x184a048c3410efa 0xcfc19e8439084a)) (q (w 0x2443a881930efe 0x24636887850ef6 0x64e04885290f05 0x9ee1cc827b08f9) (w 0x26f41ad82ad073e 0xd141318784850b 0xcf455e80850c06 0x1d9c3688189067e)))) (q (q (q (w 0x1dec0e987390f02 0xcfc19e83d48683 0x1e043b386d10312 0xd061a080dd0ef6) (w 0x1dec1a2c7e70f09 0x1e0419f833d0c06 0xcfc19e834487f7 0x7ac1ef8506867b)) (q (w 0xc6419d829b0f0a 0x4a412d83c90672 0x222440782570ea2 0x6241a186f700ea) (w 0x176c25d87670da2 0xcf443e863907f6 0xd0438f819303ae 0x2440e987390f02))) (q (q (w 0xad412d8a0c8123 0xb6c15382ef0676 0x5cc06e88651396 0x1d9c36881890122) (w 0x74c39c81d70f02 0x176c0c983410e3e 0x2463bd83fb0b2e 0x4a603f813902e1)) (q (w 0x37e04880df14ed 0x135209cc2f30515 0x2a4011836f00a2 0x21fc39e836311fe) (w 0x8e04883df010a 0x5ba028c167001d 0x6040df80dd129e 0x9dc34381a310e6)))))))) (q (q (q (q (q (q (w 0x26342f586f50812 0x5040a2813d024e 0xcac1968051051e 0x5c2054c51d062a) (w 0xd540d241938fee 0xc020d1c21b0422 0x6fe11f840101fa 0xfd41ad8399046d)) (q (w 0x270c4c281db064e 0x8fe1fa823683a7 0x52e23f89270295 0x1bf42f589cd0505) (w 0x1e640f0429b80ea 0x66403942a7901e 0x28a446e83c480e7 0xb5a0ccc2170f32))) (q (q (w 0x2d7c10d81a30556 0xc9e20181a485e7 0xcf61a785391275 0x5ba067c3f9019d) (w 0x1374306433f91ea 0xd0e40383808683 0xd1611b841d13ad 0xc9e221899b064d)) (q (w 0x266c1b2854308a9 0xd141fb844286ab 0x13b41744345883a 0x5ec3f283e513be) (w 0x15b42c2801285d3 0xba42dd438180ca 0x7bc0f9809d00a6 0x19445c80130682)))) (q (q (q (w 0xe1c1828756813b 0x274c1c2841883df 0x1b6c02782fb03de 0x134c0ca85bb1146) (w 0x6e418589b9061a 0xe0429d83ed013a 0x139c01284ef077e 0x864109821b0962)) (q (w 0x4445a8055073a 0x1941a283b90402 0xc9c2018062809f 0xee41aa804f034a) (w 0xa32027c065068a 0x13c2ac837900fa 0x1941aa83450772 0x1562448908809f))) (q (q (w 0x14cc3a480650aa1 0x1d8423287a70a56 0x1461fe805080c7 0x1f6301879f094d) (w 0x7f204ecaab1615 0x6561aa803106ca 0x1fac30d864f0fbd 0x1b840c489fb03df)) (q (w 0x1ed43ba844908be 0x1dd20f9c0250f82 0x84430342e98a46 0xbac00a4305865a) (w 0x86c179861905de 0x12741e642f38422 0x3fc4b0430d8f32 0x1d24193c36503b6))))) (q (q (q (q (w 0x1f7a1a0c52d0fae 0xc1c3e087b500aa 0x111c093844907da 0x55c07f8027088a) (w 0x1561a0819513d2 0x165403280611231 0x20d42aa40618436 0x1b840c88acf02e2)) (q (w 0xecc27a41918fbe 0x1c340c881590546 0x163c4338587159e 0x1b043ef88f703ce) (w 0x5c43f585d10fc6 0x1f8c0c882290dc2 0x1b840b887eb0ba2 0x147c286834e82b3))) (q (q (w 0x1f7c02383211316 0xa4c1cc814b0906 0x1c3400884430892 0x30405f80b90f96) (w 0x1f040bf81470ec2 0x244370813f0d82 0x2774295812e808f 0x44a023c0470f4e)) (q (w 0xaac18040bf80ca 0x14ac0bfc7a70802 0x11c0088749017e 0x14b41f087a6817f) (w 0x2fe05f82b90a66 0x27744f487d70759 0x2fe05f8191808e 0x14b4295817f0e91)))) (q (q (q (w 0x11e0c880470022 0x11c1e7840500d9 0x2fc0c88011001a 0x464fb8158801b) (w 0x11e244883b031d 0x126a05fc1890501 0x1f7c05f87a708be 0x1ed4178889b0ec2)) (q (w 0x1dd43e086e1001a 0x1f740f78634817f 0x2fc34e85090f4e 0x343da87750312) (w 0x1e9a05fc7c10dc2 0x5fe05f87490a66 0x11ba0c8c0f50885 0x163c1f98883074a))) (q (q (w 0x12240b78943133e 0x1f7c0c1845108a6 0x110c06e80f50d3a 0x1ed43e580a50892) (w 0x100c21687c10dc2 0x5ba052c00d02fe 0x7be0c180e303de 0x7bc34e845f0321)) (q (w 0x1d240bf8403014a 0x1b8400687b5017e 0x100c06240a58f82 0x5fe0488562817f) (w 0x1c020f7c0910bc5 0x2442f442298122 0xd06048859c8643 0x156a1a2c0910aad)))))) (q (q (q (q (q (w 0x244152434f8122 0xd5604889b4854b 0x1cca1b2c091111d 0x24457c43818122) (w 0xe1e0488674870b 0x71a099c0910265 0x24406641c78122 0x1060488040819b)) (q (w 0x182a010c0910041 0x24438843a58122 0x87e048821e875b 0xc6a1d9c0910875) (w 0x244105431b8122 0x8be048822e8417 0x2772048c0910529 0x1b82031c2f900c6))) (q (q (w 0x6a42d48423100a 0x1944f481e300aa 0x11b40b584fe80ab 0x103c28d83ed0a3e) (w 0xe3c242416b8912 0x13bc10d82f6852b 0xfce1c78b4487cb 0xd1c28f83e50a9d)) (q (w 0x18641f9892d07da 0xe540b589e9032a 0x189c2cb848900aa 0x1874433861b108a) (w 0x15603187df0c9e 0x41c031c2a113d1 0x1944f4405580aa 0x17ea0b5c94b0532)))) (q (q (q (w 0x24ec3aa816b05e6 0xbce07f82f282d7 0x111402f803510e5 0x100c179802705b2) (w 0x162c10f4035851e 0x185c47b8339094a 0x11b436085d30c3a 0xc5409380a90a9a)) (q (w 0x122401a851d0bf6 0x1c343e5828f0fbe 0x2d2c59184490eea 0x404027403587da) (w 0x2d2c01a89e90806 0xd45a589e9032a 0x2a605485fa806b 0xb440b83310402))) (q (q (w 0x7140dc81b701ba 0x146429282d5044e 0x604083802505b6 0xc544a742278eea) (w 0x37407f802d1462 0x23540e781de85e7 0x89c17982d9088a 0x1dd401281810832)) (q (w 0x1e5c4f48107051e 0xebc01341cf8dc2 0x8120efc2f3066e 0xde447380ff01f2) (w 0x128a102c00d060e 0x160430d811102aa 0x17d401b85910fd6 0xde0c482e101c6))))) (q (w 0x38e14780ff05b1 0x1b0401b82450d39 0x1dd41028127028a 0x1d2428a84490f82) (w 0x1b8418388c901c6 0x6f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,562999987039322144),(2,31738066279019207557824551),(3,2312442299146564760274998839828520),(4,1277980),(5,102816619053134),(6,14698045552),(7,98967590600839),(8,56220806500684994166652942),(9,98967590600843),(10,98967590600851),(11,12148154512),(12,279803768576604373966018437152),(14,1753174),(15,765690009562390577),(16,1022662088029581465168818470943),(17,153825078034754829045910159355506726273055),(18,1425454),(19,842273745968218226),(20,986406528108871734),(21,15168151722),(22,6936818045460558168178),(26,522467219468821130265733324889),(27,8080642281018066092144),(28,8117553796211801292946),(32,15052993577442018426905),(35,309514329630138468605683499040),(36,119309226369078),(38,827043685943567028159850840137),(39,127008022642802),(40,102816619528327),(41,792711609139134497),(42,56521488429089210382352416),(43,8117481711128026448011),(48,127006143504498),(49,842273197621395568),(50,15504007282),(51,8338914727845095194738),(54,127007687327858),(57,515044717315587318310809714824),(59,240186664709775253519741476889),(61,8486484176278743638048),(62,1069686582993754852333218693134),(64,1044953323332116595),(69,127005874454574),(70,4482848325663525781442146834940040),(71,846779546565189746),(72,68457777371355939752130371417725468697),(73,14027432106),(78,6863017558367844589683),(82,80821755969562),(83,309514329630138465305336471574),(84,842273747042017394),(86,96722588789153246367678496),(87,86745039536134485736423450),(88,127242468005662085500534803),(89,39216688545572550453213186462837874828),(90,15435522103),(91,12214255649),(94,1040432681274695731),(95,64986330538815023928729714),(97,950359589014364275),(98,64987511238522682488291475),(100,126458267345010),(102,8782530966035846037480816169443342),(103,64987621918987124745617555),(104,103916332548273),(105,842273746773524627),(108,102816283836462),(109,15168135307),(111,15089589791725851959306),(114,517286689366230118061172669833153459150879),(115,117659959230487),(116,7464206541237453734074509424951330),(118,8523413693229625106605),(120,15435874337),(129,80273610948641),(131,102816619552880),(133,111225344855151933546684487),(134,559614792110191595643278082162),(135,7932937721842857205875),(137,1017933924591100018),(139,96216999354417),(140,2535585955985303143781221217329166),(141,15637995687),(142,64986551913254707258335368),(146,102816686727334),(148,10551947481160811274251),(149,34155069282443883503075345),(151,127003996086386),(152,15435489313),(153,14351832620417824284678),(156,562081301574764766021884788850),(165,8117553791813754781834),(166,8080525187430506422427),(167,15237960914989107077151),(168,981886983751221391),(169,968390481808908423),(171,896319142465953906),(172,47152239450009950746787854),(173,121510666362994),(174,29319661219454985995280398),(179,102816619503751),(180,8377382952218088548518203918508046),(181,534855084482563335484756344944),(188,10470228001),(189,1179729),(190,124258371403944),(191,1841990940500246534),(194,34155069282443883503108113),(195,12322785372643577421855),(197,85767141990461),(198,1753203),(199,11806479192865622130720),(200,972895731106128019),(201,19647110820264355939172366),(202,127008022519922),(203,66496713050082214595928203),(204,102816082509966),(205,8080493645739030790198),(208,990903528384978977),(209,6899911046515599401106),(210,94018043199622),(211,98416089710726),(212,124804368777350),(216,14905419600110310195234),(217,95117554827398),(218,99515601338502),(221,126456320933943),(223,8080642278821660410003),(224,8043618185728982695958),(225,15838961803),(227,4575283473772280610860),(229,8154442783510117376146),(230,106390084321065885076414496),(231,69521204589657751945084953),(233,69823546725023655358840967),(238,96218878451851),(239,2397584670460901643574700667139311738175086606),(240,1035927981128999046),(241,8486470650642897944723),(242,12986944727088460570656),(244,542281209391555010140188172302),(245,31738066224965565326655522),(246,70125667499463421895819379),(247,1787984033285242952),(249,65894464024299267087532111),(250,8080516178031825715357),(252,1035948325248360595),(253,1022603762376443580140264611857),(254,127006881923186),(255,118210990121095),(257,15168037003),(259,1342104577746755594),(260,100617260572822),(261,14315123814493904920648),(266,8523229028602338467990),(270,8154429270511741804690),(271,3166841946426044148029137236295895989476368410),(274,13578424996245335941165),(275,4665417253727139539183267016286222),(276,1747451636638908488),(278,102816149790862),(279,16617317561419300461217300369379508230),(281,8523238035801190350995),(283,14228750536),(285,8080642274973436698738),(287,986406530055766216),(289,1059696320886729280101571313679),(290,986406526162886770),(291,11142342363015744405542),(292,119311441690777),(298,2535541388329872973888874172645402),(304,128105655492774),(306,55915217450096557952253966),(310,810745251450986635),(314,85222285762590),(315,118209782366361),(316,842273746773524594),(317,66499000721094423130357898),(319,56826413324833400894414988),(320,37782510941182860168790047),(321,95662813470735),(322,8523382168580244324502),(323,100617462112370),(325,6936818041063652671602),(326,1017933926738837618),(327,102816619585650),(328,1032479775902164654429017956383),(329,14564384972),(330,129757875159115),(331,819754100241612915),(332,124258908258418),(333,80273610948623),(336,127006143799410),(337,114859759342597481028821024),(338,7707625168855826912316079257256008),(339,8486344547104015368326),(341,968374535333167216),(342,121510733349021),(344,7969808679346279465096),(345,279803768244540444497489870862),(346,98968060395688),(347,79173159346191),(350,23878388113937700028153887),(352,1035946121862733938),(353,34155069282441135797829663),(354,1364634672860545038),(355,94905288935630121780789279),(356,542278794823679445675146977338),(359,828762947891413043),(362,69520134538887693346340978),(366,6775032974612055878588697816588302),(370,14508844018487257410486286),(371,1035947775425462304),(372,917537),(374,788224504065474699),(378,61057211016662830317445259),(379,129757875617906),(381,981886983817388059),(384,8523382168583801094294),(385,1753143),(386,6899902037667211354227),(387,120410953375858),(388,309519467786282299260091490318),(389,16443154546),(390,8043622685486292820083),(397,47688082829932397421023843468236267546),(399,127008023060594),(400,1837523629186318408),(401,124259445342380),(403,127008022913159),(407,13557383277),(409,1049459124130234482),(410,11806479192865622130736),(414,968389380552056946),(415,18136064199188913963876374),(416,1769969634775760968),(417,8043618164839402438686),(418,1751918947952836614),(420,66497783078335928956305556),(423,1769933346462318598),(425,6899906535768945041562),(426,6774572422831445352318307389734982),(429,986399382491603098),(430,12027736550504451858438),(433,34155733468823776454246414),(434,14942272545964605792262),(435,14630494238),(440,86441553765684210439544854),(441,71334740861516985543000203),(442,279803768724232379098615513114),(444,986406526230118514),(445,123616834470152191827386402),(447,98967590625448),(448,15089702383366206349318),(450,15053106169082507141192),(451,67797402364884203993368181265721294858),(452,279803768724178316658479456278),(453,1017933375036678290),(454,65289669010057027776749704),(457,10551929453568162258958),(458,1017931725836279922),(459,1486237360156401674),(465,282280554205729115229634494482),(466,30226429398166602210934808),(468,968375087236817043),(469,96718677764131256539545629),(470,15052993577442018517068),(471,1445740694684819470),(472,1099002568725192818),(473,1010265462141132823407404638240),(476,15168282794),(477,1441231049622552606),(482,810744151738220686),(483,8043744285425212391538),(484,98967926169768),(486,9866182799),(487,842271545871089778),(490,23879015370789649801011222),(491,990895282450432033),(493,13577366650333038239821),(496,8523382168582190710898),(497,124808731189362),(500,981901281160478835),(503,986391135013396594),(507,118211795902578),(510,102816619602055),(511,6899906535768945041547),(513,118211661160562),(514,120410684416114),(515,69521278381151396816289907),(517,98967590600871),(518,15436898419),(522,1017933926604423282),(523,64987289796530653948436616),(524,7516577807),(525,977393279460065414),(527,119853277749326),(528,6510223424),(529,842273745968128114),(531,115461003321458),(532,1044962120432017583),(533,837722862441324602),(535,8043753311868605218931),(536,112713499271341),(538,990912329042026610),(542,64475265903537215234865257122017591328),(555,8523382168581922218098),(556,118211795427475),(560,7859141725703172726934),(569,842273747041968275),(572,124259244089458),(578,129757875880050),(582,986407080079966322),(586,127005875183751),(600,995413728706117746),(608,111527207249060129654824974),(611,6863013045421294633075),(613,1288112508703596570),(616,1040455773166362759),(619,124257364779122),(620,1621353597059530792),(623,6899902034917157068915),(624,986406525491798130),(625,126458535567499),(630,68311761801783068609339406),(633,1044962121505898610),(635,828762948562706567),(636,819738702581866553),(637,15906472108),(638,65288746528717261354746001),(640,127008761045161),(647,6899870498173819601010),(649,96768768655499),(652,842274297670066290),(654,846779546565165170),(658,842274297670320242),(659,309512515282083774287235506198),(666,1751962934055714870),(669,8338874179505261527154),(670,6863017558368448749683),(671,129754184671371),(672,279805884528870633537433624608),(680,8338910223695779127410),(686,842274297670189170),(687,1040449172807925874),(690,15089887040847405711394),(691,279807093454649707523289243680),(692,3514655),(694,127008761110697),(695,8080642281020750618738),(696,100617260703894),(699,1017916332539568242),(700,10588940058399664103456),(701,824258249557745814),(702,118477903405421912725274630),(703,986391135013462130),(705,1017933924859535474),(706,124257096343666),(707,3416349),(710,3023135),(714,127007150391410),(715,3547423),(716,828762947018973298),(717,14794739135668052885538),(719,1801502529956790326),(720,1765473732937826358),(721,968374537346556018),(722,15436791923),(723,15435980878),(725,3219755),(726,981902925864427635),(728,19647258394225192691089440),(729,7785363769252576936051),(730,3481903),(732,3547439),(733,15503081502),(736,102815478431790),(737,9799024774),(738,3383611),(739,3416379),(740,69521278376613707965841523),(742,3350845),(746,1245217),(749,3547457),(750,3187015),(752,1837531326975754294),(754,3219787),(755,1950152650922614810),(757,80273610948638),(758,68312278770055771986509938),(759,990912328974811250),(760,1035908187906162790),(761,3187019),(765,842273747041992818),(767,3481935),(768,3514703),(771,6936818044912748806259),(772,34155991687204313848209440),(774,127558852329586),(775,2842945),(776,15435980896),(778,1032495794575179479080858001434),(780,80273610948720),(783,13557440685),(785,6899902032168378056819),(786,981904029939548275),(788,96218878451854),(791,31738066224962816010682402),(792,1558361475721682970),(793,11806618804453869215776),(795,128105386918038),(802,986406526431354994),(805,102266796138554),(806,71633024136651145304473632),(810,24181431311140196295327758),(811,66496823744058005826723980),(812,123617277192009961460531234),(814,10551929453568162258970),(815,13577366650333038387277),(816,119853277724753),(817,126458468417626),(818,29319698112943135964528654),(821,309519165813032273038830600224),(825,86446239315251122252668960),(842,1040432681274704047),(852,57491443542417847953778846112267059206),(867,34155991763780352463994912),(868,1179681),(877,1277985),(886,819735405792378934),(888,837749804301860922),(894,80273610948686),(895,3732416480631746550397719739105311),(898,981864992377716826),(899,80273610948704),(903,116009685147786),(905,309520072249192106574746091552),(907,98967590600828),(912,532377691032703401500782886926),(913,86441553765684210439553055),(915,309514329630138468605683433504),(919,96768768483467),(942,837768498281513018),(945,7564079388915934544008),(955,65289410557456870878118033),(972,102816082632846),(980,747675611052908593),(984,65289927079803932852248712),(999,14362239040),(1003,15435980912),(1009,1441237650182111264),(1013,3383583),(1015,8321900591),(1017,5234892847),(1018,10551947470165694996502),(1020,837722313356206107),(1023,3383599),(1024,12986944725439260139551),(1028,1059731987518848873676346228762),(1029,134702725243055),(1034,11806425149669892284448),(1038,10551947470165694996494),(1039,86441775180659589822799886),(1040,100059182391311),(1041,1044962121572802695),(1046,1044962122311065775),(1047,19647258394216945615552526),(1048,37782916796570231252451357),(1049,12550758446),(1051,3514721),(1052,2892097),(1055,1292586425543950368),(1057,11806479192865622065184),(1058,3383643),(1059,2892123),(1063,96768164479022),(1064,80273610948732),(1068,19647258394225192422604814),(1069,11476754478),(1070,14362787904),(1071,100062068351030),(1073,14362787964),(1075,3416445),(1079,8375790184001080483991),(1080,986407080079843475),(1086,3383631),(1089,3416411),(1092,1040432130981970062),(1096,19647110820264355939139598),(1099,14508844000472858901004302),(1102,3481969),(1105,14631010397),(1107,65288783476248604570755208),(1113,463043377573595008880301309966),(1114,15167873163),(1118,96218408665131),(1124,118211594215559),(1134,102816485294234),(1138,91280762078642418556985386),(1139,120410617782426),(1142,124807925784691),(1151,29319698112917294823981070),(1154,12987016787981637378080),(1155,12765709902292852490266),(1162,29319698112917294823981078),(1163,13577312604388730871887),(1164,124257364689050),(1165,103366643802266),(1170,127006881996969),(1171,120960977551507),(1175,968374537145409671),(1176,1017933376177651850),(1179,1878069771875614780),(1180,116010826260627),(1181,118761685926023),(1188,8486331036855090659496),(1192,1040428282691272873),(1193,15168413898),(1196,792729753094414482),(1199,10551947455322220896270),(1200,968382783818088598),(1211,127008761372873),(1212,1040455773166428295),(1214,972895730301067417),(1216,103915862761628),(1222,1022419930287661190),(1223,98416425255046),(1224,120960977428619),(1226,1035946125889290374),(1229,1040450275608019079),(1231,29319845686869884500394006),(1234,103366643654795),(1243,12482723873),(1246,127008023060630),(1249,1040450275608289415),(1253,1040432681274695830),(1255,15906611372),(1257,4295352335),(1262,15436791920),(1264,15436529728),(1265,15436529742),(1266,15436529760),(1268,15436529776),(1270,15436791838),(1272,15436791990),(1274,102265051004955),(1275,102265051283483),(1276,12987070831177165439005),(1278,119861130215514),(1279,15436529694),(1280,15436529788),(1281,12322934001327489499150),(1287,85221816000646),(1291,85768417288256),(1292,824256600088977543),(1296,102816753819818),(1298,995415378779332754),(1299,96218878623886),(1304,10551893420373096783894),(1315,120960977182859),(1317,824254950418817166),(1318,12987016787981905813536),(1326,792729752825946256),(1328,15827815375333176762400),(1329,124806650757288),(1340,990912328102273181),(1341,120410617634955),(1344,1040455772226789511),(1347,15168135343),(1350,3579078221848289452046),(1360,124806986391724),(1362,129757070311563),(1363,828762946549137542),(1370,98967590600800),(1374,12322780866295170981919),(1378,6442835983),(1381,11806425149670160719904),(1383,85769423691837),(1385,460568704576237018929451892768),(1387,101716973510795),(1388,23878056036510077672480790),(1390,8486497689285307326664),(1391,118761685672083),(1393,981870488190181403),(1394,279803768724178326555694850080),(1398,126456320933946),(1399,66498483964537087903039633),(1400,1044962121572728967),(1401,166029410197518),(1406,124259512213643),(1409,15435563063),(1410,4685689757393953241241532473016346),(1413,6863017558368784269427),(1417,15436529779),(1418,10551803340134145040398),(1423,102258474082319),(1428,126456052252696),(1433,85768417288270),(1434,85769423954013),(1435,15436791932),(1437,986403780672282771),(1439,1022435325195247754),(1444,14362239006),(1449,842273747645841542),(1455,968376736571383955),(1464,6936818045460960985222),(1471,639009),(1476,97022716900882642953830431),(1479,11585393033590585540658),(1481,118761685377159),(1482,12765561280206010277919),(1489,14630469665),(1490,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2554808 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1c01b8a7b0c31 0x13c1b44037801a 0xa3c13b40e3888a 0xd7c0e7869d13d2) (w 0x27a2071c44501c6 0x1114071819502ae 0x38c224805481c7 0xba43e080370f6a)) (q (w 0x1e5c01b81f281c7 0xa54235411180c6 0xe94152841109de 0x186c0f284a507ba) (w 0x163c3f5888310ce 0x1f2c08286e11462 0x41624480dd085a 0x4040b58ae30149))) (q (q (w 0x1f7c08280350dc2 0x1f0417480550f2e 0x9408889e9032a 0xdc3da80e300c6) (w 0x166c25d859e806b 0x79c12e82e3044e 0xc540c0882f03be 0x9434e86e10832)) (q (w 0x41c07f80fb005a 0x3743cb80350572 0x1c343e5877501c6 0xae40dd4035885a) (w 0x1560e58a24806f 0xc12031c18300ed 0x1ec00e4077837a 0x19bc418866680f7)))) (q (q (q (w 0x38e2968736814b 0x1b3c37283ab0d45 0x2c4c03389f0820b 0x556297801c8223) (w 0x1de20abc5290fb5 0x5ae37287c50312 0xbc1778a270569 0x7544b0828705ae)) (q (w 0x28040c0c0ff125e 0xb141254183832a 0x130428384bf097a 0x72e0a1835a8377) (w 0x1fbc45981270325 0x2143bc828f05b6 0x225a0e7c7650016 0x149406e81c50fde))) (q (q (w 0x2c04281cf0aba 0xa0c00541cf8eca 0x1b940b88075045a 0x49c19b85d10fd6) (w 0x23c2fd8315046a 0x920efc7790422 0xb4a0e7c2f9039e 0x7ce1478519005a)) (q (w 0x174419c825b0459 0x21440b780590fd6 0xc542fd8473024e 0xb4c0f980dd042e) (w 0x73c3bc828f0a32 0xbbc0ef8716839f 0x1b940e782db05d6 0x8841d141cf82d6))))) (q (q (q (q (w 0xb6c16741df83ce 0x171c2e8833705fa 0x79e0b8858f0fd6 0x86430f82f504e1) (w 0x85e1ef81e8840b 0x886244883f1039 0x7aa113c2191549 0xcec482829f06ee)) (q (w 0x8b62e8861b0672 0xca210ac2151395 0x10411785cd035a 0x6b60708489090e) (w 0xd741c885dd0451 0x186c43e83d307a2 0xcdc13381ad094a 0x5cc07081090676))) (q (q (w 0x176c2cb8129103a 0xf7c546845308a2 0x13640e38916835b 0x8b214ac26904ce) (w 0xce428385050456 0x1fac00185d1052a 0x1774315817106ba 0x8a41a0848908ce)) (q (w 0xf4c1e881e5094a 0x6b430186270c86 0xe1ef845308a2 0x6b632181c70a09) (w 0xb8c08487f50651 0x176c2cb83390676 0x16340b74109835a 0x5fc26c81350a0e)))) (q (q (q (w 0x4240d581af01be 0x1041a085cd0c56 0x1144244848b090e 0x20c03f83df08a6) (w 0x211c35441098006 0x2c42c841ab894a 0x37c0b740b1818e 0x38411740c78252)) (q (w 0x6be214802481c3 0x71e3b6813b0e9d 0x920f2c34f0af9 0x14b43a0422b84c6) (w 0xa9629680b6852b 0xac607c803b0561 0x187a162c39b06b5 0xf0404c42d9873a))) (q (q (w 0x117c2ea40a18142 0x3c1b0838c85d3 0x3e038806f046e 0x35c0078b930135) (w 0xba4158811f0246 0x1b6c36480f90076 0x1752007c1770baa 0xf2201dc6c90076)) (q (w 0x95e12b825903ee 0xf241df876309d5 0x284158812303ee 0x35c5c981ff046e) (w 0x175401d80f9023e 0x5dc364800f0db6 0x11ea007c5d508be 0x40a01dc401027e)))))) (q (q (q (q (q (w 0x1b6c007803b148e 0x2dc07d89bc8077 0x12c4294852d01e2 0x3c08182ad0286) (w 0x28601d86db0baa 0x32c15682490eed 0xec24b80a101ea 0xee36486db0baa)) (q (w 0x65c0b280d501a1 0xfc20b40a180d2 0xd2207cc497055a 0x31407c81630552) (w 0xe7c08180cb0802 0x1b6c2ea800f02ee 0x4fc08140c58d92 0x1b6c01d80c50286))) (q (q (w 0x195c1f4403b801e 0x3161a883bd0782 0xfaa07cc35107d5 0x454029411f877e) (w 0x24c0cb80a100b6 0x5dc0e183eb077a 0x1b2436d80690baa 0x3c08f80f50206)) (q (w 0xfa2029c5d506fa 0xfac1a880c50182 0x5dc0298443009e 0x3c1b486db0baa) (w 0x14e01d82e906fa 0x24e29683f70881 0x9b404b8ad7114d 0x94c17b81e0812f)))) (q (q (q (w 0xfac0b083bf00be 0x26401e803f022a 0x17540bb8087012e 0x31636486db00d2) (w 0x174419a82bb058d 0x163c3f582630b8e 0x17c2ca411f86e2 0x47c062802480bf)) (q (w 0x5ac2dd81890f82 0x2e8c2178055006e 0x25f405b8b7f0076 0x26dc00781030baa) (w 0xba4220844501ba 0x25f405b809300a6 0x1562ea805305d2 0xba402a80f50889))) (q (q (w 0x110a029c5d500a6 0x8dc1de81610182 0x5dc3d88777012a 0x175417480cb01ea) (w 0x38a02ac6c90db6 0xec1f4844301f6 0x8dc1da83bf090a 0x14c2ea837d06d2)) (q (w 0x24e174800f00aa 0x8dc02b83bf0909 0x25c04c803f022a 0xdc40ba802500ea) (w 0x12245ca86170b2e 0x2e8c4db817702d6 0x1b3c0e3876f16fe 0x154081806900a6))))) (q (q (q (q (w 0x175436486db001e 0x111406e803b02b6 0x24c174844107da 0x25f405b89b7016a) (w 0x10bc2ea82e90126 0x14e01d82e90126 0x14e029834d01f1 0xa9202ac0f50581)) (q (w 0x105c02bc5c901f6 0x56c56e834b007e 0x117c36486db001e 0x15a049c1770baa) (w 0x1ddc2034057801e 0x3d40658459132a 0x1b2436d800f00ae 0x2bba02bc5d508be))) (q (q (w 0x116422182370182 0x15a04ac0f50196 0x14c405b40578076 0x544050409781f6) (w 0xda41c180a30136 0x40c0348097088a 0x3c049805700aa 0x3c436486db0076)) (q (w 0x5dc02985d508be 0x5411884ea80ab 0xf4060815f055e 0x5dc3d884430242) (w 0xedc22f80cb01ea 0x116411b80710786 0x24e22e877680af 0x24c02b845f0129)))) (q (q (q (w 0x1b2406580f502ee 0x46c26340578db6 0x3ec4be82f103da 0x15c29680b70127) (w 0x25e01d815b012b 0x5dc0b081a100bd 0x15c081806900aa 0x25c36486db001e)) (q (w 0x16c2ca405f812a 0x5dc08a809b00ba 0x40c034805500a6 0x254364800f00ae) (w 0x48a02dc6db00be 0x17601e80a303ee 0x34411e8373013d 0xd7c11b805d0026))) (q (q (w 0x14c0bb805b088a 0x15c081806900aa 0x35404b86c9001e 0x15636d805f01ae) (w 0x4c11b82390165 0x26c04f803d007e 0x35c02a83d702a2 0x1a404b805f01aa)) (q (w 0x5dc36d86c90206 0x15c029803b001e 0x2fa01dc5d508be 0x40c1e7813d0196) (w 0x1b6c2ea803b001e 0x2dc0308130807f 0x1b6c01f81410846 0xcac0af403f8076))))))) (q (q (q (q (q (q (w 0xa5c188405381aa 0x40c0a0820f16e2 0x6f4037832d04fe 0x175401d800f02ee) (w 0x15601f86c90db6 0xba415280fb09f9 0x14c009803f0d92 0xec2ea86db0282)) (q (w 0x232009c05502ee 0x5401e811d03ee 0x3d4065805302c2 0x5dc0098103027a) (w 0x1b6c2ea803b001e 0x33a009c0550d92 0xf411b80150512 0x4f407a80cb0eee))) (q (q (w 0x1c40818249082e 0x1b2402a801300d2 0x3c0bb85d50db6 0x374404400f8076) (w 0xee3cc80248027 0xce201ec9250049 0x664012403f8632 0x4e4196828a80a7)) (q (w 0x15e150802480ab 0x186202dc7f90f59 0x14b439f405d801a 0x1a612b89ca80bf) (w 0x1992037c2f10d29 0x1a2038c433086e 0x2c12034c1d7042a 0xf34263408d81ba)))) (q (q (q (w 0xb1c16d80bc812b 0x1fd42c785c70a4e 0x23609d831d011a 0x3bc04bc04f0039) (w 0x21bc444409981ba 0x8b4283409b80d2 0xeb42f0409f87be 0xc6418b809f06f6)) (q (w 0x121c44e85d1015a 0x267c48a85930fd6 0x4ec15c84bb0fea 0x37403440a187be) (w 0x25403440a380ea 0x1244252409583ae 0x1041d940b387b2 0x2cc1718565016b))) (q (q (w 0xab452386ec817b 0x266c221835f0802 0x9ec1ad40bf888a 0x18e404f40c5948e) (w 0x32e0de82ec813f 0x3341c786031405 0x1d6c58f826309da 0x27a067c3df0dde)) (q (w 0xcca01fc5d1007e 0xb344c7860d116a 0x1940278195051a 0x11f4162823e813f) (w 0x10fc2d940d18286 0x75c04e8aa681ab 0x21413180cc813b 0x120c18d40d7804a))))) (q (q (q (q (w 0x1b044fb8039162a 0xf7c38687cb001a 0xa32071c08503d2 0x5ca07cc1a70352) (w 0x91c38640eb81d6 0x3941634115833a 0x174c2e2884510ce 0x95a072c31d0ba2)) (q (w 0x75449782d7050e 0x2140dd411b81fe 0x46c012411d84c6 0x486143857a823f) (w 0x692091c4e10235 0x120c21a413195fa 0x4e64828a4d0892 0xa741338269000d))) (q (q (w 0x174416388431596 0xcfc2c787eb0b8e 0x4ec18e85270fea 0x4fe2b48808800f) (w 0x63c42180ab03bd 0x171c2e882c705fe 0x4ec18e858f0fd6 0x54604480248157)) (q (w 0xad20adc31b02e1 0xb4c16b82870392 0x16e457980cc82bf 0x1f0418e818482c3) (w 0x1e3c02d86790f8a 0x99458541638eb2 0x26c12d801700ea 0x25441680dd14ba)))) (q (q (q (w 0x14b442f409583ae 0x5ae16782fc82cb 0xdec1f8827d0161 0xc841178345018e) (w 0x6ac08484870416 0xc228807f0106 0x8341bf400388a6 0x234141811880ff)) (q (w 0xf7c3ef8761063a 0xc7407280ac8163 0x1e5c3a9879b083e 0x2c633080b1018f) (w 0xc740468b890159 0x1e3c3d687c50f82 0x10434640e58eb2 0xf6c12d837b00de))) (q (q (w 0x1be377875b0a0e 0x18bc084c2690675 0x12ec037837703d6 0x1be05683250dde) (w 0x1a5412882eb00fd 0x134c26e850704b6 0x1d41b1407f83ae 0x20b421483570136)) (q (w 0xa8c06b806f00fe 0x18742ed889d10ce 0x122425286270c42 0x1bbc3ab87650ec2) (w 0x234141406f8eb6 0x1fe3da87df0442 0x24e13b8adf0125 0x28e48a80a311fd)))))) (q (q (q (q (q (w 0x112400180930d41 0x2343e987150146 0xe09d842d0976 0x1c9c3f58715007d) (w 0xc01282630e46 0x20c0b940038976 0x35e09b838101be 0x10406b84cb1609)) (q (w 0x1ebc38180930d2e 0xdbc1c240418892 0x98c01081870cd6 0x12940598041004a) (w 0x1fac43e88371002 0xc7405685d10bb2 0xc38187af0f72 0x1e32001c06f00fe))) (q (q (w 0xc0c64041818e 0xe07280b10082 0x18c2020c52d0e99 0x12430d8443108a) (w 0x14b400e84a501ba 0x4ec1408489014e 0x594325804100be 0x1d4a001c003052a)) (q (w 0x106418440418856 0x17e3ef808d004a 0x2b4037c2910ba5 0x17c1ef879b063a) (w 0x20b203fc6610082 0x194363802509a6 0xc94103837b11ca 0x219c05681290546)))) (q (q (q (w 0x18742ed85b90b2e 0x178425285ab0c4e 0x1d8424480010b42 0x1d6c37787650ea6) (w 0x82a000c2b90976 0x267c35087d308a6 0x37407d80a7122a 0x12ec29a804f0276)) (q (w 0x1c9a049c42d0572 0xa0a046c08d0456 0x7421980710146 0x1f4c38a80930142) (w 0x17c09d808d0f36 0x1341a040018002 0x4cc0b7404d8bca 0x113421980830452))) (q (q (w 0x123c02685a100fa 0x20dc40084a50166 0x17642ed87eb10fa 0x1ed418e80ad0ba2) (w 0x1c0c3d7878d0f72 0x39403f80010eae 0x600184bb0572 0xafc483860f031d)) (q (w 0x2bc40f87f50796 0x13609d83df0fbe 0x17e05780990fe9 0x104026879b0276) (w 0x422026c85f0cc2 0x89421e407185be 0xd941a2862d0362 0x3aa03ec1350546))))) (q (q (q (q (w 0x2644cf407f8106 0x4a4038807f00fa 0x176c2cb889d10ce 0x129431386210c3a) (w 0x1d4c3b087350912 0x12ec3ad86ef0eca 0x374140809680e3 0x29a03ec1c10e9a)) (q (w 0x214203fc047057e 0x8dc20183b90432 0x19418f84790bda 0x112416180250306) (w 0x26403f813b122a 0x1f7c3cd807f10c6 0x134038807d00fe 0x263c2018298809b))) (q (q (w 0x8dc1dc82190e0a 0xc7c027819508f2 0x1ed4161802500ca 0x1343c689fd0e7e) (w 0x1d02026c0010006 0x1eb402d87c500be 0xc000804d0eb2 0xe294875e8003)) (q (w 0x1eca026c2eb0751 0x3f4160405b8a52 0x1c61b5836880bf 0x29c009c8370025) (w 0x12243eb83df149a 0xc09d8157063a 0x402d80010b4e 0x189c2cb82dc80b7)))) (q (q (q (w 0x1b1a03ec61b10fa 0x8642a5801f09a6 0x1d742e1830b05d6 0x1d43148a4b0236) (w 0x186c0fd807d0cde 0x57a03fc761149a 0x5cc1c780dd0862 0x81417d408387a2)) (q (w 0x132c0af408d824e 0x292c397839d011a 0x46c33785c30c52 0x151c041807500f2) (w 0x165c43e807f0526 0x122452686270c36 0x6ea03fc7610eca 0x1d4c58f808384c6))) (q (q (w 0x17c03f408d8ec2 0x104046802505ce 0x170a03fc75f0ea6 0xf2c08d8255022e) (w 0xf7c3ef830900ea 0x42a046c13b02f6 0x17fc27583d309de 0x19542c9838f113a)) (q (w 0x6b2049c13b103e 0x267c22984510b2e 0x37435087f5122a 0x1bfc0af85a30632) (w 0x292c00f8aa114c6 0x24c03a82b70c52 0x60c2e182190406 0x24e3ed87df0276)))))))) (q (q (q (q (q (q (q (w 0x1224148861d0949 0x17c0468093063a 0x170c10c801e811b 0x1d42e9811b1086) (w 0x1e6c18e83090522 0x23602f808d0f2e 0xf7c13181bb007d 0xc242da8af30fbe)) (q (w 0x1c8c04285930fd6 0xc7403788428127 0x24c3cb82630f36 0x2cda037c08d004a) (w 0x1fc037801d0502 0x1c12037c05b0002 0xb6c27784f70a7e 0x210c0c7855504b6))) (q (q (w 0x189c30e85db10ce 0x19aa03fc31d149a 0x134c10c8087003e 0xbac0af854b167e) (w 0x7ba046c1bd0616 0x17fc2fb83d306b2 0x5cc1598593072e 0x18a452583c48127)) (q (w 0x2340498075012f 0xc743d7812b0cee 0x8240708696811b 0x1c8403e83e3120a) (w 0x1c0c04680dd02da 0x24e09b87b50f5e 0x165c43e80d7070d 0x241434b86270c36)))) (q (q (q (w 0x4dc049844908be 0x24e3da87af0e06 0x23409f8045167d 0x1c2046c31d02de) (w 0x18041f18355125e 0x1114404844306ae 0x1ebc3d9808d01ba 0x1fc2478491063a)) (q (w 0x1c63dc878d00be 0x112448280131229 0x19843d9809300e2 0x1fc2478491063a) (w 0x1ee43c687b500be 0x80c0c087048027 0x1d5c03d805f0026 0x1e343da811d004a))) (q (q (w 0x16c03787b30cc2 0xbac0af40138002 0x1d43148a4b156a 0x2ac339881d004a) (w 0x1f140b1800701ba 0x1d6415c87c10a52 0x1e3c3dd80010f7e 0x2c4a003c0130f5a)) (q (w 0x2e92009c0070002 0x280418e84890522 0x198c57689e313d2 0x279400380010026) (w 0xa4a003c001000e 0x76c57840138732 0x144c30f82ec80b7 0x3543788925073e))))) (q (q (q (q (w 0x1be20081d7021e 0xe3c22489c30591 0x189c1e88801094a 0x9413180cd0c06) (w 0x1bbc3ad821700de 0x3f4098406f8ec2 0x43c034809b1112 0x1bc03a8b1f004a)) (q (w 0x1c02087530eca 0x3b43ae4041831a 0x15b40678585004a 0x10404f875300ca) (w 0x1b02020c0070ec2 0xab4008406f82b6 0x2cd40ac40118906 0x15240b5407193ee))) (q (q (w 0x270c0b8858f0b8e 0x31402e82ab024e 0x136c008807101a2 0x92008c7df063a) (w 0x4403a80850136 0x254c23f4011898a 0x170c1cf88b500ff 0x46006801112f2)) (q (w 0x151404e80cb1615 0x190a046c4dd021e 0x19ac28387d302c2 0x232049c08504c6) (w 0xf7c049802503ae 0x26a008c4d30022 0x43c4168619010e 0x1fac28f8090813f)))) (q (q (q (w 0x3741658a310a96 0x116c1af89bd099e 0x291c048c483055a 0x204042869d00e2) (w 0x1f7c30c809f004a 0xf7c1ee800d0f96 0x252050c05b02f6 0xdac048409f813e)) (q (w 0x1a740388a470396 0x27c0128081010a 0x1f2c3ef8619073e 0x7a2006c05b001a) (w 0x10a404d80d500ea 0x8a2038c1d7105a 0xe9c1cb84130be6 0xf4440084a506da))) (q (q (w 0x180c3138045030e 0x12b420081610b86 0x2141318093042e 0x2840068071004a) (w 0x104232801100b6 0x2cd4037400d800e 0x463e5870d13ee 0x249a006c00d0319)) (q (w 0x2e3a009c8710026 0xab4022c5530a1a 0x3144fa406f8906 0xf9c2a04071824e) (w 0x8bc2a98025070a 0x9f4034817f03ca 0x12c06e801b0a1a 0xbfc0b782fd00ea)))))) (q (q (q (q (q (w 0x197c037807102e2 0x1e4415c84d309b6 0x17143f5842d0df6 0x22742e988670ba2) (w 0x1e6c18e80ad0bae 0x133c165854a8037 0x116c1af89bd0a3e 0x1e6c241806f0aa6)) (q (w 0x291c59980448097 0x16c02580130b86 0x174c2e288670036 0x1e6c18e80ad0ba2) (w 0x1c006818d0f2e 0xcc31b400d8082 0x170c0ed860d03fa 0x44c2c2817d073e))) (q (q (w 0x3400dc0650ada 0x116c03e400d800e 0xf7c24182ad149a 0x106177853c8067) (w 0x10340878afd0be1 0x34294800703f2 0x4dc1d38396808b 0x5c450185f9149a)) (q (w 0x1fac43e80210c4e 0x214131803f02c2 0x1f1c3848045004a 0xc23285290fae) (w 0x342d28007001a 0x19ba001c00d0b4e 0x85c03a8079012e 0x14bc00e8307084e)))) (q (q (q (w 0xaaa022c75f0ec2 0x79a025c3790c8a 0x50c02e82ab03aa 0x1f7c18e804b024e) (w 0x1c18382170022 0x191414d40118006 0x89c27780a48097 0xa6c025817b0d02)) (q (w 0x1a603a8123012e 0x17c213801100f2 0x340018045060e 0x7c3264011800e) (w 0xb443878219044e 0x109c175828702be 0x2cdc18e80970c52 0x57403a80790cf6))) (q (q (w 0x744ee852f07be 0xc00680450022 0x85c3b04011800e 0x2143af8155060e) (w 0xf541ab848c808b 0xe3c06e80ff0836 0xc1c240837911ce 0x17bc1c78abc80df)) (q (w 0x54c223849706ae 0x38c0a1805d0556 0x49c0b885930bfe 0x17c064821700de) (w 0x1160228085060e 0x2140ae83df13b9 0x440128045003a 0x460038003001a))))) (q (q (q (q (w 0xde407f86450df9 0x92022c12713ea 0x1bf412d805d8476 0x174407f83391596) (w 0x1140b887eb027e 0x1d4c3cd831d0f2e 0x11602f804480e3 0x5ec06e8b33133d)) (q (w 0x48c04b89950096 0x12e03a805f060e 0x374139833d1329 0x15a42e2816f05fa) (w 0x9456582430ba2 0xc7403880450096 0x17c21387970f36 0x1e540aa8753060e))) (q (q (w 0x1c00680030022 0x2742a388708007 0x25404d80870e0e 0x43c0eb808d099a) (w 0x1ae2006c003000e 0x2c5406e8127050a 0x945628a3102e2 0x2b42e887eb001a)) (q (w 0x1c3e087c5063a 0x634001878f0eb2 0x273a006c0030c22 0x89c01c849f05b2) (w 0x48c38386450476 0x46064805f060e 0x2b1403783af1595 0x1f1418e8011004a)))) (q (q (q (w 0x6c3c7875900be 0x6c3df81550f82 0xe0038003001a 0xfa006c40d0221) (w 0x692008c26b03f6 0x96410c84e51676 0x24ec220807511da 0x13ea01cc2170886)) (q (w 0x208c0d4822703ba 0x179a01fc23709b6 0x1aac2758627025a 0x120c10e83c3149a) (w 0x22f419f40458e76 0x66c06e80310112 0x89a018c127017e 0x1aac0a5883109de))) (q (q (w 0xe64022847f0062 0xe420083f5007e 0x44336874d063a 0x1bac024874910be) (w 0xc625d87350e76 0x29341bb848f0009 0x1f4011885909e2 0x21404982630ace)) (q (w 0x1ca002c31d085a 0x239c02182ad07d6 0x1d405c80f508fa 0x170c20082170886) (w 0x25dc28084d115fa 0x19b400280250062 0x1d343a4885f0022 0x1cec39a86eb0092))))))) (q (q (q (q (q (q (w 0x14b400184bb000e 0xc003800d031a 0xc1f08006800b 0x24dc30e400d800a) (w 0x120c1d88a4d0a3e 0x14ec097847c8023 0x134c3d48ad28047 0x10142e181d90c1a)) (q (w 0x1d2457e80110046 0x1d439a874d063a 0x740ae8821004a 0x14cc032873b10be) (w 0xc003800d003a 0xa44f8400d800a 0x12241ba87488023 0xc0a011c3ed0e9a))) (q (q (w 0xc605b8029801e 0x64201cc00f13e1 0x724012403f8802 0x11610680248087) (w 0x92025c1d90049 0x964012406f84a2 0x1ce0eb802480e3 0x92040c24f0049)) (q (w 0x90416a408784de 0x24626f80248113 0x92049c9510049 0x2864012409592b2) (w 0x26e4448024812f 0x252204fc56f0049 0x13dc01240a18482 0x29612081e28147)))) (q (q (q (w 0x92055c72f0049 0x41c01240af9236 0x2fe0a680248163 0x92062c80b0049) (w 0x2a1c01240c78a1e 0x32e11980248193 0x92066c26d0049 0x15401240cf88ae)) (q (w 0x34612081be80ab 0x9206ac2a70049 0x95c01240d7861a 0x236046802481bf) (w 0x92020c0410049 0x43c012409d813a 0x1a6034802481c3 0x72012c1230049))) (q (q (w 0x87c25240e3801e 0x1d6400286cc81cb 0x24c42ca40eb8e9e 0x3d60f8840a81db) (w 0x110207dc2630a05 0x26dc07540ff8986 0x42629580e2820f 0x1d62074c4ef01d1)) (q (w 0x2172085c74f001a 0x1084053876d019e 0xc0a087c76f0ef2 0xae401b852d019e) (w 0x26415c810f0002 0xdc29685bb0216 0x2174033876c8003 0x1dbc3bc8421014e))))) (q (q (q (q (w 0x1f04161878e80cf 0x42c0008067001a 0x19415c85bb0132 0x601480370a5a) (w 0xeea014c45f007d 0x166201bc6e5063a 0xbac04e403f85e2 0x26c427885b0792)) (q (w 0x1dca020c0730082 0x143a040678a52 0x1600087370d96 0x19e002808b00cd) (w 0xf4c1ab808d035d 0x1042e8807510fa 0x1b7c0708073015a 0xf7c18e85291692))) (q (q (w 0x1b4c37086d90dca 0x19c00280eb0006 0x1c00680108083 0x439b86cb0e82) (w 0x85c03c8068800f 0x7402f8307084e 0x1da436787750a5e 0x1c04587730ede)) (q (w 0x53c4ca400d8082 0x1d406e861b023e 0x122411080a7149a 0x1084006807b0eda) (w 0x1b3c3b4876f0ef2 0x1c3a7808b0eea 0x176c01b400d8082 0x109c313805d019a)))) (q (q (q (w 0x9418381390bd6 0x1b4c36689ed00be 0x2a9a008c5bb0dc2 0x96c16d80ab0146) (w 0x1ec393804700be 0xf7c00886d70686 0x1b8436c85bb0dca 0x1c00186cd0da6)) (q (w 0x291a006c00d0082 0x15e458a40118066 0x170c0088009142e 0x463b786cf0eea) (w 0x49c09681d30d5d 0x444e1844911fe 0x14a43e787730802 0x1de4110876d03d2))) (q (q (w 0x1da43b7842113a6 0x3408380050d9e 0x1a8c52385ea8023 0x293424184930026) (w 0x1b5c269883700b6 0x1c9c33586df0bb2 0x1b942948b491086 0x1b8436c83df04c6)) (q (w 0x1400880030da6 0x85a002c00d020e 0x1de4110876d060e 0x10844e9815d003a) (w 0x1dd436787690ede 0x46002800d0e9e 0x176436b88370271 0x1b944f688430e4e)))))) (q (q (q (q (q (w 0x1b642dd83df04c6 0xc36686d30dc2 0x3400280070022 0x6c086855e8007) (w 0x14bc078400580ca 0xa003c00301c6 0x424001400d8d92 0xac24c83d68023)) (q (w 0x1ac109839d08c2 0x5f400281030716 0x7442c2803f078e 0x5dc2af801b00ca) (w 0x1b6c00882f1001e 0x3400385d5092a 0x60008003016e 0x322001c0b30169))) (q (q (w 0x27c2002c001081a 0x138c02980c709c2 0x27c4f840078002 0x138c00381470b86) (w 0x170a003c001000a 0x15fc05f823500a2 0x324206851d0bf6 0x4419800709c6)) (q (w 0x361088000800f 0x2008c21b0001 0x52400040139066 0x960a380008037) (w 0x2019c1450001 0x4f400040378282 0x1061878000807f 0x2023c3130001)))) (q (q (q (w 0x9e4000405b851e 0x17e4c8800080bb 0x2033c9a50001 0x246400040698112) (w 0x1e626b800080d7 0x203dc0910001 0x34c00040898b82 0x2465108000811b)) (q (w 0x204cc3530001 0x1474000409b94f6 0x27e2928000813b 0x2047c08f0001) (w 0x15fc00040a38aee 0x2ae2c18000814f 0x2052c0a50001 0x263400040ad96be))) (q (q (w 0x2d653c80008167 0x205bc6070001 0x36400040af815e 0x31e0fa8000817f) (w 0x2058c0b10001 0xffc000403b8076 0x2e0058000819b 0x2067c1670001)) (q (w 0x9c00040d3824a 0xb60168000804f 0x206cc6230001 0x31400040e1872a) (w 0x38e1f78000818b 0x2064c0c90001 0x154400040eb84c2 0x32e065800081e3))))) (q (q (q (q (w 0x2081c8dd0001 0x15c000410787fa 0x42e5a9800080af 0x202ac0550001) (w 0x2a4000405180a2 0x4360d180008153 0x206ac0d50001 0x1dc000405380a6)) (q (w 0x35e06b800080ef 0x2030c0610001 0x73c00040db81b6 0xd601a8000821f) (w 0x34a000c1f30001 0x14a021c2ef0086 0x5bc0b9812700ea 0x2fc1f1872080a7))) (q (q (w 0x44606e812702da 0xfb406a88c90111 0x4440b8846d00ea 0x186c2cb884500a6) (w 0xf7c24484a50c4e 0x27c44f18a010cc6 0x1c00280c913d2 0xe64f2803913fe)) (q (w 0x2041bf82eb01a5 0x7a022c043008a 0x5c419c801f80ea 0x165c30a86d70eda) (w 0x2934313861d0bb6 0x2409383151146 0x2fc04e80a9021e 0x2c402d800b0026)))) (q (q (q (w 0x14e01c8005000e 0x163c19c801f12bd 0x49c18a86150ba6 0x274054810f0012) (w 0x2c402d8013017e 0x14c36c87ad0ede 0x7e01c8005000e 0x3c404b80b300a9)) (q (w 0x7c00785d50db6 0xe4021800500b6 0x21c0494005800e 0xfc01b85c2800f) (w 0x21c507803a801f 0x304223401f8126 0xc040c640378172 0x36402380bb0186))) (q (q (w 0xe600980050206 0x1dc06c80d70569 0xe601c8013017e 0x1bc47684470319) (w 0x1ec061898f1302 0x4c06480bf015e 0xe600981030072 0x6c05b81b30661)) (q (w 0x6d201dc033004a 0xee01d80250036 0x25447680370319 0x7c531823500de) (w 0xe400280c9016e 0x8c07f401f8026 0x1cec3a0801d0a96 0x14b429580490e7e))))))))) (q (q (q (q (q (q (w 0x49c06480c50122 0x1401c803b003e 0x8d405b401f8026 0xbc01e8271002e) (w 0x12c038806f02a2 0x1dc00382b4802f 0x7c05f86db0d92 0x1e0028013002e)) (q (w 0x5c00f800f0db5 0x1c007c0050026 0x4c0078102800f 0x1e0028057000e) (w 0x2fc05780991301 0x37c022806f0086 0x1403980d305d6 0x16b45a4400f800e))) (q (q (w 0x175403a81930bd6 0x22c05480c7007e 0x96c17882db0086 0x164093804500de) (w 0x34c17580df001e 0x4e002800700e6 0x17ac01780eb035d 0x5e40c982750196)) (q (w 0x3c09380590026 0x1d417882db0116 0x37c022806f04b6 0x1c03980d305d6) (w 0x4543794005800a 0x1ffc0b44007833e 0x205430485d109a6 0x44275400f84c6)))) (q (q (q (w 0xe3c1974013873e 0x120c05a86aa802f 0x280c5268493071e 0x1d0400fc6270c06) (w 0x1d0c13181610e9a 0x1fac4af40238e6e 0x7343a0402f8ba2 0x58431380230e7e)) (q (w 0x1d343a1873704c6 0x2084002873b0e92 0x8e29686cb000a 0x4c020823d139d) (w 0x4e02f801b0022 0xc9c2e1802501a1 0x8c009818d000a 0x2b431287208037))) (q (q (w 0x1f41c4854701ba 0x1de43b681cd0912 0x2982012c3df010a 0x92c06685b71146) (w 0x170c0e281d1021a 0x3c16d80ad01a6 0x2141ef802504c6 0x1aa007c327000a)) (q (w 0x110c00684c90182 0x15c42a38015088a 0x3f404680ad009a 0x5619385c30216) (w 0x9618a80670315 0x219c23580170aa9 0x17442e9850b108a 0x107c0128acb0e26))))) (q (q (q (q (w 0x1e6c3b487f30f1a 0x540088005001e 0xbbc0e880d2801f 0x1dbc01783aa802f) (w 0x3c3e28ac50f5a 0x334004801b000a 0x8c00a8011002e 0x1dd45718158801f)) (q (w 0x334451800f0832 0x6c00280150022 0x3e0c68023002e 0x1b5c08288390399) (w 0x1b940088013019a 0x8c0028017002a 0x3c36986d90dc2 0x24ea007c00f1692))) (q (q (w 0xee414983a108ee 0x1440be800d00d6 0x36c2e180cf020e 0x1400780a5081a) (w 0x3e00785a50046 0x97c05e8659066d 0x174430d800304ba 0x12bc07d87ca8027)) (q (w 0xbc40694015895a 0x3e084800e802f 0x19402780e10201 0x49c013401b832a) (w 0x14518817101ba 0x14042800f0016 0x18a011c00f0016 0x1dbc3b4868f0842)))) (q (q (q (w 0x22442998820804b 0x9e073801d04c6 0xe4c44887eb0025 0x1f2c38687df0e92) (w 0x10643e087970d3a 0x4e073801d004e 0xa7c44e80e905ed 0x164c0ce82010446)) (q (w 0x28c456c82e5105e 0x98c25d800f010a 0xb8439d4027800a 0x9c27c402f8d26) (w 0x140128013005e 0x6c073801d0b76 0xa009c5d5001e 0x28044f28b290042))) (q (q (w 0x20dc2e8826313c6 0x544ff88150bb2 0x175c3ff889d000e 0x4c4f088150ba2) (w 0x3c01a85d5000a 0x1d1c42f81ba8007 0x98c04282bd13ca 0xbc002800f006a)) (q (w 0x1a1417086ca8037 0x4c00189e10036 0xe00989f10baa 0x27c000810d0055) (w 0x19403680a31272 0x1db2009c00f00b6 0x1dac01a8139039a 0x8c3f5861b0a5e)))))) (q (q (q (q (q (w 0x2c367876f0ee6 0xc009800f021e 0x804054401b8baa 0x6dc0e28331049a) (w 0x1a404f80010372 0xb2010c005001e 0x9340e2805d00a2 0xc5404e808f0402)) (q (w 0x174401082db066e 0x8c2c987eb0b6a 0x14007800b010a 0x6437040218026) (w 0x14007800b089e 0xd9c22484348047 0xd457280190906 0x2c00280230daa))) (q (q (w 0x2e36c8685001e 0x98c05482010b61 0x71418a86e10662 0x27c00081b9036e) (w 0x8400582db00d2 0x1400785d50036 0xdfa000c0030026 0x340d282371502)) (q (w 0x1e405584150732 0x194030807f00d6 0x13742794003801e 0x34191837f0696) (w 0x184076806500f2 0x285c1c4400b80ca 0x26c07c40198ed2 0x412283070052)))) (q (q (q (w 0x864f8801b801e 0x27e200cc0190ee9 0x1f8c59a8acf01ca 0x9c3cd40238fbe) (w 0x18cc00a80230756 0x1f1200ac0050032 0x543b787c10756 0x16d42e8861b000e)) (q (w 0x164c3f58587113a 0x14077865d0b1e 0x58400f40078012 0x1cec410874d04c6) (w 0x1d0c39b87410e92 0xc0938033000e 0x74002800f0b76 0x170a001c0210036))) (q (q (w 0x16c000820901ee 0xc05380e3001e 0xb0c4f14003801e 0x3c01a80051606) (w 0x1d1c42f8082800f 0x1c39b873b1042 0x14007803513ca 0x3842e1400793fe)) (q (w 0x2c0078065032a 0xe001800f00c2 0xe001800713e1 0x6e40db80a90661) (w 0x3dc01680a1021a 0x824178801701e6 0x3c02d8001000a 0xc4001c0030026))))) (q (w 0x3cc07b81a4800b 0x48407a40078002 0x34003805d05a6 0x3c02d80a90022) (w 0xc36d80050002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h79 h97 h103 h112 h117 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2554808 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1023,Z2103,Z3686⟩,⟨Z317,Z1260,(R (R Z2328 u111 111) u125 125),(R Z3917 u126 126)⟩,⟨(R Z559 u79 79),(R (R Z1473 u31 31) u61 61),(R (R Z2880 u55 55) u64 64),Z3996⟩,⟨Z783,(R u98 Z1828 98),Z3434,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z102 1),(R u18 Z1077 18),(R u98 Z2152 98),Z3761⟩,⟨Z404,(R u18 Z1302 18),(R (R Z2456 u47 47) u64 64),(R Z3939 u126 126)⟩,⟨Z614,Z1510,(R Z2989 u60 60),(R Z4022 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1900 u97 97) u103 103),Z3495,Z4116⟩⟩,⟨⟨(R Z190 u66 66),Z1129,(R (R Z2217 u111 111) u123 123),Z3831⟩,⟨(R u65 Z450 65),(R u59 Z1357 59),(R u59 Z2614 59),(R Z3957 u120 120)⟩,⟨Z652,(R u34 (R u1 Z1668 1) 34),(R u124 Z3113 124),(R Z4041 u112 112)⟩,⟨(R u82 Z914 82),(R u98 Z1944 98),Z3579,(R (R Z4137 u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z1190,(R u124 Z2265 124),Z3878⟩,⟨Z517,Z1400,(R Z2696 u120 120),(R (R Z3977 u79 79) u120 120)⟩,⟨Z719,Z1781,Z3325,(R Z4061 u120 120)⟩,⟨Z967,Z2020,Z3633,(R Z4166 u126 126)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1051,(R Z2112 u97 97),Z3725⟩,⟨Z332,Z1267,Z2332,Z3922⟩,⟨Z575,(R Z1494 u95 95),Z2912,Z4005⟩,⟨Z787,(R u98 Z1839 98),Z3456,(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1089 18),(R u98 Z2161 98),Z3793⟩,⟨(R u1 Z417 1),(R u82 Z1319 82),(R u117 Z2525 117),Z3943⟩,⟨Z619,Z1525,(R u63 (R u59 Z3029 59) 63),Z4026⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1911 34),Z3517,Z4121⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1153 u31 31) u55 55),Z2223,Z3849⟩,⟨(R Z484 u2 2),Z1370,Z2636,(R Z3963 u79 79)⟩,⟨Z664,(R u34 (R Z1729 u2 2) 34),(R u124 Z3117 124),(R Z4046 u120 120)⟩,⟨Z948,Z1955,Z3595,Z4142⟩⟩,⟨⟨Z275,Z1200,Z2294,(R Z3897 u79 79)⟩,⟨Z525,Z1423,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3982⟩,⟨Z723,(R (R Z1795 u97 97) u103 103),Z3337,(R (R Z4067 u96 96) u103 103)⟩,⟨(R u18 Z983 18),Z2031,Z3641,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u117 Z1058 117),(R u34 Z2119 34),Z3735⟩,⟨Z377,Z1277,Z2343,Z3926⟩,⟨Z588,(R Z1498 u125 125),(R u59 Z2928 59),Z4011⟩,⟨Z793,Z1854,Z3463,(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1107 82),(R u59 Z2178 59),Z3813⟩,⟨Z429,(R u82 Z1328 82),(R u34 (R u18 Z2561 18) 34),Z3947⟩,⟨Z628,(R (R Z1552 u96 96) u126 126),(R u63 (R u59 Z3036 59) 63),Z4031⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),Z3536,Z4126⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1177 u95 95) u119 119),Z2236,Z3855⟩,⟨Z491,(R (R Z1389 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),(R Z3967 u79 79)⟩,⟨(R Z670 u79 79),(R u98 Z1739 98),(R (R Z3199 u61 61) u64 64),Z4051⟩,⟨Z952,(R (R Z1982 u47 47) u55 55),Z3614,Z4148⟩⟩,⟨⟨Z288,(R (R Z1234 u96 96) u120 120),(R (R Z2302 u47 47) u61 61),(R Z3903 u96 96)⟩,⟨Z536,(R u124 Z1430 124),Z2767,Z3986⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1803 34),Z3395,(R Z4072 u96 96)⟩,⟨(R u82 Z998 82),Z2083,Z3654,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u117 Z1065 117),(R u34 Z2137 34),Z3756⟩,⟨Z400,Z1286,(R (R Z2376 u112 112) u126 126),(R Z3931 u112 112)⟩,⟨Z595,Z1502,(R (R Z2960 u123 123) u125 125),Z4017⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u117 Z1886 117),Z3488,(R Z4111 u103 103)⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1115 82),Z2198,Z3826⟩,⟨(R u65 Z443 65),Z1341,(R u98 (R u82 Z2587 82) 98),(R Z3952 u112 112)⟩,⟨Z633,(R (R Z1630 u31 31) u64 64),(R u128 (R u124 Z3109 124) 128),Z4036⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z3543,(R Z4132 u126 126)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1181 u95 95) u119 119),Z2253,Z3868⟩,⟨(R Z509 u66 66),(R (R Z1393 u95 95) u123 123),(R Z2671 u60 60),(R (R Z3972 u79 79) u112 112)⟩,⟨Z695,Z1752,Z3318,(R Z4056 u112 112)⟩,⟨Z962,Z2013,Z3618,Z4155⟩⟩,⟨⟨Z309,Z1247,(R (R Z2323 u111 111) u125 125),(R Z3909 u112 112)⟩,⟨Z547,Z1447,(R u117 Z2789 117),Z3991⟩,⟨Z778,(R u34 Z1814 34),Z3420,(R (R Z4078 u96 96) u126 126)⟩,⟨(R u82 Z1008 82),Z2094,Z3670,(R u82 Z1008 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1037,Z2106,Z3688⟩,⟨Z318,Z1262,Z2329,Z3918⟩,⟨(R Z560 u79 79),Z1479,(R (R Z2881 u55 55) u64 64),Z3997⟩,⟨Z784,(R u98 Z1829 98),Z3439,Z4091⟩⟩,⟨⟨(R u1 Z103 1),(R u18 Z1081 18),(R u98 Z2154 98),Z3762⟩,⟨Z405,(R u18 Z1303 18),(R (R Z2458 u47 47) u64 64),(R Z3940 u79 79)⟩,⟨Z616,Z1513,(R u124 Z2994 124),Z4023⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,Z3496,Z4117⟩⟩,⟨⟨(R Z191 u66 66),Z1132,(R (R Z2219 u111 111) u123 123),Z3832⟩,⟨(R u65 Z452 65),(R u59 Z1361 59),Z2623,Z3958⟩,⟨Z653,(R u34 Z1714 34),(R u128 (R u124 Z3114 124) 128),Z4042⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1948 98),Z3582,(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),Z1191,(R u124 Z2269 124),Z3879⟩,⟨Z518,Z1406,(R u117 Z2733 117),(R Z3978 u79 79)⟩,⟨Z720,Z1782,Z3327,Z4062⟩,⟨(R u18 Z972 18),Z2021,Z3635,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1052,(R Z2114 u97 97),Z3726⟩,⟨(R (R Z348 u79 79) u103 103),Z1268,Z2333,Z3923⟩,⟨Z585,(R (R Z1495 u95 95) u125 125),(R u59 Z2915 59),Z4006⟩,⟨Z789,(R u98 Z1841 98),Z3458,(R Z4103 u103 103)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1094 18),(R u98 Z2163 98),Z3794⟩,⟨(R u1 Z420 1),(R u82 Z1322 82),(R Z2538 u97 97),Z3944⟩,⟨Z620,Z1532,(R u63 (R u59 Z3030 59) 63),Z4027⟩,⟨(R u18 Z886 18),(R u34 Z1916 34),Z3519,(R Z4123 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1154 u31 31) u55 55),Z2224,Z3850⟩,⟨Z486,Z1375,(R (R Z2641 u119 119) u123 123),(R Z3964 u79 79)⟩,⟨(R Z665 u79 79),(R u98 Z1735 98),(R u124 (R Z3121 u123 123) 124),Z4047⟩,⟨Z949,Z1962,Z3596,(R Z4145 u120 120)⟩⟩,⟨⟨Z276,Z1202,(R (R Z2297 u47 47) u61 61),Z3900⟩,⟨Z529,(R u124 Z1424 124),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3983⟩,⟨Z726,Z1799,Z3339,(R Z4068 u96 96)⟩,⟨(R u18 Z985 18),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3642,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u117 Z1059 117),(R u34 Z2128 34),Z3738⟩,⟨Z378,Z1280,Z2345,(R Z3928 u103 103)⟩,⟨Z590,(R (R Z1499 u95 95) u125 125),Z2948,Z4012⟩,⟨Z796,Z1867,Z3464,(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1109 82),(R u59 Z2180 59),Z3816⟩,⟨(R u65 Z437 65),(R u82 Z1329 82),(R u98 (R u82 Z2577 82) 98),(R Z3949 u103 103)⟩,⟨Z630,Z1620,(R u63 (R u59 Z3037 59) 63),(R Z4033 u126 126)⟩,⟨(R u82 Z902 82),(R u34 Z1924 34),Z3538,Z4127⟩⟩,⟨⟨(R u65 Z225 65),(R Z1178 u119 119),Z2241,Z3857⟩,⟨Z492,(R (R Z1390 u95 95) u123 123),Z2647,(R (R Z3969 u79 79) u103 103)⟩,⟨Z671,(R u98 Z1740 98),(R (R Z3200 u61 61) u64 64),(R Z4053 u103 103)⟩,⟨Z953,(R (R Z1983 u47 47) u55 55),Z3615,(R Z4151 u126 126)⟩⟩,⟨⟨(R Z298 u66 66),Z1235,Z2307,(R Z3906 u103 103)⟩,⟨Z541,(R u124 Z1436 124),Z2768,(R Z3987 u96 96)⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1810 34),Z3399,(R Z4073 u96 96)⟩,⟨(R u82 Z999 82),Z2088,Z3661,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u117 Z1069 117),(R u98 Z2145 98),Z3758⟩,⟨Z401,Z1288,(R (R Z2378 u112 112) u126 126),Z3934⟩,⟨Z596,Z1503,(R (R Z2961 u123 123) u125 125),Z4018⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1887,Z3489,(R (R Z4113 u103 103) u126 126)⟩⟩,⟨⟨Z172,(R u82 Z1119 82),Z2200,Z3827⟩,⟨(R u65 Z446 65),(R u59 Z1345 59),Z2594,Z3953⟩,⟨Z634,(R (R Z1631 u31 31) u64 64),(R u128 (R u124 Z3110 124) 128),(R Z4038 u103 103)⟩,⟨(R u82 Z909 82),(R u98 Z1938 98),Z3553,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),Z1182,(R u124 Z2257 124),Z3873⟩,⟨(R Z510 u66 66),Z1394,(R u124 Z2681 124),(R Z3973 u79 79)⟩,⟨Z715,Z1753,Z3319,Z4057⟩,⟨Z963,Z2014,Z3619,(R Z4157 u126 126)⟩⟩,⟨⟨Z310,Z1248,(R Z2324 u111 111),Z3912⟩,⟨Z548,(R (R Z1469 u31 31) u61 61),(R (R Z2805 u120 120) u126 126),(R Z3993 u103 103)⟩,⟨Z779,Z1824,Z3422,(R Z4079 u103 103)⟩,⟨(R u82 Z1009 82),Z2096,Z3680,(R u82 Z1009 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z1046 u53 53),Z2109,Z3697⟩,⟨Z320,Z1264,Z2330,(R Z3919 u79 79)⟩,⟨Z565,Z1481,(R (R Z2883 u55 55) u64 64),Z3998⟩,⟨Z785,(R u98 Z1836 98),Z3451,(R Z4095 u120 120)⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1087 18),(R u98 Z2157 98),Z3763⟩,⟨Z406,(R u18 Z1306 18),(R (R Z2459 u47 47) u64 64),Z3941⟩,⟨Z617,Z1515,(R u124 Z2995 124),Z4024⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1906 34),Z3498,Z4118⟩⟩,⟨⟨Z194,Z1135,(R (R Z2221 u111 111) u123 123),Z3847⟩,⟨Z455,(R Z1362 u31 31),Z2624,(R Z3960 u126 126)⟩,⟨Z654,(R u34 Z1719 34),(R u128 (R u124 Z3115 124) 128),Z4043⟩,⟨Z917,(R u98 Z1949 98),Z3589,(R (R Z4140 u112 112) u126 126)⟩⟩,⟨⟨Z244,Z1192,Z2276,Z3881⟩,⟨Z519,Z1411,(R u117 Z2745 117),(R (R Z3980 u79 79) u126 126)⟩,⟨Z721,Z1792,Z3328,(R Z4064 u126 126)⟩,⟨(R u18 Z974 18),Z2025,Z3637,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u117 Z1053 117),(R Z2115 u97 97),Z3729⟩,⟨(R (R Z352 u79 79) u103 103),Z1273,Z2339,Z3924⟩,⟨Z586,(R (R Z1496 u95 95) u125 125),(R u59 Z2916 59),(R Z4009 u120 120)⟩,⟨Z790,Z1850,Z3460,(R Z4104 u103 103)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1095 18),Z2170,Z3799⟩,⟨(R u1 Z423 1),(R u82 Z1323 82),(R u34 (R u18 Z2557 18) 34),Z3945⟩,⟨Z621,Z1534,(R u63 (R u59 Z3031 59) 63),Z4028⟩,⟨(R u18 Z887 18),(R u34 Z1917 34),Z3521,(R Z4124 u112 112)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1155 u31 31) u55 55),Z2228,Z3852⟩,⟨Z488,Z1381,(R (R Z2642 u119 119) u123 123),(R Z3965 u79 79)⟩,⟨(R Z666 u79 79),(R u98 Z1736 98),Z3197,(R Z4049 u126 126)⟩,⟨Z950,Z1971,Z3604,(R Z4146 u120 120)⟩⟩,⟨⟨Z281,Z1211,(R (R Z2299 u47 47) u61 61),Z3901⟩,⟨Z530,Z1428,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3984⟩,⟨Z735,(R u34 Z1801 34),Z3341,(R Z4069 u96 96)⟩,⟨(R u18 Z986 18),Z2064,Z3644,(R u18 Z986 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1063,(R u34 Z2131 34),Z3739⟩,⟨Z392,Z1282,Z2362,Z3929⟩,⟨Z593,Z1500,Z2958,(R Z4015 u126 126)⟩,⟨Z797,(R Z1875 u53 53),Z3465,(R Z4108 u103 103)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1113 82),(R u59 Z2186 59),Z3817⟩,⟨(R u65 Z440 65),(R u82 Z1331 82),(R u98 (R u82 Z2583 82) 98),Z3950⟩,⟨Z631,(R (R Z1628 u31 31) u64 64),(R (R u59 Z3042 59) u60 60),Z4034⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),Z3540,(R Z4129 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1179 u95 95) u119 119),(R Z2247 u60 60),Z3861⟩,⟨Z497,(R Z1391 u123 123),Z2653,(R Z3970 u79 79)⟩,⟨Z690,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3201 u61 61) u64 64),Z4054⟩,⟨Z960,(R (R Z1984 u47 47) u55 55),Z3616,(R Z4152 u126 126)⟩⟩,⟨⟨Z300,Z1236,Z2311,Z3907⟩,⟨Z542,(R u124 Z1440 124),(R Z2776 u53 53),(R Z3988 u96 96)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1811 34),Z3405,(R (R Z4075 u96 96) u120 120)⟩,⟨(R u82 Z1000 82),Z2091,Z3663,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1070,(R u98 Z2148 98),Z3759⟩,⟨Z402,(R u18 Z1290 18),(R (R Z2379 u112 112) u126 126),(R Z3936 u120 120)⟩,⟨Z612,Z1504,(R (R Z2964 u123 123) u125 125),(R Z4019 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u117 Z1888 117),Z3491,Z4114⟩⟩,⟨⟨Z184,(R u82 Z1120 82),Z2205,Z3829⟩,⟨(R u65 Z447 65),(R u59 Z1350 59),(R u59 Z2602 59),Z3954⟩,⟨Z650,(R u34 (R u1 Z1663 1) 34),(R u124 Z3111 124),Z4039⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),Z3560,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),Z1184,Z2258,Z3874⟩,⟨Z512,Z1395,(R u124 Z2682 124),(R Z3974 u79 79)⟩,⟨Z716,Z1770,Z3321,Z4058⟩,⟨Z964,Z2016,Z3620,(R Z4162 u120 120)⟩⟩,⟨⟨Z314,Z1254,(R (R Z2325 u111 111) u125 125),(R Z3914 u120 120)⟩,⟨Z554,(R (R Z1470 u31 31) u61 61),Z2872,(R Z3994 u103 103)⟩,⟨Z780,(R u98 Z1826 98),Z3424,Z4081⟩,⟨(R u82 Z1011 82),Z2100,Z3682,(R u82 Z1011 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z1048 u53 53),(R Z2111 u97 97),Z3706⟩,⟨Z329,Z1265,Z2331,Z3921⟩,⟨Z573,Z1490,(R (R Z2884 u55 55) u64 64),(R Z4000 u112 112)⟩,⟨Z786,(R u98 Z1837 98),Z3452,Z4097⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1088 18),(R u98 Z2160 98),Z3764⟩,⟨(R u1 Z408 1),(R u82 Z1316 82),(R (R Z2460 u47 47) u64 64),Z3942⟩,⟨Z618,Z1516,(R Z3016 u126 126),(R Z4025 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),Z3500,(R Z4120 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1151 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3848⟩,⟨Z462,Z1369,Z2630,(R Z3962 u79 79)⟩,⟨Z663,(R u34 Z1720 34),(R u128 (R u124 Z3116 124) 128),Z4044⟩,⟨Z941,(R u98 Z1950 98),Z3591,Z4141⟩⟩,⟨⟨Z247,Z1197,Z2285,Z3896⟩,⟨Z522,(R Z1418 u60 60),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3981⟩,⟨Z722,(R (R Z1794 u97 97) u103 103),Z3335,(R Z4065 u96 96)⟩,⟨(R u18 Z981 18),Z2028,Z3639,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1057,Z2117,Z3733⟩,⟨Z361,Z1274,Z2341,(R Z3925 u96 96)⟩,⟨Z587,(R (R Z1497 u95 95) u125 125),Z2922,(R Z4010 u120 120)⟩,⟨Z791,Z1852,Z3462,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1103 82),(R u59 Z2173 59),Z3800⟩,⟨(R u1 Z424 1),(R u82 Z1325 82),(R u34 (R u18 Z2560 18) 34),(R Z3946 u96 96)⟩,⟨Z622,(R (R Z1548 u96 96) u126 126),(R u63 (R u59 Z3035 59) 63),(R Z4030 u120 120)⟩,⟨(R u18 Z890 18),(R u34 Z1918 34),Z3524,Z4125⟩⟩,⟨⟨(R u1 Z211 1),Z1167,Z2230,Z3854⟩,⟨Z489,(R Z1388 u95 95),(R (R Z2645 u119 119) u123 123),(R (R Z3966 u79 79) u96 96)⟩,⟨Z669,(R u98 Z1737 98),(R (R Z3198 u61 61) u64 64),(R Z4050 u96 96)⟩,⟨Z951,(R (R Z1979 u47 47) u55 55),Z3613,Z4147⟩⟩,⟨⟨Z287,Z1214,(R (R Z2300 u47 47) u61 61),Z3902⟩,⟨Z531,(R u124 Z1429 124),Z2753,Z3985⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1802 34),Z3352,(R (R Z4070 u96 96) u112 112)⟩,⟨(R u82 Z997 82),Z2070,Z3651,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u117 Z1064 117),(R u34 Z2132 34),Z3741⟩,⟨Z398,Z1285,Z2364,Z3930⟩,⟨Z594,Z1501,(R (R Z2959 u123 123) u125 125),(R Z4016 u126 126)⟩,⟨Z814,(R Z1877 u53 53),Z3467,(R (R Z4110 u103 103) u120 120)⟩⟩,⟨⟨Z150,(R u82 Z1114 82),(R u59 Z2190 59),Z3823⟩,⟨(R u65 Z441 65),(R u82 Z1332 82),(R u98 (R u82 Z2586 82) 98),Z3951⟩,⟨Z632,(R (R Z1629 u31 31) u64 64),(R u128 (R u124 Z3108 124) 128),(R Z4035 u96 96)⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),Z3542,Z4130⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1180 u95 95) u119 119),(R u124 Z2252 124),Z3866⟩,⟨Z498,(R (R Z1392 u95 95) u123 123),Z2666,(R Z3971 u79 79)⟩,⟨Z694,Z1746,Z3317,Z4055⟩,⟨Z961,Z2011,Z3617,(R Z4154 u120 120)⟩⟩,⟨⟨Z308,Z1242,Z2320,Z3908⟩,⟨Z546,(R Z1441 u96 96),(R Z2778 u53 53),Z3989⟩,⟨Z777,(R u34 Z1813 34),Z3417,(R Z4076 u96 96)⟩,⟨(R u82 Z1007 82),Z2093,Z3665,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1076,(R u98 Z2151 98),Z3760⟩,⟨Z403,(R u18 Z1299 18),(R (R Z2381 u112 112) u126 126),Z3937⟩,⟨Z613,Z1507,Z2965,Z4020⟩,⟨(R u18 (R u1 Z836 1) 18),(R u117 Z1898 117),Z3493,(R Z4115 u112 112)⟩⟩,⟨⟨Z185,(R u82 Z1121 82),Z2211,Z3830⟩,⟨(R u65 Z449 65),(R u59 Z1351 59),(R u59 Z2603 59),Z3955⟩,⟨Z651,(R u34 (R u1 Z1666 1) 34),(R u124 Z3112 124),Z4040⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),Z3572,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),Z1187,(R u124 Z2259 124),Z3875⟩,⟨Z513,Z1399,(R u124 Z2693 124),(R Z3975 u79 79)⟩,⟨Z718,Z1780,Z3323,Z4059⟩,⟨Z966,Z2019,Z3632,(R (R Z4164 u120 120) u126 126)⟩⟩,⟨⟨Z315,Z1259,(R (R Z2326 u111 111) u125 125),Z3915⟩,⟨Z558,(R (R Z1471 u31 31) u61 61),Z2875,Z3995⟩,⟨Z781,(R u98 Z1827 98),Z3427,Z4083⟩,⟨(R u82 Z1012 82),Z2102,Z3684,(R u82 Z1012 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
