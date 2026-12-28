import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2387203 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3228003) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1859747) (lf 15435874405) (lf 1859747) (lf 1859747)) (lf 11806492703664571351088) (lf 13208364209916567142438)) (node (node (lf 918828891648401546) (lf 15369109520) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315234859) (lf 12175256454401242972170) (lf 111225898279995991730552880)) (node (node (lf 86321931657363) (lf 11678277678) (lf 86321931657363) (lf 86321931657363)) (lf 106114751733905) (lf 102157552558725185994768402) (lf 3162371)) (node (node (lf 85232590957988797898440714) (lf 827450) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 66524279136281) (lf 977398781112287384) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 56628003282983) (lf 16107143280) (lf 56628003282983) (lf 56628003282983)) (lf 680003) (lf 66528037642281)) (node (node (lf 96216999387271) (lf 117657945423896) (lf 96216999387271) (lf 96216999387271)) (lf 26941189349391) (lf 15906513101) (lf 68727329415253)) (node (node (lf 47832447049751) (lf 1876003) (lf 47832447049751) (lf 47832447049751)) (lf 92487031319405306755432466) (lf 14832804051) (lf 3522833)) (node (node (lf 8117414157133615939732) (lf 12885835840) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184567) (lf 68725987057749) (lf 3440961))) (node (node (node (lf 900812294115631238) (lf 3506553) (lf 900812294115631238) (lf 900812294115631238)) (lf 8486322021408760414342) (lf 47834057990151) (lf 15906660523)) (node (node (lf 114909770817677) (lf 105563585773596) (lf 114909770817677) (lf 114909770817677)) (lf 96768768688270) (lf 100949364644900102929465414) (lf 13872528070710125068344)) (node (node (lf 48930482233367) (lf 11677491246) (lf 48930482233367) (lf 48930482233367)) (lf 16443154611) (lf 119311441748167) (lf 3490079)) (node (node (lf 35736342749213) (lf 786510) (lf 35736342749213) (lf 35736342749213)) (lf 33539064487963) (lf 6376087583) (lf 3359055))) (node (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (lf 15637749897) (lf 7047028745) (lf 7449927759)) (node (node (lf 3422773267) (lf 12214255646) (lf 3422773267) (lf 3422773267)) (lf 62126769446953) (lf 62128917192721) (lf 14020102025498824900668)) (node (node (lf 7969714099905612644488) (lf 117659958689846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107859607) (lf 53332287332377) (lf 3326251)) (node (node (lf 87045020344130017658339344) (lf 14362312790) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311925) (lf 1876069) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (node (lf 1384611) (lf 933989) (lf 1384611) (lf 1384611)) (lf 106115557171377) (lf 128108608413863)) (node (node (lf 25840603766799) (lf 136349106503696) (lf 25840603766799) (lf 25840603766799)) (lf 7315234829) (lf 5436448843) (lf 1085497268139327664)) (node (node (lf 954862087250813074) (lf 1335354) (lf 954862087250813074) (lf 954862087250813074)) (lf 8855301943827497320616) (lf 14228807826) (lf 3260675)) (node (node (lf 1286173) (lf 933946) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 51133398212635) (lf 3326265))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (lf 88859811084653856798556166) (lf 1679561) (lf 132506789404873)) (node (node (lf 95667109314694) (lf 15369175064) (lf 95667109314694) (lf 95667109314694)) (lf 25841409253391) (lf 15906480269) (lf 112434528969722038816768052)) (node (node (lf 100615582834835) (lf 15436374118) (lf 100615582834835) (lf 100615582834835)) (lf 100067571941522) (lf 16443449557) (lf 3277079)) (node (node (lf 18144022454295) (lf 14362001475) (lf 18144022454295) (lf 18144022454295)) (lf 106115288703129) (lf 105180088500219139439820828) (lf 3178821))) (node (node (node (lf 1812045835) (lf 3375485) (lf 1812045835) (lf 1812045835)) (lf 3825606697) (lf 118210990497927) (lf 129757540335786)) (node (node (lf 7674566190327676371080) (lf 10469720092) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622125) (lf 100949364644899552838074382) (lf 136905641107641)) (node (node (lf 101715094462613) (lf 11677728814) (lf 101715094462613) (lf 101715094462613)) (lf 12685058197) (lf 118761685926038) (lf 3277089)) (node (node (lf 53328528793625) (lf 16107044942) (lf 53328528793625) (lf 53328528793625)) (lf 1414163272303001642) (lf 53332555800657) (lf 3244369))) (node (node (node (lf 7453250302387237781643) (lf 9663963152) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32438747488267) (lf 13490512009) (lf 62129856946281)) (node (node (lf 10403094675) (lf 639006) (lf 10403094675) (lf 10403094675)) (lf 106114751783085) (lf 131955422757064) (lf 909407)) (node (node (lf 7969822190145161560200) (lf 15369420854) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167352135830) (lf 66526963769369) (lf 3506479)) (node (node (lf 106113677893777) (lf 15435874394) (lf 106113677893777) (lf 106113677893777)) (lf 95509714830349899516968988) (lf 958565) (lf 3539291)))) (node (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 1482921) (lf 1015909) (lf 1482921) (lf 1482921)) (lf 869298094524989600) (lf 127008761233574)) (node (node (lf 43432789794827) (lf 10200834072) (lf 43432789794827) (lf 43432789794827)) (lf 12685025453) (lf 7315529805) (lf 1666395641519816786)) (node (node (lf 30238650343447) (lf 639011) (lf 30238650343447) (lf 30238650343447)) (lf 32439284441139) (lf 7852433491) (lf 3449251)) (node (node (lf 85837127663781805736280076) (lf 12885540928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 94298575369917379513745432) (lf 12765570287405265141786) (lf 3506491))) (node (node (node (lf 13745036271623) (lf 3539315) (lf 13745036271623) (lf 13745036271623)) (lf 100616656707719) (lf 1876173) (lf 128108608430249)) (node (node (lf 82209907429036952849072136) (lf 136349643374616) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11142328842871013457958) (lf 44535523139599) (lf 134705476960436)) (node (node (lf 118209782161559) (lf 1335410) (lf 118209782161559) (lf 118209782161559)) (lf 7852171315) (lf 1761367) (lf 3244315)) (node (node (lf 86441664234464075638292494) (lf 1876035) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 136902151184553) (lf 14832730268) (lf 3293509))) (node (node (node (lf 5033287691) (lf 3506557) (lf 5033287691) (lf 5033287691)) (lf 12416524455) (lf 1646665) (lf 13429734148748914294828)) (node (node (lf 7674638256168252833928) (lf 126454307012636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941189333009) (lf 62127843434569) (lf 136905573990584)) (node (node (lf 119307280507017) (lf 131953073193006) (lf 119307280507017) (lf 119307280507017)) (lf 1499191) (lf 53332287348821) (lf 3260709)) (node (node (lf 53328528777241) (lf 14362034262) (lf 53328528777241) (lf 53328528777241)) (lf 1548349) (lf 106390194929471084095537232) (lf 3408215))) (node (node (node (lf 95117487743115) (lf 9664151568) (lf 95117487743115) (lf 95117487743115)) (lf 11745468587) (lf 15638143177) (lf 62129856913457)) (node (node (lf 12013723795) (lf 827422) (lf 12013723795) (lf 12013723795)) (lf 97318524493969) (lf 1728595) (lf 8658067553)) (node (node (lf 50031738724379) (lf 136351656640566) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 136903762043093) (lf 3162419)) (node (node (lf 1335331) (lf 1015898) (lf 1335331) (lf 1335331)) (lf 105565801316508) (lf 2007269) (lf 3375457)))) (node (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (node (lf 1876149) (lf 136354877866086) (lf 1876149) (lf 1876149)) (lf 106115221553312) (lf 62129454243881)) (node (node (lf 43433863536647) (lf 10201022488) (lf 43433863536647) (lf 43433863536647)) (lf 15906349229) (lf 14027432139) (lf 2007157)) (node (node (lf 47830836371475) (lf 737315) (lf 47830836371475) (lf 47830836371475)) (lf 63225878470707) (lf 7852499029) (lf 3383707)) (node (node (lf 121508719730837) (lf 12885729344) (lf 121508719730837) (lf 121508719730837)) (lf 101717107974297) (lf 68725987057755) (lf 3309885))) (node (node (node (lf 110511187370119) (lf 3375481) (lf 110511187370119) (lf 110511187370119)) (lf 127005338427527) (lf 47834058006599) (lf 8855486620552901755048)) (node (node (lf 114909770817679) (lf 10940022812) (lf 114909770817679) (lf 114909770817679)) (lf 97318524477583) (lf 61028197556295) (lf 66528305946681)) (node (node (lf 963853893275631750) (lf 1335420) (lf 963853893275631750) (lf 963853893275631750)) (lf 93091568025198314593337364) (lf 12617996333166656897094) (lf 3359007)) (node (node (lf 10551960965571011592206) (lf 16643981379) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 9150449853405433594024) (lf 6510338127) (lf 3195211))) (node (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (lf 11879653513) (lf 5973352521) (lf 132507057627309)) (node (node (lf 3422724115) (lf 10469998620) (lf 3422724115) (lf 3422724115)) (lf 62125695688721) (lf 62128917192781) (lf 68727329366077)) (node (node (lf 119309428007061) (lf 12214288438) (lf 119309428007061) (lf 119309428007061)) (lf 1396146674501828630) (lf 53332287348761) (lf 3211559)) (node (node (lf 35736342700049) (lf 126458199326806) (lf 35736342700049) (lf 35736342700049)) (lf 68723839311931) (lf 1859683) (lf 3539287))) (node (node (node (lf 112711552835723) (lf 117657408552976) (lf 112711552835723) (lf 112711552835723)) (lf 1417261) (lf 1663051) (lf 62129454063665)) (node (node (lf 14161436819) (lf 933918) (lf 14161436819) (lf 14161436819)) (lf 132503030849681) (lf 63228026216531) (lf 8658034753)) (node (node (lf 50029859659787) (lf 639034) (lf 50029859659787) (lf 50029859659787)) (lf 35737953558553) (lf 136903762043033) (lf 3359031)) (node (node (lf 811043) (lf 16107044960) (lf 811043) (lf 811043)) (lf 35738222010417) (lf 61029942616135) (lf 3514795))))) (node (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 434217) (lf 15436914790) (lf 434217) (lf 434217)) (lf 11806492703664571351072) (lf 13208364209366475784230)) (node (node (lf 1171471) (lf 126453501706256) (lf 1171471) (lf 1171471)) (lf 4094042157) (lf 13758980235) (lf 132507057856689)) (node (node (lf 99516339658901) (lf 12214255651) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607913) (lf 102158438020455122562727954) (lf 3187075)) (node (node (lf 10470252690) (lf 1876026) (lf 10470252690) (lf 10470252690)) (lf 35737953542169) (lf 1117012018828214424) (lf 3522871))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (node (lf 30239724199943) (lf 16643981426) (lf 30239724199943) (lf 30239724199943)) (lf 811075) (lf 108807456308923179341512744)) (node (node (lf 79174434898054) (lf 10201284632) (lf 79174434898054) (lf 79174434898054)) (lf 61026184060971) (lf 14027432077) (lf 68727329415221)) (node (node (lf 47832446984199) (lf 1335397) (lf 47832446984199) (lf 47832446984199)) (lf 100617462112403) (lf 16443416787) (lf 3178773)) (node (node (lf 8117414157133615939724) (lf 136352327729216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 101717107875993) (lf 68725987057741) (lf 3506497))) (node (node (node (lf 900812294652502150) (lf 3539321) (lf 900812294652502150) (lf 900812294652502150)) (lf 1384489) (lf 56630687883271) (lf 1941675)) (node (node (lf 114910844559501) (lf 10469531676) (lf 114910844559501) (lf 114910844559501)) (lf 96768768655502) (lf 100948774286038799349235726) (lf 13872528070709319761976)) (node (node (lf 84628054252200188107210772) (lf 11677581358) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685090997) (lf 119311441649815) (lf 3522847)) (node (node (lf 53328528793629) (lf 827470) (lf 53328528793629) (lf 53328528793629)) (lf 33539064422427) (lf 6376054863) (lf 3440975))) (node (node (node (lf 13624270987) (lf 83572547584016) (lf 13624270987) (lf 13624270987)) (lf 8560118009301034123400) (lf 14027399367) (lf 7449927727)) (node (node (lf 5570256915) (lf 475166) (lf 5570256915) (lf 5570256915)) (lf 62125695639569) (lf 101553901283135817486237712) (lf 14020102025498824769596)) (node (node (lf 7969822190145161576596) (lf 12214550582) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100617327796375) (lf 66526426865689) (lf 3359023)) (node (node (lf 87046201075363972785569808) (lf 786522) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 68723839311917) (lf 827491) (lf 3440987)))) (node (node (node (node (lf 1335435) (lf 3457383) (lf 1335435) (lf 1335435)) (node (lf 1417379) (lf 1876082) (lf 1417379) (lf 1417379)) (lf 106115557171361) (lf 127558852821190)) (node (node (lf 43432789811215) (lf 9664692240) (lf 43432789811215) (lf 43432789811215)) (lf 11879686315) (lf 6241755211) (lf 132506990543024)) (node (node (lf 1237015) (lf 12885426211) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 1744981) (lf 3293443)) (node (node (lf 33537319477275) (lf 16643981370) (lf 33537319477275) (lf 33537319477275)) (lf 66524816023593) (lf 12765570287955625001034) (lf 3359035))) (node (node (node (lf 11208417415) (lf 3424627) (lf 11208417415) (lf 11208417415)) (lf 88859811120682653817520134) (lf 1745097) (lf 132506789404841)) (node (node (lf 1187857) (lf 126454038577176) (lf 1187857) (lf 1187857)) (lf 61026049810471) (lf 8707854109071898132620) (lf 112434676557187076642734132)) (node (node (lf 118207768879251) (lf 16107044899) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 16443482325) (lf 3375385)) (node (node (lf 18144022454287) (lf 737347) (lf 18144022454287) (lf 18144022454287)) (lf 136902151184565) (lf 105181121517887267174711324) (lf 3195205))) (node (node (node (lf 2885787659) (lf 3391869) (lf 2885787659) (lf 2885787659)) (lf 7046832169) (lf 127008023044231) (lf 1941613)) (node (node (lf 7674638247921714299016) (lf 10469769244) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941189365777) (lf 1712209) (lf 136904835801273)) (node (node (lf 119307280507029) (lf 11677769774) (lf 119307280507029) (lf 119307280507029)) (lf 16443220149) (lf 118761685827734) (lf 3178789)) (node (node (lf 35736342749201) (lf 933966) (lf 35736342749201) (lf 35736342749201)) (lf 1414163272303001626) (lf 53332555800609) (lf 3162451))) (node (node (node (lf 42333143965709) (lf 10939924496) (lf 42333143965709) (lf 42333143965709)) (lf 10994466657705893576714) (lf 14564335817) (lf 62129856946257)) (node (node (lf 12013707411) (lf 14362001438) (lf 12013707411) (lf 12013707411)) (lf 97318524526737) (lf 114912656949392) (lf 210015311741022)) (node (node (lf 1269787) (lf 126456051843126) (lf 1269787) (lf 1269787)) (lf 828762948696850582) (lf 66526426767385) (lf 3522863)) (node (node (lf 106113677861009) (lf 16107044954) (lf 106113677861009) (lf 106113677861009)) (lf 106115557138589) (lf 1876195) (lf 3244381)))) (node (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (node (lf 1876137) (lf 1876092) (lf 1876137) (lf 1876137)) (lf 106115490054320) (lf 1908841)) (node (node (lf 43433863536651) (lf 10939990040) (lf 43433863536651) (lf 43433863536651)) (lf 11879686285) (lf 5436448781) (lf 1666395641519816754)) (node (node (lf 47830836387863) (lf 1335374) (lf 47830836387863) (lf 47830836387863)) (lf 63225610018867) (lf 5704933397) (lf 3482023)) (node (node (lf 103914386186389) (lf 117660629778496) (lf 103914386186389) (lf 103914386186389)) (lf 94300641405253634983526424) (lf 1810525) (lf 3522875))) (node (node (node (lf 40133852274697) (lf 3309941) (lf 40133852274697) (lf 40133852274697)) (lf 127005875314855) (lf 1876181) (lf 136905372803273)) (node (node (lf 97316511015053) (lf 10201563160) (lf 97316511015053) (lf 97316511015053)) (lf 11142328842871013457934) (lf 61028331806791) (lf 2039929)) (node (node (lf 118209782145171) (lf 16643981347) (lf 118209782145171) (lf 118209782145171)) (lf 4094107701) (lf 48934106587207) (lf 3391773)) (node (node (lf 10551960966121102983190) (lf 15435874371) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 136902151184537) (lf 53332690034767) (lf 3342661))) (node (node (node (lf 2885902347) (lf 3539325) (lf 2885902347) (lf 2885902347)) (lf 11342766217) (lf 5436416071) (lf 13429788191944442740780)) (node (node (lf 1204243) (lf 131951865233436) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 62128917192783) (lf 1121530463204868280)) (node (node (lf 119309428007063) (lf 11677876270) (lf 119309428007063) (lf 119309428007063)) (lf 31339772796967) (lf 66526426882133) (lf 3309861)) (node (node (lf 35736342732817) (lf 14362083414) (lf 35736342732817) (lf 35736342732817)) (lf 35738222026805) (lf 106390194929471084095537184) (lf 3424599))) (node (node (node (lf 112709673787531) (lf 105562780467216) (lf 112709673787531) (lf 112709673787531)) (lf 11611234443) (lf 14564270217) (lf 62129856716849)) (node (node (lf 14161207443) (lf 1875998) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 50033618231379) (lf 8658067521)) (node (node (lf 32437673615379) (lf 12214829110) (lf 32437673615379) (lf 32437673615379)) (lf 35737953558581) (lf 119311441764505) (lf 3309875)) (node (node (lf 319523) (lf 827488) (lf 319523) (lf 319523)) (lf 105565801250972) (lf 1892455) (lf 3408225)))) (node (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 1026919682631073954) (lf 15436054630) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 869298094524989600) (lf 66527500755017)) (node (node (lf 43433863667727) (lf 105563317338136) (lf 43433863667727) (lf 43433863667727)) (lf 8707709976289488486540) (lf 14832738507) (lf 68727597867123)) (node (node (lf 47832446984211) (lf 1335386) (lf 47832446984211) (lf 47832446984211)) (lf 63225610002451) (lf 6241820693) (lf 3244301)) (node (node (lf 121508719730829) (lf 15369502784) (lf 121508719730829) (lf 121508719730829)) (lf 136901614297269) (lf 53332555816989) (lf 3350935))) (node (node (node (lf 92919001391241) (lf 3408249) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298439) (lf 56630151028807) (lf 9150634525732254580904)) (node (node (lf 114910844559503) (lf 95667980976156) (lf 114910844559503) (lf 114910844559503)) (lf 792729753094504590) (lf 43435743043599) (lf 66527500640313)) (node (node (lf 963870385950048390) (lf 100067235512366) (lf 963870385950048390) (lf 963870385950048390)) (lf 12416622771) (lf 12617996333166656897046) (lf 3408159)) (node (node (lf 1318945) (lf 1015875) (lf 1318945) (lf 1318945)) (lf 9150418326558640242840) (lf 6510338079) (lf 3244363))) (node (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (lf 15637815465) (lf 7047094345) (lf 7584211047)) (node (node (lf 1812127763) (lf 286750) (lf 1812127763) (lf 1812127763)) (lf 35737416605713) (lf 53331750395921) (lf 68727329235005)) (node (node (lf 119309428072601) (lf 105565330604086) (lf 119309428072601) (lf 119309428072601)) (lf 1396146674501730326) (lf 66526426882121) (lf 3309863)) (node (node (lf 53328528744465) (lf 131955757547606) (lf 53328528744465) (lf 53328528744465)) (lf 68723570860085) (lf 13060754226330580041762) (lf 3178841))) (node (node (node (lf 95118293082253) (lf 9664413712) (lf 95118293082253) (lf 95118293082253)) (lf 3288703019) (lf 50033081294923) (lf 111225898279995991999184976)) (node (node (lf 1220629) (lf 16643981342) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 50033618214931) (lf 8657969249)) (node (node (lf 50031738740763) (lf 14362001466) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023607) (lf 136903762026649) (lf 3408183)) (node (node (lf 1368227) (lf 933984) (lf 1368227) (lf 1368227)) (lf 35738222010401) (lf 57731273252903) (lf 3539297))))) (node (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (node (lf 434221) (lf 16107044965) (lf 434221) (lf 434221)) (lf 11806492703664571285536) (lf 128108608643271)) (node (node (lf 17043571204107) (lf 131951059927056) (lf 17043571204107) (lf 17043571204107)) (lf 7315267629) (lf 13691871370) (lf 132506990739664)) (node (node (lf 117108525703317) (lf 12215148598) (lf 117108525703317) (lf 117108525703317)) (lf 132503030800529) (lf 118211795902611) (lf 3195139)) (node (node (lf 10470252682) (lf 15435874362) (lf 10470252682) (lf 10470252682)) (lf 66524816023605) (lf 51133398278219) (lf 3211577))) (node (node (node (lf 10134610055) (lf 3539313) (lf 10134610055) (lf 10134610055)) (node (lf 56628540203047) (lf 1015922) (lf 56628540203047) (lf 56628540203047)) (lf 630857) (lf 108807751456828358694338600)) (node (node (lf 95667176464522) (lf 10201333784) (lf 95667176464522) (lf 95667176464522)) (lf 26941189316623) (lf 15906611405) (lf 68727597867093)) (node (node (lf 84023517438318590189256710) (lf 1876131) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 819754100241744018) (lf 14295916693) (lf 3277077)) (node (node (lf 8117414155484147122316) (lf 12885917760) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136901614297257) (lf 68725987057693) (lf 3522881))) (node (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (lf 3288670247) (lf 98531217785703672605851654) (lf 1859787)) (node (node (lf 114910844690577) (lf 10469621788) (lf 114910844690577) (lf 114910844690577)) (lf 96218677297294) (lf 100949364644900102929465358) (lf 136905641238745)) (node (node (lf 84628054252200188107210760) (lf 117659421818926) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622741) (lf 118761685926086) (lf 3178785)) (node (node (lf 18144022437905) (lf 1876046) (lf 18144022437905) (lf 18144022437905)) (lf 32439015923739) (lf 6376054815) (lf 3457359))) (node (node (node (lf 11476885643) (lf 85771570872336) (lf 11476885643) (lf 11476885643)) (lf 1400875) (lf 14564270279) (lf 7449731119)) (node (node (lf 5570453523) (lf 12885426206) (lf 5570453523) (lf 5570453523)) (lf 62126769446929) (lf 132505178579089) (lf 14020102025498287898684)) (node (node (lf 7969822186296669536392) (lf 12214599734) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828762948696850582) (lf 66526963769417) (lf 3440943)) (node (node (lf 88521223381137) (lf 827482) (lf 88521223381137) (lf 88521223381137)) (lf 68723839311901) (lf 860261) (lf 3473755)))) (node (node (node (node (lf 1335443) (lf 3539303) (lf 1335443) (lf 1335443)) (node (lf 1482915) (lf 16643981413) (lf 1482915) (lf 1482915)) (lf 106115557105825) (lf 127558852821158)) (node (node (lf 43433863553039) (lf 85772107743256) (lf 43433863553039) (lf 43433863553039)) (lf 12684992683) (lf 7315497035) (lf 132506722107568)) (node (node (lf 17044108140563) (lf 12886237248) (lf 17044108140563) (lf 17044108140563)) (lf 8855301943827363070096) (lf 5973385299) (lf 3326211)) (node (node (lf 51129505521691) (lf 1015866) (lf 51129505521691) (lf 51129505521691)) (lf 66524816023577) (lf 12765570287955625000986) (lf 3391803))) (node (node (node (lf 13355901063) (lf 3473779) (lf 13355901063) (lf 13355901063)) (lf 100617059377319) (lf 1876169) (lf 136904835915977)) (node (node (lf 44533509398543) (lf 131951596797976) (lf 44533509398543) (lf 44533509398543)) (lf 61026049810447) (lf 44535523139655) (lf 136905641074869)) (node (node (lf 100615582834823) (lf 16107462768) (lf 100615582834823) (lf 100615582834823)) (lf 3825639475) (lf 14832803989) (lf 3490073)) (node (node (lf 18144022421519) (lf 786499) (lf 18144022421519) (lf 18144022421519)) (lf 136901614280857) (lf 14832795852) (lf 3227973))) (node (node (node (lf 1812062219) (lf 3416479) (lf 1812062219) (lf 1812062219)) (lf 7046897705) (lf 117661167575174) (lf 68727060930637)) (node (node (lf 7674638256168252850316) (lf 10469810204) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695688749) (lf 53331750412365) (lf 136905574121688)) (node (node (lf 119307817394327) (lf 15369355310) (lf 119307817394327) (lf 119307817394327)) (lf 16443154581) (lf 118211594469526) (lf 3195173)) (node (node (lf 53328528793617) (lf 16643981390) (lf 53328528793617) (lf 53328528793617)) (lf 1414163272302936090) (lf 53332555735073) (lf 3342675))) (node (node (node (lf 9887797121270329483274) (lf 95667175669776) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 10994520700901422022666) (lf 15638077641) (lf 62129856946225)) (node (node (lf 14161191059) (lf 737310) (lf 14161191059) (lf 14161191059)) (lf 132503030849709) (lf 131955422757008) (lf 8658067577)) (node (node (lf 32437673631771) (lf 131953610063926) (lf 32437673631771) (lf 32437673631771)) (lf 101167352037526) (lf 103972048106303450790821912) (lf 3178801)) (node (node (lf 88521156264080) (lf 933978) (lf 88521156264080) (lf 88521156264080)) (lf 106115557073053) (lf 1908965) (lf 3342685)))) (node (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (node (lf 1482925) (lf 131956831289446) (lf 1482925) (lf 1482925)) (lf 106115490054304) (lf 66528037642343)) (node (node (lf 25840603750407) (lf 95667712540696) (lf 25840603750407) (lf 25840603750407)) (lf 15906250925) (lf 7315628109) (lf 1666395641519685682)) (node (node (lf 47832447000599) (lf 14362001443) (lf 47832447000599) (lf 47832447000599)) (lf 63225878454323) (lf 6241853525) (lf 3514795)) (node (node (lf 121508719730843) (lf 12885639232) (lf 121508719730843) (lf 121508719730843)) (lf 94300641436780481642561560) (lf 53332555817045) (lf 3178813))) (node (node (node (lf 84122371432583) (lf 3342709) (lf 84122371432583) (lf 84122371432583)) (lf 100617059360903) (lf 125358554317000) (lf 136905372803241)) (node (node (lf 97316511015049) (lf 10469228572) (lf 97316511015049) (lf 97316511015049)) (lf 11142328842871013425166) (lf 44535523106831) (lf 66528306077785)) (node (node (lf 118209782145159) (lf 16644333688) (lf 118209782145159) (lf 118209782145159)) (lf 7852204085) (lf 48934106587159) (lf 3490077)) (node (node (lf 10551960966121102983182) (lf 16107044931) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 136901614182553) (lf 6510338139) (lf 3342663))) (node (node (node (lf 5033385995) (lf 3359103) (lf 5033385995) (lf 5033385995)) (lf 15637749927) (lf 5973286983) (lf 16175177933)) (node (node (lf 1543675923) (lf 10469916700) (lf 1543675923) (lf 1543675923)) (lf 35737416622097) (lf 53331750412305) (lf 136904768684216)) (node (node (lf 101715094446217) (lf 136351119769646) (lf 101715094446217) (lf 101715094446217)) (lf 31339772796951) (lf 53332287348809) (lf 3326245)) (node (node (lf 53328528777233) (lf 14362124374) (lf 53328528777233) (lf 53328528777233)) (lf 35738222026797) (lf 106390194929471084095471648) (lf 3473751))) (node (node (node (lf 95118293049483) (lf 9664225296) (lf 95118293049483) (lf 95118293049483)) (lf 11745452171) (lf 15638012041) (lf 62129722695761)) (node (node (lf 12013756563) (lf 15435874334) (lf 12013756563) (lf 12013756563)) (lf 106114751783057) (lf 63227757764691) (lf 8658034801)) (node (node (lf 50029859659795) (lf 12885426234) (lf 50029859659795) (lf 50029859659795)) (lf 66524279136309) (lf 136903762043081) (lf 3326259)) (node (node (lf 352291) (lf 1876064) (lf 352291) (lf 352291)) (lf 103915929829532) (lf 61029942616163) (lf 3440993)))) (node (node (node (node (lf 2617434119) (lf 3375473) (lf 2617434119) (lf 2617434119)) (node (lf 1368103) (lf 16107061360) (lf 1368103) (lf 1368103)) (lf 581699) (lf 66527500754985)) (node (node (lf 81605370723237347941498886) (lf 10201096216) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1433647) (lf 13758980237) (lf 66528306159701)) (node (node (lf 30238650327047) (lf 786467) (lf 30238650327047) (lf 30238650327047)) (lf 63225878437907) (lf 7852433429) (lf 3326221)) (node (node (lf 6936696433977169445004) (lf 126456722931776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288719529) (lf 68725718605909) (lf 3375425))) (node (node (node (lf 110511187435657) (lf 3424633) (lf 110511187435657) (lf 110511187435657)) (lf 6715398561535624495238) (lf 56630687899719) (lf 9150666052578913616040)) (node (node (lf 97316510998665) (lf 100066027552796) (lf 97316510998665) (lf 97316510998665)) (lf 96768768688294) (lf 61028197556239) (lf 13872528070710125199448)) (node (node (lf 1253401) (lf 11677417518) (lf 1253401) (lf 1253401)) (lf 12685058227) (lf 12617996333166656798742) (lf 3440927)) (node (node (lf 18144022470681) (lf 14362001486) (lf 18144022470681) (lf 18144022470681)) (lf 9150449853405299277976) (lf 6376087639) (lf 3293515))) (node (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (lf 12416524425) (lf 5436416009) (lf 7584211023)) (node (node (lf 3422740499) (lf 1335326) (lf 3422740499) (lf 3422740499)) (lf 62126769446957) (lf 62128917192777) (lf 68726792364093)) (node (node (lf 119309428007049) (lf 12214362166) (lf 119309428007049) (lf 119309428007049)) (lf 1396146124410372118) (lf 66526426882073) (lf 3244331)) (node (node (lf 53330676293657) (lf 14362230870) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860077) (lf 13060808269526108487714) (lf 3211609))) (node (node (node (lf 112710479126669) (lf 9664462864) (lf 112710479126669) (lf 112710479126669)) (lf 4094009387) (lf 50033081278475) (lf 111225898279995991999184944)) (node (node (lf 10182981059645284720658) (lf 1015838) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 132504104607917) (lf 63227757748243) (lf 8657969217)) (node (node (lf 50031738707987) (lf 737338) (lf 50031738707987) (lf 50031738707987)) (lf 31339772715033) (lf 136903761928345) (lf 3424567)) (node (node (lf 1400995) (lf 16643981408) (lf 1400995) (lf 1400995)) (lf 35738221944865) (lf 13208364209916567371846) (lf 3162467))))) (node (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 10773348927599370633250) (lf 16108003440) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 11806492703664302850080) (lf 128108608643239)) (node (node (lf 17043571204103) (lf 9664610320) (lf 17043571204103) (lf 17043571204103)) (lf 7315365933) (lf 1679437) (lf 132506990739632)) (node (node (lf 117110136316053) (lf 475171) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607889) (lf 14363033811) (lf 3227907)) (node (node (lf 10403070090) (lf 16107044922) (lf 10403070090) (lf 10403070090)) (lf 66524279119897) (lf 51133398278171) (lf 3309881))) (node (node (node (lf 11208351879) (lf 3359091) (lf 11208351879) (lf 11208351879)) (node (lf 56628003266567) (lf 16644014200) (lf 56628003266567) (lf 56628003266567)) (lf 11953940565911115726914) (lf 136905372803303)) (node (node (lf 95667176464518) (lf 10201374744) (lf 95667176464518) (lf 95667176464518)) (lf 61026184060943) (lf 14832738445) (lf 68727597867061)) (node (node (lf 84023517546404981246148614) (lf 15435874339) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 98968060313746) (lf 14832836821) (lf 3211543)) (node (node (lf 8117414157133615890572) (lf 639043) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136901614297241) (lf 68725718556701) (lf 3547567))) (node (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (lf 3825541159) (lf 127008023060679) (lf 1859755)) (node (node (lf 6493974569610265067656) (lf 117658213859356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 100949364644900102929432590) (lf 136905641238713)) (node (node (lf 84122774184073) (lf 11677679662) (lf 84122774184073) (lf 84122774184073)) (lf 16443187381) (lf 972895731106496662) (lf 3244321)) (node (node (lf 35736342749209) (lf 15435874382) (lf 35736342749209) (lf 35736342749209)) (lf 11584825526706189451290) (lf 6375989279) (lf 3490127))) (node (node (node (lf 13624369291) (lf 9663922192) (lf 13624369291) (lf 13624369291)) (lf 32438747504683) (lf 15638012103) (lf 1974385)) (node (node (lf 10134659219) (lf 548894) (lf 10134659219) (lf 10134659219)) (lf 91882494582086001678942224) (lf 132505178546321) (lf 1056879)) (node (node (lf 7969822190145161576584) (lf 12214640694) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167352135846) (lf 53332287234073) (lf 3457327)) (node (node (lf 106113677893785) (lf 1876058) (lf 106113677893785) (lf 106113677893785)) (lf 95509714816837451367415836) (lf 893029) (lf 3490139)))) (node (node (node (node (lf 89070240874630) (lf 3211625) (lf 89070240874630) (lf 89070240874630)) (node (lf 1417385) (lf 16644874360) (lf 1417385) (lf 1417385)) (lf 106115288670369) (lf 127558852591782)) (node (node (lf 25840603750411) (lf 10200793112) (lf 25840603750411) (lf 25840603750411)) (lf 15906218155) (lf 6241787981) (lf 64329148424243)) (node (node (lf 17044108140551) (lf 1335363) (lf 17044108140551) (lf 17044108140551)) (lf 1466419) (lf 6241820755) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 12885450816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279021593) (lf 12765570287955624935450) (lf 3440955))) (node (node (node (lf 13356032135) (lf 3506547) (lf 13356032135) (lf 13356032135)) (lf 127005338443943) (lf 1745101) (lf 136904835915945)) (node (node (lf 82209907429036952849072140) (lf 10201481240) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 61026049777679) (lf 61028331806795) (lf 136355885383892)) (node (node (lf 118207768879239) (lf 933923) (lf 118207768879239) (lf 118207768879239)) (lf 4094074931) (lf 16443416725) (lf 3522841)) (node (node (lf 17044242358287) (lf 827459) (lf 17044242358287) (lf 17044242358287)) (lf 106115288604825) (lf 14832795804) (lf 3260741))) (node (node (node (lf 2885804043) (lf 3441021) (lf 2885804043) (lf 2885804043)) (lf 11879653543) (lf 126457260597382) (lf 68727060930605)) (node (node (lf 7674638256168252850312) (lf 15369207836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622121) (lf 53331750412361) (lf 136905574121656)) (node (node (lf 101715094462601) (lf 126455514972206) (lf 101715094462601) (lf 101715094462601)) (lf 9002857885867424759956) (lf 1777753) (lf 3227941)) (node (node (lf 53330676293663) (lf 1015886) (lf 53330676293663) (lf 53330676293663)) (lf 1414162721943142426) (lf 53332287299617) (lf 3359063))) (node (node (node (lf 86321394720907) (lf 100065222246416) (lf 86321394720907) (lf 86321394720907)) (lf 96218878664843) (lf 14027399305) (lf 62129856913489)) (node (node (lf 10403111059) (lf 786462) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 131955422724240) (lf 8658067569)) (node (node (lf 50029859676187) (lf 12214747190) (lf 50029859676187) (lf 50029859676187)) (lf 100617260679318) (lf 103972048137830297449857048) (lf 3211569)) (node (node (lf 105563922038928) (lf 16643981402) (lf 105563922038928) (lf 105563922038928)) (lf 105565801316524) (lf 1941733) (lf 3318163)))) (node (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (node (lf 1876141) (lf 15435972710) (lf 1876141) (lf 1876141)) (lf 106115489988768) (lf 62129454243913)) (node (node (lf 43432789794823) (lf 100065759117336) (lf 43432789794823) (lf 43432789794823)) (lf 12684992653) (lf 7315496973) (lf 1666395090623021106)) (node (node (lf 30238650327059) (lf 14362632278) (lf 30238650327059) (lf 30238650327059)) (lf 32439284424723) (lf 7852466261) (lf 3547567)) (node (node (lf 103914386137229) (lf 12885688384) (lf 103914386137229) (lf 103914386137229)) (lf 106115288719541) (lf 53332555817037) (lf 3277117))) (node (node (node (lf 92919001325703) (lf 3252619) (lf 92919001325703) (lf 92919001325703)) (lf 127005875364007) (lf 1630279) (lf 132506789159081)) (node (node (lf 97317584773263) (lf 10469269532) (lf 97317584773263) (lf 97317584773263)) (lf 11142328842320922066958) (lf 61028331806735) (lf 66528306077753)) (node (node (lf 819738705199775878) (lf 1015843) (lf 819738705199775878) (lf 819738705199775878)) (lf 7852236853) (lf 47834326425623) (lf 3522845)) (node (node (lf 10551960966121102950414) (lf 933955) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 7084382990303170461848) (lf 6510338135) (lf 3162443))) (node (node (node (lf 5033517067) (lf 3383707) (lf 5033517067) (lf 5033517067)) (lf 12416589993) (lf 4899528713) (lf 16175177901)) (node (node (lf 1812111379) (lf 136349911810076) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 62127843434513) (lf 68727329366109)) (node (node (lf 119307280490633) (lf 11677958190) (lf 119307280490633) (lf 119307280490633)) (lf 1396146674501828646) (lf 66526963769431) (lf 3162407)) (node (node (lf 53330676293661) (lf 15369683030) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026781) (lf 106390194929471083827036192) (lf 3490135))) (node (node (node (lf 112710479093899) (lf 9664315408) (lf 112710479093899) (lf 112710479093899)) (lf 783720904639398026) (lf 8560262142083443769480) (lf 62129722499121)) (node (node (lf 14161240211) (lf 16107044894) (lf 14161240211) (lf 14161240211)) (lf 132504104607919) (lf 63228026200147) (lf 8658034785)) (node (node (lf 32437673615371) (lf 548922) (lf 32437673615371) (lf 32437673615371)) (lf 35737953558569) (lf 119311441666201) (lf 3424565)) (node (node (lf 417827) (lf 15435874400) (lf 417827) (lf 417827)) (lf 1581121) (lf 57731273482279) (lf 3490145)))) (node (node (node (node (lf 4764917767) (lf 3457393) (lf 4764917767) (lf 4764917767)) (node (lf 30239724216359) (lf 136355548954736) (lf 30239724216359) (lf 30239724216359)) (lf 614467) (lf 66528037642313)) (node (node (lf 96216999387275) (lf 10201186328) (lf 96216999387275) (lf 96216999387275)) (lf 26941189349415) (lf 14832771277) (lf 66528306159669)) (node (node (lf 47830836371463) (lf 1335392) (lf 47830836371463) (lf 47830836371463)) (lf 92487031301390908245950482) (lf 14564368595) (lf 3244303)) (node (node (lf 8117288054694580748428) (lf 131954281152576) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288719513) (lf 68725718605853) (lf 3408193))) (node (node (node (lf 110512261177481) (lf 3449251) (lf 110512261177481) (lf 110512261177481)) (lf 8486285992611741450374) (lf 56630687948871) (lf 1941731)) (node (node (lf 114908697043081) (lf 10469457948) (lf 114908697043081) (lf 114908697043081)) (lf 792729753094504590) (lf 61028197523471) (lf 13872528070710125199416)) (node (node (lf 31338296188951) (lf 105564793733166) (lf 31338296188951) (lf 31338296188951)) (lf 12148170901) (lf 12617996332616565440534) (lf 3473695)) (node (node (lf 18144022470673) (lf 737358) (lf 18144022470673) (lf 18144022470673)) (lf 33539064487979) (lf 6376087631) (lf 3342667))) (node (node (node (lf 10403045515) (lf 3506559) (lf 10403045515) (lf 10403045515)) (lf 15637881001) (lf 7047159881) (lf 7584210991)) (node (node (lf 5570224147) (lf 11677319198) (lf 5570224147) (lf 5570224147)) (lf 35737416572945) (lf 53331750363153) (lf 14020102025498824900700)) (node (node (lf 6789122479188201341064) (lf 12214452278) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107957911) (lf 66526963769429) (lf 3309867)) (node (node (lf 53330676293649) (lf 136353804124246) (lf 53330676293649) (lf 53330676293649)) (lf 68723570860061) (lf 126459139874978) (lf 3359067))) (node (node (node (lf 112711552966797) (lf 9664503824) (lf 112711552966797) (lf 112711552966797)) (lf 3020251149) (lf 12175202411205714526218) (lf 111225898279995991998988336)) (node (node (lf 10182981059645553156114) (lf 11677319203) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132503030833297) (lf 63228026183699) (lf 8657838145)) (node (node (lf 50031738707979) (lf 786490) (lf 50031738707979) (lf 50031738707979)) (lf 66524279136297) (lf 1117012018962530504) (lf 3473719)) (node (node (lf 1466531) (lf 1015904) (lf 1466531) (lf 1466531)) (lf 35737953509409) (lf 13208364209916567371814) (lf 3195235))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28a643e82d91291 0x16cc269865d0981 0x287c4fe89ef139a 0x19742dc84c08b67) (w 0x19744e34a2b89a6 0x108c2fe4a2d8cb6 0x7e42ff4a2f883a 0x11ac21a4a3183e6)) (q (w 0x285432f894e9467 0x196c3318950946b 0x215c39c4a35946a 0x1d9251bc79d0e73) (w 0x18544fe4765907e 0x15a44554a3993ee 0x28f642b879c9477 0x287c4fc85691159))) (q (q (w 0x29060bd81b2947f 0x23ec4c585b5039e 0x1c5c3d24a4393de 0x286451d89f68f4b) (w 0x101c38a87a29477 0x20fc41e4a458e82 0x25fa524c7a1148f 0x15dc21a4a4b82f6)) (q (w 0x1d8e42b8762949b 0x20f4527c83f0fe9 0x1b04529c5d714a3 0x73c2dd85d694ab) (w 0x296630a86bc94af 0x296e4f4817b1309 0x6dc52ec7390fe1 0x1c6442a86ea94bf)))) (q (q (q (w 0x298e42b883894c3 0x20f6388883d0d81 0x2152532c8570fe1 0x29a63f88a6790ae) (w 0x29b62eb8a6b8dd6 0x220a3c5c8570f15 0x219a537ca1509c2 0x202a538c8f709c2)) (q (w 0x299c41c480b8e26 0x1de2539c6eb14cf 0xdc41b44a6394c6 0x29de24c8a3294eb) (w 0x29e642a88571039 0x205253dc7170e85 0x109c32987ad106e 0x29f611282b08ca7))) (q (q (w 0x29fe4f5859b11a5 0x2182540c85f0dd5 0x1d0e3a186eb0e2e 0x2a0e3b388210e7d) (w 0x2a1620183d71191 0x152a543c10b06d1 0x16dc4e84a89825e 0x16f44f14a8b8b6a)) (q (w 0x6d2545ca8b13a6 0x72c43e4a8d82f6 0x1aec3404a8f839e 0x1dc642287709523) (w 0x18ea549c37b06ad 0x100254ac4670c12 0xf6c3704a9787b2 0x152a54cc6ed0d4e))))) (q (q (q (q (w 0x8fa54dc46308d6 0x113a54ec02f088e 0x4440db4a9f88c6 0xcec1924aa18392) (w 0x2a8e3c5879c864b 0x1eb2552c1e7132d 0x16a421387eb106e 0x1fae11b860c8b53)) (q (w 0x86a553c5790da9 0x206c3d74aa98752 0x21343f94aab8e4a 0x2abe2ea8aad9096) (w 0x2122558c917001d 0xe8c0af47198e32 0x2ad63fc87f69567 0x2ae62ea8ab78f46))) (q (q (w 0x21743e2c8210f89 0x106255dc6eb098e 0x1fe43e34abd8606 0x1c46388877c8f8f) (w 0x6c455fca5d0ba9 0x21343cf41b18b76 0x215c3ef4ac19096 0x1e42561c7f10fbf)) (q (w 0x21343c64ac58e2a 0x1f9a563c73b0f1b 0x1bcc4ff4ac5958a 0x246e48d800e9593) (w 0x3a565c7df1091 0x24340074acd9272 0x247e48f800e921b 0x3f2484c909001d)))) (q (q (q (w 0xfd207ec4271556 0x2aae20a84190522 0x1d54213870f0f65 0x216e42d86ea959f) (w 0x2932554c3af1551 0x8dc15e4a4d8ae6 0x2b4e389876695a3 0x60e0c280090305)) (q (w 0x61621a8925001d 0x1b023bcc8570ef1 0x1de43ce49259492 0x2b5e38a878095ab) (w 0x1cf456cc83f0fa5 0x1f3a56ec53d15b7 0x2b7e41c87cf90ae 0x2092570c7110e79))) (q (q (w 0x3a571c6810e2e 0x208442e4905920a 0xad43b3c6eb0ece 0x2b9638b876a9043) (w 0x2b643e14ae7856a 0x2ba613782c08f87 0x277a575c2e9082d 0x2bb64c9896106f6)) (q (w 0x25c2577c23706dd 0x2bc64b289610aae 0x212a579c7cf0fe1 0x1c543a04af5909a) (w 0x2be62bc86d095ef 0x25944cb837b13f9 0x1c543fb85d495f7 0x2bfe174821a95fb)))))) (q (q (q (q (q (w 0x1d0415a87150ed1 0x275c48b821a8e2b 0x245e3d484268e83 0x24e650989390435) (w 0x2c0647b865d11d1 0x2c0e4cf865d1321 0x1c3e103870f0ea9 0x1fc23aac2ef15fd)) (q (w 0x10123b1c2b50ec6 0x7fc1b74ab7956e 0xbdc2094aff83f6 0x2c1e3c6877a960b) (w 0x1f02584c35d0796 0x21343f047c190ae 0x2762586c7d11617 0x27f2587c9db0c4e))) (q (q (w 0x183a588c6f10dda 0x1df2589c22f0c56 0x96c10d47658eca 0xa4436886d50696) (w 0x2c5617e84168efb 0x2c5e0fd81ff06cd 0x6da58cc33d06cd 0x2c643aa4b1b95ba)) (q (w 0x237a3aacb17046e 0x183a58bc9430b8e 0x8dc1624b19846e 0x23d433088e8963b) (w 0x285c27c89e8963f 0xf641eb88d89643 0x101451e88549647 0x13e44d04a3d8dd6)))) (q (q (q (w 0x19944c84b25932a 0x1802594c93f164f 0x29140db4b2b8c2a 0x2c7c3138b00948b) (w 0x2cbe480800e965b 0x276257fcaff001d 0x3a598c9bd0cc2 0x2a0c0db49139226)) (q (w 0x14142a44b33856a 0x8fa59bc573166b 0x11b431d423f83f6 0xc9a59cc68b0d0e) (w 0xbbc1614b3b8682 0x5b44684b3d845a 0x217a59fc98511ea 0x1d0c0db485f8ff2))) (q (q (w 0x17b42f886ce9683 0x11ac238868c9687 0x1c4e389881e968b 0x232c4ff859f13c5) (w 0x20ae41f882a903f 0x215c4134b478f1e 0x2d2e56084029693 0x2d364b1822513d1)) (q (w 0x209a5a7c84d0ef5 0x97c23b47198e32 0x2d461a183f4904f 0x20ea5a9c8390d85) (w 0x1afc36f883b95ea 0x100c55183ca96ab 0x1d963b282b696af 0x1d2c5acc8450e01))))) (q (q (q (q (w 0x1b025adc2070002 0x15a43604b5d8d3a 0x2d8634d88fa96bf 0x201a5b1c84d1051) (w 0x102403c829109a 0x2d8447e482988e6 0x1c0c380800096c3 0x1c0e41e884e8e03)) (q (w 0xd7241ec69b0d29 0x2d9618c83c9160e 0x104a5b3caa30799 0x8445b4c30307ea) (w 0xde44ac4b6b841e 0x2dbe21b854696db 0x23a238bc7170f25 0x2d7a3c9c5bb0b72))) (q (q (w 0x17ac2ef4b5f8702 0x1e2c42445df8402 0x23bc2e389c096e3 0x2c1c1ab47938f26) (w 0x2dce1bd88e4960f 0x151a5bac3190d2d 0x11da2a3ca4d0256 0xc641e54b778c26)) (q (w 0x2dee1ce841296f3 0x1a125bec7170791 0x192c3424b7f8c52 0x1ea442287ca9703) (w 0x1ede42287b68f97 0x19fa5c1c69b139d 0xc3c1b44b85858e 0x202641f8808970f)))) (q (q (q (w 0x15325c4c3df1181 0x10d25c5c02b005e 0x96c31d4b8d8a4e 0x10d231dc6850d16) (w 0x2d3c3f04b8f88ca 0x1b541a386b0969f 0x15743604b918d9a 0x1dae571876a9727)) (q (w 0xdbc1b48251047d 0x224e449800e95c7 0x2e5620c8343082d 0x109c0008b590f51) (w 0xc4418b8b5a8f53 0x1d41f6819c96b3 0x826104800e972f 0x2e6636685f11721))) (q (q (w 0x10d2567cacf040d 0x269201fc213007e 0x11325cdc6f10dfe 0x2adc2e94b9d88ca) (w 0x16bc21785b0956f 0x16c627085d68b5f 0x2a22411c7f91045 0x29742e94a89949a)) (q (w 0x171408981b2973f 0x2e8e19183689743 0x1b025d2c84d0e75 0x1a6c533c6eb14ce) (w 0x2ea653585d2974f 0x162c5d5cb0b10b1 0x16d437885990dd6 0x16345a78358975b))))))) (q (q (q (q (q (q (w 0x1ea25a7c4f90632 0xf325d7c47b08fa 0x5b45d08bb1958e 0xd6457081b69767) (w 0x1be44928402976b 0x2ede0ee8964924b 0x10a5dcc3030d0d 0x9745ddc02308d2)) (q (w 0x2efe313868c977b 0x2f0629e8af30bad 0x1f825e1c1e70829 0x13cc3d447e1974a) (w 0x128432444f389f6 0x2e962358a77086a 0x6d45e2ca5d0bad 0x6ca5e3c08b09aa))) (q (q (w 0x294c3614bc982da 0x2b72529c6150ad2 0x2b765d081130ab2 0x174a5e5c5990b1d) (w 0x102561c58d1586 0x1e6c3df425d84ba 0x2f36000847f0e1a 0x1f5a3fbc8230fed)) (q (w 0x2b841ac482395ae 0x2f3e183893e95af 0x1f4e3e98a4f0ba5 0x293e29d8adb036d) (w 0x19ea5e2cbc50365 0x18ac3064bd189a6 0x133c2eb4bd38466 0x2f5e2b485d297ab)))) (q (q (q (w 0x8fa5ecc3010831 0x217c3eb4bdb849e 0x2f7629e885f8dd6 0x2ea25efc8590dd5) (w 0xe8c1b64be18b4a 0x16645d44be38462 0x212c426885897cb 0x216636f884b8dd6)) (q (w 0x109a083c10702c9 0xd40af47b38f66 0x2fa656086e497cf 0x299642a8a650ba1) (w 0x2f723ebc7f90fad 0x1c5c4304bdd8242 0x2fb637583cf17d7 0x1512554caa90831))) (q (q (w 0x1e9c3c14bef889e 0x1bac1ac88610f07 0x1514016854897e3 0x2fd61b886be97e7) (w 0xd725fbc3df0795 0x2fcc5f74bf98f06 0x175452e81b497df 0x2ff6269867e97f7)) (q (w 0xd9c1b4802b047d 0x30060e788de97ff 0x1baa601c1210365 0x95c1b64a7994f2) (w 0x22541838aa8980b 0x7340e4893f10da 0x253448081bb039e 0x183412886d49553))))) (q (q (q (q (w 0x8cc3064c078c5e 0x1eb63d684269813 0x182c306802f0899 0x303631386cc9817) (w 0x1062607c17b11bd 0x24fc1d98bc30efa 0x70c0e788951176 0x17542a781bb0392)) (q (w 0x215442b87f10ba2 0x253448085990dd6 0x215612a86388efb 0x163a42bc6990dc5) (w 0x1ec4213490182f6 0x30462e086ea8f63 0x1af2609c2850ca5 0x29943754c1594a2))) (q (q (w 0x1f2e3e5842694cb 0x73449f830710d9 0x1fe43f34c17839e 0x2fae5f586ea8fcf) (w 0xf2a60cc12106b1 0x29a42ea4beb97d6 0x104a534c5991822 0x2eac2c64c1187a2)) (q (w 0x10fc5154bab8dd6 0x30765b886e29837 0x6d260fc6270d09 0xe843684c218116) (w 0xc9e0ff83269847 0x1aba11ec1fb0479 0x17c435846af8be2 0x9de0fe82768d63)))) (q (q (q (w 0xca2120c1fb0481 0x17b454a432983fe 0x18e62f68638952b 0xc9231ec5ed0c79) (w 0x7fc59d432583fe 0x9ae0fa826a9677 0x296254ec1fb1539 0x17943114a598dea)) (q (w 0x295e37f8a568c47 0x11fa240c41f0901 0x7d4136447f883e 0x18962f2862484db) (w 0x1aa2355c5e90d55 0x7dc19046a98bd2 0xc7e0fb831e8643 0x140a328c5e70ca1))) (q (q (w 0x108428045038842 0x8ae0f9822a8a03 0x1112114c1f30451 0x7e42ed4445883a) (w 0x17760fc85dc8bb7 0x2cda550c5bb1541 0x1bdc5af4b378256 0x29062e08a4096bf)) (q (w 0x2f2a5f1c12d17c5 0x1bec2d84bcb8b6a 0x1d5620487548b63 0x2f025e6c41f1799) (w 0x107c5d74bc18b6e 0x2ade37f8ab6975f 0x2f925e3c5c7178d 0x16ec56e4be58b6a)))))) (q (q (q (q (q (w 0x13ce21084f295bb 0x2b0a5e2c5bb1789 0x16ec5344ac38b6a 0x294e37b8a5294d3) (w 0x2612c1c51481 0x1c34000470b8e16 0x1c1638280008e1b 0x2383c7070001)) (q (w 0x1d2c10340018e12 0x1d2e3a682068e13 0x81a3a6c74f040d 0x1d4c103474f8ea2) (w 0xce63bb8338840f 0x109a3a8c7ab084d 0x218437544278f5e 0x1bae42e86ea8ea7))) (q (q (w 0xce2399c84d0e65 0x1fe43964339907e 0x1cd63fc87348e5b 0x1cba390c7a70e41) (w 0x1e9c39b472f8f4e 0x1dde42287fc8e6f 0x1ffa3abc8450ead 0x211c3dc47a7908e)) (q (w 0x1c1642387048f57 0x1d423a5c8470e95 0x20dc4004751908e 0x1c1e41b87068f5f) (w 0x1eb23a6c8370e99 0x206c00047ad906e 0x1d3e40d874e8003 0x1ef2213c81b084d)))) (q (q (q (w 0x1fbc38547b98fde 0x1ec63f787b08e17 0x1d8238ec79b0e39 0x1e6c3ba47618f36) (w 0x1e263cd87888eeb 0x3a386c79b0e19 0x83400741fb83f6 0x806100800e841b)) (q (w 0x3a0f8c1f1001d 0x7fc00741fd83fa 0x82e105800e83ff 0x3a3cdc90f001d) (w 0x237400747bd9246 0x1fe6494800e8fdf 0x3a3fec931001d 0x22e400747ff925a))) (q (q (w 0x206e49a800e9003 0x86a007c86b001d 0x2c10d4007800e 0x36006821a8017) (w 0x177210dc4230bb5 0x178c10d45db8846 0x176e2f185da8437 0x2a5a2eec2551529)) (q (w 0x171460148378de6 0x21160de8bb2907f 0x2f92423c1cd178d 0x72456e484d8de2) (w 0x21862e28bdc90bb 0x29a2435c5bd169d 0x6bc26448b98de2 0x2b643e285910a7e))))) (q (q (q (q (w 0x2f7c42d86eb1616 0x243e0b88bf691bb 0x20964128a7b1849 0x1afa192c35f0649) (w 0x20e433e86e107f2 0x2f7c530871315ea 0x8411f435f8dd6 0x2c00381fe9247)) (q (w 0x24b6252868a9253 0x2b3a498c459159d 0x2b8a30dc61b0c3a 0x1e7230ec00501e6) (w 0x1c2c3b9493594c2 0x1b0456f853a8ee7 0x2a561f1870e94d3 0x2a5e22084390f51))) (q (q (w 0x2f7a56ec3ed082d 0x2fa42024ae39616 0x2ece3868804969f 0x1b0a5e3c935080d) (w 0x2cba5eec4071492 0x2cbe005800d000e 0x105c1d783a905fa 0x29d25f2c94d082a)) (q (w 0xb1c5a74a75861e 0x189c342868d0c96 0x2fa61b88c10969f 0x2fde5408af70365) (w 0x163c601c4ff175d 0x100a608c5bf0b1a 0x2b2c2c64c278f4a 0x30a642486e29597)))) (q (q (q (w 0x1052534c11514d1 0x24d42014c2b86e2 0x30b6325868a926b 0xf7c0b88acb0dc5) (w 0x30be3e284c89597 0x1b8c487868f0b19 0x30ce34786e29863 0x14ea61ac10b0a95)) (q (w 0x9c0fd4c37822a 0x2a1e1878a869873 0x2eba534c38114d1 0x204261dc4410872) (w 0x4645d748118f62 0x19443d88816987b 0x203c3114817850e 0x86a620c74b187f))) (q (q (w 0x12345e64bb39766 0x2b2e2cf8aca9887 0x3116327864d159d 0x106420a82910615) (w 0xe341ec8924988f 0x2aee21f8aba9893 0x1a1a625c4f10a91 0x5c46184c4d8cae)) (q (w 0x167c2c64c318b3e 0x3e430e4c4f82de 0x314641587e28c3b 0x422629c39f1785) (w 0x4260d381a301d2 0x153262ac4370a99 0x184c3424c578052 0x31663f18a470d7a)))))))) (q (q (q (q (q (q (q (w 0x1742597c94d165d 0x2ad429c858b095a 0x2f7c5408ad91616 0x12cc2e844ad90b6) (w 0x2c2c56c87f30a72 0x2bcc29c4c5b8fc6 0x162c25784b90ba2 0x2992256c4ad18b6)) (q (w 0x12b2532c65d09a6 0x9840b344ad89f2 0x317617f8b2e98b7 0x1afa62fc1dd0805) (w 0x318631086810492 0x1a4c35f86150435 0x3184103832f0666 0x193c32687b11006))) (q (q (w 0x15942af86df0dc6 0x20ac5238af50e26 0x216c5ef86eb14ca 0x1664269865d0d36) (w 0x23fc4a0894b12ae 0x3cc2844c6192aa 0x2fd2631c54b0a8a 0x24fc343841b0c26)) (q (w 0x24fa5fac1cf182e 0x237a5f2cc0117ca 0x1b8c32583d117ea 0x291c4ab869b0dbe) (w 0x25545ef8af510b6 0x1b8c14386509803 0x255c34d8c178dbe 0x175426687ad102a)))) (q (q (q (w 0x25444a0894b1802 0x157c2b28bdf15ea 0x5c6084c0192aa 0x5bc5fb8c11836a) (w 0x21b40f288bb11be 0x252c0dd85d509aa 0x20543284c6591fe 0x31a604b870c98cf)) (q (w 0x15a444a8c651801 0x2bdc63085650abe 0x25545408ab50fce 0x1b7c3098b809803) (w 0x255c34d8b818d7a 0x2f7c57a885b148e 0x2a0455a85d10996 0x31844a889551802))) (q (q (w 0x2aa655488de9803 0xfb445d4c658cae 0x73c0e18bf5127e 0x213c5238aa911be) (w 0x2f9245dc69b18ca 0x1a6c45d86e307a2 0x5ec6088a409177 0x2f9646f8aa9927a)) (q (w 0x29ec3ef88ff1296 0x22ec2ea87fb0fe2 0x29ec3ef8aa89177 0x237c60b88531092) (w 0x173c26687ad102a 0x2aa647f89411296 0x1fc453d87df17c9 0x22ec0dd85d50ff6))))) (q (q (q (q (w 0x252c4ab869b1552 0x1594630895111fe 0x25542b488950abe 0x2aa618384169177) (w 0x13dc1268751187d 0x291c2c586bd0d82 0x213e424884f0fbe 0x31643d684f70b15)) (q (w 0x1b7c60b864b102a 0x12bc26784cd109e 0x213e34d86610996 0x20643118425182d) (w 0x934199870f1026 0x1b8c35e86c1050e 0x1fd457a8a470dbe 0x1a6c42785d10fe6))) (q (q (w 0x23fc4a0894b12ae 0x1984630895112aa 0x255a427c8bb1802 0x1a12427c84f0b32) (w 0x1a1a45dc46708c6 0x1a325f2c68b08da 0x4c42a54bf5860e 0x213e42789529803)) (q (w 0x3046247848b0981 0x130402880170e19 0x140c3e68c17898e 0x140e29c853d01be) (w 0x30fe33f82830dc1 0x1a4c34880e50a01 0x3166401821a81cb 0x1202630c3eb0015)))) (q (q (q (w 0x319626384c100a2 0x19ec34084951825 0xc1c20d4c138c2a 0x31ae55685d28837) (w 0x1f2c0724c6d8dc6 0x1f2e427894681cb 0x1832427c03b04c5 0x6ca637c61108ce)) (q (w 0x152a638c10b14f6 0x2afc0d94c738896 0x31d63ce8406957f 0x31de170838b106d) (w 0x2eba63cc3d91479 0x10fc29c4c7b823e 0x162c0ba8c7a98fb 0x19ea63dc58d0a7e))) (q (q (w 0x111c6314c7f8c9a 0x42c6254c818856 0x321627886949907 0x2e0657a8a471701) (w 0x10623e5c7cb1291 0x1a643674c87860e 0x2bd420186e306e2 0x17543fd87f30f4a)) (q (w 0x9aa5a7cb4f0996 0x2d3a644c74d0eba 0xc7434a4b4f8c4e 0x2bf657e8a80863b) (w 0x104a312c8110c49 0x2ab437248118742 0x182c017823c9917 0xcec193423d8c1a)))))) (q (q (q (q (q (w 0x152a646c36f06da 0x1b42647c4470aea 0x324e1b88c918a9e 0x13aa64ac4031752) (w 0x1a1c342825718ba 0x13f408c853e98bb 0x32663198434992f 0x326e2ba85710869)) (q (w 0x31ca64ec06504ed 0x15442e84c9f826a 0x11946054ca18b42 0x15ec21a4ca38c16) (w 0xecc20c4ca58afa 0x32a62958b90994f 0x28ca655c627181a 0x2e42519c527093e))) (q (q (w 0x1a12656c42b0c66 0xecc36a4caf8caa 0x32ce1ec84029963 0x32d62a5860906d9) (w 0x32de1d381310daa 0xdaa65cc3d90809 0x2f0265dc371061e 0x2e4265ec1c90226)) (q (w 0x1b9265fc42b08da 0x1c343df4cc18cee 0x131c6328091012e 0x330e330843f192e) (w 0x331642d882b0d21 0x31741da8657165d 0x32b45c886d50d5a 0x253c4a88627181a)))) (q (q (q (w 0x331e4a686610cba 0x254421786271721 0x198432e8cc7129e 0x305c29f4cc7929a) (w 0x2ebc4a8844109a6 0x1a5c34c80e1181a 0x23fc2f9821b0d22 0x1ec440187b309f2)) (q (w 0x33264a0894b08f6 0x1632665c34b0d61 0x1f5c3f3882b1992 0x2a0442d8bad0f8e) (w 0x15442ac8895198e 0x1f2c27c84ad0aaa 0x251c4ab859912a6 0x301c5974cc79292))) (q (q (w 0x10bc62e863f0cae 0x30345c886d50d5a 0x237a597c94d0c4e 0x254432e84d30efa) (w 0x331c4a28c81165e 0x25244a389570f96 0x154463d88de965f 0x13e4256843f0aaa)) (q (w 0x1f9c3eb88ff1296 0x254c4a386611502 0x25446568bee9723 0x1df42c684d309e2) (w 0x2e444a288df02f6 0x253c3308a810fce 0x255c2cc893d165e 0x25244a387cb129a))))) (q (q (q (q (w 0x2cbe04588de8efb 0xc422b80490f51 0x2cbc05884c3015e 0x2f2c2c584f709fe) (w 0x121c47f89411296 0x22540ed894d1936 0x254c25689450af2 0x1f043fd87210f96)) (q (w 0x16642e887f10fbe 0x1263be854f128e 0x24f2057c4f71805 0xcc057858d181e) (w 0x12425e80b10062 0x1fc40ed87210fbe 0xb1c2e8886d0ff6 0x1a1434384cb09ca))) (q (q (w 0x189c47f894b0caa 0x253464d8a6512a2 0x12b44a28579112a 0x254c4a385990a9e) (w 0x2fd2018c77d0f96 0x76c49f886d09ca 0x2254018884d03ba 0x25143138c9b0af2)) (q (w 0x253453284ad12a2 0x1df42a789530f96 0x326a018c9470b32 0xf6455b4033995e) (w 0x252401889568093 0x2c6265868c8063 0x225434581dd179d 0x326c2bc886d0caa)))) (q (q (q (w 0x25444a284cb09aa 0x213453284ad0ba2 0x153c3e5894d0b32 0x29843f889490efa) (w 0xc44a789470cc2 0x31f2018c95712a6 0x198442f845789f2 0x130e5a586e2890f)) (q (w 0x6ca390c3d9169d 0x1ec063477d8222 0x21b60d7858c8f97 0x10d247fc3df1861) (w 0x1094222493d8caa 0x36c3868bcd0f6a 0x162c2c6801f00aa 0x1b42212c53b0a72))) (q (q (w 0x1d2c3b744458d5a 0x1edc23f476f85ce 0x156461b47b5922e 0x1af433486de928f) (w 0x13e421246698d36 0x1fcc5c087f4884b 0x291c334494b8ba6 0x1fcc3fa8a6115ea)) (q (w 0x101a334c5d10fe2 0x1a4a338c6c30ce2 0x2ab4371494d970e 0x254634d86e2929f) (w 0x1c3a597ca510ba5 0x1af25a5c2dd05c2 0x19ac33786df1076 0x6da334c69b0cd2))))))) (q (q (q (q (q (q (w 0xe8420a466b8242 0x1ec441986a89077 0x2e0612b868c9067 0x1a225c8c1211481) (w 0x15fa5e7c6e50c96 0xd2c20a457f88e2 0x300e14c841697eb 0x1092603c62b1771)) (q (w 0x174c3f887cf0fbe 0x303e2ab85d6884b 0x1422618c51f0a11 0x20e435e4c378ae2) (w 0x31ee3eb882e98bb 0x31f631783b50da9 0x175c3618679080d 0x298455a8a470f3a))) (q (q (w 0x1a0233cca8110b6 0x13e429d47f78fee 0x331e27c8538995f 0x293a664c69b1249) (w 0x672527c11309f2 0x2b141e64ccd87d6 0xc60188942958b 0x250e4a486f112ad)) (q (w 0xf324a4c1111769 0x250c01849578e2e 0x10d425286848063 0x333e1d886d49287) (w 0x1b4420a852b1995 0x334616384129997 0x1ac2645cc8b0ba5 0x33563678cd38a52)))) (q (q (q (w 0x31b266bc34b0d9d 0x1b8a636c5a503aa 0x96c31e47038e06 0x1a946224cd988e2) (w 0x12740404cdb8d4e 0x337e0b8858c99bb 0x338637186990da1 0x3ce01580f303f5)) (q (w 0x2382024c5990091 0x2ae465c4ce3839e 0xf7c3724ab98b32 0x339e13282c099cb) (w 0x33a630f86211889 0x27c675c2750581 0x27c17c8cea99db 0x5cc0bb870c99d7))) (q (q (w 0xe141f0840299df 0x100c19a86e299e3 0xb3c3844cf387c2 0x2d9c65c4cf58592) (w 0x5e43854b6787b2 0xe0c2014cf782ea 0xb3c1034cf987a6 0x19844af4cfb8592)) (q (w 0x2c4824cfd92d6 0x1a4267fc969001a 0x18fc3424d018d36 0x19844b584650c16) (w 0x11c4235865d12da 0x16644a54d0392be 0x252e37486e70d36 0xebc67fc00719fd))))) (q (q (q (q (w 0xfac34584190532 0x256c45e8307082e 0x73c0e1889710de 0x6ec4b481c9039a) (w 0xca4a5c94b11c2 0x12b44b589610c4e 0x1b9c2a789690cc2 0x25942cc895f0dd2)) (q (w 0x153c4a589648067 0x25c24a5c97312de 0x25cc4b7894b0066 0x19744af403392c6) (w 0xce019894b92da 0x211a682c0a10585 0x2384683c6e702f6 0x1394437854f12c6))) (q (q (w 0x256432e896d12ca 0xf644a84d098066 0x6ec2eb89649a17 0xd0c4208417156a) (w 0x153c1b883bb0d82 0x25c426586e90dce 0x16644a785d69a1b 0x104c0dd83d112ca)) (q (w 0x25c434d8d0d0832 0x132c37486e70a9e 0x182c31f8686929f 0x25842cc84ac9a1b) (w 0x153c4b48a4d12ca 0x253a256c6e90dce 0x24ec32e896d05ee 0x2edc624494f8cca)))) (q (q (q (w 0x25c434d894f12b6 0x13aa4a7c8970a9e 0x189c6868bb785f2 0x258c58984ad129e) (w 0xcc4b9895912de 0x19744b6866112d6 0x340c68486651276 0x2c4e17c82c08067)) (q (w 0xb02019c03312bd 0x16642e84c4985da 0x2f32684c6e90dce 0x44c58d4d0d80a2) (w 0x1e9465c89729637 0x25640ef85d70ff6 0xb1c17b886f12b6 0x307c34384cb09ca))) (q (q (w 0x1ba4373854f0caa 0x189c4b286651276 0x19744b6866112d6 0x32f44704d0f92be) (w 0x32f2688c9650996 0xbe443788e109aa 0x225c4b08d110d1a 0x25946878ca51936)) (q (w 0x1b9c2a789690c4e 0x19844b58033086e 0x199449d865d12da 0x32e44ac4cbd92be) (w 0x77c2eb87fb0f4a 0xbe44ad886f09aa 0x1a34687c2c705ee 0x1ba4373854f12e6)))))) (q (q (q (q (q (w 0x199449d865d12da 0x8bc3064d1192be 0x18fc256894f1a27 0x1a1c4ac896f12c6) (w 0x199449d866112d6 0x19744b68973197a 0x344427582f912be 0x24ec32e896d1a06)) (q (w 0x258a256c95f0cca 0x2564526896f129e 0xcc16180a1173a 0x25cc65e86651276) (w 0x343c275895f12d2 0x199449d8d0312e6 0x18242a786e70dd2 0x25ac256862b0066))) (q (q (w 0x257c32e896d0cc2 0x340e321868a929f 0x343c304894f057a 0x1b9c2a78973095a) (w 0x19844b580330dd2 0x199449d865d12da 0x1954345403392be 0x253e32e896d095b)) (q (w 0x253c687cd0f12e5 0x199449d86e90dce 0x30524a7c65d12da 0x25cc4b78d090d36) (w 0x25c4343861312c6 0x19544a78d0f0996 0x199449d8cbd0066 0x1ba44af865d12da)))) (q (q (q (w 0xce4b2854f0dce 0x25924a7c96919fd 0x106260ac8e10392 0xbec56e4cbd875e) (w 0x343e1f5841499ff 0x253a688c6ff1501 0x69a68ac3ed07d6 0x902074c1a301d2)) (q (w 0x134c4af4d1784aa 0x8be11782bc9a33 0x346e1d483af129d 0x34760b785c10369) (w 0xad268fc1d51169 0x32a43664d21843a 0x348e18c86929953 0x3482369c6990da5))) (q (q (w 0x3cc2a54d2195ca 0x1dac15a40f38a8a 0x349624c84ea8ed7 0x7fa693cc310a95) (w 0x11942274d2981e2 0x2d6a695c54d0a92 0x8dc1b64d2d84fa 0x7f40fd82c49a5f)) (q (w 0x2c1e58383ca9a63 0x844128832706d1 0x2d6a699cc8d047e 0x21c2110c2270442) (w 0xc6434a422785b2 0x34de5a18a0e9a6b 0xac269ccb630d29 0xc641ab4d3b95ca))))) (q (q (q (q (w 0x108c2f18b5a9a7b 0x11c4233854a96b7 0x3506112821a9a7f 0x1b26a1c08d0569) (w 0x184238dc7070e36 0x1afa6a2c0270052 0x138450e4d478d36 0x352e5b186969a93)) (q (w 0x27da6a6c2650c91 0x189c3064d4f844a 0x1a6c2b487029aa3 0x132c309868c8e07) (w 0xc441ed83c89aa7 0x24f65a2893c9aab 0x355e38287590455 0x3566046809b10cd))) (q (q (w 0x3564474808910ed 0x2c5e58b80309ab3 0x2d026adc4d70d01 0x353c4b24d5d8136) (w 0x357e090853a9a9f 0x265c47281cd10e5 0x228c0e488ec9ac3 0x23a40b688c49ac7)) (q (w 0x234a6b3c9791acb 0x35a64c388f702da 0x2ed26b5c5a50ba5 0x134c2624bb58242) (w 0x2f4637d8bd09adb 0x2df61ec8b7d0ea5 0x35be4c8809b11c9 0x26826b8c2750589)))) (q (q (q (w 0x1ff26b9c88705ea 0x35d6505800b000e 0x35de17782e9000d 0x35e617782e91251) (w 0x260c00580071211 0x7f40fd82bc9af7 0x2a6bec00b000e 0x23cc0034d7f91e6)) (q (w 0x36046bf87ee9b03 0xaf402f8c389aff 0x346bd4c398582 0x35f60068d7c9af7) (w 0x35fa6c0c5210a11 0x24326bfc8f3001a 0x266c003800b001a 0x2b2e34d8aca9b07))) (q (q (w 0x1132597cb2f0d81 0x94415e4d8598de 0xe40b04d8784ae 0x362613882c48073) (w 0x362e26a84e11391 0x36362cc859b11b1 0x363e46b85691119 0x36464f785691145)) (q (w 0x294e0ed84e114a5 0x364e4bf859b117d 0x162c21b8c2f0fc9 0x365611a836e985f) (w 0x27c22d7c5af0955 0x365e6c688c90b4a 0x286a5c1cb831395 0x1a6c34f89370c36))))))))) (q (q (q (q (q (q (q (q (w 0x1a6c4434d998bca 0x1f4c6574d9b9116 0x11f423d84f28fa7 0x367e2ec86109b3b) (w 0x106240fcd97103d 0x27c3f74d978762 0x77c4774da18142 0x9401582c29b47)) (q (w 0x369e2ef86489b4b 0x1b3c368847110a9 0x10ac42a86d49b53 0x21566d486b10a52) (w 0x924199848f1261 0x1b8436f867b0506 0x1a02498c6ef0cfa 0x10a42774dab8cbe))) (q (q (w 0x10bc27544ed89da 0x36b626985d489df 0x1a1a6d7c03d02c1 0xe9436a4db18c4e) (w 0x36d627384349b67 0x113a3e8caf50fa1 0x36de2848c63000a 0x18f2024c7930091)) (q (w 0x1b2c12f8db988e2 0x368e6d188669b77 0x23a26dec59911d9 0x15745344dbf8cca) (w 0xfc410a83f294d3 0x27fc37b8a2687e3 0x2b244cb43f39622 0xbc0794ac99736)))) (q (q (q (w 0x2e6e1d086d49623 0x37062ab855d1149 0x3704458855913f9 0x274c2b488a09b87) (w 0x371e2b4888e9b8b 0xc9a6e4c39d0831 0x37361a08dcb81f2 0x373e6e18dc513bd)) (q (w 0x19ea6e8c34106cd 0x4cc3f74dd3903a 0x15142338bee9bab 0x376603082bc9baf) (w 0xdb41b380f1064d 0xfb41f58d7e9bb7 0x37666ec82c29bbb 0x377e18182fd1afd))) (q (q (w 0x37861d883ab1afd 0x1b5436785291279 0x32bc63d8696927b 0x9541614c7b89f2) (w 0x6f43be4de384b6 0x153c36a8dce8efb 0x1bec3e286ea9bcb 0x2b4c02b82b29bcf)) (q (w 0x16643db86eb0902 0x107c65085d1122e 0x37a63b087be8f6f 0x17943268a6b0f6d) (w 0x29e437d8dab0cfe 0x379c26284c70872 0x1ede26986fb0b72 0x179420e84390c49))))) (q (q (q (q (w 0x379e23480408c4b 0x37ae2a58167005e 0x29ca547ca8f1b45 0x1eda6d1ca590cb6) (w 0x26c4af47b78cbe 0x346668c896c9bdb 0x37be17d8301129d 0x5a26f8c1cd12c9)) (q (w 0x1a641a74df38206 0xf2c37180fb061e 0x1ccc3c68af5031e 0x23c3864df587be) (w 0x37c44704df78f66 0x360607b8d809be3 0x346a66ec05d19b9 0x2a3c6b04d1b873e))) (q (q (w 0x35866e08dc4951f 0x240265cc6f31971 0x19745e849018b82 0x24a6006892897a3) (w 0x357a4a8c6ed12a1 0x16f46574d5f8b8a 0x365609a8d94995f 0x3082627c5c1189d)) (q (w 0x16dc6504c218b8e 0x2a362e08a8c9943 0x32b222bc5bf08ad 0x171464b4cad885a) (w 0x33c63768cf0992f 0x3442335c5c50cd5 0x19746b64d118b76 0x2d6e0fc8b5a9adb)))) (q (q (q (w 0x356a6d6c6fb1b59 0x1bfc62f4d5b8cba 0x20ce2f4883298bf 0x121a3dac41f0f69) (w 0x2d0c6d444878b7e 0x189621f86249b53 0x2e9a6d1c6f51b45 0x1bec5324ba78dda)) (q (w 0x130e37984c294cb 0x2ae2622c5e71889 0x17946744ab98b6a 0x33ce3798cf299d3) (w 0x336a636c6f118d9 0x17045274cdb8bce 0x8860f98220949f 0x2c6a30dc5e50c35))) (q (q (w 0x1a746cc4b1b8b8a 0x19a637486689b33 0xd7a46ec5c711b9 0x196c609435f8dda) (w 0x330e2e38cc29827 0x29a212c5b50849 0x3282052c0a50006 0x16dc4a340a78de2)) (q (w 0x32862de8cc6928f 0x36b2663c5b91ad9 0x1bcc5b34d6d8b72 0x29962dc8a6496cf) (w 0x31e255cc6ff1571 0x1bcc5be4c798de6 0x1c0e376870296fb 0x304a334c6e70cd1)))))) (q (q (q (q (q (w 0x1bfc3904c138dea 0x2d3e37f8b4e8e43 0x131a6d6c3d71479 0x16dc21f84d5011a) (w 0x27fc0e188d88b6f 0x35ee4c18d7a9b83 0x323262bc02518ad 0x1b2c3434dc5846a)) (q (w 0xbc3048d169bf3 0x169455a85d29bf7 0x13544454dfd9082 0x13544624dff939e) (w 0xe5c2094e0190ca 0x381626a88e89c07 0x381e1ce83971af9 0xb0a704c43f0c01))) (q (q (w 0x176a705c083043a 0xcf41b44e0d900a 0xc9c002823e9c1f 0x384e19e8e119bb6) (w 0x38562f685ef0d0d 0x385e4e7843f1435 0x23ba70cc44f0a95 0x8b459c4e1b8bae)) (q (w 0x28c1614e1d846e 0x941b64e1f9bb2 0x23a270fce1f1c43 0x8dc6d44e23887e) (w 0x389e00581fa9c4b 0x30e2714ce2506d9 0x31bc31e4c3980ca 0x10dc58c463d8c1a)))) (q (q (q (w 0x9c415e4e2b8c26 0x1d2c3c283909c5b 0x1d2e138829a8723 0x1e1650d8615144d) (w 0x2702717c24f1bb5 0xda2718c87d09ae 0x2542719c6cf0682 0x18545114e3587be)) (q (w 0x346984e37942e 0xbbc6bb800b1a63 0x343fc4e3985d2 0xbbc1748d770016) (w 0x280c4ce83971aef 0x2c006881a9c77 0x184271eca0f000e 0x32bc4e94d859b0a))) (q (q (w 0x278271fc9fb13c6 0x28a720c9dd0d36 0x390e1618dd9004a 0x25e2722c3d11609) (w 0x2dea723c53d087e 0x4c41b44b7b8606 0x392e27c86909c93 0x284a703c5eb1c0d)) (q (w 0x39365078a0b0d36 0x206c566869b1ae9 0x3934003800b001a 0x2c00682009c9f) (w 0x7ea728c5eb000e 0x39560058e53801a 0x287272bc5230d61 0x27ba72cca210d36))))) (q (q (q (q (w 0x257a72dc8d70b3e 0x1d3c3cb4e5d8116 0x1e5e34d89708e9f 0x1c3272fc6150d7d) (w 0x13842ea4e61821e 0x3996016836c9cc7 0x2e32733cb4b0f65 0x39a62a4854d08ca)) (q (w 0x3752735c55d195d 0x9c7104dd59b2a 0x11b423586d49c43 0x39b611a82c488db) (w 0xda2737c2d910cd 0x8dc1b34e718266 0x1c6638c89509ce7 0x212e376884b12a1))) (q (q (w 0x39d62e98aad12a1 0x2e6a42fc85f195d 0x39e631a8e7799aa 0x8ba46fcdbf11bd) (w 0x10fc281422f85de 0x39ee35382068a07 0x1b52614ca611851 0x18bc73ec6cf19a6)) (q (w 0x156c35e4e7f8762 0x3a063768c4519d2 0x3132741c31906b1 0xe947284c4d85fa) (w 0x1f1c2644e858736 0x2b044a84e879502 0x344494e89880a 0x22a400388a90016)))) (q (q (q (w 0x22c3a18a8c9d17 0x3400381fc9d1b 0x2c00389129d1f 0x257a748c9c5001a) (w 0xd9a749c9c7044a 0x5b44644e958646 0x3a660da8a8d1d2f 0x1cf274dc6270479)) (q (w 0x3a7e3498e9d9056 0x3a5a584c1151611 0x38546be4e9782f6 0x87413282bc9d43) (w 0x22844a489609d47 0x48408888a09d4b 0x3aa608585489d4f 0x2ea2755c6f715f9))) (q (q (w 0x2264756c6f70ad2 0x22ba757c79312fe 0x3ab63c989fb1d5a 0x2c0068007123d) (w 0x7540e888629d63 0x68402d808083ab 0x1bdc5364081834e 0x2c460018b109d67)) (q (w 0x3ad60b8817b1169 0x25ea75bc16f117d 0x3ae644c88e30226 0x3a9c44b811312c1) (w 0x7140e4887c9d4f 0xacc5418a8c9d77 0x3af6005800e9507 0x1fe2758c9f51d61))))))) (q (q (q (q (q (q (w 0x280c005800d000e 0x35d60068d748ff3 0x1d4a541c0891505 0x26c52f4d3b9a76) (w 0x1bbc3754ebf9ada 0x3b0e090835a9d83 0x23ba3bec16d0ef9 0x26c4e04ec58382)) (q (w 0x6d2764c8ef1d8f 0xb5c2024ec79d8e 0x3b3618b835c9d97 0xf241e5805304d5) (w 0x91c19a82069d9f 0xe841b34ed18bd2 0x3b563178cce9da7 0x2cca76bc6651381))) (q (q (w 0x1aba76cc6650136 0x1f42d646af8a52 0x38fa76dc1a1033a 0x87c15a4edd8fae) (w 0x34d627c8d349dbf 0x1e0c35f85f71a79 0x17de53087531072 0xc7c35487751069)) (q (w 0x1a64648431f8662 0x17c42f686cc8d53 0x32412c83088eeb 0xdec5e34309819a) (w 0x324617a8416978f 0x131a770c2fb082d 0x163a771c43f0cc2 0x2240da4ac5958a)))) (q (q (q (w 0x26f2773c17b1dcb 0x1afa774c9db09a6 0x73c4754a7394e6 0x3bb62d087b09dd7) (w 0x1b8a777c38d18bd 0xf8454a4ef18b96 0x3bce3c98a60952b 0x2bf263fc4d918fd)) (q (w 0x330653088491982 0x3bd62d185a10f65 0x276c77bc65d1379 0x2f562b28bd49df3) (w 0x26f2776c5a31dd9 0x4b41b64efb8cca 0x116c35e4efd8476 0x3c0600e82289dff))) (q (q (w 0x3c0e1bf83750e1d 0x26f2782ceed0dbd 0x1adc3704f078136 0x390469146b78cfa) (w 0x1b742ea4d2393ba 0x125432946dd8cfe 0x18446a2844c8ca7 0x16642ea444d98de)) (q (w 0x35160e688ea98df 0x131a784c70d1de9 0x3bec4a24e2b9c56 0x168c5a480e49e17) (w 0x1e742af85650b32 0x3962018cc90986 0x1b3a786c1770e01 0x1d346334f0f8c4e))))) (q (q (q (q (w 0x319e0b688c68e9b 0x24d24abc9570ea5 0x274c49ac5bb039e 0x23ac4c983d90de6) (w 0x3c4e0e789d29e23 0x3c565f5835517ed 0x1e2c3ce8f130805 0xf2c0bd89d09e2f)) (q (w 0xc641ec86f31e2e 0x264c475896113ba 0x2cc46d88ef89e2f 0x20c16382c10c86) (w 0x2bdc3ce8a8d080a 0x5ec1e587910f16 0x3c4c1ec86f313a2 0x2bb44ee831911d6))) (q (q (w 0x25844c9897b1e2e 0x2a2c0bd8bea9e27 0x3c4c545c8eb13a2 0x1bcc4b089dd0632) (w 0x3c4e4bd899307b2 0x231c2d284d515f9 0x3c661f687409e2f 0x6d41e6808319cd)) (q (w 0xfb41d7874099cf 0xb0a78dc4170832 0xea45e14f1d8106 0x79c78d8f1f87d6) (w 0xfb412887409e37 0x7a420b8419172a 0x20c04582c310f2 0x3c861a583f484a3)))) (q (q (q (w 0x339e53d871719cd 0x3f277cc2f71df1 0x1a84351849101aa 0x1b940c781b308b2) (w 0x2bdc2ea85d30dc6 0x1e443fd88530e6a 0x5b42d283cb19ce 0x26a409e8f1b118e)) (q (w 0x3f637486e713aa 0x2f245508251118d 0x3a8c1ae42518dd2 0x1cf43c687110792) (w 0x3a9c4de82510e76 0x258418c80fd1142 0x27744bd8ef913a6 0x3a9404589bc81fb))) (q (q (w 0x3c6c0f4837110f2 0x277418c84170826 0x3be4374897b12c2 0x3f41e883df118e) (w 0xba43a040fd92f6 0x94678d8f1f05de 0x193c3d9876104d5 0xf2428a85a308be)) (q (w 0x29b457e86810cfe 0x13840bb87130e2e 0x274c5f58ec10ea6 0x1bbc4ea89a90f26) (w 0xbdc17a89db10f2 0x3f418c829d058e 0x25ec4ee896111d6 0x20c10e82ba8d43)))))) (q (q (q (q (q (w 0x22847538aa106ba 0x231c1e4825104ca 0x5b453d87830e2e 0x274c3788beb0ea6) (w 0x25844ee83190f26 0x25ec47580fd0d42 0x1c4c55a86dc8d43 0x274c7608a8109c2)) (q (w 0x276c43c86ef0f26 0x1b7616382f705ea 0x1e4c4e986f117e1 0x3a9c36e841306e2) (w 0xf441ef88c704a2 0xc6447580fd0d42 0x3f64bd896113ba 0x3c4a350c3eb1e31))) (q (q (w 0x94445040fd81fa 0x1b760e181c9118e 0x1ba61e68ac70371 0x23ac07e86dd13a5) (w 0x138463740fd9e26 0x169457e46dd8dde 0x1bbc3c989d309c2 0x3a9608e870098df)) (q (w 0x35400b84590f51 0x1b8c24980470a3a 0x6d40d985d30baa 0x2ad44248191031e) (w 0x1e443c5873515ee 0xf7c0b685a50796 0x2afa023c6f10b76 0x1bc42dd817b0b32)))) (q (q (q (w 0xcf419d8b0481ab 0x11d4237868c8927 0x1cd6080813a88df 0x20a2753c4d91ccd) (w 0xd240b1815f0042 0x339c3a940218686 0x3c4e0138d169df3 0x1aaa78cc59b19bd)) (q (w 0x1d5c38446ab8a22 0x3c6e402821a8eaf 0x3c8e10e8265057d 0x2de2642c6991909) (w 0x397a792c79d0f16 0x1d0c6104f278dea 0x166c57e4f298cba 0x3f607e89e09e57))) (q (q (w 0x1bcc5768efb1269 0x6da576c99307b2 0x5dc3808095023a 0x3c5467a8af702e6) (w 0x198c49a8a3d1a22 0x198c49a4d11839e 0x192c2658c1e9e2b 0x1a642a786e114ae)) (q (w 0x276c5878f0f0daa 0x31e2796c9d90de6 0x23ac0e789e1058e 0x153c6064f2f9326) (w 0x132c3708a570d32 0x2c3c6d8868d0c96 0x3cc64ec86f313b6 0x3c52788c3711e21))))) (q (q (q (q (w 0x36c2688cd1106e6 0x275c4ed8b0f127a 0xb5c63c49d793b2 0x3c4468889d7161f) (w 0x73c5768efb1e5e 0x27544d4879313a6 0x1bcc4a28961122a 0x23ac4f0899307b2)) (q (w 0x3252576c0fd12f6 0x307a64ac7530f4a 0x10d2688c65509ca 0x2d163458b45094a) (w 0xd5a77dc0fd1e15 0x2fb2788c37f043e 0xd7218bc173062e 0x2d6a78ac2b7035e))) (q (q (w 0xf7478a8223043e 0xc5c5f683c902ee 0x1c5c3c18ae51aaa 0x4745ad43178ea6) (w 0x17dc1ae837f022e 0xc643a98783044a 0x1c3c10f8d3c8bef 0x17dc10d88051e06)) (q (w 0x24544ea8a8b07b6 0x99c13487530f06 0x348c4758319062e 0x216c41589dd1c82) (w 0x3f44a2896113be 0x274c378879312f6 0x3c3218bcefb13c2 0xb1c76f45f782e6)))) (q (q (q (w 0xecc38084110e12 0x228408b811d0376 0x26a455081b9036a 0xf0c783891513aa) (w 0x1c22691c3d107b6 0x88c10f8edf8bee 0xf246aa8f1507ba 0x1c5c3c18ae517da)) (q (w 0xc645454d558ea6 0x9a41338d230de2 0x1d4c57b8ae51aaa 0xc5c4ee83191502) (w 0x1e4c4e986f11df6 0x258448a89d51352 0x25ec4f080fd128a 0x3a9207ec8eb15da))) (q (q (w 0x87c5ac4317822e 0x258613382690446 0x1052545c5650ba1 0x16643714aed8756) (w 0x1c243bb821a9a47 0x1a4c35586969d4b 0x1ddc355c8350436 0x1a4a3bbc7090e1e)) (q (w 0x200c103821b0d3e 0x3bee13382b0906b 0x2d12355c8050d55 0x25c6774b458a4e) (w 0x86a783c1b3036e 0x3bb435f88030bea 0x3943d08565148e 0x24d420184c31992)))))))) (q (q (q (q (q (q (q (w 0x390447586ff039e 0x274c4ea89a913ba 0x277c4bd89e107b2 0x214c1638ce681cb) (w 0x16640bd89511d12 0x27440e783d90dfe 0x27744ef879312f6 0x3bfc53647a193a6)) (q (w 0xa143878ef50aca 0x31e441c88490dc2 0xf6437f884b14c2 0x339c3d08f0a99cf) (w 0x24544ea89a9039e 0x277c4bd89d30f26 0xe1472088eb13ba 0x27844ef80e50716))) (q (q (w 0xe6c1d2874081cb 0x1d443ee856c8f43 0x1a3432c8c9899cf 0x13946da4c998d16) (w 0x17cc5988a609b6b 0x2bd455a8f2d1d13 0x1e843ce879f0f46 0x1e4c16382ed080a)) (q (w 0x27841ec89d30dfe 0x199c07e80e512f6 0x2ad47448f309dff 0x1e743cf87a315ea) (w 0xf644e986ff0f26 0x215c64a4e898cce 0x133c26048578dfe 0x1efc3d984810876)))) (q (q (q (w 0xc3c1028ece8877 0x42c08783690726 0x1d843c48f0719de 0x215c2d185a10876) (w 0x1c5c3e3817702f6 0x2a0477c884914f6 0x26f45988a610ea6 0xdc412489d70be6)) (q (w 0x3bfc74484031972 0xd4448a89d51352 0xf644e986ff0f26 0x394359897b13c2) (w 0x23ac33380fd128a 0x21e436e89d0840b 0xe4e4e9879305d6 0x8dc4ec865b14c1))) (q (q (w 0x1e8c55a8393057a 0x1e8420182710f3a 0x274c37f879306e2 0x3944bd89e107b2) (w 0x8144ed80fd128a 0x1e7477b8a608727 0x274c37f8793080a 0x1e264bd89e107b2)) (q (w 0x2d2c64ac3151d9d 0x16844de843b0ec2 0x1c5c0bb817b0b46 0x1d4c77c8cc10f8a) (w 0x24544ea89a91d82 0xf644e986ff0f26 0xb74163894513ba 0x3a546d28ab09983))))) (q (q (q (q (w 0x8dc6978ddb1bb2 0xb1c77b8cc113b2 0x25ec4f083930f12 0x8144ed80fd128a) (w 0xe4e03d80cc840b 0x34a2102c20511d5 0x34bc1b38dd91b4a 0x3b9c4e84789846e)) (q (w 0x3f43d082ff10f2 0x23ac10280e50f26 0xb1c202879d0e72 0x1bfc4bd89e107b2) (w 0x29824a2c99313a6 0x25147968ab18cc6 0x1e7c3d18af5156a 0x1e4c16384050f3a))) (q (q (w 0x27841ec89d30dfe 0x264c10280e512f6 0x27624a2c9db11d6 0x195c3ce8db11562) (w 0x3f41b887a10806 0xf644e986ff0f26 0x1e86072897b13c2 0x212442b859913a1)) (q (w 0x1e844eb866314c2 0x1bfc3c989db128a 0x25ec4f083d913a6 0x3964c9820501ca) (w 0x23c06e84d91799 0x24046b683cb012a 0x5ec5468a411572 0x1f7c3c587390b32)))) (q (q (q (w 0x10143d18ab50f3a 0x274437f83d905ae 0x27844e9891501ca 0x23ac4c9820512f6) (w 0x36a41a0885481bb 0x264c77580dc81cb 0x387415e40dd93a6 0x1e8612f8c08840b)) (q (w 0xdaa42bc03d02c9 0x139c346436b843a 0x15f436a46298c52 0xd9a316c3a70c5a) (w 0x2c3a4a2c33d0686 0x26c54649d78cbe 0x2c3e1168dda9563 0x6dc10e810b06d9))) (q (q (w 0x841b24c09856e 0x3b9a010c33d0422 0x33063788599173e 0x1c6a49ec93d0d0d) (w 0x43c24b804b0512 0x6441e686e5021a 0x1cdc38b8af51792 0xf7c3fd87f314f6)) (q (w 0x3b843a0428982da 0x3741cb839d0d42 0xc04350471b81fa 0x37438d84150832) (w 0x189c17b8bfe8e37 0x1a6c46c47378742 0x1dcc1904e1d91aa 0x289c2cc89ee8ee7)))))) (q (q (q (q (q (w 0x3b3e26a89cc9d13 0x183a770ca5f0bad 0x155c7674ef7886e 0x2732767c5d30baa) (w 0x1cc40c04ef99ada 0x22c4e041818e0e 0x1074210853e8e63 0xa9416180309dff)) (q (w 0x3c1e1638083043a 0x3860fb80e10ee5 0x20fa16fc2df080d 0xf9a3b9c12115ae) (w 0xdcc38443e78e9e 0xa641488db08e9f 0x2ca46b78b4095af 0x3572785c8e50062))) (q (q (w 0x1d7c1364d5d8cca 0x174c2ab888884db 0x38046074ecf9d9e 0x37fc6074f0d91ae) (w 0x3b3c78685a5144e 0x11d623a8040981f 0x362c43b84d31109 0x3b3e27c8c4e9b17)) (q (w 0x3c363328663138d 0x3c56270865f15f9 0x2732317c62f1d61 0x1bbc4fc4f2d8aae) (w 0x166426a89be9e5f 0x1602798c5d30bae 0x1b44367852708e2 0x3cd62cc87d29e67)))) (q (q (q (w 0xb02614c5991851 0x37b44704f3785d6 0x199432f89c89bdb 0x3cee10e8ef69e73) (w 0x166442686630849 0x269c48889bf1396 0xc45d48665139e 0xbc411682c29e7b)) (q (w 0x3d0616b8a3c9e7f 0x1632747c00b1d1d 0x36aa29ac7e70a6a 0x8944104a7994f2) (w 0x2546fb48218cc6 0x347427f850d0912 0x116453d858d0b1e 0x2bf43a98ba91616))) (q (q (w 0x37de0b7859b17be 0x2ea4540853517ed 0x35d65058d748a6b 0xd9a5fec2d717f9) (w 0xb5c6b74f4383f6 0x134c3fb8d6c9e8b 0x222c2cc887a9e8f 0x3d2e24f84ea9e93)) (q (w 0x6926decdbd11f9 0x135445c4f4d8b26 0x3486690836c9e9f 0x2fda29ac17b0a69) (w 0xa8c2024f5182f6 0x1ce43c6879d079a 0x42c69042a38e76 0x23fa690cb410ea6))))) (q (q (q (q (w 0x376a7a9c7df15ea 0xab45b34f558466 0x5ec1518a8d054e 0xa8454642a387b2) (w 0x2a0463c895715ee 0xa8e0bd83d90546 0x2d9e2f485e50d79 0xe141c583d5040d)) (q (w 0xc3c7244f578f62 0x189c36a4f5986e2 0x274409089629eb7 0x1b8c24888169ebb) (w 0xbfc1c944918dbe 0x2c2c244858e8727 0x205e2cb8bdf15fa 0x27727afc03b018d))) (q (q (w 0x24544e888c71bee 0x3af27b0c9a913aa 0x235275ec007001a 0x140c34f638b4a) (w 0x5ec4ac4f658006 0x3da603e819e9ecf 0x3d0a7b5c10302bd 0x1c9c0934f4383fe)) (q (w 0x1c9e0818162824f 0xd727b6cce91b55 0x1bcc15147658eca 0x3d0637e8f408547) (w 0x1fba7b7c31917d5 0x2a2a7b8c12d0252 0x2bc2c64a8b899e 0x89470440af8b1e)))) (q (q (q (w 0xdec2ab86c29c13 0x10fc3014f738dfe 0x253c1bd8e3c9eeb 0x235c2ab88c69eef) (w 0x1c00688009ef3 0x4140b14f7b8016 0x133c536457b8af6 0x343ff4f7d8aaa)) (q (w 0x1a5a3ffc00b000e 0x36b27bfc31909f2 0x2b3a6d6c6ff03ae 0x3e064f289191356) (w 0x67a491c2531245 0x1c2a7c1c3ef052e 0xfa27c2c17d02fe 0x13d43d44f879796))) (q (q (w 0x2f3421e8c969f13 0x16442ca85970f6a 0x23023dac4f90b1a 0xa643434f8b8386) (w 0x3e3e1458e8e9f1b 0x27827c8c1c3117d 0x21da78bc8791e2e 0x3a627c9c8e91dce)) (q (w 0x23b4464809b0386 0x262a7cac97d137e 0x3e5e4c289871cbe 0x3e660e181cd10c9) (w 0x105a737ce6f11ed 0x34747ca4f9b83d6 0x3e7e0e688709f3b 0x3e8637d86f11441))))))) (q (q (q (q (q (q (w 0x23f26e0cdc111f9 0xc2a7d1c98d151a 0x321a7d2c211042a 0x347c4334fa783d6) (w 0x26c4714d1f9f32 0x89c4c34fa992f2 0x272416c8876844f 0x3eb60e18bc89f57)) (q (w 0x166c6c98e991169 0x2a0457e8af71f2a 0x3e767ce88be9b27 0x73443b4faf9d32) (w 0x13547554fb191d2 0x3ed60df88ca9f67 0xb64438816d10c9 0x11c4624d699ad2))) (q (q (w 0x319c4bd4fb7939e 0x269c4e18fb698cf 0x38c43778aba9f6f 0x27e44e989ff13ee) (w 0x13842e84abb9382 0x36f447d88670aae 0x377420a4fb991ee 0x3ef632f884c9f77)) (q (w 0x352660c1cd1981 0x144c18f4fbf839a 0x313c47f86e301b2 0x2c2c57a818f121e) (w 0x347439d87330f1a 0x63e1ef8089037e 0xc7e0e781c91135 0x144e0e781dd111d)))) (q (q (q (w 0x228c44c8ab1111d 0x1c48d4c4f913e 0x223268ec00d0016 0x22d27e0c1c90386) (w 0x7467e0888f03a2 0x27323ffca070ffd 0x21ea7e1c89f0ad2 0x355a7e2c8711562)) (q (w 0x1a0415a862103e6 0x2ac44f54d5785b2 0x5ec4c54fc7930e 0x279c68e4fc993de) (w 0x3f2e2b4898a9a3b 0x36447e18c4f1562 0x22242b488629f9b 0x174c2ea8fc309aa))) (q (q (w 0x3f464408ebc9f9f 0x75444681db10c9 0x3f4e2cc89ce83ab 0x3f564598569144d) (w 0x3e764718fa91f39 0x2e827e5cfcb1131 0x235a7ebc89f1ace 0x16944e74fd98b4a)) (q (w 0x16646ff4fdb918a 0x25e27eec5d70ba6 0x199444f4fdf8cca 0x273c48882889fc3) (w 0x1fec53d8ab1118a 0x22d46fa8d7e9fc7 0x16342108fe311fa 0x36346278f9d1d6a))))) (q (q (q (q (w 0x1f7c3fd8a7b0fe6 0x16647ea4d8d8fe2 0x15644f04fe59f9e 0xc1c3ff4fe79166) (w 0x3f645134fe985f6 0x3f967f28fdc9fb3 0x3b9643c8ee511d5 0x3fae18081e91b2d)) (q (w 0x39ea7f6c1e90831 0x241c4bb898b19ee 0x6dc0da8a8d021e 0x3941b64cf78bd2) (w 0x3f0c2698a3e9cf7 0x223a7f7c5d30baa 0x218a7f8c1cd03b6 0x3fce7f888670392))) (q (q (w 0x21ea7fac39d1579 0xad27fbc9bf011a 0x27ac43d8ff705b2 0x2e9c6ba4ff79e72) (w 0x3fee4a28dda9ff3 0x27844ef8e410dc5 0x192c2368b7e9ffb 0x1a6429486df0b02)) (q (w 0x11b63138f0f0daa 0x2dfe2cc8b9f1481 0x23c04a81731e11 0x27245a08bf709ba) (w 0x269c48889c31e72 0x3ffe69b8928973f 0x40060f482fb0821 0x321a801c3eb1ae9)))) (q (q (q (w 0x19d435e4c8783d2 0x401642d8a4710b2 0x401e1f683eb1a39 0x2dfe4bc8b7f137d) (w 0x3b82804c1e91551 0x2fda770cd591b16 0x2902805cd5d1ace 0x272c806ccaf15b6)) (q (w 0x7246ae8979137e 0x1092807c1130ab2 0x249c4d98a170b32 0x2872212c9e91436) (w 0x3cd651089eb1e6a 0x11c20983ed118d 0x26a44ea897b05fa 0x40463a089e1122a))) (q (q (w 0xdb42a6802f1a55 0x6cc04d8d66a027 0x134c5365015836e 0x1c6e0f4871aa02f) (w 0x1054209830103d9 0x4066107821107ea 0x308c36785750c71 0x29047ca501b8742)) (q (w 0x40763fd8a7b1f3a 0xfb420982930349 0x32c14b8412a03f 0x40747f7429785f6) (w 0xb647e3501d903e 0x21b47ca4fc79f8a 0x1fc453d87df1f5e 0x207c80e8fef0ff6)))))) (q (q (q (q (q (w 0x3e747f18f9490db 0x3fbc21087fb14f6 0x21ea436c81f10da 0x175c7ee8dff1e62) (w 0x3cc27f1c7390fe2 0x3f947a489f11b22 0x126c0344f319f9e 0x3e8e7d189f09fcb)) (q (w 0x297e6ac8a5f1e61 0x40764e78fc316fd 0x3342800c3ed2001 0x35640f68b3307da) (w 0x104a668c29d188e 0x4062810c2fd1f1a 0x3eaa7f6c3011fda 0x2b9453d82b51f8e))) (q (q (w 0x3ce46ac8f310ff6 0x26340bd89f09f57 0x406606a8d7a9f8f 0x7a420a83eb1c4d) (w 0x406468e4e27a002 0x7a467f50199272 0x21e414488c719ff 0x373c2cc8cc10ba6)) (q (w 0x24544d4897b0e82 0x72409e89d113c2 0x2ef4239854aa047 0x5ec43840438086) (w 0x6dc0d9808910f6 0x4cc09a8200977b 0x2bd42368ee88403 0x35452085990e76)))) (q (q (q (w 0x11b64f0897b13a2 0xb1c76c8b7f139d 0x2e6c1a5854f1022 0xe843138f0f1cee) (w 0x3b661f58e0296ff 0x854623830b03da 0x3ce40e4900a8617 0x334418590189dd3)) (q (w 0x3ce47748e271b16 0x72409e829d16fe 0x39c410e83a11686 0x403c0e4813d08da) (w 0xe8414e8bff1da6 0x11b60858ed30056 0x7a443c8cc113a1 0x27544bd8047118e))) (q (q (w 0x2dfe4f089151352 0x1cc06281e90b5d 0x326c322863f0616 0x2d0c3088f0f041a) (w 0x6da039cc230742 0x406c1838d591fc6 0x2dfc09a854300e6 0x308c2a7810b053a)) (q (w 0x363453d8f9480e7 0x1cc41d45af8ff6 0xc9c19e83411022 0x11b418780f106c6) (w 0x1ce80781c9027a 0x36446c788ff1445 0x174c7e58fd50ad2 0x393c1e88d2288db))))) (q (q (q (q (w 0x33fc55489391a3a 0x207c2364cd183d2 0x2c2c57a87f119a2 0x6dc39d87390f1a) (w 0x4f452f901d0136 0x35645a0446d8392 0x3fe471e4a5f8392 0x357480e4cd19272)) (q (w 0x1cc08581c9027a 0x36361f68c6080e7 0xcf470986271ced 0x30dc8094ee98742) (w 0x308c787854f16fe 0xbf449483410646 0xa7477488111076 0xe841b4830f1686))) (q (q (w 0x3ccc29586b0986f 0x3ac07c901f0a9a 0x3ffc193860901ea 0x311c18581ed1cee) (w 0xda45a180e50d66 0x1532075c3a106da 0x153c5bf85710a12 0x38cc41d8c230c12)) (q (w 0xdb419e83410646 0xc2e1d08369061e 0x27544bd8047118d 0x15344f089151352) (w 0xc9c304900101f2 0x3ac1858e771ffe 0x1acc14e8c3701ca 0xda4187836d1686)))) (q (q (q (w 0x38cc73b430b8742 0x1354443452b8742 0x3e4c4df46099396 0x33dc691491592f2) (w 0xb2c20983d1200e 0x3f1415a82c705a2 0x3ebc7d189150cca 0x1fcc5728a7b15ea)) (q (w 0x4f46ac8f310ff6 0x724807830b0392 0x1cc1b6821d027a 0x3e42ee854c8597) (w 0x24a419390112042 0xc1c2098e15067a 0x724807830b0596 0xda4187836d027a))) (q (q (w 0x6bc1e742cb80e6 0x29ec38b8faf1f3a 0x33fc32487fb04ca 0x181423684850bae) (w 0x1a2c34384cb09d6 0x24a417e86571672 0x153c2c18433085e 0xc3c2a6854908ca)) (q (w 0x32341b7800901f2 0xc2c16583972046 0x403c09e81c900e6 0xa6c25184ea85a3) (w 0xfb41328be50d16 0x334415b82fd0cae 0x3f347d789150cca 0x35643fd8ae514f6)))))))))) (q (q (q (q (q (w 0x1922232c21d1e62 0x102c30380c700c6 0x9cc32b829b0d0e 0xc1c70a800b00e2) (w 0x10d4282854c80e3 0x1a2c34384e50bba 0x1c40fd800d0cae 0xe5c11d86290086)) (q (w 0x1a021c3071c2a 0x10c11f8b390cae 0xb4423283071c2a 0x1cc185829d2046) (w 0xdc409e81c9201e 0x3342021c2cb072e 0x2452038ce3d0ad2 0x1fc453d87c1098e))) (q (q (w 0x35646c58f310ff6 0x33fc43642739e72 0x10dc13980ab0597 0x18f472890230a9a) (w 0x2772139c1c9027a 0x27844ef8dcf174e 0x289c02388d685a3 0x262c4dc8933141a)) (q (w 0x27bc660888888cb 0xb42236c98b144e 0xdc41398a351a56 0xdbc002832301f2) (w 0xc2c14e8c8d06da 0x4f40e4900f00e6 0x3ef44e842738086 0xb464f08dcf13b6)))) (q (q (q (w 0x7a440f85af1fdd 0x8541cb8e0f082a 0x13a414b44eb8156 0x160c219842f1252) (w 0x15342a48bbb153a 0xc9c00480f90152 0xb2c038429786d2 0x2ac275829706e2)) (q (w 0x87414e8f391f56 0x1cc185804305a2 0x8ec09e81c9201e 0x39046d1407184e6) (w 0x277c6e789db13b2 0x28845d38a1c852f 0x175c2698fda8597 0x7d47db42d18ba6))) (q (q (w 0xad4158809b1f52 0xa5c6938b8a8867 0x1c411f8005005e 0x1cc185829d04e6) (w 0x10c09e81c9201e 0x387452c88d08087 0x1ce6ae89c880e3 0x134c4bc8b9f139d)) (q (w 0x29ac2e985d700e6 0x1c04267891680e7 0x24ac50289c90b42 0x9ce2478a21136a) (w 0x24444d38f09139d 0x9cc26984dd1386 0xadc02981b484e7 0x287c80b89cc89d7))))) (q (q (q (q (w 0x2bdc57284ea8b07 0x13ae0478a810ea6 0x26344c48371174d 0x6d410e817706da) (w 0x2bdc139808f09d6 0x29b45d4810d021e 0x7242c180731502 0x34ca039c29d146a)) (q (w 0x9ce30e8c8d005e 0x175a275c2111ea9 0x6dc39c87f10162 0x135453640b18392) (w 0x404c43c8b31137a 0x2c40858d330c3a 0x403c0e4829d1ab2 0x4f41818fed09d6))) (q (q (w 0xe746ed82550462 0x1b82058c0430422 0x42c52f45838d36 0x215414e8a3500e6) (w 0x2c4109813d1fda 0xe741088ddb09d6 0x18742a440738086 0x2245a0810b1a66)) (q (w 0x2e6c51d88890cc6 0x376c11882551bca 0xe742758211053a 0x15a41ce8fed0a9e) (w 0x72409e804300e6 0x3f6467f88888087 0x27345368ba909aa 0x2c61658a1e80e7)))) (q (q (w 0xe845a18e7b17fd 0x22146cd8a588463 0x13aa12ac88914de 0x84473c42cb873a) (w 0x1c72945af873a 0x29845a9461d8016 0x3ea40bd89be8c53 0x21b60db81b30136)) (w 0x26144c38a5310e1 0x7a40d049159316 0x23f442688ec94a7 0x297e02188e90cca)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(16,467996952189899587335354499216),(24,11677712430),(25,119309226336310),(28,65289410570967669760229511),(31,954875282531164297),(33,477900168243207539109505785881),(35,20771215915279992755492794126762762269),(36,309514329630174497402702397472),(56,113647513248677118723424284),(57,41209982802751840479093110918802505760),(64,544755279439118145865691332752),(82,11678122127),(83,12987070831177098764368),(87,470969905499491962500187657180306317983750),(88,74962255757726027130535992),(106,309514329630138465305336471574),(110,14362869846),(112,282270278373146871828672757766),(114,75264487744119317680513191),(116,8117414157133615882380),(117,5050914260865546006550356866285712),(121,972895730300936330),(126,14362787926),(131,65289853400927223210492040),(132,544757697290793403921059741836),(147,118477903405421912725274630),(192,1825580289944514897476308764278790),(193,1278107),(194,7822338331537795268742),(199,11693407058573287926783766324800653555195200094225),(216,2596388617443280652359075392307214),(232,85772108308513),(234,702645114417979425),(248,80273610948643),(253,91819019944070),(254,94018043199622),(255,98416089710726),(256,1022435325195247754),(258,614091105974070521880817033386),(259,14905419600110310195234),(260,92918531571846),(261,95117554827398),(262,99515601338502),(269,23757373539),(272,2089335797133173826439968242941962),(275,1080943079298834479),(276,10847144907794660253702),(277,10847144912192706764806),(279,1040437628540108969),(280,616566683599667823901714743446),(286,8560329705972183711912),(287,1035923583082487942),(288,1035927981128999046),(296,7896075754493575372886),(298,7626800101776548955743851886813200),(302,900821639964467334),(309,1342097980676988938),(310,1819486138248028170),(313,8486452642841458229398),(315,95669055742090),(324,32245807291462555348314668855016078309596625838096),(331,74962256289207961657262166),(337,309513422935706200340051525663),(357,127006546518185),(360,871556940486748127026957975584),(367,96718788228417968478093329),(388,4868293345967603203088656224075916),(389,2776705505613823770387464963530356084848197663),(395,117570471175457090184601610),(398,13651113095329265180691),(399,864774697848676383),(400,11289920815357093109778),(402,101716839293074),(403,12081062034),(404,12215279762),(412,127243722429311588778786836),(431,2535600817008984093460176042704961),(437,828762948696719399),(456,2028399433919380983149711151349784),(457,72845455256526777952116878),(499,2515266397298923014271456770277404),(504,12886450332),(505,2031745),(525,8892199941622528737425),(530,569491107461075283172141940768),(531,14794739153262386675778),(537,50181521169154870801504773526220177439),(541,37272016126127536312398403560831172454390293872650),(546,1121515068766748853),(550,1040455773099180175),(555,103367400792108542938767439),(562,74959156740743291165999135),(566,614061785242710221537354833951),(567,132504641470601),(570,1049431081818857606),(575,1486230763086635018),(576,1486237360156401674),(579,38689869442725882091987023),(584,517250467903347459517481587828144619454530),(585,1085473625216540847),(598,132505111470256),(609,37783211921949166198521888),(629,127005942538409),(630,16107839632),(631,117112015749264),(633,2028466291749516060052333485178886),(640,12470404365078758055954),(641,255945292821161924860963477949636570818247759795601442),(649,83569393803297),(661,1121523863517585558),(666,21269879237803836422943049239526375455),(675,68916704763853643288092819),(701,75263491412736369298186390),(703,1117020815256895700),(705,114852675792889122835497020),(724,2028478672963555933725056765018140),(727,1121528811319910569),(728,106389641527148872540094481),(729,12323542065895017365574),(731,826977195503139602116999766033),(749,23757471843),(750,136355079839911),(751,1884387),(763,117570471193471488694116358),(772,79172488405073),(781,2454431560583041301546289728946210),(782,1026919682631073959),(785,13282160193960348811304),(786,297137346941367964621597106216),(788,38690090835187111226441784),(790,1121523314298642585),(791,9187528014426208043104),(796,1080992019110232232),(797,74962293209726508034818248),(798,9150666051479267508390),(808,1639371844329504812),(809,307042076661126502511570075692),(820,309521584070648515997811310680),(821,10551929453568162258958),(824,62480206489913438793579396460169330720),(828,21270102383928393736209292058897612832),(848,7896075762190894997590),(852,136901546647641),(853,1010270902270517682980363075634),(855,16645005529),(856,16443408564),(859,517290344804090521445893640713561082110000),(873,1121523865061097589),(878,871547570758171732196060299281),(884,232750863449850680044907839502),(885,233105055924318),(896,14351864145614343323654),(897,309521584070576447955929595929),(898,14499438098204019736582),(899,14647012050793696149510),(900,14315123789751604543522),(901,14942159955973048975366),(902,15089733908562725388294),(903,15089887040847405711394),(904,3449143),(905,3481969),(906,10588926520659726876686),(907,3547451),(908,13688047119174080364604),(909,963876433666646102),(910,3350797),(912,41377110001486067257503549450413891616),(915,65288783476248604570755222),(918,3514649),(919,3547417),(920,52778638647311),(921,3416349),(922,64684246671374755394920582),(923,616566985941803192001534238888),(924,3383583),(928,963869287847886934),(929,157788509421662),(933,8707709976289622728844),(934,277331515718200797126260490274),(935,960671696029278924051612762146),(936,14499591248083033849922),(937,237503102435422),(938,69823878667341090608521391),(939,10884029392041627942946),(944,3350827),(945,13023896738389387689998),(946,272363433217689461274695614478),(947,166584602443870),(949,2596428236965589632691370880974862),(951,2271877479334687806636249575604240),(952,3186995),(953,26296202859679909463449626),(954,16711983320),(955,503638508511097501600358499547805483597858),(956,3383607),(958,86441664356074460052430873),(961,3547447),(962,1117019159747502185),(964,1040432681274704047),(965,3383611),(966,3416379),(969,95),(971,9150404784419448447030),(973,80273610948675),(976,1040455771153162409),(978,3547457),(979,3219811),(980,2028448957264014187361744988487686),(981,3219787),(982,14647165200672710262850),(983,3252579),(984,14942313105852063088706),(985,15052993570294320398402),(986,2121229753846785013215196039881861304519716899409874731014),(987,2535581004225035443403865492676622),(988,3318091),(990,80273610948709),(992,3383631),(993,2810191),(994,3481935),(995,3514703),(997,53199119357155448965939336),(999,3383639),(1000,3121495),(1001,21269980649851854681295169527417667606),(1003,3514711),(1007,3383643),(1008,2842911),(1011,3514715),(1013,1044962122311065775),(1015,80273610948638),(1019,106692426456441132325404720),(1020,1035926881885814886),(1022,80273610948722),(1023,1080962878159519856),(1024,702641815480746012),(1027,3039591),(1028,3449191),(1029,3481959),(1032,1121502422705299632),(1035,316945899096188491374052769818),(1037,1116972981198831736),(1039,1278045),(1040,38689426680315922522431502),(1041,2810167),(1042,111526764432600378628030481),(1043,65289669010057027776749704),(1044,977373487780929670),(1045,3449203),(1049,297140974714950986839901093940),(1050,67133518578307852587661242631723483170),(1051,11806479192865622130736),(1053,1121502422705299616),(1054,13651153631026661179442),(1055,10551929453568162258970),(1058,26296350451642499535708185),(1059,38689205292378633242099729),(1061,37783396492997436017180732),(1062,4612181467718820233248),(1063,70124486732194071539032209),(1066,75264487744119317680521383),(1067,65289410679054060817121425),(1068,38690238436164598141534300),(1069,230906032668766),(1070,3579060201952221806617),(1071,316947410733078355577708142614),(1072,38689684907728950354436127),(1077,2332704912893443004169322554933270),(1078,10551960974367507341334),(1097,684627416971264024),(1116,37782990583552574813896735),(1117,132506990485703),(1134,2596420803582329096965970278793247),(1135,11677851678),(1151,63145348290971402350547985950191345693),(1152,12765561280205473407007),(1154,819735405792378934),(1156,80273610948666),(1158,864771402066083904),(1159,11585118278274758623261),(1161,80273610948686),(1162,5030631862443018974706120589246489),(1163,14315123807345938333762),(1165,80273610948698),(1167,80273610948704),(1169,126455515504777),(1170,36574286084320138514333728),(1172,1026919683100868776),(1174,1085489020191482032),(1176,284383374490713567236819640542284531886791210102628386),(1178,38689684948249251701784607),(1180,98967590600828),(1182,9187564043776204144816),(1185,72846340947973834312122568),(1186,103916131229862),(1187,12618009843415447429145),(1188,232749654376493142173167067150),(1189,131953610055734),(1190,111832427540413526741770338),(1191,819754099772031030),(1192,14020088512500852293692),(1195,38689684934735703973380122),(1200,2028404386284037923464322595741730),(1259,37783101250491923128770592),(1300,783705507583754289),(1301,12322934001327489499206),(1302,15435964527),(1303,1612349146718330947),(1304,1612349146718330915),(1305,125359158403281),(1306,131956831797359),(1307,2629919),(1308,1117019159009239136),(1309,1117019161626460249),(1310,38689684934738452819607584),(1311,1117024659184681049),(1312,10551947470165694996502),(1313,10552654568846659166230),(1314,2596381181641910286021285139103758),(1315,3449209),(1316,3088705),(1317,52782665293851),(1318,1026940026482163865),(1319,284753715345052483775252078606),(1320,3088737),(1321,66498041368780108440174737),(1322,2596448045819348736853068325781536),(1323,12986944725439260139551),(1324,13872496542763753201752),(1325,126450682552347),(1326,2892063),(1327,3914958178248356160407612460105753),(1328,227057741971550),(1329,3088695),(1330,508960090381549647),(1331,38690090862212007525548088),(1332,316949224343168704206558650393),(1334,38689684948265196499632160),(1335,8855473062466563088465),(1336,1080943081916342302),(1337,38690090862212008196685880),(1338,100615380738099),(1339,1026940026280878283),(1340,316946806270213585908124745775),(1341,3547423),(1342,91277958128501720202207274),(1343,1080949679992873053),(1344,235304079179870),(1345,2231290379322260624283360104275985),(1346,792328777972380189047449387040),(1347,101167351095319),(1348,8412683683694915035271),(1349,871548477747684348347361648713),(1350,10551947470165694996494),(1351,12886081569),(1352,7464243683368047276311046189948976),(1353,11437526296992653131814),(1354,123617277192009961460531234),(1355,16617114724944771795730637837180223498),(1356,14020088512500382261301),(1357,118211527385238),(1359,126457864577158),(1360,10551974489564368805902),(1361,2629947),(1362,725165861937872960),(1363,1121523864993988761),(1364,1085473625686147217),(1365,869295895233167516),(1366,3121505),(1367,115154907121677145612091424),(1368,86441553765684210439553055),(1369,55314591967526261657600136),(1370,3514721),(1371,240188780772721979183956623392),(1372,309514329630138468605683433504),(1373,594280739987465415502737424398),(1374,1085473625417785504),(1375,2596388618048186500197491214073878),(1376,3121473),(1377,316941969902793790644325449754),(1378,232760536037143348928926007322),(1379,2580767),(1380,1572993),(1381,2596457950851484377201856932700189),(1382,80273610948732),(1383,2028448957264014187371642338213922),(1384,1040432131049119914),(1385,3481903),(1386,2629943),(1387,1121528813870096557),(1388,3449175),(1389,2810143),(1390,869291496716894365),(1391,3088727),(1392,2547999),(1393,190773858254942),(1394,3547439),(1395,15975375790182915948558),(1396,792729753295634571),(1397,869298093920985248),(1398,1121502422705283232),(1399,1040432131183337622),(1400,1117010367546597430),(1401,2892119),(1402,3416445),(1403,3514655),(1404,1121530462063755417),(1405,1116998272918749241),(1406,38689684948265196768067616),(1407,824241204979908742),(1408,16107036702),(1409,131954281144384),(1410,1085473625686343855),(1411,18136064262251954405949466),(1412,215419702899913913437641719833),(1413,3416411),(1414,2842967),(1415,828762948831142057),(1416,118761685573767),(1417,1085463728873414798),(1418,1085473625686253728),(1419,1425454),(1420,1044962120432017583),(1421,26599578080260235488075790),(1422,1040432130981970062),(1423,15435948062),(1424,126450683011155),(1425,85766269542459),(1426,105558955417664),(1427,105560565874735),(1428,105564794118208),(1429,108203325476542386792874022),(1430,136904834932766),(1431,2596448045819348736855267885908000),(1432,126458199400534),(1433,2231297803637913398598737577820174),(1434,972895731307430035),(1435,118211795427475),(1436,74962293209726508034556072),(1437,16443138194),(1438,869295345141883022),(1439,126454307012635),(1440,38689684934720308931379214),(1441,16711983288),(1442,8892357585753643548848),(1443,3039547),(1444,3383667),(1445,123616834470152191827386402),(1446,1035927975893524519),(1447,41377110001486067257503549450413899808),(1448,103916265373852),(1450,316950433453554850310979813432),(1451,316932297315501120111107112986),(1452,16616688732438838669006218255830958086),(1453,29922832695026112912244742),(1454,113643749955256794804297784),(1455,13872496542762679066649),(1456,136347294523422),(1457,3416435),(1458,34758831188952051322503190),(1459,1693423836756484184),(1460,72844901903755158689751196),(1461,1085473625417785500),(1462,819690870202114073),(1463,972895731106103367),(1464,3121467),(1465,864757652734271518),(1466,13651108582383788974135),(1467,7969930299079226622057),(1468,11585073225236054728730),(1469,1085473625686335657),(1470,37782990570027480871485482),(1472,1085495067505270953),(1473,8121131086),(1474,111227706128470859347492944),(1475,101167351906355),(1476,7084252354570109820987),(1478,1026942225639637192),(1479,1026940026280837319),(1480,86441553801713007995387935),(1481,113643749955257344492765209),(1482,106115020226720),(1483,58337054090517623562469515),(1484,136904768684244),(1485,1121523865061171383),(1486,119311374540934),(1488,10551929440923711389721),(1489,828762948898046099),(1490,8412733230438581674154),(1491,37783396492997436017147960),(1492,38689684948265196768133152),(1493,38689684934753298307235866),(1494,4612181467718820184138),(1495,2028466290842674116885172300431366),(1496,1292566082363932698),(1497,30831261152755906758393862),(1498,232759023588511171590498803726),(1499,8892272008013733568687),(1500,1085497268139204777),(1502,86443509188103419986173974),(1503,1121528813870252208),(1504,316941969755201819257287737366),(1505,869298094524833945),(1506,316941969755170267668999782422),(1507,316949224121807763225604128800),(1508,86441664356061815668711446),(1509,12765709902292852490266),(1510,23576857725373137717116934),(1511,7707912406611942490279523723739196),(1512,13577312604388730871887),(1513,1085494518957400233),(1514,871548477747684348346489184288),(1515,871548477747684348347361263641),(1516,869295894494970001),(1517,1035925232752582790),(1518,316949223900419812743392395296),(1519,228707009413214),(1520,316950433047640904598794010653),(1521,100616656593031),(1522,132506990485680),(1523,55616491349509745386070151),(1524,106114683740217),(1525,38689684934735703973445658),(1526,38689684934735153613586458),(1527,1035946675981140168),(1528,38689684934733504681754646),(1529,118761685926023),(1530,1103488023927365792),(1531,38689684934720308931411990),(1532,1950088878576943126),(1533,2596388618048186500197491214073870),(1534,7464243680950084947614544307953711),(1535,8486331036855090659496),(1536,972895730301067417),(1537,1067459226371465376),(1538,824256049930616982),(1539,1085497268072095913),(1540,411108622873759460981426883047322416308238),(1541,1044962122311319752),(1542,1121530463808970968),(1543,7140022245898293741623633509015584),(1544,100949364644907249755070534),(1545,500916249596007452038377671161135122415682),(1546,100059182276633),(1547,556757449782777159774275282973507859963922),(1548,11437373169657520209951),(1549,100949475365906288218857546),(1550,11622025295916583059516),(1551,1121528814205984976),(1552,10551893412126692425745),(1553,1121530462130938039),(1554,86441553675596823252877329),(1555,15975456864322930016288),(1556,316950433269060381928135024700),(1557,106115489857593),(1558,132505111232621),(1559,4036471886348476569751980345999374),(1560,14564352146),(1561,940873120095320660024565923891),(1562,118761685827607),(1564,792729752087707787),(1565,2028466291749552967052931537059858),(1566,136128068501605072126751667825461470355462),(1567,63145794043468081046720747826571771949),(1568,2271889873848535090615370251567138),(1569,32946106614362808659296262),(1570,2535581007851665260734022372622370),(1571,72542670448848202592682128),(1572,1085463729074946190),(1573,118761685434451),(1574,132506721984685),(1575,1288113059466051608),(1576,3039579),(1577,869298094457725081),(1578,118211594076231),(1579,118211594018951),(1580,27112816739),(1581,70427898814747242860322966),(1582,15200693644017212915800),(1583,11806353092076122865689),(1584,68915893012521213693763723),(1585,118761685942470),(1586,6775141881294514705235927282319430),(1587,963856087935868955),(1588,1012658830855501810954313785354),(1589,115154907121677145612156960),(1590,309520072249205630018011766801),(1591,529876119915465318717051871249),(1592,15975560463055398887450),(1593,1040450275608019079),(1594,15200693613226860347424),(1595,96718677800186443045756969),(1596,37782990570027480871469088),(1597,284755831186615783449415794710),(1598,1121523315305160857),(1599,911162559152462536124746440781),(1600,127008090284233),(1601,118761684885527),(1602,1666466566462398514),(1603,1085473625417687185),(1604,247603725590029681966163705866),(1605,2596457946921811380668208729522208),(1606,100616455241874),(1607,1121523315238314134),(1608,869298093920878737),(1609,136905572950073),(1610,777516413887801487880154890284),(1611,12618090908207934595091),(1612,75264524628591471362441389),(1613,1121521666105204940),(1614,95669055742107),(1615,1040450275608289415),(1616,12618090910408166268998),(1617,1044962122311344342),(1618,1121521666105114777),(1619,1121502421899804825),(1620,1121523865866707160),(1621,9187564043226448634072),(1622,136905372664009),(1623,12618090910408166268950),(1624,1121523865061171353),(1625,96718788498638895130804256),(1626,70428452361209932601024662),(1627,9187518998982964994201),(1628,11806479192865622065184),(1629,824250001340702771),(1630,869291496448458905),(1631,1121521666038046921),(1632,2535541389237194631481143540834321),(1633,3813882065300684681442640847924237334619635743),(1634,38689906390267671071146066),(1635,12322934001327489499150),(1636,309521584070535900715876286496),(1637,9187473962985214902432),(1638,58337349238422802915295372),(1639,1121523865061171369),(1641,16443449524),(1642,1121523865128206516),(1643,1121523863249158325),(1644,1117024664621359281),(1645,2535600817311215543840439949131810),(1646,111611974123661),(1647,104575551798932480008347677),(1648,940909693458982192140555878460),(1649,819708462857895969),(1650,114852675792881974466011165),(1651,2434136767347830231678982132613144),(1652,2535600816102142132265419658395682),(1653,132502896386187),(1654,96768768483467),(1655,123615100291544634567647238),(1656,11806479223652350337056),(1657,114859759342597481028821024),(1658,117269494144196338226946082),(1660,96718788228419618550841369),(1661,122105197422654854925770786),(1662,126456051916854),(1663,106114483200145),(1664,13651153631026661310546),(1665,132505111232683),(1666,792729752825897095),(1667,274852008530183857402108174353),(1668,106390084312058685821747280),(1669,940873120095347694267317887035),(1670,23576857725373137717157894),(1671,869295895300276381),(1672,1121528813870227601),(1673,1044962122311000233),(1674,7121294492848293650486),(1675,1049465169229701254),(1676,1080963972637270070),(1677,869296444452053046),(1678,98967590600794),(1679,85771571437601),(1680,30575955900956432317775981890093965326),(1681,114852675792886372848328764),(1682,114912589840528),(1683,968389931650171026),(1684,98416425255046),(1685,1035946125889290374),(1686,16616688737389691836617105506075492358),(1687,1040432681274695830),(1688,564555066033151200969620537478),(1689,8486326528305781686406),(1690,111829918476942290041921591),(1691,15369437304),(1692,1878064824006098994),(1693,38689684934729106098307110),(1694,11437499272096421175334),(1695,128107534688406),(1696,1594328697606103079),(1697,91277958020411480787435537),(1698,963823652342865937),(1699,113643749973274493660758072),(1700,1080926589241925649),(1701,1878064273109434418),(1702,129757540335659),(1703,1035927976296177703),(1704,1121528813870399654),(1705,132502963167313),(1706,11693407044962990211445988678546325955112494972959),(1707,18481638859383779332865674453552894937009785431238109623828486),(1708,9664061455),(1709,111225898279992691517685777),(1710,38689094571364202219560982),(1711,12617969311018801094687),(1712,117657945710681),(1713,83569394008097),(1714,85767141941275),(1715,10469621787),(1716,72541305209574035393077275),(1717,871548477895258300936769241117),(1718,12987016787981905813536),(1719,105557411618831),(1720,96218408665227),(1721,797233348962942992),(1722,98967590600818),(1723,69521647212432485109850214),(1724,68915892971992665942253714),(1725,98967590600762),(1726,8412526042313250930856),(1727,98967590600734),(1728,14832787611),(1729,864790096045736000),(1730,1040455773099180166),(1731,101716571013289),(1732,96218878623886),(1733,131951059804241),(1734,8412584596254762442891),(1735,9150287705671201398812),(1736,1116976276981891161),(1737,3164372844068756774621095926169614),(1738,968374537145409671),(1739,1121502421899878560),(1740,569488992394374353920775962668),(1741,79172958330896),(1742,2028466291749516073564784185065478),(1743,127006881923171),(1744,788210208870621214),(1745,4464634545523806421080),(1746,96768768532615),(1747,129757808771242),(1748,9187577558973266985127),(1749,111225898279992691584794671),(1750,33249039131126705017978909),(1751,65289410570967669760229521),(1752,1121528814205984944),(1753,1121523865061089449),(1754,1085492868750647441),(1755,8486475169637634564296),(1756,1117024664621359272),(1757,131957033476281),(1758,6510321694),(1759,7449468958),(1760,10469998625),(1761,136349643120727),(1762,824254949143756935),(1763,684613670324084766),(1764,869295345208991904),(1765,14161445043),(1766,16443400371),(1767,136353804386393),(1768,1103483076057931942),(1769,124524082295756912920952912),(1770,64986515114354246910296094),(1771,1049465171511795922),(1772,96768768655499),(1773,101167352152230),(1774,869298643206905886),(1775,1085473625149415454),(1776,1121502422503882782),(1777,128104850071694),(1779,896308694488260742),(1780,2711851),(1781,4381532844222440085561630317002896),(1782,100059182391311),(1783,7121262966551994310710),(1784,100059182276625),(1785,65288783476248604570755208),(1786,567622228614437842636289078378078121730074),(1787,11693295541236997619246844124922327049249698865181),(1788,9187564045974489211056),(1789,128106460790951),(1790,933445479859527314681725452317),(1791,79173159493713),(1792,702640713217220636),(1793,869298094457921712),(1794,53331750010897),(1795,68613661539609205741576364),(1796,886398317425758365057341120559),(1797,96768767614991),(1798,27381350499),(1799,851281496925184150),(1800,69520023853918002529812648),(1801,69520208325863988520140968),(1802,16175112368),(1803,126452159406151),(1804,8486475169636828758150),(1805,106390194915956985872777246),(1806,85770028097564),(1807,55617340003333672558264463),(1808,101167351849095),(1809,56630687883294),(1810,75264635363083714307678375),(1811,4624867290104531573915252033724550),(1812,75264635363083714307678358),(1813,55499954513777630171415823080615436302),(1814,96768768712870),(1815,828762948831158441),(1816,79172421288017),(1817,9187523484988258820246),(1818,114852565094406981989916701),(1819,1117019159076413545),(1820,8412584591307564245134),(1821,69520060747404500412448832),(1822,1116991675178483832),(1823,1540348726748053526),(1824,117655865303126),(1825,792729752825946256),(1826,1085473625417834557),(1827,103366958029716727928406038),(1828,968375087236792473),(1829,13651113095330339184727),(1830,16644874357),(1831,1116991675178483829),(1832,124806650757288),(1834,8412526040113757872262),(1835,16443400372),(1836,131949516464240),(1837,1116978477884440669),(1838,819684821075894287),(1839,113643749955257346237980728),(1840,1012654900665982928595003260938),(1841,871548477452536443168008437777),(1842,896317493198766215),(1843,18777373889419200718953653516160606242),(1844,8412710711340798935190),(1845,103367622207080622914215958),(1846,824254950485901447),(1847,1080943078694838302),(1848,968375087236792467),(1849,1040432681274720431),(1850,21270183533375360128731592733323919392),(1851,9187523489936128270516),(1854,136904768422068),(1855,1121523313761747113),(1856,4192710258614144095408718211193115768867061794),(1857,11437499272096421175318),(1858,1121521114201645228),(1859,38689684934746150340706318),(1860,136347495702621),(1861,810742502202212376),(1862,2596420804489171022107735018954769),(1863,1026919682631098536),(1864,98967590600782),(1865,1035927975088218151),(1866,828762948898177171),(1867,85765866643483),(1868,86443951909967786085179406),(1869,75264524642109965081100456),(1870,3039519),(1871,1292596872448065586),(1872,8892141388229699272872),(1873,96768767647783),(1874,30831298194872739230449698),(1875,153824247165813226898073070772647151149090),(1876,118761685925911),(1877,36574064763939595712331808),(1878,5608355196642161033248),(1879,5608355194441929539616),(1880,98967590600800),(1881,36574064763939595443896352),(1882,85768014356507),(1883,702611573541429275),(1884,117657945194519),(1885,79167052046361),(1886,8412526040113757683728),(1887,2292152473993411439342929221771286),(1888,1909594969066029150),(1889,11437373169657520111647),(1890,52780920479773),(1891,86441738300672343869218842),(1892,6442835983),(1893,96718788444595699669393440),(1894,11437247068317056942099),(1895,104576695600647841765384221),(1896,14905496164052754554914),(1897,1121502422369714342),(1898,1121523315305357481),(1899,7449870383),(1900,869295345544593565),(1901,64080005136009323428872337),(1902,1932161894329286678),(1903,16616688732437931716369072554770653190),(1904,39879760857472372004222493809533247510),(1905,100949106390486919353589774),(1906,708166385315672578778623901722),(1907,708130115585571620661728894993),(1908,616566984466045651706327711912),(1909,963823652343128097),(1910,122408351372412926619615298),(1911,11806461196059701379097),(1912,940873120095325166373375016993),(1913,27717009518),(1914,123315045737123898500644930),(1915,127558852329543),(1916,106394622251642011513487392),(1917,91277957930339488240082982),(1918,1040432681274515591),(1919,1540282755446235158),(1920,10847144907794660253719),(1921,123617129618052973334986786),(1922,67299874919211186969567708760530026562),(1923,51680335159311),(1925,58034859384952284955017238),(1926,15435948079),(1927,1121530463808970936),(1928,11437526291494759424041),(1929,1049465169229701263),(1930,316946805790553202893676347409),(1931,35560013299710090259900759001013018656),(1932,104575662488404121520398365),(1933,27381252195),(1934,96768768655375),(1935,106115020071065),(1936,134702859387036),(1937,792729751214448679),(1938,11843327642267988451354),(1939,13872496542763753201720),(1940,316946805679805151470585856017),(1941,316945899096188491374254096413),(1942,1116946039875231822),(1943,131950053400672),(1944,871584746666182607667114786848),(1946,4868095251379960000044380352413718),(1947,788225053955334286),(1948,16107036719),(1949,127558851551271),(1950,430841822876631743046552838176),(1951,824254950418817166),(1952,34156213111183593414451232),(1953,828762946549137542),(1954,864753254150823951),(1955,2596428236965589709276755949649952),(1956,79171347521552),(1957,121510062260368),(1958,6936682921528617173085),(1959,309518258860462692325686239249),(1960,316945898985494498537707397142),(1961,69294386692920082924646498069824102429),(1963,164713282643592123120496317047152742703138),(1964,968374535466721331),(1965,1121528813870317752),(1966,963870381855465495),(1967,53198971783200660266270860),(1968,35560013260090568356951463256960270367),(1969,702630268997738589),(1970,1269895),(1971,819705163584626715),(1972,66498483964537087903039633),(1973,55617266144289887205113992),(1974,33615965076464763404653469554305891776033209049122),(1975,316947410733078338533331492890),(1976,824242854582894622),(1977,113643491624268673533354039),(1978,108202919603130170765598758),(1979,74960116241692341310070841),(1980,9150548916648612143132),(1981,8412526040113757782044),(1982,316945899096188489175164067872),(1983,111829881506892948957519927),(1984,27203930336646697224339496),(1985,544751652698588818922605330580),(1986,122407096840672632358789126),(1987,471003302292031396619141248257605373231130),(1988,156546505898354161178027518096747805097990),(1989,7084252339176946802719),(1990,1085495066230128813),(1991,1026919682966642856),(1992,702614872076328991),(1995,931005871798895127404382470200),(1996,702640713216827423),(1997,869298093987930257),(1999,648571676547883039),(2000,16107184225),(2001,157238484533262),(2002,1080963428250927248),(2003,1085473625417654417),(2004,3892699151),(2006,86441775194167088290963478),(2007,708148854157294202285409427470),(2008,79171347398689),(2009,299614738546193168075355062289),(2010,702614320642777105),(2012,7140022271285735953530846177845278),(2013,7121271967153038532638),(2015,309514329630138465305269288977),(2016,702645111263338527),(2017,1116976276981882958),(2019,8321753115),(2020,136347495161883),(2021,1116976276981882938),(2023,7140022244689367922009004334350368),(2024,810742502202146832),(2025,53332555817038),(2026,1116976278793887833),(2027,86443952171191960722472991),(2028,1116978477548707933),(2029,85768417288270),(2030,871553313709217223895927160864),(2031,7449559087),(2032,83570333179928),(2034,66800715464475091397607563),(2035,963853891463290969),(2036,7121253957702868148336),(2037,1121502421430018193),(2038,869295894494904465),(2039,7140022271286031101436025530712096),(2040,83569393541137),(2041,83572548182049),(2042,1085473625350676640),(2043,11142914363602015477798),(2045,103916198355110),(2046,114857103412291026710872124),(2047,6789212565475876470904),(2048,869295894763380881),(2049,7121294487350735511666),(2050,21270183533375662950554365443141468241),(2051,869298643206905946),(2052,1085473625686122641),(2053,386275981941973374323862528022),(2054,284753715345052498618726211606),(2057,8486470663287348846742),(2058,86443951909961189015412758),(2059,316946806270182060711270277152),(2062,5030413954166762340142168970354710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387203,get4 s2387203 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387203 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x321c554839d1bb9 0x20ec7f58ddc94d7 0x298436b8dd2953b 0x134c30a8da314ca) (w 0x33a45c2841096a7 0x20e427586bd1bba 0xdc41c385a1103a 0x2d845d38a6514c2)) (q (w 0x23ec5a988f511f2 0x29ac47b84d3153a 0x6ec0e88ff110ce 0x236c473813d14be) (w 0x10c474866511fa 0x2ffc6e68bee94bf 0x29ae31a86330c4e 0x23dc269866515f9))) (q (q (w 0xe845cd86d114d6 0x1564475856911f6 0x23a414e8a5f0a9e 0x7a454e4a6b8086) (w 0x10c6de8a6a953b 0x3fc454e886694d7 0x15a447d8a6b03a2 0x10e021813d14be)) (q (w 0x2a0455a90050ba1 0x3c7c1f687fe94bf 0x340fd8ed294d7 0xfb40058929000e) (w 0x150c5ce4a9d9e3e 0x2a744314543805a 0x6ec41d81cd1f32 0x3a2c1f581d096a7)))) (q (q (q (w 0x2e1666088a296ff 0xa444318fed16fd 0x2dfe0dd84150832 0x3e644408f1f1d79) (w 0xb643b14b8b839a 0x16c632f80890b62 0x1d8e0f38d8d0821 0x24ac502804711a5)) (q (w 0x2e765108987136a 0x22ca5cfc3f50821 0x5344318899170a 0xd2c408883b060e) (w 0x3c3c5cd8e770a56 0x31c43fd4b858c4e 0x2dfc29a85d30616 0x197c2cc8cc102f6))) (q (q (w 0x226445988ad1146 0x319c772430b8086 0x21a402388649777 0x222c438887510fe) (w 0xc3c10e8b9d0b62 0x2ef4085836906da 0x207c2e987fb14f6 0x16c614e8c4703ce)) (q (w 0xda453d810b2029 0xfd42e9833d0ff6 0x106454e8291103e 0x2d0c2d881eb1076) (w 0x13ac0218b850616 0x42c42f88c690d3 0xcf432f83691c92 0x23547bd88c911a6))))) (q (q (q (q (w 0x20ec20c8a9d0522 0xc2c43481bb0386 0x13ac0218b43170a 0x223438b8f528617) (w 0x321c3fd87f10fe6 0x33045bf88630ba6 0x22cc45788a30b32 0x166473a485f9132)) (q (w 0x401c49c8d7507a2 0x21a678f8bc307da 0x25f25c2cd591f5d 0x30de45f8b9d82de) (w 0x174c3fd8a7b1709 0x13ac2368869103e 0x11b6021885f0616 0x3e645c583ed0829))) (q (q (w 0x217c7d3846d0376 0x297a236c4eb0086 0x197c34d885f8b32 0x22c445688af1146) (w 0x21a471e4a5f9166 0x197c79a48699e3e 0x2bd40858ffd2016 0xcf43f983691c92)) (q (w 0x21a440f83f50ba6 0x105420c83d10522 0x10c52f85b103d6 0x24e432f885e8b63) (w 0x29ac8038e4f1c7a 0x197c425485f9e3e 0x207c46b88d311aa 0xf44148885f1b82)))) (q (q (q (w 0x6ec0e184150832 0xc2c2368a5f0b62 0x20ea185c4eb0086 0x39dc295834b029a) (w 0x11b63138f0f1736 0x2f0a295cd0f1d15 0x20d22d8cb43153a 0x9341c8485f862a)) (q (w 0x2e8e0948ba294bf 0x2e6a633cf6d0cfd 0x12442ea4c718c4e 0x1cec39c8af50fe2) (w 0x33462cc81cd1dce 0x321c6c78fe11bed 0x15946688b7f10c6 0x22c4451869b0abe))) (q (q (w 0x227444c88b3115e 0x33de33388a71122 0x155c35081311bd5 0x2f0c6ed83ed1c7a) (w 0x1a862a781e71e3e 0x347c5408af71709 0x153c63884eb0d42 0x5b40c74b859f4e)) (q (w 0x262c44488d713de 0x3904668418f944e 0x27444d489d512f6 0x11a6e9c87913c2) (w 0x25e44d389c31222 0x392418789cf118a 0x157c2b285571ba6 0x347c5c28665031e)))))) (q (q (q (q (q (w 0x33dc7d386a1103e 0x31c4333804306a2 0x2e16275830b0a9e 0x30260e680891811) (w 0x42c04484e10361 0xa74075886316a6 0x3a2a075c8ad1152 0x3ac80081e917ea)) (q (w 0x1b44451859902f6 0x3ae27588b31132 0x9a406d801d1aad 0x30240da8b41056a) (w 0x73404484e105b2 0x298440e85f306a2 0x1d4c5728a8115ee 0x197c63341b18cbe))) (q (q (w 0x17242e78fee97eb 0xfac20882c717ea 0x40040f48e8b0656 0x1fc440e81b110c6) (w 0x3ac458855f14c2 0x2244185854f09d6 0x197c44c88b3113a 0x3ae0218b85115a)) (q (w 0xda40858ebf113d 0x22342d28047061e 0x22cc45680eb1f82 0x229c448889d1132) (w 0x1a82075cb850086 0x166442541b18b62 0x24e471e865f17eb 0xf4453590071aea)))) (q (q (q (w 0x40040f384151e3e 0x6c627585b10362 0x30267d2834b1021 0x3ce46ac8d8b1b25) (w 0x2d0c275804316a6 0xc2c5c280eb0362 0x20ec1488f2098cf 0x1b4463381eb194e)) (q (w 0x2e1407581b10a9e 0x197c4ed4c678616 0x41c1934cf79ec2 0x320407c85090082) (w 0x4c47248c9f0a92 0x207c0c7855719ee 0x13ac0d8854f06a2 0x3f6478a8888820f))) (q (q (w 0x347c0834c9f943e 0xc2c5c280eb0362 0x3574796410798ce 0x70c7bc4cf799ee) (w 0xda4724810b19ee 0x106414883f5067a 0x41c0f581b1082a 0x2e1418580eb18ce)) (q (w 0x228c3a18ee681d7 0x218c45581cd0cc6 0x2cc2083c0431132 0x153c2bc8ba91e7a) (w 0xbf47ff83411846 0x2d4c40f8ee91022 0x1acc2d785b117fe 0x35a421941b19686))))) (q (q (q (q (w 0xdb40da830f043a 0x42c5728a7b06d2 0xc2e2eb8ee10ff6 0x79c2d8825b194d) (w 0x376a219cf1f1cee 0x308a2d8cb4310aa 0x30241188c47029a 0x41c0d885b10422)) (q (w 0x6c60758043053a 0x7a474583eb1075 0xc3c023888d2002 0x22cc5bf8fed17fe) (w 0x229c448889d1132 0xcf45ff42318156 0xc0417d8a9d07ea 0x8c40f58ca71076))) (q (q (w 0x10c14e8b430362 0xb646d541b181d6 0x21a2118c61509c2 0xfb41818b8b0d42) (w 0x1a860f38bc30832 0x286c4418cc113d1 0x1d0e5d48663130a 0xdb401780f91a65)) (q (w 0x4c4724854b0a92 0x15942ab8dd310d3 0x63c3a1854f0abe 0x199c3508d1f103e) (w 0x6c4083829d06a2 0x362c185418f81d6 0x1062185cd1f1ab2 0x79c78f8c471c5e)))) (q (q (q (w 0x28d4083830b0d43 0xc2e14e80eb031e 0x347c5dd8557193d 0xc2c2a788690d42) (w 0x63c51a8a8115ee 0x3ac0d88107053a 0x11c5438fac820f 0x22444538fc1111a)) (q (w 0x3fb4295418f913a 0x2bdc0c781e92002 0x22cc45586631502 0x41c07580431132) (w 0x6c630a8a78831f 0xc2e46b81c308c9 0x8441078301173d 0x14ae7088bfe88cb))) (q (q (w 0x1a860f58f1f17b2 0x2ffc295833d0829 0x63c0f586a108ca 0x3ae08380eb053a) (w 0x153c2ab88690e35 0x223c6ee8bc2820f 0x63e27580eb0086 0x1c5c350c8ff11d9)) (q (w 0x2a043a988490fce 0x11b447b865f14c2 0x212a236c8fd11f2 0xf7c23688fb1b7e) (w 0x23e40c788b50b4a 0x238c47e8043111e 0x377c20c418f81d6 0x219a236c1e71e3e))))))) (q (q (q (q (q (q (w 0x23dc1188da3020e 0x10cc47d8b6108da 0x2074021888f053a 0x23d433188f914c2) (w 0x18e2083c0eb031e 0x6ec68f8fa708ca 0x1b3c2a7857d0ba6 0x1b8c47d86991846)) (q (w 0x22d42d283df1096 0x29843f88849020e 0x63c47a866311f2 0x3ac44788e311fa) (w 0x159466840eb8086 0x229c4518cc10abe 0x22c434d888f113a 0x33fc43186670086))) (q (q (w 0xe741cb8e8b1132 0x10c1cf88b3115e 0x3112083c0eb0742 0x212c3708eed10be) (w 0x2d8c53088490d36 0x3114782418f97be 0xf6c0c74231840e 0x1afc30a86210462)) (q (w 0x157c2b288391092 0x22b432f8ba714c2 0xdc4457869b020e 0x22c444e8891114e) (w 0xe5c74582790742 0xe7c44c88b3073a 0x2542083c04301d6 0x1a2c45784cb155e)))) (q (q (q (w 0x22ba0c7c2fd0cae 0x63c456865f1096 0x3f0444685a507be 0x226445988b1020e) (w 0xe841ce8e8b111e 0x10c0758397073e 0x2f2452088c88087 0xb4453f8ba881d7)) (q (w 0x3be2083ca610fe2 0x7ac5ec418f9fb2 0x303c78b89bc8463 0x3dea168ca610fe2) (w 0x138453f4433919e 0x20e45d48a6d04aa 0x31bc4f0446594c2 0x155c43c89db118e))) (q (q (w 0x31b2232c6b308ca 0x220c4ec869b0aae 0x11b650d8a1711a2 0x10923a1c20f16d1) (w 0x380242fc6630cca 0x29b4434cdff0b4a 0x16946c749bd9752 0x7544de8fcf1faa)) (q (w 0x234a53cca610fe2 0x368a53fc86509c2 0x245444c4a9d8d36 0xbf47c68416922b) (w 0x288c47f89ee955f 0x2d4e4c58a2711ae 0x3b4258ac3ed1629 0xc047f44b6983e6))))) (q (q (q (q (w 0x1c6e38d80dc96ff 0x3b8a5c2ca031aed 0x16d478c4b9f8b86 0x303e1cd8e329777) (w 0x39fa2dbc6650b6d 0x1bbc63f4c678422 0x2f562dc8bd48ddf 0x1b7239bc6350e6d)) (q (w 0x1bdc54546dd8b6a 0x2ce670a8b389517 0x383a636c42d197d 0x17145da4c6f8686) (w 0x1d362f3874c8b8b 0x194a010c3430041 0x7dc4b046538bce 0x2ed632e8f4692c3))) (q (q (w 0x38225fec66517f9 0x1bdc52a4c7f8cc2 0x16ee2dd8abe94ab 0x11a49ac6ff1269) (w 0x7dc5ac40478386 0x2d6610b8c98957f 0x3572614c6f11851 0x16d43e94c998b8e)) (q (w 0x327e1d08e768fa7 0x3a1a42acb4310a9 0x2d0c0724cbf8b7e 0x171e2e38f2881cb) (w 0x3a3249ece151279 0x198421d4cc18cba 0x140e33085028877 0x2a2a5eac6f717a9)))) (q (q (q (w 0x1bc46914a8b8b72 0x11ae2358c6c99a3 0x2ed22e0c5c11dcd 0x1bf45fe4bb58df6) (w 0x16f62de8c7a97fb 0x2d125e3c6f9178d 0x16d46144b459c2a 0x2be2df80ae8b6b)) (q (w 0x10ea2dfc5bf1981 0x170c281443b8b72 0x175c43485d28a07 0x13be21584ee8b73) (w 0x2e4a12ac4e104a9 0x22b450f89db1cb2 0x315c0148d268b87 0x30a61478e8e90d3))) (q (q (w 0x404a62bc3011b91 0x1b82636c3691b96 0x2bd42d386bd19d2 0x2f7c4258387148e) (w 0x1a6c1ef8ba710b6 0x229455288ca8b4f 0x27c2552c11302da 0x388c47a4a4f949e)) (q (w 0x330664c89c098f7 0x6ec5a08aa50369 0x3302552ca8115ee 0x25fa67bc8a50226) (w 0xfdc43e8089154a 0x10c4778ed70086 0x7ac67b88ee9a47 0x10c4e981bb1a46)))))) (q (q (q (q (q (w 0x348e0898bc899ef 0x311a693c8ff13c5 0x5c446c4d5789d6 0x13e45718cde9abb) (w 0x2b8e4f78e5b1316 0x38f43a0855d14cd 0x289a3a0ce8b1c9e 0x2a02571c8d715c6)) (q (w 0x229432f81131dba 0x274c47789f91b9e 0x18a45d387849ad3 0x35a60218d689aef) (w 0x27ec4ff881f1095 0xe743a04d8f93fa 0xfb471e4d9386e2 0x90c7404dc987d6))) (q (q (w 0x16745f58eb1062a 0x212c0bd8f1f0dc2 0x278c6c7897f0d36 0x27ec4ff88ef13f2) (w 0x26b44fe891d13a6 0xa4453088491072 0x10c20a841907a2 0x35a66b4839f19ee)) (q (w 0x10c6b4865f13f1 0x28e46ad89c09ad3 0x374e1f58eb09b97 0x38f26efc1bd1791) (w 0xfac2084de587d6 0xa446e988ca9bd7 0x2bdc20a84191bbe 0x2e9c0898a8106e2)))) (q (q (q (w 0x23bc6e788a512fe 0x27f44e989fb13fe 0x35a467b80431fea 0x2bdc0df8bc89bef) (w 0x8454088cb0216 0x21f4758897f07d6 0xa447d38ff511de 0x38261cf84150832)) (q (w 0x35a467b80431bee 0x35a40218ed69ad3 0x349e69388ca9ad3 0x16c26fbc97f13fe) (w 0x37dc1f58c9f0c5e 0x2f7c424878d1616 0x27ec4fc865f14c2 0xe8420c82910086))) (q (q (w 0x18be67b8d691076 0x37de108825b193d 0x376c003800d1c4d 0x1cdc3674e0f87ea) (w 0x1cde1d0833d0696 0x1cdc64f86270a55 0x20ec20c8df70c5e 0x33dc14e8d690742)) (q (w 0x2a0457b8e988c5f 0x33de26b8b9e993f 0x2c5a6b4ceff1351 0x23ba6fbc62f05de) (w 0x29845a087f11f72 0x38840f480a29c23 0x8b41618dd907ea 0x104c1078211162e))))) (q (q (q (q (w 0x37de6fb862f073a 0x1092711c2370c79 0x27da717c65d0cb6 0x27fc4fd89f9153a) (w 0x25ec2ab897e9c67 0x285433089c89c83 0x79c6b04e53945a 0x6ec6c582d114da)) (q (w 0x27e46e5887c85a3 0x394c530881d05a2 0x3f626b0c413058e 0x29b457e8dc31786) (w 0x2864444865b09c2 0x35844fe89df143e 0x35860dd841305ea 0x2e9a6e5ce5305a1))) (q (q (w 0x27ec4fc89f70cb6 0x291c2e14e5b93fe 0x174c5d487f51c5e 0x41a2e1cdcf103e) (w 0x396c6e581e91ca6 0xe7c6e783710376 0x41e3178b171ac2 0x286471e865b00e5)) (q (w 0x373c08389fd143e 0x6ec6b08397073e 0x1ce3178b171bee 0x25fc4be85570b79) (w 0x3a62083c97b1312 0x175458087fb14f6 0x207c0dd8d8b05a2 0x270432e8e108b7b)))) (q (q (q (w 0x41c2de89d313f2 0xc2c47d41078376 0x4e45e1810713fa 0x388474a810b061e) (w 0x103c7288d2f06ce 0xaf404180b705d2 0x18f42ec8647163a 0x18bc58b8073046e)) (q (w 0x35dc71b40739bee 0x1f3c72340b78c52 0x157434d8a591072 0x26244c389851d72) (w 0x262c44c897b131a 0x22bc71a88b2820f 0x394c2d3430b911a 0x27e445288cb12fe))) (q (q (w 0x26b448e89ff13f6 0x22922decdcf1b96 0x26b448e89fb0b4e 0x348c45945a797c2) (w 0x2bdc03885a711fa 0x28b45308a811072 0x169414485d280e3 0x288445688f711a6)) (q (w 0x1c44fc892b136a 0xa5c2de80ab020e 0x23ba038c1bb1b9e 0xb4455d887d0e62) (w 0x1c603881eb1ca6 0xfac1f68dcb1d61 0x287a038c07103d2 0x41e53087f1031e)))))))) (q (q (q (q (q (q (q (w 0x287c50c865b1b92 0x1c60dd807113fa 0x1c40c7c2371ff5 0x102c6fb862f162e) (w 0x195c6be407180e6 0xbdc1cb8b391c2a 0x1c45bd8b17160a 0x191c22640738c5e)) (q (w 0x8dc17b82bd0586 0x1c431780730062 0x3f6c57a8ce480e7 0x19843f98979118a) (w 0x2702144c46d0b72 0x273a168c9f70cc2 0x11b4144844d8cc2 0x160c4fd428985a2))) (q (q (w 0x29844de884913fe 0x3f6464542898512 0x2c7a236c9fd144e 0x212453d8a61036e) (w 0x3874370458390a6 0x169e5308be11092 0x1b9437085a51c39 0x198458d88aa8b73)) (q (w 0x3f5c2eb84b70966 0x214c4288a7b156a 0x169c58f8b310b72 0x232c422897e8b4f) (w 0x169c4e988a511de 0x16e632582c104ca 0x23bc4bf82d11549 0x16e404185a713a6)))) (q (q (q (w 0x21722d3c64b0376 0x22cc4c6816d1c2e 0x27fc4f088d911fa 0x2ce4325846d0b4e) (w 0x10341e881bb07ee 0x2dac6e7862f0062 0x169e03880730816 0x35f41168e1f1679)) (q (w 0x169c0f483eb07da 0xc40c7840d1c2a 0x1c4039840b0c5e 0xf44144846c8b4f) (w 0xa260c78b390c96 0x2424400816d0dd1 0x388408581290fde 0x37641b282650106))) (q (q (w 0xd961e882bd0586 0x3ff2236c46f0081 0x363a237c0830b06 0x160c37245b985a2) (w 0x11bc2dc8557144e 0x190c160881f0106 0x8d423681650216 0xd24144854f06ca)) (q (w 0x192c14c83f50926 0x7ac0f38b6b1672 0x1034018818f0b4e 0x18bc03983d10816) (w 0x220a038c0710376 0x1ffa039c08b0cc2 0xe5c71d87410cb6 0xba417783f706e2))))) (q (q (q (q (w 0x7547298464831f 0x196c08342899c66 0x287c50c81d5020f 0x373c17a828913fa) (w 0xa261cb841483ab 0x388c2f58e510eaa 0x2f221b2c2e905de 0x23bc465897f15ee)) (q (w 0x23ba205c4651502 0x119668f887d1f6a 0x102e2328e530815 0x27f450f81071431) (w 0x8408584650816 0x7541cf841507ea 0x8617a82e906ca 0x373c71981d10b85))) (q (q (w 0x196c5714107852e 0x41c5118a1f1432 0xe7c1468ad1052e 0x105c20c83f506e2) (w 0x2e12010c021172a 0x1ffc71e8e4f1b46 0x373c0c7841507d6 0xd9417482ef0042)) (q (w 0x2e142ab8da2820f 0x29ac7588e3d1c9e 0x41c62982511e3e 0x8417782e906ca) (w 0x196c5018d7c820f 0x381c6c987ff1c46 0x10641f6839f073a 0x840838b95082e)))) (q (q (q (w 0x86038862f162e 0x3a82083c0b70161 0x3fd401882f7172a 0xa641468204831f) (w 0x85c17e84170062 0x18bc0388021031e 0x1a042708e308043 0x37f445f40718c2a)) (q (w 0x245430a81e90d86 0x26344c3897f130a 0x23420eac98b0376 0x29b45f08a6f03d2) (w 0x8160dd8a1b13ee 0xa5e4ff855713c1 0x105417782e91bc9 0xfac3ff440b8832))) (q (q (w 0x106420a82ef05d2 0x11be1f68aea88db 0x29ec55a81b71c35 0x232a2d3c8431082) (w 0x28e453945b9837a 0x27e44fe89ff0d36 0x18543fc45bd93f6 0x170e3ff8e4f0d7e)) (q (w 0x14aa317c4371869 0x812398cddb049e 0x315430042059476 0xc9c10e836301f2) (w 0x2b3a1b1c33d1bb6 0x27a23a0c6190c2e 0x3f2c0ea48518b32 0x138443141d592fe)))))) (q (q (q (q (q (w 0x1fdc36e485d8ad2 0xb1c17a887109c2 0x104c1e8884a8fef 0x1694018897d0fee) (w 0x185432d89890086 0x22fc0dd87f792fe 0x1fda446c985130e 0xcf47248899037a)) (q (w 0x1064471829107ea 0x261445f888d082a 0x21ea3fbc021130e 0x13841ef8d9b0b6a) (w 0x349c4fd488d94fe 0x15a40f5830a922b 0x24542ea85d3111a 0x1d4c38b81bb103e))) (q (q (w 0x2c2c53088490fe2 0xc2e72987f717be 0x21245858a791229 0x1d4c5308bdf0e2e) (w 0x39245ff82f51ca6 0xa4412783f5067a 0x8420a84191ff6 0x16944fc488d8fee)) (q (w 0x394c48ac8d31096 0xc2c50e88d307be 0x398a185c7f7111a 0x1fde0dd89ff103e) (w 0x22cc4ff881f17ad 0x6ec3fb888b03d6 0x286c32d8a610fe2 0x42c6ef47f79442)))) (q (q (q (w 0xd8c72483691166 0x20243fb841511fa 0x23643a9885b14f6 0x26345108a1b0cb6) (w 0x841858a210f0a 0xe7c1b881d48617 0x10c2de41d58616 0x234456589e886c7)) (q (w 0x13c421b8b2b142e 0x8741b085490a96 0xd8c0188271057a 0x202c2a788390b86) (w 0x75476080b714c2 0xe741cb83710042 0x24520eac30b081e 0x28744c388d307be))) (q (q (w 0xd8a0eace5303aa 0x271a1b1c30b06e2 0x11e421b84c91656 0x8741b086490a96) (w 0xb0415e82990106 0xc41748271082e 0x3b043e2880b06c6 0x170c083854f0bbe)) (q (w 0x840ea8a611072 0xc2c1b8839d072e 0xe7c1b88107147e 0x27fa0eace530616) (w 0x196c6bb83619faa 0x7545108a1b144a 0x756185839f06e2 0x368a185c211161d))))) (q (q (q (q (w 0xd8e7278e8b0ad2 0x170e1f682e90825 0xb1c340885d04a9 0x170c1b183eb0826) (w 0x185402180310616 0x24c212aca611072 0x15ac2b18363988a 0x38cc34d838f070e)) (q (w 0x16f44fd89f3114a 0x21245178a3104aa 0x2984389880b0c2a 0x7a40f38ec1040a) (w 0x15a434d88ae870f 0xdc405b85bd0d7e 0x29841c386151072 0x8160f38e53040a))) (q (q (w 0x3b04440871300e1 0xae43fc865b1c72 0xb1c39882f505de 0x10647fd83ed07d6) (w 0x1c60ea8205082a 0x2dc2b4846f1d15 0x8142de80430062 0xe7c1cb837103aa)) (q (w 0x1fe205bc071073a 0x2dc51a865b08de 0x8140388397073a 0x214621407183aa) (w 0x2a3448086df002e 0x29ec3ef8af5184a 0x1fec3f887f309fe 0x5ec2e986611586)))) (q (q (q (w 0x22b44f58599109a 0x27e451f888511ee 0x28740dd81e903ce 0x2de4c38a151256) (w 0x11b4102c3eb0e61 0x2de05b84150832 0xdc451f8e5314cd 0x10c4fc4387873e)) (q (w 0xe1c05b446d8062 0x1c60ea80711cb2 0x7a40f3825513fd 0x288432d8a61103a) (w 0xbbc49c40b79436 0x10641f683eb0e62 0x16f205bc0b7082a 0xdc41cf86c31faa))) (q (q (w 0x196c5308839016e 0x1c45108a1b0f0a 0x10c4fe407183aa 0x1c5c5a940b78062) (w 0x2c2c53088490ea6 0x287c50c865b17be 0x1b744f741d580e2 0x6ec0f489fd1112)) (q (w 0x1054102841884ab 0x11bc05b42058816 0x8141cb839d1c7a 0x29843f881d504aa) (w 0x289c50f8a190cb6 0xf7c6c7407180e2 0x7564ff88cb12fe 0x752102c6a11169))))))) (q (q (q (q (q (q (w 0xe1e018865f0086 0x2c2c47c820511c5 0x2f7c5a087171092 0x23f2102c75314c2) (w 0xf2a102c2051682 0x35945e483df158e 0x2c044e78979118a 0x42c18782050cba)) (q (w 0x20c2078d2f06ce 0x388c3238b1d057a 0xb2c0dd8387046e 0x1cec546420580e2) (w 0x5c46ed8df511ee 0x20c3aa840f0b3e 0x191c58e82bd13d6 0x234c23682371c46))) (q (q (w 0x8145038a21130e 0x8160dd80710596 0xe1e1ef816d0795 0xc40218f3903a9) (w 0xaf41468b508817 0x8dc1b28419082e 0x81603882050816 0xf14310870b1069)) (q (w 0x6d435f826904ce 0xdc4087810d0566 0x2b9453d883916c6 0x29845ef8d211682) (w 0x102e32f869b0ea6 0x21f4514808913f6 0x26b448e89f9114a 0x25fc4ff88ef13e6)))) (q (q (q (w 0x17cc0dd81e903ce 0xc4021820500e2 0x28a475d840a88db 0x26b448e88a513f6) (w 0x17cc018897f13e6 0x10c6ab88ef073e 0x356402189f90062 0x102e038846d0062)) (q (w 0x222c4f881c50b7d 0x263447e89cf1166 0x355c1cf840b1442 0x35fa205c07108da) (w 0x2b9a144cddd0512 0x197c4e287530136 0xb1c5bf8e0f043a 0x105420c83eb1ff6))) (q (q (w 0x6e22deccff0596 0x26c53d8ab10282 0x299c0bd8e910ea6 0x393c68e8e8b0cbe) (w 0xe5c1cf8d7b0ffe 0x33fc14485bd06e2 0x81403882cb0816 0x1e220a0c46d0062)) (q (w 0x3eca144c39d05de 0x23bc43388e91602 0x2ed43e08e2a8817 0x362c80e87f10cba) (w 0x16fc4e0446d9e62 0x11b44bf887d13c6 0x362c0bd8bc488db 0x27e451f89eb0b7b))))) (q (q (q (q (w 0x164c205846d130e 0xcfc02f8059034a 0xd9c6ed810b0402 0xbd40dd81e71a5e) (w 0xb1c1b2840f081a 0x191c58e82bd0106 0x8dc1448e23040a 0x5060a080710042)) (q (w 0x9545a940b7816e 0x1e345858af50fe2 0x23ec546873b0e72 0x27bc04183650376) (w 0x191c58e82bd1316 0x8dc31e8a1f144e 0x1c405b81410512 0x2de2a78c4a80e3))) (q (q (w 0x29ec0f485c110f9 0x278c331875303aa 0x6ec4bf89f711de 0x3b1a0a0c0310086) (w 0x8064bf816d037a 0x3ac4102c3971a1d 0x8044658255962a 0x2a047048af7114a)) (q (w 0x10c4fb88ef0cc6 0xc40a080711fea 0x10c76b81d48283 0x167c71a41d58062) (w 0x2bdc2e089e28403 0x23bc43e8ed71502 0x10c0ea81e912fe 0x7521b2c1bb0062)))) (q (q (q (w 0xd94165804304aa 0x50601880710282 0x756108839d0e85 0x206c3fe82011599) (w 0x160c400891b1212 0xda40f6810b013e 0x8d40418e711c92 0xaf41608493072e)) (q (w 0x385432b86431afa 0xbdc0ea8b390376 0x8603880210282 0xc2a0eac44d1435) (w 0x3b646be4255873a 0x2ce470a80210cae 0x1c40a082f704aa 0x84601818e8043))) (q (q (w 0xbdc14e82551672 0x35f2010c0710282 0xa243c4839704e2 0x38540108237057a) (w 0x86038814105ee 0x2612038c0790955 0xf2203cc9870cb6 0x262a0a0c3d104ca)) (q (w 0xbbc20c418f9c82 0x3ad474b88ec8513 0xd9618084108597 0xe7650f865b1431) (w 0x261c4c28a9d1311 0x19744e0440b931a 0x22bc30a8d46889b 0x28ec7ea8a3f1072)))))) (q (q (q (q (q (w 0x11b60838a610ad2 0x160e51d865b147d 0x23922cfc4d3173d 0x8fa2e0c31f0a26) (w 0x2a744d0425384a6 0x76c439463d934a 0xac47a282b68d43 0x267431e899e8563)) (q (w 0x22ac54e88ae8c7b 0x18f41c688ad1166 0x25d40ee88988dbb 0x394c36e846c8e63) (w 0x1b7634d85b488db 0x3644457889b07b2 0x15a47e58fd50b06 0x23f2236c02108da))) (q (q (w 0x73c47a88f9153a 0x1d0e0e788f68b07 0x32ea3c2c13115fd 0x1a6c34a86bf043a) (w 0x26944d086151656 0x19dc37047c1933a 0x285c1ec8c790d36 0xf5451e47f79436)) (q (w 0x1ec43d982071696 0x28bc5188da30a32 0x13745b387f70c2a 0x20241c5838509b2) (w 0x3acc5d488391092 0x160c530885b020e 0x8431e840b1ca6 0xa143a18a3c8b07)))) (q (q (q (w 0x168435e86e10c36 0x20e442483850b46 0x24ac53081071096 0x287472c8a15136a) (w 0x8431e8a2107b2 0x16646358cd0820f 0x160c72981068c7b 0xf644c441078816)) (q (w 0x102e35c869b0806 0x26247cb8f590d29 0x1b8c2d18f808b07 0x31dc1ec82dd0b6a) (w 0x33c4205858318f2 0x152427885650abe 0x155c06e81310a9e 0x212441c879d0042))) (q (q (w 0x102e5ef8b6314c2 0x160e1b780f91919 0x102c1ec869b1de1 0x2cac50d8985142e) (w 0x21245b188090f82 0x29845ef885b1072 0x8742a5843709e2 0x4c42a785490b06)) (q (w 0x394c010855701ba 0x16d2083c10708da 0x39641ec89eb1ca6 0x41c4cf8a21130e) (w 0x134c4c841078042 0x11b62cd87d28817 0x261447a8f5113d1 0x25e47a889be8f83))))) (q (q (q (q (w 0x1a86350889a8fef 0x1ffe08081e502bd 0x37242ecf8b11c9 0x22362a785570a92) (w 0x364248ac09b1391 0x4c44478fcb1482 0x1e1444949318216 0x224e0f2819c8f0b)) (q (w 0x1fd43d28a470ce1 0x19bc5ee46718ff6 0x19be33885d70ce6 0x824106813d0779) (w 0x19e2338c7851e86 0x73c45a466f8cde 0x1fba0ebc85d03ae 0x73c4744679839e))) (q (q (w 0x73c47a47859322 0x19e4486485d933a 0x58c414815e8cf3 0x18a41ea861a9053) (w 0x1e741c68eef19f2 0x3d5c20349bd94c2 0x1e7405684df147a 0x275c51340ad94c2)) (q (w 0x268c4c58a1f12aa 0x399a4aac1070042 0x2fac26e850d065a 0x2eec2018ba9102e) (w 0x166c6d681711e56 0x1f9c530879d07ae 0x16543a0432d9502 0x134c6b686810b2e)))) (q (q (q (w 0x28f41ea83d3139a 0x268c50689b91266 0x298440e87f10042 0x262c50f8a190cb6) (w 0x306a1ebc10713de 0x2a043e38f7d187a 0x29843f88d6d0b2a 0x11a406547418cb6)) (q (w 0x3742a5844f1536 0x273480b854f0e82 0x290c546810b002e 0x222404f806f11f6) (w 0x235c1eb82c705ca 0x26e449989ef065a 0x255401089a3141a 0x196c4c58a8115ee))) (q (q (w 0x32e0838a1f1432 0x16145d780170a7d 0x2e7c60d8d6d0aa2 0x134c80b8f7d087e) (w 0x283449989ef139a 0x277c065881b01a6 0x1f5c3e38a610fe2 0x287c50c865b1502)) (q (w 0x25c5d7432d820e 0x23ec26385b308a2 0x27bc6318437089e 0x35b4282854f0a2a) (w 0x273469584d3202e 0x298454087f10f8e 0x206c069832d0266 0x196c50689330196))))))))) (q (q (q (q (q (q (q (q (w 0x32e0838a1f1432 0x32c196c1cf11f5 0x32e01081071346 0x23a2083c43f1395) (w 0x147c70c43d7890e 0x1a5a2c2c5090856 0x2c4a2d9c1f703f2 0x19844df4741813e)) (q (w 0x16642488afc9037 0x101c141840292ab 0x165c51289bb1b32 0x21343148a670f3a) (w 0x285a4efca611752 0x41e657853d020e 0x236c47389bd11c5 0xc4785886d189e))) (q (q (w 0x42c0988a8115ee 0x280e5d485970b2a 0x13ca3e0c10b0f81 0x14ec497844308a6) (w 0x32bc50b8caf0a7a 0x42c0048d328887 0x291c2cb8b670886 0x216c5d48eb30fae)) (q (w 0x3c342ab80451502 0x34aa221c03101ba 0x280c3e045858b0a 0x16123e0c0090b0a) (w 0x2bdc3e085691262 0x1f0600480211502 0x280e50d82a311e9 0xc42218f0d0f81)))) (q (q (q (w 0xe2c16f44438042 0x24440bd87b485bf 0x1ed633089791396 0x26142128d071105) (w 0x41c58f811f0f6a 0x1f7c5308a4716ce 0x3f743f887f50f9e 0x41e02280dd0aae)) (q (w 0x3e8c2ca85970159 0x263449b89bb1116 0x3acc57b89a51422 0x2b6540884d1752) (w 0x407453d8073036d 0x2b47ee8b1f0ff6 0x22bc1ec8bf480e7 0x15a47ea86611136))) (q (q (w 0x1cc7e58a3b1f86 0x41c2c2810b0262 0x8422182750e82 0x3282039c0090196) (w 0x21343eb8a251c2e 0x217c083c5571502 0x1ffc05644258aae 0x22cc40f836d04a6)) (q (w 0x165c4c68937137a 0x286c4dd8ba90b2a 0x277c1b8884d134a 0x213456689a50266) (w 0x2b6018842501ba 0x1a6c129c3d90c79 0x261450b84439436 0xc40568663133a))))) (q (q (q (q (w 0x2234139854a815b 0x3745408af71262 0x153c0108031084a 0x280c4c242738ad2) (w 0x2b41398663133a 0x2b6010803100e6 0x291c65085f90d79 0x174c3f887f50f9e)) (q (w 0x26244c6869b0b32 0x2642139c557130a 0x19844e78b8304a6 0x41c139855704a7) (w 0x2672212c02101ba 0x9cc2ab84250886 0x9ce01080dd020e 0x109650b86611395))) (q (q (w 0x8406e810704e6 0x26143308978820f 0x17d41b8894c84e7 0x2d2452386bd0d82) (w 0x1a6c2e987f10fea 0x26244c68599109a 0x2e8c6364443930a 0x26f44ef88b306e2)) (q (w 0x286c4d289371376 0x2ea442685950b2e 0x17e609980210886 0x94c4ce8d0b1435) (w 0x110c2e987f315ea 0x94c50d47b58266 0x8422187b50b32 0x17e421285f90266)))) (q (q (q (w 0x41c01080730ce2 0xbb432b868884a7 0x3f2c54f83991af6 0x29844248954884b) (w 0xf0440b861a8887 0x269420384030506 0x108c34a83150886 0x180c2f286b503f2)) (q (w 0x1e742b2855f0c02 0x216c415880914c2 0x26746598a1a8887 0x110e530879d0886) (w 0x166434d83d90985 0xdc44c889cf0bf3 0x26742fc8a1a8d6b 0x8422186b50cc2))) (q (q (w 0x153c2a584370cce 0x2f3a221c3710266 0x35d43cf82ed15ea 0x16641ec83990806) (w 0x268451288af153e 0x15a406580210886 0xdc4099854f0a96 0x87411685dd084a)) (q (w 0x13c407c85831ce2 0x94c2a7888d0a96 0x8408386710266 0x1ce06580ad00e6) (w 0x2674056c6611321 0x1b84142861a820f 0xf6463c8cf10d7a 0x20e43ce85a10d36)))))) (q (q (q (q (q (w 0x2ea42478a611092 0xe2c7c0425394da 0xa142af85650b46 0x33c442584030dc2) (w 0x1a6c1ec8c7904a6 0x21243ce89191356 0x844ca89f114c2 0x27a440d89ed13d2)) (q (w 0x27a2039c07312fa 0xb1c65c42539036 0x18dc01f8476884b 0x26842438990807f) (w 0x7bc0404443933a 0x17e607b8d2a8bbb 0x218a31bc52717dd 0x264a338c1df03ba))) (q (q (w 0x110c4ca46b59dd6 0xf5c47c4443839e 0xf5e22188ed11ea 0x238c5b083d90b69) (w 0x23b447c88e511fa 0x1ad42ab83d68887 0x1ed601080730d6b 0x16123e0c1cf1b05)) (q (w 0x26923f9c5c10262 0xf444d089950dba 0x6ec2218edb039e 0x2cdc36ec1d7151e) (w 0x198c3da87f30202 0xc42e081d710ba 0x1fca018c0730042 0x170435a81310bf2)))) (q (q (q (w 0xc603980210062 0x17e60108ceb151d 0x1234446861b0d79 0x21641ed83dd09e2) (w 0x1a6c4258bcb0b1a 0x1b744d2850b0b32 0x5ec4d0890b131e 0x20e4472899512ea)) (q (w 0x845ef8b0b14c2 0x19e40808129015a 0x21742fc81d70b82 0x8406580730062) (w 0x2b40e78442815b 0x73c58f802100e6 0x19e2056c073015a 0xf5c06e44439872))) (q (q (w 0x3bc07b888d1a56 0x2b454782f90886 0x32c01880730042 0x23cc0e7899a8063) (w 0x2b627e8f8880e7 0x1e442018a750795 0x1443443d78f46 0x38e4574800a8887)) (q (w 0x17b42f78684891b 0x119e233844e8bf3 0x2de235ac7a109d5 0xbf474746dd968e) (w 0x1fce5318e828f6b 0x2afa3fac6271945 0x2eca40dc26904ce 0x2e541dd485f8846))))) (q (q (q (q (w 0x21a66ae89f090c7 0x24c601480250a95 0x72e0e581c110c9 0x3d445a0808b10f5) (w 0x44445448658f26 0x21943fb494d92d2 0x5ec2c647f78f26 0x22c44548658f26)) (q (w 0x29043f0886492ab 0x229475d88ee937b 0x2e2c75849df9fe6 0x1e163c289c09407) (w 0x28be47681cf1329 0x2322518c3eb15d9 0x16b20e0c8ed0382 0x21f251dc4290856))) (q (q (w 0x76633888a503b2 0xada338c3031b2d 0x1d9e3c982250ece 0x35fa517ca2f13c5) (w 0x1a3434586350cae 0x1e7439c8ab0947f 0x29861b88ce09487 0x18ea496c49f1259)) (q (w 0x3ac2531c49f094a 0x28c63388b151462 0xc92535c6351b65 0xe9c724432581e2) (w 0x29ce046800e94df 0x29d64df84d313d5 0x23ba144c3af0511 0x2a2253cc9e31562)))) (q (q (q (w 0x3b144654a7f8892 0xb0a0ebc1d7132e 0x4ac0b04a8985f2 0x134c47b4a9d8202) (w 0xb5c2004a9f91d2 0x7643508996954b 0x6ec64889de83b3 0x2aee0f48c908d43)) (q (w 0x30ba565c2391a09 0x1e4c2a4854b09e2 0x25fc0e788e2959f 0x1bc44e74ad192ea) (w 0x8e43084ae39382 0x148431b42398896 0x3e8479789fe8c6f 0x2ba60a4819c95cf))) (q (q (w 0x74e45a81d310cd 0x27f23d7c7af1029 0x338c4b2432d865a 0x2bae3c98baa902b) (w 0x74a3dac3030f69 0x18dc6db41cb8396 0x2e0c4e641d397de 0x8045b8890e8c6f)) (q (w 0xf2c5b889508403 0x12f42578bfa921f 0x12dc2ea4aff8f26 0x1f7c53d87f1036a) (w 0x1e4c57f858f0fd2 0x2c3e3c98b2e95ff 0xdbc6ca813303f9 0xdc41878b5683fb))))))) (q (q (q (q (q (q (w 0x2c4e11b8d2f06de 0x6da0d9c7930365 0x1e4c29c41b78f26 0x175e3c985d68a73) (w 0x6d22e9c7930ba5 0x1e4c0dc41b58f26 0x163e3c9858e8373 0x162a2c6c7930b19)) (q (w 0x1e4c2ea458b8f26 0x17463c985d08bab 0x14fa29ec7930a79 0x1e4c29d453f8f26) (w 0x16463c985908a77 0x131a262c7930989 0x1e4c26044c78f26 0x13263c984c88983))) (q (q (w 0x2cca597c7931681 0x1e4c5224b318f26 0x2cce3c98ba8948b 0x2e9a55bc793156d) (w 0x1e4c5e44b418f26 0x2d2e3c98bf0968f 0xd7a533c79314cd 0x1e4c3a9435f8f26)) (q (w 0x216e3c9885a8ea7 0x2a025a9c79317bd 0x1e4c3754a818f26 0x2d5e3c98c648dd7) (w 0x305a534c79314d1 0x1e4c5f64b6b8f26 0x2dee3c98bf696e3 0x304247fc79311fd)))) (q (q (q (w 0x1e4c3904b838f26 0x2d3e3c98b4e8e43 0x29b25c2c79318f1 0x1e4c5be4a6d8f26) (w 0x2e9e3c98cde96fb 0x29525d4c7931989 0x1e4c57e4a558f26 0x2eae3c98da295fb)) (q (w 0x3a6242cc79310b1 0x1e4c4254bb38f26 0x2f263c98bea9097 0x1df2562c7931589) (w 0x1e4c5e3477d8f26 0x2f3e3c98eb2978f 0x3b025ebc7931d55 0x1e4c4eb4bdd8f26))) (q (q (w 0x28f63c98a3c93af 0x1ba25efc7931aa9 0x1e4c69d46e98f26 0x14d63c9853497d7) (w 0x3c1a410c7931041 0x1e4c40b4bed8f26 0x255e3c98956902f 0x2522151c7930545)) (q (w 0x1e4c7a049498f26 0x2fd63c98f6e97e3 0x2c2021c7930085 0x1e4c64f40b18f26) (w 0x3ae3c980ea97ef 0x35aa5dec7931779 0x1e4c7984bfb8f26 0x18a63c986289807))))) (q (q (q (q (w 0x21b22d3c7930b4d 0x1e4c5f0486d8f26 0x30463c98d6897c3 0x39d2010c7930041) (w 0x1e4c0184c178f26 0x18f63c9863c8063 0x405a065c7930195 0x1e4c3374c258f26)) (q (w 0x6c63c981b08cdf 0x39b23c9c7931ea1 0x1bc45124c2f804a 0x30f631a8cce986b) (w 0x30f2222c3ab0889 0x84431a83b119aa 0x314e3eb853c989f 0x1d92017c02f1cc9))) (q (q (w 0xbf45ac4c55844a 0x319656d853e96b3 0x902635ce1317fd 0xd042954241804e) (w 0xe846388c2317fe 0x1cec585858c98db 0xec41d58d7c98e3 0xaf478982c098ef)) (q (w 0x6cc5208eb698f3 0x327e04581b69917 0x110a651c16d1311 0x18bc2634443804a) (w 0x297652e85d48c5f 0x30347ad83471cad 0x3316037819e9977 0x159e2b085670f65)))) (q (q (q (w 0xeda667ca951449 0x3cec2634cd5868e 0x29ac6364cdf856a 0xb1c3c48b1698db) (w 0x1014765840306e2 0xe6c6e886d099c3 0x33ae1758e2c99c7 0x272a682cef7098d)) (q (w 0xc8c7384d0b8136 0x2cd60998b349a43 0x348e4c48cb91449 0x20742ea84950cfd) (w 0x272a693c4d90fe2 0x26c2634d3b89a6 0x1c632c80709a8f 0x355626685970ba9))) (q (q (w 0xdb41cf85831119 0x34ec50e439f8262 0x34bc07283689a77 0x1d040fd4d5786da) (w 0x124c7248e7103da 0x8d417b841907d6 0x1d06323861083f7 0x3576694802d185e)) (q (w 0x6d269fcd3f0c71 0x2ac3044d6182da 0x35a6086870c9acb 0x1e826b5c2570615) (w 0x73c47c47a18c8e 0x363e17c88869aef 0x364e1cd8dd11e1d 0x366600180090271)))))) (q (q (q (q (q (w 0x366e28780e30f51 0x35e28d80d70f51 0x14c00e82471a59 0x6d415a82b301b6) (w 0xccc53d8ae5036e 0x146e14c81a281b7 0x8cc31583a3109d 0x307c14a8bbe909f)) (q (w 0x34b632b8db0852b 0x1e9420380db0809 0xdcc1e9840081b7 0x99c134870b040e) (w 0xad4159821f0446 0x3226d1c7a515ca 0x36b60a381051b6a 0x155c5408ab50ba1))) (q (q (w 0x342c0dc4db38dee 0x42c32f8a8115ee 0x372637d816b11f2 0x35cc063814f0831) (w 0x35d26e5c8871342 0x40c06390010602 0x28726e8c1470292 0x37264d083071b92)) (q (w 0x31c01d814f0ec5 0x17c6e589531b92 0x22bc4d08a0b00de 0xea46ba4763910e) (w 0x1d8c0c34dc9875e 0x10623b1c8d501de 0x377e03d8dcb9b92 0x294c2938edb11a9)))) (q (q (q (w 0x35d408183eb1be6 0x37246ef8301017a 0x3d7a529c8d500f6 0xfb41f58d750602) (w 0x23545298dd1033a 0x67c519816894a7 0x35d40818ccc9ba3 0x33366e580b30602)) (q (w 0x1ec1f68ae92001 0x23543b18a53199a 0x7340e188af110e 0x26840dd88f90392) (w 0x19746d947639aee 0x287454d89cb13ba 0x132c24f8db5086a 0x14b40aa8a2301a2))) (q (q (w 0x68c0ce83b30b26 0xbec03d83ed2002 0x2f646ba452d9416 0x294e2968dc90206) (w 0x57c0ce803b2005 0x294e2968dc914a6 0x65c1b2c3651ae9 0x35d2574cdc90206)) (q (w 0x57c01d80bd1bd6 0x14b46e48a5315d2 0x7340e1888711aa 0x35dc4d081bb11f2) (w 0x3c7c6ba452d8ec6 0x294e6e4815f0076 0x294c0c9810306c9 0x28cc06843659b92))))) (q (q (q (q (w 0x33fc1b24a5382c2 0x7340e1888711aa 0x1d8c6bb89a10376 0x23e21b2c8f90a5a) (w 0xd94457852d8392 0x1d8e06181a686cb 0x6e4574ca7b0ea5 0x35de57a8b52999b)) (q (w 0x34261cc0091871 0x1f46e5c19f02ae 0xd961b289fa9bbf 0x2fc26f2c84d13d9) (w 0x16642c54bf18cbe 0x37de0e2889a9bd7 0x265a6fec1351219 0x2b7c5c94e078ab2))) (q (q (w 0x382634d89a49727 0x2e4e735869b1725 0x115e5cf87c308ad 0x6e23e1c4f915d5) (w 0x13e42c84e0f98ca 0x1b7636e8d349c23 0x34c2709c7e10b21 0x3122698c00b000e)) (q (w 0xf3270bcd3104e2 0x2c1a70cc2870502 0x3bc4864b078632 0x387618c835c9c37) (w 0x141a70fc1710db9 0x13438045079b6e 0x38ae3138c0a9b6f 0x38be2e081c7132d)))) (q (q (q (w 0x5a40b3802b0e69 0xed401d8aa704c6 0xae31a8a6b060a 0xed60bd8e131519) (w 0x6d239acef318e9 0x13e429f4a6b8112 0x3ac645897c98eb 0x302c231860a81d7)) (q (w 0x322e38986ea9817 0x14ea719c2711d1d 0x2a4271ac55d0226 0x2a4637587350e26) (w 0x122c23f8de904d5 0x21942c8827d00ae 0x1c5c3f383cf0796 0x5ec34b8831105e))) (q (q (w 0x37a61388f3680af 0x2d4a71bc7d70a7d 0x37640514d399a72 0x6e271dcb3d045a) (w 0x12ec29f4e418136 0x276225dc5910372 0x87430985fb0c1e 0x197416c82b51ab6)) (q (w 0x22822fdc4370116 0x25ec1288a8d038a 0x131c2fd8b1701ba 0x94632e808b09ae) (w 0x274a2fdcc270ea5 0x1c6c47588c70386 0x21e46a289d28e37 0x4b4559471b8e36)))))))) (q (q (q (q (q (q (q (w 0x16642e948a1806e 0xa1614286e49567 0x342315c62b0d19 0x67a613c07d09ca) (w 0xd0c66b4d458202 0x1b3466a86d499af 0xb0412082bc99ab 0x391e27085d48483)) (q (w 0x2a02125c24b1881 0x198c53e4c418f8e 0x3a0c35c8d3494fb 0x1fa43c181211abe) (w 0x13e43f1882b15b2 0x35de6bb86e48fd3 0x2a165648a851329 0x37c28680510f51))) (q (q (w 0x1f9c40b8ba71202 0x2a0457b81b5002e 0x2ccc22c816d16f6 0x15543d94e4f95fa) (w 0x95c7c74e578aa2 0x32ba72cc417082a 0x396e2ac85d715e6 0x398e37885a515f9)) (q (w 0x10fc629cc531501 0x19746124e658cc2 0x35de1ec8d76984b 0x1ba242cc69b10b1) (w 0x3e9420946e987a2 0x312e625858c9ccf 0x3764162809f0619 0x39ae5648b52861b)))) (q (q (q (w 0x2652562c3d91589 0xdec4ba41c18382 0x7045424e6d9316 0xd9433541c192fa) (w 0x261a542c96f11f2 0x265a73ac9eb02f6 0x2fe43a9431f863e 0x39e618c8b709cef)) (q (w 0x3a0a73dcac7070d 0x6e273fc53d1046 0xe1c0b68e87958e 0x3a0c56a8cb29d1b) (w 0x11c6238863895ab 0x272a31cc4bf0a79 0x3a8651e8e998cba 0xddc1ea8edf0369))) (q (q (w 0x28f453d811d06e6 0x2b243a98b2f0e6a 0xf4c3844eab87ee 0x3ace0d783170796) (w 0x2dec5a585f70e9d 0x1d4c38b8abf1d66 0x25c3a7c3f71592 0x3aac1ea83770122)) (q (w 0x3bcc3ce8405080e 0x35d2755c3f71592 0x36ba759c2fd0606 0x18c423b4daf83ca) (w 0x58c2398b8c88ef 0xe6468e447382be 0x3143b146318746 0x1d8e04d84c8818b))))) (q (q (q (q (w 0x342598c0891661 0x30e40cf4b8d83d6 0x3294566892d00ee 0x3ad65098ba3029a) (w 0x23f25a2ca331689 0x1fec38b83cd1f8e 0x132c6814eb784ca 0x153c1e88eb70bae)) (q (w 0xd0c1a586d11c4a 0x284c146822d1d1e 0x22cc4ff81dd1592 0x38941a483f11d6a) (w 0xcf41b4834b0da2 0xa341168e8f0686 0xd264c689a51426 0x4cc47e884513c1))) (q (q (w 0xda413282751e86 0x26340a688b311b2 0x1b441a483eb172a 0xd0c19e834b06d2) (w 0x284c1e8822d1d1e 0x24a21a4c2c3051a 0x72445543f185da 0x23ba422c8f513ee)) (q (w 0x1704509c8a51c5e 0x10145608cd09d6b 0x330666088ee9583 0x4e263ac43f18e9) (w 0x14ea09ccc9b194a 0x2a02590ce651642 0x148c2844eb79592 0x23ba618cc310da2)))) (q (q (q (w 0x1cc4fa4eb99b7a 0x362c71889f880e7 0x6ec0638a8e9d77 0x3afe08988a49d7b) (w 0x20c6c58a5d036d 0x2ba45464ec19ae2 0x28a44ef8b3095d3 0x23f2762c65f10fa)) (q (w 0x166429a4ec78de2 0x841d08d569d97 0xba43c485b09aaf 0x3b4601083a1042a) (w 0x23a40dd87f712f1 0xd2c701883b05ea 0x8b47128a2d1d22 0x42c01083a1046e))) (q (q (w 0x8b676889c91aae 0x26fc47485bd1381 0x338c41d854f0376 0x2d0c17a8d79128a) (w 0x3b4c078810b0742 0x3fec20945bd8042 0xe844bc822d0b7a 0x23aa116cd570042)) (q (w 0xa4472a45bd9baa 0x20ea516cc570832 0x2d1a62bc3a11ff6 0x93c6234b479cf6) (w 0x5ac0cf4c478832 0x2c5c02189c09aaf 0x1bec4e0422d845a 0x1052116c22d1392)))))) (q (q (q (q (q (w 0x3ffa6eac397128a 0x37566ea841905fa 0x3a42701c3f30041 0x20ec20c873705fa) (w 0x10a712c3a11fea 0x395658b89c115c6 0x39ee432868f19a1 0x1e345858af50796)) (q (w 0x1664546817b0e76 0xda408585ba9da3 0x385c68184930996 0x5ec76880830582) (w 0x272c4df859911d2 0x273c1d089c11c2a 0x20441e88e250376 0x340e17b8ae30042))) (q (q (w 0x2a1e5bd8a871791 0x8b472a8d0312f1 0x340c31a893c9a07 0xbdc57180210742) (w 0x399a010c22d1caa 0xe5c1f5820503d2 0x8b62ab8a58840b 0x30a21cbc6350d19)) (q (w 0xebc2084a598bde 0x6fc4394c298602 0x6fe0e588c111ca 0x30a20e5c13d1c5d) (w 0x1bc45fd4c2983d6 0x2e8e1cc8ba297f7 0x351a659c6f31965 0xc144274d038cca)))) (q (q (q (w 0x351e37d8e46909f 0x1d8a559c6f11565 0x196c59547638cca 0xc637b80309657) (w 0x29fa31ec6f10c79 0x1bec6934a7f8852 0xb7e37c82de9a4f 0x18ea37cce151689)) (q (w 0x1dd465445f98bf2 0x1d9e33187668eeb 0x298a587c6f7161d 0x1bb45c94a638852) (w 0x2e4e0fa8c88968b 0x2b52125c5e50495 0x1bc45f04ad58de6 0x305e3768c1697c3))) (q (q (w 0xfa0d8c6f50361 0x197c3b5403f8856 0xae0f2802a8ed7 0x366a37ec6fd19c1) (w 0x7946ef4c898842 0x2b621080ac9953 0x2b02670c42b09d1 0x1bfc3374ac18dfe)) (q (w 0x1bfe3738afe8cdf 0x31aa57fc1e51b59 0x7ec58245af8b5e 0x1a1c303864883f7) (w 0x195c62480631b4e 0x181e1768271057a 0x31261fb8ac90809 0x31ae0db87390f3a))))) (q (q (q (q (w 0x29fa018c6b30061 0x10c45314a7f885a 0x31563318c5494c7 0x35da376c6ed10b1) (w 0x1bec61246f38de6 0x6c632f81b08df7 0xfa158c65f0561 0x10bc670403f89ce)) (q (w 0x21661778e3a89cf 0x1a2d7c3a10b5d 0x24f2612c3af0752 0x2dcc4704ce18c4e) (w 0x35de1638f1c96e7 0x6e26cdc381161d 0x9445fb4dad8e2a 0x276c4bd871b11d6))) (q (q (w 0x2e72128c9d110f2 0x18741b349d19d2e 0xe843598d371ffe 0x255447e49db9c06) (w 0x2e761fa881092ab 0x350e43e8a291a85 0x380c1d080e517fd 0x2ffc108885497ff)) (q (w 0x232a5ffce030742 0x315a1c3c8ef070e 0x42c4778c990376 0xe840108bff06da) (w 0x2b9c58b80431c06 0x232c1028dda97ff 0x42c477809b1d1a 0x3b4c1b6830f12fe)))) (q (q (q (w 0x27fc70183a10042 0x8165738b170086 0x1e346a18cff070d 0x345ee8b5315a6) (w 0x34dc187832312fe 0x27e401086650d66 0x2b9c58b804313fe 0xe1e70183a1043a)) (q (w 0x20ec46583eb1459 0x1acc69b81bb037a 0x3b146608e030742 0x42c09488a511de) (w 0x8ec48f838706d2 0x2ffc102821d0466 0xe8458b804313f2 0x34ba11dcae71c06))) (q (q (w 0xe8411b8e731aba 0x11c436743879c06 0x16c412a834119c6 0x3b4c11d83870742) (w 0x16fc47742559c06 0x27e443e897f13c6 0x36f457e43418376 0x25f22dfc7f708e3)) (q (w 0x22644c4897b1cb6 0x394c7388ba30b7e 0xd046c581bb0216 0x2b9c07283691076) (w 0x16c41a5841305ea 0xe841c382551b52 0xd06010823b1c06 0xd0448487f70fdd))))))) (q (q (q (w 0x42c11a8e5315ce 0x20ec0dd80e506d2 0x16c41a5841305ea 0xe841c382551b52) (w 0x33da11dc23b1c06 0x34fc60742559882 0x16c41088b2f0216 0x394c5738e030742)) (q (w 0x22c12a89d30683 0x27e443e89f711de 0xe1e0108e5315ce 0x3c7c59781131155) (w 0x2b9c70183a10b62 0x9422dfc9d91ca6 0x1f1457b85bf173e 0x2a045fb871315a6))) (q (q (w 0x394c57383410dd6 0x94601083871b16 0xda46958dcd1c51 0x8ec0018e030742) (w 0x8404582508b7f 0x42c2df887884a3 0x21ec7a480d50a6a 0x362c72982511116)) (q (w 0x2b9c1c38043162e 0x944573847084a3 0x9461c38d8b1ca6 0x394c12a834112f5) (w 0x22c4c2898715ce 0x944471802110e2 0x4a3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(16,12953509966),(21,75264524574524632911257745),(23,109413756493959),(24,1035928528602734689),(25,119309226336310),(28,65289410570967669760229511),(31,72845750544066088493457553),(33,869295341987176495),(35,2535548817783202240660741470543901),(36,309514329630174497402702397472),(43,2332719768173730046861926101008415),(56,72845898136035275971076235),(57,15369502753),(60,131956831281210),(64,544755279439118145865691332752),(82,11678122127),(83,12987070831177098764368),(86,2332724718724998253256490438705158),(87,57491443542417847953778846112267059206),(88,9150665986050540372024),(91,118207567044691),(98,66498631664601462463430801),(101,74962256289190918019350625),(106,309514329630138465305336471574),(107,16617236399593237087901235419493253126),(109,4828285578332656777066466674635170098574516238),(110,14362869846),(112,282270278373146871828672757766),(114,9187559539074112315559),(116,8117414157133615882380),(117,1288115257482666006),(121,972895730300936330),(126,14362787926),(131,126456723005504),(132,544757697290793403921059741836),(147,118477903405421912725274630),(156,75264044963701557141061766),(160,1414234198319259698),(192,1825580289944514897476308764278790),(193,1278107),(194,7822338331537795268742),(199,136353803870266),(216,4464621029225822289967),(217,1288047087694594070),(218,1288047087694594062),(219,1288047087694561294),(220,1288046537603203086),(223,105563586428961),(224,1441257444344545336),(229,105555331112985),(232,85772108308513),(233,1035949424827359432),(234,15436054639),(235,12886179873),(236,105563317993505),(248,80273610948643),(253,4888593087034405308172726334472359),(254,64986515114354248252702858),(255,98416089710726),(256,37783396492986988307562525),(258,1080970025723347110),(259,14905419600110310195234),(260,92918531571846),(261,95117554827398),(262,99515601338502),(269,23757373539),(272,2089335797133173826439968242941962),(275,1080943079298834479),(276,10847144907794660253702),(277,10847144912192706764806),(278,113643491678320666228826199),(279,1040437628540108969),(280,869295894494912657),(284,1040455773166362759),(285,131954348843146),(286,8560329705972183711912),(287,1035923583082487942),(288,8486322025807343861928),(293,277330306866150144393750085666),(296,8855473089410034171936),(297,15435948122),(302,900821639964467334),(309,1342097980676988938),(310,1819486138248028170),(313,15435948090),(315,95669055742090),(322,114852675792873176225423405),(324,869290946692645017),(330,1121528813870252205),(331,117656066662489),(337,37782289463144991374442527),(344,11142698173774585741350),(357,10469466139),(360,15435948128),(367,11806461178465904492561),(388,4868293345967603203088656224075916),(389,101167352111273),(390,594269253753459172555980325003),(395,117570471175457090184601610),(398,13651113095329265180691),(399,864774695634083871),(400,11289920815357093109778),(402,12416606359),(403,12081062034),(404,12215279762),(406,136347495440417),(412,127243722429311588778786836),(420,5050787987958966098813960508719228),(431,309521584107542003596212895809),(432,136349643407449),(433,19084645202558366046650584384985904132629327306831293183229986),(434,933921),(437,828762948696719399),(456,2028399433919380983149711151349784),(457,72845455256526777952116878),(459,1121528812326486185),(462,1117024664419237999),(463,64986515060298954740342873),(474,27506087995559712257204238),(491,8681324441756734285428465414176794),(499,2515266397298923014271456770277404),(504,72846193157825370428661928),(505,2031745),(517,864753257372328000),(525,8892199941622528737425),(530,11806713413031996907552),(531,14794739153262386675778),(537,810742502202245148),(541,555396320173131399113672140928788847935498),(545,14429577351),(546,1121515068766822581),(550,7584211040),(555,284757342233196325944519417870),(562,10470162465),(563,128108541304966),(565,16711819465),(566,2596433184796258281169245700333590),(567,869290946961080477),(568,4722861932160338886686),(569,564567458592767445992035500180),(570,1049431081818857606),(571,69823436013043914066174088),(575,1486230763086635018),(576,1486237360156401674),(579,38689869442725882091987023),(582,68915892971990466314748043),(584,517250467903347459517481587828144619454530),(585,1085473625216540847),(598,132505111470256),(605,57496048109911269118111202800784588822),(608,12322920481182758551622),(609,37783211921949166198521888),(610,12322920481182758551566),(611,12322920481182758518798),(612,12322920480632667160590),(627,16107872465),(629,127005942538409),(630,16107839632),(631,14295900304),(633,2028466291749516060052333485178886),(640,12470404365078758055954),(641,3813882065134531181969828853543102339344777250),(643,1035946675779821768),(649,83569393803297),(653,71636972158769917806723212),(661,8486331036855224877224),(662,62678672613401),(666,2596420805395902334365444822269983),(668,1540279456911474758),(669,1540279456911474710),(670,1540279456911376406),(671,1540278906820018198),(673,14564253847),(675,68916704763853643288092819),(691,123314123386405014953541657),(701,75263491412736369298186390),(703,1117020815256895700),(705,116010759012502),(706,1035946121862725766),(709,1558296054712647754),(710,1558296054712647706),(711,1558296054712582170),(712,1558295504352788506),(719,100949475365906288218857486),(723,113945981261522419182649358),(724,2028478672963555933725056765018140),(727,75264524637588223981707438),(728,9187559539074112348340),(729,203417369329699),(730,4612208496463812714556),(731,100949106403997718168330257),(732,702614320642777113),(733,316941969902744220258676195350),(734,55314924076472482522644510),(736,105563317608481),(737,869295894897729693),(738,26296202859679909463449614),(739,38689795547630756778164241),(744,12987084341976316444752),(745,12987084341976316444704),(746,12987084341976316379168),(747,12987084341976047943712),(749,23757471843),(750,4462635250374772020399927075176592),(751,1884387),(763,117570471193471488694116358),(764,9150670557827942711496),(765,4722861914566810861600),(771,132502896615563),(772,79172488405073),(781,2454431560583041301546289728946210),(782,1026919682631073959),(785,13282160193960348811304),(786,297137346941367964621597106216),(788,4722911478904676614200),(789,1085494517749383337),(790,1121523314298642585),(791,827009236169488605247933964302),(792,833266547921461338),(795,16643956814),(796,103367253150599759224029199),(797,74962293209726508034818248),(798,37783211944481459865616416),(808,1639371844329504812),(809,37480722217142522764345388),(820,309521584070648515997811310680),(821,10551929453568162258958),(823,36574175444400737622622240),(824,1121528811319795872),(828,7084207325725359611937),(848,869298093920813089),(852,136901546647641),(853,1010270902270517682980363075634),(855,16645005529),(856,16443408564),(858,127008761110697),(859,517290344804090521445893640713561082110000),(873,1121523865061097589),(878,287236849089221411937397956634),(884,57123921881760154756759566),(885,28455207022),(886,4612231017211601191004),(887,111225787599531549473382477),(889,4612181473766201106491),(892,132505983983792),(893,508960090113040416),(894,96722588789153246367678496),(895,274852008567090856346597449754),(896,14351864145614343323654),(897,309521584070576447955929595929),(898,14499438098204019736582),(899,14647012050793696149510),(900,14315123789751604543522),(901,14942159955973048975366),(902,15089733908562725388294),(903,15089887040847405711394),(904,3449143),(905,3481969),(906,10588926520659726876686),(907,3547451),(908,13688047119174080364604),(909,14362001441),(910,3350797),(912,5050916748228279694518374927654944),(915,65288783476248604570755222),(918,3514649),(919,3547417),(920,864774697848881185),(921,3416349),(922,4722861914566542360608),(923,75264524470952838343073969),(924,3383583),(928,127006881964198),(929,1080925489730166817),(933,8707709976289622728844),(934,33853944681719847509622818),(935,82320907335722845267552420872734091202457054851710982),(936,14499591248083033849922),(937,28992077934),(938,69823878667341090608521391),(939,10884029392041627942946),(944,3350827),(945,12322780866295170981919),(946,272363433217689461274695614478),(947,4722830383870988599310),(949,316946806048744545341571121166),(951,2271877479334687806636249575604240),(952,3186995),(953,26296202859679909463449626),(954,136904768725208),(955,503638508511097501600358499547805483597858),(956,3383607),(958,10551803352778528759833),(961,3547447),(962,12885540897),(964,1040432681274704047),(965,3383611),(966,3416379),(969,38689684921224353523425302),(971,9150404784419448447030),(973,80273610948675),(976,1040433231030476969),(978,3547457),(979,3219811),(980,2028448957264014187361744988487686),(981,3219787),(982,14647165200672710262850),(983,2990435),(984,14942313105852063088706),(985,15052993570294320398402),(986,8892357570357997478059),(987,2535581004225035443403865492676622),(988,3318091),(990,80273610948709),(992,58035080944080237218766879),(993,38689869474251629440720922),(994,3481935),(995,3514703),(997,53199119357155448965939336),(999,3383639),(1000,3121495),(1001,2596433184796295188168745448374294),(1003,3514711),(1007,3383643),(1008,2842911),(1011,3514715),(1012,859166961513258265664530341919),(1013,1044962122311065775),(1015,80273610948638),(1017,13909362977973501091862),(1018,9187564043226314383574),(1019,43526052368037916686147606),(1020,1035926881885814886),(1022,80273610948722),(1023,55616380669045303061651592),(1024,702641815480746012),(1027,3039591),(1028,3449191),(1029,3481959),(1032,1121502422705299632),(1034,100059920646177),(1035,38689684948263546493599770),(1037,2028404386284037923464322595749894),(1039,1278045),(1040,4722830383871055749134),(1041,2810167),(1042,111526764432600378628030481),(1043,65289669010057027776749704),(1044,455612715245090992391564951686),(1045,3449203),(1049,297140974714950986839901093940),(1050,67133518578307852587661242631723483170),(1051,11806479192865622130736),(1053,1121502422705299616),(1054,13651153631026661179442),(1055,10551929453568162258970),(1058,126454038577185),(1059,38689205292378633242099729),(1061,4612231017211601059900),(1062,4612181467718820233248),(1063,8892371075658583056529),(1064,1035896640617848925),(1066,9187559539074112323751),(1067,65289410679054060817121425),(1068,7121267467402305732742),(1069,28186771566),(1070,1035933474257379361),(1071,3763581666092763922438),(1072,38689684907728950354436127),(1073,614076596982460081380659560600),(1074,12765561280206010277919),(1076,85770228949019),(1077,2332704912893443004169322554933270),(1078,1288055334098952214),(1094,7748497284557959864409),(1097,56825306493165181198278796),(1104,6752269527285920596103),(1116,37782990583552574813896735),(1117,132506990485703),(1134,2596420803582329096965970278793247),(1135,11677851678),(1151,7708172398800220013494626989596701),(1152,12765561280205473407007),(1154,819735405792378934),(1158,864771402066083904),(1159,309521584070553912365539541018),(1161,80273610948686),(1162,1080925486374445071),(1163,14315123807345938333762),(1165,80273610948698),(1167,80273610948704),(1169,126455515504777),(1170,36574286084320138514333728),(1172,1026919683100868776),(1174,132505983885488),(1176,118761685377159),(1178,4058720581118111186975),(1180,98967590600828),(1182,1121528813937164464),(1185,72846340947973834312122568),(1186,103916131229862),(1187,12618009843415447429145),(1188,16926990841650492131713038),(1189,131953610055734),(1190,1031424380426772503),(1191,819754099772031030),(1192,14020088512500852293692),(1194,79173159346191),(1195,4722861911817964568602),(1200,247607957310063223079140941863),(1246,27808651527885493341773846),(1256,85763987578907),(1259,4612194960923368480800),(1261,869295345477451944),(1263,10201727009),(1281,477899263172476094639711199263),(1289,105563317600289),(1300,783705507583754289),(1301,12322934001327489499206),(1303,12885639201),(1304,9187564022331163779168),(1305,125359158403281),(1306,131956831797359),(1307,2629919),(1308,1117019159009239136),(1309,1810633),(1310,4722861914566810796064),(1311,9187564030578843320350),(1312,10551947470165694996502),(1313,97019654687312215718232095),(1314,316932297167877614730114940942),(1315,3449209),(1316,3088705),(1317,52782665293851),(1318,1026940026482163865),(1319,307043889607107016498484551694),(1320,3088737),(1321,37887480728195765903539943364824760456),(1322,36574286124865180886564896),(1323,12986944725439260139551),(1324,130304208887976),(1325,126450682552347),(1326,10589007612394074669088),(1327,2129900615736198756450881027457048),(1328,940909693458729988909940834361),(1329,1117025214175879373),(1330,508960090381549647),(1331,4722911482203614150712),(1332,38690090862199362336251929),(1333,10551749296938616569873),(1334,4722861932160876150816),(1335,1121514516997619865),(1336,1080943081916342302),(1337,44131105699797614385815567),(1338,131947905630289),(1339,1026940026280878283),(1340,10551969999160760197152),(1341,3547423),(1342,11142297321521979711530),(1343,118210990121095),(1344,28723642478),(1345,2231290379322260624283360104275985),(1346,1288129556637212686),(1347,3732416491815970588799672391032858),(1348,1085463728604979342),(1349,12987052816778924777545),(1350,10551947470165694996494),(1351,12886081569),(1352,2596448044913133964965615703031840),(1353,11437526296992653131814),(1354,123617277192009961460531234),(1355,16617114724944771795730637837180223498),(1356,14020088512500382261301),(1357,118211527385238),(1358,65289927079803932852248712),(1359,131947905556510),(1360,10551974489564368805902),(1361,2629947),(1362,96718788444595699669467183),(1363,1121523864993988761),(1364,1085473625686147217),(1365,869295895233167516),(1366,3121505),(1367,1085495066498539680),(1368,86441553765684210439553055),(1369,12987070831177367224352),(1370,3514721),(1371,29319845722916825407553568),(1372,309514329630138468605683433504),(1373,869298093920854161),(1374,1085473625417785504),(1375,2028404386284037923462673126735878),(1376,309520072249192106574746091552),(1377,316941969902793790644325449754),(1378,309512818472836928721450778650),(1379,2580767),(1380,1572993),(1381,1040428282691068039),(1382,80273610948732),(1383,4381532833944430458716821853388814),(1384,12885377057),(1385,3481903),(1386,309519768837001462063827255318),(1387,1121528813870096557),(1388,3449175),(1389,2810143),(1390,869291496716894365),(1391,3088727),(1392,2547999),(1393,1056846),(1394,3547439),(1395,1966209),(1396,38689684921224353523425294),(1397,4722861929412298424346),(1398,1121502422705283232),(1399,1040432131183337622),(1400,1117010367546597430),(1401,2892119),(1402,3416445),(1403,3514655),(1404,1121530462063755417),(1405,1116998272918749241),(1406,4722861932161144586272),(1407,4888625262593950509262858871750796),(1408,16107036702),(1409,131954281144384),(1410,1085473625686343855),(1411,34758831188952601950732314),(1412,215419702899913913437641719833),(1413,3416411),(1414,2842967),(1415,36574286124867380446691360),(1416,118761685573767),(1417,38385170492571267276562905856058064922),(1418,1085473624679514269),(1419,1425454),(1420,1044962120432017583),(1421,26599578080260235488075790),(1422,1040432130981970062),(1423,15435948062),(1424,103371643655833837485285398),(1425,85766269542459),(1426,105558955417664),(1427,105560565874735),(1428,105564794118208),(1429,13208413754460270542886),(1430,136904834932766),(1431,4722861896422922567694),(1432,272361317486784133336708333585),(1433,4722861932161144651808),(1434,972895731307700371),(1435,118211795427475),(1436,9150670557827942449320),(1437,16443138194),(1438,869295345141883022),(1439,126454307012635),(1440,4612231017211601027128),(1441,16711983288),(1442,309521584070549423609117614102),(1443,37781108803955435071840278),(1444,3383667),(1445,4722861909618672943126),(1446,1035927975893524519),(1447,5050916748228279694518374927663136),(1448,103916265373852),(1449,27918336110),(1450,316950433453554850310979813432),(1451,827043686681441294707860275270),(1452,9187564032779745763501),(1453,29922832695026112912244742),(1454,113643749955256794804297784),(1455,13872496542762679066649),(1456,136347294523422),(1457,3416435),(1458,34758831188952051322503190),(1459,1693423836756484184),(1460,1819518574713471015),(1461,67963555881682433734205539306254295058),(1462,819690870202114073),(1463,972895731106103367),(1464,4722861911267604774938),(1465,864791192133902366),(1466,13651108582383788974135),(1467,7969930299079226622057),(1468,11585073225236054728730),(1469,4722861896422922600470),(1470,4612181450124486393898),(1471,869293696008462448),(1472,1085495067505270953),(1473,12322920488329584156742),(1474,4612181450124486377504),(1475,101167351906355),(1476,7084252354570109820987),(1477,477896845173195353846318374943),(1478,62871263855890825760309384),(1479,1026940026280837319),(1480,86441553801713007995387935),(1481,30225064158939170161885194),(1482,106115020226720),(1483,58337054090517623562469515),(1484,136904768684244),(1485,1121523865061171383),(1486,75262753538480817680253084),(1487,12322888959833724805134),(1488,10551929440923711389721),(1489,100617461899411),(1490,8412733230438581674154),(1491,12765561280206010277917),(1492,4722888963655721566290),(1493,544999334170386520),(1494,4612181467718820184138),(1495,2028466290842674116885172300431366),(1496,1292566082363932698),(1497,10552240204141474078734),(1498,34155991763780352463994912),(1499,8892272008013733568687),(1500,1085497268139204777),(1501,12765583798204147130397),(1502,10552186154348875866134),(1503,1121528813870252208),(1504,316941969755201819257287737366),(1505,869298094524833945),(1506,316941969755170267668999782422),(1507,4464607497534541529120),(1508,4722861911817964634138),(1509,12765709902292852490266),(1510,23576857725373137717116934),(1511,4464607515128942428192),(1512,13577312604388730871887),(1513,1085494518957400233),(1514,12987052816778052313120),(1515,4464607515129210863648),(1516,869295894494970001),(1517,1035925232752582790),(1518,233104854622318),(1519,1427417852168333696718894947099518822244433951),(1520,4612181467718618447901),(1521,100616656593031),(1522,132506990485680),(1523,55616491349509745386070151),(1524,106114683740217),(1525,4722861905220089495590),(1526,3288653839),(1527,1035946675981140168),(1528,508942496047685664),(1529,118761685926023),(1530,38689869474234035106930714),(1532,1950088878576943126),(1533,12987070831177165439005),(1534,111225344855148633803726895),(1536,972895730301067417),(1537,106394622395774244099989536),(1538,824256049930616982),(1539,1085497268072095913),(1540,616568195125877223662843969680),(1541,1044962122311319761),(1542,1121530463808970968),(1544,188030850195478),(1545,500916249596007452038377671161135122415682),(1546,100059182276633),(1547,309521584070576447957808676896),(1548,11437373169657520209951),(1549,100949475365906288218857546),(1550,11622025295916583059516),(1551,1121528814205984976),(1552,10551893412126692425745),(1553,1121530462130938039),(1554,8412584594056007590023),(1555,72845344589573134576918664),(1556,869298093518168209),(1557,106115489857593),(1558,132505111232621),(1559,824254950485975175),(1560,136903359135890),(1561,940873120095320660024565923891),(1562,8657977441),(1563,85765799534619),(1564,96768768565387),(1565,2028466291749552967052931537059858),(1566,1121528812863496361),(1567,63145794043468081046720747826571771949),(1569,32946106614362808659296262),(1570,2535581007851665260734022372622370),(1571,72542670448848202525573264),(1572,1441187618913386528),(1573,104580053358461655569883162),(1574,132506721984685),(1575,136905372475561),(1576,3039579),(1577,4722861927213006635030),(1578,31131869222130632009891854),(1579,1121502422369616032),(1580,27112816739),(1581,70427898814747242860322966),(1582,15200693644017212915800),(1583,11806353092076122865689),(1584,68915893012521213693763723),(1585,118761685942470),(1586,1292580927314640918),(1587,136904701386921),(1588,1012658830855501810954313785354),(1589,19647258394216945615552526),(1590,9187564034977762304174),(1591,103916131229846),(1592,1292583676697788442),(1593,1040450275608019079),(1594,103367400792108542871592982),(1595,75264044855604722401665196),(1596,8597218666330316988586),(1597,126449676247070),(1598,1121523315305160857),(1599,108202698242195238399959087),(1600,127008090284233),(1601,118761684885527),(1602,1666466566462398514),(1603,1085473625417687185),(1604,2028471242300489109506482273075206),(1605,24764219502),(1606,100616455241874),(1607,1121523315238314134),(1608,869298093920878737),(1609,136905572950073),(1610,777516413887801487880154890284),(1611,12618090908207934595091),(1612,4722722293080878473238),(1613,1121521666105204940),(1614,95669055742107),(1615,10551893412126692392977),(1616,12618090910408166268998),(1617,62674243395611),(1618,1121521666105114777),(1619,1121502421899804825),(1620,4462667441652123926058495919726737),(1621,9187564043226448634072),(1622,136905372664009),(1623,12618090910408166268950),(1624,1121523865061171353),(1625,11806479192865622130720),(1626,70428452361209932601024662),(1627,9187518998982964994201),(1628,11806479192865622065184),(1629,1121528813870317779),(1630,869291496448458905),(1631,38689684921235351458594830),(1633,3813882065300684681442640847924237334619635743),(1634,66496823744058005491163275),(1635,12322934001327489499150),(1636,309521584070535900715876286496),(1637,9187473962985214902432),(1638,4722861895872831209486),(1639,123616871363640339850395682),(1640,14020088509750865256508),(1641,16443449524),(1642,75264192533143952200892568),(1643,136904768463029),(1644,1117024664621359281),(1645,2535600817311215543840439949131810),(1646,111611974123661),(1647,55501394686194538251345196844847587342),(1648,1121528813870055600),(1649,1121515066753458342),(1650,114852675792881974466011165),(1651,2434136767347830231678982132613144),(1652,2535600816102142132265419658395682),(1653,96218878623889),(1654,96768768483467),(1655,123615100291544634567647238),(1656,11806479223652350337056),(1657,114859759342597481028821024),(1658,117269494144196338226946082),(1660,96718788228419618550841369),(1661,122105197422654854925770786),(1662,126456051916854),(1663,106114483200145),(1664,13651153631026661310546),(1665,12322785372643577421855),(1666,827014072463315092195213172750),(1667,274852008530183857402108174353),(1668,106390084312058685821747280),(1669,62675317153807),(1670,23576857725373137717157894),(1671,869295895300276381),(1672,1121528813870227601),(1673,1044962122311000233),(1674,7121294492848293650486),(1675,1049465169229701254),(1676,1080963972637270070),(1677,869296444452053046),(1678,98967590600794),(1679,85771571437601),(1680,968375087236817043),(1681,1441214557283811360),(1682,114912589840528),(1683,124523528879916753845878816),(1684,98416425255046),(1685,1035946125889290374),(1686,1121528813869990061),(1687,1040432681274695830),(1688,8412526041763293757582),(1689,8486326528305781686406),(1690,111829918476942290041921591),(1691,15369437304),(1692,4722888963655721435186),(1693,131949046538321),(1694,11437499272096421175334),(1696,1594328697606103079),(1698,66496823744058005826723980),(1699,12987016787981905428497),(1700,1080926589241925649),(1701,1878064273109434418),(1702,129757540335659),(1703,1035927976296177703),(1704,1121528813870399654),(1705,132502963167313),(1706,106390194929469433955590176),(1707,8117288054694178029595),(1708,9664061455),(1709,111225898279992691517685777),(1711,12617969311018801094687),(1712,10551803340134145040398),(1713,83569394008097),(1714,62678673006609),(1715,10469621787),(1716,1012654900665982928595003195398),(1717,100617193644201),(1718,12987016787981905813536),(1719,105557411618831),(1720,96218408665227),(1721,797233348962942992),(1722,98967590600818),(1723,96218407903247),(1724,68915892971992665942253714),(1725,98967590600762),(1726,8412526042313250930856),(1727,98967590600734),(1728,14832787611),(1729,864790096045736000),(1730,1040455773099180166),(1731,101716571013289),(1732,96218878623886),(1734,8412584596254762442891),(1735,1085464828720332816),(1736,1116976276981891161),(1737,9187564043223428407462),(1738,968374537145409671),(1739,1121502421899878560),(1740,117657945956491),(1741,299616551934913580619228512281),(1742,2028466291749516073564784185065478),(1743,127006881923171),(1744,788210208870621214),(1745,39553315457701124317728498323452528351573342044174),(1746,96768768532615),(1747,129757808771242),(1748,9187577558973266985127),(1749,111225898279992691584794671),(1750,272361317486784132786616975374),(1751,65289410557456870878118033),(1752,1121528814205984944),(1753,4464607515129210921040),(1754,1085492868750647441),(1755,117570471080877648846643206),(1756,1117024664621359272),(1757,131957033476281),(1758,6510321694),(1759,7449468958),(1760,10469998625),(1761,136349643120727),(1762,824254949143756935),(1763,684613670324084766),(1764,869296444452053106),(1765,36558171682005433899783182154179158156),(1766,16443400371),(1767,136353804386393),(1768,37887237359087562859652910133361606792),(1769,7121294487350735511648),(1770,4888538614952556745798021771690104),(1771,1049465171511795922),(1772,96768768655499),(1773,101167352152230),(1774,869298643206905886),(1776,1121502422503882782),(1777,128104850071694),(1778,4612199489264557948960),(1779,896308694488260742),(1780,96218878451854),(1781,12765709902292852555850),(1782,100059182391311),(1783,7121262966551994310710),(1784,100059182276625),(1785,65288783476248604570755208),(1786,567622228614437842636289078378078121730074),(1787,7084234306634415071249),(1788,9187564045974489211056),(1789,128106460790951),(1790,64986847178252377344000064),(1791,79173159493713),(1792,702640713217220636),(1793,16644579511),(1794,53331750010897),(1795,864740062561566745),(1796,864757656761294912),(1797,96768767614991),(1798,27381350499),(1799,26297162157915291007500302),(1800,12765664862997775466522),(1801,1292583126337929242),(1802,16175112368),(1803,8892357563210836279438),(1804,1414190210337841178),(1805,7084247865269100265536),(1806,11437499272096353927190),(1807,287236849089221411937397956637),(1808,101167351849095),(1809,74962256293718160435437736),(1811,4624867290104531573915252033724550),(1813,9187564043226314358984),(1814,96768768712870),(1816,79172421288017),(1817,1026919682832425128),(1818,12618117929806504124441),(1819,1932092074401251350),(1820,8412584591307564245134),(1822,1116991675178483832),(1823,1540348726748053526),(1824,10551893420373029634070),(1825,792729752825946256),(1826,1085473625417834557),(1828,968375087236792473),(1829,13651113095330339184727),(1830,16644874357),(1831,1427397433564722662833685203747628447959343133),(1832,124806650757288),(1833,16108011631),(1835,123314123386405015691821122),(1836,8412584595705812050080),(1838,819684821075894287),(1839,113643749955257346237980728),(1840,1012654900665982928595003260938),(1841,4612181467718081576989),(1842,4722830402015615115286),(1844,8412710711340798935190),(1845,27918860398),(1846,1116998264596930615),(1847,1080943078694838302),(1848,968375087236792467),(1849,1040432681274720431),(1850,131948911779867),(1851,4722861909068581486614),(1852,38689869474233485082574874),(1853,517286689366230118061172669833153459150879),(1854,136904768422068),(1855,284752808613717738307371589654),(1856,4192710258614144095408718211193115768867061794),(1857,11437499272096421175318),(1858,1121521114201645228),(1859,1418650926796947470),(1860,136347495702621),(1861,810742502202212376),(1862,37781108803954885181751310),(1863,1026919682631098536),(1864,98967590600782),(1865,1035927975088218151),(1866,828762948898177171),(1867,85765866643483),(1868,7651336303),(1869,75264524642109965081100456),(1870,3039519),(1871,1292596872448065586),(1872,38689832594259435416059936),(1873,96768767647783),(1874,30831298194872739230449698),(1875,153824247165813226898073070772647151149090),(1876,118761685925911),(1877,149740858397634021793185290809142935814175),(1878,5608355196642161033248),(1879,5608355194441929539616),(1880,98967590600800),(1881,1085473625149415538),(1882,12886147105),(1883,28724166766),(1884,761886),(1885,16107307089),(1886,7084342435913606955041),(1887,684599925757173783),(1888,326700152473745282911945908799332780597270),(1889,11437373169657520111647),(1891,8657838110),(1892,6442835983),(1893,2596457947526274276961973709307935),(1894,11437247068317056942099),(1895,104576695600647841765384221),(1896,2535585955985303143781221217329166),(1897,1121502422369714342),(1898,1121523315305357481),(1899,7449870383),(1901,64080005136009323428872337),(1902,1932161894329286678),(1903,16616688732437931716369072554770653190),(1910,122408351372412926619615298),(1913,27717009518),(1914,123315045737123898500644930),(1917,91277957930339488240082982),(1918,1040432681274515591),(1920,10847144907794660253719),(1921,123617129618052973334986786),(1926,15435948079),(1927,1121530463808970936),(1928,11437526291494759424041),(1933,27381252195),(1935,106115020071065),(1937,792729751214448679),(1938,11843327642267988451354),(1939,13872496542763753201720),(1948,16107036719),(1951,824254950418817166),(1953,828762946549137542),(1957,121510062260368),(1958,6936682921528617173085),(1959,309518258860462692325686239249),(1965,1121528813870317752),(1966,963870381855465495),(1969,702630268997738589),(1970,1269895),(1971,819705163584626715),(1972,66498483964537087903039633),(1973,55617266144289887205113992),(1976,824242854582894622),(1977,113643491624268673533354039),(1978,108202919603130170765598758),(1979,74960116241692341310070841),(1983,111829881506892948957519927),(1985,544751652698588818922605330580),(1986,122407096840672632358789126),(1987,471003302292031396619141248257605373231130),(1991,1026919682966642856),(1992,702614872076328991),(1997,869298093987930257),(1999,648571676547883039),(2001,157238484533262),(2003,1085473625417654417),(2004,3892699151),(2008,79171347398689),(2013,7121271967153038532638),(2015,309514329630138465305269288977),(2017,1116976276981882958),(2019,8321753115),(2020,136347495161883),(2021,1116976276981882938),(2024,810742502202146832),(2025,53332555817038),(2031,7449559087),(2034,66800715464475091397607563),(2035,963853891463290969),(2037,1121502421430018193),(2043,11142914363602015477798),(2045,103916198355110),(2048,869295894763380881),(2051,869298643206905946),(2052,1085473625686122641),(2054,284753715345052498618726211606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387203 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20446d4834b0b61 0x94470183a105ea 0xaec13783f484ab 0x10640f48255128a) (w 0xe8417a809f1022 0x956128823b1c06 0x7a44778b471195 0xdb462b830f0216)) (q (w 0x25fc70183a11da6 0x83c7f58b9c84df 0x9bc11f8bdb0422 0x95458b804313fe) (w 0xc5738e0304a2 0xd2c246423f8476 0x36a45ed82b9049e 0x315c00186b31a6e))) (q (q (w 0x8fc0dd883b0832 0x8fe11d8e030742 0x380c62b81bb04dd 0x278c4128d5a84a3) (w 0x25fc43e88a511de 0x3b0447b425593f2 0x12ac2c98255176a 0x19146b8813900b2)) (q (w 0x150c30986110c7e 0x338c36781bb029a 0x35e459d883b09da 0x1e24163875505ea) (w 0x3b4c1b6810b040a 0xe843598d370042 0x240018ae71c06 0x334a09cc23f0476)))) (q (q (q (w 0x184c3678b9b1812 0x21f4718808d0ed6 0x87470183a11452 0x2c5c02189f90042) (w 0x2b9c11f8139046e 0x26c38a8d60840b 0x95633281bb11de 0x199404d816d1b59)) (q (w 0x20ec637810b11de 0x8cc71388cb04aa 0x34dc11d80090006 0x25fc10283a10d66) (w 0x8dc58b8ae70086 0x8409c821d047e 0x8412a8aab1c06 0x389c465897f043a))) (q (q (w 0x240018233040a 0xe843598d370476 0x8dc58b80431c06 0x956573823f0272) (w 0x2bd44fd88ff13c5 0x358439d878d1616 0x106447781bb0136 0x27fc0108255058e)) (q (w 0x81471388cb12fe 0x8ec00480030466 0x380c1d086b31a6e 0x4e411b8b170086) (w 0x23f209ccae7047e 0x33842d742058136 0x380c40881390742 0x10a11dc29d0467))))) (q (q (q (q (w 0x29e4010423f8de2 0x2bdc12ac97f0376 0x21f404682b50ed2 0xb1c10e80210cca) (w 0x276c39b883b060e 0x8ec09c82fd0606 0x2bdc7d1426f9c06 0x8fc10282b50ed2)) (q (w 0x1cdc41d81bb04de 0xb1c17e830313b6 0x4e4701821d0476 0x2a0a11dc0210cca) (w 0x23f469484831a9a 0x115c4f081351936 0x177c34181bb040a 0x37544458dff1436))) (q (q (w 0x27c478786cf0a9e 0x313c61a82c7060e 0x34dc1198b3b18da 0x84332829d0d66) (w 0x3b4c1d0836d01e2 0x8fc4c680430476 0x952021ce030272 0x10c6278dd50e7e)) (q (w 0x8ec1d08ed30272 0x23ba102ce030d66 0x88423c84ff076a 0x99413382690c92) (w 0x81456982b50566 0x27dc2ef86830376 0x3c3c3678dd50656 0x376c4fd82c713c6)))) (q (q (q (w 0x2341198b3b189e 0x27fc4bf825110fa 0x3c402189f3135a 0x199411d8ed306da) (w 0xe843598021053a 0x3d0a021c1391c06 0x274c69081fb04ea 0x335c3098601087e)) (q (w 0x1e244fb802105a2 0x3fec11a821d05ee 0x380c1d08139160a 0x34920fdc043162e) (w 0x1a2c324848509ca 0x18cc32b82710c0e 0x177c6278e7d13b6 0x2c5c09c82f70f12))) (q (q (w 0x81670183a10086 0x42c53d8a4111dd 0x124c0fd8369101a 0x10640dd89e3040a) (w 0x4e40218b1705ee 0x7ee4bf8e030742 0x2002102c2150409 0x231a110cacd17f6)) (q (w 0x88473889e117f6 0x16f40db87390fe2 0x2c5c17b84190376 0x20c0fd81390086) (w 0xe841b4810b1c42 0x1f4437242219c06 0x2892119c6f11642 0x8cc47e88b3149e)))))) (q (q (q (q (q (w 0x1a2c3258221103e 0x5340f6809f0172 0xda4611810b0a9e 0x841fa84930696) (w 0x6ec58283d10f12 0x10c58b82f70832 0x4e40fd8e030742 0x276a010c083040a)) (q (w 0x8464383eb10b2 0x10c58b8b051c42 0x81470183a10272 0x3ac5968ef28043) (w 0x174c3fd87f114f6 0x308c085854f103e 0xfac66b834b06d2 0xd2474786f10926))) (q (q (w 0xb0c1608b3d046a 0x1acc69b82050042 0xbdc20c81bb160a 0xe8409c8043162e) (w 0x228a010c1fb1c06 0x17542ac8fe70b32 0x25fa021c5310bae 0x16e445240b98e62)) (q (w 0x5bc37f413983a2 0x21741448844829b 0x6d20f6c9f70376 0x16320fdc58d0fc2) (w 0x4444b1420589e2 0x16c0d342219146 0x6820c1c1870306 0x7ac02042339f06)))) (q (q (q (w 0x11ba0b2c16502c6 0x5ec4bc423b83ce 0x170211fc8e9137e 0x284a128c1bb1b2e) (w 0x9460dd82511b2e 0x6d212ac2710481 0x3012137cbb3186e 0x17c0c342bb849e)) (q (w 0x1400480a28683 0xd2676388ee8147 0x26fc43b81cd1171 0x3d3c437438791d2) (w 0x257c470896312e6 0x6ec0d181d68743 0x115e19689a287eb 0x2562242cb7311f5))) (q (q (w 0x397c47d448d9cda 0x166c727449391ea 0x16c637d8a1e8b5f 0x32ca2dccaf70369) (w 0x4ac3ff45bd86f6 0x17065268a9c8b7f 0x2ba2238c47111dd 0x264443989750116)) (q (w 0x18fe4728ac9132a 0x2632322c91511ed 0xf9659188bf07ca 0x26fa0c1c1830341) (w 0xbcc1f847159fa6 0x27343308a1887e3 0x1cde21f85388e63 0x1d564ef8f1f08c9))))) (q (q (q (q (w 0x14fa3b4c7a7101d 0x2bba29fc35d1046 0x17642ef8697061e 0x267c32d899c8ed7) (w 0xf6418c8a248f4f 0x32c23e8c3cd079e 0x28cc4a147e1994a 0x8407e45278a4e)) (q (w 0x102c4cf40dd81ba 0x200626989868817 0x20360dd8289151d 0xc321cbc2f3072d) (w 0x133c77a430d84ea 0xb9a407c5d30bae 0x133c2698ef5050a 0xb9e13d8b92850b))) (q (q (w 0x20461e583c900a6 0x208e447838d11f5 0x35fa406c80d13bd 0x16a2412c2eb05e2) (w 0x74447745a9892a 0x211657a8e6a9077 0x216631385271955 0x21e609883a71969)) (q (w 0x2d52100c3190401 0x1a3434586130c96 0x231e27c8a689173 0x582484c661113d) (w 0x30da48ac167068a 0x2b6c71a49439d2e 0x274e63881b292f7 0x1e347418be916f1)))) (q (q (q (w 0x276639e87110e76 0x2aca4edcf6712c5 0xe9c77e49e18a9e 0x27342d889fc9427) (w 0x14f42598a568b63 0x1ce43f8873d15b2 0x32bc5868ba69453 0x3bec3844a2d89f2)) (q (w 0x293e1b9837719ea 0x17fa08dc11b1d99 0x2efa52bc24d048e 0x29b2534cdb10942) (w 0x20c4a44a798aae 0x2aae22e80d69507 0x132256dcc1d0799 0x11542e84b0d8f8e))) (q (q (w 0x1f1455a81ab098e 0x133c3758a8115fa 0x2f244b089569643 0x98613084749647) (w 0x36ca23ac69b1a69 0x76c5364b2d8b32 0x5ec2c841db89aa 0x37dc5974b3b89f2)) (q (w 0x84564810b025a 0x197c6458daa967b 0xb5404480da968f 0x2e6e28f816096ab) (w 0x27945048e4b13a9 0x14e24eac5e90bc6 0x29b476e4b9d8aae 0x217451c4ba79502))))))) (q (q (q (q (q (q (w 0x2b2416b8b470362 0x73c4fc41b1865a 0x6c60d8832d91ee 0x27fa51ccb550ea5) (w 0x2d564bf89f913ae 0x2ece6598a371481 0x3daa5dac0051b89 0x12940d14bdb8732)) (q (w 0x2e6a14dc07f0536 0x12943444b9b8a4a 0x3b3c4604be9893e 0x19744624bf79342) (w 0x2bf433b86f297f7 0x197c39a4677970a 0x196c2fd4bff85ae 0xb5c5488bce980b))) (q (q (w 0x16842af8a649523 0x2ccc35c85b49813 0x1aec1b146b98bf6 0x2ed21b1c3850716) (w 0x30fc78146bb825a 0x29946048ef519d2 0x212440e837509a6 0x3bcc41c86bd0c3e)) (q (w 0x174433a86ec9813 0x22f233acef30fe2 0xf7446080211e06 0x22dc46688bf07ca) (w 0x33a41978834917f 0x1bd435f8e5f0c42 0x1ec445f864f0d36 0x1bb4415864d0f66)))) (q (q (q (w 0x22dc466885b1096 0x3bcc41c86f51186 0x1bd42af856517f6 0xcbe40f88cb11ae) (w 0x19a4779867518b9 0x1bd4465881f065e 0x1752197c8d70d36 0x19b433986e5155a)) (q (w 0x39446a8466d8de2 0x2e0436a46738c3a 0xfb400646758c6a 0xb464646f587d6) (w 0x191c3a08d85000a 0x20c15c8d048e83 0x6cc04385f68573 0x33e476f4087836e))) (q (q (w 0x26845648ea0916f 0x233661a89fa917f 0x3962556c6651395 0xf446154aed95da) (w 0xdc4591835a9703 0x1e0c20b841907a2 0x3acc20c4b238ea6 0x4440e48b2e97f7)) (q (w 0x30d4332802112de 0x115448b4c0f8136 0x35b468185150916 0x26c26986fb198e) (w 0x3c7c6e48bfa983b 0x79c60e8a1d162a 0x6d46b085f711aa 0x2bdc3e38ab5023a))))) (q (q (q (q (w 0x22bc1b28a81165e 0x30d447c809b181e 0x25bc50489b7125e 0x254c33289890042) (w 0x26225fdc9cb13f6 0x303e5fd89a107aa 0x29b42ca84cf0f65 0x2ad46aa85671666)) (q (w 0x303c51e4c1d9502 0x2b244d089530592 0x333c62f4c0f97f6 0x1e74497870f0706) (w 0x26dc5048c1d1de6 0x19944f68ac9181e 0x22bc0ee89531396 0x1cd2607cbfb1342))) (q (q (w 0x303c611c2cf0712 0x2b244a989cb0cca 0x2fec4d088af03ba 0x342c06d41dd93f6) (w 0x24bc32f82d70ea6 0x2b244a98a09136e 0x303e5fd89a106ca 0x15fa615c3d10bf5)) (q (w 0x22841d18263020a 0x3445ed807b1aea 0x7740f28035004e 0x98e0f28dca804f) (w 0x55c3fe8027019d 0x9e0ee81e50202 0xf43d8850b0869 0xdc41c2815f19f6)))) (q (q (q (w 0x9c0d083d1126a 0x288c542826300de 0x32a45268ca513ba 0xb1c64c810b1416) (w 0x24bc3a989b701b6 0x26c0da816b1412 0x7740f28af712a6 0x29b426784cd0996)) (q (w 0x27ec2e985931396 0xd945648a81156a 0x30aa013cbfb1342 0x98e0b181a106e2) (w 0xa403d803f1ae9 0x309c06780d1086a 0xfe0f28a0b006a 0x10d46ba86590955))) (q (q (w 0x344031803d0076 0xfc3fe806f019a 0x98c08081050206 0x174c2658593004e) (w 0x28744fd8a0b14da 0x32640858ab5181e 0x1d4c4db80db058e 0x6d40b58a09125e)) (q (w 0xd944a989cb0136 0x2b245408af71342 0x9e0ee81e517f6 0x35d414d819900e1) (w 0x18c01e803b086a 0x1bc06680d100c2 0x40c6da803f0ffa 0x7945058101020a)))))) (q (q (q (q (q (w 0x3b6c28587b2807f 0x28941e884cd152a 0x164c2fd8afd1642 0xfc0b1826306e2) (w 0x7740f280270a9e 0x42c6078a1d13f6 0x36c16782c71932 0x28244978753136e)) (q (w 0x272c04d81b502d6 0x2bdc4d0836512a6 0x9e5fd8ac91502 0x6d40138ca311a9) (w 0x2a0457b89cb0136 0x2fec1b28ac912a6 0x9c5568952804f 0x221c5568a38804f))) (q (q (w 0x28244db892f004e 0x26841b28ac912a6 0x2872013c8f917f6 0x1e244b7403f9d32) (w 0x17ec163837106f6 0xf644668027170a 0x1752030c989144a 0x272c25b89fb0b4a)) (q (w 0x1e4457b8ab51ac2 0xb041328957079a 0x5b41ef81bb004e 0x289446688d511f2) (w 0x16944fd40719312 0x103c2068df503bb 0x2d4c5c289a11c72 0x5b416380271416)))) (q (q (q (w 0x363c50e42638376 0x1ce44e588bf1842 0x9c1fb84050f3a 0xa6e163816d07be) (w 0xa6c4d082f7007d 0x6ec013807104c6 0x235447c88cd144a 0x1d8440c403f9312)) (q (w 0x12c035826b0ca2 0x1ae0c886e504fe 0x1c646a81dd1449 0x1b4328871d1031) (w 0x1ac13f804b092e 0x197403881910dca 0x2bd4399829d1396 0x5b439d878d079a))) (q (q (w 0x2bdc5408a2507be 0x23e40dd80831ac2 0xfc01388cd11aa 0xe9c1b4403f9312) (w 0x13ec08c84ba8097 0x35cc17b8d4880d7 0x2bba036c0271342 0x166451240718676)) (q (w 0x64661a836515fa 0x27b20eecd690acd 0x32cc4c441918322 0xa22131c37b06ca) (w 0x1e74691427f83ce 0xa6e1b28c351de6 0x42c2a5854f1bc9 0x30d41b288f9165e))))) (q (q (q (q (w 0x10dc21f84b513ba 0xb1c5df8a17144a 0x6444e584cb0536 0xa0c3b68284880b) (w 0x745ad87010e1a 0x34c0da8b2f00aa 0x28419587fd11f2 0x376416184c914b2)) (q (w 0x8741228bed057a 0x135420286010bfa 0x285c30989cb0c12 0xe5c5df868b0d1a) (w 0xa7450489b7125e 0x212442d880906ca 0x2bdc37587c51de6 0x6442658c351502))) (q (q (w 0x9c512829b058e 0x1ec42af8b3281a7 0x137c26d82071dda 0x1e7467882df05b6) (w 0x8dc01842859de6 0x1e7413142db846a 0x18401842639de6 0x25bc16d82c30142)) (q (w 0x288c142888704c6 0x28244db892f01a6 0x64461a8365004e 0x34ec512829b058e) (w 0x321c01f40618322 0xa3c52c8c77172a 0xe5c5df868b18f2 0x840138a0b0d1a)))) (q (q (q (w 0x1b426588871a76 0x359403089a10322 0x3d8c756403f8322 0x26841b281eb03d2) (w 0xfe01f8a2300c2 0x2e5455482991ae9 0x1a2c3048a25007e 0x26844e584d3143a)) (q (w 0x644265806100da 0x23e455088ae807f 0x378c12f80831f4e 0x134c50e868d007e) (w 0x2bdc01389cb0c12 0x1b42658c351502 0x1844d0802112de 0x5ec4c440278322))) (q (q (w 0x28944f685990dfe 0x23e401383651396 0x96c127860e804f 0x9e01389fa807f) (w 0x672030c05f1c35 0xe644a2834503de 0x27c0108e73046e 0x184c15c406d80b2)) (q (w 0x197426b8d5b01a7 0x1b46c182ed133e 0x1c4c3e288ff1182 0x1cfc3c68b0b15ea) (w 0x26540bd81b90e76 0x26444398027134a 0x2b2448688e5013e 0x39cc6c3810b12ea)))))))) (q (q (q (q (q (q (q (w 0x8dc15e82c70106 0x845778b1d00c2 0xa441498f4c80db 0x2c2c0068bf710ca) (w 0x6e44d1873b0736 0x26944ca817b168a 0x844cd8b25004e 0x23944c9889b06e2)) (q (w 0x1b4099812901ce 0xaf46c3808300c2 0x844ba8237163a 0x1b6577810b1ce6) (w 0x9d411b81fd0e81 0x7140db406d80da 0x14f417c84bf10e6 0x197453d87cf133e))) (q (q (w 0x1b0c31488431072 0x3a144c889a30aba 0x239444d89930c26 0x36546c4860f0c22) (w 0x36940168025025a 0x39cc085837100da 0x8dc0108ac915de 0x2d24704869280db)) (q (w 0x39e56486c31072 0x2c6c35e84b30b4d 0x22c0e28b3d0d36 0x2b2417c8873134a) (w 0x64630981130042 0x19f41e482870e11 0x2dc440e87170bee 0x267c32e8ef30ea6)))) (q (q (q (w 0x1764073838f0322 0x183c30882650c26 0xb46178991058e 0x243419580111b4a) (w 0x242c5648327191a 0x25d411b8999131e 0x264c013806d061e 0x72c58d40e78042)) (q (w 0xb0c58c8083086e 0x376c1de82bb04be 0x8dc010832301e2 0x39a078c13d00da) (w 0x8dc0788c8d1b32 0x1acc09e80211326 0x1a02073c02111ca 0x1bac40e87c501a6))) (q (q (w 0xb1c32e84d71de6 0x267c069c8731322 0x362415e83f105d6 0x376c1d28d8304e2) (w 0x8dc4cd8ac90646 0x8407389a300da 0xf2436c869281e3 0x1c5c5b186ab0cfa)) (q (w 0x1d4c5a98cef103a 0x184c2ec8b711de6 0x183c30882650cba 0xb4617899111ca) (w 0xc34163890d0022 0xe6c6c98789133e 0x323410882150656 0x39c4d180f1064e))))) (q (q (q (q (w 0x17cc4c7890b1592 0x1b41878975046e 0x264c7038021004e 0xbac069402d8042) (w 0x3e3c6c1899f163a 0x266c564832307e2 0x8449f8d6b00da 0x29ec0dd8c9e81a7)) (q (w 0x1a4c4608831033a 0x26942ec869b1d1a 0x18402c88731346 0x364c4c88d850106) (w 0xc344728b1d05f2 0xcf419f810b04ea 0xc9c64681ff042a 0x25d411b8d6b01a6))) (q (q (w 0x1aec013806d061e 0x8449f802d1136 0xcec1d18e3280b3 0x226c02c8789057a) (w 0x1b411b899b005a 0x1522016c021127e 0xc9c1928dbb01f2 0x16610a82ed1bb6)) (q (w 0xc3403186830c91 0x1644948323041a 0x844cd87eb0472 0x2c746b5806d046e) (w 0x6dc34d8e9e80b3 0x21cc0e289a3134a 0xc3404f889b1b26 0x23940858d290262)))) (q (q (q (w 0xc8c19d8c8d1c42 0xc3c11b899b1252 0x20c010802700da 0xbac051832680c3) (w 0x1642ec8061042a 0x1666b5806d163a 0x3e3c1918dfd1919 0x266c6b5805904ea)) (q (w 0x16603682370042 0xcec13887a11251 0xb402c8789057a 0x24fc11b899b00da) (w 0x5ec0dc402d8042 0x18656b83ee80b3 0x18e0c6818b12a1 0x212a036c65d1159))) (q (q (w 0xc3c73940d387be 0x3c61b8878881cf 0x62e1ec8a611965 0x636045862f193d) (w 0x212c5fa85871a71 0xf220c8c69b0632 0x1c5c0e2cd3d1d46 0x163a0f7c3190f06)) (q (w 0x2b1211cc4c10b9a 0x165c48b42638b32 0x13342e842858b2a 0x144c452429b8b2e) (w 0x34f414f83c88573 0x192c37942bb8632 0xc8e48488aa85bf 0x2292192c6f11165)))))) (q (q (q (q (q (w 0x2dbc681433d83a2 0x13c43e3854f0216 0x2bac5408a65199a 0x223c192809b09a6) (w 0x228c0bd88a5113e 0x90c40d433f911e 0x4747458bc912ae 0x2aa45918b9507a2)) (q (w 0xcfc4568b15060e 0x229419288a7113a 0xae444d8021112e 0xcf444788a302f6) (w 0x2fd4013433d8376 0x223c0bd86a107a2 0x229419288971146 0x225415c889b0042))) (q (q (w 0xcf42cc88b28573 0xae645188a50572 0x23ba19ece5d10dd 0x229219fc8fb179e) (w 0x7344fe4325864a 0x175a1b2c8fb1112 0x45471f438f8dee 0x1bc449c4397914a)) (q (w 0x1bc450d43bd9d62 0x1bc443e43f193ee 0x1bc44b944059116 0x1036564802112ca) (w 0x125e20681210691 0x2b8a25dcdcd0a91 0x1bc44c644db8136 0x1bc446544df92fe)))) (q (q (q (w 0x2ec43be451391b2 0xfac26f851302da 0x15761e8840d1592 0x354a2bfc9d90365) (w 0xad45cf8c7f058e 0x1f5457287c51016 0x169e11286e70fb2 0x5ec7bf8e9d0371)) (q (w 0x32b421a46098242 0x31fc5714445888a 0x277a317c77f1016 0x183a20dc1bb0836) (w 0x8941f88f5b171e 0x278a32cc40d043a 0xd22341c9f10de2 0x6ec37386d99662))) (q (q (w 0x2b241d5834b082a 0x10d42918bee8def 0xbf432b8be51b62 0x326c61e8445077a) (w 0x1b72291c5f11592 0x278a36ec9f110d2 0x144c36e86f11c3e 0x104c26f83d107da)) (q (w 0x11141de82fd004e 0x1a6420686c70c6a 0x8429180fd0be2 0x313456444459592) (w 0x1f145cf8ae28d8f 0x132c26d866b0e7e 0x3f41a4840d0376 0x3b541f88ac90042))))) (q (q (q (q (w 0x2b241a583bd0ce2 0xec41d583bc89b7 0x1b6420246dd9592 0x105416383070376) (w 0x3f43738413092e 0xfc411280210a46 0x111436386dd1eb6 0x1a32378cac9081a)) (q (w 0xd2c1de830309b6 0x2b2422286c70de2 0x196437b44458a46 0xc0c08a8405077a) (w 0x24f419282c7060e 0x14a43628ca50d8e 0x148c07e84450d92 0x17c4564840d0042))) (q (q (w 0xc6474689f0888b 0x207c26f8d59145a 0x160478f85130692 0x10bc214840d0a9e) (w 0x8407e8027088a 0x89436c44db9592 0x10347ad852387e2 0x10540dd8307080a)) (q (w 0x3f424b8413058e 0x2b2437386dd0042 0x8407e849709b6 0x1b741a58413060e) (w 0x1f1466f44979592 0x1a4c418882d15ca 0x1b9c5d28da70bb2 0xfc226dca770996)))) (q (q (q (w 0x9943238c551d36 0x23426f831909b6 0x8434286d515c6 0x17c434c840d053a) (w 0x9c2228655085e 0x104c1838405058e 0x2b241de86dd0696 0x14a431385228a53)) (q (w 0x6ec163840d0dce 0x104c1838405082a 0x2b241de86dd0696 0x180440386948a47) (w 0x318c2a4843709e2 0x137a294c0270dce 0xfc411285290632 0x103430986c50c4e))) (q (q (w 0x9c222842f0d32 0xc00485848a53 0x136c32382771d36 0x2b8c04684df0632) (w 0x42c29486850daa 0xc1c20284970a46 0xd2c0138413058e 0xa7401086dd077a)) (q (w 0x17c434c8ac9081a 0x125e2228655085e 0x136e21782150d61 0x136c24b86351771) (w 0x111656484450caa 0x125e22286dd0d9d 0xd2426dc09b00b1 0x1e0457b86830a47))))))) (q (q (q (q (q (q (w 0x1034112831906ba 0x3c3c1f884df15c6 0x14a601384450dba 0x1cdc202808d0b4d) (w 0x160427c8fa715c6 0xfc4206802101fa 0x10bc34180270a9e 0x1b7478784970c66)) (q (w 0xd22046cac9088a 0x23457c83250222 0x14a422286dd081a 0x3f408a8324811b) (w 0x14a40468c9b194a 0x17b4564840d0042 0x111436e86d1092e 0x3f45848324811b))) (q (q (w 0x1a0c64d8ca502e2 0x8401383190da2 0xfc41128217088a 0x144c1e884df081a) (w 0xa346d3849907da 0x195c3458db10826 0x5c6564808d05fa 0x137c013862f1a79)) (q (w 0x1b1c30983f1044a 0x103432b82fd1b62 0x5c41b88ac9011a 0x42c2918ae2880b) (w 0x101407e86830a96 0x202c57b8601086e 0x9c69e877f0f02 0x5c41b886cb09be)))) (q (q (q (w 0x36c430983f1044a 0x23417e86570d8e 0x2b2401086e7081a 0x2b9a046c3f315ce) (w 0x2b5c120417185ee 0x9041d8893c87e3 0xbdc1f9802118f2 0x906564808d162e)) (q (w 0xd6c202c37119c1 0x4440db873d0e22 0x189c53487e1064a 0xd241f981bb0482) (w 0x20c15e821d1c2a 0x23458b82f70582 0x1b72120c40d1592 0x106420b867107e2))) (q (q (w 0xbdc1f980210482 0x2b9c0468b171592 0x105c1468c768483 0x385412083f30832) (w 0x23458b8ac905ee 0x2c5c138824087e3 0xd2c1de4445811a 0x1b7420986d1187a)) (q (w 0x2c5c57382f707e6 0x2d9224bcac9011a 0x1e4457b866b1c16 0x90413283190792) (w 0x23458b8ac905ee 0xfc420681210376 0x1036222849687e3 0xa341478df91609))))) (q (q (q (q (w 0xfcc0468b171592 0xd22147c40d0482 0x313c19283bd0aba 0x904132840d0af2) (w 0x2b2414786dd0826 0xfc41a4424187e6 0xf4426f824101fa 0x8414786dd0826)) (q (w 0x2b9c01383f31592 0x2b240468b1702e2 0x5c62dc8a80811b 0x2f2457588491865) (w 0x18a2120c08d1de6 0x187c268868107fe 0xa3e0468ef3103a 0xe141c58c450d6d))) (q (q (w 0x19aa192c08d0802 0x1fc453d87cf0c72 0x5c21a4c1210ff6 0x5c604686650136) (w 0x273c4df82a312f1 0x4e21f8c171077b 0xc7e0dd831f08de 0x329a1f9cb8b1afd)) (q (w 0x1f04412440d85ea 0x2a92222c2eb05e2 0x322c3404497811a 0x202268c08d0cba) (w 0xd141a181a70946 0x7dc0f987648103 0x1a6c5d441f783ea 0xf2a26fc08d09f2)))) (q (q (q (w 0x1642289c17b07b2 0x1aa291c17908fa 0x30ec262406b82ea 0xc641b988108a53) (w 0x12dc5e0455d8492 0x156451481b7097e 0x38b225fc08d0226 0x297464f458185da)) (q (w 0x244a2d3c08d09aa 0xaa473b45b994e6 0x18be0468e790632 0x18ce31b8715161d) (w 0x101a31acdc711f5 0x2342004407811a 0x175e04685d68803 0x1b022e9c08d0ba5))) (q (q (w 0x2343614639811a 0x1a0e04686bc8cb3 0x19fa346c08d0d7d 0x23433d467f811a) (w 0x1af604686de8cf7 0x19f235fc08d0dc9 0x234370467d811a 0x175604685d48d83)) (q (w 0x1b8a2e8c08d0ba1 0x23420146c3811a 0x1a0604686808807 0x2912362c08d165d) (w 0x2345ae46c7811a 0x1b660468b328d93 0x2d2a36ec08d108d 0x2345e246df811a)))))) (q (q (q (q (q (w 0x1b8e0468ac28dc3 0x2372372c08d10c1 0x23477946e7811a 0x1bde0468a668de3) (w 0x216a38ec08d0ea5 0x2345a94733811a 0x1d060468a808e7f 0x2dc2375c08d0dd5)) (q (w 0x2345bd4753811a 0x1db604688fe8ecb 0x33e2243c08d090d 0x234536477d811a) (w 0x1e860468ba88eff 0x16ea3e0c08d15f9 0x2345e445bb811a 0x1f560468cbe8f9f))) (q (q (w 0x2f7a3f0c08d1479 0x2342e347fd811a 0x201e0468bea8b8f 0x2d9a29ac08d0a69) (w 0x234410480b811a 0x124604684909033 0x205a40dc08d1931 0x2344ab4817811a)) (q (w 0x1f4e04687d29043 0x300a412c08d17e9 0x2343144847811a 0x216e0468ce48c53) (w 0xf5a065c08d0195 0x2343c943d7811a 0x11b6046846c8f27 0x1d9a430c08d1625)))) (q (q (q (w 0x2345754767811a 0x1fde04687f690d3 0x36a439c08d1aa9 0x2343e140db811a) (w 0x1cd604687348f87 0x39e2443c08d1b45 0x2347324895811a 0x16be04685ae9143)) (q (w 0x314a457c08d1999 0x23476548bf811a 0x10e04680429183 0x34e2466c08d150d) (w 0x2342fd48d5811a 0x22e604688b88bf7 0x2ba2249c08d0925 0x23440748dd811a))) (q (q (w 0x231e04688c6901f 0x308a238c08d08e1 0x23460248ff811a 0x24360468bfe9213) (w 0x2b6a33bc08d0ced 0x234548492f811a 0x1ae604686b8926b 0x2d1a49ec08d1839)) (q (w 0x23445b493f811a 0x25160468c08916f 0x2e9a0edc08d03b5 0x23453c4953811a) (w 0x1ade04686b692af 0x6420c5c08d0315 0x23414d4191811a 0xf1c13d8c48811b))))) (q (q (q (q (w 0xdcc1aa870907aa 0xa6e38b87a506ee 0x265a1e3c57d10ad 0x15e425d457d96aa) (w 0xe9c57c8a6f0262 0x215e17b8ce08977 0x25be2a485051731 0x32824c4c3711c89)) (q (w 0x29c433f499395e6 0x68a33fc8f711de 0x10620c3c0e9030e 0x3724cdc1eb05ea) (w 0x13c421b85370a9a 0x160c2a445378216 0x26de26e8ea69343 0x261c4bf86fb12f1))) (q (q (w 0x276618c86de9397 0x25ee5d084f912f5 0x2ba4eec0970371 0x1d043f38ab51516) (w 0x27ee0e188e093db 0x2f82069c5a501a5 0x22f42a7896513f6 0x1b024fdc03312e6)) (q (w 0x16a634d89510b52 0x28266578ad90e65 0x1b62505c1570191 0x164c4b280330a9e) (w 0x256c1d98414942f 0x28760e481cf112e 0x34546f7803b1719 0x256c437819b07d6)))) (q (q (q (w 0x73c0e68a1d112e 0x25944fd8a170392 0x66e4b48a3311c2 0x9341ee83db0721) (w 0x1e5c5a0884b0d06 0xcc2a7890312ce 0x7240e7897312e2 0x66c37886d91072)) (q (w 0x2594019854f0b26 0x225a0cdc95911c2 0x70c4b24391982a 0x21ba4fdc8bd11c2) (w 0x37b43db486f9be2 0xbd44b6893b12be 0x3f440a895b060e 0x25a40b4854f149a))) (q (q (w 0x259416389730376 0x285e40a895a8f6f 0x28960818a239bde 0x324067807d0f6e) (w 0x285a3dbc9fb0376 0x27ec0dd81970822 0x25c45968962945b 0xcc5268ca501fa)) (q (w 0x25a44b28a2d02d2 0x128c26589730376 0xfac6f740c38186 0x28cc0628a171473) (w 0x27ec0dd896902d2 0x1edc06180c7144a 0x256a061c9fb0376 0x30c05d88150832))))))))) (q (q (q (q (q (q (q (q (w 0x9448240bb8376 0x224a062c05f01de 0x27ec0dd80d11472 0x1edc05984188f6f) (w 0x2414077881512b6 0x6ec0af80250176 0x66c01340258186 0x94037805f033e)) (q (w 0x30c4fd81bb02d2 0x6ec51680d0804b 0x40c51180250176 0x69a012c9fb004a) (w 0xebc6f78d1514a6 0x27ec0dd89690752 0x346c03d815902a6 0x2ce01289fb142e))) (q (q (w 0x27ec03d8d1b142d 0xa441f740bb804a 0x31c062819c8187 0xea41d78def1a2a) (w 0x285c0a489fb0376 0x3e6a05dc0250176 0xebc6f780c59a2a 0x2ec48a881512b6)) (q (w 0x27ec0dd80250166 0x2ce68a8a16804b 0x27ec40a80c512b5 0x2d601280b50076) (w 0x9401d80b313f5 0x37b432f88ae8167 0x67449d896d02d6 0x104405e82f5060e)))) (q (q (q (w 0x256c085814f028e 0x2cc0dd88e1102a 0x18e205dc02513f6 0x132c57885d114a2) (w 0x346c17d80cd0a92 0x36043cb816306e2 0x256c05a89730336 0x238450e8971102a)) (q (w 0x67405d859312ca 0x2d60dd80b313f6 0x9a062c2fb1f35 0x346c23940b5816a) (w 0x25a405a807d00f6 0x20544ad89fb0376 0x37bc20840b58176 0x27ec0dd810302aa))) (q (q (w 0x2f468d84108177 0x2ec05a81a700f6 0x94059881512b6 0xe4443789fb0376) (w 0x1e7c57a86c0804b 0x2d62cc87c08167 0x3a6a05dc8bb18c5 0x3be1078db105da)) (q (w 0x238a0cdc0891031 0x100a1c8cec31a7a 0xfbe1bd868d1492 0x17523cbcab50ba9) (w 0x3c041ab47b78fe2 0x1d54547481586b2 0xea41d7800a8eab 0x247c0e6800e90df))))) (q (q (q (q (w 0x22ee1448d7e801f 0x197c317c62f115d 0x87c16982b4920b 0x197c0d683170e12) (w 0xfa414182b29277 0x1a4a4fdc3c30666 0x99c50bc21b16d2 0x200c3cc89fb0792)) (q (w 0x5cc11282230e16 0x1b7c1ae81770356 0x1e0c5728319120a 0x1ccc415871d0e2e) (w 0x350434947998cbe 0x200c19983371a7a 0x99c134870b1276 0x45c0d48825112a))) (q (q (w 0x1e0c4158799023a 0x197c38e873315ca 0xdc465941a98632 0x149e51d8526866f) (w 0x146627a85190f41 0x10f622d843d0bf9 0x258c4b2884d12e5 0xce01280330a9e)) (q (w 0x22522fec2f914d1 0x19744c3479982fe 0x27ee1c08b408f43 0x45450489f113de) (w 0x2d041aa88d4822b 0x199427c8a090d36 0x225c45188b31162 0x18dc4634355913e)))) (q (q (q (w 0x45433289bf139a 0x231e1d68d7a822b 0x1fc465084b30ba1 0x12ce3f187df15b2) (w 0x12bc25c89931a11 0x12ce27c84b30b16 0x11d23f1c555175d 0xc640e244758e32)) (q (w 0x1664259884c838b 0x1c663cb882e8967 0x57a3bbc3d50eed 0xd1c3394037806e) (w 0xbcc1768f5b181a 0x2ad42e9839685e7 0x3a244fe43978fae 0x264e1bd84028f2f))) (q (q (w 0x100638e87a50801 0x194610d87af0ca1 0x1ebe71587f51959 0x1b0a3fac4d50bad) (w 0x2e244d246c39092 0x1b6c46a4a1d87ca 0xc6427c88250f86 0x288e32e89c48db7)) (q (w 0x1f143754a25940e 0x2c5c33289c4945b 0x1a145db8e14938b 0x17bc2f68431085a) (w 0x2e12218c9c5085b 0x84c49c8d8300e6 0x38541638219042e 0x19ba218c4311306)))))) (q (q (q (q (q (w 0x2ed22f7c37b0aae 0x26dc3e04135826a 0x166403986768cdf 0x260c6c1893913ea) (w 0x84c10b87f90cb6 0x279c2188a070432 0x2c5c03989d6936f 0x360c49c8431140e)) (q (w 0x260c10b82190426 0xdc43678f7680e7 0x17c438e878306ae 0x86410b82131b06) (w 0x17ac2f6860d043a 0x25a418c8a2312d2 0x17b42f580730fd6 0x26dc4c18431140e))) (q (q (w 0xe9c5534073804e 0x27142168a248863 0x168467486808be3 0x212c360881109c2) (w 0x2f0c4cd83d11102 0xdd406988a9119e 0x34dc34d838106fe 0x26c449085e106e2)) (q (w 0x20744b483191272 0x9c4c186f11092 0x85c2f8871d0e2e 0x84c10c80730042) (w 0x253447945e1853a 0x17847418b430766 0x17c438e878312d2 0x1cc4c18021004e)))) (q (q (q (w 0x283c7268f268d9f 0x87430687f90d9e 0x17b42f585e11a7a 0x260c378883912d2) (w 0x17c438e8783004e 0x8640398021042e 0x14dc41e45e18426 0xd741b88d371656)) (q (w 0x8f43fc82251a7a 0x17b42f585e1162e 0x25a401383191272 0x202438e87831306) (w 0x85c2f887331056 0x84c10c80730042 0x206404488f28a6f 0x2c5c11e88810ff2))) (q (q (w 0x385421682c7060e 0x17b42f58537140e 0x84c039802112d2 0x66a039c219042e) (w 0x1cc4fa419b85b2 0x84e33c891e80e7 0x85e29d8adf0cb1 0x866520817b1c25)) (q (w 0x17602e8067033d 0x19e4f1821912fd 0x331211ece370e81 0xa5c51342d983ca) (w 0x28741f28974885b 0x27ac32d89e887cb 0x39bc02c82268a6f 0x89e0e6887a80b3))))) (q (q (q (q (w 0x1fba2f0c1e7033d 0x72444c400f801e 0x22436245eb91c6 0x17b644189f7039a) (w 0x17c64b1821912b1 0x1760dd805d03ad 0x2a367c3191079 0x1fbe0398cff1e3e)) (q (w 0x26144418fbf1435 0x220647a89f713d2 0xd7418c8f9f12fd 0x17b45de8025044a) (w 0x1ccc388874115ee 0x238c1128e1c8bdb 0x1c442f688f511c2 0x3544b945ed8e66))) (q (q (w 0x944b2896312b2 0x31840c148a991c2 0x324063849f0602 0x1cc02f80772002) (w 0x183c2f68026919f 0x38e458b8c471e72 0x233c20c8f1f19b2 0x15e40f3802100be)) (q (w 0x17b2467c073149a 0xa2401f8b171ca6 0x2c01380210832 0x79c0ce83eb07da) (w 0xfe0398a4d00ee 0x2c01f83011719 0x6746e883eb07da 0x5445268077119e)))) (q (q (q (w 0x42c2a1814b02a6 0xc09b81e70276 0x106201fc0730042 0x53c0f3815384b2) (w 0x150e0108003026e 0x2f0c467c0731b19 0x4dc0a7854311e7 0x21ba0a7c0210006)) (q (w 0x79c0a78169172e 0xfc0108003026e 0x32042f6414f80e6 0x3ce401080270a87) (w 0x68c034849b086a 0xa2c8008b17014a 0x79c20882e900ea 0x3f940d1407580e6))) (q (q (w 0x150c21a407780ee 0x2b94159826500ee 0x79c08580210e3a 0x3ce46ac802700e6) (w 0x30a41778b17014a 0x104416380750016 0xfc0f3813b0216 0x53c08281030292)) (q (w 0x1cc0108003026e 0x89402c8ff680eb 0x2b9445488811032 0x843a0871d15ee) (w 0x2c5c6ac8f390216 0x111c23b40599d76 0x16627688cf00b2 0x120c03486430955))))))) (q (q (q (q (q (q (w 0x16421a84ed014a 0x79c09d828900e6 0x4dc0828147007e 0x66446780210006) (w 0x2f640a78075032e 0x53c0a48075119e 0x84001813703ce 0x21bc0a9816880b3)) (q (w 0x79c1f688cf0326 0x94362406980e6 0x206447a407591c2 0x131c4744077915e) (w 0x10dc3a088af0f8e 0x8403a80770c1e 0x2c5c79c8d591d76 0xbbc1278411058e))) (q (q (w 0xebc614841104b6 0x238a03bc16b03ce 0x9c45786df0632 0x5ac5e1810b06e2) (w 0x4dc01f805900d2 0x38e2052c0210006 0x3ce458b82c11e3e 0x29403a413b80e6)) (q (w 0x17c032810b0276 0xc010813700b2 0xba44378bc280eb 0x1d2052c0730582) (w 0x1a40528b171ab2 0xfc02c805f00ca 0x1fbc0108003026e 0xfc02c806900ee)))) (q (q (q (w 0x42c0108003026e 0x1661d78abc807f 0x2c54437406983ce 0x79c01f806911e6) (w 0x1cc0108003026e 0x1cc11d8d7c807f 0x1d6097820a80d3 0x1a3432c869b0859)) (q (w 0x128c254868a80ef 0x2960d081a5081e 0x2ce209bc42f0a11 0x12cc4af413b8caa) (w 0x944b2897312c6 0x373c58b8355022a 0x1ed41d58cca822b 0x126c4968a631b4e))) (q (q (w 0x2bb20a7c0730caa 0x4220b4c07307d6 0xfb403f84110766 0x10bc0b487b51d1e) (w 0x16e440c410980e6 0x253c00687f9000e 0xfac0c3416980e6 0xbdc1838b1702d2)) (q (w 0x12643458b59058e 0x4246d3849d0906 0x19542178021187a 0xbdc64e4109829e) (w 0x8541f5813b0346 0x12646d384a30422 0x1cc32a84290c76 0x1a1c12f84188277))))) (q (q (q (q (w 0x369c09d87b51672 0x53c084863b0932 0x42603986550852 0x2c5c2dc86650fa9) (w 0x3a4434582f7060e 0x192421b84790932 0x3944003891b0c22 0x3a3c005861d001a)) (q (w 0x2c540398655180e 0x1394040413b8212 0x854496868b0822 0x20420a414f87d6) (w 0xc1c1f58215093e 0x318c08a80fc8103 0x9dc3248605022b 0x2940d3805b19ba))) (q (q (w 0x8468783a9068a 0x1a1418383eb085e 0x85417b80270102 0x1954084813b029e) (w 0x4562178114814b 0x4543028c9d0c91 0x841d48345033a 0x126c20a83eb042a)) (q (w 0x20434280a5094e 0xfac0a782f7004e 0x20632a81090276 0x42404086271731) (w 0x1cc21a4081885e 0x4260398a4c814b 0x3208ac0730a8d 0x1cc005400d80e6)))) (q (q (q (w 0x1e03980068017 0x326a09dc0731955 0x1cc519414f80e6 0x64e0398ca482d3) (w 0x35f20cbc0731251 0x1cc734419980e6 0x9de0398e8e8423 0x36d2145c0731c2d)) (q (w 0x1cc698434580e6 0x10b60398afe86ab 0x3e3a21ac07318ed 0x1cc239444780e6) (w 0x11de0398c2488e7 0x19ca241c07310b1 0x1cc37a449980e6 0x12a603985c0893b))) (q (q (w 0x149a276c07310dd 0x1cc179452780e6 0xb1c1e886b680e7 0xbce1b88419082a) (w 0x106420a82ef1ba5 0x2aac0a2454388de 0x131a2a3c48f0286 0x3c7c45d45298a52)) (q (w 0x34022dcc1e70476 0x1a22e0c4210846 0x21a2034c27f1e3e 0xed44d5414d829a) (w 0x26ac2cd814c876b 0x70c210897702da 0x25da0a6c8c3135a 0xbdc03445ed9966)))))) (q (q (q (q (q (w 0x22742de898f00d3 0x2d243d2883916be 0x170634d85c11062 0xbdc42b8d2d0869) (w 0x32cc2ae8cb88c23 0x1c5c308898f07b2 0x1a5c4dc88310f4a 0x108c01383190b82)) (q (w 0x53414e8421135e 0x17064dd89ad12ee 0x2c545ca827f0331 0x7244c7889d05ee) (w 0x5342e081bb039e 0x2dd20a6c9a7135a 0x1d8a13fc4210846 0x10744d38665145a))) (q (q (w 0x239c0a68941083e 0x108420f8dea829b 0x187633089a68b83 0x26cc13f8b630e7e) (w 0x5364bb814d004e 0x2e7213fca2b134d 0x9fa31dc421083a 0x26ec2e087e50f8a)) (q (w 0x5344da841f083a 0x62a0a6c9ad1356 0x27840c5427f8a9e 0x108c6a5873e8b83) (w 0x26d2339c0270842 0x34bc7ad89410cbe 0x15644dc889d074e 0x14e431d810b0a9e)))) (q (q (q (w 0x108420e89a91822 0x26ca31dc14d12ba 0xf044bb461d8c3a 0x263c47381cf0fc2) (w 0x25740108673135a 0x25021e0c61d029a 0xf0416382a50586 0x20240418603043a)) (q (w 0x107439986c50eca 0x263c47381cf0846 0x26b40a6895d0042 0xa96085861d1366) (w 0x2024301821d06dd 0xa943398733061e 0x108c20e89b30c3a 0xed2152c14d12ba))) (q (q (w 0x107c4bb89a70136 0x263c47381cf0842 0x5344ae89ad0042 0xbe464f887486df) (w 0x73c69787890216 0x2574010898f11ce 0xed615289ad029a 0xed41b885ed1375)) (q (w 0x107c20e8a2b136a 0x844c788e7039e 0x25044d6814d12ba 0x29ec3e289a706de) (w 0x1a5c418882d0f4a 0x9c2108423061e 0x101c6bb81b6876b 0x1b1a1e0c7a514f6))))) (q (q (q (q (w 0x376458e82c70106 0x3654099879b04ea 0xdc41e087d90c76 0xed45778e730216) (w 0x844c788e7039e 0x5344ae8237135a 0x4ce152836f1282 0x20c4da8a8910e9)) (q (w 0x13042648a2b09aa 0x26b4516841f083a 0x25040a6895d046e 0x269c09982a506de) (w 0x5360f58ca68267 0xa9604881790369 0xdbe099810d1cc1 0x6cc362817518d1))) (q (q (w 0x3ad449e82a506de 0x265c48589991136 0x4cc38e8a7b11ca 0x282434c8c92876b) (w 0x9da1e0c8d50dbe 0x28dc20343998732 0x1a7c125441d836a 0x27fa20fc6590c72)) (q (w 0x1e4c4f144218392 0x27e2211c6d912fe 0x148410845ed889a 0xdc454142118b5a) (w 0x8ec2e182c11146 0x319c803423b84e2 0x27a411d84350826 0x39d40bd82cb0cb6)))) (q (q (q (w 0x95211dc3190afe 0x322429d4255841e 0x101c5b6889884e3 0x2acc3fd87a50092) (w 0x4cc1fe866e8093 0xb7417083e70b36 0xff621088fc87cf 0x4cc04c80930e01)) (q (w 0x24f447f870e8843 0x2e0c3d445ad8266 0x1f542c58591009a 0x13e42ad8553175e) (w 0x36dc3ed45538266 0x2ebc2b784c90b22 0x3dd449344c98266 0x23422b7c1f303f2))) (q (q (w 0x280449388f5008e 0x162e09989f71436 0x2e621c7c557071d 0x175a2e1cbbf09de) (w 0x7ac20646038ab2 0x2f2c2578d08881b 0xa9418b8284895f 0x1dfc36c8af7099e)) (q (w 0x2a5a30ec1330e82 0x3a546ed463b8266 0xd6457081b28cdf 0x22140e688f68ce7) (w 0xcb6196899e8d0b 0x199468187c71d6d 0x1ade17a899e8d3f 0x234c47b81c313f1)))))))) (q (q (q (q (q (q (w 0x1bd617a8eba8d8f 0xde408881c715a9 0x132c16380d0838f 0x1ea61e883c88f37) (w 0x50615e81410821 0x1ed63a087c70a51 0x22ba3ecc2651129 0x191647b8f390c8a)) (q (w 0x138a3edc1cf0545 0xc5c3e482a5010a 0x4cc2ca82850f5a 0x1c1e099870689c7) (w 0x1c2a000c1330001 0x4cc386470b8266 0x1eb60998c128e1b 0x1ec2213c133084d))) (q (q (w 0x4cc48b47b18266 0x1ece09987b28f93 0x1c023a8c1330ea1 0x4cc38247018266) (w 0x1f960998b6a8e0b 0x330a3f7c1331065 0x4cc622482d8266 0x215e0998cda9067)) (q (w 0x186a42cc13319dd 0x4cc740461b8266 0x21d60998eec90df 0x3bd2281c1330a05) (w 0x4cc02348818266 0x10ee099843a808f 0xc5a3fec1330ff9 0x4cc55f43178266)))) (q (q (q (w 0x17de09985f6913b 0x2582329c1330ca5 0x4cc0c048a98266 0x124609984908303) (w 0x3e12070c13301c1 0x4cc06d48bb8266 0x159e099856681b7 0x35a443c133110d)) (q (w 0x4cc3a740d78266 0x230e0998eaa8e9f 0x395a468c13319cd 0x4cc2d748e78266) (w 0x203e099880e8b5f 0x24f21b1c13306c5 0x4cc45b48f38266 0x23fe0998944916f))) (q (q (w 0xa12043c133010d 0x4cc19242858266 0x77609981dc864b 0x24ea2d4c1330b51) (w 0x4cc0d449178266 0x4ce09985468353 0x34522a3c743133d 0x6244e847438042)) (q (w 0xfe004803e923f 0x169a09cc1391075 0x72425f45a7839a 0x20ee010888c897f) (w 0xe822d7c1c30b5d 0x14c41cb43a1804a 0x223632e88fe872f 0x31241e1c3c30565))))) (q (q (q (q (w 0x25d4412895a91ff 0x484632883e9243 0x2e6c12e8162924f 0x1eda12ec51f0a4a) (w 0x398c47e451f8e72 0x14f23dbc8ef116a 0x1c043e444b5896a 0xd64364831b1253)) (q (w 0x24b60ea87408d93 0xbec49c84771ed5 0xd403e80c70602 0x7340e7888b134a) (w 0x23f40dd89ff1b82 0x24f61808cbc9277 0x24dc50881a91319 0x12b24a0c1cf0386))) (q (q (w 0x2882256c4e5060e 0x222c4d284ad1282 0x23f44ff81cd039e 0x6ac3ec82c09283) (w 0x10dc263898d0106 0x3a23ecca210cba 0x31c566803b093a 0x73c4d281bb1276)) (q (w 0x222c03e81c91166 0x370447e89ff039a 0x40407b85e09277 0x164c49d80a1159a) (w 0x15342a5854f14ca 0x250458b82f50fb2 0x1bac3e284d300fa 0x26942568a210cba)))) (q (q (q (w 0x222c0e488b3039e 0x370447e89ff039a 0x844b989cf004e 0x23f44ff81cf134a) (w 0x2942248acc895b 0x2b322f0c10501da 0x5840528023166e 0x152c2a485e11b5e)) (q (w 0x12b408481bb1b82 0x27fa256c3fd1166 0x23f4256888b039a 0x178611b8d92895b) (w 0x274a3ecc09b162d 0x27c440f816f09f2 0x123c644416f91b2 0x1974510493b88a6))) (q (q (w 0x189c03985c29283 0x2860508a888b87 0x251659f86611acd 0x25361e480530795) (w 0x2e4a4a7cf251891 0x225446e83d5009e 0xdcc1bb83190f9e 0x1aac13185ec92bb)) (q (w 0x198415284bd0e1a 0x45c0da80170632 0x24ac13d89c90366 0x264c3c7882b13d6) (w 0x1e2c3ce840306e6 0x253c5bc879115ee 0x98e73a8987104a 0x1c243b78085062d)))))) (q (q (q (q (q (w 0xa9c1bb837304c6 0x1e740da81b30806 0x253c3c8878b15ee 0x24ac502882516f2) (w 0x35a131ce75130e 0x175c22e80130b2e 0x2ad40a281430ba6 0x19cc02687810e5a)) (q (w 0x4440e4894906b2 0x4c0bc813281af 0x6cc55085d30bae 0x1cb457b8ab5028a) (w 0x1b8a009c1110392 0xc840bc85970d1e 0x1c943b88701084e 0x36428e80ff0e46))) (q (q (w 0x5140a18461002a 0x38200ac3310392 0x642cb845b0d92 0x2a842e985d702f2) (w 0x1cbc39c87fb0366 0xd6c19880150e56 0x21043c08b5f0cb2 0x72408880d70026)) (q (w 0x190468940138ad2 0xeec12f822f180e 0x22ac17b8419172a 0x563328661162e) (w 0x1c0a06bc2f90d6d 0x23f41b888fb1d72 0x4024643861107a2 0x4e40138b01163e)))) (q (q (q (w 0x72409e8eb513be 0x3a2a06cc1c911be 0x197443b40e1972a 0x3fe58081cd110a) (w 0x1a458b86651f61 0xfca07fc9df01fe 0x6ec58a8f1f00b2 0xfac7e8413393be)) (q (w 0xaac58b414387da 0x3fc68f41458792 0x19e212fca8f01ff 0x19742a382f919da) (w 0x1e143328b1704be 0x2c5c2a382f91596 0x97c3c286650cba 0x23f40e789a4854f))) (q (q (w 0xac35684988643 0x2d04281402b981a 0x1f1c3eb88db090a 0x155c59687410dca) (w 0xf3a198c43f0cc2 0x42c63a43599d0e 0x166428f8a8c8777 0x32bc2e587c287e7)) (q (w 0x2eba213c1ad0356 0x1ac37385550aa2 0x2bdc21f848709f2 0x19843a087e70fae) (w 0x10fc586874088b7 0x34bc58b445d8cc2 0x5ec37f899088c3 0x1e844bc450387b2))))) (q (q (q (w 0x26fc32e89ea8a3b 0x165e3328b168a3f 0x273a320c1110ce5 0x214232cca210cba) (w 0x19e638a81d50cc2 0x147c2cc89410e29 0x1aae7868b168d1f 0x34ba356c3810c81)) (q (w 0xc64356407180e2 0x27a433c86fe8d5b 0x2a8c4c946b78cc2 0xc5c14246c996f2) (w 0x2bdc55a82a517aa 0x1b8e2cc89371422 0x14427b85651251 0x2eec2e985d50912))) (q (q (w 0x1f9c55a81b51202 0xd5a244c59b15ee 0x104c15e8371043a 0x2de41e783d104ca) (w 0x1b9e18c87810f22 0x262c7e58d9b1131 0x12dc18b81b68e07 0x2ad443985d50f92)) (w 0x92c346472395ee 0x1e8c42084070497 0x7238e46 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413281),(9,164713282907300581937537245383196120678425),(10,5030634327141935950339618365890584),(16,1581239),(18,12214255649),(19,114),(21,5050916748231637524401333480923281),(22,127005874454574),(23,109413756493959),(24,1035928528602734689),(25,14564114486),(27,55616823422429918951276679),(28,65289410570967669760229511),(31,106113409409163),(33,12987192428367037726752),(35,309515236545769524621889232925),(36,3691774919419057713945379395207200),(37,1121496924475826326),(43,2332719768173730046861926101008415),(44,1085473624411078809),(46,8117481728719608438817),(48,9187564043224032452788),(49,114852565094406978030247963),(51,3542144198005756256278),(52,1085473624813707417),(53,856757880895007686586643243027),(54,1080947480902361112),(56,1040432131384664214),(57,9187564043225642967215),(58,7932879158553416450186),(59,113648177592672550789120056),(60,131956831281210),(64,8892303533760411074717),(67,963203790936997240536834424849),(70,12986944727089064566861),(80,1085463728604979335),(81,9866182799),(82,14228750536),(83,12987070831177098764368),(86,2332724718724998253256490438705158),(87,57491443542417847953778846112267059206),(88,9150665986050540372024),(89,1445724207648178236),(90,4612181467718820167712),(91,118207567044691),(92,105563317288993),(93,8892393611801749258441),(97,105565801316529),(98,869298093786603665),(101,9150666050926625734753),(105,37783396492997436218236957),(106,309514329630138465305336471574),(107,797233351043711040),(108,61029405171737),(109,71946696584522627977409102991677710350),(110,1753174),(112,58337164825031309064863768),(114,9187559539074112315559),(115,1040432681274695731),(116,8117414157133615882380),(117,1288115257482666006),(119,75264524664630714949877933),(120,1040432131049119801),(121,972895730300936330),(126,14362787926),(127,869273900369584161),(131,126456723005504),(132,119311441690777),(138,7933045819780329840787),(141,11437373171306787553299),(147,118477903405421912725274630),(153,8892199924577413636129),(154,118209782341767),(155,14161649810),(156,10470228001),(157,1121528813870358744),(160,6369154516018870414313640757256242),(161,7121294485150973952016),(162,94907096806618589085188135),(166,1121502421899747473),(167,136903762043084),(169,869295894494969993),(178,4381495708741934918596408827347078),(180,14832836817),(183,47152682275462605833494550),(184,355810211233259546),(192,222846737750257574251306500102),(193,8117414157133615890578),(194,7822338331537795268742),(195,8117414157133615825034),(197,7708108006276379231926934898696224),(198,55501070128021962864207786374282338321),(199,136353803870266),(200,309521584070634994201329623095),(201,136903761952921),(203,98968060395688),(204,810744701695393960),(205,4169428061659701960721),(212,1382802750975056106364868270753813430200950812),(216,614090803521092503120124436513),(217,1288047087694594070),(218,1288047087694594062),(219,1288047087694561294),(220,1288046537603203086),(223,105563586428961),(224,1441257444344545336),(226,6369444191570174390306302847287351),(227,37783174906860529969782809),(229,105555331112985),(232,85772108308513),(233,1035949424827359432),(234,15436054639),(235,12886179873),(236,105563317993505),(237,4058720593763769720849),(238,16617317561419300461217300369379508230),(246,1035924132904878113),(247,1072109273214080734491128037431),(248,80273610948643),(251,4058531420036478976014),(253,27808651527870649867649038),(254,64986515114354248252702858),(255,98416089710726),(256,37783396492986988307603485),(258,1558361475721682970),(259,14905419600110310195234),(260,92918531571846),(261,95117554827398),(262,99515601338502),(264,121510464946326),(265,864771402066083873),(267,36573843362474465589395478),(268,27506087995559712257204246),(269,23757373539),(272,819738701105192983),(275,648571678695366687),(276,10847144907794660253702),(277,10847144912192706764806),(278,113643491678320666228826199),(279,1040437628540108969),(280,869295894494912657),(281,66498004439264813470924948),(284,57495885414881359612583815446677168154),(285,2776769480360502217761234355006759334186311702),(286,495443793270063126),(287,639003),(288,309519770497357066727179378714),(293,511804786775564539324151757568452537450530),(296,1121493075581141025),(297,15435948122),(298,1035927981665935533),(302,527426234951974958342899630214),(303,79172287078433),(304,128102769434758),(305,594245979606659892016111157279),(309,1342097980676988938),(310,1819486138248028170),(311,1288115257482665998),(312,3813563557349565451057300626683036591835922438),(313,15435948090),(315,98967590625448),(319,7708108006273021775885082789634080),(322,14315123814493904920648),(324,869290946692645017),(325,1085466477988216974),(327,299615645720146196218692247585),(330,1121528813870252205),(331,117656066662489),(333,589433529093262897542433812401564720250903),(337,37782289463144991374442527),(338,10551947481160811274251),(339,8523260533454066688033),(344,11142698173774585741350),(348,64985371267567148912091160),(349,6369444173129812637842476311650351),(357,10469466139),(360,15435948128),(364,66496713050082214595928203),(365,824254950284402785),(367,8744319701371062853691),(371,30225064172451068555624458),(377,63145794204410864586819235341929381945),(388,4868293345967603203088656224075916),(389,101167352111273),(390,72542633514826559015665803),(395,14351814606019314769930),(398,13651113095329265180691),(399,6457139632101057110047),(400,105561438560289),(401,126454038650904),(402,34714767659307675242682299632097542454667131617314),(403,12081062034),(404,12215279762),(406,131954281152545),(407,9150287690829002579996),(408,2765553771718065055210284430848821331445276727),(411,11806749441829015871520),(412,127243722429311588778786836),(414,819734300642762767),(415,9150080504902828949534),(416,10403070095),(418,132505379938449),(420,874019218673991593613242662943),(426,810744151738220686),(428,17833500702891379806879758),(431,309521584107542003596212895809),(432,136349643407449),(433,284383374490720373382679409910259032200151588363771938),(434,136349106503713),(437,828762948696719399),(439,15089589791725851959306),(451,5313225303661421920334),(455,12987052816778589241376),(456,11437499287489583964198),(457,72845455256526777952116878),(459,129662902378246936759558176),(460,6826119560573819879577),(462,1117024664419237999),(463,64986515060298954740342873),(464,819734304401399862),(474,7084234331927075217472),(477,103368729011731642826022991),(478,351316508217180191),(480,5050604750767119311708061060972566),(481,747749031439177604103389011982),(483,75263048690874751508447377),(491,1059731987518848873676346228762),(498,12886179901),(499,11327897831159073359065351625132256614166605209634),(503,36574286156377732552253472),(504,292759816450072602),(505,309514329630138465305336471566),(506,8117432186925086769185),(510,8321769497),(512,495431697165647920),(513,1441187618913452064),(514,1121528813869989945),(515,1441187618644951072),(517,1080969470195408960),(518,1121502421832638609),(525,8892199941622528671777),(526,19647110820264355939172366),(527,511804786755282129721090455014657052999714),(528,14351922699557398528015),(529,4058698075762478800918),(530,11806713413031996907552),(531,6936868843906946040081185757192207),(534,596734554919356978718689050764),(536,1121523864993980569),(537,810742502202245148),(538,9187347845152077373612),(541,67797402364884203993368181265721294858),(542,108202919603130170765615177),(545,14429577351),(546,58035080966602086868066337),(547,98967926169768),(550,7584211040),(555,136352327729185),(557,19109741775214669460946880811434762246),(558,463918595677175822),(560,1040432681274490926),(562,10470162465),(563,128108541304966),(565,16711819465),(566,284755528844466903997535723542),(567,869290946961080477),(568,60478508498974),(569,66800678634040638034854036),(570,2535600816705977789725482202652727),(571,869296444452053127),(575,1486230763086635018),(576,1486237360156401674),(577,1121528813870358728),(578,1116998272918429726),(579,4243215057748501389391),(580,321026965525019457111936381779941646952060755439140870),(582,1116998272918437945),(584,7707625169460437396075983185518664),(585,113648177664727395913367582),(587,11806425149670160793647),(588,9187564043223227007144),(590,869298643206906003),(596,64987289796530653948436616),(598,968356392518778913),(599,7140264872775600949420385416896538),(601,309519770017737215563648327712),(602,103366404595865470422401039),(605,136903627563161),(607,33551270554512861903970329),(608,12322920481182758551622),(609,37783211921949166198521888),(610,12322920481182758551566),(611,12322920481182758518798),(612,142352917359801456380702724950153067411582027900683802620100493318),(616,508963937866866736),(621,86441553765684210439544854),(623,37783396492997436285608023),(625,1753258716235934903319324551262924046286673986811680972815),(627,16107872465),(629,127005942538409),(630,869296444452053131),(631,14295900304),(633,2028466291749516060052333485178886),(640,12470404365078758055954),(641,31904007474890445975585209305943769119),(643,1035946675779821768),(649,94905288935630121780789279),(652,4243246586794519224405),(653,71636972158769917806723212),(654,16107036730),(655,16107036762),(657,12765556771658379026443),(659,132506722214105),(660,454635521119782121529873874434648889769998),(661,8486331036855224877224),(662,62678672613401),(666,272376128488520100196657659935),(667,131956831281242),(668,1540279456911474758),(669,1540279456911474710),(670,1540279456911376406),(671,26297162157928486757777430),(673,7121271971001329229920),(675,1080969471202172961),(681,258938448252475029042836417497289408705436579908435974),(686,52174531559270023069093006316749070382),(691,15052993577442018426905),(695,13208904645169312817187),(701,75263491412736369298186390),(702,1080969470128021536),(703,3914940843157395123115444261830678),(704,132502896615590),(705,116010759012502),(706,1035946121862725766),(709,1035913683047768114),(710,1558296054712647706),(711,1558296054712582170),(712,1558295504352788506),(715,11677851727),(719,100949475365906288218857486),(723,3579082724898160951313),(724,517249969361716922252418954640481151582236),(726,1226677114984687991950060286137770593847869465),(727,272377035367352236510793687069),(728,1117024657037000736),(729,203417369329699),(730,4612208496463812714556),(731,100949106403997718168330257),(732,869290945887281182),(733,29319845686869884500394006),(734,96718677800160054364004384),(735,64986551913254707258335368),(736,517287690242628605853346771535619414253600),(737,9187564043225642950800),(738,26296202859679909463449614),(739,4169319962623187566609),(744,1585320401323098192),(745,1585320401323098144),(746,1585320401323032608),(747,1585320401054597152),(749,23757471843),(750,4462635250374772020399927075176592),(751,1884387),(752,9187564043223428407471),(757,83569393745953),(758,16107036768),(759,36574175444400187866800160),(760,55009150391789777202700310),(763,14351832620417824284678),(764,9150670557827942711496),(765,495431697165647904),(766,9187564043224904753297),(769,12986944724889504055321),(771,132502896615563),(772,284755831075917288663582760974),(776,1121528813870129327),(781,299613227610234533879222730786),(782,149740858762779298612940959993307836178455),(785,13282160193960348811304),(786,297137346941367964621597106216),(788,544996035031400504),(789,1085494517749383337),(790,1121523314298642585),(791,284759456672640390046939299862),(792,833266547921461338),(793,74957865365070394144784416),(794,1116976276981882910),(795,16643956814),(796,1693419988130136120),(797,2028456387322359838346022978994186),(798,37783211944481459865616416),(799,864770300674834464),(800,16926990841650492131721241),(802,1080925486374404118),(808,4132561620952060362796),(809,4575283473772280610860),(812,16107143279),(820,309521584070648515997811310680),(821,10551929453568162258958),(822,309519166071363266107903713312),(823,101167352037523),(824,1121528811319795872),(825,16926990841650492131721238),(826,1121528812863619241),(827,309519166034469777960820236320),(828,126451287072861),(829,13577312605488510992464),(830,13577312605488510992432),(831,111230030490280091386773534),(832,13577312605488242360368),(833,1693419988130267224),(834,1080943082923106337),(838,1693419988130267192),(839,131948845211741),(847,7083910055710064762911),(848,869298093920813089),(852,136901546647641),(853,15436464239),(854,299616248301339463385859964953),(855,16645005529),(856,16443408564),(858,127008761110697),(859,69517330241918137778036762),(860,2535600815195004987153731815964704),(861,100617059246215),(862,1711436585663037532),(863,1711436585126035516),(864,1711436585663037500),(865,1855551773738762300),(866,495413553277353998),(867,131951865233441),(868,299616248522722925113529073690),(871,111830250545370408382062647),(873,1121523865061097589),(876,495449291499438112),(877,309519770497352560928461611034),(878,3579064710499651502097),(879,495426749027729430),(880,29319698112917294823981078),(881,71282305685716634040921000708099268631),(882,4058680060816763838495),(883,1059735010793124028277760385050),(884,57123921881760154756759566),(885,3473518),(886,4612231017211601191004),(887,111225787599531549473382477),(888,3383406),(889,4612181473766201106491),(890,1080970025320702033),(891,544999333968937016),(892,132505983983792),(893,508960090113040416),(894,96722588789153246367678496),(895,274852008567090856346597449754),(896,1751918947952836614),(897,614064202946775497104503005216),(898,1769933346462318598),(899,1787947744971800582),(900,14315123789751604543522),(901,1823976541990764550),(902,1841990940500246534),(903,15089887040847405711394),(904,3449143),(905,3481969),(906,6510321742),(907,3547451),(908,1670888794243072032),(909,14362001441),(910,3539054),(912,5050916748228279694518374927654944),(913,224199722001018458378126859432216613472289336756942320265583427885219685473705994),(915,65288783476248604570755222),(920,136354877866095),(921,3440750),(922,495431696897146912),(923,12618036865563303231567),(924,3383583),(927,3407982),(928,3506286),(929,869298643206905910),(933,8707709976289622728844),(934,33853944681719847509622818),(935,10048938882393103665361803280689847344364590809094),(936,1769969634775760968),(937,495428397959561242),(938,12147884065),(939,10884029392041627942946),(944,3350827),(945,12322780866295170981919),(946,495413553277386774),(947,463901001343385614),(948,2957667),(949,111834013960417611940257874),(950,940939013525403965817992208413),(951,2271877479334687806636249575604240),(953,26296202859679909463449626),(954,136904768725208),(955,33798608172834084725638244826812549374981865537570),(956,3383607),(958,11806208973589042167833),(959,495449291230937120),(961,3547447),(962,12885540897),(964,1040432681274704047),(965,3383611),(966,3416379),(969,4058693556219932827670),(971,16643981405),(972,34760676007476810249224203),(973,5903611202507966652465),(978,3547457),(979,1080990367291924544),(980,1414234190802993194),(981,3219787),(982,61147003124512628422653524311662002248),(983,1121528813870399702),(984,1824012830304206920),(985,1837523629186318408),(986,18278913408334342805398905806559264782),(987,702622020378296350),(988,3318091),(990,80273610948709),(992,495449291499372576),(993,4243246583495850123290),(994,3481935),(995,3514703),(996,1747451636638908488),(997,53199119357155448965939336),(999,495428948319420442),(1000,11584848044704661848090),(1001,284755528881373903497283764246),(1002,4058693567217867997198),(1003,3514711),(1004,95662813470735),(1005,37782510941170765541007391),(1007,3383643),(1008,495431697165582368),(1009,136129065503743931046839593349617379590150),(1010,8296332505088187711695009974771730),(1011,3514715),(1012,859166961513258265664530341919),(1013,1044962122311065775),(1015,36272091640008665385730100),(1017,13909362977973501091862),(1018,12986944725439192760337),(1019,5313157721625102376982),(1020,1035926881885814886),(1022,20771418746801553740151044205434912799),(1023,55616380669045303061651592),(1024,1080917242319331386),(1027,495422350444281894),(1028,3449191),(1029,206716307021912),(1030,96218610008097),(1031,1010265462141132823407404638240),(1032,6368924221690545833409223779008552),(1034,767611684168065468537604784168),(1035,4058720595412903002138),(1036,463901001410535438),(1037,355810211233259542),(1039,1278045),(1040,495428948319354906),(1041,1116976274834137118),(1042,4243246565901516333082),(1043,65289669010057027776749704),(1044,455612715245090992391564951686),(1045,3449203),(1046,465561775549399985527666119131376627499039),(1049,309519165997517732022256468002),(1050,67133518578307852587661242631723483170),(1051,11806479192865622130736),(1053,7748456752161313529945),(1054,13651153631026661179442),(1055,10551929453568162258970),(1058,25570050158),(1059,12987624804171660402720),(1061,4612231017211601059900),(1062,4612181467718820233248),(1063,8892371075658583056529),(1066,9187559539074112323751),(1067,309521584144435491191459741730),(1068,15089702383366206349318),(1069,14020088505352482938909),(1070,1035933474257379361),(1071,3763581666092763922438),(1072,4685689757393953241241532473016346),(1073,614076596982460081380659560600),(1074,12765561280206010277919),(1076,495446542653210650),(1077,2332704912893443004169322554933270),(1078,1288055334098952214),(1079,511805451490984386646572047264783700131874),(1081,12986944727088460570656),(1082,14942425704640249831496),(1084,75264229494199290384801945),(1088,15053106169082507141192),(1091,589387338420409371715776586611874708209678),(1094,170161290386944797283461793993909961416738),(1097,56825306493165181198278796),(1098,4243246565351491977242),(1102,247605841542286926641138581510),(1104,463919145969901590),(1108,30225322453892447301099559),(1111,495413003185995790),(1115,3568255355512842314900971159197495528282857478),(1116,596749969571990183645884940344),(1117,14942272559708702466054),(1119,495444343361421334),(1120,309518258860462696725544697887),(1121,18278913378617131848092088029927440415),(1123,9187311809207695777850),(1126,455617246871821255079104864282),(1127,869298643206905995),(1128,297135835857889432578000748568),(1130,522480786076221490),(1134,4058693556219932827662),(1135,11677851678),(1139,15052993577442018517068),(1145,1010192321206695420558835974169),(1151,53175245391463393584904712003510296590),(1154,284760363367005101018820329494),(1156,4169428067158132719648),(1158,508942495779250208),(1159,309521584070553912365539541018),(1161,80273610948686),(1162,7969808679346279465096),(1163,3367566349224437967156998745190006599064936458),(1165,80273610948698),(1167,2080612379),(1168,58035154474319465245278234),(1169,126455515504777),(1170,36574286084320138514333728),(1171,26297162157928485549760538),(1174,28724478076),(1175,37783211921946417352228890),(1176,118761685377159),(1178,299615645720186729164557377568),(1180,98967590600828),(1181,2028471242300673572443619741220870),(1182,869287647553724561),(1183,508963937866612783),(1185,10469236763),(1186,126454307086363),(1187,12618009843415447429145),(1189,131953610055734),(1190,1414163272303001611),(1191,284745856294081232413839851546),(1192,14020088512500852293692),(1193,7895701907890579439638),(1194,79173159346191),(1195,4464607515128875319328),(1198,1282442589774151851097647264926017408500752410),(1207,9187523502582592094355),(1213,299616249482075199291347124249),(1220,1085473624812920889),(1225,11806461178467179749408),(1232,972895729294295190),(1246,27808651527885493341773846),(1253,131947301388320),(1258,24832032869),(1259,4612194960923368480800),(1260,4243246565351559192598),(1261,100059182260251),(1262,10551893411576601034759),(1263,10201727009),(1270,164715775473486298211332861347963936653318),(1277,37783396492997435614224409),(1281,477899263172476094639711199263),(1284,4243246582945892982806),(1285,537328847096122236276697055372),(1289,1121523313090437255),(1291,8195009662498524279108251458830375),(1300,5821326408256448910562221745233942),(1303,12885639201),(1304,9187564022331163779168),(1306,131956831797359),(1309,1810633),(1311,9187564030578843320350),(1312,10551947470165694996502),(1313,97019654687312215718232095),(1315,3449209),(1317,52782665293851),(1319,528168414049450039926121873413647613870114),(1322,36574286124865180886564896),(1323,13208364209366475677737),(1325,126450682552347),(1327,2129900615736198756450881027457048),(1330,508960090381549647),(1332,1121528813870227632),(1333,10551749296938616569873),(1338,131947905630289),(1341,3547423),(1342,11142297321521979711530),(1343,118210990121095),(1350,10551947470165694996494),(1351,12886081569),(1353,11437526296992653131814),(1354,123617277192009961460531234),(1356,14020088512500382261301),(1357,118211527385238),(1358,65289927079803932852248712),(1359,131947905556510),(1363,1121523864993988761),(1367,1085495066498539680),(1368,86441553765684210439553055),(1369,12987070831177367224352),(1370,3514721),(1371,29319845722916825407553568),(1372,309514329630138468605683433504),(1373,869298093920854161),(1376,309520072249192106574746091552),(1379,2580767),(1381,1040428282691068039),(1383,4381532833944430458716821853388814),(1384,12885377057),(1385,3481903),(1386,309519768837001462063827255318),(1387,1121528813870096557),(1388,3449175),(1390,869291496716894365),(1394,3547439),(1399,1040432131183337622),(1402,3416445),(1403,3514655),(1404,1121530462063755417),(1405,1116998272918749241),(1408,16107036702),(1409,131954281144384),(1410,1085473625686343855),(1411,34758831188952601950732314),(1413,3416411),(1415,36574286124867380446691360),(1416,118761685573767),(1418,1085473624679514269),(1419,1425454),(1422,1040432130981970062),(1423,15435948062),(1427,105560565874735),(1428,105564794118208),(1434,972895731307700371),(1435,118211795427475),(1436,9150670557827942449320),(1437,104576326557677776622018591),(1440,4612231017211601027128),(1444,3383667),(1446,1035927975893524519),(1447,5050916748228279694518374927663136),(1448,103916265373852),(1450,1080916691489513504),(1451,827043686681441294707860275270),(1453,29922832695026112912244742),(1455,13872496542762679066649),(1456,136347294523422),(1457,3416435),(1465,864791192133902366),(1467,7969930299079226622057),(1468,11585073225236054728730),(1470,4612181450124486393898),(1471,869293696008462448),(1472,106113609998393),(1473,12322920488329584156742),(1474,4612181450124486377504),(1475,101167351906355),(1480,86441553801713007995387935),(1481,30225064158939170161885194),(1482,106115020226720),(1484,136904768684244),(1485,7859263322892843270280),(1487,12322888959833724805134),(1489,100617461899411),(1493,544999334170386520),(1494,4612181467718820184138),(1495,2028466290842674116885172300431366),(1497,309512515282083774287235506198),(1498,100617059221639),(1503,1121528813870252208),(1505,869298094524833945),(1507,4464607497534541529120),(1509,12765709902292852490266),(1510,23576857725373137717116934),(1512,13577312604388730871887),(1513,1085494518957400233),(1514,12987052816778052313120),(1515,4464607515129210863648),(1516,869295894494970001),(1517,55315034689386229911437448),(1518,233104854622318),(1521,100616656593031),(1523,55616491349509745386070151),(1524,1085495068377850032),(1526,3288653839),(1527,1035946675981140168),(1528,508942496047685664),(1529,118761685926023),(1532,1950088878576943126),(1534,111225344855148633803726895),(1536,972895730301067417),(1541,1044962122311319761),(1542,1121530463808970968),(1547,309521584070576447957808676896),(1548,11437373169657520209951),(1549,100949475365906288218857546),(1551,1121528814205984976),(1552,10551893412126692425745),(1556,869298093518168209),(1558,132505111232621),(1560,136903359135890),(1564,96768768565387),(1569,32946106614362808659296262),(1573,104580053358461655569883162),(1575,136905372475561),(1576,3039579),(1580,27112816739),(1581,70427898814747242860322966),(1585,118761685942470),(1587,136904701386921),(1589,19647258394216945615552526),(1591,103916131229846),(1593,1040450275608019079),(1594,103367400792108542871592982),(1597,126449676247070),(1598,1121523315305160857),(1600,127008090284233),(1601,118761684885527),(1602,1666466566462398514),(1603,1085473625417687185),(1604,2028471242300489109506482273075206),(1606,100616455241874),(1607,1121523315238314134),(1608,869298093920878737),(1610,777516413887801487880154890284),(1611,12618090908207934595091),(1615,10551893412126692392977),(1616,12618090910408166268998),(1620,4462667441652123926058495919726737),(1622,136905372664009),(1623,12618090910408166268950),(1624,1121523865061171353),(1625,11806479192865622130720),(1627,9187518998982964994201),(1628,11806479192865622065184),(1629,1121528813870317779),(1630,869291496448458905),(1635,12322934001327489499150),(1636,309521584070535900715876286496),(1640,14020088509750865256508),(1641,16443449524),(1642,75264192533143952200892568),(1643,136904768463029),(1647,55501394686194538251345196844847587342),(1653,96218878623889),(1654,96768768483467),(1656,11806479223652350337056),(1657,114859759342597481028821024),(1658,117269494144196338226946082),(1661,122105197422654854925770786),(1662,126456051916854),(1663,106114483200145),(1665,12322785372643577421855),(1667,274852008530183857402108174353),(1670,23576857725373137717157894),(1672,1121528813870227601),(1675,1049465169229701254),(1676,1080963972637270070),(1678,98967590600794),(1680,968375087236817043),(1683,124523528879916753845878816),(1685,1035946125889290374),(1686,1121528813869990061),(1687,1040432681274695830),(1689,8486326528305781686406),(1690,111829918476942290041921591),(1694,11437499272096421175334),(1698,66496823744058005826723980),(1699,12987016787981905428497),(1703,1035927976296177703),(1707,8117288054694178029595),(1708,9664061455),(1711,12617969311018801094687),(1713,83569394008097),(1718,12987016787981905813536),(1719,105557411618831),(1725,98967590600762),(1727,98967590600734),(1730,1040455773099180166),(1736,1116976276981891161),(1742,2028466291749516073564784185065478),(1743,127006881923171),(1744,788210208870621214),(1751,65289410557456870878118033),(1752,1121528814205984944),(1753,4464607515129210921040),(1756,1117024664621359272),(1758,6510321694),(1759,7449468958),(1760,10469998625),(1761,136349643120727),(1767,136353804386393),(1769,7121294487350735511648),(1771,1049465171511795922),(1774,869298643206905886),(1776,1121502422503882782),(1777,128104850071694),(1779,896308694488260742),(1780,96218878451854),(1785,65288783476248604570755208),(1789,128106460790951),(1792,702640713217220636),(1794,53331750010897),(1797,96768767614991),(1798,27381350499),(1799,26297162157915291007500302),(1800,12765664862997775466522),(1804,1414190210337841178),(1806,11437499272096353927190),(1809,74962256293718160435437736),(1818,12618117929806504124441),(1822,1116991675178483832),(1824,10551893420373029634070),(1825,792729752825946256),(1828,968375087236792473),(1832,124806650757288),(1833,16108011631),(1845,27918860398),(1849,1040432681274720431),(1850,131948911779867),(1853,517286689366230118061172669833153459150879),(1854,136904768422068),(1855,284752808613717738307371589654),(1857,11437499272096421175318),(1861,810742502202212376),(1865,1035927975088218151),(1874,30831298194872739230449698),(1876,118761685925911),(1879,5608355194441929539616),(1880,98967590600800),(1882,12886147105),(1883,28724166766),(1884,761886),(1885,16107307089),(1886,7084342435913606955041),(1887,684599925757173783),(1892,6442835983),(1896,2535585955985303143781221217329166),(1898,1121523315305357481),(1899,7449870383),(1921,123617129618052973334986786),(1926,15435948079),(1927,1121530463808970936),(1928,11437526291494759424041),(1933,27381252195),(1935,106115020071065),(1937,792729751214448679),(1939,13872496542763753201720),(1948,16107036719),(1951,824254950418817166),(1953,828762946549137542),(1957,121510062260368),(1965,1121528813870317752),(1966,963870381855465495),(1970,1269895),(1972,66498483964537087903039633),(1976,824242854582894622),(1977,113643491624268673533354039),(1983,111829881506892948957519927),(1987,471003302292031396619141248257605373231130),(1992,702614872076328991),(1997,869298093987930257),(2001,157238484533262),(2003,1085473625417654417),(2004,3892699151),(2008,79171347398689),(2013,7121271967153038532638),(2017,1116976276981882958),(2019,8321753115),(2020,136347495161883),(2031,7449559087),(2035,963853891463290969),(2037,1121502421430018193),(2048,869295894763380881),(2051,869298643206905946),(2054,284753715345052498618726211606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387203 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a402884ff1799 0x24444e787151796 0x1c32392c7410fce 0x1b143b2809702ea) (w 0x240c4b388f306de 0xdbe3a08af7054a 0x1334262848b0f81 0x18aa395c7410f8e)) (q (w 0x25c0574305860a 0x5ec4ba40af836a 0x138c057462b932a 0xa12271c765036a) (w 0x131400d84550e02 0xa940ba85890982 0x49e38281268983 0x1b62262c5990dd9))) (q (q (w 0x1f22396c7c90abe 0xa9418b861d0abe 0x138a397c74115ee 0x2bdc26684cf09a6) (w 0x1dba271c7410fce 0x2a4c1e983d5048a 0x2a3a3b8c993178e 0x2452175c2eb05d2)) (q (w 0x9da3d0c12f006a 0xb040cf803b0206 0x27c0dd8c391d7a 0x9de0eb8a8f00de) (w 0x238a420c319121d 0x72447d48519f22 0x5403648779162 0x3645a083fc802b)))) (q (q (q (w 0x14b401080250702 0x1b60e488770c6a 0xd721fec7110e65 0x4fe18c8d3d027e) (w 0x3fac7dd452d8f06 0x20945c086de90ef 0x378443b48858632 0x277c0e8887799fe)) (q (w 0x1b60dd81c900da 0x2b941ed8269122d 0x241438e8825112a 0x941fb865f0352) (w 0xfac20d48b18042 0x106e6278e8b0756 0x6a445883dd1049 0x8401283f70cbe))) (q (q (w 0xbd412880e09163 0x22c2070c9df0376 0x38458b889902f6 0x229c67f841b115a) (w 0x223c4ef88a31122 0x1b40e880270312 0x227c00a82b881c3 0x277c07080210376)) (q (w 0x33b200ac5eb00da 0x17a4384406d85ea 0x99c13486930e02 0x2d6c070c1f50632) (w 0x99c134889c83a3 0x1c7438b83cb1042 0xae6100832e84a3 0x86c22f87690c45))))) (q (q (q (q (w 0x1a3431c844d0bea 0x1de45b188390d26 0x276418c8e830ef6 0xe044ff80270d36) (w 0x22941218feb13fa 0x218c64343cb92fe 0x276220dc0211462 0x150a2fac9f9089a)) (q (w 0x106c01385f506e2 0xbd4088897f0796 0x6ec4ef813911de 0x544528021004a) (w 0x10448008dd28797 0x353c5fc871c8837 0x17d60dd84188a87 0x18e676b89d9004d))) (q (q (w 0x4442fa837112fe 0x2294010802511de 0x1da61e58b17002a 0x18e64bf8639162d) (w 0x1ff42fb82670e11 0xfdc0d483191162 0x1ff632f8021004a 0x1ff438e82230a59)) (q (w 0x84012837d004e 0x23bc4f9891d114a 0xf2c58b89f90cbe 0x18e400a897f0656) (w 0xbec4778eb10222 0x6243b483070602 0x544528021004a 0x564ef81390796)))) (q (q (q (w 0xc0646c832f11a5 0x19144828fa9115d 0xfc104432b9e72 0xc5c4574209825e) (w 0x6ec49e801486fb 0x1f454d81848797 0x31c06784ed08ee 0x4140aa81490f96)) (q (w 0x24e20a4c4110306 0x10440d183a900f6 0xfac1f6893882ab 0x17c09584ac830b) (w 0x3a40a4452d8682 0xea449c852d00f6 0xf2c0c2841102aa 0x5220aac1bb002a))) (q (q (w 0x68c0c380e900be 0xea468e80e980f6 0x3a20a4d0070822 0x106c1d48eb107da) (w 0x540aa81490b32 0x3a62c983cb0376 0x520a4c2810e99 0x210401341559f36)) (q (w 0x5ec20c83b31c7a 0x377480381851af6 0x5541e883eb07da 0x8401281bb01d2) (w 0x2f9a074c3cb002a 0x1abc1a74155825e 0x15e40ce80f5030b 0x4ac2df8163017a)))))) (q (q (q (q (q (w 0xca40c240bd8206 0x83401f81630af2 0xea40818155017a 0x22c401340bd8042) (w 0x7c468e817b02ab 0x1c00681858f7a 0x35ec5bf8d7f0016 0x6ec00a8189017a)) (q (w 0xbd458b82fb0796 0x1c0c240bd81d2 0x233c24e8d7b16fe 0x2c5c05e83eb1bba) (w 0xf2c07482f505f6 0x70c75840bd8312 0x314074c4331afe 0x31605e80151852))) (q (q (w 0x1c5c69e81c50289 0xc644a888530f06 0x21442d2802701a6 0xecc20488fb1b82) (w 0x54010802506e2 0x22d447780c507a2 0xbec20c4145817a 0x35fa0c2c1450376)) (q (w 0x6ec0a2818517b2 0x6ec49e80e8828b 0x82a074c0bd002a 0x2c5c0368acb166e) (w 0x5b4412866505a2 0xbec465897f1382 0xaf46fd80f280db 0x843328b170c0e)))) (q (q (q (w 0x3cc4a1882481e7 0x1b40e18851118a 0x1a2c34383450ae6 0x940a283d1002a) (w 0xa6414682fb0042 0x1b606280e9017a 0x540e1814d0601 0x3a417d8145017a)) (q (w 0x113441240e980da 0x232c4fc897f02da 0x84012806d01d2 0x51406283d1017a) (w 0xea47d3406d804e 0x17d2062c01500da 0x3a600a806d0752 0x370457c832f004d))) (q (q (w 0x5403683a90696 0x2f40e180c50d8e 0x5403683a9082a 0x209401340f38376) (w 0x25fc0b68dc107be 0x8401280f31196 0x2f406286c70cbe 0x3ce07482f5162e)) (q (w 0x197c47d80d3004d 0x1a6437886c2828b 0xf7c2d2814515f2 0x23bc32f80150752) (w 0x3cc45a88e31b82 0x1b407482f5162e 0x1b605e80c50d8e 0x2f67888ea50d25))))) (q (q (q (q (w 0x88c38485f706f9 0xad41348267043e 0x31638e8ae50566 0x1b42328f1f0029) (w 0x11dc01b800681d3 0x20344144037825e 0xfc00740f38376 0x1b423280150256)) (q (w 0xebc5018ddc828b 0x520a6c46507da 0x3ce0a2806d01e6 0xebc0af82590821) (w 0x12a46f38114830b 0x3dc0c2800d00fe 0x16c7b28145001e 0x540dd81a1034e))) (q (q (w 0x16e074806d08ca 0x54a03fc25f1dad 0x119402d849d075e 0x7160dd801500da) (w 0x3c46784ed02a5 0x16c1f68037038a 0x54074806d08ca 0x5340af41c58376)) (q (w 0xfb401b8145038a 0x119400a81bb00b6 0xe202dc0e900da 0x27fa01cc577025e) (w 0x9c75d89510ba2 0x1bc43f888490b26 0x2c5c5f4836500fe 0x11cc1e8854f0af2)))) (q (q (q (w 0x61412c816301e6 0x98451d8041075e 0x16c03680150376 0x1d2c0cc40f3828a) (w 0x29944ff418581d2 0x1bdc5a080b10c6e 0x9c0c28b1700fe 0xebc1b885930d12)) (q (w 0xd9425281690a9e 0x58408484a70766 0x3cc0af814d00b6 0x1b407481bb028a) (w 0x1a2c6dc40b1802a 0x57c1d983af0162 0x58408484a502d2 0x540a281bb01e6))) (q (q (w 0x4cc75840b180b6 0x2c5a099c46505fa 0x27e4175897f02aa 0x24744f988ef1d62) (w 0x129c0ce816b0312 0x119402d81610212 0xebc0588133029a 0x6ec0a280f302be)) (q (w 0x53603680e9002a 0x9c5a08a65139d 0x4cc0a680ff0d0a 0xecc2a783650162) (w 0x57c0b08371075e 0x540dd814501e6 0x16c2c980e900da 0xa4c7b2819c8163))))))) (q (q (q (q (q (q (w 0x6ec074803707da 0x54058806d08ca 0x31cc79389f681e7 0x2d04378854f1072) (w 0x27e4013844d0d36 0x3c9c0e68882829b 0x153c41c8c730926 0x1a141c38a650de2)) (q (w 0x164c75d814d01fe 0x12b4013869b06e2 0xd94097800300b6 0xfb407984110766) (w 0x119407480b1006e 0x53603680150376 0x1a6c0a68f4b1171 0xdc41d98365004e))) (q (q (w 0xfb425680f30822 0xc09780370072 0x6ec02d85930162 0x3a40368465002a) (w 0xe61818132806f 0x3e003800b001d 0x4040dd8039197a 0x1b42328015006e)) (q (w 0xe40dd8add01d2 0xe6036846501d2 0x27fc44581cd11f9 0xecc1048c5a80b7) (w 0x982058c5791962 0x3ce0b3854b0046 0x3c079803f00e9 0x15e41d98cb10162)))) (q (q (q (w 0xdc08080e90376 0x1d60368465002a 0x2c600a812f0289 0x152c23481530081) (w 0x540dd80b102ce 0x8c2a5404180da 0x540dd81670082 0xf6c19c40238162)) (q (w 0xdd418880418d4e 0x25fc32f80c50e66 0x24744f988ef13f2 0xfb45e140f38112) (w 0xdc08080e9001e 0x3a6036801508ca 0x3ce47780f310f9 0x31445483750081))) (q (q (w 0xad4399886710e2 0x1c7457282b303ea 0x1a4c2ec860c8083 0x174445488f90dae) (w 0x138447188f50cfe 0xacc15a8041039a 0x3cc3428d591032 0x20e4572882b1016)) (q (w 0x1c7439987f1103a 0x96c127807f0de2 0x10642a78365058e 0x1d40118021004a) (w 0x2c5c036803701f6 0x6ec00a80e90512 0x41428440238072 0x119408080398a92))))) (q (q (q (q (w 0xdc011815900da 0x1b402d80b1002a 0x1634628883c802b 0x439481248047) (w 0x33c25180c6806f 0x1c22488268083 0x16e03e807b014a 0x6ec01a89310191)) (q (w 0x5475a8015151e 0x1d600a8eb480db 0x59c0b0810500b5 0x4bc54780350f42) (w 0x540dd806d00ea 0x27da02dc01503ae 0x110c064406d90ba 0x42403e81bb006a))) (q (q (w 0x16c00a8a8f03ae 0x2a3a02dc0151d6a 0xd475a407f802a 0x111a03fc01500fe) (w 0x2c616182c504ae 0x29fc5f981370149 0x4bc0b08105000a 0x75c75a807f0376)) (q (w 0x6c46b740c7802a 0x1c1788b171032 0xbc0af80250206 0x2a3c0eb8eb50376) (w 0x1a017c06d058e 0xa44017834304ae 0x6ec014844b0082 0x15e4097807f0996)))) (q (q (q (w 0x31c2b983450212 0x5402d8a8f1d6a 0x3ad4097854c800f 0x15cc2844029802a) (w 0x31c0038029000a 0x128c0c380151d6a 0x75c06381690212 0x6ec001805b1d6a)) (q (w 0x10dc5bb4003802a 0x20c16384c70d02 0x27fa003c0c901a2 0x40c06140298642) (w 0xbe03782d90346 0x2b94263879b0569 0x19943a0871d0f8e 0x16e16588248083))) (q (q (w 0x1fe41283fb13b1 0x127c2518d450a11 0xb6410940c7885e 0x2941088b35020a) (w 0x75c00181bb018e 0x5475a8131151e 0x212c34f8eb8819f 0x2c5c65d866508ae)) (q (w 0x1942178b1d09d2 0x3dc10985090682 0x132c1ec8027019e 0x113c21b878515a2) (w 0x150400a84630006 0xc92032c0150052 0x21241ff859d123a 0x212c2da87a5103a)))))) (q (q (q (q (q (w 0xa3c38e86f11682 0xf6434d832d0cba 0xd1422b80270052 0x15242a785730af2) (w 0x2a3c75a813100ca 0x543c28a2f15a2 0x33e0c8802680cb 0xd1422b832d0cba)) (q (w 0x2a3c75a85730af2 0x3a600a80290f0a 0x21242898eb912a1 0x1a544188b490e2e) (w 0x9c27883190d36 0x144a079c3d90a92 0xa9c3bd88ef0f1a 0xf6418c81911d06))) (q (q (w 0x42c095802706f6 0x28bc5688eb501e6 0x3ce00a8029004a 0x29427486570055) (w 0x30c6d840fb8942 0x41427383470306 0x2e6455387750d9a 0x540eb8eb50376)) (q (w 0x13441ff89d8824b 0x184c313832d0cba 0x42c0958027024a 0x115c07d87850996) (w 0xa41ec80e901e6 0x2b445178065004a 0x2a3c2318003089e 0x3ee00a8eb503ae)))) (q (q (q (w 0x31e06380f70a11 0x152465d84e9085e 0x6ec079845701f6 0xc22781d71d6a) (w 0xa41ec80e908c6 0x2b445178065004a 0x19741964065802a 0x115a079c01501d3)) (q (w 0x5475a8579019e 0x31c2a640cf87b2 0x4242b981d70376 0x3af2063c0151d6a) (w 0xf441a08401058e 0x940c1819f06f6 0x544098812b0296 0x1940eb81bb018e))) (q (q (w 0x128c0b4857908ae 0x3a400a8eb50212 0x15cc3c28a8f068a 0x2c1a063c0151d6a) (w 0x60c10e8afb07a2 0x9c29082bf1976 0x5ec1a282f9004a 0x23bc4fc8b1d085a)) (q (w 0x9d404f854b0a8a 0x19940368b17054e 0x3ad40dd865d0cc2 0x1943c28a2f15a2) (w 0xc109806f018e 0x3a600a8a8f03ae 0x42c2908d5700fd 0x9c0dd854b0a8a))))) (q (q (q (q (w 0x31c63140fb820a 0x1bc07480fb00ca 0x2a3c0eb80030426 0x31c600802515a2) (w 0x3a600a8eb500ca 0x31c074812b0a95 0x19600a8eb500ca 0x127c0cf80f70a91)) (q (w 0x2a746d780bf014a 0x2fe080812b0376 0x9c490869f0059 0x132c0018437089e) (w 0x194472862b0f0a 0x5a40d383d10aee 0x4040dd81090946 0x153400a81d71d6a))) (q (q (w 0x5a4251819f01ee 0x4ac08080bf0212 0x19740eb8eb50376 0x1945478345133e) (w 0xa205fc0150f0a 0x28bc53280c78b32 0x267c00a854f132e 0x2a3c3c28065068a)) (q (w 0x91c1ae40e9802a 0x1c7419987831726 0xcac44a89d904fa 0x4c401289210632) (w 0x266428485490216 0x267c32e88e50c56 0x3ad401380fb802a 0xd14032878515a2)))) (q (q (q (w 0x2fc1098045151e 0x2fe07480150006 0x6ec00481d30305 0x452074c01503ae) (w 0xf4407482130a0a 0x113c0838c011242 0x10ac472862b0006 0x3ad40828573085e)) (q (w 0x2eba074c01503ae 0x42c27f856513ba 0x21942c785d108ae 0x28bc2c9813b0422) (w 0x42655a8af7002a 0x152415381311241 0x2b4475a886509e2 0x45600a899711ca))) (q (q (w 0x6ec0c183d1018e 0x23943158997145e 0x1d02063c01503ae 0x2b440638109054e) (w 0x18ac4cc890b132e 0x1cfa063c01511ca 0x2cdc0638b0b054e 0x10bc4cb878501d2)) (q (w 0x3ad408285730a16 0x13a4013801503ae 0x19405f842b085e 0x392457d40658996) (w 0xf644cb40bf86e2 0x31e34d84c50d82 0x2ee2fc842b0175 0x1bc05f85cf000d)))))))) (q (q (q (q (q (q (q (w 0x12a46f98213064e 0xc0dd8429007a 0x5454781d700ca 0x1b3c012400786e2) (w 0x113c5f78c0109e2 0xcb45d58f27000e 0x1d403280030176 0x1d043e38839103a)) (q (w 0x192c34d8e6b16c6 0x19843788849018e 0x28bc22b878500da 0xcb2003c01515a2) (w 0x153c2bb8bab0bf2 0x1a6c063864b000e 0x2b4403a80650052 0x1bc44248457145e))) (q (q (w 0x543c2806d0cc2 0xf638787b2800f 0x3440648341005d 0x1e003802680eb) (w 0xdc46188dd7154d 0x42c098802513b2 0x2ee2bc80030b0a 0x2cdc6958daf0a0d)) (q (w 0x198405d812b0202 0x2a3c0eb80030f0a 0x5475a857900da 0x29407b8f688177) (w 0x4ac0808b370a92 0x5405d8ad0817f 0xd040664007800e 0x1bc0c182d90186)))) (q (q (q (w 0x1e00380268177 0x25ba03ac06f00e9 0x2bbc1dc86490c0a 0x30c14680cd0152) (w 0x3e40ce8343001a 0x152c0b1803b01ee 0xc0dd8a9d0a92 0x4ac004800700ca)) (q (w 0xcb2074c0150202 0x32432e80a905f2 0xdc40ae86f701a2 0x115c2a787850376) (w 0x33c532899681a3 0x33e2a780150cba 0x33c19682f90df1 0x1e142c98d2f004a))) (q (q (w 0x297a067c0150052 0x242c6b78683018a 0xf6c1ec883911ca 0x1bc416385e7050e) (w 0x3345a086ed1096 0x33c58b80a90cca 0x15e422b869b01a2 0x1e1401380e90a9e)) (q (w 0xa403e84a50936 0x6ec0528ad1145e 0x4f40328003002a 0x1c59b812b0012) (w 0x15dc6d740c58b26 0x3a632a80f281a3 0x39ac57a80c70051 0x543c2864b01d2))))) (q (q (q (q (w 0x1f9c11c8ec881f3 0x19943a087d50f8e 0x184c34d86828213 0x291c17c86890052) (w 0x2de4412878f01e6 0x42458b8aef004a 0x9c07c84ab08f2 0x115c2a68785086e)) (q (w 0x3d41e88ad1145e 0x153c2bc816b01ee 0x1f405f819f034e 0x6ec06880a5018a) (w 0x2cdc0958065002a 0x545478101000e 0x92062c01503ae 0x27e443c865d104a))) (q (q (w 0x2c72068c4830eea 0x99458b8025013e 0x243c49786650632 0x34422b869b1096) (w 0x28bc54781cf02f6 0x1e1400180c50426 0xa456883d90b26 0x5400380271902)) (q (w 0xb5c1708b9281a3 0x13445be82810d46 0x9418c86f30b6a 0x164c3ba861310f2) (w 0x151c54f88f107b2 0xa9c42584570906 0x2b441ec80d111de 0x84c0228785145e)))) (q (q (q (w 0xa42c98003018a 0x5400380271902 0x13c475481b881a3 0x1d04434809715ee) (w 0x265c472845713da 0x3ce00a89991216 0x11e432586050c91 0x13c42c7867b0a8a)) (q (w 0x21a413287e7103a 0x9444a87410de2 0x102c3ba861310f2 0xa9c07984830a8e) (w 0x34447289970c56 0x3142c980271902 0x543c28a2f15a2 0x41407d40d1800e))) (q (q (w 0x1f9c08a83d1034e 0x28bc56881bb0e82 0x84c03780450f0a 0x2a3c0eb8003018a) (w 0x54472862b01a2 0x111458b40f3800e 0xd0408181a9019a 0x3cc1fa81a70b32)) (q (w 0x2664315892107a2 0x6ec47289971216 0x6245178ad100ca 0xc062821300de) (w 0x19740688a8f03ae 0x3ce01280150f0a 0xf440858039034d 0xe60dd882500fe)))))) (q (q (q (q (q (w 0x142403a81470a91 0xe40b582d9020a 0x6ec65b802501e6 0x84c0378ad100ca) (w 0x2a3c0eb8003018a 0x1e14196865d01a2 0xda03ac007002a 0x5ec0be81f3003a)) (q (w 0xdec01c8a931d06 0x14c401280f30632 0x1bc0228ad1027a 0x75c00180c50426) (w 0x1c743c180d1151e 0x543c2865d145e 0x60c1a180ba806f 0x1524284810502c6))) (q (q (w 0x75c03281bb0262 0xc0628213151e 0x115a01cc0d1002a 0x541968075006e) (w 0xd0428d40378072 0x11617f83930d16 0x33441282f90b2d 0x60c0b5834107a2)) (q (w 0xc140054075833e 0xdc02280750206 0x1e1456880650376 0xc062821300de) (w 0x34400a8a8f03ae 0x2e01c8025000e 0x9a01bc2f9162d 0xd04505400b8016)))) (q (q (q (w 0x75c0dd83f5034e 0x133c2484039951e 0x23944cb869f09a6 0x179c1ec8af509ee) (w 0x1bb44258e6b10d2 0x10dc0b58b170cca 0x5742a6819d019e 0x2a3c0dd815102ae)) (q (w 0xa434d87850b26 0x542bc845703ae 0x27b400e8040808b 0x265c485862b1c82) (w 0x2bdc1ec843711ca 0x1d04425854d0bce 0x674332814b0dda 0x20c04f8341162e))) (q (q (w 0x9c28480450192 0xe42c980290f0a 0x15cc00380650376 0x15e422b8a2f15a2) (w 0xc062821300de 0x540058a8f03ae 0x164c4a880288073 0x1040178ca88083)) (q (w 0x75c0dd8e6b15ea 0x9c017c665151e 0x27c1a08785162e 0x15cc2bb80a500ca) (w 0x314109857908ae 0x540058a8f0006 0x31a020c03907a2 0x5432580e9108a))))) (q (q (q (q (w 0x1bc02e84aa808b 0x2c5a02eca8f03ae 0x1740ca80cf005e 0x5740148027008a) (w 0x3243c2815102ae 0x1bc01c83d10082 0x28bc10980a508ae 0x15e40eb8a8f15a2)) (q (w 0x31400585730aee 0x19400180150376 0xe00a8eb5000e 0x1fba003c6650f09) (w 0x1ae467984cf0a2e 0x2d44268cd10482 0x2bd440b83d90b32 0x2e378879d0e7e))) (q (q (w 0x197c16b80db0e39 0x173414186be802b 0x1ec433d867d040e 0xbe35286ef10ae) (w 0x13746d986d70cf5 0xdfc1ba8683005e 0x18a457a881d1072 0xbe2ab873f0de2)) (q (w 0xf2201cc3af0461 0x1c24527826706a6 0xdcc1fd88870842 0x10657283ff06ee) (w 0x21a2022c3b31eb5 0x1cba02ec7651906 0x1bc43f8879310e6 0x1d62068b1680cb)))) (q (q (q (w 0x175c229801b1911 0x1340908e7f1abe 0x2ad43eb87730b8a 0x2ee18c8c190f02) (w 0x239c29e84530bad 0xd72062c5a31102 0x1ce43bc866b0032 0x25c42c40c98242)) (q (w 0x3461338652819f 0x3032074c1750ec9 0x2c5a079cf5b068e 0x12e449340f785da) (w 0x273427c817b0432 0x1f0c4ca40f993de 0x1ec440140fb8c56 0x4561ec8cc88213))) (q (q (w 0x17942f889070025 0x25ec10b858902f6 0x4e27c87d308da 0xe5c301848f0175) (w 0x25f47418781156a 0x4c48c89e512c6 0x1b143eb84b48027 0x10f205dc77f0e82)) (q (w 0x4966ce870d1c1a 0xd240db84b70bad 0x22345a0412f9452 0x13424782708267) (w 0x1b643eb84530036 0x1d0445f87650d8a 0x24644f2895313c6 0x244449d41379412))))))) (q (q (q (q (q (q (w 0x2ec36c877f1386 0x1d94362804d0036 0x4f63a087d70a76 0x27944f1870d0189) (w 0x108c7e385871232 0x14ec071804d156a 0x1f5c29e801b0eca 0x14f200dc6c50e82)) (q (w 0x22843eb89c1027a 0x2ec4fb404d8e82 0x26f2026c04d138e 0xef205dc4f90b32) (w 0x31658b8b290cca 0x23d4474848711d9 0x35c5df40e391d6 0x22844e040d7933e))) (q (q (w 0x13463d88be827b 0x841748254809b 0x6d402a845c828b 0x133c39b80ad0122) (w 0x29ec56c87c51706 0x1bac36c877f023e 0x1984450871d0e66 0x21344594147887e)) (q (w 0x5363088b168297 0x546114870b0eb5 0x6d20a9ca4b13c5 0x2bdc40b8e111a1a) (w 0x15720aac7410fce 0x5dc457415787f2 0x8a43ac87050122 0xc64741835d06fe)))) (q (q (q (w 0x1a5a0aec71d0f06 0xeb4393415f9e36 0x58e35a8e2282c3 0x20b20b3c1211c39) (w 0x306c6b684d30916 0x63c259898c830b 0x61e06e897d12f2 0x257a0c8c1212019)) (q (w 0x259c0908903028e 0x1bec50a41958242 0x15bc0a3419f938e 0x67a0a3c7331012) (w 0x32ca026c04d032a 0x1bc43ce8b8502ae 0x26320cac73f0f1a 0x67e4f889731722))) (q (q (w 0xada0d1c9d70329 0x262a0d4c1f503e6 0x3a07cc12101f2 0x2c4697400d801a) (w 0x2c630a802e801f 0x1e220e2c66112d5 0x1d5c40a41d3874e 0x176c386880483e3)) (q (w 0x8dc038800e8413 0x22f42d78962801f 0x82e4b3890312b2 0x8363e084b10b1d) (w 0x3a105c20b12c9 0x1d940da810b0106 0x2682108c74115ee 0x2134757854f0262))))) (q (q (q (q (w 0x262c0c38fc70b32 0x8440a9823702f6 0x32cc16380f0842f 0x85c4be89f1170a) (w 0xa7438e87a5005a 0x25645ea872e81e3 0x2ad443989811316 0xf8c12542178e82)) (q (w 0x1a6c678873517aa 0x241c246898b1326 0x18ac0bd89db1f8e 0x1e943a08ab502a6) (w 0x86637888390e3a 0x1e5c2cc86e312e5 0x2bdc0da8765041a 0x16f44ff42298e82))) (q (q (w 0x265c4bf89fd12ca 0x199c2f982190452 0x1c743d28e6b1616 0x153c0c6421981e2) (w 0x107c7ae84d5031b 0x264c14189d90ee2 0x230c1bd8bd50632 0x25f44ca89ef12c6)) (q (w 0x86448c89e513c6 0x2bdc33385f301e2 0x1e943a08ab50f8e 0x1bc441c871d0f06) (w 0x386432840f1853a 0x11ec01480c709be 0x115c27c817b0b22 0xc38d8a2f15a2)))) (q (q (q (w 0x1e3433385f301e2 0x3c67358af51616 0x1ae454a855f0f65 0xb3c7d18599109a) (w 0x262c4398bd501b6 0x2a340a9862b1302 0x1d0455a8af702e2 0x3c458b809b0352)) (q (w 0xa206dc71d15ca 0x1c34402821b09be 0x1ac26d8523023e 0x1c6c568845709f2) (w 0x2c2c2f980db0006 0x1d043eb8af71cd6 0x3c458b809b0352 0x8aa06dc71d15ca))) (q (q (w 0x188c34e83d307de 0x204c3d98cf50eb2 0x7438687010e0a 0x7c3b1401d859e) (w 0x20d43dc870b0902 0xb2400e82b7078a 0x23fc0bb8173059e 0x2f54395817110da)) (q (w 0x28bc4be899513de 0x6a406d89e513c6 0x2b940788b170136 0x2bdc3e38ab50f4a) (w 0x39ac3a0871d16c6 0x7601386670be6 0x218200fc21712fd 0x250c07580db8216)))))) (q (q (q (q (q (w 0xcec5e9819681e3 0x1e2415e81fd0c8e 0x8dc2c082f919da 0x3c0518c8c842f) (w 0x21c42d3810b0433 0x26342cc8217046e 0x20ea0c3c97f030e 0x1e5c37f42178b06)) (q (w 0xe7c14b422b93fa 0x27fc44588471a0e 0x39a118c17b0456 0x1e345d9851306e2) (w 0xa5a073ca410e76 0xf54187841f03fa 0x9942018407079e 0x33b43c482bd06e2))) (q (q (w 0x24dc1188bd505f2 0x1e743f880e713fe 0x1cf439c878d148e 0x199c2f98a410e76) (w 0x5ec1158237005a 0x7f63328b17030e 0x90c20e80ab0edd 0xdc405189371422)) (q (w 0xf541e981970106 0x3c6978c8d07b2 0x42c4308aef00e2 0xb4333858103fa) (w 0x2c5c0c3817b046e 0x157c391400f8cca 0xf841f181790aca 0x166426186ff161e)))) (q (q (q (w 0x2564246898d0d36 0x260448389751316 0x28e33385f312fe 0x101c69e824503e1) (w 0xf4c37187a30f02 0xdec364867307aa 0x24dc50889730632 0x5ec33286ff0b32)) (q (w 0x61e1ec86c882f3 0x5ec0bc89ff12ca 0x7c62cc86fe82f3 0x8ac0bc8997134a) (w 0x17cc00780a302f6 0x33ac1cc400f803a 0x8dc4278789057a 0x12e470740a385f2))) (q (q (w 0x4843f48591097a 0x13e40bd80a3004a 0x2a3c75a8ad108ae 0x2c5c00780030e36) (w 0x39a007c01d0cca 0x36e0bd83d901b6 0x25ca007c00f004d 0x3322073c96503e2)) (q (w 0x27bc4518d91071a 0x31ac04182c483fb 0x7fc163810b04ea 0x39cc3c48d2f0cde) (w 0x8ae11b86310d76 0x2bd42d4818901e1 0x1e7c2b585630e72 0xe3465989250f3a))))) (q (q (q (q (w 0xf6411588a303fa 0x8dc2c089f10d36 0x3c64f7897d13ca 0x247c42c88810b51) (w 0x1b2422f851515ea 0x2494261879f023a 0x16f456a83d907de 0x258c1bd89f10d36)) (q (w 0x25f44f2891901e2 0x2654517802713de 0x743328b17001e 0x8441f88b16801f) (w 0x760078991047e 0x27344af85bd139d 0x1e94078c99112f2 0x76007801d0e3a))) (q (q (w 0x257a0fec5570321 0x3141ec80db0d92 0x25e411f89cd139e 0x36c58b422b9322) (w 0x8ac00e42318546 0x2ad42e9401d801e 0x26fc00e80268473 0x3e0078785001e)) (q (w 0x1f1c58b84c10421 0x1d0449a87c115ee 0x261c32e84d30df6 0x241c4bc898b12fe) (w 0x24d200ec97d1302 0x84458b42439e72 0x8dc10b424582e2 0x364458b80dd0262)))) (q (q (q (w 0x134c37d824312ae 0x26fc4f789eb13c6 0x197410842178a3e 0x8460bd80db1442) (w 0x2c5a125c17b07e1 0x273a108c24b0422 0x272411587150cee 0x27fa108c00f0422)) (q (w 0x7410b82110462 0xc4c1f3401d801e 0x7c2fd86df016a 0x157c32e84d3178e) (w 0x2564246897f130e 0x241c4e589791316 0xc5c38442119302 0xf541e9804f05c2))) (q (q (w 0x1d4c46188dd0f26 0x287c18c865d0f9e 0x5ec506893312e2 0x1942b2861c842f) (w 0x1424292818280cb 0x7942a48c81017e 0x1d043f38228817f 0x3c2f9821702f2)) (q (w 0x61c4e7417982f6 0x5ec0bc89cd12be 0x5e6007801d0422 0x2f1c04882e10e9d) (w 0x19741ea811d11ba 0x27e418c86c90ce6 0x2bec48e89f313fa 0x5ec0bc89c112ca))))))))) (q (q (q (q (q (q (q (q (w 0x5e600e800f0422 0x164c08583d1017d 0x17ec0e080dd10f6 0x1f042a78d910dbe) (w 0xdec2f787a505ca 0x2f1c26986fb0632 0x27ac4f189630e3a 0x147c4df897d13de)) (q (w 0x76007801d02f2 0x2fe00e800f0659 0x390415a810b06d5 0xc3c7398b171d92) (w 0xdc41fd83ff0f9e 0x1c7453d8ae5039e 0x42c31d823c82f3 0x58c2ec876b0a32))) (q (q (w 0x57a0b1c0030e36 0xacc08f83bf0e1a 0x3b2416b8e41092e 0x17cc0bc8163162e) (w 0x73c4f9891d0e36 0x1c7453d8ae50f4a 0x1fa0afc0030cba 0x11ec0af80250242)) (q (w 0x2d8c03585910a46 0x1f0c53d87d70fce 0x13e438e87411cd6 0x2b4451781530cba) (w 0x73c38d800f0f0a 0x7605f801d0006 0x9144ad8065132d 0x242c4c8865d0f26)))) (q (q (q (w 0x25d431589951332 0x109c2ca852880cb 0x1974001871b09a6 0x135c28c852880ff) (w 0x1d2440181e30436 0x136c08f80010e16 0x1fc27c85230136 0x1f9c38e8a7b00d6)) (q (w 0x1f1c3eb80030e36 0x572000c65d0e82 0xb4012812113ba 0x1f9c0358e350002) (w 0x1d0407d8a7b0fae 0x17cc4c8865d0e3a 0x25d431589991216 0x2654001871b09f2))) (q (q (w 0x267c03281d70312 0x9c007801d1346 0x17942f3867c8003 0x7611b8218801f) (w 0x19626685a30ba9 0xe0c3878567101d 0x1c2c3af407f80ca 0x1f1c0c640bf84d6)) (q (w 0x1c743a0877f14f6 0x37c34e831c82bf 0x17dc38087b30eca 0xf545b187090e1e) (w 0x136426e8095011e 0x2fc473583850716 0x3ce44868243002a 0x58e269893481bf))))) (q (q (q (q (w 0xb8404880970e9d 0x197446186c505ba 0x6361ec895082f3 0x1a4c28c831510dd) (w 0x20ac37888390d36 0x134c5eb41c18e66 0x25e44c5897f130e 0x57e26a815e83c7)) (q (w 0x27220f2c38b0edd 0x37e4e1891101be 0x8462f285e717a1 0x2f543d9855f101d) (w 0x19bc7a1421780ca 0x4740db4219846e 0x1b140678764836f 0x47408b870c819f))) (q (q (w 0x26c00a422b819e 0x283449989cd143e 0x6a42fb8cf4802b 0x273a121c1b511fe) (w 0x58c73a424b93ae 0x5c406f4163847e 0x4d401840df82c6 0x17dc4f2870882c7)) (q (w 0x122c686424f82f6 0x5c3e18b3b0232 0x95e09a80ca84ab 0x17dc12cc0910369) (w 0x24241e98709062e 0x55c16e82e1023a 0x95c4b888c302f2 0x540c28b1701ba)))) (q (q (q (w 0x28644998a0d139a 0x1bc43f88a1f1316 0x1d043eb87c715ee 0x1eb200ac71d0e2e) (w 0x1bec40e855f0aca 0x134c4c086f103c6 0x1eb20abc98712f2 0x1bec6b68bd50abe)) (q (w 0x12420f1c21109a6 0x2d44268bd50abe 0x25f44bc869b0b32 0x1fc44c0898b131a) (w 0x2a12dc6f11092 0x27bc51389cd02f6 0xbe416d82c284c3 0x2c0418955162e))) (q (q (w 0x2bdc0bd88dd1562 0xe2c0a442718e82 0x33c436088591042 0x19410b83d91966) (w 0x24644f289f10d36 0x1fc43ce866704e2 0x273a0a4c6f11092 0x440a48715031a)) (q (w 0x199c12d82610062 0x7920a4c6f11092 0x32cc5c28cf11c32 0x27045588c21018e) (w 0x24744f989fd13fe 0x1e744f1815312fe 0x1d0457b86f11092 0x8a2063c71d0e2e)))))) (q (q (q (q (q (w 0x6363a087e702f6 0x6344f885bd12c5 0x96c0a4826101e2 0x1bc43ce8667018e) (w 0x71407840c78002 0x155c3d280dd02c6 0x130c60b885306f6 0x1a6c7868b1712a2)) (q (w 0x9cc0ea83d90e62 0x406382d10cf2 0x157c2b28490818f 0x21242cc80b5109a) (w 0x39ec28940f18de2 0x1e7c3c587df15ea 0x2e4a0a4c3d90f3a 0x13c13d8cf10716))) (q (q (w 0x24bc0a484c312ce 0x16647688ac1030e 0xa8c1ec869b02f6 0x15941b1868c82c7) (w 0x207441c88490abe 0x185434d86f11756 0x261c4c6898500f2 0x61e4c089071316)) (q (w 0x1fc440e81e3139d 0x289c510865b0de2 0x166400a41c59436 0x5650f839d0cee) (w 0x18f44f48bab13d5 0x2c5c51a80de83c7 0x258a06fc00104ae 0x27944f585370346)))) (q (q (q (w 0x37406f816303cb 0x1a6c1ec81e30aae 0x61c0e28001002a 0x37200ac0c70002) (w 0x21bc452830f1c92 0xdc41c2838d1022 0x20e438b82e10a2a 0x2e1442585fb12ca)) (q (w 0xd7c1f786f10e3a 0x2eac30a865b07b2 0x27e44ff8b550d36 0x24744f989fd13ee) (w 0x4063801512fe 0x1c2c04281b4802b 0x21c087810d116e 0x21610387090ede))) (q (q (w 0x100a043c04f05cd 0x212059c64b0166 0x2692042c2490706 0x10dc60040c7802a) (w 0x3c0c123895b0c02 0x21d4440889b040e 0x155c2b2856901ba 0x186c34686830a9e)) (q (w 0x2a642d185a107ba 0x266448586ed0d82 0x212441c869b12ea 0x37e39988090de2) (w 0x1a6c4cc80f11329 0x199c00a89a3018e 0x2642078c015132e 0x4458b85f702e2))))) (q (q (q (q (w 0x3c0c4ad803104ae 0x37432787c90f66 0x37c377855f0aca 0x25d44cc890b045a) (w 0x20e47938615103a 0x26744cf8bab0de2 0x268c063869b0002 0x540788997002a)) (q (w 0x4740278c42818f 0x6d41e78bcb0d7a 0x1c5c3f388490366 0x20c44178b4914f6) (w 0x116424840df8b32 0x31a078c5d50ba6 0x560008015020e 0x31e26984c11ad9))) (q (q (w 0x1d3a086cfa90369 0x230c04882e105ba 0x58e1b888cc821f 0x9a0c3cfa9162d) (w 0x58c2fd4015802a 0x1720d9c3d902c7 0x1762cc884d0a9e 0x1fc42c680b71565)) (q (w 0x166439d87391616 0x1d043f3820c816f 0x16644c8810711ba 0x31d408f8552838b) (w 0x2bdc243843f00d6 0x1d043f387d70f8e 0x4036878500d7 0x73c4f9891d08ae)))) (q (q (q (w 0xb4400a80030e36 0x540e78001145e 0x22842ad84f283c7 0x11740d680970122) (w 0x836001871b0b22 0xa3a0f1c1e3004d 0x8a6001871b0ab6 0x6b408f8125173d)) (q (w 0x1f1c2b788a108fa 0x13ec39988090e82 0x1cdc10680030e36 0x1c6c2ab806b011a) (w 0x1f5c37887f10006 0x18ac3c287410fce 0x26744cc890b132a 0x78c4d189970002))) (q (q (w 0x40f18107002a 0x222c7e386dc802b 0x25fa035c9ff139e 0xb1c3bf806b170a) (w 0x2945cc8a690a9e 0x189c265846b09de 0x334c1a685dc811b 0x1b5478785270326)) (q (w 0x1f841b883d107ca 0x307c16386550e6a 0x189c0468295177e 0x53c079408d802a) (w 0x307c18286550932 0x2e1444c40f3852a 0x1b547e381130326 0x2c5c1b883f110da))))))) (q (q (q (q (q (q (w 0xbe432a80dd0e6a 0x2efc60f80f3058e 0x3ce3a08af70c4e 0x5ac11980c10349) (w 0x14bc3b280eb00c2 0x3d6c606810b068e 0x2bdc2b88cbb0a92 0x11ac24183450e82)) (q (w 0xf644f84061802a 0x17ec34884f912fa 0x3d6c60683710d32 0x3afa089c7331056) (w 0x153c0c9801b0efe 0x37460585d90226 0x3cc26584e500c2 0x9c00a8627011a))) (q (q (w 0x24ac50284e28037 0x18653a8e751392 0x23646e8017021d 0x278c4fc896502f2) (w 0x25fc48e89f31382 0x1fb439585aa81e7 0x5e41158515035e 0x24644f2877f0f82)) (q (w 0x247c4ed817702f6 0x844378881c8227 0x36c3ec8ed0824b 0x134c510898707b2) (w 0xf640a486fc835b 0x27244bc89cf0e2a 0x6b653a81ad03c7 0x36c37e8a43162d)))) (q (q (q (w 0x278c4ff89f907b2 0x101a06dc97f1382 0x78c4df420d85c2 0x2d41ec897c83c7) (w 0x1e747e38e750dfa 0x6b40f186f1048a 0xc6428940db81b6 0x134c38b8979139e)) (q (w 0x346453a80610e3a 0x25b41ec882480c3 0x6b673a8a21130e 0x25f40f1c0b51319) (w 0x3f1c04687648423 0x2364f8893712e6 0x1fc42a487df0409 0x3742ea810b0066))) (q (q (w 0x23042cc80d5104a 0xdcc12740d582f6 0x17ec17082dd023a 0x258c41288c302f2) (w 0x2341ec80d51232 0x352046c211024a 0x2344df89cf07b2 0x3cc03081ad0422)) (q (w 0x25e200dc01b01b6 0x11545ab40619002 0x3563d58751011b 0x83200dc01b004d) (w 0x25c0db40db86ee 0x2fbc2788bac81e7 0x31d436280dd0962 0x153c3a087d7016a))))) (q (q (q (q (w 0x445d74125909a 0x2b3c283844f0a16 0x116a0bccbef0a96 0x6bc0bc80dd023e) (w 0x32b40ba81250216 0x1f9c267854f015e 0x1d0405a884d15ee 0x26144c689790b32)) (q (w 0x3482057c981120e 0x3cfc14585850736 0x2c5c22d8bb501ba 0x42c0418955012e) (w 0x24dc3c988dd02e2 0x5ec4e78a1b1422 0x16641204097815e 0x2bc0bd809707b2))) (q (q (w 0x25e00d8027002a 0xa7404284bb1145 0x279448c897d0cce 0x246c6908198810b) (w 0x21409a8ced04f2 0x2161b882c70616 0x15e400884670a95 0x1fc45181270862)) (q (w 0xb240bb81730216 0x21458b81711036 0xd44298815f10f6 0x1fc44df89e51232) (w 0x2e14124874115ee 0x1bc43ce897d1966 0x153c2e4818a8023 0x4406e8147105a)))) (q (q (q (w 0x1e744f2891912fa 0x1d043eb87c71092 0x27a437887f100ca 0x6c00a89f1137e) (w 0x78a008c027012e 0x1144227408580c2 0x5c0ee854b11a2 0xa942a785950216)) (q (w 0x1f043c988dd102e 0x24b42698af70efe 0x4d45108a11126e 0x25e0bd85310d66) (w 0x25a092c17b02e1 0x5ec0928b170016 0x1744e74097810a 0x2140bd8097024b))) (q (q (w 0x25e00880150036 0x18ec38688e71941 0x14400b811904aa 0x1e4c46e88170b2a) (w 0x2140bd85351676 0x16cc3a087e70fae 0x275427c87331056 0x25c06e87331056)) (q (w 0x1f9406740518022 0x1fc2b6843b08aa 0xb743ee817702e6 0x19406a816305c2) (w 0x27c41ec8b851966 0x14544f289190d66 0x1d043e3877f0f82 0x1bc43f8879d030a)))))) (q (q (q (q (q (w 0x24643a087d70f8e 0x27a453a89bf13d6 0x5400d805112fa 0xd52008c0270022) (w 0x27fa028cde91e7e 0x440a9897f0366 0x196057897c8023 0x1f441ab82c71e45)) (q (w 0x2c5c18c895d1186 0x25cc4e78a11126e 0x5ec041805d07e2 0x1c5c399871111ba) (w 0xdcc121407f8e3a 0x6540798cb30136 0x27944df896313e2 0x1d0457b86f10f3a))) (q (q (w 0x372042c71d15ca 0x1c94005819f00fe 0x23740bd8017102e 0x2bdc03280850f26) (w 0x184108400b8e82 0x43c08981b480cb 0x26fc4b189eb01e6 0x79448c89e514ea)) (q (w 0x257a042c74115ee 0x154408c85b30fc6 0x13e40908e11009a 0x1fc00b80dd13aa) (w 0x2143c988dd02f6 0x1f9c415800b00ca 0x6c00a87410e66 0x27fa005c0270022)))) (q (q (q (w 0x24418b829b1966 0x1c743c988dd0f3a 0x278c0a989650de2 0x25fc48e89f31382) (w 0x4ea005c0110016 0x1012008c4830aea 0x32b2026ccb3058e 0xe94185407f8aea)) (q (w 0x1360268b84810b 0xdc434c80b31b61 0x3d6c606807307b2 0x2be204bc03312e6) (w 0x7cc0a840af8d32 0x3fac80340b3848e 0x2904075887b1576 0x21b40558b17019f))) (q (q (w 0x3563a08af70fee 0x15e4110814b1149 0x216412c410f8a9e 0x27944f882170456) (w 0x1fc40c689ef1232 0x44e3a08af70de2 0x172093c40d112d 0x88445288b302f6)) (q (w 0x1a5434c86d10766 0x84087854909e2 0x43e08587331056 0x354090811101ba) (w 0x226206ac0270632 0x1c3443888f3081a 0x206c0748c9f162e 0x2bdc15289071302))))) (q (q (q (q (w 0x3b461841358e82 0x3b542a48c7302ca 0x22642a78c8f0766 0x484088861d01ba) (w 0x25e407981350216 0x2604483897f12fa 0x3563a08af701aa 0x5cc48c801902b9)) (q (w 0x21b41ae8fc9047e 0x2bdc36287650f26 0xc6439987110e82 0x2bdc558826a81db) (w 0x1d74412827d0e82 0x47446e804f0e0e 0x5ec44a81f5022e 0xfa41018834826b))) (q (q (w 0x270c4e085af00ba 0x1c2c3ca8135139a 0x7d413e804f062e 0x5ec46e8895104a) (w 0x1ccc41585f307ee 0x4d608e81170632 0x4d44f18113137d 0x3b4090811d01ba)) (q (w 0x35401385f30042 0x1c04142872c81db 0x3cc152801f01d2 0x25f44bc8bd510e6) (w 0x2604483898b12fe 0x1fc457b80d501da 0x7e01086f10e82 0x35619e8abb162d)))) (q (q (q (w 0x257c4b1818d12c9 0x352074c02112b2 0x82c46e81710e86 0x25644ed895f12c6) (w 0xcc0748ed50042 0x2fa00fc021003e 0xce0fa827d009e 0x15e457c8c850a91)) (q (w 0x2cc1ae404f8766 0x2ce18c8e8302e6 0x44406e804f113d 0x25e418c810b0242) (w 0x370c03488ca809f 0x228c1c08012817f 0x250c0bd855700d2 0x8417b857f1f92))) (q (q (w 0x1fcc5af40138242 0x228c4f8869b0702 0x1e0c05e40d593de 0x37c1ba87fb07ba) (w 0x273c31985d3182e 0x24444e187150c6e 0x2f618c89bf139a 0x1c441e782ab06b9)) (q (w 0x21b439d873d0f1a 0x199411f897901db 0x8fc2f980bc81e7 0x25e418c80f3022e) (w 0x7c58b866512be 0xec46740bd8042 0x2e6c29089130306 0x29459b810504ba)))))))) (q (q (q (w 0xee2a481e70102 0x1e44040c2ad079d 0x23142cd848903f6 0x31cc2a484f10076) (w 0x47405e854f1902 0x227c079810b022e 0xc640fe86ad01ba 0x257c4e689bf047e)) (q (w 0x3ce44e189791222 0x7c0108b170cca 0x258c4ed80e68077 0x2f600f802112be) (w 0x1bfc4e48669139d 0x147c0bd85b10d1e 0x155c07c40e7803e 0x244c01f82b881f3))) (q (w 0x13c42a48bf30256 0x27244e78fc30046 0x37434786ff139a 0xc64073854f01f2) (w 0x7c28f80bd02f6 0x352011c01f0a3a 0x3f8442 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354945564703),(1,1761313),(3,105560565735457),(5,864751605957001247),(6,810742502202146849),(7,1657386792662114352),(8,1121528813870358743),(9,337600154893882343625057486794534494142495),(10,16644571167),(13,8523260513659769847839),(14,1040432130981806224),(15,1040437624176902175),(16,1581239),(17,614090803557990514110771757087),(18,12214255649),(19,114),(20,12885917729),(21,5050916748231637524401333480923281),(22,127005874454574),(23,170161290326090142041307611056284803285025),(24,1035928528602734689),(25,2250709966216132419590),(27,132503030603822),(28,106114214731921),(29,614088082072858263200282705951),(30,247613398103517349159771635746),(31,5030488237823338476950489273917471),(32,39555389427004587929351985992797418661999894863890),(33,12987192428367037726752),(34,9187564043225643098265),(35,309515236545769524621889232925),(36,3691774919419057713945379395207200),(37,1121496924475826326),(38,6490987640154402245593912687681568),(39,916150891824413583385156640791),(40,824257699600539790),(43,2332719768173730046861926101008415),(44,1085473624411078809),(45,5755902125431694254135),(46,532351999883297070778216079386),(48,131947905556538),(49,114852565094406978030247963),(50,1080924390218481696),(51,3542144198005756256278),(52,1085473624813707417),(53,79173159419935),(54,126456722931745),(56,1040432131384664214),(57,9187564043225642967215),(58,1121502420356177966),(59,113648177592672550789120056),(60,131956831281210),(63,136905372655817),(64,94904772282672622694776847),(66,136901480013993),(67,30225064172451068555624463),(70,6775141881294367126779737978536009),(75,5050916748230382974608704941768736),(80,1085463728604979335),(81,8892371075658985709713),(82,14228750536),(83,12987070831177098764368),(86,2332724718724998253256490438705158),(87,1121514517064523893),(88,170161290326090141739076156152627509608481),(89,421969244703354975981790823339307602886662),(90,4612181467718820167712),(91,710642567847198789508945674266),(92,105563317288993),(93,2535585955985303265378411156332566),(94,1040437620418805791),(95,614091104387411792926949957660),(97,105565801316529),(98,864786793416097823),(99,263428183122164319427399193828267888759777091649789979),(100,124824800856404757194203143),(101,9150666050926625734753),(103,5801385699121069283187441935761424),(104,307042076402831546485047681067),(105,37783396492997436218236957),(107,616563962704912443743230885952),(108,61029405171737),(109,11806425149669825126432),(110,1753174),(111,277626578289396584992366900060826532368057391879766034),(112,503637012683250568798615480422418822086662),(113,1035945569757626398),(114,9187559539074112315559),(116,9150454315764783775775),(117,1288115257482666006),(118,2251493559554545997725881849823254),(119,75264524664630714949877933),(120,63145469517484062153555043572781842464),(121,33549720861359889688289302),(123,132503030833198),(125,58032682588085695967395871),(126,14362787926),(127,869273900369584161),(131,126456723005504),(132,1598832848935682120),(134,10551798844780922003482),(135,338956964370431242185050408502408136294423),(138,309521584070535900715809177632),(141,11437373171306787553299),(146,532347465931831141257772785690),(147,75262753533974467192471576),(151,18445006053151005914253320272165986326),(153,1393961290849892376355696792875532596986437666),(155,529873097490136739059811475478),(156,10470228001),(158,463923544083587094),(159,93695994037013331371630617),(160,6369154516018870414313640757256242),(161,7121294485150973952016),(162,126456790638765),(164,6510963002542203947807878729392159),(166,1121528813870129198),(167,136903762043084),(169,6442704923),(170,1282442589275691407153407090133172916228079622),(171,5030631830405636263242802395562016),(176,75263602079690012673384598),(179,93695994163116321102151711),(180,14832836817),(183,47152682275462605833494550),(184,355810211233259546),(192,222846737750257574251306500102),(195,11677417487),(199,136353803870266),(200,284753715345052498620269723679),(201,136903761952921),(202,2535585959914644121440092487532576),(203,98968060395688),(204,810744701695393960),(205,4169428061659701960721),(209,2535585960821707578661824320954400),(212,1360147563759820814),(216,614090803521092503120124436513),(218,1288047087694594062),(220,1288046537603203086),(223,105563586428961),(224,1393961290683698304635432464449532268814598178),(226,38219199410974562096772258566605365274),(227,37783174906860529969782809),(229,105555331112985),(232,4125794401421121043079227024865435404541706246),(233,9187518980838405824665),(234,15436054639),(235,12886179873),(236,105563317993505),(237,4058720593763769720849),(246,1035924132904878113),(247,1072109273214080734491128037431),(248,309518561091917595982979915802),(251,4058531420036478976014),(255,98416089710726),(256,37783396492986988307603485),(259,14905419600110310195234),(260,4206303523861793161222),(265,864771402066083873),(267,1010265462141227400649450840096),(268,8523224525002308141190),(269,23757373539),(272,819738701105192983),(275,648571678695366687),(276,36574175502942585513058337),(279,1040437628540108969),(280,571983611118188938019704406047),(281,66498004439264813470924948),(284,1932097572630626336),(285,2776769480360502217761234355006759334186311702),(286,495443793270063126),(287,639003),(293,4169315477167381274656),(295,146092642294823503782681468934),(296,2231312662545605080433133527187462),(297,15435948122),(301,74957644071707599943712800),(303,79172287078433),(305,594245979606659892016111157279),(310,1819486138248028170),(311,1288115257482665998),(313,15435948090),(315,544751652218950961604821344289),(319,7708108006273021775885082789634080),(324,869290946692645017),(325,1085466477988216974),(330,1121528813870252205),(344,11142698173774585741350),(349,6369444173129812637842476311650351),(360,15435948128),(365,824254950284402785),(367,8744319701371062853691),(373,97318524526625),(377,63145794204410864586819235341929381945),(388,4868293345967603203088656224075916),(390,72542633514826559015665803),(395,14351814606019314769930),(399,6457139632101057110047),(401,126454038650904),(403,12081062034),(405,72539792175738523788460054),(406,131954281152545),(408,2765553771718065055210284430848821331445276727),(411,11806749441829015871520),(415,9150080504902828949534),(428,17833500702891379806879758),(432,136349643407449),(439,3691670923993055589709109690359833),(455,12987052816778589241376),(456,11437499287489583964198),(464,819734304401399862),(474,7084234331927075217472),(477,103368729011731642826022991),(480,5050604750767119311708061060972566),(481,747749031439177604103389011982),(483,75263048690874751508447377),(491,1059731987518848873676346228762),(498,12886179901),(505,309514329630138465305336471566),(510,2547822),(512,495431697165647920),(517,1080969470195408960),(518,1121502421832638609),(530,11806713413031996907552),(538,9187347845152077373612),(541,67797402364884203993368181265721294858),(557,19109741775214669460946880811434762246),(560,1040432681274490926),(565,16711819465),(567,869290946961080477),(568,60478508498974),(570,2535600816705977789725482202652727),(575,1486230763086635018),(577,1121528813870358728),(578,1116998272918429726),(579,4243215057748501389391),(588,9187564043223227007144),(599,7140264872775600949420385416896538),(605,136903627563161),(607,33551270554512861903970329),(609,37783211921949166198521888),(612,142352917359801456380702724950153067411582027900683802620100493318),(616,508963937866866736),(621,86441553765684210439544854),(629,127005942538409),(631,14295900304),(640,12470404365078758055954),(641,31904007474890445975585209305943769119),(649,94905288935630121780789279),(652,4243246586794519224405),(654,16107036730),(655,16107036762),(661,8486331036855224877224),(668,1540279456911474758),(671,26297162157928486757777430),(673,569507428254783464101300789270),(675,1080969471202172961),(701,75263491412736369298186390),(702,1080969470128021536),(703,3914940843157395123115444261830678),(704,132502896615590),(709,1035913683047768114),(719,100949475365906288218857486),(726,1226677114984687991950060286137770593847869465),(727,272377035367352236510793687069),(731,100949106403997718168330257),(732,869290945887281182),(733,29319845686869884500394006),(736,517287690242628605853346771535619414253600),(737,9187564043225642950800),(739,4169319962623187566609),(746,1585320401323032608),(749,23757471843),(751,1884387),(752,9187564043223428407471),(757,83569393745953),(758,16107036768),(765,495431697165647904),(766,9187564043224904753297),(772,284755831075917288663582760974),(776,1121528813870129327),(786,297137346941367964621597106216),(789,105557411487771),(790,1121523314298642585),(791,284759456672640390046939299862),(794,1116976276981882910),(799,864770300674834464),(800,16926990841650492131721241),(812,16107143279),(821,10551929453568162258958),(822,309519166071363266107903713312),(823,101167352037523),(824,1121528811319795872),(826,1121528812863619241),(828,126451287072861),(832,13577312605488242360368),(839,131948845211741),(848,869298093920813089),(852,136901546647641),(853,15436464239),(854,299616248301339463385859964953),(856,16443408564),(859,69517330241918137778036762),(861,100617059246215),(866,495413553277353998),(873,1121523865061097589),(876,495449291499438112),(877,309519770497352560928461611034),(879,495426749027729430),(880,29319698112917294823981078),(882,4058680060816763838495),(883,1059735010793124028277760385050),(884,57123921881760154756759566),(885,3473518),(888,3383406),(889,4612181473766201106491),(890,1080970025320702033),(891,544999333968937016),(895,274852008567090856346597449754),(896,1751918947952836614),(897,614064202946775497104503005216),(899,1787947744971800582),(900,14315123789751604543522),(901,1823976541990764550),(902,1841990940500246534),(903,15089887040847405711394),(904,3449143),(905,3481969),(906,6510321742),(907,3547451),(908,1670888794243072032),(909,14362001441),(910,3539054),(912,5050916748228279694518374927654944),(917,4058720588815833235470),(921,3440750),(922,495431696897146912),(923,12618036865563303231567),(928,3506286),(934,33853944681719847509622818),(938,12147884065),(944,3350827),(946,495413553277386774),(947,463901001343385614),(950,940939013525403965817992208413),(955,33798608172834084725638244826812549374981865537570),(958,11806208973589042167833),(959,495449291230937120),(961,3547447),(962,12885540897),(965,3383611),(966,3416379),(972,34760676007476810249224203),(978,3547457),(979,1080990367291924544),(980,1414234190802993194),(983,1121528813870399702),(985,1837523629186318408),(986,18278913408334342805398905806559264782),(987,702622020378296350),(992,495449291499372576),(993,4243246583495850123290),(994,3481935),(995,3514703),(1003,3514711),(1005,37782510941170765541007391),(1008,495431697165582368),(1011,3514715),(1013,1044962122311065775),(1018,12986944725439192760337),(1020,1035926881885814886),(1023,55616380669045303061651592),(1027,495422350444281894),(1028,3449191),(1036,463901001410535438),(1037,355810211233259542),(1039,1278045),(1040,495428948319354906),(1041,1116976274834137118),(1042,4243246565901516333082),(1045,3449203),(1049,309519165997517732022256468002),(1051,11806479192865622130736),(1055,10551929453568162258970),(1061,4612231017211601059900),(1062,4612181467718820233248),(1064,85768417001505),(1066,9187559539074112323751),(1068,15089702383366206349318),(1069,14020088505352482938909),(1071,3763581666092763922438),(1074,12765561280206010277919),(1076,495446542653210650),(1077,2332704912893443004169322554933270),(1081,12986944727088460570656),(1082,14942425704640249831496),(1083,9187347831406906712094),(1088,15053106169082507141192),(1090,477893216440187936629542043670),(1097,56825306493165181198278796),(1098,4243246565351491977242),(1102,247605841542286926641138581510),(1104,463919145969901590),(1111,495413003185995790),(1117,14942272559708702466054),(1119,495444343361421334),(1120,309518258860462696725544697887),(1123,9187311809207695777850),(1130,522480786076221490),(1135,11677851678),(1156,4169428067158132719648),(1158,508942495779250208),(1159,309521584070553912365539541018),(1169,126455515504777),(1171,26297162157928485549760538),(1180,98967590600828),(1183,508963937866612783),(1185,10469236763),(1186,126454307086363),(1187,12618009843415447429145),(1189,131953610055734),(1190,1414163272303001611),(1191,284745856294081232413839851546),(1192,14020088512500852293692),(1220,1085473624812920889),(1246,27808651527885493341773846),(1253,131947301388320),(1258,24832032869),(1259,4612194960923368480800),(1261,100059182260251),(1277,37783396492997435614224409),(1284,4243246582945892982806),(1289,1121523313090437255),(1291,8195009662498524279108251458830375),(1303,12885639201),(1306,131956831797359),(1311,9187564030578843320350),(1319,528168414049450039926121873413647613870114),(1322,36574286124865180886564896),(1323,13208364209366475677737),(1325,126450682552347),(1330,508960090381549647),(1332,1121528813870227632),(1333,10551749296938616569873),(1341,3547423),(1342,11142297321521979711530),(1351,12886081569),(1359,131947905556510),(1363,1121523864993988761),(1367,1085495066498539680),(1370,3514721),(1371,29319845722916825407553568),(1372,309514329630138468605683433504),(1379,2580767),(1384,12885377057),(1385,3481903),(1387,1121528813870096557),(1388,3449175),(1394,3547439),(1399,1040432131183337622),(1402,3416445),(1403,3514655),(1408,16107036702),(1409,131954281144384),(1410,1085473625686343855),(1415,36574286124867380446691360),(1416,118761685573767),(1418,1085473624679514269),(1419,1425454),(1423,15435948062),(1427,105560565874735),(1436,9150670557827942449320),(1440,4612231017211601027128),(1446,1035927975893524519),(1447,5050916748228279694518374927663136),(1448,103916265373852),(1455,13872496542762679066649),(1456,136347294523422),(1457,3416435),(1465,864791192133902366),(1468,11585073225236054728730),(1470,4612181450124486393898),(1474,4612181450124486377504),(1475,101167351906355),(1480,86441553801713007995387935),(1482,106115020226720),(1484,136904768684244),(1487,12322888959833724805134),(1489,100617461899411),(1494,4612181467718820184138),(1503,1121528813870252208),(1505,869298094524833945),(1514,12987052816778052313120),(1517,55315034689386229911437448),(1518,233104854622318),(1521,100616656593031),(1526,3288653839),(1528,508942496047685664),(1534,111225344855148633803726895),(1542,1121530463808970968),(1547,309521584070576447957808676896),(1558,132505111232621),(1573,104580053358461655569883162),(1575,136905372475561),(1580,27112816739),(1587,136904701386921),(1591,103916131229846),(1594,103367400792108542871592982),(1598,1121523315305160857),(1603,1085473625417687185),(1604,2028471242300489109506482273075206),(1608,869298093920878737),(1610,777516413887801487880154890284),(1611,12618090908207934595091),(1615,10551893412126692392977),(1623,12618090910408166268950),(1624,1121523865061171353),(1625,11806479192865622130720),(1628,11806479192865622065184),(1635,12322934001327489499150),(1640,14020088509750865256508),(1642,75264192533143952200892568),(1643,136904768463029),(1647,55501394686194538251345196844847587342),(1653,96218878623889),(1654,96768768483467),(1656,11806479223652350337056),(1661,122105197422654854925770786),(1662,126456051916854),(1663,106114483200145),(1665,12322785372643577421855),(1672,1121528813870227601),(1675,1049465169229701254),(1678,98967590600794),(1683,124523528879916753845878816),(1686,1121528813869990061),(1689,8486326528305781686406),(1690,111829918476942290041921591),(1694,11437499272096421175334),(1699,12987016787981905428497),(1703,1035927976296177703),(1708,9664061455),(1711,12617969311018801094687),(1713,83569394008097),(1718,12987016787981905813536),(1719,105557411618831),(1725,98967590600762),(1727,98967590600734),(1730,1040455773099180166),(1736,1116976276981891161),(1743,127006881923171),(1744,788210208870621214),(1753,4464607515129210921040),(1758,6510321694),(1759,7449468958),(1767,136353804386393),(1776,1121502422503882782),(1777,128104850071694),(1792,702640713217220636),(1794,53331750010897),(1797,96768767614991),(1799,26297162157915291007500302),(1825,792729752825946256),(1832,124806650757288),(1833,16108011631),(1845,27918860398),(1849,1040432681274720431),(1850,131948911779867),(1854,136904768422068),(1857,11437499272096421175318),(1861,810742502202212376),(1865,1035927975088218151),(1882,12886147105),(1883,28724166766),(1884,761886),(1892,6442835983),(1896,2535585955985303143781221217329166),(1899,7449870383),(1926,15435948079),(1927,1121530463808970936),(1928,11437526291494759424041),(1935,106115020071065),(1948,16107036719),(1965,1121528813870317752),(1966,963870381855465495),(1976,824242854582894622),(1977,113643491624268673533354039),(1983,111829881506892948957519927),(1987,471003302292031396619141248257605373231130),(2001,157238484533262),(2003,1085473625417654417),(2004,3892699151),(2008,79171347398689),(2017,1116976276981882958),(2019,8321753115),(2020,136347495161883),(2031,7449559087),(2035,963853891463290969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387203 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2ad444f84af1165 0x15fc37381110fce 0x356010803f02f6 0x250c40f82390dcd) (w 0x35617b80d500d2 0x36441b0817b03e1 0x12dc4df40e79f86 0x2ad40da8c4b0baa)) (q (w 0x1b9c0858af70fce 0x1a44a1881f0afe 0x37406a854f01ce 0xbdc05e801f0026) (w 0x250a009c03b0046 0x1bfc38180d580d2 0x25e44c685990d36 0x8c009898b12fa))) (q (q (w 0x9c00f803b017a 0x8e00f85ed0027 0x1a44ff82011195 0x19943568b17114a) (w 0x25944f1815313fa 0x4c00f80211382 0x9c009897f0046 0x3240bb80b28027)) (q (w 0x1fec3f886e10f06 0x3c7c45180430ab2 0x347402384e11192 0x27944f589f110f6) (w 0x8e09083191232 0x3f9c49c8f1f02dd 0x48401181910176 0x1154084821a8047)))) (q (q (q (w 0x249c02b848b0a2a 0x13e40c88067137a 0x8c4f1815313e6 0x48411d82f505d2) (w 0x8e18c829d01ba 0x227c06f83b3015d 0x5ec08b8111009e 0x16ea01dc9110632)) (q (w 0x8c01d823b0dea 0x17b434786ff139e 0x3ce458b80211296 0x319c2f9851f02f6) (w 0x7c28e8013003e 0xee2bc8cb08047 0x48408880dd113e 0x25e44af831901e6))) (q (q (w 0x189c0a680210cca 0x9c009801f0046 0x383c157853e8027 0x1d54006401f8242) (w 0x106417782f505d2 0xbd40cc40238376 0x11bc78f8289001a 0x86c070400d8376)) (q (w 0x2b94399882b0566 0x1ea420840438e3a 0x1a4a02bc2c7053e 0x15c021821b066a) (w 0x88c10f8859100a 0x1c5c1b881f702ce 0x6ac0b987111056 0xcac399871d0dbe))))) (q (q (q (q (w 0x4840dd85f30632 0xc38d8021004a 0x3222021cf390026 0x10e42208d5f0916) (w 0x1d043eb86e514ca 0x1a6446a406780aa 0xecc0c086d10636 0x153c0c785330882)) (q (w 0x331c02a80671a06 0x17ac19587410f8e 0x3ea44bf84d30386 0x26044838979130e) (w 0x940908f390086 0x4c001871b0042 0x1b7c1b8802280cf 0x8401281210632))) (q (q (w 0x4ca057c0030e36 0x262c0c7898d0d36 0x241c4bc898712fe 0x9400180af1302) (w 0x1ed2057c0210026 0x18450481750aa2 0x241c4bc8fa912fe 0x10c033832b1302)) (q (w 0x8401281211e72 0x10e00980030e36 0xeac741831f1af5 0x8c1b883b30762) (w 0xfdc05787330e22 0x1c6c01080250242 0x10c58b80130006 0x21ac2e58cae80c3)))) (q (q (q (w 0x8c37383710fae 0x8401280030e36 0x94090817b00cf 0x147c001871b0042) (w 0x14742f680ff05ea 0x4c0218b1700c2 0x1c2c4028a168087 0xf240b9885904ce)) (q (w 0x20ac18c8825129a 0x7cc38e87170e66 0x6ac1e140618446 0x15e02b80610c5e) (w 0xdc40b38023162e 0x1b7c3888ae50e2e 0x4840dd87330e3a 0x9418c80030e36))) (q (q (w 0x2040dc40618042 0x1e043bd8af70f1a 0xabc37484108103 0x3a0c0b383710556) (w 0x1c6c09081bb0102 0x8401283190006 0x10dc10e8d9e815f 0x22400f81670c12)) (q (w 0x54c43e84f90102 0x1c6c090825f13c6 0x8401283190006 0x2c5c2f9801300c2) (w 0xc1c11f80ae803f 0x18458b8665003e 0x7e2f980130086 0xfb4309807711ad)))))) (q (q (q (q (q (w 0x8bc0cc8aaf15ae 0x2de41e4816d04ca 0x7bc3bd88430f1a 0x2e541b883d11d06) (w 0x7c17b8023082e 0x9409081bb0632 0x4c001871b0042 0x1140c7401f8086)) (q (w 0x28244be40458a9e 0x1c6c01080250242 0x7c4bf85eb008a 0x3f7c00980030086) (w 0x21442f5800d162e 0x36009801f12fe 0x1c5c57281bb00ad 0x48436f83710e3a))) (q (q (w 0x1ccc38881670632 0x8401280030e36 0xaac15783588027 0xc64090808102ce) (w 0x5ec1138152803f 0x3600680268087 0xd741b8821d0281 0x1c5c39987110dbe)) (q (w 0xe46bd40458e3a 0x7344388cff1e3e 0x59a02bc8510bd6 0x940098061844a) (w 0x4e01080030e36 0x1de16982cd1139 0x1a5c34985110a01 0x35b46a3809c8103)))) (q (q (q (w 0x1c1c386871f1102 0x27609088848113 0xec41d5831f1d15 0x2be01183f70766) (w 0x43a059c00d14b5 0x1a0205ec3190222 0x2fb427080890c2e 0x1b141ae80cf0032)) (q (w 0x20743f8829d017a 0x1c443a08af70de2 0x3472064c3190e66 0xfc0f38f1f0512) (w 0x279448c80210192 0x2cc0b98177028a 0x3f1c4a18e75001a 0x64044403f82f6))) (q (q (w 0x4dc33581670aaa 0x279401f80dd1eba 0xa7473a8fc71232 0x1fc40b9817702f6) (w 0x1c443a08af70de2 0x844ed80210e66 0x347298153004e 0x225408b80328033)) (q (w 0x25ca019c017104a 0x25944b180dd00ba 0x1d0457b81b50066 0xfe010829d0eca) (w 0xfc08c845b02a9 0x259c481896512c6 0x6d400b803312d6 0x843a0876515ee))))) (q (q (q (q (w 0x9c00c829d001a 0xd7200bc00d1ca6 0x106200cc81b1d26 0xdc40f58819058e) (w 0x34f443d81af0442 0x39d45a6819b06ba 0x2c5c010817b14b6 0x3451a87330e22)) (q (w 0x3c44384403f8632 0x16bc23f8f868113 0x287c50689ef1a4e 0x2cc78881d08167) (w 0x1e543dd8333009e 0xa8438087071a7a 0x23c0fa82670552 0x209444a8117023a))) (q (q (w 0xfc0b88765036a 0x1bc458b83f70632 0x1c443a087e715ee 0x5c51a87331056) (w 0x1dc53e404f801a 0x184c01d4077878a 0x176c1ba85ff1f92 0xb4c4028357049e)) (q (w 0x206442c83c504ce 0x4747ae82210ece 0x1ccc4048711035e 0x840068b4d14b6) (w 0x1da01dc17b1232 0xec362835d012a 0x296c73a8b4d13ca 0x1c44010817b02ee)))) (q (q (q (w 0x3438e8ae50e66 0x1de09289be8077 0x1da059c1f90411 0xec41f80dd02e2) (w 0x1d0457b8b17009e 0x13e0068017146a 0xfc03bc1711381 0xfe00b8b17009e)) (q (w 0x13c01f803b00ed 0x3400b8a35162e 0xfe0b8895e8077 0x2c5a027cb1713b6) (w 0x5c4ed8021007e 0x4a00bc0210076 0xbd4021403b87fa 0x4c58b809d008a))) (q (q (w 0x1c6c09081bb0632 0xc3998711004a 0x1c6a009c021002e 0x9a00bc0030162) (w 0x4e0068e530026 0x2ce201fc0d50441 0x378c5828b110d96 0x208434383d11a2e)) (q (w 0xb0416182650c86 0x4840da80dd0106 0x843a0876515ee 0xfa021c00d05ee) (w 0xfe0bd80130042 0x1c443628e0b06b9 0xbdc18c803f0e66 0xc8a01fc0270026))))))) (q (q (q (q (q (q (w 0x276006894500d2 0xfc0bd800d04a5 0x17540238e00807f 0x1c540ea806903d6) (w 0x1adc4e18911113e 0x1c4469e83710832 0x99410e83cf0f1e 0x20c01982c10586)) (q (w 0x44457b8ab5036a 0xa7418c857f0dce 0xfc006801305ee 0x49c074403f804e) (w 0x257c330836f0742 0x844b1800d12d6 0x305c4c48b0e8163 0xfe01f80b08193))) (q (q (w 0x1404286850f0db1 0x924103833511aa 0x1d9c40c8d3d04ce 0x2042f1821b044a) (w 0x216438588050f9a 0xc6408e81af0352 0x1c440b9817702f6 0x1c7457287331056)) (q (w 0x6600c8b168103 0x1c4400c81210101 0xc6458b86ab0e66 0x2f0c53581428033) (w 0x162c05b83b31f4e 0x198c4f488ab1436 0x42c18c8c4f017a 0x21fc04440818222)))) (q (q (q (w 0xccc20983071112 0xc5c1548d3d06e2 0x99c1e88a6b036a 0x2bdc38881f504d2) (w 0x1d043998895104a 0x2c543fc40898632 0x162c0f38f1f00b2 0x20404486631156)) (q (w 0x48406e81110632 0xfc58b80210032 0x1d92040c00d0026 0xc6400c808101da) (w 0x3401f8b170042 0x8401f804f004e 0x10a027c153007f 0xfc010896505a2))) (q (q (w 0x10e009804f001a 0x13c0218077162d 0x274022403f807e 0x1c6c09081bb05ee) (w 0x72401080250006 0x2c5c355803a8087 0x9418c800d0086 0x1a46b1403b8042)) (q (w 0x51420b806716a2 0x6ec00682f70046 0x94001871b0242 0x4c01f803b0042) (w 0x2c5c00f862e8087 0x484009803b0086 0x8401280030e36 0x228444f401f807e))))) (q (q (q (q (w 0x6640f683af1b9e 0x8c0578145172a 0x1c6c09081bb05ee 0xee01080250006) (w 0x94200fc01f004d 0xdc452b841107a2 0xc1c08d835b0166 0x35644e389c31d26)) (q (w 0x1ccc40487110042 0x22bc04d8095011e 0xc38d81210376 0x54a021c021004a) (w 0x2fc09e4045803e 0xec0a28435037a 0x1c6c09082f70046 0x27dc01080250006))) (q (q (w 0x150c18c80428077 0x11401d8b170cc6 0x94090801f13ee 0x8401f80030e36) (w 0x25f2009c013001a 0x1c2c136401f818e 0x1d9c40c805304f6 0xee08b811d035e)) (q (w 0x2bdc4c28907021a 0x256400680790e82 0x10ea01fc0130042 0x31c28a80550e1a) (w 0x272c6b68cc70e56 0x241c4c081af12f2 0x1fc44c3897f130a 0x1d043e38af70de2)))) (q (q (q (w 0x45c08e800d00f2 0x10e010801312b2 0x10344c5821702ad 0x171c04888710e1a) (w 0x260402181b512f2 0x261c4bf8985120e 0x1d0457b86f10fe2 0x45c08e800d00f2)) (q (w 0x844ac81111132 0xfe01f8b170026 0x1d944bc801f1395 0x25fc4838981007e) (w 0x2bdc37887f1130e 0x4c03c87410f8e 0x3ea403a401f801a 0x25e4450859f031e))) (q (q (w 0x7342f5812110e2 0x1f1c00f80030e36 0x261403c89870e82 0x25fc0108959001a) (w 0x2e54145401f8026 0x22c43881eb0072 0xbdc034826f0106 0x22643a08af7003e)) (q (w 0x25e401089590222 0xec0b840398026 0x241c4bc8039162e 0x4c4ac800d130a) (w 0x321c07540398042 0xdc44bc8c9f10e2 0xbdc161821d06b6 0x1d0457b801f12b2)))))) (q (q (q (q (q (w 0x1b1404187330e22 0x61c01080130072 0x9cc00980390d8a 0x25fc02b8013001a) (w 0x217c7bf400d8026 0x22ec62c40138246 0x35fa00fc6db1efe 0x223c58a8f1f00b2)) (q (w 0x2d840698b5f116a 0x23f4378883911f6 0xbdc21a84188073 0x2a7c238403b828a) (w 0x394c00688ef007f 0x1db443b88b48087 0x1f9c38b884910ce 0x1c74378803909aa))) (q (q (w 0x23a447e84710e82 0x3458f88e311da 0x10e006804311de 0x23bc0068b01007d) (w 0xe412d403f801a 0x18d2022c667001a 0x2c5c45a80c900d2 0x23ec5b086650402)) (q (w 0x23a447e88ed1d72 0xfc022800d11c6 0xeac66b8414808b 0x19c43138aaf0932) (w 0x13c02288ee809f 0x9c021800d007e 0x10e006802111c2 0x1a5a022c5a510b5)))) (q (q (q (w 0x132c61640538436 0x7a445a87b7008a 0x1bc442488fd060e 0x23ec31a89fa808b) (w 0xeac51f4055911e 0x132c34c86d1081e 0x15846de847101e2 0x23f447886670a9e)) (q (w 0x1bc44248741156a 0x76c4744057801a 0x223c02a8057001a 0x238c022886711fa) (w 0x1560068043007e 0x1540f38e050f6d 0xfc471804510ce 0x116013800d0086))) (q (q (w 0x295202ac00d163e 0x2d8431a83811c0a 0x15e44788f911f6 0x15c02cc61111bd) (w 0x10c0f381e910ce 0x3402a8045007e 0x23ec10088ec8087 0x238c02188b511f2)) (q (w 0x15402c800d11fa 0x23bc01f800d008a 0xbd458b403f801a 0xf7c02d80268087) (w 0x9d458b4045916a 0x15e11a8b1680ab 0x2c5a02cc2c5162d 0xa74054405b846e))))) (q (q (q (q (w 0x1a604f8b1680cf 0x34ca03ac2f1162d 0x1fac58b4077853a 0x20614e830880f3) (w 0x2c5a041c29d0a55 0xa74491408999da 0x23e3508b168117 0x2c5a048cc91162d)) (q (w 0x2bbc58b409599d6 0x27e7398b16813b 0x2c5a054cda1162d 0x1aec58b40af861a) (w 0x2ce0f78b168163 0x2c5a05bc581162d 0x1cc58b40bd85b6 0x2fe2fe8b1680e7))) (q (q (w 0x2c5a063c5b9162d 0x178458b40c98b86 0x34e06b8b16819f 0x2c5a062c29d0189) (w 0x28458b40d585d6 0x1c60388b168143 0x2c5a06bc277162d 0xa7400c40df83a6)) (q (w 0x7600e8b168033 0x2c5a028c051162d 0x390c58b4085810a 0x39e10c8b1681c3) (w 0x2c5a051c0a3162d 0x25c58b403b8076 0x8e0118b16812f 0x23f2074c0030e35)))) (q (q (q (w 0x196c47888db002e 0x9c5b08d34802f 0x2c7c47687331056 0x34471803f01d2) (w 0xb8c270868081d7 0x1d1c1ca81e10c32 0x48c45d87070f0e 0x31c1128d3d06ba)) (q (w 0x5fc0be86a3111e 0x13e436d8d35128e 0x236c07483f70632 0x23f402280270312) (w 0x23d447188f711da 0x1e0c378881d0d66 0x1ccc4158ad90e3a 0xfc00688ef163e))) (q (q (w 0x16dc7d840ed81d6 0x1c043a281e10156 0x4fc1ae817f0246 0x236c1fb83190db6) (w 0x89408d87410f8e 0x1e0c47a81bb0076 0x1140c488ed0e3a 0x23f44778b1f11c6)) (q (w 0xfc07480eb01da 0xf0201dc027001a 0x2d0447e404589f2 0x18c2d2890e8157) (w 0x2cc45a88fd10a6 0x24444783d1018e 0x2ac12f80d90086 0xc6407481bb0aae)))))))) (q (q (q (q (q (q (q (w 0x4e41f6808e8087 0x10c47d83b31bc2 0x238c477802306e2 0x8e013803f001a) (w 0xdd417984f51065 0x1c4c126861f1092 0xbc3788b4111aa 0xc640dd865f17ba)) (q (w 0xe2017c0e90aae 0x2d8401788f71b7e 0xfc0dd88fb11fa 0x23c446d88e30046) (w 0xbe00688f911de 0x5fc0be882b0025 0x197c4348733008a 0x23b475c88f709f2))) (q (q (w 0x3a40dd802f009e 0x236c01185f3007e 0xec47c88e30632 0x3dfc0134013801a) (w 0x4c47040238bb2 0x2422006c00d0042 0x238c47e83d9002e 0x3a2009c00d11ca)) (q (w 0x23b475c84c308ea 0x1a2200bc8fd07b2 0xcc426585cd05be 0x1cdc30986f70a22) (w 0x3a41638f730aae 0x17ec20088390fae 0x2c7c47486f10e82 0x23f41ec801311ee)))) (q (q (q (w 0x23ec47a88e5090a 0x541a888e311de 0x132c05a4013801a 0xbe08d80408043) (w 0xe62f485e30d25 0x3403682250721 0xbc69e403b81d2 0x235430986d2805f)) (q (w 0x152421b84f10c02 0x1e0c1ae810b0a96 0xfe39988090e3a 0x344ba800b11c5) (w 0x116336894e8087 0x23944c8801902e1 0xfa00cc351001a 0x192c324403f8af2))) (q (q (w 0x2eb4379826508f2 0x23944778eb916fa 0x28bc27c86db02f6 0x13e18c802901d2) (w 0x1c0440284fd00a5 0x1d92029c70f0e12 0x23f47d18fc70066 0x29ec4158039032a)) (q (w 0xce18c871d0e66 0x1864ce806111c9 0x269420580b51329 0x23e3a686f280c7) (w 0x48c38082690f31 0x22cc01f80fd0236 0xd74527837106f2 0x286c4f882251a7a))))) (q (q (q (q (w 0x1e0c5728351126e 0x20ac18c80390e3a 0x9fc426403f8e66 0x1bc4424879d0b32) (w 0x2ce1bc86408123 0x31e5c88ac70a25 0x2ad43ce88490b81 0xfa06cc7910f16)) (q (w 0xfe4d28a1b0cc6 0x25d447182730015 0x7144d240eb801a 0x265c47289950c56) (w 0x36428940ed801a 0x2c7c129867903aa 0xc64076803305a2 0x13a078c01301d6))) (q (q (w 0x1b456887850cc2 0x9c2ef800d01e2 0x3400c899681e3 0x23b200cc0eb01e2) (w 0x2c01f88ef0122 0x3c3400680eb0032 0x25d2009c0f10026 0x1c743c1800d00c2)) (q (w 0x2b4200cc0e91e1a 0x89408d403f801a 0x1b43c288db0082 0x1c5c3c1800d0076) (w 0xc6401c80e90e3a 0xfc78687331056 0x4c0788019039e 0x27046a7802e8077)))) (q (q (q (w 0xec4bf891d13e6 0xd4400980e90032 0x3c3438e87170f06 0x5a009c02701e2) (w 0x23ec5b988fb16c2 0x23f200bc8e506a2 0x155c0554019822a 0x400b88e2805f)) (q (w 0x20da00bc00d0026 0x1e943c187170576 0x88c1ae403b87b2 0x99c02940418246) (w 0x1c7401d88fc80a7 0x400b88f880c3 0x2652000c013001a 0x5e00689750046))) (q (q (w 0x2ae3c2865d0a8d 0x10a075c24b1391 0x3942078c00d15a2 0x31f47ad8c0d068e) (w 0x48409788990a9e 0x25e44718ad1097e 0x4c006897512fe 0x147403240f38002)) (q (w 0x18c4cb406592fe 0x3e6032800d0066 0x140c131817b0089 0x19645818b010d1e) (w 0x3407c851f0bda 0x1474078404580ca 0x13c0118a2e81f3 0x13e399882b01d2)))))) (q (q (q (q (q (w 0x3e602280f9001a 0x11407c80ab0bd9 0x2c0c03140ab801a 0x166407d4063932e) (w 0x27ac0d189f081f3 0xc64399882b0072 0x36c1b9877681f7 0x24dc510890d17e2)) (q (w 0xcb206dc3190072 0x34568804f0cbe 0x269400f8994809f 0x7d4029401f9216) (w 0xdcc1bb83c9129a 0xe400f806107f6 0x1e0c38b882b0082 0xc64074871d0e66))) (q (q (w 0xb3c1b9808e803f 0xec2cc892b04ce 0x275c4398b7d170a 0xc6407580fb01b6) (w 0x342be806500c6 0x1c7435980130be6 0x20ac37887f10f3a 0xe60008f390e66)) (q (w 0x68201dc0ab009e 0x2efc29781a50182 0x2940398c0d0192 0x4603f8011029e) (w 0xb1c2a785790091 0x442178a691732 0x2d3c1f283d10c4e 0x1eba008c00d0b32)))) (q (q (q (w 0x5ac00880fd01e6 0xd4407888e30dfe 0x25d401d80010026 0x25fc2cc8979001a) (w 0x34a008c97d131a 0x26944ca863f0042 0x4c0068033132e 0x4401d86670002)) (q (w 0x264431581f08043 0x23944cb89a5132a 0xac5cc4033801a 0x1aa015c6270192) (w 0xac2a78193017e 0x1bfc059881f1166 0x27fc4e789f11f8e 0xc64009803b11fa))) (q (q (w 0x401080330022 0x3f47ae812e8083 0x228c015854f0af2 0x26fc02381c71192) (w 0x279447689e31232 0x1c82023c31906a2 0xcdc55340498b32 0x1e2c45280fd0f3a)) (q (w 0x23bc28981c7018e 0xcc02080470092 0xec31383510042 0x4418c80010026) (w 0x2fc0c9802a8023 0x445478eb503ae 0x4009803b001a 0x31f41d684988023))))) (q (q (q (q (w 0x23f2010c1931eb6 0x26944e786650036 0x6e0088013001a 0x3d6c24c83ad19a9) (w 0x2134265854f0cea 0x265c4ca8b27016a 0x1994078402b8c4e 0x231c44c403392f2)) (q (w 0x153c2d686751eb6 0x1b641f083e30996 0x16643328b4f0f82 0x26044bf897d12f2) (w 0x1e740264041920e 0x1c5439040478de2 0x10402386651382 0xd44006801b0056))) (q (q (w 0x4401d80010026 0xae41587328037 0x1060068b27002e 0x77c0108d1110e1) (w 0x86006897f0172 0x17cc0e78007003d 0x19940158022800f 0x8400389c113c6)) (q (w 0xc07487af0082 0x3401d80110036 0x1c62003c0010026 0x26944ca80170b32) (w 0x1eca008c00d132e 0x11200bc7bf011a 0x2adc76b401b8072 0x441f2881f0e6a)))) (q (q (q (w 0x56c0ac80fd034e 0x3c3c1b883b70af2 0x13bc5cc86b10a9e 0x3dc17f82930906) (w 0x132c23580ef058e 0xa5432b8d2d15ae 0xd44006801b0c4e 0x83c10a80130002)) (q (w 0x5647874011800e 0x13bc0d386b11732 0xa4c24181d9037e 0x34b456b846b05fe) (w 0x6ec01d8627052a 0x3400382150022 0x2a000c0130002 0x40134007801a))) (q (q (w 0x27fc28989e28003 0x17446080dc8023 0x25d44d289950c56 0x344cb87a7001a) (w 0x6e3f383d68027 0x256c470894b0015 0x239200fc001001a 0x7c006802d0026)) (q (w 0x1c3c3b08c948027 0x168c17082dd002e 0x2d43e2878d0a2a 0x39ac3bf87c1170a) (w 0x23f41ec84d317ba 0x23c447488f711de 0x34021800b11b6 0x2540cb40178026))))))) (q (q (q (q (q (q (w 0x16c00e809d00e2 0x394c118851e8043 0x5c32c851d1602 0x4e013801f0026) (w 0x35bc4d283f31329 0x3447289970816 0x23b200bc0130066 0x134c16b88fd1572)) (q (w 0x2c47488f711de 0x3ce40068033002e 0x2a4028400b8026 0x4b401a8bdb000a) (w 0x6c40dd8001004a 0x75c5478a9f0196 0x401288ef1d6a 0x3400a88e50016))) (q (q (w 0x39c1d18020800b 0x401280b11ee2 0x35c03a80ae8027 0x9402d80950026) (w 0x2c0068eb50002 0x14640e080d08027 0x182c10e85d9100e 0x2b429c84370c1e)) (q (w 0x188466f80930132 0x2ff426884950c26 0x1f5c2c9801305ae 0x36cc40e8ad30f8a) (w 0x1bc437587410452 0x236c4718b0111f2 0x23a400688e511e2 0x3a44778557153e)))) (q (q (q (w 0x3400a88fb0016 0x340058a8f000a 0x16006801511ee 0x39451783bb0095) (w 0xe9c034805500b2 0x4e074806d1d6a 0x84c3378ba310a9 0x1f5c1d387850026)) (q (w 0x140588e530e82 0x3475a8001004a 0x15c1b640138016 0x4c0134017825a) (w 0x42c63a8a2e8027 0x1e14000802500ee 0x3403687410fae 0x2f6c041401f81d2))) (q (q (w 0x6ec096803517c6 0x1ffa010c001004a 0x7c33781290116 0x3ad41d381d70042) (w 0x394c0008025001a 0x9c00980050016 0x7e0068a8e8027 0x2bc0ff40218016)) (q (w 0x5c06a80750252 0x16c06f8461013e 0x3ad41d380210026 0x40058025001a) (w 0x13e45174017800a 0xd9c2ec830f0d2e 0x3a41d380031b0a 0x940068eb51426))))) (q (q (q (q (w 0x17c04040238002 0x5840ce81a702d2 0xc9c10a8c6f0206 0xe9c0dd800d06d2) (w 0x14000800b004a 0x136c517402b80de 0x34568878511ca 0x22fc2aa80ac8067)) (q (w 0x19341268625047a 0x2a7c5fe80a7127e 0xad4764809b0132 0xcc16b800f106e) (w 0x1acc109802b0216 0x20743f8879d03ae 0x284c3a08af70de2 0xa400080251d6a))) (q (q (w 0x874158826903ea 0x4c399882b0046 0x3a43758ad30042 0x1419687850cba) (w 0x340058ad1002e 0x127c06180cc801f 0x29403d88930466 0xda41e3819701ea)) (q (w 0x4045d180670af6 0x6ec00780090252 0x13ac509801703ae 0x3ad41d380210026) (w 0x40058025001a 0x282002c027000a 0x21d467d4009817a 0x2e1467883d912a2)))) (q (q (q (w 0x236c471800b91fa 0xc400488e511e2 0x39ac57a800111c2 0x2ad45ea86f10f3a) (w 0x144778b1f0e82 0x3400a88e911f6 0x28c470400f804e 0x14000800d002a)) (q (w 0x21245ea800a8027 0x3adc3788ab50f3a 0x238c47d80130cca 0x23a447288f111b6) (w 0x3400a800f11de 0x2e006801511f2 0x9c47786350031 0x239441188e311f6))) (q (q (w 0x2e005800d002a 0x238447780b10061 0x3400a88fb0002 0x4e65988fc801f) (w 0x1bc43ce800f1046 0x5458f88e511c6 0x157c01e400f801a 0xe141c583d50aca)) (q (w 0xb545c288fc802f 0x23944718b1f10ce 0x2c007800d002a 0x2384098801c801f) (w 0x109447e40198002 0x1fec00e87a501c2 0x135400c80dd071e 0x239447188fb11de)))))) (q (q (q (q (q (w 0x16c005886711d2 0x4006801511c2 0x4c471400f801e 0x1fd2009c00d11ca) (w 0x1e8c55a88ef0c6a 0x239400788230026 0x54005886711d2 0x5c3f0400f801a)) (q (w 0x23ec19f87350e56 0x135447788f111b6 0x23a433288e311de 0x239400782d51ab2) (w 0x3400a800b10ce 0x23bc00480308017 0x238447d8005151e 0x2c000800d002a))) (q (q (w 0x3e0068eb48013 0x2454780a30009 0x3400a88e1001e 0x212a004c00b0002) (w 0x199447d80291d72 0x4e006801511d2 0x239400983fb005d 0x3a447788e90cca)) (q (w 0x23e4006801511f6 0x24005800d002a 0x3407689748013 0x4e0008cfc8017) (w 0x5ec085801b10c9 0x37405d83d909f2 0x12ec0ea82530cf2 0x9cc1688013004e)))) (q (q (q (w 0x2e004800b000e 0x2c08383b51329 0x21a009c00d1322 0x32e41e689c30712) (w 0x36437f877d1966 0x19e4768817b0292 0x9c0ea83d904a6 0x1c139832305a2)) (q (w 0x2e00580090026 0x344c8862b02e1 0x2c78680070027 0x23b404888fc8017) (w 0x2c7c00688e511c6 0x2c477800b0012 0x21405b8e508017 0x5603c80cf00b6))) (q (q (w 0x14313800112b2 0x34016895a802f 0x5404b40198002 0x189c00080170032) (w 0x2c0098015800a 0x31400340138012 0x2400680150026 0x3ae439040078016)) (q (w 0x2c00288fd11de 0x3447288e30012 0x3e45174007800e 0x2e006899701d2) (w 0x1b43c280290cc2 0x4a45c34013801a 0xfc04482130022 0x140068a8f006e))))) (q (q (q (w 0x73c0008025074e 0x198438e87170026 0x9400780b100da 0x1c3c280090002) (w 0x1164264400f801a 0x121c3e1811f0a2a 0x1f6c0bd84f918ea 0xa451789d50016)) (q (w 0x1b421f8b9f192e 0xc3598ad10396 0x3adc3f387d70f8e 0x2b940d48e6b16c6) (w 0x26c00480e90e3a 0x3c3400680070f0a 0x1aa4668400b801e 0x21240018a2f01c6))) (q (q (w 0xe9c4778b1f0de2 0xf6400080251d6a 0x23f400688e511c6 0xe00480070016) (w 0x335c081807d034d 0x3d6c73e84830326 0x3ad40eb83a70c5a 0x1c01281bb001a)) (q (w 0x1400186270002 0x1c00f80270012 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h59 h79 h97 h103 h112 h117 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2387203 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3769,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u82 (R u65 Z866 65) 82),Z4141,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R Z1628 u31 31),(R Z2619 u59 59)⟩,⟨⟨(R Z296 u66 66),Z3911,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1083 18),(R Z1877 u53 53),Z2884⟩,⟨⟨Z486,Z3982,Z486,Z486⟩,Z1225,Z2086,Z3317⟩,⟨⟨Z643,(R Z4057 u93 93),Z643,Z643⟩,Z1404,(R Z2271 u112 112),Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z924,(R Z4164 u126 126),Z924,Z924⟩,(R u34 (R u1 Z1668 1) 34),Z2665⟩,⟨⟨Z332,Z3929,Z332,Z332⟩,Z1132,(R u98 Z1943 98),Z2971⟩,⟨⟨Z531,Z4002,Z531,Z531⟩,Z1260,(R u98 Z2148 98),Z3399⟩,⟨⟨Z720,(R Z4076 u121 121),Z720,Z720⟩,Z1427,Z2341,Z3616⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3863,(R Z190 u66 66),(R Z190 u66 66)⟩,Z967,Z1764,(R u117 Z2733 117)⟩,⟨⟨Z394,Z3946,Z394,Z394⟩,(R (R Z1179 u95 95) u119 119),Z1979,(R Z3094 u59 59)⟩,⟨⟨Z572,Z4020,Z572,Z572⟩,(R u82 Z1323 82),Z2198,Z3465⟩,⟨⟨Z780,(R (R Z4105 u103 103) u112 112),Z780,Z780⟩,Z1453,(R u63 Z2398 63),Z3680⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1012 82),(R u34 Z1815 34),(R u63 Z2823 63)⟩,⟨⟨(R u1 Z423 1),(R Z3964 u79 79),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1200,Z2031,(R Z3199 u61 61)⟩,⟨⟨Z613,Z4039,Z613,Z613⟩,Z1375,Z2236,Z3525⟩,⟨⟨Z798,(R Z4123 u126 126),Z798,Z798⟩,Z1513,Z2541,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z901 82),(R Z4147 u121 121),(R u82 Z901 82),(R u82 Z901 82)⟩,Z1643,Z2630⟩,⟨⟨Z308,Z3916,Z308,Z308⟩,(R u18 Z1095 18),(R u34 Z1906 34),(R Z2908 u119 119)⟩,⟨⟨(R Z509 u66 66),(R Z3986 u93 93),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1230,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3323⟩,⟨⟨Z671,(R (R Z4062 u93 93) u121 121),Z671,Z671⟩,Z1411,Z2285,Z3587⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,Z940,(R u98 Z1735 98),Z2679⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3933,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1141,(R u98 Z1950 98),Z2989⟩,⟨⟨Z541,Z4006,Z541,Z541⟩,(R (R Z1287 u93 93) u121 121),(R u98 Z2157 98),Z3427⟩,⟨⟨Z725,Z4081,Z725,Z725⟩,Z1432,Z2351,Z3632⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3873,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z981 18),Z1781,(R (R u117 Z2749 117) u119 119)⟩,⟨⟨Z401,(R Z3951 u109 109),Z401,Z401⟩,Z1184,Z1984,Z3113⟩,⟨⟨Z594,(R Z4025 u112 112),Z594,Z594⟩,(R u82 Z1331 82),(R (R Z2219 u111 111) u123 123),Z3472⟩,⟨⟨Z784,(R Z4110 u103 103),Z784,Z784⟩,(R (R Z1469 u31 31) u61 61),Z2446,Z3691⟩⟩,⟨⟨⟨Z244,Z3898,Z244,Z244⟩,Z1037,(R u98 Z1829 98),Z2860⟩,⟨⟨(R u65 Z437 65),(R (R Z3969 u79 79) u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1210,(R (R Z2058 u103 103) u112 112),(R u63 Z3244 63)⟩,⟨⟨Z617,Z4043,Z617,Z617⟩,(R (R Z1390 u95 95) u123 123),Z2242,Z3542⟩,⟨⟨Z817,(R Z4127 u109 109),Z817,Z817⟩,Z1526,(R u34 (R u18 Z2561 18) 34),Z3741⟩⟩⟩,⟨⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R u82 Z907 82),(R Z4151 u126 126),(R u82 Z907 82),(R u82 Z907 82)⟩,(R Z1653 u95 95),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z315,Z3920,Z315,Z315⟩,(R u82 Z1113 82),(R u34 Z1917 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z518,(R Z3993 u103 103),Z518,Z518⟩,Z1236,(R u34 Z2125 34),Z3333⟩,⟨⟨Z695,(R Z4067 u103 103),Z695,Z695⟩,Z1415,(R Z2302 u61 61),Z3595⟩⟩,⟨⟨⟨Z146,Z3841,Z146,Z146⟩,Z951,(R u98 Z1740 98),Z2683⟩,⟨⟨Z378,Z3938,Z378,Z378⟩,(R Z1151 u31 31),Z1962,(R (R Z3016 u121 121) u126 126)⟩,⟨⟨Z548,(R Z4012 u121 121),Z548,Z548⟩,(R u18 Z1297 18),Z2170,Z3445⟩,⟨⟨Z746,Z4088,Z746,Z746⟩,Z1438,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3639⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3878,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z998 82),Z1799,(R Z2776 u53 53)⟩,⟨⟨Z405,Z3955,Z405,Z405⟩,Z1188,Z2017,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z600,Z4030,Z600,Z600⟩,Z1341,Z2224,Z3493⟩,⟨⟨Z790,(R Z4114 u109 109),Z790,Z790⟩,Z1500,Z2456,Z3718⟩⟩,⟨⟨⟨Z276,(R Z3902 u93 93),Z276,Z276⟩,(R u117 Z1053 117),(R u98 Z1839 98),Z2866⟩,⟨⟨(R u65 Z446 65),(R Z3973 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1214,Z2064,(R u63 Z3267 63)⟩,⟨⟨Z628,Z4048,Z628,Z628⟩,Z1394,Z2252,Z3553⟩,⟨⟨Z830,(R (R Z4132 u109 109) u126 126),Z830,Z830⟩,(R (R Z1549 u93 93) u126 126),(R u98 (R u82 Z2587 82) 98),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u82 Z914 82),Z4156,(R u82 Z914 82),(R u82 Z914 82)⟩,(R (R Z1657 u95 95) u128 128),Z2654⟩,⟨⟨Z319,(R Z3924 u93 93),Z319,Z319⟩,(R u82 Z1120 82),(R u98 Z1932 98),Z2965⟩,⟨⟨Z525,(R Z3997 u109 109),Z525,Z525⟩,Z1248,(R u34 Z2134 34),Z3341⟩,⟨⟨Z716,Z4071,Z716,Z716⟩,Z1423,Z2332,Z3603⟩⟩,⟨⟨⟨Z176,Z3858,Z176,Z176⟩,Z962,Z1751,Z2696⟩,⟨⟨Z388,Z3942,Z388,Z388⟩,Z1161,Z1970,Z3087⟩,⟨⟨(R Z560 u79 79),(R Z4016 u126 126),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1311,(R Z2191 u59 59),Z3460⟩,⟨⟨(R Z750 u31 31),Z4099,(R Z750 u31 31),(R Z750 u31 31)⟩,Z1442,(R u63 Z2390 63),Z3663⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3882,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1008 82),(R u34 Z1810 34),Z2795⟩,⟨⟨(R u1 Z414 1),(R Z3960 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1192,Z2025,Z3195⟩,⟨⟨Z607,(R Z4034 u93 93),Z607,Z607⟩,(R (R Z1364 u31 31) u59 59),Z2230,Z3500⟩,⟨⟨Z794,Z4118,Z794,Z794⟩,Z1504,Z2488,Z3724⟩⟩,⟨⟨⟨Z283,Z3907,Z283,Z283⟩,Z1076,Z1852,Z2878⟩,⟨⟨(R u65 Z452 65),(R (R Z3978 u79 79) u121 121),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1218,Z2076,(R u63 Z3271 63)⟩,⟨⟨Z633,(R (R Z4053 u93 93) u103 103),Z633,Z633⟩,Z1400,Z2259,Z3572⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R Z4137 u112 112),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1617,Z2600,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z891 18),Z4142,(R u18 Z891 18),(R u18 Z891 18)⟩,(R Z1629 u31 31),(R Z2620 u59 59)⟩,⟨⟨Z300,Z3912,Z300,Z300⟩,(R u18 Z1087 18),(R u117 Z1888 117),Z2898⟩,⟨⟨Z497,Z3983,Z497,Z497⟩,Z1226,Z2089,Z3318⟩,⟨⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R Z4058 u93 93),(R (R (R Z667 u79 79) u93 93) u109 109),(R (R (R Z667 u79 79) u93 93) u109 109)⟩,Z1406,(R Z2275 u112 112),Z3579⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,(R Z4165 u121 121),Z934,Z934⟩,(R u34 (R u1 Z1669 1) 34),Z2670⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z3930 u109 109),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1133,(R u98 Z1944 98),Z2972⟩,⟨⟨Z532,Z4003,Z532,Z532⟩,Z1264,(R u98 Z2151 98),Z3412⟩,⟨⟨Z721,Z4077,Z721,Z721⟩,Z1428,Z2343,Z3618⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3864,(R Z191 u66 66),(R Z191 u66 66)⟩,Z970,Z1766,(R u125 (R u117 Z2735 117) 125)⟩,⟨⟨Z395,Z3947,Z395,Z395⟩,(R (R Z1180 u95 95) u119 119),Z1980,(R Z3096 u59 59)⟩,⟨⟨Z588,(R Z4022 u103 103),Z588,Z588⟩,(R u82 Z1325 82),Z2205,Z3467⟩,⟨⟨Z781,(R Z4106 u103 103),Z781,Z781⟩,Z1455,(R u63 Z2399 63),Z3683⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3895,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1021,(R u98 Z1826 98),(R u63 Z2824 63)⟩,⟨⟨(R u1 Z424 1),(R (R Z3965 u79 79) u93 93),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1201,Z2034,(R Z3200 u61 61)⟩,⟨⟨Z614,(R Z4040 u109 109),Z614,Z614⟩,Z1381,Z2239,Z3536⟩,⟨⟨Z803,(R (R Z4124 u109 109) u112 112),Z803,Z803⟩,Z1515,(R u34 (R u18 Z2551 18) 34),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3789,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z902 82),(R Z4148 u121 121),(R u82 Z902 82),(R u82 Z902 82)⟩,Z1644,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z309,(R Z3917 u126 126),Z309,Z309⟩,(R u82 Z1103 82),(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z512,Z3987,Z512,Z512⟩,Z1231,Z2117,Z3325⟩,⟨⟨Z674,(R Z4063 u93 93),Z674,Z674⟩,Z1412,(R Z2297 u61 61),Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3837,(R u65 Z128 65),(R u65 Z128 65)⟩,Z941,(R u98 Z1736 98),Z2680⟩,⟨⟨Z353,Z3934,Z353,Z353⟩,Z1142,Z1955,Z2991⟩,⟨⟨Z542,Z4009,Z542,Z542⟩,Z1288,(R u98 Z2160 98),Z3432⟩,⟨⟨Z726,(R Z4083 u109 109),Z726,Z726⟩,Z1433,Z2354,Z3633⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3874,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z983 18),Z1792,Z2753⟩,⟨⟨Z402,(R Z3952 u112 112),Z402,Z402⟩,Z1185,Z2011,Z3117⟩,⟨⟨Z595,Z4026,Z595,Z595⟩,(R u82 Z1332 82),(R (R Z2221 u111 111) u123 123),Z3488⟩,⟨⟨Z785,(R (R Z4111 u103 103) u121 121),Z785,Z785⟩,(R (R Z1470 u31 31) u61 61),Z2448,Z3697⟩⟩,⟨⟨⟨Z262,Z3899,Z262,Z262⟩,(R Z1046 u53 53),(R u98 Z1836 98),Z2862⟩,⟨⟨(R u65 Z440 65),(R Z3970 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1211,(R (R Z2059 u103 103) u112 112),(R u63 (R (R (R Z3247 u31 31) u59 59) u61 61) 63)⟩,⟨⟨Z618,Z4044,Z618,Z618⟩,(R Z1391 u123 123),Z2243,Z3543⟩,⟨⟨Z820,(R Z4129 u109 109),Z820,Z820⟩,Z1538,(R u98 (R u82 Z2577 82) 98),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z909 82),(R Z4152 u126 126),(R u82 Z909 82),(R u82 Z909 82)⟩,(R (R Z1654 u95 95) u128 128),Z2647⟩,⟨⟨Z316,Z3921,Z316,Z316⟩,(R u82 Z1114 82),(R u34 Z1918 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z519,(R Z3994 u103 103),Z519,Z519⟩,Z1239,(R u34 Z2126 34),Z3335⟩,⟨⟨Z703,Z4068,Z703,Z703⟩,Z1418,Z2329,Z3596⟩⟩,⟨⟨⟨Z159,Z3848,Z159,Z159⟩,Z952,(R u98 Z1742 98),Z2690⟩,⟨⟨Z382,(R Z3939 u126 126),Z382,Z382⟩,(R Z1153 u31 31),Z1964,Z3071⟩,⟨⟨Z554,Z4013,Z554,Z554⟩,(R u18 Z1299 18),Z2172,Z3452⟩,⟨⟨(R Z747 u31 31),Z4091,(R Z747 u31 31),(R Z747 u31 31)⟩,Z1439,Z2384,Z3641⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3879,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z999 82),(R u34 Z1800 34),(R Z2778 u53 53)⟩,⟨⟨Z406,Z3957,Z406,Z406⟩,Z1189,Z2019,(R Z3121 u123 123)⟩,⟨⟨Z601,(R Z4031 u121 121),Z601,Z601⟩,Z1343,Z2226,Z3495⟩,⟨⟨Z791,(R Z4115 u112 112),Z791,Z791⟩,Z1501,Z2458,Z3719⟩⟩,⟨⟨⟨Z277,Z3903,Z277,Z277⟩,(R u117 Z1059 117),(R u98 Z1840 98),Z2869⟩,⟨⟨(R u65 Z447 65),(R Z3974 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1215,Z2065,(R u63 Z3268 63)⟩,⟨⟨Z630,(R Z4049 u126 126),Z630,Z630⟩,Z1395,Z2253,Z3560⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z4133 u112 112),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R (R Z1550 u93 93) u126 126),Z2594,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z4157 u126 126),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R Z1658 u128 128),Z2655⟩,⟨⟨Z320,Z3925,Z320,Z320⟩,Z1126,(R u98 Z1936 98),Z2966⟩,⟨⟨Z528,(R Z3998 u109 109),Z528,Z528⟩,Z1251,(R u34 Z2135 34),Z3375⟩,⟨⟨Z717,Z4072,Z717,Z717⟩,Z1424,Z2333,Z3613⟩⟩,⟨⟨⟨Z184,Z3859,Z184,Z184⟩,Z963,Z1752,Z2697⟩,⟨⟨Z389,Z3943,Z389,Z389⟩,(R Z1176 u95 95),Z1971,Z3091⟩,⟨⟨(R Z564 u79 79),Z4017,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u82 Z1316 82),(R Z2193 u59 59),Z3462⟩,⟨⟨Z777,(R Z4101 u126 126),Z777,Z777⟩,Z1444,(R u63 Z2392 63),Z3665⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3883,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1009 82),(R u34 Z1811 34),(R u63 Z2811 63)⟩,⟨⟨(R u1 Z417 1),(R Z3961 u79 79),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1196,Z2026,Z3196⟩,⟨⟨Z610,Z4035,Z610,Z610⟩,(R (R Z1366 u31 31) u59 59),Z2231,Z3505⟩,⟨⟨Z795,Z4120,Z795,Z795⟩,Z1507,(R Z2511 u53 53),Z3725⟩⟩,⟨⟨⟨Z287,(R Z3908 u109 109),Z287,Z287⟩,(R u18 Z1077 18),Z1854,Z2880⟩,⟨⟨Z459,(R Z3979 u79 79),Z459,Z459⟩,Z1222,Z2077,(R u63 Z3272 63)⟩,⟨⟨Z634,(R Z4054 u93 93),Z634,Z634⟩,Z1401,Z2265,Z3574⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z4138 u112 112) u121 121),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1618,Z2604,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z894 18),Z4145,(R u18 Z894 18),(R u18 Z894 18)⟩,(R Z1630 u31 31),Z2623⟩,⟨⟨Z302,Z3914,Z302,Z302⟩,(R u18 Z1089 18),(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z498,Z3984,Z498,Z498⟩,Z1227,Z2094,Z3319⟩,⟨⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R Z4059 u93 93),(R (R (R Z668 u79 79) u93 93) u109 109),(R (R (R Z668 u79 79) u93 93) u109 109)⟩,Z1407,Z2281,Z3582⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3832,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z935,(R (R Z4166 u121 121) u126 126),Z935,Z935⟩,(R u34 Z1719 34),Z2671⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z3931 u112 112),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1135,(R u98 Z1948 98),Z2977⟩,⟨⟨Z534,Z4004,Z534,Z534⟩,(R Z1282 u93 93),(R u98 Z2152 98),Z3417⟩,⟨⟨Z722,(R Z4078 u126 126),Z722,Z722⟩,Z1429,Z2345,Z3619⟩⟩,⟨⟨⟨Z194,Z3866,Z194,Z194⟩,(R u18 Z971 18),Z1769,(R u125 (R u117 Z2743 117) 125)⟩,⟨⟨Z399,(R Z3949 u103 103),Z399,Z399⟩,(R (R Z1181 u95 95) u119 119),Z1982,Z3111⟩,⟨⟨Z590,Z4023,Z590,Z590⟩,(R u82 Z1328 82),(R (R Z2217 u111 111) u123 123),Z3469⟩,⟨⟨Z782,(R Z4107 u103 103),Z782,Z782⟩,Z1464,(R u63 Z2401 63),Z3684⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3896,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1023,(R u98 Z1827 98),(R u63 Z2826 63)⟩,⟨⟨(R u1 Z426 1),(R Z3966 u79 79),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1202,Z2053,(R Z3201 u61 61)⟩,⟨⟨Z615,(R Z4041 u112 112),Z615,Z615⟩,(R Z1388 u95 95),Z2240,Z3539⟩,⟨⟨Z814,(R Z4125 u109 109),Z814,Z814⟩,Z1516,(R u34 (R u18 Z2557 18) 34),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3792,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z903 82),Z4149,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1646,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z310,Z3918,Z310,Z310⟩,(R u82 Z1107 82),(R u34 Z1911 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z513,Z3988,Z513,Z513⟩,Z1234,(R u34 Z2119 34),Z3327⟩,⟨⟨Z675,(R (R Z4064 u93 93) u126 126),Z675,Z675⟩,Z1413,(R Z2299 u61 61),Z3591⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3839,(R u65 Z129 65),(R u65 Z129 65)⟩,Z948,(R u98 Z1737 98),Z2681⟩,⟨⟨Z363,Z3936,Z363,Z363⟩,Z1145,Z1959,Z3007⟩,⟨⟨Z546,Z4010,Z546,Z546⟩,(R u18 Z1290 18),(R u98 Z2161 98),Z3437⟩,⟨⟨Z729,(R Z4085 u112 112),Z729,Z729⟩,Z1436,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3635⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3875,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z985 18),(R (R Z1794 u97 97) u103 103),Z2767⟩,⟨⟨Z403,Z3953,Z403,Z403⟩,Z1186,Z2013,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z598,Z4027,Z598,Z598⟩,(R u82 Z1334 82),(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨⟨Z786,(R Z4112 u103 103),Z786,Z786⟩,(R (R Z1471 u31 31) u61 61),Z2450,Z3706⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3900,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1048 u53 53),(R u98 Z1837 98),Z2863⟩,⟨⟨(R u65 Z441 65),(R (R Z3971 u79 79) u109 109),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1212,(R (R Z2061 u103 103) u112 112),(R u63 Z3265 63)⟩,⟨⟨Z621,Z4046,Z621,Z621⟩,(R (R Z1392 u95 95) u123 123),Z2247,Z3545⟩,⟨⟨(R (R Z825 u79 79) u112 112),(R (R Z4130 u109 109) u121 121),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,Z1540,(R u98 (R u82 Z2583 82) 98),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z910 82),Z4154,(R u82 Z910 82),(R u82 Z910 82)⟩,(R (R Z1655 u95 95) u128 128),Z2652⟩,⟨⟨Z317,Z3922,Z317,Z317⟩,(R u82 Z1115 82),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z522,Z3995,Z522,Z522⟩,Z1242,(R u34 Z2128 34),Z3337⟩,⟨⟨Z707,(R Z4069 u109 109),Z707,Z707⟩,Z1420,Z2330,Z3598⟩⟩,⟨⟨⟨Z172,Z3849,Z172,Z172⟩,Z960,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2691⟩,⟨⟨Z385,(R Z3940 u79 79),Z385,Z385⟩,(R Z1154 u31 31),Z1965,Z3085⟩,⟨⟨Z558,Z4014,Z558,Z558⟩,(R u18 Z1303 18),Z2174,Z3456⟩,⟨⟨(R Z748 u31 31),Z4095,(R Z748 u31 31),(R Z748 u31 31)⟩,Z1440,(R u63 Z2385 63),Z3651⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3880,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1000 82),(R u34 Z1801 34),(R u117 Z2782 117)⟩,⟨⟨(R u1 Z408 1),(R Z3958 u121 121),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1190,Z2020,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z605,Z4032,Z605,Z605⟩,Z1344,Z2228,Z3496⟩,⟨⟨Z792,Z4116,Z792,Z792⟩,Z1502,Z2459,Z3721⟩⟩,⟨⟨⟨Z281,Z3904,Z281,Z281⟩,(R u117 Z1065 117),(R u98 Z1841 98),Z2871⟩,⟨⟨(R u65 Z449 65),(R Z3975 u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1216,Z2067,(R u63 Z3269 63)⟩,⟨⟨Z631,(R Z4050 u93 93),Z631,Z631⟩,Z1398,Z2257,Z3561⟩,⟨⟨(R u18 (R u1 Z836 1) 18),(R Z4134 u112 112),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R (R Z1551 u93 93) u126 126),Z2595,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3826,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z917,(R Z4162 u121 121),Z917,Z917⟩,(R u34 (R u1 Z1663 1) 34),Z2656⟩,⟨⟨Z323,Z3926,Z323,Z323⟩,Z1129,(R u98 Z1938 98),Z2968⟩,⟨⟨Z529,(R Z3999 u112 112),Z529,Z529⟩,Z1254,(R u34 Z2137 34),Z3380⟩,⟨⟨Z718,Z4073,Z718,Z718⟩,Z1425,Z2335,Z3614⟩⟩,⟨⟨⟨Z185,Z3860,Z185,Z185⟩,Z964,Z1754,Z2699⟩,⟨⟨Z391,Z3944,Z391,Z391⟩,(R (R Z1177 u95 95) u119 119),Z1974,(R Z3092 u59 59)⟩,⟨⟨Z565,(R Z4018 u93 93),Z565,Z565⟩,(R u82 Z1319 82),(R Z2195 u59 59),Z3463⟩,⟨⟨Z778,(R Z4103 u103 103),Z778,Z778⟩,Z1446,(R u63 Z2394 63),Z3668⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3884,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1010 82),(R u34 Z1812 34),(R u63 Z2814 63)⟩,⟨⟨(R u1 Z420 1),(R Z3962 u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1197,Z2028,Z3197⟩,⟨⟨Z611,Z4036,Z611,Z611⟩,(R (R Z1367 u31 31) u59 59),Z2233,Z3521⟩,⟨⟨Z796,(R Z4121 u121 121),Z796,Z796⟩,Z1509,(R Z2513 u53 53),Z3726⟩⟩,⟨⟨⟨Z288,(R Z3909 u112 112),Z288,Z288⟩,(R u18 Z1081 18),Z1867,Z2881⟩,⟨⟨(R Z483 u2 2),(R (R Z3980 u79 79) u126 126),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1223,Z2080,(R u63 Z3273 63)⟩,⟨⟨Z637,(R (R Z4055 u93 93) u109 109),Z637,Z637⟩,Z1402,Z2269,Z3575⟩,⟨⟨(R u82 (R u65 Z862 65) 82),(R Z4139 u112 112),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1620,(R Z2615 u59 59),Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z4146,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R Z1631 u31 31),Z2624⟩,⟨⟨Z305,(R Z3915 u121 121),Z305,Z305⟩,(R u18 Z1094 18),Z1905,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z501,(R Z3985 u93 93),Z501,Z501⟩,Z1228,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3321⟩,⟨⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R Z4061 u93 93),(R (R (R Z670 u79 79) u93 93) u109 109),(R (R (R Z670 u79 79) u93 93) u109 109)⟩,Z1410,Z2283,Z3586⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,(R Z4167 u126 126),Z936,Z936⟩,(R u34 (R Z1729 u2 2) 34),Z2678⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3932,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1139,(R u98 Z1949 98),Z2978⟩,⟨⟨Z536,Z4005,Z536,Z536⟩,(R (R Z1286 u93 93) u121 121),(R u98 Z2154 98),Z3424⟩,⟨⟨Z723,(R Z4079 u103 103),Z723,Z723⟩,Z1430,Z2348,Z3620⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z972 18),Z1780,(R u125 (R u117 Z2744 117) 125)⟩,⟨⟨Z400,Z3950,Z400,Z400⟩,Z1182,Z1983,Z3112⟩,⟨⟨Z593,(R Z4024 u109 109),Z593,Z593⟩,(R u82 Z1329 82),(R Z2218 u111 111),Z3471⟩,⟨⟨Z783,(R Z4108 u103 103),Z783,Z783⟩,(R Z1468 u31 31),(R u63 Z2402 63),Z3686⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3897 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1025,(R u98 Z1828 98),Z2859⟩,⟨⟨(R u65 Z434 65),(R Z3967 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1205,Z2056,(R u63 Z3234 63)⟩,⟨⟨Z616,Z4042,Z616,Z616⟩,(R (R Z1389 u95 95) u123 123),Z2241,Z3540⟩,⟨⟨Z815,(R Z4126 u109 109),Z815,Z815⟩,Z1525,(R u34 (R u18 Z2560 18) 34),Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3794,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u82 Z906 82),Z4150,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1649,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z314,(R Z3919 u79 79),Z314,Z314⟩,(R u82 Z1109 82),(R u34 Z1916 34),Z2922⟩,⟨⟨Z517,Z3991,Z517,Z517⟩,Z1235,(R u34 Z2122 34),Z3328⟩,⟨⟨Z694,Z4065,Z694,Z694⟩,Z1414,(R Z2300 u61 61),Z3593⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3840,(R u65 Z130 65),(R u65 Z130 65)⟩,Z950,(R u98 Z1739 98),Z2682⟩,⟨⟨Z377,(R Z3937 u121 121),Z377,Z377⟩,Z1148,Z1961,(R (R Z3012 u121 121) u126 126)⟩,⟨⟨Z547,(R Z4011 u121 121),Z547,Z547⟩,(R u18 Z1293 18),(R u98 Z2163 98),Z3439⟩,⟨⟨Z735,Z4087,Z735,Z735⟩,Z1437,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3637⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3876,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z997 82),(R (R Z1795 u97 97) u103 103),Z2768⟩,⟨⟨Z404,Z3954,Z404,Z404⟩,Z1187,Z2016,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z599,Z4028,Z599,Z599⟩,Z1337,Z2223,Z3491⟩,⟨⟨Z787,(R (R Z4113 u103 103) u126 126),Z787,Z787⟩,(R (R Z1473 u31 31) u61 61),Z2453,Z3716⟩⟩,⟨⟨⟨Z275,Z3901,Z275,Z275⟩,Z1052,(R u98 Z1838 98),Z2865⟩,⟨⟨(R u65 Z443 65),(R (R Z3972 u79 79) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1213,(R (R Z2062 u103 103) u112 112),(R u63 Z3266 63)⟩,⟨⟨Z622,(R Z4047 u121 121),Z622,Z622⟩,(R (R Z1393 u95 95) u123 123),Z2249,Z3546⟩,⟨⟨(R (R Z828 u79 79) u112 112),(R Z4131 u109 109),(R (R Z828 u79 79) u112 112),(R (R Z828 u79 79) u112 112)⟩,(R (R Z1548 u93 93) u126 126),(R u98 (R u82 Z2586 82) 98),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z912 82),(R Z4155 u121 121),(R u82 Z912 82),(R u82 Z912 82)⟩,(R (R Z1656 u95 95) u128 128),Z2653⟩,⟨⟨Z318,Z3923,Z318,Z318⟩,(R u82 Z1119 82),(R u34 Z1924 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z524,Z3996,Z524,Z524⟩,Z1247,(R u34 Z2131 34),Z3339⟩,⟨⟨Z714,(R Z4070 u112 112),Z714,Z714⟩,Z1421,Z2331,Z3602⟩⟩,⟨⟨⟨Z175,Z3854,Z175,Z175⟩,Z961,Z1746,Z2692⟩,⟨⟨Z387,Z3941,Z387,Z387⟩,(R Z1155 u31 31),Z1968,Z3086⟩,⟨⟨(R Z559 u79 79),(R Z4015 u126 126),(R Z559 u79 79),(R Z559 u79 79)⟩,(R u18 Z1306 18),Z2185,Z3458⟩,⟨⟨(R Z749 u31 31),(R Z4097 u121 121),(R Z749 u31 31),(R Z749 u31 31)⟩,Z1441,(R u63 Z2388 63),Z3661⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3881,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1007 82),(R u34 Z1803 34),(R u117 Z2783 117)⟩,⟨⟨(R u1 Z411 1),Z3959,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1191,Z2021,Z3194⟩,⟨⟨Z606,(R Z4033 u126 126),Z606,Z606⟩,(R (R Z1363 u31 31) u59 59),Z2229,Z3498⟩,⟨⟨Z793,Z4117,Z793,Z793⟩,Z1503,Z2460,Z3722⟩⟩,⟨⟨⟨Z282,(R Z3906 u103 103),Z282,Z282⟩,(R Z1070 u93 93),Z1850,Z2875⟩,⟨⟨(R u65 Z450 65),(R Z3977 u79 79),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1217,Z2070,(R u63 Z3270 63)⟩,⟨⟨Z632,(R Z4051 u93 93),Z632,Z632⟩,Z1399,Z2258,Z3566⟩,⟨⟨(R u18 (R u1 Z838 1) 18),(R Z4135 u112 112),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1606,Z2598,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3829,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z922,Z4163,Z922,Z922⟩,(R u34 (R u1 Z1666 1) 34),Z2664⟩,⟨⟨Z329,(R Z3928 u103 103),Z329,Z329⟩,Z1130,(R u98 Z1942 98),Z2969⟩,⟨⟨Z530,(R Z4000 u112 112),Z530,Z530⟩,Z1259,(R u98 Z2145 98),Z3385⟩,⟨⟨Z719,Z4075,Z719,Z719⟩,Z1426,Z2339,Z3615⟩⟩,⟨⟨⟨Z186,Z3861,Z186,Z186⟩,Z966,Z1763,(R u125 (R u117 Z2731 117) 125)⟩,⟨⟨Z392,(R Z3945 u93 93),Z392,Z392⟩,(R Z1178 u119 119),Z1977,(R Z3093 u59 59)⟩,⟨⟨Z571,Z4019,Z571,Z571⟩,(R u82 Z1322 82),(R Z2196 u59 59),Z3464⟩,⟨⟨Z779,(R (R Z4104 u103 103) u109 109),Z779,Z779⟩,Z1452,(R u63 Z2396 63),Z3670⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3885,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1011 82),(R u34 Z1813 34),(R u63 Z2815 63)⟩,⟨⟨(R u1 Z421 1),(R Z3963 u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1199,Z2029,(R Z3198 u61 61)⟩,⟨⟨Z612,(R Z4038 u103 103),Z612,Z612⟩,Z1370,Z2235,Z3524⟩,⟨⟨Z797,Z4122,Z797,Z797⟩,Z1510,(R (R Z2538 u97 97) u121 121),Z3733⟩⟩,⟨⟨⟨Z293,Z3910,Z293,Z293⟩,(R u18 Z1082 18),(R Z1875 u53 53),Z2883⟩,⟨⟨(R Z484 u2 2),Z3981,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1224,Z2083,(R u63 Z3274 63)⟩,⟨⟨Z638,(R (R Z4056 u93 93) u112 112),Z638,Z638⟩,Z1403,(R Z2270 u112 112),Z3577⟩,⟨⟨(R u82 (R u65 Z864 65) 82),(R (R Z4140 u112 112) u126 126),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1623,(R Z2616 u59 59),Z3767⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
