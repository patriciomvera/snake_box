import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2514833 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 33539064422427) (lf 1859683) (lf 3408215)) (node (lf 5838659603) (lf 56630687948871) (lf 68727060930637) (lf 1294492)) (node (lf 127005875364007) (lf 113813011087502) (lf 136905641320661) (lf 15369355310)) (node (lf 62125695688745) (lf 1777753) (lf 1056887) (lf 131955220676686))) (node (node (lf 13355835527) (lf 106115557187741) (lf 1941733) (lf 3408231)) (node (lf 50031738707987) (lf 14027399367) (lf 7584211047) (lf 15704752234)) (node (lf 15637749897) (lf 63228026216531) (lf 7986896999) (lf 136351656640566)) (node (lf 133602810945683) (lf 1117015867454554312) (lf 3293443) (lf 1876192))) (node (node (lf 13624270987) (lf 1581215) (lf 66527500754985) (lf 3375473)) (node (lf 846763051944411276) (lf 113813212455051) (lf 132507057856721) (lf 1835166)) (node (lf 8633859947400709554314) (lf 7852466261) (lf 136905574121688) (lf 13825998926)) (node (lf 16443220149) (lf 120410617757850) (lf 3359023) (lf 133056342933606))) (node (node (lf 113811198828687) (lf 1630403) (lf 9150666052578913616040) (lf 3424633)) (node (lf 10773348927599370633250) (lf 14832771277) (lf 134706483585203) (lf 13825761358)) (node (lf 1433647) (lf 52232641470535) (lf 2072701) (lf 1835203)) (node (lf 100617327796375) (lf 139103053717661) (lf 3326269) (lf 100617327796375)))) (node (node (node (lf 1597575) (lf 11585104749883086422042) (lf 106994141370980030466244642) (lf 3539287)) (node (lf 47832446984199) (lf 127008023060679) (lf 132507057873101) (lf 12215091254)) (node (lf 8486322024707295297670) (lf 7583965263) (lf 134706483601589) (lf 102266795671606)) (node (lf 132503030849705) (lf 8120901717) (lf 1007727) (lf 15369683030))) (node (node (lf 7305658333200028598407) (lf 139100906021037) (lf 108203214782563847118798918) (lf 3539303)) (node (lf 120407060603027) (lf 15638077641) (lf 7449960527) (lf 16912711804)) (node (lf 32438747488267) (lf 133605361361107) (lf 7986798647) (lf 113262180548666)) (node (lf 6863008549520194945170) (lf 104576584825608357357961290) (lf 3449251) (lf 16242180210))) (node (node (lf 112711552966797) (lf 1499311) (lf 136905372803303) (lf 3539313)) (node (lf 8117414155484147122316) (lf 129207314800843) (lf 132506990739664) (lf 15704768618)) (node (lf 7315267629) (lf 14295916693) (lf 136904768684216) (lf 1572965)) (node (lf 31339772796967) (lf 139103322218715) (lf 3506479) (lf 133056611369066))) (node (node (lf 3422740499) (lf 11953940565911115726914) (lf 109412288176133265261412394) (lf 3187075)) (node (lf 1876137) (lf 1695823) (lf 134156727763122) (lf 1835171)) (node (lf 11142328842320922066958) (lf 103367511432038939215052822) (lf 114852675792889672658419804) (lf 15436636262)) (node (lf 3825655861) (lf 9298154428528259072156) (lf 3227973) (lf 3825655861)))) (node (node (node (lf 1335443) (lf 12550824107) (lf 8929278099347788546210) (lf 3490139)) (node (lf 118208171532423) (lf 118211393151111) (lf 130307900154029) (lf 1597596)) (node (lf 7046897705) (lf 132505178595529) (lf 9298276040563618513076) (lf 117659958689846)) (node (lf 1080961229026328744) (lf 123709622509769) (lf 909407) (lf 14630559834))) (node (node (lf 5033385995) (lf 106115557073053) (lf 128108608643271) (lf 3441003)) (node (lf 120407194820755) (lf 50033081294923) (lf 7449731119) (lf 12215107638)) (node (lf 90068884532266470469812234) (lf 120410953375891) (lf 113643749955258445950943320) (lf 126456320278586)) (node (lf 4094107701) (lf 121510733439179) (lf 3383707) (lf 15705350250))) (node (node (lf 5301723143) (lf 12953559225) (lf 136904835915945) (lf 3506547)) (node (lf 10671579279) (lf 8043708269824413548682) (lf 1085497268139327664) (lf 16912728188)) (node (lf 12684992683) (lf 16443482325) (lf 8389615707) (lf 16107700336)) (node (lf 11437512780695877238806) (lf 139103053766861) (lf 3424567) (lf 136355548954736))) (node (node (lf 12013723795) (lf 1679561) (lf 129758144512202) (lf 3441021)) (node (lf 1026919682631073954) (lf 100949364644899552838074382) (lf 2007157) (lf 15704809578)) (node (lf 11879702695) (lf 119311441649815) (lf 139104664527069) (lf 16241942642)) (node (lf 136901614297269) (lf 6376054863) (lf 3293515) (lf 136901614297269)))) (node (node (node (lf 4764852231) (lf 1548349) (lf 893029) (lf 3162467)) (node (lf 963870385950048390) (lf 8486430125394151096454) (lf 8855504637150434525356) (lf 1835164)) (node (lf 15637749927) (lf 1008921229322191048) (lf 8121147507) (lf 126456051843126)) (node (lf 32439284424723) (lf 136904298930377) (lf 8658034801) (lf 131956025983066))) (node (node (lf 11476770955) (lf 7084401006900703232156) (lf 127558852591782) (lf 3178861)) (node (lf 6862900449933387776138) (lf 99740291179273090748661770) (lf 111225898279995991999184976) (lf 1597598)) (node (lf 129205167055019) (lf 8929188018558074372242) (lf 136905641238745) (lf 136351925076026)) (node (lf 12148170901) (lf 990912328639266970) (lf 3309861) (lf 16644874360))) (node (node (lf 113811198697611) (lf 106115490054320) (lf 136904835670185) (lf 3342709)) (node (lf 1368227) (lf 7315497035) (lf 111830139851395719213367346) (lf 1572899)) (node (lf 15906250925) (lf 1761367) (lf 8255332411) (lf 13826023502)) (node (lf 12416639143) (lf 123709890928797) (lf 3391803) (lf 138555109113976))) (node (node (lf 14161436819) (lf 1876173) (lf 1062978719843958954) (lf 3441023)) (node (lf 56628540203047) (lf 114363102478534) (lf 68727597867061) (lf 16912769148)) (node (lf 11745419407) (lf 118761685926038) (lf 139104597409980) (lf 15034073166)) (node (lf 136902151184553) (lf 15101296856) (lf 3440975) (lf 136902151184553))))) (node (node (node (node (lf 1138823) (lf 11585104750433446281258) (lf 63229100089443) (lf 3424599)) (node (lf 5838659591) (lf 56630151012359) (lf 68727060930605) (lf 1277987)) (node (lf 127005338427527) (lf 1712209) (lf 136905641320629) (lf 126455514972206)) (node (lf 7583703087) (lf 66526426882133) (lf 1056879) (lf 136353267253326))) (node (node (lf 11208417415) (lf 139101174472891) (lf 2007269) (lf 3424615)) (node (lf 50031738707979) (lf 14564270279) (lf 7584211023) (lf 16107405424)) (node (lf 1400875) (lf 120410953392339) (lf 7986896983) (lf 138550679928886)) (node (lf 133603213631667) (lf 1794139) (lf 3326211) (lf 15436873830))) (node (node (lf 11476885643) (lf 1532087) (lf 66528037642313) (lf 3441009)) (node (lf 990878240020267148) (lf 129207314784459) (lf 132507057856689) (lf 1294437)) (node (lf 8633913991695749628042) (lf 14564368595) (lf 136905574121656) (lf 14362869846)) (node (lf 16443154581) (lf 1810525) (lf 3408175) (lf 136354877866086))) (node (node (lf 783713206178758790) (lf 1663171) (lf 1925227) (lf 3449251)) (node (lf 1417379) (lf 15906513101) (lf 133605898215603) (lf 14362632278)) (node (lf 11142328842871013457958) (lf 47834326425623) (lf 70926889558125) (lf 1876035)) (node (lf 12282290327) (lf 139103053652125) (lf 3350935) (lf 12282290327)))) (node (node (node (lf 1204363) (lf 12685107379) (lf 133606435250403) (lf 3359067)) (node (lf 100615985488019) (lf 118210990497927) (lf 132507057873069) (lf 12483526714)) (node (lf 1384489) (lf 123709085573325) (lf 139104933028053) (lf 12886392886)) (node (lf 132504104607919) (lf 8120901705) (lf 1007711) (lf 133055269191766))) (node (node (lf 13423149193) (lf 139100906021021) (lf 108203214782563847118798886) (lf 3309929)) (node (lf 102814874558603) (lf 15638143177) (lf 7449960495) (lf 1294371)) (node (lf 58827831894059) (lf 120410819158163) (lf 7986667575) (lf 119859250413626)) (node (lf 8929061901273753084066) (lf 104576584825608357357961242) (lf 3482023) (lf 16644833400))) (node (node (lf 112161729912970) (lf 1499295) (lf 132506789404873) (lf 3359091)) (node (lf 990895282651824268) (lf 120410416439435) (lf 132506990739632) (lf 16107421808)) (node (lf 7315365933) (lf 14832836821) (lf 1121530463204868280) (lf 1876160)) (node (lf 11437512781245968695334) (lf 123709890977949) (lf 3522863) (lf 136355146301546))) (node (node (lf 12013707411) (lf 1646787) (lf 109412288176132714901618730) (lf 3375485)) (node (lf 1482925) (lf 100949364644900102929465414) (lf 1099011914909499570) (lf 1335397)) (node (lf 97318524510375) (lf 103367511432038389123694614) (lf 114852675792889672658419772) (lf 15705071722)) (node (lf 66524279136309) (lf 9298167940976408625308) (lf 3293509) (lf 66524279136309)))) (node (node (node (lf 1597587) (lf 12550824091) (lf 1876069) (lf 3539291)) (node (lf 118209782210711) (lf 127007486173319) (lf 139104396091597) (lf 13825704014)) (node (lf 11879653543) (lf 132506252353743) (lf 9150688575524852891828) (lf 119858981978166)) (node (lf 1466419) (lf 136904298930391) (lf 14093889000144529899614) (lf 15369715802))) (node (node (lf 5033517067) (lf 139101174472877) (lf 127558852821190) (lf 3457387)) (node (lf 120407194820747) (lf 58829174317131) (lf 1974385) (lf 12483543098)) (node (lf 129204361732267) (lf 133605092909203) (lf 113643749955258445950943288) (lf 128655343566906)) (node (lf 7852204085) (lf 121510733439131) (lf 3244315) (lf 16107044965))) (node (node (lf 5301985295) (lf 12953559217) (lf 136905372803273) (lf 3539315)) (node (lf 87421510402190) (lf 8634004080183119200394) (lf 1990771) (lf 11678277678)) (node (lf 11611234445) (lf 14832803989) (lf 8389615675) (lf 16241918066)) (node (lf 12416639155) (lf 121510733389981) (lf 3473719) (lf 138554572243056))) (node (node (lf 14161207443) (lf 1745097) (lf 129758144512170) (lf 3359103)) (node (lf 1368103) (lf 114912858300615) (lf 68727597867123) (lf 16107044899)) (node (lf 97318524477583) (lf 118211661586583) (lf 139104664527037) (lf 16644595832)) (node (lf 136902151184567) (lf 123709890961617) (lf 3342667) (lf 136902151184567)))) (node (node (node (lf 4764917767) (lf 68723570860085) (lf 958565) (lf 3309923)) (node (lf 963870386419851398) (lf 8486466154191170060422) (lf 9298226494919463764140) (lf 1278053)) (node (lf 12416589993) (lf 1080978823360118984) (lf 8121147495) (lf 128655075131446)) (node (lf 63225878470707) (lf 9150593986187843240136) (lf 3162371) (lf 133055537627226))) (node (node (lf 13624254603) (lf 1581243) (lf 127008761233574) (lf 3244397)) (node (lf 8043492070650799079562) (lf 99740291233316286277107722) (lf 111225898279995991999184944) (lf 13825720398)) (node (lf 129204361715851) (lf 8929206032956583854226) (lf 136905641238713) (lf 138550948364346)) (node (lf 16443154611) (lf 120960977617050) (lf 3326245) (lf 16913309820))) (node (node (lf 96217938911367) (lf 1597507) (lf 9150666052579048063144) (lf 3252619)) (node (lf 1400995) (lf 14027432139) (lf 111830139851395719213236274) (lf 1573027)) (node (lf 12684992653) (lf 52232775721043) (lf 8255266907) (lf 14362894422)) (node (lf 101717107859607) (lf 139103322218701) (lf 3440955) (lf 101717107859607))) (node (node (lf 116560313360530) (lf 1876181) (lf 129207784521898) (lf 3473791)) (node (lf 127005338443943) (lf 936862535504150670) (lf 112434676543674628493180980) (lf 12886327342)) (node (lf 1450033) (lf 972895731106496662) (lf 139104597278908) (lf 15369617486)) (node (lf 864792845495992488) (lf 15101296848) (lf 3457359) (lf 864792845495992488))))) (node (node (node (node (lf 1204359) (lf 11585104750433446281242) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 5838921751) (lf 118211393167559) (lf 110016824881924623227781164) (lf 1335452)) (node (lf 127005875298439) (lf 62127843434573) (lf 139104664576213) (lf 128654538260526)) (node (lf 7583703081) (lf 66526426882121) (lf 1056863) (lf 138552290541646))) (node (node (lf 13355901063) (lf 139100906021045) (lf 1892455) (lf 3457383)) (node (lf 1270046982567772170) (lf 15638012103) (lf 7584210991) (lf 16241623154)) (node (lf 32438747504683) (lf 133605092925651) (lf 7986896951) (lf 12886425658)) (node (lf 133602945163411) (lf 51133398278171) (lf 3350935) (lf 15705309290))) (node (node (lf 13624369291) (lf 1532079) (lf 66528037642281) (lf 3457393)) (node (lf 990895282651873428) (lf 120410282221707) (lf 132507057660081) (lf 1876126)) (node (lf 1417261) (lf 14832804051) (lf 136905573990584) (lf 14631305306)) (node (lf 9002857885867424759956) (lf 123709890978005) (lf 3440943) (lf 138553901154406))) (node (node (lf 927837190347636870) (lf 1728707) (lf 109412288176133265261609034) (lf 3473785)) (node (lf 1417385) (lf 15906611405) (lf 134156727894226) (lf 14630469667)) (node (lf 11142328842871013457934) (lf 103367511432038939215151174) (lf 68727329366077) (lf 1597541)) (node (lf 828762948696850582) (lf 9298167940976811344076) (lf 3547567) (lf 828762948696850582)))) (node (node (node (lf 1335435) (lf 103916399648939) (lf 8634112179769926238370) (lf 3391835)) (node (lf 118208171532435) (lf 127007083520135) (lf 139104127639757) (lf 1573020)) (node (lf 3825541159) (lf 132505178595533) (lf 139104933028021) (lf 13087719478)) (node (lf 132504104607917) (lf 123709622509781) (lf 974959) (lf 136353804124246))) (node (node (lf 2885804043) (lf 106115557138589) (lf 108203214782563847118569510) (lf 3359083)) (node (lf 120407060603019) (lf 8560262142083443769480) (lf 7449927759) (lf 1335454)) (node (lf 58827026554891) (lf 133604958691475) (lf 2039929) (lf 15033909306)) (node (lf 1482805) (lf 104576584825608357357895706) (lf 3514795) (lf 16913268860))) (node (node (lf 1171471) (lf 1433759) (lf 132506789404841) (lf 3391859)) (node (lf 87421577519247) (lf 129206509461643) (lf 132506990543024) (lf 16241639538)) (node (lf 90673421238059478307651596) (lf 16443449557) (lf 8389615731) (lf 15436611686)) (node (lf 11437512781245968695318) (lf 139103053766869) (lf 3359031) (lf 138554169589866))) (node (node (lf 14161191059) (lf 1679555) (lf 130307900334283) (lf 3391869)) (node (lf 1876141) (lf 100949364644900102929465358) (lf 1099011914909499570) (lf 1876131)) (node (lf 11879702699) (lf 119311441748167) (lf 114852675792889672658288700) (lf 16107044931)) (node (lf 66524279136297) (lf 6376087639) (lf 3342661) (lf 66524279136297)))) (node (node (node (lf 873787397950750854) (lf 102816351084699) (lf 827491) (lf 3318163)) (node (lf 819742003734659206) (lf 127008023044231) (lf 139104396091565) (lf 14362574934)) (node (lf 12416524455) (lf 132506252353741) (lf 9298262528114529304756) (lf 15033876534)) (node (lf 63225610018867) (lf 136903762043081) (lf 8658067577) (lf 126458467762266))) (node (node (lf 9597722763) (lf 139101174472861) (lf 127558852821158) (lf 3506539)) (node (lf 120409073901723) (lf 58829979639883) (lf 70926084186217) (lf 1573022)) (node (lf 129205167038635) (lf 133605361344659) (lf 113643749955258445950812216) (lf 131953878499386)) (node (lf 12416622771) (lf 120410684874907) (lf 3178789) (lf 16108003440))) (node (node (lf 43433863536651) (lf 12953526449) (lf 136905372803241) (lf 3277173)) (node (lf 352291) (lf 8634058123378647646346) (lf 63228563054643) (lf 12215148598)) (node (lf 15906218155) (lf 16443416725) (lf 8255332459) (lf 16644571256)) (node (lf 101717107957927) (lf 139103053766813) (lf 3506487) (lf 136355683172466))) (node (node (lf 12013756563) (lf 1876169) (lf 1062978719843958954) (lf 3383707)) (node (lf 30239724216359) (lf 114912858300559) (lf 66528306159669) (lf 16241680498)) (node (lf 11745452199) (lf 118761685926086) (lf 139104127525053) (lf 16913031292)) (node (lf 136901614297257) (lf 123709823844560) (lf 3359055) (lf 136901614297257)))) (node (node (node (lf 10134610055) (lf 68723570860077) (lf 1876195) (lf 3342691)) (node (lf 466967) (lf 1646665) (lf 9298240007367613317292) (lf 1876124)) (node (lf 15637815465) (lf 1728595) (lf 8121147479) (lf 131953610063926)) (node (lf 133602945179827) (lf 1008925627905638600) (lf 3187075) (lf 136354072559706))) (node (node (lf 10403045515) (lf 1581239) (lf 1908841) (lf 3342701)) (node (lf 8043618172539877081226) (lf 120410416455883) (lf 111225898279995991998988336) (lf 14362591318)) (node (lf 129205167022219) (lf 1744981) (lf 136905641107641) (lf 1572931)) (node (lf 12685090997) (lf 120960977551514) (lf 3162411) (lf 128658296356966))) (node (node (lf 113810124955783) (lf 614467) (lf 8855486620552901755048) (lf 3375481)) (node (lf 1466531) (lf 14832738507) (lf 111830139851395168316571698) (lf 1335363)) (node (lf 15906349229) (lf 52232775721031) (lf 8255266875) (lf 14630469699)) (node (lf 12282388647) (lf 123709890863261) (lf 3473723) (lf 12282388647))) (node (node (lf 1237015) (lf 1026937276964864194) (lf 1941613) (lf 3506559)) (node (lf 127005875314855) (lf 114363102478478) (lf 112434676557187076642734132) (lf 13087653934)) (node (lf 3288719405) (lf 118761685827734) (lf 139104060407996) (lf 126457662455886)) (node (lf 1531963) (lf 15101264080) (lf 3490127) (lf 1531963))))) (node (node (node (node (lf 1335431) (lf 11585104750433446215706) (lf 106994141352965631956762658) (lf 3490135)) (node (lf 47832446984211) (lf 127007486189767) (lf 139104396091627) (lf 11678220334)) (node (lf 6715398561535624495238) (lf 62127843434569) (lf 139104664576181) (lf 131953073193006)) (node (lf 132503030849709) (lf 8120901719) (lf 1007735) (lf 15034138710))) (node (node (lf 13356032135) (lf 103916399599773) (lf 57731273252903) (lf 3506535)) (node (lf 120407194837147) (lf 14564335817) (lf 7449960551) (lf 16644276344)) (node (lf 58827831877675) (lf 118211795902611) (lf 7986798679) (lf 13087752250)) (node (lf 133603213598867) (lf 51133398212635) (lf 3416479) (lf 16107962480))) (node (node (lf 13624500363) (lf 1532063) (lf 108807751488355205353373736) (lf 3482023)) (node (lf 990895282651873420) (lf 129206375243915) (lf 132506789224625) (lf 15436333158)) (node (lf 4094009387) (lf 16443416787) (lf 1121530463204868280) (lf 1835200)) (node (lf 1499191) (lf 123709890977997) (lf 3457327) (lf 131957099724906))) (node (node (lf 5435940877) (lf 1859779) (lf 109412288176133265261609002) (lf 3539321)) (node (lf 1482921) (lf 15906480269) (lf 134156727894194) (lf 14631067738)) (node (lf 11142328842871013425166) (lf 103367511432038939215151126) (lf 68727329235005) (lf 1876163)) (node (lf 1515577) (lf 8265136760400524181660) (lf 3178821) (lf 1515577)))) (node (node (node (lf 1597579) (lf 103916399648923) (lf 8929260084949279064226) (lf 3473755)) (node (lf 100615985488007) (lf 127008023109831) (lf 139104127639725) (lf 1278019)) (node (lf 7046832169) (lf 123709085573321) (lf 139104664330421) (lf 113261912113206)) (node (lf 132504104607913) (lf 136903762043093) (lf 974943) (lf 15034171482))) (node (node (lf 5033287691) (lf 139101174472885) (lf 108203214782563297027211302) (lf 3391851)) (node (lf 120409073885339) (lf 1663051) (lf 7449927727) (lf 11678236718)) (node (lf 90067113590792198824411146) (lf 133605361377491) (lf 66528306077753) (lf 15369453626)) (node (lf 4094074931) (lf 104576584825607806998102042) (lf 3547567) (lf 15436914790))) (node (node (lf 3154239499) (lf 864793395251757214) (lf 136904835915977) (lf 3424627)) (node (lf 10671579287) (lf 129207314768011) (lf 132506722107568) (lf 16644292728)) (node (lf 11879686315) (lf 14564368533) (lf 8389615723) (lf 15705047146)) (node (lf 11437512781245968597014) (lf 121510733455517) (lf 3408183) (lf 133057014022256))) (node (node (lf 10403111059) (lf 1745091) (lf 130307900137643) (lf 3416479)) (node (lf 1876149) (lf 100949364644900102929432590) (lf 133605831098546) (lf 15436374118)) (node (lf 97318524510351) (lf 119311441748119) (lf 114852675792889672121417788) (lf 16107724912)) (node (lf 8120639543) (lf 6376087631) (lf 3244363) (lf 8120639543)))) (node (node (node (lf 1543626759) (lf 846779546229620890) (lf 860261) (lf 3514795)) (node (lf 963870386419851410) (lf 7896134315035445444742) (lf 132507057627309) (lf 14631010394)) (node (lf 11342766217) (lf 132506252353737) (lf 9298276040562678857908) (lf 15369420854)) (node (lf 63225475784723) (lf 136904298930389) (lf 8658067569) (lf 128657491050586))) (node (node (lf 10403029131) (lf 139100905906333) (lf 1044962122311188646) (lf 3539307)) (node (lf 120409073868939) (lf 50033081278475) (lf 62129722695729) (lf 1294403)) (node (lf 129204227498123) (lf 8043744303020015894674) (lf 113643749955258445145505848) (lf 133053390143546)) (node (lf 12685058227) (lf 120960977617098) (lf 3260709) (lf 16242221170))) (node (node (lf 113810124955787) (lf 106115557171377) (lf 132506789159081) (lf 3309941)) (node (lf 811043) (lf 1679437) (lf 111830139851395719213367378) (lf 12483584058)) (node (lf 12685025453) (lf 9003002018649834406036) (lf 8255332443) (lf 16913006716)) (node (lf 101717107957911) (lf 139103322218709) (lf 3522871) (lf 138554706460786))) (node (node (lf 14161240211) (lf 1745101) (lf 129758144315562) (lf 3408255)) (node (lf 56628540153895) (lf 113813078204559) (lf 68727597867093) (lf 16644333688)) (node (lf 96218744414351) (lf 972895731106496662) (lf 139104597410012) (lf 119860592590926)) (node (lf 136902151184565) (lf 123709823844560) (lf 3408207) (lf 136902151184565)))) (node (node (node (lf 11208351879) (lf 1423171021246464044) (lf 1908965) (lf 3359079)) (node (lf 1269787) (lf 7047028807) (lf 7584211051) (lf 15436316774)) (node (lf 15637881001) (lf 63227623530515) (lf 8121147447) (lf 133053121708086)) (node (lf 133603213615283) (lf 1117012018962530504) (lf 3227907) (lf 138553095848026))) (node (node (lf 11476787339) (lf 1581231) (lf 66528037642343) (lf 3285391)) (node (lf 103914386186389) (lf 129206509478091) (lf 111225898279995991730552880) (lf 14631026778)) (node (lf 6862972516324592599178) (lf 7852433491) (lf 136904835801273) (lf 1597632)) (node (lf 16443187381) (lf 990912328639266970) (lf 3457325) (lf 131956831289446))) (node (node (lf 113811198697607) (lf 811075) (lf 9150634525732254580904) (lf 3408249)) (node (lf 1859747) (lf 15906480331) (lf 134706483716307) (lf 1597603)) (node (lf 15906218125) (lf 48934106488855) (lf 8255135803) (lf 14631329882)) (node (lf 12282388631) (lf 139103322218653) (lf 3522875) (lf 12282388631))) (node (node (lf 3691175955) (lf 1630279) (lf 68727060930667) (lf 3539327)) (node (lf 127004935774343) (lf 114363102445710) (lf 139104933028083) (lf 15033810990)) (node (lf 62125695688749) (lf 118211594469526) (lf 1056891) (lf 128656685744206)) (node (lf 33539064487963) (lf 123709823844560) (lf 3359063) (lf 33539064487963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bfa3edc32f06e9 0x60c37d46ff8306 0x1284251877c8fbb 0x1f86153827c8fbf) (w 0x12fa3f1c51b0851 0x129438147e58fba 0x12bc38347038f7e 0x187a381c7030942)) (q (w 0x198c2e247e78cea 0x19823f5c6230fd3 0x198c32147ed8cc6 0x102c21946618cc2) (w 0x1fc633a85c08fdf 0x1fce21f851b0a61 0x1fd62d886730b25 0x19ca3fbc6750cb9))) (q (q (w 0x1f9c32e47f98cea 0x10fc3f984290ff7 0x18923fec51b0942 0x1fe432e46258b56) (w 0x17323ffc5930ff3 0xb241db47f78fee 0x200e08c84609003 0x1f82402c01d05fd)) (q (w 0x202617f880785b6 0x19cc405c6750c81 0x203e07c8162901b 0x164a3f8c7f10c81) (w 0x99c23848118cfa 0xcd416a481384c6 0x15743954815802a 0x129c3df48178ab6)))) (q (q (q (w 0x14ac3904819893e 0x147c388481b8a3a 0xc02388c81b0f1a 0x147c38c478d9012) (w 0x14a43e148098a36 0x1f92404c8090e42 0x4ac0b247e5887e 0x207635786b31037)) (q (w 0x207e06e81a70029 0x15aa410c1bf0a2d 0x208e2ca84f90436 0x6060c084450975) (w 0x209615082a706f9 0x6a2405c80b0c3d 0x5542bc4827836a 0x121c264482982a2))) (q (q (w 0x20b61a188069057 0xef41dd83f907f6 0x20c627f84e8905f 0x20ce3ab82210e75) (w 0x20cc11a822b0e49 0x20d618983fc9067 0x20de120823f0d5d 0x20e63ad86e30029)) (q (w 0xff22fdc6470bf5 0x185c2fe483b862e 0x174241ec5c90bfb 0xfb435f483f8b52) (w 0x2a405680149083 0x182e33a860a9087 0x211639585510e75 0x52423c66f0bb1))))) (q (q (q (q (w 0x52373c75f0dce 0x52424c73f0db6 0x52374c6e90ec2 0x17b236bc7270dae) (w 0x1d862dd82690b4a 0xf5c425c30f04f9 0x21361fc83fd07b6 0x212a427c28f05f1)) (q (w 0x19e42c9484b878e 0xf6c1eb827c8cf3 0x214e1e4882e90a3 0x15e242ac5ab0b8d) (w 0x3bc21084230472 0xc2c13e485781da 0x216e3a5874110b3 0x217600780130171))) (q (q (w 0x217e35d83f10d79 0x1bb613e86ed0029 0x218605880b30029 0x218e1318265076d) (w 0x1752432c6750b99 0x108c2bb45ad8b5a 0x198c30148678842 0x17fe33a85fe8c07)) (q (w 0x147c38748698cba 0x14ac35e486b8f06 0x1b5400a486d8d62 0x191c33d46d58e1a) (w 0x59c2e3c5930b8e 0x172e2d785ca90df 0x17e2304c60902ce 0xf4413e45f98c06)))) (q (q (q (w 0x21ce337866c90e3 0x15b243ac3c504f9 0x1b8c07848778a9a 0x179c13446e38f12) (w 0x1084211857890f3 0x1eec37c80f090f7 0x1af428e86ce8df3 0x1ac428f86ce90fb)) (q (w 0x1b2c25186ba90ff 0x1d4425187409103 0x3842d285ba9107 0x16ee27f85448b4b) (w 0x22163a080571091 0x221e130826506fd 0x2226385851f0ea9 0x1c5638a851f0f55))) (q (q (w 0x11ca445c4ff09cd 0x19d42fa488d8816 0x223e18b88508beb 0x1804306c66f0c19) (w 0x224e2ca86d09123 0x1b14368888f0d95 0x22562ca8754911f 0x150244bc6230859)) (q (w 0x16643aa489989fe 0x214418a83fa9137 0x1d2c3ab875104fa 0x16a444b489d8e7e) (w 0x225e31286048b53 0x59c2e8c7e90ba1 0x10403147e9839e 0xa6a44fc2ff05f2)))))) (q (q (q (q (q (w 0xb7413e48a184c2 0x228e1fd82f904c6 0x205c399855f0f2d 0x1da4250876e902f) (w 0x228e18588a2914b 0xeda420c8410d79 0x127c36448a78596 0x12b435d48a98d96)) (q (w 0x12a436448ab8d8e 0x68c35948ad8d76 0x1b442a685530d9a 0x22c62588740915f) (w 0x52459c43f0859 0x52369c6d30dfa 0x1b22370c7590dc2 0x22d636686fd8806))) (q (q (w 0x22de20e842309c9 0xafc099849108e9 0x44c08c84ce88eb 0x129c25087c69173) (w 0x19f630b867c9177 0x22f620f84230a85 0x22fe15382ab099d 0x1c1a2d5c5ab0c89)) (q (w 0x1c12322c7c70956 0x191632284a5093e 0x11da382c4ab0f49 0x1272383c15102ba) (w 0x18b2460c42105c6 0x230e32e862d8cea 0xbfa3d5c3870f55 0x1fc425d48c58526)))) (q (q (q (w 0x2326331864e918f 0x173a325c6750c95 0x52465c64d0cde 0x126a466c091011a) (w 0x17440e548cf8842 0x5a2469c16911a3 0x4ac46948d58ba2 0x166a469c5910336)) (q (w 0x42da88d78cd2 0x13cc36748d981c2 0x2376337864c91b7 0x5a246fc64b0cb9) (w 0x19bc31048e18256 0x236c36848e38c9a 0x16742cd800091b7 0x23c04580148b37))) (q (q (w 0x239601282fe8b3b 0x14da473c4f309b5 0x170a474c1cf0fee 0x23b62ec88eb8cde) (w 0x2bc421805f027d 0xc4413e405f807e 0x16be2d785de9087 0x103a2efc0f9085d)) (q (w 0x14da207c0df083a 0x121c23948ef887e 0x23ce243857691e3 0xedc438c3cd10e1) (w 0x23de1a6851291eb 0x1932469c0f911a5 0x191c319464d91d6 0x15da47cc5dd0c67))))) (q (q (q (q (w 0x11a247dc57d0382 0x19bc31748fd8256 0x1262480c5cf11ff 0x198c31844c5898a) (w 0x16bc101464f8c9e 0x241622584c89207 0x18ba3f8c7f102c9 0x11ac0b288eb91d6)) (q (w 0x15f2483c5910b16 0x9941e0490986a2 0x3e4468490b84c6 0x24361ea869891a3) (w 0xfd2425c3c51095 0xb241e0490f8626 0x1ad403086fa9223 0x163c2c288ee9227))) (q (q (w 0x245623f856e91df 0xef403b80b31091 0x92c0844917876e 0xc3c14382fd00c2) (w 0x245c1e283c704fa 0x1b6c3a5873f004e 0x1d0416486b50e8e 0x1d0c1f6874507e2)) (q (w 0xc2c43a89169233 0xc0417c805d061e 0x1d2c39f82c91232 0xfc43a086b50e8e) (w 0x21d63a183ed0e8a 0xf1c13e830f05f1 0x1d2c39f8917078a 0xfc43a086b50e8e)))) (q (q (q (w 0x24663a183ed0e8a 0x1ad448c805d0601 0x24663a183f10e82 0xff248dc4c90ea1) (w 0x9f4187891d8546 0x21841de83c5078e 0x1d143a386b5004e 0x1d0c1f8874107da)) (q (w 0x1d2c36d873f1232 0x247e0f787549233 0x1d3428587e50ea9 0x10043ab84330aee) (w 0x11ac23e847f087a 0x190431784bd097e 0x17042e185b10b4e 0x1d441e287dd02c6))) (q (q (w 0xc3c189812b04fa 0xbfc39286fb0606 0x16140138247049a 0x1d2c39f85910b16) (w 0x1d3c35a874701e6 0x246415e82af10ea 0xfc43a083ed0e8a 0xa1c219462f8e86)) (q (w 0x2054195841104fa 0x1f961658015057a 0x9f4187828705fd 0x4643f283bb078a) (w 0x92c12681070212 0x1cfc3178861057a 0x1ad43a386db0e96 0xfc43a0891910ea))))))) (q (q (q (q (q (q (w 0x18be3a183ed0e8a 0x241a3f2c1830ea1 0x10cc3a884010fba 0x1c9408c88b90256) (w 0x92c1238109020e 0x17448982f505ee 0x1b6c317804d00c2 0x1d0c1f887410d6a)) (q (w 0x246415788750e9e 0xa141c6827c8c5f 0x1ad240ac37f06f2 0x92c35a48758126) (w 0xe44142837c9173 0xfd4179837c920f 0x205413e8343068a 0x201c1fd4913920e))) (q (q (w 0x248613e82dd1233 0x12f2491c32f0781 0x198c311492588fe 0x198e46381668c47) (w 0x216a463c28f0601 0x216e3a0873f061e 0x422493c3c704f9 0x24ae1478929849a)) (q (w 0x216c1c686db06ea 0x1ad431788b905d2 0x8c0138376925b 0x18bc42d838d125a) (w 0x9c1bf492d85d2 0xd2c13e492f8046 0xb8441283791263 0x24b649687469267)))) (q (q (q (w 0x1ad449ac06105f9 0x22e436d89378212 0x24e6317892d109e 0x24ee00f802705f5) (w 0xf02496c92d1272 0x1ad43a2892f10c2 0x1cfc496874107de 0xbe2496c62f0db6)) (q (w 0x1744424939850a 0x24ac18048858e82 0x8c013837c9257 0x1d0435a88851256) (w 0xc9c1c6874507de 0x22e431786db0646 0x24ec49b492b925a 0x1b6c3a0885b109e))) (q (q (w 0x24de49588b90c5e 0x7bc3ee80530fd1 0x151c18b87550ea2 0xdf428a82ad00fa) (w 0x39c08a8119022e 0x1bec08481070512 0xf2413e8391049a 0x16442c78917078e)) (q (w 0x3cc36d874b0e7e 0x1ad449588b90e16 0x24dc1f78745065e 0x1d5a08bc62f125a) (w 0x13c427982190af6 0x19742ec8535040a 0x17342e785b10b4e 0x2d4392819b0396))))) (q (q (q (q (w 0x7bc1e383bd013e 0xe4c1c8875504fa 0x163c2c585850702 0x1c2c079874b0e7e) (w 0x1d4c35a892b1172 0x24dc1f78745065e 0x9c1be862f125a 0x1d1c31781170046)) (q (w 0xab612686b4822f 0x18bc36d828f0212 0x34a2a3c0271172 0x1cfc36d802710c2) (w 0x9f41e283ba8b4f 0x233416289290512 0x1d1443085a706e6 0x1d041f786b50e8e))) (q (q (w 0x1b6c3a5873f0a8e 0x9c08b88b90c5e 0x169e15183788a8f 0x5419882f70532) (w 0x24822e6c0270082 0x17341448379071a 0x1d1c3a288cd0662 0x1d0400a83ef0d6a)) (q (w 0x9c2a382f70082 0x18bc36d874b0e7e 0x23435a4547822e 0x18bc2e6c33106fe) (w 0x104421945d98a8e 0xccc193827d057e 0x2334083837f0232 0xfbc3a086b500c2)))) (q (q (q (w 0x22e43a585d90e8a 0x45c02080150a8e 0x1fa6317873f0db6 0x1d1c35a88cd120d) (w 0x1b6c39f83a305a2 0x245e13881170c5e 0x1fa448b85cd0e89 0x10400a85470c5e)) (q (w 0x173639f86db022e 0x1b6c2e681790211 0xe341bb41099172 0x1d1c17f885b064e) (w 0x17643a283ef0e82 0x4242a3862f119a 0x1ad439f86db002a 0x173615483f486ef))) (q (q (w 0x10441d889290866 0x22e435a8375065e 0x18bc3a383910a8e 0xb3c39f874b0db6) (w 0xddc08b83ef0e8a 0xbfc18787468bb3 0x4242a385d90e82 0x46412681068bb3)) (q (w 0xdd419284110866 0x216c1c686b51252 0x1cfc17482ff059a 0x22e431786db0e96) (w 0xddc3a381090a8e 0xe341ba4109822e 0x1d14162827d0646 0x18bc3a5873f07de)))))) (q (q (q (q (q (w 0xddc3a385d90a8e 0x4243a042c5822e 0xd141fc4109858a 0x24bc416837c858b) (w 0x45c317874b0e7e 0xbfc08480230a8e 0xdde084801f0a8e 0x18bc49783b501a5)) (q (w 0x424011801f022e 0x1d041f787450d6a 0x10f448d410986ee 0x16c432e853711de) (w 0x133408e845e822f 0xd3413e43778992 0x1d041f787448a8f 0x9f22d8c2bf0586))) (q (q (w 0xde42ecc38d0722 0xfc41da87470e86 0x1d2c39f874105a2 0x244c3a3462f808a) (w 0xb243a283ed0e86 0x1d2c39f85b10c5e 0x18be0ab82388b63 0x1ad23f4c29106fd)) (q (w 0xfec3a3482d814e 0x1cfc16a82dd05b6 0x1a342d88045105a 0x16c406986b48b63) (w 0x17462e881628b63 0x9f2416c39904f9 0x9dc45149138546 0x16c417b874b04e2)))) (q (q (q (w 0x246e2ec83fc922f 0x1d141f68743122e 0x16c417a874b0e7e 0x24861e5868c922f) (w 0x16c417a83fb122e 0xec448c42f58e8e 0x1cfc1bf837d0686 0xfbc3a287470e96)) (q (w 0xbd43a083f10e86 0xb7416d83fa922f 0x5419883790bb2 0x1d2c39f89170042) (w 0x1d1c2d880410db6 0xfc43a183ef0e8a 0xdf217ac2f50e82 0x1d2c39f85b18bb2))) (q (q (w 0x234c23d874e922f 0x7bc09f874d081e 0x1c2c072843900a6 0x92c01581210df6) (w 0x2d40148725049a 0x1ad406980b310c2 0x1b6c39f858f10b6 0x9c43a982f50212)) (q (w 0x14d446f84da8053 0xa41fd402b89e6 0x3441de40298eaa 0xcbc01486b505ea) (w 0xc8c48b837d0726 0x42623b874e8053 0x1ad4090c0a70d19 0xa6014837e91a7))))) (q (q (q (q (w 0xc0442d832b1109 0xfc41db874105f2 0xbd401487430d6a 0x216c17c40298e8e) (w 0xc0444283270657 0xbd41f687430e8e 0x1d1435a83ef0e82 0xfb43a1837f0052)) (q (w 0x9f2014c0290e8a 0xdfc4128327868a 0xa43a5873f05c2 0x245e17a874105f2) (w 0x1d1c3a283c70b61 0x1d2c39f891707de 0xf1419545b18052 0xfc41f687410e8a))) (q (q (w 0xa42d887430e8e 0x6fc28a402985ea 0x1d12195c5410a92 0x234c3a245b19242) (w 0x245e1e2892691a7 0x1d1446985b10779 0x11cc3a745b185ea 0x10bc091812b0802)) (q (w 0x163c2e0861f02d2 0x1d540f781170b22 0xe042ec839305ca 0x1c2c02680f907fa) (w 0x91c12582fd0e4a 0x1d2c39f858f0b0a 0x24d437d802904fe 0x1d04427874d0d6a)))) (q (q (q (w 0x16c41f6874307de 0x14d208bc3fb05ea 0xe341fc45b1870e 0x187e08b885b0b83) (w 0x234e3a281210779 0xbd430f874307da 0xfbc09087448c3f 0xfbc3a283bd0c3e)) (q (w 0x48635a82f50c3e 0x1d141f689330e85 0xb8413e8345078a 0x1cfc08b82a10242) (w 0xa63a380290e96 0x45e3a684030e9d 0x1ad2090c9210e8d 0xbcc1ba42f5919a))) (q (q (w 0x1b6c39f82f48c3f 0x17641fc42f58052 0x24a609083ba9233 0xbd449480b30d69) (w 0x4841fc874685eb 0x48617a802906de 0x1d1a17ac1b503f5 0xb0417d492987fa)) (q (w 0x1d2c49483710bb2 0x1cfc46687470e82 0x2341f788850db6 0xa409087450d6a) (w 0x151408f845c86e3 0xb141ba48cd8a82 0xfbc1b8885b071a 0x24ae09087450e8e)))))))) (q (q (q (q (q (q (q (w 0x161425f880b0859 0xfe2216c5910b1e 0x1d542a0892d86a2 0x3e4216843d087e) (w 0x1d3412686fb0fba 0x1d44495827f051e 0xc0c42d8313071a 0x1ad4049870b06e2)) (q (w 0x1d141f787410e8e 0x1ad2090c0290242 0xeea1b8c029019e 0x1d1c1b8842d9242) (w 0x4843a183ed0e8a 0x216c1a183f886e3 0x22141d8874705fe 0xdc40398099004a))) (q (q (w 0xfc43a082cb0b3a 0x1b6c3a183ed0e8a 0xa409086b50e7e 0x1d0c1f688d306e3) (w 0xbea2cec1210d6a 0xa40398885123a 0x1d2c39f83c704fa 0x1d142ce83c510b6)) (q (w 0x1d0435a874707da 0xdc4090874307e2 0x33401282fa910b 0x22141e040cd90c2) (w 0x16741e2885b019a 0x1d1c01486db0e7e 0x1d141f887410d6a 0xdc4090874307da)))) (q (q (q (w 0x33618788588053 0xbe2090c0610601 0x235c2f342fb8626 0xfa21b8c2690002) (w 0x52110c2230442 0xc5c13e459d8d0a 0xff417083f88bcf 0x9c413b839f0d0b)) (q (w 0x1d863b080e08db7 0x21661fd82a707f1 0x742430c34d0aed 0x107420645d18ba2) (w 0x2660398098881b 0xde2442c2a3052d 0xb0c1de48d3865e 0xd4427248d787a2))) (q (q (w 0x24ae19483bb123b 0x15ea497c2c905f1 0x47c2a249358792 0x169c1bf411f8a82) (w 0xf0416e83ba8b4f 0x1d410780b8926f 0x164c3fc8534841f 0x24ee28c84f30ff3)) (q (w 0xea449ec60d0ced 0xadc1b8493f8b26 0xa8421c42b18562 0xe4c1bc42b78552) (w 0x25060ae857686e3 0xeec1db804505a5 0x126e172849a9287 0x11924a2c18f0995))))) (q (q (q (q (w 0x251e2a7849f08fe 0x20b24a4c449099d 0xc542f3482d872e 0x13240ac849a8bcf) (w 0xa3c1bf494b899e 0x11401e82fc929b 0x168c2f185f2807b 0x11c215cc0010572)) (q (w 0x16b430345f3891a 0x10d24a7c1cd0b5b 0x254e07e8951889a 0x19f62c9867d0c0d) (w 0x19da4aac6770b25 0x19b62c9866d0cde 0x17b4134466f8ad2 0x127407f89508bdb))) (q (q (w 0x9c21a40ff81e2 0x254626085408cef 0x202e25c880b0851 0x1bea303c6170c0d) (w 0x4f440f46fb906e 0x25662d7867e92af 0x12e2104c5930412 0x175a330c7f30cc2)) (q (w 0x73433f85d78bca 0x2140f785e58b26 0x257618184b892b7 0x961ba802506f1) (w 0x257e17e802105f1 0xdd24b0c5d703a1 0xdd214cc0250532 0x257c14d49638702)))) (q (q (q (w 0xe4c466429b85f2 0x259e1c983f492cb 0x12e24b4c38107e9 0x19cc33a86410612) (w 0xb941fd46738b26 0x20342c9467585c6 0x19ce1f78672901b 0x1f8a162c3430589)) (q (w 0x4542a447e3887e 0x139a4b5c451086a 0x3f421a496d83a6 0x674273496f88a2) (w 0x17a413449718a06 0x10d401382968bd3 0xa4c21d49738866 0x10cc401843a92eb))) (q (q (w 0x25de22485409007 0xff24bcc4ff0aed 0xf0c1fc497b819a 0xb0c1e383b692fb) (w 0x9a62f5826892ff 0x145a2f5c40109c9 0x260627284ef0376 0x18423ffc7ff0a6d)) (q (w 0x25642c946118c2e 0xf361e685768c2f 0x11cc238804705a1 0x81630b820492b3) (w 0x141430bc3d70aed 0x164c49e83aa9307 0xfec1a583fc927b 0x261e1e28800930b)))))) (q (q (q (q (q (w 0x4fa4c4c8510aed 0x25ca4c5c20d02a2 0x26364b383f50a72 0x13224c7c28f06e9) (w 0x99c20749918892 0x103606f840c881f 0xcda083c0d9020d 0x108c289433784ca)) (q (w 0x145621185148a27 0xa5a208c0df0821 0x99419d429784c2 0x4fe06d813e8677) (w 0xb420a0c0db0281 0x99419c42d184c6 0x144621185108673 0x6a20d5c0dd0355))) (q (q (w 0x108c41041a981ba 0x145e21185169043 0xb520a1c0db0285 0x108424c42d584c6) (w 0xb4e13182d28933 0x116a403c263100d 0x107c22e445b883e 0x118620f846088bb)) (q (w 0x117a24ec4210939 0x374413445f883e 0x23de21188f6904f 0x262a442c2611109) (w 0x16643f9498b81ba 0x13ee20d84fa8fe7 0xaea411c5531045 0x35409842bb84ba)))) (q (q (q (w 0x111e20b84468263 0x121227ec41b09f9 0x35409744858832 0x101e06b8406825f) (w 0x1022202c0d70809 0x1084262440981ae 0x6062cc8180898b 0x223a3fec5990ff9)) (q (w 0x36c02f488f8d72 0x24ce443893280bf 0xae24c9c3d907f1 0x221c40a42b984ba) (w 0xac612e82b0902b 0x228a405c4a11015 0x14ac4ad48a384e2 0x3fe00380fe92b7))) (q (q (w 0x22d0c5a10001 0x167c00045a38b46 0x167e2da80e08003 0x3822dac5b701c1) (w 0x16fc0a640e18b72 0x16de33f8592829b 0x5322c9c67b0b25 0x19a430c414d8c8e)) (q (w 0x16f633485bc8b73 0x17a2000c65b0001 0x18fc2da45bf8cb6 0x17a630a85f08b6b) (w 0x9a22d0c6150b41 0x178c2f042698c2a 0x168e2f185a28bc3 0x5206cc0d90029))))) (q (q (q (q (w 0x36c00a40df81be 0x37606e801481b7 0x52071c0e30029 0x1bac00a45e38dba) (w 0x185635680148be3 0x5230cc6ef0029 0x1bdc00a463f8dea 0x5637880148c8f)) (q (w 0x3c2003c00701e1 0x44078400d801a 0x3c636f80f08023 0x1012203c25f080d) (w 0x97c204440584be 0x101e20a84068813 0x1022202c4150809 0x99c2064409882a))) (q (q (w 0x104620e8410881b 0x178a06fc26701bd 0x1d942f8425b84b6 0x3c63b380f08bc7) (w 0x1852262c2e30989 0x1da430c45f18d72 0x18663b8863e8c2b 0x191a2cec6910b39)) (q (w 0x1dac00a463f8ee6 0x6062528180802b 0x3fa323c2791145 0x225c21440ff8842) (w 0x19a613f82f88cb7 0x6a233dc39307f9 0xa5419b467f820a 0xfea356c07901ba)))) (q (q (q (w 0x117c26746dd8606 0x1b7e467815901ca 0x75c41346eb86ee 0x3400380dc8ddf) (w 0x1bd617284cc8de3 0x139a37bc4931311 0x12f23b2c33700f2 0x21a41b344bd901a)) (q (w 0xaf414d47678a6a 0x228e18583fa90d3 0xdda4cac5d70399 0xd1448e49978926) (w 0x139c1a384ee923b 0x266e02082d49333 0x233a4cec2ff05f2 0x267e26484cf02b2))) (q (q (w 0x15ec4d0c15d0931 0x25da30bc6171347 0xc742f549a58a02 0x269e1ee83fa8bd7) (w 0x3400880070da5 0x26a607984388da7 0x15f24d5c4491295 0x11fc25e49ad8446)) (q (w 0x26be16d83b6897b 0x26924d8c29506fd 0xa0c17749b3872e 0x1d9a028c4ad00a2) (w 0x7bc2994283810a 0xc45082fe8ecf 0xb5614d82d50082 0x11ec450c1550939))))))) (q (q (q (q (q (q (w 0xa0a4dbc471136b 0x9a4315428383de 0x119431986048c57 0xad4140840306ca) (w 0x251a4dcc3210aae 0x13cc20187f31186 0x120c24087609187 0x203640684b89377)) (q (w 0x268e28589a30aed 0x26da4dec50b0aed 0x7042be49b78592 0x27060e08512937f) (w 0x13224e1c02106fd 0x27042be49c5887a 0x1c0436949c18aee 0x12a415a893e8da7))) (q (q (w 0xf841f1827c8e03 0xf8e18e83a887c3 0x218231ec5a50c79 0x24fe4e088618696) (w 0xcea4e3c47f0ad1 0x27261be837500e6 0x272e144844b0865 0x10ca4e6c40109b1)) (q (w 0x7ac29949cf8512 0xa9415084c893a3 0x133415484ca93a7 0x275e205898093ab) (w 0x13ea4ecc40b08e1 0x13924edc5370366 0x14c24eec505064a 0x141c27349db93b6)))) (q (q (q (w 0x278630d840493bf 0x278e24482c308e1 0xbbc175802f0575 0x279613f837c8577) (w 0xdd24f3c023020d 0x54409f49e98512 0x271e27989c693d7 0xef24f6c0ad1245)) (q (w 0xa9421a49ef859e 0x271421449f18876 0x5540238140938b 0x276416e895893e7) (w 0xa541be49f58816 0x27e64e9837493ef 0x27ee15382ab1055 0xce24fcc48713f2))) (q (q (w 0x25fc4fec3bd00ee 0x27fe13b83c70586 0xf8a500c5e707f5 0x2c19b43e3855e) (w 0xa041b24a0385a2 0x11c409a849c940b 0xaac1fa4a0788f6 0xc1424084b89413)) (q (w 0x17062e08a009417 0x283613982a11391 0x283e13982891391 0x2846138844b133d) (w 0xef2509c9fb1075 0xce4005807705a6 0xf3c13e43399286 0xb9445043cf87a6))))) (q (q (q (q (w 0x27da1e9c47108f6 0x2441be48a18122 0x285e0138106942b 0x10ca50cc4930aed) (w 0xdf250bc435142e 0x151250dc289072a 0x201a50ec1e70702 0x76450b4a1f8686)) (q (w 0x76621a896b0a92 0x9f2510c48908e1 0xe3c13e4a2388a6 0x10c09f438f872a) (w 0x2896238847b0922 0x273a513c44f0865 0xa8c4b949cf889e 0xd441954a298866))) (q (q (w 0x28b622489771457 0x1f861a582e10fc1 0x28be13984530655 0xeda518c4890991) (w 0x1c1c2be49fd93fa 0x123413e4707891e 0x28d605483ba9467 0x8c08a81db020d)) (q (w 0x76e2a4837d086e 0x15ea21bc2c30be5 0xcaa2f9c50d044a 0x4ba195c2730552) (w 0x135a097c59f0b7a 0xfea51bc6791192 0x145251cc9fd100e 0x8dc2be4a3b8382)))) (q (q (q (w 0x152251fc48f147b 0x121c22a84cb0236 0xb6c16e89669483 0x29162f3882a9487) (w 0x281629083211409 0x285a518c5e71461 0xb7c1db4a4792d6 0xf444bc4a4985ca)) (q (w 0xcbc524838e9497 0x2936170827c9493 0x29261c78a491495 0x1392525c4950af1) (w 0xe641fe47658eca 0x294620589ce949f 0x252529c40b03b1 0xabc3344a558006))) (q (q (w 0xf4c13b89fc8cd3 0xd0c4fe4a57936e 0x13c42a14a599002 0x2976147843294b7) (w 0xa6e17c82a30535 0x27f252fc3431001 0x55409f4a61857a 0xa44402837c94c7)) (q (w 0x2996285827c900b 0x9f2533c48f0af1 0xaa42a049a39346 0x21c44de827c94d3) (w 0x295e1648a56937b 0x29ae13e848d1381 0x272613982851391 0x11ec01fc03f05f9)))))) (q (q (q (q (q (w 0xd2c52f4a6d859a 0x29be14382f894bf 0x21da510c2bf1441 0x9cc1f3487789e6) (w 0x110407b842a94e3 0x11060e4853281ef 0x24c2539c32d04f9 0x10f421c4a7585ba)) (q (w 0x29e615282f894ef 0x132253dc50109c9 0xafc17c4a7d85be 0x210e186884294ff) (w 0x9f41888453133d 0x24e618889389503 0x9f2529c44914a5 0x121c4fd8a8390c2))) (q (q (w 0x2a1e08d84ce950b 0xa3c427899b05fd 0x9c413b839a9337 0x9c4142899c8737) (w 0x1b7e16f86de9513 0x267a545c1b70351 0x1b7c1bb4a7d94fa 0x251622689448dbf)) (q (w 0x195a546c2dd064d 0xcd451a465784d2 0x2a3e1a1833a946b 0xa3c1be8073131d) (w 0x10cc15588029523 0x2a5630386509527 0x2a5e13b84931381 0x41a513c287144d)))) (q (q (q (w 0xb8c13e4a998226 0x15dc17189a09537 0xc841b349a18af6 0x2a7e1908364953b) (w 0xdd2550c43f097d 0x27f2551c2850666 0x2a964168393078e 0x2a9e197828506e9)) (q (w 0xe64554c85107f5 0x29ae4288a6a9557 0x9c415189fb1339 0x2abe1e483fa955b) (w 0xfe2555caab07f9 0x141c2bd4ab190a2 0x2ad628385789567 0x132231ac5fd0c69))) (q (q (w 0x2ae613e8ab785ca 0xe6441688511145 0x2aee185882c9147 0x132255ec1f90a91) (w 0x2afe24985770a72 0x1452560c1590af1 0x13dc4dd4515869a 0x102c4014ac389f2)) (q (w 0x8c03980d8958b 0x2b26205847a958f 0xa441be83430f19 0x11144dd4acb8fd2) (w 0x127c49244438886 0x26ee2a98708924b 0x9f248ac54f1229 0x1b52566c3dd07b2))))) (q (q (q (q (w 0x2b3e38b8011001a 0x5ce00f81731531 0x1392567c007159d 0x102c568c34d0686) (w 0x16602c830095a7 0x15ea56ac343066d 0x9043854ad7836e 0xb2452c4ad98d62)) (q (w 0x249e1a5892694b3 0x2b6e1de8077076d 0x2b761cb8a311059 0xbfa56fc0fb0869) (w 0x21641cf4ae180c2 0x195e32b89da95c7 0x26d24edc717159d 0x9f24dac9d90816))) (q (q (w 0x140c2734acf8556 0x17ac4a34ae5833e 0x2b9e0ab84cc8bd7 0x30c062815b0095) (w 0x2ba60c1816482b7 0x271254ec5231539 0x21c41dd49c58c4a 0x28ae515854095d7)) (q (w 0xbe2576c19b09b1 0x238c26b4aef8622 0x135c46581ce91c7 0x15042a484f103ce) (w 0xdd4563837c9197 0x249409587f095e3 0x9f41a583ba8fe3 0x2bd6547837c95e7)))) (q (q (q (w 0x293257bc07101b9 0x29361e083bd068a 0x139457cc1bb0351 0x287c1be4afb89de) (w 0xa443f4812105fe 0x287e19784ee8243 0xcbc27281bb09dd 0x2bf40d484ee95fb)) (q (w 0x24dc5794afd865e 0x184048812095e7 0x10ec08c81068243 0x9043604aff8866) (w 0x1fa41a1837c9603 0x2c0401442918522 0x11ec53184709607 0x2c16475846894c7))) (q (q (w 0x9043a34b0782ca 0xde42d38af29613 0x2c36147843a9617 0xc0417e82a11499) (w 0x2c46144827c961f 0x15ec2bc82e507cd 0x2c5620184d69627 0x1ee258bc19b09b5)) (q (w 0x16f42cf4b19917a 0x1fee3fd88ee8b7b 0x58a477c8dd09b5 0x66c0e54b1b8b96) (w 0x107c52e87ae963b 0x105446c4b1f883a 0xa941be425f84be 0xe044f248d98556))))))))) (q (q (q (q (q (q (q (q (w 0x7c010843a93cb 0xde41448af29643 0xdf2579c88706fe 0xf541de4b238512) (w 0x22c41c4b25814e 0xa9417f408b811e 0x10d2047c311133e 0xf640664b278892)) (q (w 0xb7417e4b2987fa 0xfe455d83fa9657 0x9040144b2d9606 0x2c52598c841165f) (w 0x136258ac58b0b1e 0x2cce2c5858f0806 0x1bc259ac4530991 0x107c1088473091e))) (q (q (w 0x47c2a08827036a 0xe3c3b24b378a8a 0x11ec2bd84210762 0x139c108820b08e6) (w 0x2ce627f84e504ca 0x209c0778acf0a85 0x2cdc59c8acf8352 0x139c272807904ca)) (q (w 0x8340d44b3789fe 0x15e416e81b708f2 0x15e2106c48d0aee 0x107c378848f0452) (w 0x47c2a08827036a 0x2b4459b4b398a8a 0x99403c820d1672 0x83627f84e709ca)))) (q (q (q (w 0x39408d84cf0939 0x201c155854303f6 0x11cc23d842104fa 0x2b3c1088ae50476) (w 0x139403c8265041a 0x11ea567cad109ce 0xe7259bc47305be 0x40c21d829507f6)) (q (w 0x3ac13280db027e 0x2ce603c82110352 0x29b457f836d052d 0x2ce459dc0030276) (w 0xb94171848908ba 0x8440d480e704e2 0x117259cc079166e 0x5b40ba84cd0876))) (q (q (w 0xb6c3b2813f06da 0x2ce423882c3058e 0x209c07380eb0a86 0x9c459b82110352) (w 0x139c2728079159e 0x14c35d4acf95a2 0xb0c1e383bc9673 0x2cfe2458472967b)) (q (w 0xb44001829715fd 0x209c11d81fa9683 0x2b3c08f8545036a 0x2b3e27384e500f2) (w 0xef424e82770ec9 0x11c02183d308e2 0x240e48185b69687 0x1edc00680070c31))))) (q (q (q (q (w 0x3400386d68c33 0xcea5a2c0110e5e 0x17c21d9c3b3068a 0x443628007001a) (w 0x16e42044b478d8a 0x3400888489693 0x20825a5c74b000e 0x233a410c4e71332)) (q (w 0x233e26584cf05c6 0x10ea5a6c9f1052d 0xa043a14b4f8816 0x102c21a4b518e9a) (w 0x2d5613f843a96a7 0x144a5abc345066d 0x123c23945139212 0x144c28849098266))) (q (q (w 0x144e2f384ce8a23 0x101a5acc4870995 0xbaa203c5a50c3a 0x24dc1694b5b856a) (w 0x7e400342d38782 0x1a141f443c183ee 0x13fc2bc4b5d87f2 0x2d86201871896bf)) (q (w 0xfa25b1c2e50931 0x21645b2c27104e6 0x15e45b1857a96cf 0xde4012809496c7) (w 0x2dae28d87f496d3 0xf9a5b6c155168d 0xf84170885110e2 0x4cc59f43e786a2)))) (q (q (q (w 0x2dc625284be96df 0xfd218cc2770631 0x139a5b9cad1123a 0x12ea5bac1bf036a) (w 0x155c35f4b77887e 0x113c0ec4b798d9a 0x9ac2f38a1083b3 0x26fc4794a1184e6)) (q (w 0xf9c2be49bf890e 0x112426543e78af2 0xf9c11b868096f7 0x2df418b86c096fb) (w 0x2df624a86c50d72 0x89628682250af1 0x133c2b8811b0a95 0x223c1cc84550992))) (q (q (w 0x158436286b910a2 0xfd22a5c6c10966 0xc5455f4b7f8bce 0x1b1435c86c1105a) (w 0x7e435a4abf8a96 0x115455f8b818a92 0x11545c04abf968e 0x2e0e0fb86b49703)) (q (w 0x15125c2c4870af1 0x2e045a3850d1706 0x1ae437b882c9703 0x114c29c86c10d8a) (w 0x20b436046f79702 0x2e0c2a14b878926 0x152c5a34b838a1a 0x15da2a5c6f71706)))))) (q (q (q (q (q (w 0x2afc5c386f78a1a 0x1b1435c8b810a96 0x2afe1ef86808a97 0xeb25c0c2b50d7d) (w 0x238c21443ad856a 0x11fc40648e38a42 0xe3c56a480d8b2e 0x139c03c81d30a8a)) (q (w 0x2e0e23682df159e 0x25b6205896d159d 0x1ad25c3c12b08cd 0x25343634b89847a) (w 0x253636588810942 0x2e2e15582a30fdd 0x27640bb82e305f9 0x220425282bf0d5e))) (q (q (w 0x2b4c13e8b370d96 0x5de20586b90d8a 0x3ec0d4800b14c5 0x255c5a38b8d81fa) (w 0x1ae427284ef0a06 0x2d0c2f84b8f8816 0x17c25a1c07909c2 0x154433e4b3b9676)) (q (w 0xcd459886bf06ca 0x3f4358852b1676 0x2d0c2738503168e 0x2cdc1c08b8f063a) (w 0x124417186bd0816 0x276424686d10b2e 0x1b14569827d057e 0x139a33ec6cb0d72)))) (q (q (q (w 0x19f2598c4e51686 0x2cc429c843502ee 0x288415f89d9091a 0x1b1435c8ad304fa) (w 0xa4c147827f0816 0x25ac5a34177850e 0x2cc620585030cfb 0x276420582e314d9)) (q (w 0x25bc5a34b3b859a 0x2cec4da820d033a 0x25dc03c85f1059a 0x102c0bb8b3109ce) (w 0xafc53941778526 0x55409b89d90be2 0xa4c36286b902ee 0xcb42f84177850e))) (q (q (w 0x11ec59b82cd04fa 0x102c36286b902ee 0x10d20bbc2870526 0x2e3c5a38a7388a2) (w 0x2cdc15f89d90922 0x1394280850304fa 0x102c36286b902ee 0x1a020bbc2870526)) (q (w 0x2cc603b84918192 0x2cc2536ca6d0be1 0x1b43b285170382 0x12344c08a6d066a) (w 0x276417282e705c6 0x102c3628277057e 0x29b648786c085cf 0x8640644b31936a))))) (q (q (q (q (w 0x211c1018b3b8d02 0x1b2c2cc84a512aa 0x1abc2af8b31090e 0x4ec02180390d66) (w 0x276423d812312ae 0x1afc42085f1059a 0x1ae41948349065a 0x26640c98ad3123a)) (q (w 0x2e3421a48478816 0x5544ab8b47089a 0x1ae44ec847b136a 0x5742484b318816) (w 0x1b025a1c49d02be 0x2cc41798b8d96e6 0x211c27285090a0a 0x21f4173827d1332))) (q (q (w 0xa4c14381770d9e 0x102c36286b9051e 0x1fd432e876682ef 0x5dc35d83ef0abe) (w 0x166420584e509e2 0x2bcc35f42938d9e 0xa5c365894d0526 0x10d44f8843d089a)) (q (w 0x1b145a3813f01f6 0x1acc02381770816 0x15f413b89808527 0xa5c57989f505a2) (w 0x5440998a17054a 0x1ac443f829301ca 0x6840d2807500e2 0x1b1435c800500f2)))) (q (q (q (w 0x11c23781770816 0x13340ab8b468527 0x4fa173c44d0afa 0x1184423c0e50492) (w 0x1d9428381a905ce 0x9dc16d86ad1302 0x11bc36289f505a2 0x17c4146829512e6)) (q (w 0x1ae40bb80470526 0x27c24842e78816 0x4cc35784b10412 0x211c5a3815302a2) (w 0x6a436888af0b2a 0x139428483550a0a 0xb0c13e891d0652 0xa3442f887d05ce))) (q (q (w 0x1acc14985f1052a 0x1aec20586c50d72 0x11c09186cf02ee 0x24ac13e42938326) (w 0x102c36286b90586 0x26044d686b485cf 0x27d416882770d5a 0x207c10a828d05ce)) (q (w 0x102c36286b90526 0x856023846f02ee 0xa4e14b8005066d 0xb9e14a83330be1) (w 0x1ab613e82c30525 0xa344ac83350be1 0x266417386ad04e2 0x11bc023821509de))))))) (q (q (q (q (q (q (w 0x5dc20586c50d72 0xcd416785f0842b 0x59a457ca03108f 0x14c3ee82f1107a) (w 0xabc00581a90476 0x17c403a83ba8fbb 0x3ec35787dd05a2 0x1b2c4408b4701fa)) (q (w 0x6ec243848f0ae2 0x22bc27284ef1302 0xa344f8885f01e6 0x9fc36282730512) (w 0x2cdc23981770d76 0xa5a3eec40b042a 0x1403a807115e6 0x39459f8460929b))) (q (q (w 0x17c414a80ff12e6 0x13942848505129a 0x11cc0bb82cf0652 0x2cdc3ee827d1332) (w 0x102c35c86c5042a 0x2d1c59f8b42929b 0x2cdc13e891d08e6 0x256620586b90d8a)) (q (w 0x1fd43358b3b0ad5 0x3ec43f86af0962 0x1274226843501fa 0x16542a8895901ca) (w 0x1b44278850906aa 0xa5c19289dd09ca 0xfbc001803b008a 0x24744a686bf05a2)))) (q (q (q (w 0x2cdc23e87dd04fa 0x1b1435c821508e6 0x1b3c0bb86bb0816 0x13942848b30842b) (w 0x9dc4cc832513ba 0x70c24843558816 0x285c0ce84e70382 0x70e17280e708c2)) (q (w 0x139c3eecb890351 0x122424681c30a2e 0xe414b835504fa 0x2c09d8043027a) (w 0x5dc36286b90006 0x102c10a847b13b2 0xd5451989808073 0x1b1435c829505ce))) (q (q (w 0x70e10a89d90816 0x9f4149848d1301 0x13045c642938816 0x102c13b89d9136a) (w 0xc1c182865686ab 0x17fc2d5865d0972 0xc741c383650c0a 0x1b2c44084e50b32)) (q (w 0xd542b084870a0a 0x25cc21e8293067a 0xe40e186bd10fa 0x1b1435c86bf07de) (w 0x102c26986c30d6e 0x1b3c0bb86bb04fe 0xe610a89d908fa 0x1394284850501fd))))) (q (q (q (q (w 0x16fa07fc2770652 0xd942f78383070a 0x19042fa85ff0576 0x166418e83090972) (w 0x123436588811302 0x3fc13e82d713c6 0x21f44b98297087a 0x1b1435c86bd10be)) (q (w 0x9fc23186c30d6e 0x11f436781770d76 0x85423d89d902aa 0x3fe01c83a30816) (w 0x3fc49180430385 0x102c10a847b0072 0x3fe59c81688073 0xbbc18484cf0d95))) (q (q (w 0x164a0e1c4b100a6 0x1b442ca82938aa6 0x285c0ce84e70a0e 0x17f40e18113168e) (w 0x12c407f85c910aa 0x4ec09e86af0d66 0x55436786bb04fe 0x85423d812313b2)) (q (w 0x5dc42f82a50542 0x27c4079828910fa 0xefa182c40b0072 0x13bc4c080750ae2) (w 0xa0a183c33509ca 0x13bc18e833d870e 0x3ec3588a63034e 0x1b2c5a3859901fa)))) (q (q (q (w 0x27640aa84870a0e 0xd56278840b08f6 0x1ac4080824314c5 0x165418e83870506) (w 0x13c41aa86d11302 0xc142f883070eca 0x27c435e885f10fa 0xe41398289051a)) (q (w 0x1b14367821513b2 0x19f201cc1770816 0x22bc4ec847b02aa 0x102c13882a3051a) (w 0xe4281850102ee 0x27642288b6c842b 0x9f43568973166e 0x1b1435c82e7042a))) (q (q (w 0x140c28081770816 0x9c5c742158072 0x5545a38451086a 0xa0e01c840b13b2) (w 0x9c07d8957027d 0x1ae45a38451086a 0x17c2182c0390816 0x10d450b8027034a)) (q (w 0xc1e4b386c0804f 0x143ee4355852e 0xb74182813506aa 0x9f459b828305b6) (w 0x14040bb86c50d72 0x102c27780390a06 0x15a41e184908507 0x11f40af815d0cd6)))))) (q (q (q (q (q (w 0x220423985970fea 0x9c5b781330d96 0x154c0bb840b01ca 0x1acc358852b0cfa) (w 0x207c0d2807500d6 0xa3435e885f0be2 0xa0c151844f0512 0x13c4281821509de)) (q (w 0xe40bb840b0d72 0x67456740278da2 0x856205806b89ce 0x15145318ad30d59) (w 0x1e40d481d30492 0xa0e20584e509ce 0x85414181a3159d 0xb9c03c85f1051a))) (q (q (w 0x1ae401384e509ce 0xe40bb840b0d8a 0x123c414888c804f 0x139c0ce896f168e) (w 0x85620584ff041a 0x1b1435c8b8309c9 0x4dc239847b059e 0x102c01c8215004e)) (q (w 0x27c40ea85488507 0x140413e82a3089e 0x2d1c09b8b370506 0x1b1435c819d12de) (w 0x102c01c8215004e 0xa361228a468507 0x2cdc13e82a3089e 0x140428181a912ae)))) (q (q (q (w 0xc20586c50d72 0xe410a80270016 0x102c1418acf0506 0x20f407f42838072) (w 0x230435781130386 0x48c0aa813b168e 0x3fe07988810d76 0x2cdc13e8289115d)) (q (w 0x5dc36286b908f6 0xe410a80270006 0x102c141899909de 0x9c44c68b028387) (w 0x26d41e988c101fe 0x27640bb827f0d72 0x2d1c2288435008e 0x85401381c3026e))) (q (q (w 0xe414184e70a06 0x22fc4b540ff8816 0x44c07f848904fa 0x27645a38451086a) (w 0x140c0e18047026e 0x9c14184e71332 0x1b1435c8039042a 0x112c13e40278816)) (q (w 0x9c44da40398912 0x3fe283803908c2 0x67427389990a06 0x4dc4ec8aff168e) (w 0x1ae400180470276 0x102c21d81190d8a 0x17c20bbc0270fde 0x139c09f80790206))))) (q (q (q (q (w 0x70e2818ae509ca 0x67c2f88103027d 0xa0e27284e700f2 0x70c141850901fd) (w 0x1ae40aa846f168e 0x102c21d81190d8a 0x3fe0bb80270fde 0xb9e0808243027d)) (q (w 0x3ac09f823b0d69 0x210419e430582ee 0x17c442383330d7a 0x1ac443f83050206) (w 0x1b4418e859505ce 0x13c428485071302 0x3ac0e182830d9e 0x9c205843b0d8a))) (q (q (w 0x70e07f89d902ee 0xcdc0028b8915fd 0x70c5a38133068e 0x9c21d87ef0232) (w 0x19fc2f842838816 0xa0a1aac079060b 0x2a3416d82c3060e 0x266428b844f04fa)) (q (w 0x1b1435c835509ce 0x4d407f89d902ee 0x4640e18b470ac2 0x9c3f7840b0876) (w 0x140d28afe8507 0x15f2182c43b060a 0x204430883a90786 0xabc3658599094a)))) (q (q (q (w 0x1abc0a880ff13b2 0x21f442086cf063a 0xa0c36884ff0666 0xcd435f855f09ce) (w 0x5dc099830509de 0x70c5a381350d66 0x1fbc205843b0232 0x2df42664307804e)) (q (w 0x17143f6876686ab 0x1ac443f818302c6 0x166425285f1020a 0x1b3c1aa86cb060e) (w 0x13c414186d109fe 0x1abc18284e709de 0x2d1c0a78133026a 0x48c0bb80ff0386))) (q (q (w 0x10ec08c80f3087a 0x3fe01387ef0816 0x16941c4865909f5 0x60429b853302fe) (w 0x21942d5865d0976 0x12940f781cb0ba6 0x10ec07986c30d56 0x19ca099c6b10b32)) (q (w 0x1afc35d88810abe 0x40c2f88847059a 0x21fc35981330d5e 0x139c0c9819d033e) (w 0x16640d6850709ca 0x123c36786cb168e 0x134c2b08215090e 0x1fbc21d8119087a)))))))) (q (q (q (q (q (q (q (w 0x11cc23e847b004e 0x6a2099c40b01fe 0x4d60758101048a 0xb3459c81830cc5) (w 0x3cc3f7843d060a 0x11f423d80270876 0x129420580ff08e6 0x7b42de41778d5e)) (q (w 0x72c016813103d6 0x172c2eb816302ce 0x21fc0c184bb0c92 0x5dc0fe81a30d62) (w 0x64c09a86af094a 0x1184139851709ce 0x118c36186ab0d9e 0x10ec08c80f3087a))) (q (q (w 0x165c23e80270fde 0x51407586d10d96 0x11cc0998b37093a 0x2b3a016c40b01fe) (w 0x1fbc227827d0a02 0x102c07f8b37004e 0x2d0a098c6b90d8a 0x4c40d18305008a)) (q (w 0x266427281350692 0x113c13e8501123a 0x1ae424e80eb005a 0x9c21d87ef0d8a) (w 0x3fc23d8b3708e6 0x2d02016c1330816 0x114064413194da 0x4c408185f10076)))) (q (q (q (w 0x139419283290d02 0x14240ce81b70372 0x2d1c48e8ad31332 0xb42258b3f0072) (w 0x10ec08c86c50d72 0x11ec59b80270fde 0xb620580ff08e6 0xe45a381a11331)) (q (w 0x46436286b9167e 0x11cc01387ef0876 0xee016840b01fe 0x32613985011589) (w 0x2604098c44f04f9 0x13945a3848f0192 0x1b1435c80790342 0x9c3f7843b0232))) (q (q (w 0x102c07f8b3708e6 0x145a016c03b005a 0x1272064cb47091e 0x113c06480eb0a0e) (w 0xb4273899904fa 0x3fc2398b370076 0x9c3f7843b0232 0x9e36286b90816)) (q (w 0xbf2016c1e306f9 0x154c368403b8592 0xaa423040c98d66 0x4ce0f9854881ff) (w 0x4d613982770635 0xa620a2c7ab0f0d 0x2ce20bbc375054a 0x77c57c419f8626))))) (q (q (q (q (w 0xc941bc84e500e2 0x1b320d1c99915a2 0x6e636381ad804e 0xc8454e8a9509b9) (w 0x23e138808e8387 0x520efc455119d 0x1ec41e0800d0022 0x152210ac1f903ee)) (q (w 0x1502141c375054a 0x108c13d841f073a 0x2dac32e430584ea 0x276a183c7f30942) (w 0x15f21aac18f031a 0xf2c4174383891a 0xfec1c680cc870b 0x12ee255881a8923))) (q (q (w 0x151227dc2410d61 0x151a284c397125a 0x1f841f3857b05c6 0xe444934537854e) (w 0x104613384108a8f 0x2b1a262c1590989 0x1dc1d945bd84ca 0x17be11e84fa8767)) (q (w 0x22a24dc4210935 0x98c53a408b8126 0x195e1328a8c8beb 0x24921e6c5050799) (w 0x4437846598b2e 0x19ce1888b348cc7 0x245233ec59510ed 0xfb454e467f8b2e)))) (q (q (q (w 0x1bc62518a0a8d5b 0x28123b3c2a71419 0x9d4517478787de 0x3de28f80f68f57) (w 0x2ab23eec523153d 0x35c12f481b854e 0xe6210803884bf 0xa0a40fc55d170d)) (q (w 0x9dc3234283872a 0x20a643189428c8f 0x271a423c8b71301 0x242c52648658aaa) (w 0xcf6295833c90ef 0xc1a0efc0e503bd 0x165449d43078b32 0x21a6138886890fb))) (q (q (w 0x110a380c55b0e01 0x10645614443882e 0x22be0048aca90ff 0x20320f2c2e703c9) (w 0x148c4dc42e7893e 0xce64318338901b 0x2c2a460c3971549 0x12ac3f84915910e)) (q (w 0x232e29288ca8fe3 0x25e04b80050135 0x11c4239804705a1 0x198e07886628137) (w 0x1f72378c5970de1 0x12ac40f47dd87da 0x21962cc8864903f 0x1c0243ec54d10f9)))))) (q (q (q (q (q (w 0x153c173470187de 0x20361f8880c85cf 0x2d123f8c5970fe1 0x145c27349238e5e) (w 0x744e145179332 0x102c33b8296924b 0x100c21546778fde 0x3c0098848925b)) (q (w 0x253616d82d09277 0x9e44abc4210135 0x10842654959883a 0xa043e24981883e) (w 0x27c4230498d8f0a 0x24c41fe49b9886a 0x11c09f49c387f6 0x15e24e3c47308e2))) (q (q (w 0x3ac0c84a0384ae 0x7042a1419181ce 0x282e3ee86be940b 0x28362398b370939) (w 0x1c00680110c7d 0x2d3421d463f8f72 0xabc15a8108945f 0x20e404588868213)) (q (w 0xad41d7408b8012 0x28ce18987469073 0x2ea523c2b508d5 0x144452540bb80de) (w 0xf742ec4a4d892a 0x1edc27987ba94db 0x4406f4a758f72 0x2a3620e8007001a)))) (q (q (q (w 0x4ba54ec01101b1 0xaa453c412f828e 0x98417c414788ba 0x10fc299429b8536) (w 0x2a7e19784e494f3 0x17c2552c32f0049 0x14442bc4aad803a 0x221c15189308a23)) (q (w 0x1962498c37906fe 0xa9c2a44ac38612 0x1bc2f84ac78552 0x1534336867c9597) (w 0x1b22336c5190b2a 0x152233ec6cd004e 0x7e422885430a2a 0xe1c04288e88a2b))) (q (q (w 0x7e42a148e983de 0x2be60cd81cc95cb 0x150c57281f71519 0x7c40fa8a8c95cb) (w 0x2cc60fd85449617 0x524a0c9410af5 0x1ec4008800d000e 0x4400380da802b)) (q (w 0x3400386e09677 0x132a370c77b0022 0x96259fc5430ae6 0x130c2a14b41831e) (w 0x12ac3de4b438af2 0x2c1425d4b45895e 0x2c16255855d0256 0x13625a1cb4304b1))))) (q (q (q (q (w 0x1564201881f0c9e 0x112450b464f8336 0x13643268162969b 0x185420180f90c9b) (w 0x71c292819b169a 0x12ac546817b0bde 0x634369812b0aaa 0x23c400a823b0dae)) (q (w 0x34003861901b6 0x143454680f10022 0x2d0c278842309fe 0x9640c68b41047e) (w 0x136421e8a5a8daf 0x3e431288c90856 0x18542ee85db0806 0x12ac0958b4d0406))) (q (q (w 0x14940e3855902c2 0x8fc3694a5b8336 0x23c400a8a5b0da7 0x36c11189230432) (w 0x2a34331888b0c32 0x2c64008800d000e 0x8bc11980f10a5a 0x8f44ed4a5b8dae)) (q (w 0x1b5c117823314b6 0x2c6627f854294b7 0x20325a0c55d040d 0x115459f480d894e) (w 0x1b5e36b8a5b031e 0x107c229853f1561 0x8cc12b80f10996 0x296e36b81f903ee)))) (q (q (q (w 0x132a59fc53b0af1 0x1b5c52d8b3f04aa 0x142c2b88b7e94b7 0x1084249882d0a82) (w 0x7e452d849501e2 0xffa59fc6d703ee 0x2cfc22984c110a2 0x125424980f1105a)) (q (w 0x7e40fb8a5b0842 0x24040e54a5b8dae 0x1ba2480c0f9103e 0x34008800714b6) (w 0x7dc0fc84950842 0x100c4804a5b8dae 0x18aa480c19b0a4a 0x43c22382d9067e))) (q (q (w 0x11ac26e84d9053e 0x24040b1842b085e 0x12bc2aa84030256 0x174c319862510aa) (w 0x66c0e585cf11ba 0x852223c52901f2 0x248c2e7c44711e2 0x185444586190476)) (q (w 0x37406d85e304b6 0x276c0f3852d0966 0x7e40788a8d03e6 0x186212dc6d703ee) (w 0x209c09f888b0b9e 0x79c29684b303fa 0x7e454681f313b6 0x173e0b086d703ee))))))) (q (q (q (q (q (q (w 0x1cbc2e9c2230af1 0x104c3b187af0b9e 0x7dc12d80070846 0x96e52d86d703f2) (w 0x111c10a8a0316b1 0x248c413888b0c32 0x107c3b187af0ba6 0x96c00684230826)) (q (w 0x296c0f3852d0966 0x7e454681f313b6 0x132a10ac6d703ee 0x854008841f04ae) (w 0x1b5c0fb81f914b6 0x85400884230af2 0x1b5c0fc81f714b6 0x2a340f98161169a))) (q (q (w 0x1b4c36b81f703f2 0x85636b81f903ee 0x95e00483270049 0x1b5c265853b1495) (w 0x296c10a8233031a 0x15642aa8732842b 0xc9e29487c084b7 0x1ba2209c07d06f1)) (q (w 0x14ee0068011000e 0x3400880070b39 0x31401b804a8b9f 0xfbc35d40378196) (w 0x3162548b5a8097 0x2142065c7a10a75 0x185229dc3df0d3a 0x1ebc0068011000e)))) (q (q (q (w 0x3c009859c8ba7 0x18622cec8510012 0x20f417645e38022 0x2c6c2db461982ca) (w 0x1b4e19789148c57 0x1b5e15082a70fb5 0xde2149c5970525 0x6640e846e995ee)) (q (w 0xc0f880948333 0xc8458b47638016 0x1494295878a8f43 0x108c20f8540907b) (w 0x1c6c07c87bc9203 0x1dfa48ac1670976 0x207a4edc4b10956 0x2c0d44a0388fe))) (q (q (w 0x296e03883789497 0xbba58bc34d073d 0x101a58dc281095a 0x25d259fc4f309f2) (w 0x7ac2d249758206 0x18cc2334b4383da 0x153c24f84bc96b3 0x16f616585bc897b)) (q (w 0x150a5adc2c912bd 0x3ec5394b6b8892 0x11da5b6c40b14e7 0x21025b7c489057e) (w 0xcda5bec85f0592 0x179a5c1c4ef1332 0xc2c4344b879366 0x9dc1e38a60971b))))) (q (q (q (q (w 0x140c0fb854494c3 0x2e464ea8870971f 0xfea5c9c0cd07e9 0x13f229bc3f90a6e) (w 0x114c289433f867e 0x2e561cb83f889fb 0x13fc2bd4b979402 0x2e6e2b885409733)) (q (w 0x9f25cec59914f1 0x2e7e26688bf05ca 0x3d60f680f50395 0x240a0f6c1ef039d) (w 0x20b2481c4ab0256 0x2e861fd83fd07ba 0x167e2cf85b90809 0x16e63a182410d79))) (q (q (w 0xcfe26c833f09b9 0x13625d1c40b0419 0x186c070840509ea 0x2e9603c81a889eb) (w 0x2e7a5d3c4870999 0x56423b4b9f8696 0x125c5114ba9829e 0x80a511c4cd099e)) (q (w 0x6f42bc4bab8256 0xaac1f04bad837e 0x2ebe2dd8b191732 0x102c4efc19d13bd) (w 0x18f631e84849763 0x23f25d9c45704f9 0x23f6258855f056a 0x4ac25d88ed1681)))) (q (q (q (w 0x206445d87bc91db 0x153c2a887969033 0x136e19084da9177 0x22aa5a0c2810bbd) (w 0x2b3a013c8ad004e 0x2dea270c4e109c6 0x1e02271c15d02ae 0x1df25dac4a9093e)) (q (w 0x10e25dbc4b1095e 0xaac1ce4bb988a2 0x2eee2a285430696 0x2cee078800d1675) (w 0x21ba5dec4ff0ec9 0x285a437c4af01f2 0x14a44374bbf8226 0x1f4424387ca90df))) (q (q (w 0x2f0e2ad87a49783 0x1e022f1c7b70bc5 0x11da5e2c4b1094a 0x14c3a04bc7859e) (w 0x16342c484da9793 0x16362a9879e89b7 0x2f2e344851f0d4d 0x10ca5e6c4490a91)) (q (w 0x198a5e7c26704c2 0x1405e4bd18376 0x98c53140bd8006 0x16362af858c97a7) (w 0x81246ac8d503a1 0x6e2102c5250336 0x1f320dcc5290a4a 0x22ee45d879f0ab6)))))) (q (q (q (q (q (w 0x18525a0c52b1681 0x1e025eac00f0026 0x13725ebc77f08fe 0x1d825ecc19b0642) (w 0x1b963c886e50eba 0x1d76265815d119d 0x13942738079104d 0x99c0078bd28ec3)) (q (w 0x28405185a08f23 0x2d560798b5497a7 0x2cea5edc5590e49 0x47608e8bdd829e) (w 0x2f7e36685250d61 0x2f8629285210e31 0xc9e5f083270e3d 0x1f225f1c0f91259))) (q (q (w 0x1f2612d87370aba 0x2e0a5f2c2331499 0x2a325f3c6630022 0x8bc5464be9831a) (w 0x147c3894beb8466 0x11445f54bed8f3a 0x1b242ae86b297df 0x2fce08389b897e3)) (q (w 0x2e0a5fac1830d95 0x154c3994bf78cc6 0x15742a7873a97f3 0x1c8c28f87d897f7) (w 0x2ffe0c1873497fb 0x1b32102c5590409 0x16344224c018ab2 0x1acc2af86be8b1b)))) (q (q (q (w 0x300e21089c6908b 0x301649185530df1 0x1f5e2ac85530fad 0x1f5c39d854d0e6d) (w 0x1c2428f87388faf 0x3026201881e980f 0x1cde2ab855f0e6d 0x1cdc39585590f35)) (q (w 0x1c7428f87d08e6f 0x1c4c2af87088f37 0x445468bf69817 0x3400386e697ef) (w 0x121c4a246e78022 0xeb62ad83ac981b 0x10e2373c7930dcd 0x5544ec4c0f84fe))) (q (q (w 0x2f5c2b74c119592 0xd4c03d4c138f0a 0x2fe203dc0c1018e 0x198c44540c197f6) (w 0x2b4422c839c818f 0x2f921a9cb190b76 0x121c4e3445981d6 0x2fec06087cc97cb)) (q (w 0x57c16884788183 0xdf2024c1530092 0xb841f241539526 0x1cc428d873882bf) (w 0x2fe613b83a088f3 0x1f0628c851b0f81 0x54a60ac5210fa9 0x213a0a9c28f163e))))) (q (q (q (q (w 0x3fc4c78a0f0b7a 0x2c7c52e8a931006 0x16f64dc8425051e 0x1f0a0a9c42502a5) (w 0x10ca3e0c7c1182a 0xa3c1be4803883e 0x2c7e09e847a9373 0x3407880071539)) (q (w 0x2b065608b62953b 0x1dda533c23314cd 0x1ffa60ac7290abe 0x98c3c64c17887e) (w 0x306614788c70f1b 0x63c60dc44d119d 0x1e341804c1d81ca 0x307e23f866e8f1b))) (q (q (w 0x173a610c0db08f5 0x19fc3cc45cf8d3a 0x2cc45b86d29847 0x9d45084c25865e) (w 0x22e007808a9423 0x2c6a58ec5251639 0xfbc06243f187e2 0x116610a8458818b)) (q (w 0x28c2434c26d10d1 0x14742d84a3184f2 0x145607385148b63 0x3d257cc52515f1) (w 0x16645bb40f58a3e 0x2dde1368b8c9637 0x2eaa5a0c4ad1681 0xf5c30b4b8d8aba)))) (q (q (q (w 0xcae13a832a8c2f 0x4ba526c0eb1499 0x147c47440d581aa 0x23a606b8b3e825f) (w 0x193a3d0c5570f41 0x1574481464f8a42 0x13f613984fc9207 0x18f259fc55717b1)) (q (w 0x148c0e1463d8832 0x186625886188387 0x13d2511c0ed1445 0x4c04544f58a32) (w 0x28c61368a308117 0x2c6a3f1c4a10fc5 0xfbc1d64b1b8942 0xfbe2828616875b))) (q (q (w 0x23a2195c2a70655 0x14ac3d046178836 0x13f613584fc8f43 0x70a474c52b167d) (w 0x2d1448a41c387da 0x12f62cb84bc87db 0xc6248ac981173d 0x8457a431984e6)) (q (w 0x55459d4af5924a 0x1cc41408728967f 0x2eae13284e4973f 0x2f661fe8985073d) (w 0x101a613c3cb0d15 0x280c0c08823082a 0xc243f8418188fe 0x1fc61c38694880f)))))))))) (q (q (q (q (w 0x1f7c3df84ad0f01 0x1b4427986cc8fbf 0x280e2508c169047 0x5be23b816f05f9) (w 0x2c340a981190b79 0x60c203415394ba 0x16f619783b6880f 0x2c4252ec9e904f9)) (q (w 0x305e443837d0d0a 0x1b22614c4a90ef9 0x15f240ecb39103a 0x157c3ca4c2b90a2) (w 0x30043594c2d8e62 0x248c2ac85e29803 0x1cb42ac87a88bc7 0x1cb42ae87a4985f))) (q (q (w 0x30ce02984ba9863 0x2b6a506c0db1419 0x156c3a24c358592 0x1d3c2aa8752986f) (w 0x1c942af87449873 0x1d1441c87409877 0xe0420948398e9e 0x1d34253874e8827)) (q (w 0xfe023803e987b 0x29324cbc99704f9 0x30fe5f288f102a2 0x9c413c82df06ed) (w 0x2f92620c99d05f2 0x2e42621c8f102a2 0x6ec56b4b918aea 0x2d465a8874095af)))) (w 0x2e7a614cc290f79 0x4c6c98d0aa6 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053941280395296874),(18,118761685926023),(19,133604488495215),(20,1572959),(21,21270183535853054370889599715434233906),(22,972895730301067431),(27,8117486230121823314068),(28,72846525446946367144100034),(29,1058466322915647630),(30,114363102093451),(31,114363102224523),(36,581900130816645208529855160458),(37,113260301639771),(40,12322888963682015502343),(44,932356186829086859),(47,542280306276273031219602743439),(53,9187577560622870315189),(61,6936786505969716838540),(69,107214665932886),(71,9298244509316563935374),(75,117659959279767),(76,963886330949066886),(77,8707921672962785788108),(93,8043492070650799120522),(94,981886983952621703),(96,138554170097787),(98,12322906976431257542726),(99,626472924476817994559859818664),(100,138550948642939),(101,123157383315624),(102,8412728724089973891266),(106,247606446115881703097323814922),(108,873790146729820294),(109,873792345753075846),(110,873796743799586950),(111,124804368777350),(112,14905419600110310195234),(113,873793445264703622),(120,107214464712872),(122,11437526291494759424041),(123,108203325463027739284398121),(127,1117024664621293736),(131,819750800968704134),(132,8707727987383959412811),(139,1053968769527734371),(142,1049464069583937707),(143,136905573990569),(144,8412683685342639022215),(151,4722911475605000609830),(152,75264229494205887253414082),(153,1121523865061171383),(154,131955691233486),(159,837765199746654346),(160,1053937981860438154),(161,1053944579064422538),(162,136354475982937),(163,8855486620551492485288),(166,128452353101016640017219596),(169,74962330121229603585056975),(173,8117486213078185050250),(175,9298167940976811344081),(183,71335294263840300300902575),(185,100067437764751),(187,70428415467721786926940354),(192,34714767716475112885402438281566097306805923577890),(200,131953543487662),(204,93696104717477773628850195),(207,8892344068353730928655),(209,1094498968695120058),(212,837769598330101906),(213,1089973376620331187),(214,129208119705714),(220,129203220439095),(225,302092129818918422061672448022),(236,9187519004480590389422),(237,616564265785070719723181228206),(239,9298280541963685331113),(242,571983915489858026226276548746),(246,11437526326129711169558),(258,316947410733078338533331492890),(260,2596450522304369832750904227741722),(262,9335174031210683580598),(263,6973675491067398676618),(266,139104932995265),(272,66801195268999683409158331),(274,1139547610761617589),(299,68916926151810173283926151),(301,128655343706227),(303,29922832695026112912244742),(308,14942313105852063088706),(321,1121514518809747640),(326,75264192600716640590979254),(328,968391031765778567),(329,128150749096656005726191675),(331,963883583378350214),(332,69521204589670402503540930),(333,8486479672687237652682),(342,1573039),(344,2028466290842674116885172300431366),(347,127007620407462),(348,262466865186225991416331452422),(349,55501962291568291390370549320192196678),(354,15101239507),(360,981897982156300426),(361,8634062630277010899082),(362,4746653365566915466453483746033858),(371,37783285803524145908793424),(378,864792845495984296),(381,1085491219147604166),(386,136904567423190),(387,36876702132791713634959448),(396,123159598211278),(403,133056343490679),(405,1135044011537080521),(411,981902380739747986),(412,599233709292125307270466224332),(413,1089990970819895442),(414,38690090862203210962714679),(415,61816606602597945616106508825640992818),(425,626472924476808986263375249577),(426,8892199938323725557814),(440,1121520016703504534),(443,74962293209726508034818248),(449,1139539913106628796),(450,8412728727937257545882),(455,9187505488733838868674),(461,1117015867454570701),(470,12765628834750780792858),(473,133055739748507),(480,9187505475537685807239),(486,1139544312226996437),(487,8412710713539151020189),(489,9298240006267967611082),(496,9335079443521531822237),(497,104579868836962329917358171),(499,76473265980763713637466300),(502,747786514375139103323181146126),(503,76473524289237686672859340),(504,12322888959833724805134),(514,194620672491619),(515,37783101309046414865981454),(516,194621209395299),(518,15705358563),(519,16242229475),(520,16242262243),(521,118211593576471),(534,1013430326776037530),(539,1139539913509396685),(544,7626502960197445134173203719413799),(545,2535600816102142132265419658395682),(547,163354646046384696539016463816118745096239),(556,1139543762806513837),(557,1117024664621465768),(558,1080992019110232232),(559,1117020816129196200),(560,1117024664621220008),(570,8670987641972487217325),(572,1117019163908300858),(578,13429788193594314162220),(584,68917073743778261719703746),(588,1080994218401956012),(589,1135037413930541228),(590,1135039063399170220),(605,11142315338119512449038),(606,37783285803524145237590064),(610,130307833077937),(621,111829918476953285426864178),(624,9187573052623585460403),(625,1121528813870096557),(634,4505254168279410255556399132841752717999538210),(637,12953501750),(638,9187564041576979701936),(644,136904298897592),(648,9335169527061367193780),(649,72846340947976033335263408),(650,9298280542513239957673),(651,9298276039463032750258),(667,9335079445721897255100),(669,1139534415615557826),(675,68917073748282960992985282),(677,1139547611097039006),(710,138553096355963),(713,15643415502336132235358),(717,14351864145614343323654),(718,9335079445721964413084),(719,262474119626695491017844785186),(720,14942159955973048975366),(721,15089733908562725388294),(722,15089887040847405711394),(723,118211594494102),(724,127243796441494256620191782),(725,3481969),(726,2810167),(727,3547451),(728,13872528070710125060152),(730,14794739135668052885538),(731,15938563407515485061214),(732,1753174),(733,1139547611231617208),(734,1094495670428688586),(735,14647165200672710262850),(736,8892357587952868188354),(739,11179303436498420744286),(741,3547439),(742,1049462423001170121),(743,98967590600860),(744,2393596696664114803993399022370838),(745,1035926881885814886),(747,3547447),(748,8412728726839155589314),(751,886400735498758529246915125295),(752,3350845),(753,8929061900173704495227),(754,2596450522304369832749255295909910),(755,8892357587952331268290),(756,3318091),(757,896342341883292443312474710090),(758,15052993570294320398402),(759,1581110),(760,86871217619078),(761,1139547609687875765),(762,1026942225639629000),(764,2810191),(765,3481935),(766,3514703),(767,3383639),(769,3449175),(771,3514711),(772,12654961856915196657678),(773,3383643),(774,3416411),(776,3514715),(778,1035908187906162790),(779,37783396502000237560561704),(780,232756908816962640674497576974),(783,7969961829225159319755),(785,3449191),(786,3481959),(789,2596450522304369832744856712462374),(790,3383659),(791,7084401006900703273116),(793,3481963),(794,2974031),(798,307042983687456028022492430370),(799,1116991675178483832),(802,131957100232815),(803,123708951339206),(805,3383667),(806,166077403523400071160957372669072148611110),(807,287236849716500806075570118703),(811,1026942225236975816),(812,13577366650333239574576),(813,103669742959008987713650758),(816,21270102391356941145964689790048338000),(817,1026919683100868776),(820,114363101438023),(822,37783396492997436017180732),(823,2596457951153826611659595391418460),(825,1121528814205788361),(826,15906644173),(827,73450914556265487358607560),(828,15495841549746455822430),(829,136904298914000),(830,127004197142634),(831,14020088508102268911676),(834,15101264077),(854,12618090910408166268950),(873,8966144560948835467414),(874,819735405792378934),(875,1094495120404390089),(877,136354543091917),(878,15101296721),(879,5111781311226121239412233716981960),(880,927840490828922958),(881,963869287847886934),(882,539769061058762446553242501160),(883,981883686357368922),(884,65289927305004256930644102),(885,5111781311226121239412233716990152),(886,64080595611984007657504902),(887,837771247530205330),(888,13577366650333038239821),(890,1085489020191482032),(891,1139547610761887925),(892,1135006073687965820),(893,1425454),(894,1053929181941653603),(895,123156980178993),(896,38689980141205272815878223),(897,131956831797359),(898,128657893744687),(899,1139539913106604205),(904,136353804632183),(906,136354475720823),(923,133055538217083),(942,9298244509318241558704),(944,9003105606937009922230),(945,9187311814154826997899),(946,9003105606939157643476),(947,1089990971021205705),(963,103367400792108542938767439),(966,8412692695292820635790),(968,129205704016046),(973,1117024661198004336),(976,111829918476942290041921591),(981,9298280542513911234761),(992,136355684073591),(996,133056611958907),(1003,138554706968699),(1005,1094495120471548102),(1006,12618090910408166268998),(1007,131956832059503),(1008,1026942225639678146),(1009,13208413754460270772294),(1010,131954280636463),(1011,3383655),(1012,968389382498336903),(1013,2941231),(1014,3449209),(1015,1094503917638443206),(1016,117658214146137),(1017,13872496542763753201752),(1018,15237587132714522099806),(1019,3088695),(1020,2596450523211359444474287763423288),(1021,108505556931442195259129912),(1022,36574286196931022469922886),(1023,2596450523211359417449391464316984),(1024,1058466873409683663),(1025,127008962789574),(1026,972895730972352647),(1027,1026940026280878283),(1028,136354878374007),(1029,2596440617272824533274312479211590),(1030,284758853980834210783664201807),(1031,91277958128501720202207274),(1032,15790989454925808648286),(1033,15839617219),(1034,68917073721256414755258518),(1035,128657491705979),(1036,131957100691567),(1037,9335137988668561154249),(1038,6125867118507732708662749092511791),(1039,13355929156955920621615),(1040,9298276039463032791218),(1041,1135040157608517749),(1042,118211527385238),(1043,837771247731761298),(1044,8634067138824709456076),(1045,1139543212648366288),(1046,9187505493132019597506),(1047,8412728728488691384474),(1048,1139547611231568050),(1049,103914385932346),(1050,132506252411087),(1051,1581102),(1052,7018293144695921616968265065185306),(1053,132506252411081),(1054,133055269232695),(1055,3449143),(1056,119861130018911),(1057,8892357580805304344770),(1058,119859250970747),(1059,9298276039463033012434),(1060,105562915291270),(1061,68917073748282960456048834),(1062,9335079445721628926146),(1063,1040449725382910154),(1064,9335079445721964413122),(1065,9335079445721830146202),(1066,3481903),(1067,1139536612692541596),(1068,15101296841),(1069,1013426478418231374),(1070,878304192523108507),(1071,117661569892447),(1072,139104060383445),(1073,14765744323),(1074,114852565094406983399596124),(1075,16980418780),(1076,8486488679886492393677),(1077,1117005969500332110),(1078,117659959279735),(1079,316949526095008244352936173582),(1080,9335079443522806939842),(1081,3416445),(1082,118210386387095),(1083,8412701700842472407194),(1084,14315123807345938333762),(1085,16980418748),(1086,37783396492997436017147960),(1087,2535600817311215543840439949131810),(1088,131955221053551),(1089,131955221332079),(1090,977398780709625990),(1091,14430003350),(1092,136352328237175),(1093,1139547611231699122),(1094,1094504467595583658),(1095,8302030243596516425840),(1096,2842967),(1097,138549069357177),(1098,136352327803005),(1099,2941271),(1100,1139547611231748312),(1101,136352327802993),(1102,8301989706254349467760),(1103,7674777888649368551558),(1104,1040450275608092807),(1105,76473745596118427319787714),(1106,131956831969391),(1107,990912328639307915),(1108,131957100101743),(1109,126457662914671),(1110,128656686170223),(1111,8412683685340961161351),(1112,113262583472175),(1113,886401642488316187993707167782),(1114,1089999763288154211),(1115,16309330130),(1116,1573047),(1117,138554170359931),(1118,16711983288),(1119,132505715417264),(1120,616567287988934789903635005634),(1121,309521584070648513799190675530),(1122,1040445877024571527),(1123,1040449725315760270),(1124,3449203),(1125,41376927422660527183644410260121501718),(1126,75264635363109006095352008),(1127,9298244509318241452204),(1128,91580484731311107074310191),(1129,1094495120471548054),(1130,2393596696664114799487050347364366),(1131,1139539913039519898),(1132,128107534688406),(1133,1135043456143368307),(1134,3416435),(1135,3088755),(1136,91277958146518317667762190),(1137,2474741208495294065993138800574534),(1138,936862532081139847),(1139,916113412504594915006008148018),(1140,111829881506892948957519927),(1141,2973999),(1142,32340979549718945017839630),(1143,126035018231867612016033842),(1144,1139543212648317098),(1145,1139544862318485724),(1146,76472970792326687528386754),(1147,1117027414004408500),(1148,2974011),(1149,139104060407989),(1150,109411771653779054783848495),(1151,3416427),(1152,16711983320),(1153,316948317316762585062955171887),(1154,1085497268072218825),(1155,1013428127551529110),(1156,1139539913509036205),(1157,14698438810),(1158,139103255109851),(1159,1085491220020134095),(1160,1058466323049865370),(1161,8412692695292619317442),(1162,8892326058356624605360),(1163,8412728729038447247554),(1164,8412728728488423030978),(1165,8412728725739174199490),(1166,133605831188693),(1167,136352327213111),(1168,123709890977984),(1169,837768498281513018),(1170,118211594018951),(1171,68917073748282960992862402),(1172,14497218752),(1173,1094498968963555482),(1174,886400735683257500131486654502),(1175,1058466322915647686),(1176,8412710711340798935190),(1177,8412710711340798976150),(1178,1139544861244612796),(1179,120410617782426),(1180,1085485721589465289),(1181,13087801478),(1182,2596450522304369832769048921391130),(1183,9335169527061367455961),(1184,139104597278893),(1185,70730278001252019864174786),(1186,1085497268072095913),(1187,13356005721448725102666),(1188,1121528813870252208),(1189,76171219020335037466517712),(1190,981899631557959818),(1191,12654997890110799101974),(1192,9187577559523492823249),(1193,1085494518957400233),(1194,15348267597156779409502),(1195,8671001163217602461900),(1196,129207985979598),(1197,316949526759163110043612012594),(1198,111228886720091576758796392),(1199,114363102478471),(1200,15975411822828426936342),(1201,118211594469465),(1202,616567892894588977933727752392),(1203,1121520017039089872),(1204,123709823778905),(1205,1121523315976634537),(1206,9187577560622870356153),(1207,1121523315976364201),(1208,1121529913046130869),(1209,70126220951341723301773506),(1210,1040455772629491847),(1211,1121530463808970968),(1212,1139547611231781084),(1213,8412728726289198473410),(1214,15101263965),(1215,1058469622188753101),(1216,16175112368),(1217,1139544312227045589),(1218,15101239504),(1219,8670983144970466771151),(1220,76473561164708137047490754),(1221,851278747542053002),(1222,76170813065839330475040839),(1223,1040450275608510671),(1224,1121528814205984976),(1225,123709555384477),(1226,15975411823378518392854),(1227,5132063720829625326867595944067266),(1228,133605831123122),(1229,70730683825120790760251596),(1230,8634058125577939419334),(1231,9298244509318241714380),(1232,9335151511563212128465),(1233,5132066196407620016681475903127746),(1234,9187573055923462799573),(1235,123709018448029),(1236,127558852591655),(1237,623997044324487282064988283088),(1238,1139540462862344379),(1239,990912328639324365),(1240,1040449725516660871),(1241,9187573055923462873301),(1242,76171292834334579537576138),(1243,76171182131347190535807180),(1244,1040450275608486038),(1245,837769594638655542),(1246,626472924218563573681246240962),(1247,1139543212648267957),(1248,9335169527061367455956),(1249,8412728721890615034050),(1250,8620620839985193217753103737831494),(1251,8707921672960638042284),(1252,8929206035155875651785),(1253,1085494518957662409),(1254,111834013685666696307564594),(1255,1121523315976626377),(1256,930969599633477189230127407157),(1257,132506990485703),(1258,132506990485680),(1259,623996742166823858302160109778),(1260,1094504467595583690),(1261,128656685785135),(1262,1139544311555875029),(1263,1139544311555612853),(1264,222108463186019),(1265,1085496717980950733),(1266,118207567044679),(1267,819750800968704151),(1268,1040450275608510665),(1269,851282595832750218),(1270,8966104026352293486731),(1271,1058466873409224843),(1272,127008761258150),(1273,1067481768171782315),(1274,601710194387062244390360170690),(1275,1040450275608019079),(1276,9335137998014275797193),(1277,1139543212648243401),(1278,8929215044004330766538),(1279,8929282601297611768013),(1280,8892357587952868163778),(1281,2596450523211359430959640590614584),(1282,1121523863249158325),(1283,76171182131347189529133243),(1284,1049462423001104585),(1285,103371201069098900751310918),(1286,5111761502371808633840335143911558),(1287,8929264583050610270409),(1288,9298244509318174744777),(1289,1139543212648308937),(1290,972895730300870791),(1291,8560329705972183711912),(1292,1139544862318362829),(1293,1121523315238314134),(1294,136905572950073),(1295,1094498968963571890),(1296,1085496717980852429),(1297,75264524556531677361733805),(1298,71032730754029767500349595),(1299,1121523315976560841),(1300,70126220951343373106135234),(1301,76171514204269013838307544),(1302,623997044361412295409798979800),(1303,8523413693231168536710),(1304,8892389116998885998797),(1305,132505178595520),(1306,1094495670428213395),(1307,2596450522304591288283421685301330),(1308,599231896087867832412541731028),(1309,1135041812513849533),(1310,1139540462862180509),(1311,1139539913106366621),(1312,9335174030111171870889),(1313,1121520016703463627),(1314,626470506330048875623198916802),(1315,896305464738879200475201789994),(1316,626472924476817990714052501698),(1317,837769598330101899),(1318,9335169527061702738093),(1319,136904298856649),(1320,9187573052624927908041),(1321,75264598474127207284015278),(1322,819742003734659211),(1323,623994928667413969166757707983),(1324,73148683047312037668110543),(1325,972895731106341011),(1326,571997214891525551191091675330),(1327,1058466323519676623),(1328,8929237562002467578061),(1329,8670987639222433071242),(1330,76473745672681269380055234),(1331,1139544861915488429),(1332,1121530462131069129),(1333,5132063721132041249219137427275970),(1334,68917073748281861346967709),(1335,1040445877025063113),(1336,8265136760399987286172),(1337,1121523315976298665),(1338,1135043461781430389),(1339,127006881923177),(1340,930969599633477189230731780152),(1341,1121529913046376658),(1342,9298244509318241714379),(1343,1058460275534569670),(1344,5111783787106199801156788100366530),(1345,76473265980768111952462018),(1346,76473450479740094625972418),(1347,1085495067505270953),(1348,8634058129426297249993),(1349,851282596369686674),(1350,124806650757288),(1351,1089990971155439762),(1352,1040450275608486035),(1353,74962256293719262833090758),(1354,3039575),(1355,9335169527061703000269),(1356,819752450638798982),(1357,8744783628215627874498),(1358,1026919682631073959),(1359,1099011914909573335),(1360,911162559004888583535002779696),(1361,8966090515553747280019),(1362,1094495120471548039),(1363,8966104026902922125513),(1364,9335079445721091997890),(1365,9335174022963675136194),(1366,711651764051501194),(1367,139103322202320),(1368,9335079445721628868802),(1369,1139544311153000629),(1370,1139544312226742453),(1371,1085495068377874637),(1372,596757225045801650684908077250),(1373,75264044999737504878420162),(1374,1121523865061171369),(1375,139103322218654),(1376,9335151511563211866289),(1377,13577366650333239566384),(1378,614091710584585833374241325254),(1379,136903225057464),(1380,1094503917571096746),(1381,711653963410260102),(1382,8412728729037172129949),(1383,9187577560622870315190),(1384,133605831155925),(1385,1094503917571219669),(1386,981904030141407378),(1387,139102986346675),(1388,1490998),(1389,120960977551507),(1390,616566986015765833424005963970),(1391,1044962122311000233),(1392,936862535235526815),(1393,9150598491436939395284),(1394,9187577554575019221164),(1395,1085497266528559277),(1396,11142342387754756030478),(1397,76472970792326687394119834),(1398,916112505662633731795905372215),(1399,1085481323207401670),(1400,7969961822627082592394),(1401,69823878784448976383066262),(1402,73148055835457595490033799),(1403,873796744135131270),(1404,11437499272096421175318),(1405,8966135548799832473746),(1406,73450582456316567458594962),(1407,8523413684433464967302),(1408,1835201),(1409,1835103),(1410,32644945066125572801159182),(1411,2474726351099091641501567884279822),(1412,1835167),(1413,1121521114201645228),(1414,1040455773166624934),(1415,68916852324294334302339214),(1416,69823878766432928203858114),(1417,76473561110659443088392348),(1418,111829918476951087208980562),(1419,1117027412326662344),(1420,1139547611231748280),(1421,13577348635934797389872),(1422,11437499272096421175334),(1423,1058470170803527819),(1424,127008760782983),(1425,1040450275608436886),(1426,1139531115805270173),(1427,1121528813870399654),(1428,68917073748281311054282909),(1429,995409880751382670),(1430,9187505490382569357407),(1431,1302623),(1432,75264635255001721230229672),(1433,111829918476951087208980530),(1434,1121528814205796553),(1435,129207784546474),(1436,113260301246479),(1437,1026919682631098536),(1438,1058469622188712090),(1439,1067478468093370536),(1440,108202661326189092844003375),(1441,123617129618052973334986786),(1442,128658296397871),(1443,98967590600862),(1444,213862662881379),(1445,105565197271208),(1446,75264524642109965081100456),(1447,1094503917571063974),(1448,1035945575865385031),(1449,1094503917638443174),(1450,127008760193063),(1451,995415378779332754),(1452,128452869835063674763231274),(1453,1058466322915647623),(1454,9298172442927037055132),(1455,1139547611231781052),(1456,8486321992267675230262),(1457,9335151511563211866284),(1458,1135028616763613340),(1459,1135030815786868892),(1460,7969961829223346978962),(1461,1121530463808970936),(1462,9187573052624927580329),(1463,1085496716705767594),(1464,111225898279992691584794671),(1465,1094498969366208720),(1466,133605830893749),(1467,8486515704233438339277),(1468,133055537987707),(1469,1121528814205984944),(1470,1058463573800632415),(1471,72846193360509896266252482),(1472,981871587366658123),(1473,8966135553199758000274),(1474,1139544862318485692),(1475,616567590700032066023480500418),(1476,1499294),(1477,1094503917571219657),(1478,11585037196439035723823),(1479,1121529912375124149),(1480,626470506071744914045481230512),(1481,68917073743777711762563266),(1482,136904298954965),(1483,9187564041576979857602),(1484,1139547611231649980),(1485,9335174027911947329752),(1486,113643491687329515422146616),(1488,9187505493131415535773),(1489,9335174031210683621558),(1490,950361788171845811),(1491,1139543212648169648),(1492,129206173704365),(1493,134156727894211),(1494,139104060121269),(1495,626472924476817976968210743453),(1496,9335147005214604058805),(1497,72846377841457033391915177),(1498,131955220668523),(1499,126457662529583),(1500,1121523314097201318),(1501,9187577550176570228920),(1502,76473745663672971553325268),(1503,70126220951324129169359015),(1504,9335169524304802873450),(1505,128657893843035),(1506,131955220668463),(1507,1062978719373934731),(1508,113262582947855),(1509,136351656935543),(1510,1121528813870317752),(1511,15571148995),(1512,1103507265045233832),(1513,122407096840672632358789126),(1514,126456924520550),(1515,8855491110951476633678),(1516,1117016417009008840),(1517,105565599522931),(1518,1026919682966642856),(1519,133053122068599),(1520,126456051982451),(1521,7261394826717245441077138673819695),(1522,76473450479738993033724076),(1523,601707776203323071159241900200),(1524,8892353066758370107560),(1525,1139535513248047272),(1526,1117012566570098778),(1527,76473745618639724662497469),(1528,128655343992955),(1529,614090803558139169737283010694),(1530,131951998935087),(1531,73450656238788712510881960),(1532,1117015867454496968),(1533,138550948356203),(1534,1135043457754038391),(1535,1080966169043017775),(1536,133053390504059),(1537,8671001163215454716076),(1538,9297996781647895527547),(1539,1116994974384054330),(1540,109412029912708484048576559),(1541,981886985562972214),(1542,9335137998015349399721),(1543,127558852329543),(1544,1094503917571096749),(1545,63143441561285572801942744025963020348),(1546,981897980947685454),(1547,69823878811471124239122582),(1548,69823878775441777262977166),(1549,76171219020334484220641449),(1550,9298244509318174482601),(1551,21270183535852147602728917345766195292),(1552,71032730740514567887077510),(1553,940906973449409311594649436220),(1554,8966104026349407748235),(1555,1013431426891595834),(1556,1053968770467225702),(1557,76473265980772509730488508),(1558,1035947773545898086),(1559,133055940870267),(1560,128657894359163),(1561,11142315349115366932527),(1562,1058466873409659027),(1563,119859653337195),(1564,133056612008059),(1565,119859653853307),(1566,128658297061487),(1567,626472622208528154501192302766),(1568,614091105900292572028834799814),(1569,76473450479738993235148974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514833,get4 s2514833 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514833 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfa5cfc8631841 0x308661484a7095a 0x30a636384a70d91 0x1d343928c090ea5) (w 0x6f411c4c098e9e 0x1d403b84ee988b 0x311e2a9878480ef 0x332624c91d07c9)) (q (w 0x8f40144c4b8652 0x12e02586be8053 0x16441ad835d11c5 0x3344af435b8b16) (w 0x1fa21aec0091606 0xa4600282910676 0x262219dc00515e9 0x300a3f4c271091a))) (q (q (w 0x1a02471c41d01da 0x33417c4af58796 0x313602082fe9807 0x2c0c19283731805) (w 0x3341b9800f189a 0x300e0078b03064a 0x2052627c50112c9 0x205618580cd064a)) (q (w 0x31460d2833309dd 0x1b1c36688c30d95 0xd843258b1498a7 0xd6c3f987fd0cba) (w 0x10fc36688b511b6 0x258a1adc6c90d9e 0x2c54298827f063a 0x1f9c32587ed0fc6)))) (q (q (q (w 0x163c2c2866b0ce2 0xeda1b0c43f0806 0xf74340461f8c3e 0xd861b088648ce3) (w 0x13cc58a88df0fe5 0x2c0c1c083930d9e 0xd862798360916b 0x272246fcaf51605)) (q (w 0x16ac4ae49638722 0x1fcc15786650536 0x16442c283811186 0x1ff2332c43f08fe) (w 0x98c17c46698cd2 0x11fc33047f384c2 0x16143d887bb14ea 0xdd2330c43f0b22))) (q (q (w 0x2cb23fec26504c2 0x4c2f848c38d8a 0x23dc49a495d801e 0xf2449f80eb02ba) (w 0x272452c84989393 0x2c0c53083c9127e 0x1b7c20f8a7c8933 0x267c20f86ea8dbf)) (q (w 0xdd460185f08dd7 0xddc17286ea9393 0x1322375cc41050a 0xef252cc41f0842) (w 0x2c0a53ac2cb007a 0x200c5494b1587f6 0x2bc406f8b0c9007 0xeda548c28f1522))))) (q (q (q (q (w 0x24fa549c829059e 0x300e1c985d905c6 0x315e3688c5587f2 0x263a62cc5d91099) (w 0xa43584c5b864a 0x317e004895c98bb 0x24fc18e802b0da1 0x201c17181ef076e)) (q (w 0xe4c1c685d90d9e 0x162c2c785850702 0x1b34362885f1606 0x250a015cc5f18ba) (w 0x200c36349af935e 0x2c0c1c988b506da 0xfe4365831d10be 0x179c20886c90d9a))) (q (q (w 0x1b1442f89af0646 0x315c5818c5f162a 0x317c58a86c510be 0x2ce457448b59606) (w 0x4e433386af0b96 0x11dc35985350246 0x66c27981ef0d96 0x201c36785e705c6)) (q (w 0xe4c1c685d90056 0x163c2c885850702 0x1b34362885f1606 0x22d458a8c5f18ba) (w 0xeec5498aca8057 0x2c0c012837912fe 0xac1fc413990be 0x2c0c58a8c571606)))) (q (q (q (w 0xae62f86c510be 0x199e13182bd0bb1 0x19863d786610f69 0xeec1bc806f16d1) (w 0x54c33048b58052 0x176420e87b9136e 0xfe458183810726 0x2c5418183130616)) (q (w 0x1986581802b10c6 0x218c330886718a9 0x1e2a330cb03162a 0x200c363835b0cca) (w 0x1b2c1a183b705e6 0x2c5436280cd0626 0x1b44431802b1606 0x1b2420886cf1046))) (q (q (w 0xd6e58183f90cc2 0x334332ca5f07f1 0x218c5818b150d8a 0x1b14596835b0056) (w 0x21321adc02b10c6 0x218c36283130932 0xd6c0158b150cc2 0x218c3628b2d1606)) (q (w 0x5cc266402b8056 0x2c3460c899b05be 0x3e406a4173909e 0x15ac2328033082e) (w 0x66c0ca8429085e 0x9fc23e80f708ce 0x31041bb84031666 0x192c43981730d8e)))))) (q (q (q (q (q (w 0x197432f87e70c5a 0xe341c881ef0a6a 0x16442c2890f0702 0xa4581858b0b1e) (w 0x3174362804b1082 0x1b2436686cf09e6 0x314a019c4110056 0x1b2c279804b0cd2)) (q (w 0x25a436686c70806 0x2104581803302a6 0xac36486cf0096 0x110459940338822) (w 0x1f9c32587ed0856 0x100c25c86410c86 0x54c23f86c7087e 0xcc18183130d96))) (q (q (w 0x16442c286c90822 0x12c4208b030b1e 0x1b3436784f318ba 0xafc2ec40338056) (w 0xd744ae40d584c6 0x2c0c1c680d50bb2 0x5ce362804b1082 0x1b44019830b07f2)) (q (w 0xac0258b03162a 0xcc1c983f88067 0xce01588411606 0x210458a830b18b1) (w 0x2c0c01986c50096 0x26c2015c02b18be 0x1d40e685f100fa 0x14d427884e90326)))) (q (q (q (w 0x18dc31885d70fda 0x7bc1c0858f0b0a 0x1704365403398ba 0x218c5818033128e) (w 0xedc02282af116e 0x22d4015832f0776 0x9dc4238401081a 0x1b2436786d11052)) (q (w 0xfda019c02b065e 0x22dc58180330cce 0xce015832f076e 0xcc4d786670c3d) (w 0x2c0c19788b7076e 0x17c2019c02b10c6 0x217c53a8adb12be 0x3ac0db8036832b))) (q (q (w 0x1d410980b90352 0x229c015802909d2 0xca41a7834d105e 0x2c0c58a830b019a) (w 0x1b1442f802b10c6 0xa658183f90066 0x2c0c43189af07f5 0xfd2019c02b065e)) (q (w 0xedc01986670c3e 0xa40158867065e 0x21435e40339606 0xc2c1f780cc806f) (w 0x217c58a81cd8626 0x2c0c01488670066 0x26ba014c02b10c6 0xcbc1c989670c3e))))) (q (q (q (q (w 0x217a019c8631606 0x218c01480331186 0x176409c40298056 0xcbc45b880112fe) (w 0xa401588631606 0x200462581948067 0xcc42f86c516fa 0xac58188630052)) (q (w 0x2c5418589188053 0x317c362804b1606 0x1b1a014c0291082 0x237c014402b86c2) (w 0x4e60c68b3a8067 0x65642782dd1335 0xa458183130dd6 0xcc362804b1082))) (q (q (w 0x1b2c0a9802a86b7 0xf0c364841106b6 0x214436886cd0d9e 0x317c420804b12c6) (w 0xcc58180290d8a 0xb9442783768057 0xc4c1adc9c305ba 0xa43628c5f1082)) (q (w 0xd76019804b1606 0xd8658186710051 0xd8413e89851605 0x12c4b186c518be) (w 0xd860198b031082 0x2be21fbc1ef18b9 0x1acc1fb85330fee 0x1b1c2078a07087e)))) (q (q (q (w 0xdd44c7807d05e6 0xfcc06683451266 0xd7436583610616 0x214436884f30056) (w 0x2c0c2c7858512c6 0x1b1402588410052 0x1b343678c5f18ba 0xa14428402b8066)) (q (w 0xdb4206884686bb 0x17642fa8647109e 0x2104015804b0696 0xa43628c5f10a2) (w 0x2c0c1fe80331606 0xcc02588411512 0x19241fb899486c3 0x10fc27584b90326))) (q (q (w 0x263c23f86c7081a 0xc941a8807d0da2 0x33440a884d0d96 0xd8418183f30626) (w 0x163c2c885850d92 0x1b1402580291606 0xac3678c5f18ba 0x1aba1b0c0331082)) (q (w 0x195c1e943f781f2 0x1f8a220c91d108e 0x191c13f81ef0ff6 0x3174581838102e6) (w 0xcc02583610d9e 0x100420586c707fa 0x21441ad86cb0882 0x317c36280291606))))))) (q (q (q (q (q (q (w 0x12c1b0802b1082 0x20144e441738066 0xe441428aa3120e 0xac3628b0302e6) (w 0x5ce019804b1082 0x11dc0e8813b07ed 0x202c314847d0bae 0x64c57b843f0fc6)) (q (w 0x13a4363827f05e6 0x1f4200840b06ea 0x1b2c220832506a2 0x33440a8257109a) (w 0xc2c1f98313061e 0xac1b081730606 0x2c0c2c785850d9e 0x1b1402588410052))) (q (q (w 0xae0198c5f18ba 0xaa01fc03f027d 0xcc4208b030cf6 0xd444c788cc82e7) (w 0xc4c18780cd068a 0x317c015839302e6 0xcc420804b0d8a 0x101a014cb030052)) (q (w 0xcbc4bf402b80a6 0xe344338a6b0bb2 0xa659780288067 0x12e13b83291051) (w 0x5ce06f80e31419 0x2c4212bc0b313dd 0x22f21adc7db0ffa 0xd8607780e903f6)))) (q (q (q (w 0x112421a811303bd 0xe041fc41df969a 0x101e150837487ef 0x12663da876f04f9) (w 0x2bea025c9170095 0x15ae13382650026 0x26a2c2c2e312f1 0xb8c238458b890e)) (q (w 0x164628f871a8b1f 0x1c2a30fc5950d4d 0x16543e9462d923e 0x128c3e346318b32) (w 0x308c3cb4643976a 0x8400e837c8c8f 0x16542cb87d08c93 0xff436285e68cc3))) (q (q (w 0x1aec38086c88cd3 0xf6433446718d7e 0x1c2c294874c8cd3 0x1abe566868c8cf7) (w 0x1bae346874b1599 0x2b34340478b8722 0xeb4100867e8f73 0x18cc308866b08d2)) (q (w 0x165c14988110fea 0x1862100c02908fe 0x16443e5429380a6 0x20ec56643ad847a) (w 0xb9448e83e88b23 0x164233fc9f50816 0x1f6e120868d0e96 0x19fc14c834516b9))))) (q (q (q (q (w 0x1f6c34047e396ca 0x1fb620e89568fcf 0x19a63ed86690fcd 0x1f6e138827307c9) (w 0x1d1a3f3c50312ed 0x1d3a3fbc2410cd2 0x19c23fdc7410952 0x202e36386b10a52)) (q (w 0x3e429485c702d1 0xb9462445c78052 0x1bd2411c9f50816 0x12b43a646f585c2) (w 0x26940af48418e82 0x19a4360415f9356 0xad410046698fee 0x1fde3a8874f0403))) (q (q (w 0x217e35182010d41 0x19a43fbc7f70e81 0x22d61e181fd0b1a 0x2222461c8b714b9) (w 0x1d1435a88b50496 0x2ed4321877e916b 0x22d633488b50c87 0x179418e81ff0755)) (q (w 0xb9c03e83750a5e 0xff418188250542 0x1a4c3878acd0cde 0x1e043bf87831826) (w 0x8f41e1877b17ae 0x190c4aa88730c1a 0xa40fe858d0cc2 0xdd418e86708a5f)))) (q (q (q (w 0xf741fe831b0542 0xf0c297885f0482 0x190c33081fd0b1a 0x20da297c8b50cd2) (w 0xea4307863311fa 0xf641ee88c3063a 0x11fc43582b51796 0x14bc1d688090f36)) (q (w 0x7f42c683c3047a 0xeb601488b50cd2 0x1de43d282010f4d 0x80632181fd0b1a) (w 0xeb4100823d0e29 0x80645a86690786 0x1b9430b82b3128d 0xb9c25e8185087e))) (q (q (w 0xa743238303043a 0x21cc27c84f707fa 0x255460f8acd11fe 0xf0c11e8bed0d2e) (w 0x1e743cc87930cc2 0x1ddc3c780290f2e 0x163432188b50402 0x1d42100c66903fa)) (q (w 0x2d2407b42b38cd2 0xa7443f887901ef 0x1cf4385874d159a 0x13dc4fa874b0db2) (w 0x15b423e84190902 0x118c26983c30ade 0x19e4311895510e6 0xf8c4da43ad8052)))))) (q (q (q (q (q (w 0x16921f1c02913ae 0xd042f6887901ee 0x1bc43168a030a66 0xa741f1874d087e) (w 0x1b6439e870b159a 0x86c10e874b0e92 0x118c26983c3075a 0x255430682010e82)) (q (w 0x188c3fa865d0c82 0x163433486610cf2 0xf741ec82b303fa 0x1ad412580290d1a) (w 0x128c3a840f78eaa 0x146c33f869e8437 0x8043a0821b01ee 0x78428b42b38cd2))) (q (q (w 0x12744f8837d01d6 0x2b344fa840b0512 0xf743a588890e9a 0x86c07b851b0566) (w 0x1d5433482010e82 0x1f8c10040f78e8e 0x305c07289e683c3 0x127422089f1047e)) (q (w 0xf644fa840b0fda 0xe243fc421b87ba 0x28415884f703de 0x14418e83ab0752) (w 0x126414e82a106ea 0x1bcc3d987bf0e3a 0x255430683030f02 0xa43ef88110bfa)))) (q (q (q (w 0x3bc20e85168567 0xd0419981a88683 0xeb6566829901de 0x61427b89d101c1) (w 0x12fc2d082b10906 0x28421f80510972 0x1adc35586b10146 0xea436186c70d76)) (q (w 0xa841ba831d0756 0xacc12083ad053a 0x18342fe86410cba 0x1f7c4aa88110fea) (w 0xf741fe83030436 0x16341e181e107b2 0x3dc11e820103fa 0x14601486690cc2))) (q (q (w 0x1b3a050c21b0cfd 0x28440480510482 0x3dc1008669047a 0x14458080f680a3) (w 0x1d1412086be80a3 0x4c42a0405180a2 0x28e1ec83dd1202 0x16341e186430fed)) (q (w 0x2b32070c66903fa 0x294433f88230842 0x38602880e113ea 0x3de4b28a691741) (w 0x1c2c1d581ff0bc9 0xdd403e8093063a 0xa84412856d03ce 0x3dc1fe84f1158e))))) (q (q (q (q (w 0x24044aa88730c1a 0x1a3456686b50052 0x7f42c683c31202 0x14407087df0e8e) (w 0x2d9437540938cd2 0xa2426f81da81c3 0x28c56688c3089e 0x38407bc3d907ba)) (q (w 0x1a040288901049a 0xa2426f843281c3 0x28c56688c3089e 0x240407083d907ba) (w 0x19ea070c74700a2 0x24e07080930496 0x13bc070c0710ddd 0x1ad2098c3790506))) (q (q (w 0x14a43d140938126 0x76e2cb8750830b 0x904049c6690126 0x3dc0ffc68103c3) (w 0x1440498901047e 0x202a100c1e10d82 0x2b1c09881f3063a 0x10343408acd07fa)) (q (w 0x24c48081fd0786 0x86e10081e100a2 0x15045b282a91741 0x1ea14ec90112ca) (w 0x2f41e080490462 0xccc26f80950006 0xa8441281f306ea 0x7fc56683fd158e)))) (q (q (q (w 0x7f410d829d0a06 0x14404989010cd2 0x784360820103c2 0x8fc48080f68093) (w 0x165c12086ca80f7 0x12633480930092 0x1ec34b40938e8a 0x1ee02880930092)) (q (w 0x19bc3cb847d0135 0x1c4c26f8529183e 0xaa4150813306ea 0x1a5c1ee8acd07fa) (w 0x1ec3ca829d09e2 0x1e4c0fe858d0786 0x1e642cb87770946 0x14404986690092))) (q (q (w 0x126024878f0052 0x1c0430683e30f99 0x1f4c25187bb12aa 0x1d5a028cbfd0052) (w 0x18c43ec407b8092 0x12412086d08127 0x1ee3c5804980f6 0x1ec05ec2410d01)) (q (w 0xccc11e81a881ef 0x4ce07788b70682 0x1ec0998a6d01ed 0x12602481fd0726) (w 0x11fc47e407b8e8e 0x1ec0248b0081ef 0x1ee029886e8093 0x1c02099c2b5128d)))))))) (q (q (q (q (q (q (q (w 0x7ce42381e1863a 0x285a0ffc89b0ea1 0x80620e80e9083e 0x13ba10dc2e10991) (w 0xa761bc8afb00e2 0x29c2158c48713a9 0xf7c3a342b384e2 0xeb602483418d1a)) (q (w 0xeb21e0c4ff12d9 0xf7c58043e3817a 0xf8c02483ad0833 0x1b3c2cc86ca8093) (w 0xdf40118afe875b 0x2142011c28913e2 0x7843d843e38722 0x2b920f0c77b116e))) (q (q (w 0x1ae2220c40d08a2 0x7f4024856b0116 0x22543ab404986b2 0x23fc27885ea8117) (w 0xad44aa8c1f0e02 0x12fe0248724897b 0x12f227bc0490d15 0x198404944bd8052)) (q (w 0x1a3411d84f68127 0xad4184829289ef 0xa43f2874f0ea2 0xf9413c89aa8527) (w 0xe863ed834b0742 0x306a27cca5b16d1 0x24040af452f81ca 0x9f4122872e82bf)))) (q (q (q (w 0x1d1c1ec83dd1422 0x2b322b6c04909ee 0x90c100456f9422 0xf641ee8a1104fa) (w 0xf9417083a08b43 0x15ba0afc15f0696 0x1d1c1d0c5a10e5e 0xf9627b856d0092)) (q (w 0x1ca439984790e01 0x2b34536883a8adb 0x13dc121880903c2 0x2474423831d0ada) (w 0x1241f2808b081a 0x16420f0c7470786 0x1d1c1f2c3931202 0x7863a284f703c2))) (q (q (w 0x78411f83a10e59 0x7ca2b6c04909ee 0x15b42068479123a 0x1ccc39d87390b2a) (w 0x8ec02483c30e52 0xe840af41f383c2 0xe4c2f383fc82bf 0x11e6397872d0743)) (q (w 0xf942b6c2470d81 0x57c206891d08f2 0x13dc0f98049047e 0x8ec395415f83c2) (w 0x784024815f03e7 0xf7453688c282bf 0x18cc09941e187b2 0x1c041d4879b0c1e))))) (q (q (q (q (w 0x1443a78029056a 0xf6404583c30e82 0x21d418e840107ba 0x2b340f0828906fa) (w 0x2b32028c41d14da 0x1441228a6d0046 0x1c943a382430e96 0x12427b88bb02be)) (q (w 0x137c4e78acc8047 0xe4c05188c31202 0x2ee2028c3d907ba 0x1443a340a381f6) (w 0xa54081843a81f7 0x13dc07d80228267 0x3ee0a082168047 0x12f2011c0230e89))) (q (q (w 0x1cd439c87090a3e 0x190c39487330e76 0xf0c11e823b0126 0x8c02488bb02be) (w 0x8e011804903e6 0x8c028856d0e59 0xff2011c4f70092 0x12e4396830314da)) (q (w 0x10fc1d4860f0b56 0x1ce439882b508fe 0x1ca4399873b0e6a 0x24c32183c30e5e) (w 0x91c35a40938052 0x211c18e80930283 0x57c011840d123a 0x8ec27b80491176)))) (q (q (q (w 0x2474423831d0126 0x22ec0af8023081a 0x1d12049c04909ee 0x24c0f0c72b0476) (w 0x75c46c40938092 0x139c2a28541104e 0x182c335856909e2 0x4c418e83330752)) (q (w 0xa41e18393159a 0xad423f85970e5a 0x1ca4399873b0e6a 0x13ba098c40d0e5e) (w 0x91c405831d09f2 0x1240988393081a 0x22ec0af80230126 0x1d5a0ebc3c309ee))) (q (q (w 0x90c0eb81db83b6 0x12445d80930262 0x8ec27b815f0046 0x13dc45d815f0262) (w 0x15b401180930092 0x22ec27b80490262 0x784049802302be 0x8fc25f40238092)) (q (w 0x2ffc03d87308127 0x8f441d80a10e12 0x8c27b8a6d159a 0x16542c687290e5e) (w 0x1bec024873b0e72 0x24c25f872d0052 0x8ec0a080938092 0xd2c14c40938126)))))) (q (q (q (q (q (w 0x2ffc03d40a1868a 0x1cd42cb823f0df6 0x1cc438487250742 0x124394873b0b1a) (w 0xe4c480805107b2 0x85a028c02909ee 0x12740aa80ab044e 0x137c1e9809b05a2)) (q (w 0xaa4150854106ea 0x2b3441d83dd1742 0x8c02883931202 0x138427c407b89ee) (w 0x1441c9824700f6 0x1aca011c0230126 0x90c02480230496 0x12439640238046))) (q (q (w 0x8e011856d0046 0x12401183df0d15 0x8a028c0490e5a 0xa449e40238682) (w 0x14411d802280f7 0x1465c086c88047 0x31a049c18f0271 0x115426440ab951a)) (q (w 0x1c9c11d873e818f 0x1f52011c0490046 0xd92024c51f0a4a 0xa41d541318052) (w 0x50601483a88273 0xdaa0afc02906d1 0xa41b341d78052 0x7ce01483ae83c3)))) (q (q (q (w 0xbba113c02905d9 0xa417542ed8052 0xbbe01482f085d7 0x1792178c02910f9) (w 0xa44ad43658052 0xda601487f486cf 0x16da1b5c0290ff1 0xa433c43a18052)) (q (w 0xeae01489548753 0x164a1d7c0291021 0xa415d43e58052 0xcf6014833c8577) (w 0xb9a104c0290411 0xa451b42e78052 0xc1e014830688f3 0x19ba25cc0290c31))) (q (q (w 0xa433644bd8052 0x13de0148902897f 0x21ba27cc0290c55 0xa4102456f8052) (w 0x16460148a02840b 0x1ffa2c9c029183d 0xa441c45a18052 0x1edc5d086a48053)) (q (w 0x2e542f345a58ee2 0xc5c3b887b7159a 0x2af22d2c5a50d4a 0x99c5d545b788aa) (w 0x13fc249827d0bcb 0x18a22f5c86712f2 0x181c0af461792c2 0xde01b86b08c33))))) (q (q (q (q (w 0x2802314c65b0261 0x209a315c5e5083a 0x9541b0463183a6 0x179c4c088bd03a6) (w 0x18ac27385e507f6 0x16044a781e086c3 0x99c20e85e68c57 0x191e07c88d48c87)) (q (w 0x2f3c1b084231401 0x57a32dc3610a72 0x160404280f90c12 0x22e438546098b06) (w 0x2d443a080530c12 0x63c37d87430e9a 0x1b52330c17b0312 0x1bec11e80530c12))) (q (q (w 0x34370818b0502 0x1b8c00385d30022 0xa6c0bd86611696 0x144c53e84c9092e) (w 0xe4c1c085e7105a 0x198611e856a8c13 0x182439f86698476 0x108c1cc85eb0cb6)) (q (w 0x17ae1b085390a06 0x24c12c823f1315 0x98c39f84ef08f6 0x2b741338265001e) (w 0x140c29c853d0bd6 0x288a049c3610846 0x140c5f34361831a 0x19a45bf453d8eca)))) (q (q (q (w 0x179a2f5c0931202 0x17ac04989010e7e 0x16945ca809307fe 0x1d410986308127) (w 0x151417a84e88427 0x1aba17ac501068a 0x24c3a5873f0732 0x74c17a43ff87fa)) (q (w 0x151408f834509d2 0xffc1f985e70a02 0x1d2c39f80930b4a 0x245c1cc883a83a7) (w 0x2fdc41a802287ff 0x74c1ec80bc8bd7 0x198413e46098126 0x63437a823b0c12))) (q (q (w 0x20ec2db89010bd6 0x169404981d3171e 0x90411d885c8b6f 0x16dc1e589171216) (w 0x20ec480809303a6 0x8f42b587b88b6f 0x74c52c823b0482 0x16dc1f983990b4a)) (q (w 0x217448540938126 0x28e41e589270b4b 0x28ec2a283930b6f 0x85412984fd0a12) (w 0x94e45e82410476 0xe5c1c983990b6d 0xff22dbc2410476 0x16dc2a48259098e))))))) (q (q (q (q (q (q (w 0x24c26988bd04a6 0x16de4318b9684a7 0x16dc1e585a5122d 0x8ec12a898109fa) (w 0x26a129c2530482 0xcea12ac3150982 0x2445ef433b803a 0xa460e3883d0522)) (q (w 0xe3c2088af11619 0x1dc43db82bd0592 0x1240018291051e 0xa460e38327107a) (w 0xaf6208823f15fd 0x1edc548838f057e 0xaf22dbc28f0ee2 0xa443a985b7059a))) (q (q (w 0xc9c41e828f0092 0x15c5ef4291838e 0x71c1938291118e 0x192454842bd907a) (w 0x1241c987a88b6f 0xaf42db45eb907a 0x1dc414888c70bd6 0xa460e38327107a)) (q (w 0xff442883c90ecd 0xaf63b887b707f2 0xc6a2dbc1bf03f5 0xe4c34283fd141e) (w 0x20f414881c7064e 0xcac48b42918092 0xaf61fe82bd07f2 0xcae15a812b0971)))) (q (q (q (w 0x1edc1c982bd0521 0x12441e84b30ee2 0x46c28942918f52 0x6fc10a850b03f6) (w 0x7ec51685c083f7 0x1ea41c98977179a 0xc9c14887cf0892 0x1edc0e38049107a)) (q (w 0x92c38f40498ee2 0xff2024c6cd0092 0x125457341fb922a 0xaf628589768523) (w 0x17ae4c881591291 0x14da304c2410d99 0xb8c23b453787be 0x182630487528c93))) (q (q (w 0x82232dc0e708c1 0xa8c49742098256 0x2d41de4661854e 0x19b635687448cd3) (w 0x19be5e48309044d 0x17e61f885f90f0d 0x1ea2d8c4f30b61 0x30aa03dc5570642)) (q (w 0x265a338c4870562 0x9dc18a8a31089a 0x2ecc522467984e2 0x15140de857a8cf7) (w 0x2a540eb467f8a1a 0x112456e89768d4b 0xc545d0868c8d5f 0x1d2c045873f105a))))) (q (q (q (q (w 0x20d4366c74703b6 0xb4236ac74703b6 0x1b3449446e185ba 0x1b3448b83f88dc7) (w 0x1d1c3a5873f062e 0x26a372c1db0dc6 0x245c1a8840f12a2 0x22c0e984d3145a)) (q (w 0xc5c18a86d50d9a 0x1cfc0ed86e30bce 0x1b341fc87470e96 0x66c38546eb8e8e) (w 0xc74125872509ba 0x245c41486b50cd2 0x3141758745055e 0x189c31085fd11ba))) (q (q (w 0x1d3414084030852 0x16042bf843d0892 0x74c3a5873f0b06 0x1b543a087430116) (w 0x1b8c18b83150606 0x1bac3a7874703b6 0x18344be814085d7 0xc8415a80c50bee)) (q (w 0x74c2bf86e50e8a 0x1b343a3808b03b6 0xc0c36a87410e86 0x316375874f0dc6) (w 0x31414089730e99 0xc5c375841105d6 0x74c269873f0dc6 0x1d0c3a3808b03b6)))) (q (q (q (w 0x282062c6d50e82 0xc4c2f385c1145a 0x3143d5874b0e7e 0x1b343a381d309a6) (w 0x1b341fe81db0116 0x3b45a5408b8e8e 0x1d1a050c0ef01d2 0x54459d40c590b6)) (q (w 0x74e2a281bd023e 0x31413d826f1099 0x22c17487471252 0xbae22a8a8683b7) (w 0x133c249845305a9 0x1fcc5d384cd1292 0x19cc2298b9a85ab 0x1d1a310c90110e2))) (q (q (w 0xfea313c1ff0732 0x76c04583c9054e 0x22c313881b0e8e 0x1fcc554466983b6) (w 0x19a404587470626 0x23e45c646738142 0x31617480c48d9b 0x1b563a5873f04f9)) (q (w 0x1b8e13c826d1555 0x1d1c1cb80c50daa 0x76c045867303fe 0x241454140c58cd2) (w 0x19a6062874083b7 0x1e1c23e89c50c09 0x160c2c08281101a 0x66c32646738806)))))) (q (q (q (q (q (w 0x160c2c0857f01f2 0x1584430889c8c9b 0x1d1c18b84b30116 0x1bae004893a8dcb) (w 0x31426984111451 0x2c0ad46ef8dd6 0x2b5c0d480750472 0x13a42bd8249048a)) (q (w 0x130424a86ef0ea6 0xd0c1a7834d0bb2 0x121c1f986eb1402 0xc5437284210116) (w 0x2b44500415b8e8e 0x1d1c21083f30dd6 0x1b94243815b081a 0x20343a1434f8116))) (q (q (w 0x56c3a6834f0ea6 0x17641a188290e8a 0x19a43a786eb1402 0x1b94210847d090e) (w 0xfcc1c080c50116 0x1d320adc747062a 0x11f4260880d1452 0x1d3c3348743018a)) (q (w 0x1d1c18a808b150a 0x20a43a2893f0702 0xe341cb8a850822 0x314045827b04de) (w 0x1d1c3a9831507e6 0x13062248bce869f 0xc5c04585611139 0x22a372c7470966)))) (q (q (q (w 0xd0c1a746ef90ce 0x1b34392434f8dca 0x2b44200820b08ca 0x86415a84e90326) (w 0x20a42bd847d0e8a 0xd341a189830e9e 0xd3c3758a01150a 0x56c37d86ef0cd2)) (q (w 0x160c2bf83f3062a 0x56e3a380c50116 0x1d1a1a7c0850e15 0x28a2366c15b130a) (w 0x1b9613e85d90556 0xce2377c3db07f5 0xf0c0a043398792 0x180423e860d127e))) (q (q (w 0xad43c3880d0642 0x1d343a183390e8a 0xe04045857f0bb2 0x1bac06287410e8e) (w 0xf6c54b46018e9e 0x180420886e48de3 0x1bac05086f1150a 0x1d4c36680c50116)) (q (w 0x19cc5ea46018e8e 0x243ad84c10ebe 0xe04334882d0e9e 0x18041c9875302b6) (w 0x22443c346738e8e 0xad419087af0282 0x1ec43c989910786 0x10843bd88670f12))))) (q (q (q (q (w 0x22c2bf83390ce6 0x1b340ad8381018a 0x1d1c30083930ea6 0x18040ad808b0dc6) (w 0x214447946738e8e 0x20ac409841f0a72 0x56c0458673090e 0x18063a386010732)) (q (w 0xfea315c19b0c55 0x1c92339c74702b6 0x58c09586b5048e 0x119437d86370b96) (w 0x10040bd80f302e2 0x1b9445f843908fa 0x56c2c1857f03b6 0xad415182ab0d9a))) (q (q (w 0xf6c3a783c90e8a 0x1bac339885113f6 0x1d1c3a0808b0142 0x15c42644171818a) (w 0xaac0b8840d0eca 0x21441e483e313f6 0x180437580a10ce6 0x1d1c045815b0d9a)) (q (w 0x25e41718aaa82b7 0x183405281f282e3 0x411385b30bee 0x2f24095812d0612) (w 0x1b6439e87510526 0x118c06285830afe 0xc8415686fb056a 0xe4c3a180830102)))) (q (q (q (w 0x63a3815b03fe 0x160c337815b0ea1 0x17ec15686fb018a 0x160400081e10c0a) (w 0xe4c3a183210702 0xad40ad874703fe 0x40b887528003 0x1b541ed826d04f2)) (q (w 0x56c31381ff072e 0x28e2000c08b0e8e 0x189c36a827907b6 0x22c0008745072e) (w 0x1d1c0ad81ff0726 0xf6c136827902e2 0x189c0ff83970daa 0x6045874702b6))) (q (q (w 0x1c2c200819b0385 0x92c5148725069e 0xc242fc874d048e 0x15fc12686fb1792) (w 0x9b43a18381018a 0x15dc29c87530ea2 0x12344bc89ff0e8a 0x1b541c9808b07b6)) (q (w 0x1d3c31381ff072e 0x1d1c0ad86690002 0xf7c34640018d6a 0xfe2040c7470116) (w 0x604087470002 0x1502040c7fd0eb5 0x2ac2041c97702ee 0x204c3b5408b9076))))))))) (q (q (q (q (q (q (q (q (w 0x15c44828850814b 0x125451e40c587ea 0x25ac5208410825b 0x1bb20adc4551132) (w 0x340038493144e 0x17ac4c88a8d0022 0x108c28687411086 0xaf42248bcf02b6)) (q (w 0x14345a5417192ee 0x15242a0849505d6 0x12545a541778992 0x2d2a0e1c17708aa) (w 0x2cc20edc17708aa 0xb04125827d0a16 0x38c35a805705fa 0x5dc22a845314b2))) (q (q (w 0x18c17e40e383b6 0x9f412581f385ba 0x29642bc857d0a16 0x1c220ffc00b08a6) (w 0xa4e1f687310ade 0x15f42858b2b04f9 0x2154149804d0af2 0x296400087c907ca)) (q (w 0x2d14193817b08a6 0x5dc07181ff0df6 0x2d7c20788f1030e 0x13340ed814f0522) (w 0x7cc13e41ff8386 0x15e42be850b048e 0x2964071800b03fe 0x13340c3817708a6)))) (q (q (q (w 0x38e0e181db0522 0x9f40f9c2dd12bd 0x29642bc857d0a16 0xa44071817708a6) (w 0x3ea071c1c303b6 0x24c412387630176 0x2c4c1a2824505aa 0x214424984870986)) (q (w 0x17cc112862107c2 0x3ac0bb845314b2 0x14342a281bd036a 0x23fc60440bb81c6) (w 0x93437d8b450756 0xc9c07580010a96 0x11f4286854503e2 0x38c05d84870f92))) (q (q (w 0x3ee438857a8177 0x14342a280bb1759 0x214458940bb81c6 0x2ec5cc82f507c2) (w 0x15140de81f101f6 0x114c22a80e30a1a 0x1cfc0b88a5902ee 0x204c1f340bb9466)) (q (w 0xb6c04d40e3890e 0x23241d4417188e2 0x2ec3a0417789b2 0x76e2d583e48387) (w 0xeaa0ffc60703ad 0x1134267422591de 0xaf60de8a04855b 0x1522160c4310a81))))) (q (q (q (q (w 0xf9216ac5410b6e 0xa1c49742eb8c66 0x14345b142f584fa 0x112c289432781d6) (w 0x203a1f6c85107ae 0x224c3674465895e 0x152e4e988508987 0xbe22d5c91507f5)) (q (w 0x18641d745b385ba 0x12f2256c4ad0502 0x245a25ec54d09e6 0xa8c2fa45b7862e) (w 0xca2f9c2fd05fe 0xb6431e40338722 0xbae175846a8bef 0x17e60ae85750935))) (q (q (w 0x57c2d6c5ad15f1 0x1f5c1e487368c03 0x15f40a884728c33 0xb3409d847a88e7) (w 0x189e2078c3e8c43 0x214229bc2350a6d 0x5b45f246379426 0x218c1c1827c8cd3)) (q (w 0x30ba337c72f07aa 0x30ba339c34d1326 0x1f243378673126a 0x20cc30485590e6e) (w 0x19be30485590ac2 0x19ce03e83811371 0x30bc39b83d510b1 0x91c39b466f8cde)))) (q (q (q (w 0x142c48985488d9b 0x1b345bc46d58a86 0x1b8e3f089148d9b 0x5da052c4870149) (w 0x228c42641778806 0x192616d86488dcb 0x1f12375c001075d 0x1e3a380c7310aa6)) (q (w 0x1fcc3ac47158abe 0x3b45c385ea8e3f 0x1d6e18482ec8e6f 0xe723b1c4c10edd) (w 0x25241a688bf0bce 0x1dc64c08b6b179a 0x2b023bcc08502bd 0x165437c477b89fe))) (q (q (w 0x206c428463f8c7e 0x29644268aaf07f6 0x16543c1477f8626 0x1d4c61c81768f03) (w 0x5de000874f0e9a 0x3ea3a9cbb30a25 0x2baa07dc2730a16 0x28e23c1c2730646)) (q (w 0xfe4557834d1806 0xba41c780ba869b 0x85c12289f28177 0x155411d874e842f) (w 0x1a322aac7c90c12 0x108459f47878446 0x1c942ae874e8f13 0x141419484e88abb)))))) (q (q (q (q (q (w 0x1e2e40b80c10aaa 0x201c13e85bd0db5 0xfe442c85550f16 0x205c1e4886710c6) (w 0x1614416478b8182 0xfe443188670f16 0x205c06085550792 0x2abc61845859862)) (q (w 0x161606088170b0a 0xf542be82170779 0x1a64057c22b015e 0x1e1a10bc585155e) (w 0x141454d40af815e 0x216449a857d10c6 0x2bc43d856d0792 0x2be2c282170aaa))) (q (q (w 0x1d3a10bcbc30f1d 0x8ec057822b986e 0x8ec2c240af8b0a 0x15b405787568adb) (w 0x2bc2a7874e815f 0x9dc51840af8ada 0x15b627f84e48a9f 0x293a0e1c2150385)) (q (w 0x9dc1f74585861e 0x13f613a84fc87df 0x1cda129c2530001 0x128c3ad47378982) (w 0x3ee13d80fa8eb7 0x22ca3c3c7fd15e1 0x9e43f4478b8942 0x1e9e28c88e68f1f)))) (q (q (q (w 0x291a3d4c8a71525 0x130435747ab8ab6 0x16c62ca85b08d5f 0x1e0a371c9810dc5) (w 0x29644a5478384f6 0xdde52c83768f6f 0x28aa14cc7fd0531 0x21ec1f347bb9202)) (q (w 0x164628d859087cf 0x171a3dfc273189d 0x3a433d45c7895e 0x1ee291807a8cf7) (w 0x2f8a13cc2790cf1 0x148c3004679894e 0x191e29486468c03 0x12b225ec5190979))) (q (q (w 0x98436a44ad8a4e 0x164e2cb85928a4f 0x3ea062c4230189 0x146c3c540fb84de) (w 0x1e2e136878e8dab 0x1eaa3c7c54d0f4d 0x16642c847a78952 0x9ee13d87be8b23)) (q (w 0x9e20e9c90103a5 0x14a433c427984da 0x191e25786468cf3 0x164a25ec5950979) (w 0xe4c0194593893e 0x95618982548067 0x300a0bbcc3d02ed 0xb6c1fa43f387e6))))) (q (q (q (q (w 0x1d7c2ad876a8f57 0x15ec1728b5e8ebf 0x2c414a80de8f7f 0xcbc61286d306fe) (w 0x1a842ad86968f93 0x1f4e26f83748f9f 0x250a3eac3cb0d51 0x280418a8343150a)) (q (w 0x1f66557886310ce 0x1e7a24bc4970999 0x2aca3cec79d0b2a 0x187c354479f845e) (w 0x1ce42ca873a8c3f 0x1cee1208b468e73 0x1eb63d685530e59 0x13a23edc23d0d19))) (q (q (w 0x2b5c33147e381c2 0x1fb624e809a8fd3 0x5c4266811d0991 0x14ba08ecb370912) (w 0x1d1a297c1070226 0x292c09f47f38466 0xccc0d384ee8feb 0x1c242948730834f)) (q (w 0x2e640ae89788e13 0x18d631a822682bb 0x3162098c2810261 0x994115822110f6) (w 0x205c1ed83d70046 0x2041ae83748443 0x26b4115408186b2 0xf8c2ec83fb05c6)))) (q (q (q (w 0x8ae40b88bb0ebe 0xd763c9855b0f61 0x1b3401182210101 0xfe41ae822b1176) (w 0x20610b835d0456 0x6c03480310571 0x11c43c4847a8037 0x2cc05888488063)) (q (w 0x826255820880d3 0x85e3a884a10e99 0x178a110c82d185d 0x8ae07780e901da) (w 0x23ec0a8866f0471 0x12341e884770afa 0x1f5c2aa86cd0586 0xd765ed86088573))) (q (q (w 0x27f423b848d071d 0xedc1de83430086 0x27ac23b4471859e 0x156e161848d0afa) (w 0x8fc11083d108e2 0x1f5c2aa86cd06ba 0x18242ac87270456 0x10c11f855a8443)) (q (w 0x11dc1e888d70572 0x1b3416187d7091a 0x18641fc422b8aaa 0x4fa110cc2f0442) (w 0xef402180b9049a 0x1572021c46f15b6 0x88410a8899150a 0x114c13a827104d6))))))) (q (q (q (q (q (q (w 0x46c2458c048573 0x16dc27e8549166a 0x9d4138826b105a 0xae4060858d08a6) (w 0x11c64dd872286bb 0x32227ec5530ead 0x1eb22adc6fb049a 0x1eb21aec2b906ba)) (q (w 0xd7428185410732 0xae611084530572 0x1f841a58ab707d5 0x17942a08917079e) (w 0x2ea21aec0ef0a06 0x46c60280ed0bea 0xd742f285430dc6 0xd76110858d0182))) (q (q (w 0x178e1a587e11571 0x18662b582490f21 0xd761ae84230bc5 0x14041f582e50435) (w 0x24042a08917079e 0x86e2c6822106ba 0x86c20f89170f59 0x88406086190b1a)) (q (w 0x2634314421b8572 0xb9638085870b12 0xd76438841d153d 0x1f845b7816f007d) (w 0x85420e80bb0bea 0x1b8c5c28157090e 0x13fc2f2835d0046 0xfc33488f0807f)))) (q (q (q (w 0x2e142f286e302ae 0x205c17481c309fe 0x179415c835d0046 0xfe110821b09fe) (w 0x195c00586311061 0x74c17484770dc2 0x121c48081c30b76 0x2b5205dc4ff170a)) (q (w 0x5b4274813f0016 0x17d43178477036e 0x2ef40ab841d07c2 0x2e1405d834b0dc6) (w 0x85415c8817090e 0x88410d84ff0bca 0x215c438403f807e 0x8542f2803f07aa))) (q (q (w 0x88415c821b09fe 0x21c41ae8304807f 0x2ee27f85e50792 0x5b63c9855f0e5d) (w 0xaf422e8bb11745 0x214438a416f81ce 0x13fc2f280bb02da 0x5b41f0868b0442)) (q (w 0x88427f85e50176 0x20c40da8a8c8177 0x225c0eb416d8ada 0x16e414080850852) (w 0x11b40a38023182a 0x7c41068c0b0802 0x10f401f85870b12 0xc7405d844f185a))))) (q (q (q (q (w 0x88440b848f02da 0x16ec01fc11f0156 0xacc247882d1132 0x88427f85e5102e) (w 0x51e05d827504e2 0x2d7c0a383c90d31 0xfc44c41478442 0x179405d8275175e)) (q (w 0xf5440b848f09fe 0xfe1108b5f028e 0x5b637d824d1089 0x57c30286251682) (w 0x302c60a80850502 0x10042368b0b05f2 0xa8c1ca85b90eca 0x30b401f8381054e))) (q (q (w 0x2ebc40b83c1091e 0x161c5af814707aa 0x9cc11084ff0bca 0x78201fc0bb04ea) (w 0xf5461d4147863a 0x88405581f90472 0xe643f98575175a 0x74e01f80bb04ea)) (q (w 0x13fc08f87f30155 0xfc13a8575175a 0x8840e980bb0792 0x47c05582331876) (w 0x88427f8bad03a6 0xfc2ba80bb04ea 0x74e15585ba807f 0x88405d803f1632)))) (q (q (q (w 0x2ee16789ec807f 0x15220ebcc470e51 0x154c39341f1905a 0xfc3d6421b8eea) (w 0xfc2c687d5054f 0x309c15342b38aa6 0xfe01f858d0566 0xa9e205896b0061)) (q (w 0x3bc07480ed1809 0x31e24480c68567 0x2764564805f0085 0xe7418588690076) (w 0x198452f83bd04fa 0x140c035403b8592 0x11c45a0855a8087 0x150c3028b0b0c4a))) (q (q (w 0xb94380843d0262 0xc7402184010816 0x9c413b839d12fe 0x75c28183810b0e) (w 0xacc1ac80eb0076 0xfc2c680c10436 0x20b43d6405f8442 0x17e159821b00be)) (q (w 0xe7413e8c1116ed 0xb243308a5f0076 0x17a436e82ba8077 0x16245a084090c36) (w 0x2fec01f822109a6 0xb5c2c681d70746 0x181431285fb0ab6 0x25fc18e85870262)))))) (q (q (q (q (q (w 0xec0eb8381105a 0x30410d82b306b2 0x1ae110803f0b1a 0x1ac238824b0191) (w 0xd6401d8701131a 0xacc0608221007e 0xc201dc58d0436 0xec2058a2514e6)) (q (w 0x8844168b3d0586 0xacc10d80c10b1a 0xe3a01dc7ad00be 0xec2dc85bd0586) (w 0x3042c6803f0442 0x13ba01dc2b30436 0xeec57b806f01be 0xcbc01282cf06f2))) (q (q (w 0xfe43d640258b7a 0xc201dc03f0076 0x185c215405f8086 0x30b4605808501f2) (w 0x16240d48075077e 0xd4a035c1930b0e 0x268c20682e3155e 0x2c64155845508a2)) (q (w 0x198c08f8a4912f2 0x205c0ae80af15ae 0x13fc2f2803f10ce 0x8e2098c2210076) (w 0x7e40fa8827146a 0x2bc56b86630262 0x8845cc815d102e 0x4c601d803f10ce)))) (q (q (q (w 0x11b461d8b250d81 0x7e40fa8239041a 0x20b40738b9902ba 0x25e4098848d023e) (w 0x219c11084ff0bca 0x5b20ebc03b007e 0x10f42dc80e700d6 0xedc418840108a2)) (q (w 0x2c64155827d0686 0x20b40eb835308da 0x4c4246811f071e 0x88427f85e512f2) (w 0x1ae01d803f10ce 0xedc035823d1875 0xaac236827d0686 0x20b40eb8b1906a6))) (q (q (w 0x1794433811f071e 0x25e4098848d09fe 0x1ae01f82210076 0x6f415e81d302dd) (w 0x4c4243806b0156 0x5744bc8b9910ce 0xee110803f0076 0xa144218c4d1271)) (q (w 0xdc1c384ac807f 0x178c516406b8d7a 0xc8419e41318892 0x1b1435c87b882db) (w 0x126425087ae82df 0x22941ed83d710a2 0x9d4151884c83a7 0x75e13087df03a6))))) (q (q (q (q (w 0x7d60eb82610efd 0x308424389590a95 0xf2413081d703ea 0x2e9c0c5884083af) (w 0x308437d858b0c86 0xf241ed83d7176e 0xc4c38f877e83eb 0x1a020fac1f505d2)) (q (w 0x1c0c0e9830f15c2 0xf7c0eb81f50fbe 0xaa453280fe83a7 0x1d520ebc0ed01ca) (w 0x43a8874d1542 0x83615a822683eb 0x214210dc11b0021 0x1672110c73f0e96))) (q (q (w 0x241213ac3df0d3a 0x113c42842a9892a 0xae627f811e8567 0xaee24389830cf5) (w 0x1a7a15ec2b90155 0xb5e35186a7060e 0x2a42172c3870d9d 0x201442782ff0082)) (q (w 0xc163ed86888083 0x1f94561433d83de 0xe3c04143538ea2 0x171a041c90b126e) (w 0x66202ac12900aa 0x4342154087810e 0x123c239410d8222 0x1343c68b388223)))) (q (q (q (w 0x2dec17189488253 0x13a410985448333 0x21dc280832914be 0x84e16483111086) (w 0xae448081bd0155 0x1da15ccb990b76 0x1e1c4f843118816 0xd6620582891716)) (q (w 0x9bc4cc8ad10dd1 0x278c08e435d864a 0xe7660e8be8823b 0x1c6a1e0c7610a89) (w 0x198413e43eb96c2 0x2b341fd441f94be 0x117627e87248853 0xae2238c32f1249))) (q (q (w 0x44c5a642b982ba 0x73a239cb2716f6 0x18745a185a106be 0xf94312842b0812) (w 0x2eea1afc3a10bae 0x11de27f85bb105a 0x2a4414782cd00b1 0x13cc0cd84da80b3)) (q (w 0x2b4c5c5827c8933 0x1d443f28658895b 0x12940ed8b7089fb 0x117c155883483b7) (w 0x17cc1fd445b88b6 0x152e27f87be88bf 0x7ca2adc2bf14c5 0x7447241f385c2)))))))) (q (q (q (q (q (q (w 0x15ec4a08238803b 0x1cc03789108abf 0x1a7c02c869280df 0x127c25084a30d42) (w 0x2d0c34440598d22 0x1a2c10e868d047a 0x13d22bac6830d36 0x29e42228443035e)) (q (w 0x153428c85990a66 0x87a0d7c48309e6 0x6bc0d8857503fa 0x12042f682690bc2) (w 0x12fc25e88c90906 0x1a3c341869b0752 0x13cc28c85930b32 0x33417a41af8a9a))) (q (q (w 0x100426b831d130e 0x6c62698a6114ae 0x14642cc833d0a69 0x6c09c421f89e6) (w 0xc840a086ad0fba 0x1a540d8869709b6 0x1a8434186910d3a 0x334427401b8d26)) (q (w 0xc744c780d5071a 0x6c0a9840109ae 0x128c2b486930902 0x182c325836910e6) (w 0x87c32e865f0bfe 0x12cc348869d05ae 0x1a6426985610b32 0x13cc28c85930d42)))) (q (q (q (w 0x1a0200dc54d0d4e 0x1a1c34e80590242 0x1fc42518693094a 0x16600d86a70702) (w 0x19741c58389035d 0x166400d805906d2 0x6e353854d0a32 0x1a9c19e83f705e1)) (q (w 0x6e00d83c30d32 0x16625282490d0d 0x197457c86730a69 0x1364329864b0bae) (w 0x1a24122868b0336 0x54c19e840100b2 0x1a9c28c84d30b32 0x128c34984a50d0e))) (q (q (w 0x166250869f0966 0x1a5a06ac33d0b61 0x1a4434e84990362 0x13cc2a685190ac2) (w 0x197406a41218d2a 0xc1434a81210c96 0x12cc25186930d16 0x127c35084a10d3e)) (q (w 0x12943438059048a 0x153427986990036 0xc84315401b8d4e 0x10345f78ae480b3) (w 0x2ef43c5857b1282 0x20b41cb84ff07b6 0x1b4417386ca81ab 0x2c405a8afc8243))))) (q (q (q (q (w 0x1d5205ac6d30f92 0x1b3c09cc51f0482 0xe4c3d141418a3e 0x294c29782b682a7) (w 0xe3c13e82b91142 0x804260831905c6 0x6c64d98642835f 0x20c1c7850106b5)) (q (w 0xcbc05a80cf126e 0xe4c58440838982 0x2d609c852b0b72 0x2d4c12682951531) (w 0x22dc04140cf8fde 0x9340d74083865e 0x20c0118b7b1292 0xa843e989ca8107))) (q (q (w 0xb520d7c99f04fa 0x33c44c87e7073a 0x87e5e6811b0892 0x10d40ef81871539) (w 0x2f34067811b043e 0x240422488990fce 0x25244218082819f 0x269448080cf0a26)) (q (w 0x4e42608449016a 0x1240e3852b0b72 0x29440d740838a4a 0x26944bb889904fa) (w 0x13044c08199071e 0x2a3459340b58892 0x63412740cf953a 0x240408d80cf030e)))) (q (q (q (w 0x1b0208dcbcd0fce 0x20c05a811b0726 0x16e4292804903fa 0x17d205ac1c70a56) (w 0xbe402081951716 0x316a020c023051e 0x8c02088430fc2 0x20c05a86ce8083)) (q (w 0x56410d40838a3e 0x2ec59a84cf0c2a 0x6fc552829d081a 0x114c14183950a82) (w 0xcbc3b487af079e 0x202429481fd0d3e 0x71c29585b90106 0x103205ac5250092))) (q (q (w 0x1b5c14e82990426 0x16e419780b50fc2 0x7f429280490a56 0x202429487690f5e) (w 0x151205ac1c70106 0x210c28080bb8fc6 0x2f7208dc7e11266 0x9f437a8b6f018e)) (q (w 0x31e05d85010a06 0x20c294818d0e99 0x151407084ea82b3 0x174c0ac86f481c3) (w 0x384280850304fa 0x31c20687b708aa 0xdd41bc81c3050a 0x2d4011811b05d2)))))) (q (q (q (q (q (w 0x202429487af0ed2 0x149402481fd0106 0x31e0e3852b0b72 0x14ac2dc852902a5) (w 0x71c0418809018e 0x7cc1c78804818f 0xbf402b86c68237 0x46c30a803f0cae)) (q (w 0x31c19983251086 0x14ac2dc80b50046 0x1da43d785250092 0x71c04188090a52) (w 0x2d64b387a2807f 0x14ac2dc80c7861a 0x14a404181c71012 0x2ec1bc411b807e))) (q (q (w 0x9f405dc3250a02 0x5661c782cd1272 0xc9428080e106f1 0x70c0ac840d1502) (w 0x14ac2dc811b071e 0x1ebc0fe85250092 0x20c40485290ed2 0x1852070c2e9038e)) (q (w 0x210c13e88051546 0x1da43d7838f0176 0x16e429480e1018e 0x7f429280490a56) (w 0xfc0e380831012 0x115454385488177 0x14ac05a85b8818f 0x20c01f81c71012)))) (q (q (q (w 0xc9414c403f8a52 0x2d61c985e7062e 0x1e8a070c4070531 0x1ebc3b4803f016a) (w 0x20c40480bb0a52 0x14ac2dc85250092 0x201c1db403f838e 0x1852041c0e10fc2)) (q (w 0x244403782e1007a 0x2a9c206827d1002 0x1ebc4698aa5053a 0xff201ec32f0ed2) (w 0xe4c13d803d0106 0x14ac2dc832f030a 0xfc0fe85250092 0x1da43d781c71012))) (q (q (w 0x8c1fc403d8a52 0x12429585b9007a 0x54c29487a30a4a 0x71c404852b0b72) (w 0xccc545403d8a52 0x1be27f856d09ce 0x1e8c1c9827b12f5 0x1494024852b0b72)) (q (w 0x1da43d78809007e 0xf6294803d038e 0xa72024c2c106e9 0xdfa041c3750862) (w 0x1394274843100e2 0x20c21881a6816b 0x20e05a853906ea 0xfe45ae83510a81))))) (q (q (w 0x2ee1ff8b96816b 0x38611484950af9 0xfea08dc5ab1069 0xe1c3bc415383f6) (w 0x6162f983fc82b3 0x38e5d382b101c5 0x29fa0ccc28715dd 0x159426c41af8616)) (q (w 0x65c18f84dc83f7 0x18e431d859b0b7e 0x43c25b84850c7a 0xa7c01780190292) (w 0x172c496816909f2 0x23741f286250742 0x100c17582d90756 0x198956)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1572993),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053941280395296874),(12,784730515884551845006794337059201386736273401016307990562),(13,1116978477884399729),(14,114363102060679),(17,1094496220117393614),(18,73450914502215694894686402),(19,133604488495215),(20,856725237389638869258821320730),(21,4612194984014454939695),(22,972895730301067431),(24,1058470170803470504),(25,626468692572330524061378207938),(27,117659959279639),(28,72846525446946367144100034),(29,16711630971),(30,126451823632439),(31,132499137585207),(32,601711705396749299288270102722),(33,1121529913650462901),(36,75264635322574959376261330),(37,4929204958542815210260297317679298),(40,1053962170175971403),(42,316949526094940692558018633739),(44,2616715592586410537187815752917014),(47,9187573052624592257192),(52,986393882181984390),(53,529893348768682878407126343759),(55,626472924476808981313895219382),(59,133605830647955),(61,38689869474251629440720922),(64,128657491943547),(65,616567590404884153696295239827),(67,93696104843580763359461395),(69,9335137994166656237762),(71,9298244509316563935374),(73,1121528813466951794),(75,117659959279767),(76,963886330949066886),(77,8707921672962785788108),(80,1876160),(81,1121523314097250473),(82,1139543212648063082),(85,76473745663674068514472104),(87,15704932475),(90,76171514159229168602775708),(93,9187564041576979849410),(94,1581212),(96,138554170097787),(98,626471715477224913887389417666),(99,1121528812863619241),(100,138550948642939),(101,123157383315624),(102,8412728724089973891266),(103,75264524642111064458494120),(106,42041886288397049912948045810308235457),(108,873790146729820294),(109,873792345753075846),(110,873796743799586950),(111,124804368777350),(112,1139543211641364653),(113,9335137998015148032176),(120,107214464712872),(122,11437526291494759424041),(123,896306371543924372040243961903),(125,1139547609620979900),(127,1117024664621293736),(131,819750800968704134),(132,8707727987383959412811),(134,108203214782563297027104809),(136,1139539913509404845),(139,1053968769527734371),(141,8892344067807264653488),(142,72846451628441024945823924),(143,136905573990569),(144,76171181784510638083342416),(148,68916778559833836160933903),(150,1139543211641249949),(151,4722911475605000609830),(152,5111783787408689523997073242390722),(153,1040455773166362759),(154,131955691233486),(156,136350113128503),(159,837765199746654346),(160,16643973175),(161,1053944579064422538),(162,136354475982937),(163,12618523270815800811542),(166,128452353101016640017219596),(169,1085491219214647472),(172,12618117946849270218807),(173,9335174030110903435433),(174,1139547611231649965),(175,12618104419557713690646),(182,38690090862214756103282743),(183,123709890822302),(184,8707921672962785812686),(185,76171182131329593450250374),(187,73148646198845036471156786),(192,34714767716475112885402438281566097306805923577890),(194,8412728729037709107342),(200,131953543487662),(202,70730683838633239379574991),(204,1085494517682487497),(207,8892344068353730928655),(209,1094498968695120058),(211,1094498968694907027),(212,837769598330101906),(213,1089973376620331187),(214,129208119705714),(215,1058469621383405766),(216,75264598474125007992398033),(220,129203220439095),(225,1139547611097399374),(230,626471110756047178741516460226),(233,1139537164663234671),(235,626471715440340424142326612141),(236,9187519004480590389422),(237,316949526648496161897325133871),(239,623997044324487282064853745838),(240,12618104419557713788950),(242,571983915489858026226276548746),(246,11437526326129711169558),(248,75264192587205291147804856),(249,121509928083591),(250,911198831170329078189966098480),(253,7504801075237530849750680148090930),(255,15827837887833084313622),(256,127008962429102),(258,38689869474234035106930714),(260,316949526648469115558536011802),(262,100949364703452945466384398),(263,6973675491067398676618),(266,139104932995265),(267,131956831944815),(272,1139534415615557824),(274,316949526648509678745534742578),(275,12322920481182758551566),(277,133054665801851),(297,1121528813467689089),(298,72846451650959024357851345),(299,1058466873409265803),(301,128655343706227),(303,29922832695026112912244742),(314,139103322218696),(316,76473708761182573151494313),(326,75264192600716640590979254),(328,1139543210836074669),(329,50183103494236468530076297548616032270),(331,963883583378350214),(333,8486479672687237652682),(339,75264598447103409489789108),(340,9335137995814782705837),(342,1085494517749383337),(345,626472924107896624987082825922),(347,127007620407462),(348,1139547611231650008),(349,626471111014333120970506125481),(350,76473745663674070930456748),(354,15101239507),(360,981897982156300426),(361,8634062630277010899082),(362,9187523502581048852648),(370,136350045773911),(374,12322920481182758518798),(375,12322920480632667160590),(376,4612231017211601027128),(381,1085491219147604166),(387,4501550553319300980824),(392,1094503917570711699),(403,9335174029561348718773),(405,264946674421302480245042307086),(411,981902380739747986),(412,5132048863433349210006662137102540),(413,1089990971020664967),(415,61816606602597945616106508825640992818),(416,16980353216),(422,626471715514104891236194934978),(423,105565330792471),(425,111230030706461119770910767),(426,8892199938323725557814),(428,8966176092743297212554),(429,601708682971479263127449272524),(430,8966135551550423122054),(431,6428500125413632937722358412361636479300230540534736161652770),(432,75264524556531677361873069),(434,316949526648482624708486250518),(435,38690127778218152611471410),(436,1860057023036440686),(437,316949526759199150936802656312),(440,1121520016703504534),(443,9150670557827942711496),(449,1139539913106628796),(450,8412728727937257545882),(455,9187505488733838868674),(461,1117015867454570701),(464,1945625415956480110),(468,1891582220428034158),(469,1873567821918552174),(470,136355549266049),(471,1927611017446998126),(473,133055739748507),(480,75264635376617605148655798),(486,1139544312226996437),(489,9298240006267967611082),(496,9335079443521531822237),(497,76472970819354333613318338),(498,1909596618937516142),(499,9335115465721481019580),(501,8634112154473641828406),(502,626470506182456906985476997296),(503,9335147007963584798933),(504,12322888959833724805134),(505,626470808303217831003182211266),(507,15101296729),(514,194620672491619),(516,194621209395299),(518,15705358563),(519,16242229475),(520,16242262243),(521,118211593576471),(524,139103053553821),(527,71032804604064704868483266),(532,8412728721890346549405),(534,1013430326776037530),(539,1139539913509396685),(544,75264635336085756714516649),(547,163354646046384696539016463816118745096239),(556,1139543762806513837),(557,9150634525732053311656),(558,138551351525499),(559,8412728726838685851790),(560,1117024664621220008),(562,11142297321521979711530),(568,1094495120403849351),(569,75264524664630714949877934),(570,8670987641972487217325),(571,5132066197314092988935067343012024),(572,316949526648509678745534873682),(584,68917073743778261719703746),(587,1085481873164337325),(589,1135037413930541228),(590,1135039063399170220),(598,73450914551760238665105602),(604,24181431311148993462222862),(605,11142315338119512449038),(607,4612231017211601059900),(608,136905372786883),(609,138555109392513),(610,130307833077937),(624,9187573052623585460403),(625,1121528813870096557),(635,38689980141187678482087983),(636,316949526648482620309902802982),(637,12953501750),(638,111230030706461119770918959),(644,136904298897592),(648,9335169527061367193780),(649,72846340947976033335263408),(650,9298280542513239957673),(651,9298276039463032750258),(659,76473745614134474224230584),(667,9335079445720152416413),(669,1139534415615557826),(670,5050921699085469258634026959601832),(675,68917073748282960992985282),(677,1139547611231527100),(679,1085496718383653069),(682,16242262139),(685,71032730763038616022532234),(686,128655746875515),(687,76473561092630749182853276),(693,133603750527158),(694,1139547611231699154),(695,38690127697123120131727374),(706,136904298848457),(711,1058470171273437386),(712,4501550551669362327608),(719,262474119626695491017844785186),(720,316949526759199147637865119800),(721,15089733908562725388294),(722,986395533261389980),(723,118211594494102),(724,127243796441494256620191782),(726,12654984380961251581974),(727,3547451),(729,995409880751382726),(730,14794739135668052885538),(731,72846193360510446223368386),(732,1753174),(733,1139547611231617208),(734,1094495670428688586),(736,8892357587952868188354),(739,38690127697123120064577550),(741,3547439),(742,1049462423001170121),(743,98967590600860),(744,2393596696664114803993399022370838),(745,1035926881885814886),(747,3547447),(748,8412728726839155589314),(751,886400735498758529246915125295),(753,72846340947973834647601346),(755,8892357587952331268290),(757,1121528813870252205),(759,1581110),(760,86871217619078),(762,1026942225639629000),(763,307042983687451524422865059874),(764,130307833176253),(765,3481935),(766,3514703),(768,284752808613717738307371589654),(769,3449175),(771,3514711),(772,1982578),(774,3416411),(776,3514715),(783,138555109376129),(784,1058470171138973835),(785,3449191),(787,626472622208528154501460738222),(790,136352328237113),(793,3481963),(794,13392831637457912545294),(795,76473450479740095162982594),(799,9298276004824792498305),(802,131957100232815),(803,31131869222130632009891854),(804,129206643695786),(806,21436154476303134535663187721095340074),(807,287236849716500806075570118703),(811,1026942225236975816),(813,1117024664621220021),(817,1026919683100868776),(818,8670983145520625262799),(819,68917073739274662092333259),(822,103371201222221288081907734),(824,626470506330030859573341421744),(826,15906644173),(827,73450914556265487358607560),(828,108203104088588605979025455),(830,127004197142634),(831,1139547609688113333),(834,15101264077),(850,13688015575282776326166),(854,12618090910408166268950),(855,75264635367615354703216865),(870,16242131067),(873,8966144560948835467414),(874,13208413754460270542886),(875,1094495120404390089),(877,136354543091917),(878,15101296721),(879,623996742093032377856596467912),(881,1085489020795371696),(882,9335174022963675128002),(883,981883686357368922),(885,1927646201819086958),(886,64080595611984007657504902),(887,139103322112205),(888,9335169527061703041229),(891,1139547610761887925),(892,1135006073687965820),(893,1425454),(894,1053929181941653603),(895,123156980178993),(897,131956831797359),(898,128657893744687),(899,1139539913106604205),(900,1035930181091385402),(904,136353804632183),(911,13960241230),(923,9187573055923462873261),(924,1135043458022514746),(925,106114953085096),(937,596756016009261034817843495081),(941,1504264403250888718),(942,9298244509318241558704),(945,136904701403248),(946,9003105606939157643476),(947,1089990971021205705),(952,75264524642103368816722096),(957,76473745663680669208248497),(959,1139543211977072834),(960,1117005965943611470),(961,9335038907827223019674),(965,1139544861915750605),(966,8412692695292820635790),(967,13651153631026661179442),(968,129205704016046),(973,1117024661198004336),(974,1135043460169998426),(975,1139544311153041589),(976,111829918476942290041921591),(979,13355924648408021327914),(980,990912328639283339),(981,1013430876934611147),(987,9298244509318241820880),(989,9298280542513307295960),(992,136355684073591),(999,128657491460219),(1003,138554706968699),(1004,76473450434699700440080590),(1008,1026942225639678146),(1010,131954280636463),(1011,9187573055923462799541),(1012,9335079442970366541992),(1013,2941231),(1014,623994324019996184319509495980),(1015,1094503917638443206),(1017,139103254847661),(1018,56221766037669437796352171),(1021,128656686448751),(1025,9150666051479267909830),(1027,1026940026280878283),(1028,136354878374007),(1033,15839617219),(1034,601707776166416069465973735574),(1035,128657491705979),(1036,131957100691567),(1037,9335137988668561154249),(1038,6125867118507732708662749092511791),(1039,13355929156955920621615),(1040,9298276039463032791218),(1042,118211527385238),(1046,9187505493132019597506),(1047,8412728728488691384474),(1048,1139547611231568050),(1050,132506252411087),(1051,1581102),(1053,132506252411081),(1055,3449143),(1058,119859250970747),(1059,9298276039463033012434),(1060,105562915291270),(1061,68917073748282960456048834),(1062,9335079445721628926146),(1063,1040449725382910154),(1064,9335079445721964413122),(1065,9335079445721830146202),(1066,3481903),(1068,15101296841),(1069,1013426478418231374),(1070,878304192523108507),(1072,139104060383445),(1073,14765744323),(1074,114852565094406983399596124),(1078,117659959279735),(1080,9335079443522806939842),(1085,16980418748),(1088,131955221053551),(1089,131955221332079),(1090,977398780709625990),(1091,14430003350),(1093,1139547611231699122),(1094,1094504467595583658),(1095,8302030243596516425840),(1100,1139547611231748312),(1103,7674777888649368551558),(1104,1040450275608092807),(1108,131957100101743),(1109,126457662914671),(1110,128656686170223),(1111,8412683685340961161351),(1112,113262583472175),(1115,16309330130),(1120,616567287988934789903635005634),(1122,1040445877024571527),(1124,3449203),(1125,41376927422660527183644410260121501718),(1127,9298244509318241452204),(1128,91580484731311107074310191),(1129,1094495120471548054),(1133,1135043456143368307),(1136,91277958146518317667762190),(1137,129207985717422),(1140,111829881506892948957519927),(1141,2973999),(1142,32340979549718945017839630),(1144,1139543212648317098),(1145,1139544862318485724),(1146,76472970792326687528386754),(1147,1117027414004408500),(1149,139104060407989),(1150,109411771653779054783848495),(1151,3416427),(1156,1139539913509036205),(1157,14698438810),(1158,139103255109851),(1159,1085491220020134095),(1163,8412728729038447247554),(1165,8412728725739174199490),(1166,133605831188693),(1167,136352327213111),(1168,123709890977984),(1169,837768498281513018),(1173,1094498968963555482),(1174,886400735683257500131486654502),(1178,1139544861244612796),(1183,9335169527061367455961),(1184,139104597278893),(1185,70730278001252019864174786),(1186,1085497268072095913),(1190,981899631557959818),(1193,1085494518957400233),(1203,1121520017039089872),(1207,1121523315976364201),(1208,1121529913046130869),(1210,1040455772629491847),(1211,1121530463808970968),(1212,1139547611231781084),(1215,1058469622188753101),(1216,16175112368),(1217,1139544312227045589),(1218,15101239504),(1220,76473561164708137047490754),(1223,1040450275608510671),(1224,1121528814205984976),(1228,133605831123122),(1230,8634058125577939419334),(1232,9335151511563212128465),(1235,123709018448029),(1236,127558852591655),(1237,623997044324487282064988283088),(1241,9187573055923462873301),(1242,76171292834334579537576138),(1243,76171182131347190535807180),(1244,1040450275608486038),(1246,626472924218563573681246240962),(1247,1139543212648267957),(1248,9335169527061367455956),(1251,8707921672960638042284),(1253,1085494518957662409),(1254,111834013685666696307564594),(1255,1121523315976626377),(1258,132506990485680),(1259,623996742166823858302160109778),(1260,1094504467595583690),(1261,128656685785135),(1262,1139544311555875029),(1263,1139544311555612853),(1264,222108463186019),(1265,1085496717980950733),(1266,118207567044679),(1268,1040450275608510665),(1272,127008761258150),(1274,601710194387062244390360170690),(1275,1040450275608019079),(1276,9335137998014275797193),(1278,8929215044004330766538),(1279,8929282601297611768013),(1280,8892357587952868163778),(1284,1049462423001104585),(1285,103371201069098900751310918),(1287,8929264583050610270409),(1288,9298244509318174744777),(1289,1139543212648308937),(1290,972895730300870791),(1291,8560329705972183711912),(1292,1139544862318362829),(1293,1121523315238314134),(1294,136905572950073),(1295,1094498968963571890),(1296,1085496717980852429),(1299,1121523315976560841),(1303,8523413693231168536710),(1309,1135041812513849533),(1311,1139539913106366621),(1313,1121520016703463627),(1316,626472924476817990714052501698),(1318,9335169527061702738093),(1322,819742003734659211),(1328,8929237562002467578061),(1329,8670987639222433071242),(1331,1139544861915488429),(1333,5132063721132041249219137427275970),(1334,68917073748281861346967709),(1335,1040445877025063113),(1337,1121523315976298665),(1339,127006881923177),(1341,1121529913046376658),(1346,76473450479740094625972418),(1349,851282596369686674),(1350,124806650757288),(1351,1089990971155439762),(1358,1026919682631073959),(1359,1099011914909573335),(1365,9335174022963675136194),(1366,711651764051501194),(1367,139103322202320),(1370,1139544312226742453),(1373,75264044999737504878420162),(1375,139103322218654),(1376,9335151511563211866289),(1378,614091710584585833374241325254),(1380,1094503917571096746),(1382,8412728729037172129949),(1383,9187577560622870315190),(1384,133605831155925),(1385,1094503917571219669),(1387,139102986346675),(1388,1490998),(1389,120960977551507),(1390,616566986015765833424005963970),(1391,1044962122311000233),(1393,9150598491436939395284),(1398,916112505662633731795905372215),(1401,69823878784448976383066262),(1402,123709890977950),(1403,873796744135131270),(1404,11437499272096421175318),(1405,8966135548799832473746),(1406,73450582456316567458594962),(1407,8523413684433464967302),(1408,1835201),(1410,32644945066125572801159182),(1411,2474726351099091641501567884279822),(1412,1835167),(1415,68916852324294334302339214),(1419,1117027412326662344),(1420,1139547611231748280),(1421,13577348635934797389872),(1422,11437499272096421175334),(1423,1058470170803527819),(1424,127008760782983),(1425,1040450275608436886),(1427,1121528813870399654),(1428,68917073748281311054282909),(1435,129207784546474),(1436,113260301246479),(1437,1026919682631098536),(1438,1058469622188712090),(1440,108202661326189092844003375),(1441,123617129618052973334986786),(1443,98967590600862),(1445,105565197271208),(1446,75264524642109965081100456),(1447,1094503917571063974),(1449,1094503917638443174),(1450,127008760193063),(1451,995415378779332754),(1452,128452869835063674763231274),(1453,1058466322915647623),(1455,1139547611231781052),(1459,1135030815786868892),(1461,1121530463808970936),(1462,9187573052624927580329),(1465,1094498969366208720),(1466,133605830893749),(1467,8486515704233438339277),(1471,72846193360509896266252482),(1473,8966135553199758000274),(1474,1139544862318485692),(1476,1499294),(1479,1121529912375124149),(1480,626470506071744914045481230512),(1481,68917073743777711762563266),(1483,9187564041576979857602),(1486,113643491687329515422146616),(1487,581900130890490747562029564038),(1488,9187505493131415535773),(1489,9335174031210683621558),(1490,950361788171845811),(1491,1139543212648169648),(1496,9335147005214604058805),(1499,126457662529583),(1502,76473745663672971553325268),(1503,70126220951324129169359015),(1504,9335169524304802873450),(1506,131955220668463),(1507,1062978719373934731),(1508,113262582947855),(1510,1121528813870317752),(1512,1103507265045233832),(1513,122407096840672632358789126),(1516,1117016417009008840),(1517,105565599522931),(1518,1026919682966642856),(1520,126456051982451),(1522,76473450479738993033724076),(1525,1139535513248047272),(1528,128655343992955),(1529,614090803558139169737283010694),(1530,131951998935087),(1532,1117015867454496968),(1536,133053390504059),(1539,1116994974384054330),(1542,9335137998015349399721),(1543,127558852329543),(1548,69823878775441777262977166),(1550,9298244509318174482601),(1552,128658297176175),(1556,128658296782959),(1561,11142315349115366932527),(1562,1058466873409659027),(1565,119859653853307),(1569,76473450479738993235148974),(1570,7084401006901038776476),(1576,1094498968694874259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514833 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe15c82b31131 0x43e01186d7122d 0xaf41e08a670819 0x2e3c11e802f09fe) (w 0x8141d28224805f 0x147c279819b097e 0x2d3c30441498aa6 0x7f62a58608832f)) (q (w 0xeea109ca1f0c11 0x2b5c0d4807500f2 0x86e40b80af0792 0x87e1ec85e71741) (w 0x1ec43b58b970d42 0x1702124c7c70f4a 0x162134c08b07c6 0xe0413485b9010a))) (q (q (w 0x1e943d8876b0116 0x411e871b03de 0x22c1e487d880b3 0x1643cb827b8efe) (w 0x1663d287b10ed6 0xa0e00082410d91 0x411d82410d65 0x1702142c2830256)) (q (w 0x16543b942998046 0x3a431f429d8eea 0x1e043c2429f81de 0x1b442cb86ca8563) (w 0x11943f586788567 0xaf421e8542857b 0xb3658080008583 0xb5e2c185810ba1)))) (q (q (q (w 0x1fa41ef80bd0001 0x40c6818f10f6 0x108c5e842d9859a 0x174c468846485c3) (w 0xd54546863f03be 0x8f42c081e7036a 0x5ec0c9828502c2 0xb9e000818d031e)) (q (w 0xbae39185950e41 0xe64263816f07f5 0x90426185450a86 0xb3417082d905ce) (w 0xb66000818f031a 0x4173c2410565 0xeb217cc2d905eb 0x2b040dd81ab0ef6))) (q (q (w 0xb6417c823b0482 0xeb216cc001047a 0xc1600082f98482 0x1254249875305c1) (w 0x141418285e7099a 0x8ec11e856b10f6 0xfb41d6430b8002 0xc2c272857b081a)) (q (w 0x6ac0d4856b00f2 0x90411d82d9047a 0x962185c87b0002 0x416c830b036a) (w 0x152c416802e8617 0xc9c0d5802f8ad6 0x8ec11e830b042a 0x1332185c87b0002))))) (q (q (q (q (w 0xc36138849307ce 0x4120830b0d81 0x96429f83fc8617 0x67c26784c30002) (w 0x904261419f8566 0x6d40d543198002 0xc64049825909a6 0xacc000823b047a)) (q (w 0xb641858241059a 0x73422f42d98002 0x3542dd430b909a 0xc2c16983ad06e2) (w 0x1e445b82f500c6 0x4c005807100ea 0x94454581ab000a 0x411e823b0482))) (q (q (w 0x18e16c81b702c2 0x24c269823b0355 0xb640db8001047a 0xbaa031c31900c6) (w 0x2f203cc001047a 0x18c00082d9046a 0x18e00082410d82 0x24b206ac2410001)) (q (w 0x66c2e287330c46 0x160407c864702d2 0x2e5a0d5c2850b06 0x6aa169c9810dc6) (w 0xb4c130870d0252 0x28ec2a28393006e 0x130c049850909a6 0x9443ae8981087a)))) (q (q (q (w 0xb34000823d0482 0x1f0a094c0010476 0x20d5c7c50b2a 0xb4c2a242518476) (w 0x20d20dec1c1037a 0x11542e941c185a6 0x11f4181823109a2 0x14c47e820d0d3e)) (q (w 0x18cc0de81c10efa 0x1e5410185dd0bf6 0x1da43de80bb0336 0x77c3d787310e32) (w 0x15fc04984d30822 0xa14000823d0b06 0xb3409482510432 0x8b435341bd82c2))) (q (q (w 0x1a9a106c0010c7e 0x460e820d0462 0x6f42ca81290356 0x46e189811a841b) (w 0x1aa411682310c7d 0x6f40d58c1d041a 0x1aca094c0010252 0x1e9c38741bd963a)) (q (w 0x1c6c1f587130382 0x23fc41f81bd0e1a 0x160c0b485c30b8a 0x24c1428001047a) (w 0x411e86b0837b 0x70407c86c68383 0x134c20881df037a 0x79c18c809304a6)))))) (q (q (q (q (q (w 0x8ec120819f04b2 0x584000823d0252 0x9043634129859a 0x24c269841103be) (w 0x584000823d059a 0x6f618982fc833f 0x40cf80f90bdd 0x9fc17d870e8383)) (q (w 0x10bc38982af056a 0x1c641f580bb08d6 0x15fc38b870d0e36 0x411e85830b02) (w 0x1934393420d8126 0x150c26484f10bce 0x407781f70a12 0x158c32641f78126))) (q (q (w 0x9440fb86f91246 0xaf4233843d08fa 0x23fc049857f0806 0x67c2c181630b86) (w 0x23fc311820d0492 0x7040b185c30b8a 0x24c269841103be 0x12cc0b0823d0b06)) (q (w 0xb340bd818d031e 0x67e14280010252 0x7063e685950f95 0xc4c22d87b707f5) (w 0x182414c85b883ef 0x1e9c17784030502 0x8362c183a3056a 0x170418183f10b71)))) (q (q (q (w 0x13bc304422d87f6 0xff415584c88463 0x8b42db89170936 0xac4029820d0f3a) (w 0x172447f85fd03ee 0x63c0d584650b86 0xa7414282cd02f6 0x4a40c6829f00f2)) (q (w 0x1e60cf81c10002 0x6ae14e8acd0c3d 0x285a0fbc6dd0655 0x2804263804b0822) (w 0x6ac0fb879d07f6 0x58411e82e900a6 0xa7c14e817b031e 0x7040008129031a))) (q (q (w 0x28440cf82510e72 0x1b6a0d5c2cd00f2 0xfec13e8917032a 0x6ac1588313130a) (w 0xa7414f80791422 0xb34094818d033e 0xbec3ac40798002 0x1e2094c26104c6)) (q (w 0x90435d41958efe 0x1b040948001032a 0xf9a0cac0010482 0x11a20cfc4cd13aa) (w 0x6ae2c1857f0c6a 0x100c0b488eb08cd 0x7062c1857f01f2 0x411e856b033d))))) (q (q (q (q (w 0x7dc0c685ce83ef 0x15f455a83df0476 0x9ec37341f78002 0x248c0298b05056a) (w 0x2f200ac01501e2 0x94400a879f07be 0x11f443d800102f6 0x65416681f7092a)) (q (w 0x2dd40e240bd80f2 0xcdc1f6806d081a 0xf5c01184e904ca 0x18c283879f126a) (w 0xb340ca82e90002 0x2822036c07910f6 0x144c37685e70ae2 0x34078899909ce))) (q (q (w 0x1b45468011000e 0x7dc24a8493017a 0x1e4166806310f6 0x125439d80008023) (w 0x6fc12c406d80f2 0x2afc03c80010af6 0x1b416680d500f2 0x12cc02c8bc080db)) (q (w 0x1660008079042a 0x23fc02c88fd0d7d 0x160c59c81650b86 0x18240ca82e9050a) (w 0x5ec008824108fa 0xce202cc00100da 0x24d41fa85d90a1e 0x2c1a05ec3c910c6)))) (q (q (q (w 0x1ccc39582b500a6 0x8ec00a80bd00b2 0x124c036817b098a 0x15fc210847d092a) (w 0x1e414280010b06 0x44166819505d2 0xc5c13a857c8023 0x56166801100f2)) (q (w 0x13241fe82ab02dd 0xb3400082410afa 0x460088079002a 0x8d4119822f0b9d) (w 0x4600080790022 0x21442f3845709a1 0xb341eb85f90d22 0x8d4008818f01d2))) (q (q (w 0x6aa00ac00100f2 0xfec18186c900a2 0x65414280d500a6 0x542bb847d059a) (w 0x15ac4e0405980f2 0x410a823d04de 0x1b40748a0080db 0x411180590ae6)) (q (w 0xb3403c80150022 0x2f4430808a817b 0xb3402c857300da 0x1e4111801101d2) (w 0x9ea02cc0150002 0xb3400a805910c6 0x5600880e900f2 0x14202cc3c910c5))))))) (q (q (q (q (q (q (w 0x15ec0d583471286 0x144c23e84930606 0x11344a282ad07da 0x1b2435c80e905d2) (w 0x1b6000818f01aa 0x9cc35f804b0c11 0x11f43a988fd0382 0x8ec0cf830d0d66)) (q (w 0x1b2435c80e905d2 0x3e40b485c311fe 0x1e40ca806d0d8e 0x63c00a80d50d62) (w 0x411e82cd0022 0x65402982850b06 0x100426a82308023 0x1ae43724015863a))) (q (q (w 0xb02025cb390566 0x111c32681e709e2 0x11ac233825d096a 0xaf42e1841711fe) (w 0x160c2bf84650806 0x2efc21a406d8a5a 0x1b1c5fa806c80f3 0xba05ec011050a)) (q (w 0x76405e402f847a 0x8ec0b083990d66 0x9040b780010482 0x3cc16b40bd8002) (w 0x193c3638bf5086a 0x14e401b86b30336 0x11f427883f90726 0x104405e857d0af6)))) (q (q (q (w 0x21ec166802f0c12 0x411e823b0482 0x13ec1418011050a 0x1a22017c001047a) (w 0x40178235047a 0x27c4298050817b 0x12c35d88ed0972 0x3543648bf50d66)) (q (w 0xa143728aab0606 0xbc11182190022 0x8043d7404b8002 0x222c0c1860900da) (w 0x10743d887b50e5e 0x18c1428161047a 0x401782230022 0x110405540f1817a))) (q (q (w 0x1ae2055c88b09fe 0x3c402581958482 0x13c12f404b8002 0x5f40f4801700fe) (w 0x2c740e8816909b2 0x150c07984f102c6 0x16042bf8451086a 0x42c0cd82850b06)) (q (w 0x17da00bc00103f2 0x11ac233817d03d2 0x1e8c201806d088e 0x1bcc3d9876d002e) (w 0x4414285830afe 0x13e08587a50a5a 0x1bfc03680170f45 0x1e941428161009e))))) (q (q (q (q (w 0x2154319883f1192 0x66c10185dd0bb6 0x1044025872d0196 0x15fc07880ab0c12) (w 0x8642b08063050a 0xbc111822f0466 0xc1200bc0bd0002 0x4417380170022)) (q (w 0x14dc34040118002 0x584471824105ea 0x5e000823b0022 0xd841f48489138d) (w 0x85411d88e30bce 0x261412a80b4805f 0x4c4207802f072e 0x2e5c10f84d316ce))) (q (q (w 0x5c10a809304a6 0x8ec008816111c6 0x411d87910002 0xc6400bc01102c2) (w 0xeb435c8670805f 0x3bc00b801101aa 0x18da025c001045e 0x3bc24389bf1026)) (q (w 0x5840c8802f0022 0x1dba025c02f0096 0x1dcc14e8599014a 0x27d4304404f88c6) (w 0x8ec20589c680c7 0x1fe11d89c680db 0xc12049cc0f05d9 0x8ec5f240a5802e)))) (q (q (q (w 0x440b08001151a 0x63411980e28157 0x405280ab01da 0x5c18c804b0022) (w 0x303400b82f88097 0x4008804b005e 0xaec11186268157 0x3a40c7827901c6)) (q (w 0x12c01780ab014a 0x5840008017009e 0x1822008c2cd0022 0x8c4bc40179062) (w 0x1bec11f8000805f 0x1f9c06740018022 0x95433b40118bd6 0x2234304404b8816))) (q (q (w 0x2962058042809f 0x1822055c4f11709 0x67430440b5865e 0x32e0d08608817b) (w 0x182206ac5030c11 0x139430440f189ce 0x4c627486088217 0x18220b4c4ed0c11)) (q (w 0x134c208417d8816 0x67626f86088323 0x14c20d0c4ff0c11 0xc9430441ab8002) (w 0x71619486088383 0x18220ecc32d0c11 0xccc30441e9866a 0x7e6280860883ef)))))) (q (q (q (q (q (w 0x103a0d2c1a50c11 0x134c47b420189a6 0x88e4958608841b 0xd92116c8470c11) (w 0x41b342358002 0x9464c186088493 0x1822129c3ef0c11 0x26cc304425993ae)) (q (w 0x97e4ee860884bb 0xda213ac7ef0c11 0x41b542798002 0xa1600083a08507) (w 0xeaa14cc0010751 0x41d7429d8002 0xab600083e4853f 0x1822158c91d0c11))) (q (q (w 0xf3430442b39332 0xaee4ec8608856b 0x182215ec4d3141d 0x134c4fe42c19492) (w 0xb4e2698766859b 0x27fa16bc7650c11 0x134c53542d989a6 0xbae269893e85cf)) (q (w 0x1822176cac50c11 0x134c46042f595a2 0xbee569860885f3 0x182217ecafd0c11) (w 0x26d43044305959e 0xc3626987ba8617 0x11e218cc4d30765 0x2dcc304431f8002)))) (q (q (q (w 0xc9e4108608864b 0x1822194c88b0c11 0x2a7c304432d8a2e 0xcce2698a4c865f) (w 0x182219acb5f0c11 0x409741a38346 0xce62698510825f 0x182219ec4d30a29)) (q (w 0x2bec30443479632 0xd5636b860886a3 0x13da1b0c6d30c11 0x2ec430443658002) (w 0xda64ef860886cf 0x18221b5c9710c11 0x2e8c30443719706 0xe2e2698a608713))) (q (q (w 0x18221cacac90c11 0x427c439796da 0x9e01386088733 0x8121cec0010add) (w 0x134c3e042058002 0xe8e26987d68743 0x16821d2c4d308b1 0x314430443a98002)) (q (w 0xcee269833a8757 0x30021d6c8150c11 0x134c1f943af89a6 0x1de03b86088767) (w 0x171a011c0230c11 0x16f430443bb8002 0xd6e1ad8608879b 0x18221e7c56b0c11))))) (q (q (q (q (w 0x134c37843d789c2 0x1ee000807a87c7 0x1822149c0010525 0x14f430443e5977a) (w 0xfa62b6860887cf 0x18221f5c8990c11 0x134c0bb43ed96a6 0xfbe39b860882ef)) (q (w 0xd321f9c4d3151d 0x134c366434d89a6 0x101e269855487ff 0x1822112c0010449) (w 0x134c115440b94f6 0x5760ae86088457 0x1822012c0250c11 0x10c30442a7854e))) (q (q (w 0x1ae000806a8087 0x5b2104c0010411 0x69c304416d8002 0x17e02f8608834f) (w 0x182202ac00100a9 0xd6430440418082 0x103e23b860886b3 0x1822188c3110c11)) (q (w 0x40ed4411895a 0x6c60d8860883b7 0x182215cc2b90c11 0x234c304435d86ba) (w 0xf061e08608882f 0x18220e6c1cd0c11 0x20c304406f80de 0x107623886088107)))) (q (q (q (w 0x621afc00106bd 0x43c30440198002 0x60008148821f 0x1822036c06d0c11) (w 0x44304402f805e 0x12e02586088023 0x2bca052c0a50c11 0x2d62058c0b10662)) (q (w 0x207a0a4c2ad0806 0x108636386c90dfa 0x8220a4c5210291 0x13c414142098336) (w 0xe6a211c1310e22 0x9c45fc439b87b6 0x10c60538384885f 0x148c35686030531))) (q (q (w 0x110e0c981308883 0x246a222c49107f1 0x111456683dd061e 0x2aec59483f8888b) (w 0xf2c01144479742 0x114e01f8c06889b 0x1dcc4e5887101c1 0xcbc0d0880908a6)) (q (w 0x16e4292851f01da 0x382197c1c70a56 0x202422987730082 0x16e4292851f01da) (w 0x1ba22ac1c70a56 0x115419a83290416 0x16e42928495065e 0x1cc2037c1c70a56)))))))) (q (q (q (q (q (q (q (w 0x57419a80410452 0x149424a80ed08aa 0x14ac2dc803f0a52 0x2e42020c06f04ce) (w 0x3b40ae833502ae 0xd54154415d892a 0x202422980e110e2 0x1bc133804102ba)) (q (w 0x71c292852b0b72 0xf24486404181da 0x5762f3869880df 0x15f409688630522) (w 0x125415a80ed00de 0xba429c81c28417 0x8120e1cc210996 0x98c39383bf013e))) (q (q (w 0x4b434c429184ca 0x23c40e1829116fe 0x138c0ab81510402 0x38424a857d0432) (w 0x14e4076850b0416 0x134215ac06f1282 0x70c14882b502ba 0x544285820111e2)) (q (w 0x250410c84e302ae 0x1bc2be812d01c2 0x1be105849501da 0xccc11b83a50d19) (w 0x19b2037c20b00de 0x21457c85d50c0e 0x1bc2dc872d028a 0x386076808b074a)))) (q (q (q (w 0xaac26881570665 0x1f841a5839b04fa 0x8344a0849501da 0xce2070c0eb01c2) (w 0x125407080eb0452 0x67a070c3a50e7e 0x8ec0c6812d879e 0x3843a38145892a)) (q (w 0xc5c1104151838e 0x30843e7828282af 0x88450982a91036 0x1d540ab83fd0702) (w 0x13c40a2815107be 0x12540e3857d0af2 0x106070806f0082 0x10411b82330d19))) (q (q (w 0x1fcc39f82688083 0x1cfa037c0ed0466 0x4c1bf80950482 0x9a4004826504c2) (w 0x25602080ed038e 0x8ec0c683a50259 0x2543a380e1892a 0x1060e3804100de)) (q (w 0x1040e380e1123d 0x1bc119891e80df 0x55c55540418082 0x1be10a873f172e) (w 0x1bc02082150e8d 0x1d32020c0ed0082 0x1d1a037c819042a 0xd0204ac3df0832))))) (q (q (q (q (w 0x25604a86810482 0x84c03b807106c1 0x13c4221407185fa 0x386251873480ef) (w 0x4b639680850c01 0x2f344bb81bf019d 0x8920a2c189030e 0x159c11241518642)) (q (w 0x1534292820500f6 0x1fa03dc19b0642 0x3bc5a3407f847e 0x28412080ed01d2) (w 0x21741e588628143 0x3b60ff829e81d3 0x2ab204bcb89012d 0xf438440ef80e6))) (q (q (w 0xc3c32b83f8807b 0xdbc07782ff0602 0x284360809706e6 0x1ce0398b8914aa) (w 0x28413282c50199 0x25c1b783fc812f 0x3bc00e809881df 0x76039824b012e)) (q (w 0x3c204bc3b116ad 0x7458440998326 0x28408e401d80e6 0x63424b40739442) (w 0x9dc16182cc81df 0x55e050827c823b 0x21320aec0a1100d 0x28441741878142)))) (q (q (q (w 0x67e0508870831b 0x1762066c0a10199 0x2842f341bf8142 0x7fe050878c8387) (w 0x962102c0a11059 0x2844d5420b8142 0x36050800c841b 0x2622003c0a1000d)) (q (w 0x2844de42138142 0x8a6050838e8443 0x1702119c0a11509 0x28416042378142) (w 0x9f60508a0084b3 0x2aaa148c0a105cd 0x28456e42a98142 0xb0605082ec856b))) (q (q (w 0xf82162c0a105f1 0x28445742cd8142 0xbb60508b0e85cf 0x23d217cc0a10cc5) (w 0x28442542fd8142 0xc3e05085f48603 0x144a197c0a10cad 0x2841b043338142)) (q (w 0xce60508ba0866b 0x30621a0c0a11675 0x2841d6434b8142 0xd8605083b286ab) (w 0xd6a1b7c0a10ccd 0x28448b435b8142 0xe3e0508a6c86e7 0x1aba1cdc0a11599)))))) (q (q (q (q (q (w 0x2841f343a58142 0x22e050808a875b 0x2f721d8c0a11235 0x28454e43b38142) (w 0xf860508526877f 0xd321c2c0a10709 0x284372434d8142 0x106605085e287cf)) (q (w 0x103a0f8c0a103e1 0x2840c2440f8142 0x10460508410830b 0x2e4a067c0a1019d) (w 0x28421444438142 0x73605081cc8853 0x107a05dc0a10175 0x2845cb441f8142))) (q (q (w 0x9a6050826888ab 0x43a13dc0a104f5 0x284071410f8142 0x46050801081c7) (w 0x2c210fc0a1043d 0x28422240b18142 0x10c60508430888b 0x14da223c0a1088d)) (q (w 0x28403844578142 0x1166050854680e3 0x9f2050c0a10289 0x9b413b82710736) (w 0x7b604281ec828b 0x5a207c3d1081d 0x181c0c981e1063a 0x14ac042829f046a)))) (q (q (q (w 0x10f421c86c6802f 0xea4079827f084e 0x175c0f781ed02b2 0x147c14f8607050a) (w 0x78629686bd05ca 0x26e2172c2410d6d 0x1cf2213c98f003a 0x6bc0df42e585ca)) (q (w 0x23c41d98ba6835f 0xd9e0be895306ce 0x3ac05e832703c9 0x109c1c681fe83cb) (w 0xdcc48741ff851e 0x3340fc80fe864f 0x2cdc24582d1118a 0x84417c8031009e))) (q (q (w 0x42c11883510376 0x1400182750232 0x4140be8b210012 0x954160410b832e) (w 0x9cc159832507ae 0xb020ddc27502fa 0x7fc0118359046e 0x2408581bb066e)) (q (w 0xc002817d1642 0xfd2085c197020a 0x14e40ab82db05ba 0xc14227805f03f2) (w 0x9d408c817d0216 0x42e0cb81050012 0x10440ab80230b99 0x68c1e78b3703fe))))) (q (q (q (q (w 0x65c122817502f2 0x42c0be8aff04ea 0x7660ec840a83ff 0xbfc066825501fe) (w 0x3fe08c80d905a2 0x2c1a881bb066d 0xf3c1ca8b3701fe 0x65c122817502f2)) (q (w 0x42c0be8aff04ea 0x77411840ff83fe 0xaca0bcc19702fa 0x3fc0cb817d03ba) (w 0x6ec01683368377 0x5f459b841102f2 0x2c00780ff032e 0x1184138830a805b))) (q (q (w 0xdac1b482b30072 0x11c15d8031017a 0x4640be800f005a 0xb607f819704ea) (w 0xb4407581870659 0x364531813f034a 0x118413582710486 0x9d408c817d1006)) (q (w 0x65c07f81010216 0xcbc3d54039805a 0x3c411881570a72 0x113c02f81dd04c6) (w 0xcb2078c11902fa 0x78c0ee836703ca 0x5f4078803904aa 0xb407f8275032e)))) (q (q (q (w 0xacc0d280d88073 0x92c44f40d984de 0x2cdc13182d1019a 0xb406c8039072a) (w 0x65c08580ff0202 0x123c105402d82fa 0x3f40ea82e103e2 0x2cdc0ab89f1009e)) (q (w 0x15c41fa403982fa 0x364146820a81b3 0xdc419b803906a2 0xa2416882d70016) (w 0x55c14382a1054a 0x2cdc2088395009e 0xe6016826102fa 0x104401c82b107f1))) (q (q (w 0xb4130817d166e 0x15c401182d68073 0x5f40c383f90562 0xb4130848d0822) (w 0x3660668170809f 0x98414382bf02ad 0x3c403183fa81e3 0x94415d806381b2)) (q (w 0xb4130817d009e 0x9840be8062809f 0xfd2031c2bb005a 0xbd4158809b05e6) (w 0x5f415d806304ee 0x5f41924063805a 0x12c10881a28137 0xac4185890f0136))))))) (q (q (q (q (q (q (w 0x9cc13b82f50566 0x18c237804f02fa 0x2f450b404b8072 0x6a204dc17d01ce) (w 0xfb404d803101fa 0x2c09f409b82fa 0xb8450b83710486 0xccc16b811302d6)) (q (w 0x27c415282890616 0xb4130817d04e2 0x18c0aa846f009e 0x55a01cc04b0072) (w 0xb413080390cea 0xb52016c04b00c6 0x13c450e4039889e 0x149411282350882))) (q (q (w 0xb242c78b5a8097 0x91c368404f936e 0x2e2031c54d0746 0x36a05cc3bd15b6) (w 0x5f419640bd83ee 0x944bf81be81b3 0xbf40604025816a 0xa5406e80b7008a)) (q (w 0xcd42d3837f00ea 0x221c04080af016a 0x105c21b8410808b 0x2c8a03ac17d110e) (w 0x20644381570822 0x221c1bc89f70179 0x3bc03640af885e 0x12240b887470912)))) (q (q (q (w 0x1b6016817d0582 0x2d403685390609 0x9d40cb837f020a 0xd6417d84110696) (w 0x27dc14a8b210266 0x1b60be88870006 0xafc163802f015d 0xb459b848d0576)) (q (w 0x5f412f80750102 0x7dc1ae820a805f 0x26a03ac17d0016 0x2fca04dc1a90cb6) (w 0x4ec04d832d01ce 0x2041388b3705be 0x5cc0be83510382 0x26e036888700ea))) (q (q (w 0x104404081c106f1 0x2c7c04d4081910e 0x221c244817305be 0x1b403a808102fa) (w 0x26c12581ac8137 0x1d406d80470576 0x20459b806d110e 0xdac006404782fa)) (q (w 0xa9a03ac17d12de 0x2bfc1a8836d0086 0x4ec09b813d00ea 0x2cdc036800b058e) (w 0xbc023817d0102 0x41c07287f48087 0x8c41f680cb02ea 0x7dc0d383ab0106))))) (q (q (q (q (w 0x221c023804301b6 0x5f40408b3700da 0x155c0a8402f805e 0x11e0f783a88087) (w 0x1c741c987d10f36 0xf64066406d8702 0xec203ac3fd07f2 0xb942d140818dde)) (q (w 0x26e1728bd28107 0x8d200cc2e50031 0xf203bc28300ee 0x16413d403d838e) (w 0x2de0e38452815f 0x21a05ec51b1739 0x129c0a440878a56 0x37628e81588197))) (q (q (w 0xca077c51d03d9 0x87c22a403388b2 0x3f6292820881e3 0x2b605680b30d01) (w 0x3fe165800f05d9 0x40607f80570d81 0xfe4223834915c5 0x3c1e583b90186)) (q (w 0x40407f80350596 0xd607f80570d02 0xee41fd83230199 0x3c01a810115ea) (w 0x2b407f80570596 0xd461a8b9e806b 0xd656d803501be 0x15e2c889e50da9)))) (q (q (q (w 0x2b61fc830107f9 0x30e5ad82c90069 0x129407fc24d0df5 0xc8435241018ea2) (w 0x416200817d11d2 0x17c2083c17d06a1 0x298c0a1410b849a 0x36c13180df0216)) (q (w 0x42e094876e81b7 0x36e06d82470be1 0x42e24f84a90215 0x1692074c0e91215) (w 0x2f1a089c86307aa 0x23405841198276 0x22b42438880811b 0x1ddc25187988163))) (q (q (w 0x2c7404e81d08267 0x24a04ec19b0a4a 0xa7c0ed85fd087a 0x63c427845a8127) (w 0xe441c98419061e 0xc4c41a823702a6 0x4ee0f78590826f 0xba409b83130e3d)) (q (w 0x4f60be8a16826f 0xf741e582d30761 0x1ae4222844d0736 0x4fe12086c10d02) (w 0x59c13f89a90d8d 0x2fd435d875b0b22 0x10f42fe85cb0d96 0x2ce41d4829f050a)))))) (q (q (q (q (q (w 0x50e0f7851f178a 0x18c2a883cd0d7d 0x1b3c0a184570da2 0xe041c981bf05b6) (w 0x4fc1fc83fb046e 0x1a0436086b9088a 0x2b64120823f0df6 0x104c57c413f847a)) (q (w 0x1f40e7414385e2 0x136202bc0f900ae 0x8a07ac0f50b3e 0xdfa032c065083a) (w 0x1120a4c37d07e6 0xbc43544045805e 0x18b43538361178a 0x1d1c1c983fb046e))) (q (q (w 0x93418c80a70df6 0xe0409f80d30696 0xea43aa41518686 0x8dc21e862d178a) (w 0x1bec21c84590726 0x16c00f805d0e8e 0x4fc56c852502a2 0xdfc45083810012)) (q (w 0x1404882950292 0x184401441518496 0xe4c09c81558dd6 0x2b6418e88a1027e) (w 0x93437d89db0496 0x2d404f80d105ce 0x544017829506fe 0x7f411441398122)))) (q (q (q (w 0x3dc0a082190eae 0x16bc319829d040e 0xa4309860f0c1a 0x4fc3a087510e8a) (w 0x552014c12b13b6 0x1cb43d28029007e 0x2b6437d89db0272 0x92c12680d105ce)) (q (w 0xc74004813f013e 0x2d4123802f1142 0x544048829506fe 0xc0c0ed806c8053) (w 0xfec21e81410fca 0x10e44ed8393046e 0x19456c86fb0e8e 0x92c126801f00ba))) (q (q (w 0x544017802901a6 0x2440048003027e 0x1d1a00fc2951142 0x52403184070066) (w 0x228414a801f008a 0x2440048005027e 0x25401983f8803f 0xce03183ff0053)) (q (w 0x240df83c70675 0x48c32483fa808b 0x11411b87e502ca 0x13401982850b96) (w 0x4fc3a38009037e 0x13412582928067 0x91c203805b0df6 0x241b982370fca))))) (q (q (q (q (w 0x101c14285cb0722 0x1bec02e8bb70066 0x28541c983a100b6 0x7c09f87470042) (w 0x1f940fa40218676 0xfe411b83030726 0x4fc3a3839b0852 0x2f8420382790c82)) (q (w 0x1a8407e868a8067 0xa2c0a44045880e 0x1402280a70066 0x91c1258ad90012) (w 0xb9c5db80d3013e 0x244010824d0df6 0xa2c2144033803e 0xc0538149129a))) (q (q (w 0x1a340488009000a 0xb9c069813f0e8e 0x804001803314c6 0x84123824d003e) (w 0xe743a640038122 0x7c1258ad91792 0xb6c1e682471876 0x1bec3f288250636)) (q (w 0x2441aa810f046e 0x2409f87470006 0xfec0f980228043 0x1d1c00180090762) (w 0xce1268021027e 0xe4c1c6840d0459 0x105c05a8459004a 0x93401080810066)))) (q (q (q (w 0x24400f80030e8e 0x1ad2001c009027e 0xe001801f827e 0x8619880a90771) (w 0x1a32019c13f0e8d 0x4fc2164045827e 0x16e001813f00d2 0xe001813f00d1)) (q (w 0x99400183850089 0x7c019800380b6 0x5940918108808b 0x1d1442d8bc9044e) (w 0xa142fe85cb0606 0xb8c3f28bc5053e 0x1a344d38145019a 0x9b434283930282))) (q (q (w 0xcc022813f04ee 0x93437d824b15b2 0x8c169839a80b7 0x1760df807507f2) (w 0x1a32031c13f0e7d 0xec4031813f00ba 0xcc022805b00c6 0xe7437d4033803e)) (q (w 0xc61d4045809a 0x1d1c00f8033027e 0x91c00f4003827e 0x16a414c40038006) (w 0x113c0cf401f86be 0x1bea019c2b907d6 0x64c00a405b8146 0x5607c8b4103a2))))))))) (q (q (q (q (q (q (q (q (w 0x1caa02ec5ad0d59 0x135c031c19b0642 0x36c23d406589b2 0x282a009c01304c6) (w 0x1c51740698702 0x1b61388296800f 0x20e20480830c39 0x2461f182330115)) (q (w 0x6ba04ac5b31339 0x82a051c427051e 0x5f41e283d3012e 0x7141888106812f) (w 0xc9a054c17d0446 0x3a40c340b58332 0xdcc1808a6e81a3 0xf1c22c835a81a7))) (q (q (w 0x268455740db878a 0xf2402c80af069a 0x4260e68aae81d3 0x109c06d836f0799) (w 0x34620f80d081b7 0x6f2012c3c90049 0x23e189808f0dbe 0x25fc3c5819d086d)) (q (w 0x4606380108247 0xca063c3d30779 0x38a019c11304b2 0x310c4788be5029e) (w 0x3cc18e88ca81c7 0x286c21c837500fa 0x3112089c44f0512 0xd5c2478545017e)))) (q (q (q (w 0x142c07d87830646 0x2fe0cf81570442 0x10dc1148437139e 0x4e610d80c081f7) (w 0x4fe0798a770751 0x8c2070c0e10e51 0xc6a00ec01d15ee 0x55a0a2c3fb10b2)) (q (w 0x5260be80a913c6 0x342041c0d70105 0x35e1ff83a30456 0x83c0a7c46d02d1) (w 0x84c0e287a9076e 0x216458b839f126a 0xf2436d818d07f2 0x5ec022818482a3))) (q (q (w 0xc4c0a983fb047e 0x4a022c2e90252 0x107a004c009001e 0xaac3db400f96ee) (w 0x2ec05783fb17b2 0x4e1898137015a 0x2540c282f70535 0xc4c09b883507f6)) (q (w 0x108420181fa812b 0x642ef41298d8e 0x1b1c210840301f2 0xa7447f82990c46) (w 0x6609586ab0d86 0x1ec474809b13c1 0x874033814c80f7 0x1fa033c1810976))))) (q (q (q (q (w 0x16e203fc041090e 0x2d0c0a1409b8492 0xc742dc84050c3a 0x1e3c02184d9043a) (w 0x66c21284f30002 0xa6446482850bae 0x2ac26c40018a4a 0x303403f840117d6)) (q (w 0x4a400c40438a4a 0xa64464819b06ca 0x1494203829d11fe 0x22400a80ec8033) (w 0x2d0402a80870106 0x175c23180f90502 0x5614c8623050a 0x1aec367806b0d8d))) (q (q (w 0x15610a823d17e2 0x1fe1948ba507d1 0x35c4228025001d 0x61c1c081ef0752) (w 0x20da007c6b9007a 0x175c0f78b1d01f2 0x1acc01e83af050a 0x1b3c36586c70942)) (q (w 0x21e01281508107 0x175c3118057106d 0x2114142829900d6 0x20c22b81ef010e) (w 0xf411e800f0d76 0x1b1c21f84a10d72 0x20da007c6cf0d96 0x128436486b30032)))) (q (q (q (w 0xe0402340198d8e 0xfda023c6b9030e 0x7bc0408591021e 0x6402386bb00d6) (w 0x10fc25086b9007a 0x3c11e81390d8e 0xa2007c6cb0d9e 0x904007401980b2)) (q (w 0x16407481088053 0x2fd459c839c808f 0x1b1c1f38057906e 0x166120803b0d72) (w 0x1a02004c2670011 0x11143404083888e 0x128402b81e10d72 0x1b2c36386cf0192))) (q (q (w 0x1bf446d8aec810f 0x2ae01e86b30d8e 0x1a0403a83810275 0x4e436586c70d9e) (w 0x48203ac241047a 0x1b2435d843f0612 0x90436586c70d9e 0x15a03ac03d00ea)) (q (w 0x15e01d86c70106 0x284c119831506ed 0x1aa06bc4870116 0x54c18b816f046e) (w 0x3b6363823d0316 0xfc40b782370b71 0x5ec0a98303062e 0x3b437d8b39073a)))))) (q (q (q (q (q (w 0xa7c2fe86bb0d8e 0x252076c03d1156 0x1c403540138026 0x8c11b4071847a) (w 0x4c35d807100d6 0x30a414c88c90156 0x4e401e86c70d9e 0x4e120840d047a)) (q (w 0x8dc1c7883b0735 0x2ec5b3816e8047 0x90410a80f108aa 0x344058824880d7) (w 0xfe408e85b905d6 0xebc36783c90032 0x17200cc6b30336 0xe042dc803703de))) (q (q (w 0x1acc11e81870146 0x4d4148405d835a 0x7840d6808105a6 0x6435f805d1102) (w 0x660d683af0d9e 0x2b4051838b083d 0x6fc4f4831a80bb 0xc744bf809b0762)) (q (w 0xebc02e8881044a 0x17635981ad0336 0x1114038c16d0b71 0x1afc000801b1102) (w 0x6436888db00ba 0x1acc35586c30282 0xebc23186cf0d96 0x51c03b4019835a)))) (q (q (q (w 0x36c2dc80370037 0x1b441c081ef05e2 0xa7c3038047015a 0x2072023c23d0272) (w 0x8fc02ec6fb17ea 0xac41b40779152 0x1b3c02380768057 0x4e445482850b96)) (q (w 0x782023c141047a 0x1a0203bc681088a 0x3dc41b408188ae 0x1dc35d80810da2) (w 0x1b2c35980470d7e 0xa7447f86c90d9e 0x50411e81391152 0x176454805c808f))) (q (q (w 0x1bea040c1030df5 0x62c37d40958312 0x2b60b0824e8157 0x1bea058c1610e05) (w 0x584322406180c2 0x34623a86fa8177 0x298a06dc161142d 0x58457f40f782c2)) (q (w 0x4260b08b4c8207 0x1bea087c161138d 0x5843c8411d872e 0x38e0b080e28243) (w 0x1bea094c16103bd 0x242437d413794e6 0x53631086fa8277 0x11ca0a8cadf0df5))))) (q (q (q (q (w 0x5842ad415382c2 0x1e60b0807882ab 0x1bea050c0a10df5 0x46437d415992ea) (w 0x4f60b0813c8233 0x16e202ec16100b9 0x236c3d041618006 0x12e190804a82cb)) (q (w 0x3d4092821d0405 0x175c2d788c903d6 0x66c142829905e2 0x1e546800681eb) (w 0x3dc081806d05a1 0x30c33280cc80db 0x2c04164800901a6 0x33613f813e8187))) (q (q (w 0xf9c3bf80190051 0x21a069c6b91602 0x2c0404186c7008a 0x40e06980c90d72) (w 0x19f435f808302c9 0xa6446481030186 0x1acc35c80d30192 0x118c0b0852b1602)) (q (w 0x111c36740d38482 0x34c09c80770d02 0x6541208b01047a 0x2c0406b800e80ef) (w 0x6600c8b00801f 0x66c14c88c90086 0x1acc00781ad075e 0x3b4043400f8372)))) (q (q (q (w 0x10e06486cf1602 0x9240f781430d79 0x6b40cd878f063a 0xa642eb88c90086) (w 0x3c36880c9050a 0x6e435980770d9e 0x59c0798092801f 0x60c18480530087)) (q (w 0x8543658059106e 0x172c03b86bb1602 0x6e4007803b050a 0x15e0358056810f) (w 0x14c5fa83090085 0xec14285cb106e 0x6e403b86bb0d96 0x10e0078b0100ae))) (q (q (w 0x20dc27889cd0211 0x66c19e8043074a 0x23240438057035a 0x6e4007803b0532) (w 0x904580823d0d66 0xa4580400f832a 0xa412080548053 0xa6001800f00ee)) (q (w 0x2c04007801300e9 0x2c02009c1950052 0x4c0078241008e 0xbbc2008b548053) (w 0x14c09587a711c2 0x2bc41b86bf00a2 0xa142e5829f0bfa 0x4e40a0829d11fe))))))) (q (q (q (q (q (q (w 0xa40098b01047a 0x1aec00786c90d66 0x10e0ca824100ee 0x1b3c0b7823703c1) (w 0x4e40148a110482 0x4c580823d001e 0xca009c1950086 0xab435f886d0a4a)) (q (w 0x2ce45fa88550656 0x2c0411e813900ba 0x3c36486b30026 0x1dc35d86cb0612) (w 0x2c0402c8241106e 0xac36440298026 0x1acc35d86d10d96 0x904014800f00ee))) (q (q (w 0x6540098b0100d6 0x1b1c0418018801f 0x1b2c45488810942 0x4e120800f1602) (w 0x8cc44780c51709 0x2d1c1f189bf045e 0x158402080d7181a 0x6600984b31602)) (q (w 0x22ac014c0450d8d 0x4c00785891602 0x28c03886be8057 0x20da019cb010186) (w 0x3c01986bb0962 0x1b3c00c88db0056 0x12ac055811a8033 0x3c58086c9115a)))) (q (q (q (w 0xa4013402b8026 0x2c040158019035a 0x904009800f0b12 0x654580801300d6) (w 0x1d1c007c23d15b2 0x4940bf81628027 0x10fc142801f0b96 0x3c35a401981f2)) (q (w 0x72c2788098803f 0x9e432e80bd163a 0x10ac20082850bae 0xa64311843f01f2) (w 0x71c3a687510c5a 0xa607f801e804f 0xd8c1c0837b0e85 0x744183831d00fa))) (q (q (w 0x175c0cd84f30f1e 0x1b5413f88c9050a 0x16e2015c2990c46 0x1a3439f8023069e) (w 0x175c0e381cf0047 0x18b4007803d050a 0x71c007874d01f2 0x6141fd40338026)) (q (w 0x16e2021c31300c2 0x3e421f8025025e 0x1d343a88c3b17b6 0x1172012c00f0e7e) (w 0x9c3924045801e 0xa4058803d001e 0x14ec128827c804f 0x38c50981210402))))) (q (q (q (q (w 0x4c0148027090e 0xedc0db814e804f 0xd0c128857b0abe 0x21640918157162e) (w 0x3c1e4843107f2 0x9c0128012808f 0x70c1bb40258052 0x284c090808b10c2)) (q (w 0x4c0148025090e 0x6407c802a804b 0x1d243a687510eae 0xf400787250db2) (w 0x940b084630162 0x6601280450052 0x3c3a684af0065 0x9402280190052))) (q (q (w 0x6400787548033 0x106c20a84d88033 0x1d3400a8740804b 0xec01e800f0e4a) (w 0x79c00b40158032 0x5841f583470702 0x9e0078724802f 0xd2015c0ff0d69)) (q (w 0xce164804f07a6 0x1cfc01ac4470d19 0x3e404e4045801e 0xa142eb800f0e9a) (w 0x9c01d803d0162 0x4a01ec0190052 0xf40e383cf006a 0xaa01ac00f0032)))) (q (q (q (w 0x58401e800f002a 0x560078217006a 0x3c39f80f10d19 0x5400c80130057) (w 0x15640cd809a802b 0x9c001800f0eaa 0x3c00f81010033 0x23cc166868c806b)) (q (w 0x136418e84f113f2 0x2324071840109ba 0xf60078bdb0532 0x23412b88a11091) (w 0x3d43a283811242 0xf43ab84f30002 0x1b6400a842508c6 0x1c940cd8bdb0e92))) (q (q (w 0xa40a0809b001e 0x1ad45ed8755006a 0x600787250336 0xb64164841f0169) (w 0x4009403d8146 0x13cc0b687448003 0x5844588757007a 0x4c00087550122)) (q (w 0xa40078015006a 0x6a406c40018012 0x112c0f480db01ce 0x5f405481490416) (w 0xd60d683cf01fe 0x6b400980470059 0x40e38015079e 0xed40c6403d8006)))))) (q (q (q (q (q (w 0x7a404b825701ee 0xb405480350416 0xc01e80ff0026 0x40d6817d079e) (w 0x2fa000c015038e 0xec00782290226 0xd600a80090002 0x37c546829500b5)) (q (w 0x23ec05c80210e0e 0x12341e882c30232 0x400a80ad006a 0x8620081c7001e) (w 0x142c4a083450091 0xd611482bd02ae 0x8a40ab850b023d 0x10cc08a83e0807b))) (q (q (w 0xf2023c451086a 0xc7a01ec229057a 0xa6446484d900c6 0x3fc36040498a4a) (w 0xc41648006809f 0x814023867f077e 0xf2421b80fb0222 0xfd2003c009001e)) (q (w 0x27c416882f30a76 0x341df80310876 0x113c29d400d8012 0x143433f85410063) (w 0x241028047001a 0x23ec09b8340801b 0x12341ed8b37021e 0x36a003c007001a)))) (q (q (q (w 0x39409d81110062 0x812003c009000e 0x3633f88fb091a 0x45428582b702ad) (w 0x8140f8811f07ea 0x29c11c403188a2 0xb6459e83830042 0x1c0078a8d0062)) (q (w 0x4c1e4800d038e 0x8600080150012 0x55c01cc2050071 0x2504383850b0586) (w 0x3c1e4802101ca 0x5400080130012 0xe429d4021838e 0x24546800d07b6))) (q (q (w 0x3840428104801b 0x10e4024827f0266 0x14ec08a84f10b0a 0x7c40ad811f0b72) (w 0xec102803d0062 0x1c20080090a4a 0x114401081c70026 0x382018c0150002)) (q (w 0x110c01b8133020a 0xde0e385b9002a 0xda01cc52500c9 0x2b402d827f00d2) (w 0x9dc0048525001e 0x181c02484510a9e 0x13c42dc80390ca2 0xc41ed848d0aee))))) (q (q (q (q (w 0x4c00384010042 0x401d81c7002a 0x111c5e280fe806f 0xec2dc8049006e) (w 0x153c01084010012 0x39c1c1823908a2 0xf6c246857709e2 0x4003800d0062)) (q (w 0x4c00781c7002a 0x75c16a400d8006 0x394007894107ea 0x4c00682050082) (w 0xc60e380010012 0x1245e280ff0d01 0x113c2a084f1006f 0xc41ef853b0b0a))) (q (q (w 0xec10280350b72 0x4c00384010012 0x840e380150002 0x16e2004c00d0082) (w 0x13c415f8a43006e 0xf6c51f89410e0e 0x8400680410012 0x71c00980070802)) (q (w 0x1e000803b002a 0x1b643ab807b0e89 0x402280128013 0x4d40ae82c4801b) (w 0x861e5833907f2 0x1d1400480890095 0x4c010868c8013 0x4007800d0e7e)))) (q (q (q (w 0xc61c985b88043 0xa64464819b0011 0x3c44180210a4a 0x58401d842508c6) (w 0x4003800d004e 0xc3422a4009802a 0x242608449056a 0x5400080070026)) (q (w 0xeb40688156800f 0x5cc00e802f03b2 0xcc08e8159029a 0x55a004c17d144e) (w 0x3600581d902aa 0x9dc00ec49d021d 0xdc40d4833701d6 0x289c004800d020e))) (q (q (w 0xf3c0be83890066 0x5400381ac8013 0xb0c1e58144801b 0x4c016805f0d1a) (w 0x240be800f023a 0x5400080070006 0x2cc0634021838e 0x39400e402d859e)) (q (w 0xb0c0ab844f027a 0xe24054802d01ee 0x1fb200ec3cf02fa 0xcdc0d4827701d6) (w 0xb60be810706e2 0xb4002800b00d9 0x74006400582fa 0xc0048021000a)))))))) (q (q (q (q (q (q (w 0x71c00a80010712 0xa840084005800e 0x1cc0fc841102ae 0x1124052830504ea) (w 0x1c0be83cf000a 0x60e380150002 0x3a43a2834f0095 0x127c0b080190e8e)) (q (w 0x1c943a8874f0336 0x412d81c7001e 0xc741dc8744800b 0x21943c783c3074e) (w 0x1d02003c2af013e 0x1d1c004c44706a6 0x1a3423480070eaa 0x66c09580fd08fe))) (q (q (w 0x1cfc3a8874f0eae 0x19ac320800f0e4a 0x23fc14c88c904f2 0x149401480bb053a) (w 0x16002800104b6 0x6aa003c1831865 0x13c41cc881f096e 0x8c409881c90802)) (q (w 0x9e432e81c70846 0x4ac24f829d11fe 0x33406e400b8326 0x3631680ef070e) (w 0x19a008c10b0ed5 0x4ac3f284fd1636 0x51c005401588fe 0x18b41a78235070e)))) (q (q (q (w 0xc01381c70eaa 0x1bac303874f0ea2 0x584295800f0aba 0x1400080290176) (w 0xaa4003885a8017 0x9c00282530016 0x1d3c3a8873f0026 0x3c2ae82850b96)) (q (w 0xa405d81610a56 0x543aa40078002 0x19ac32082ad0db2 0x1d4414285cb04f2) (w 0x2e295829d11fe 0x2c004800f0d19 0x9e432080070eae 0x3c39f874f0aba))) (q (q (w 0x14ac0098027000a 0x401480bb02c2 0x71c0118af8800b 0x1e25582850bae) (w 0x6a004c2690009 0x242dc834f070e 0x181c009862d000e 0x1d5401484ab0dd6)) (q (w 0x1c9439f874f0aba 0x2dc0078001038e 0x8a43b84007800a 0x1e4249815b022a) (w 0x112421a81530212 0x8a409685b88013 0x79c20c86f70926 0x25dc5b583810546))))) (q (q (q (q (w 0x54413f80cf0a1a 0x71c0c880090866 0x12cc3b180410002 0x2e00280070892) (w 0x49c065814b0405 0xcfc08686550b6a 0x5dc3a681170366 0xa142d786d90e9e)) (q (w 0xa6446480250c46 0x66c0428234802b 0xec0b0852b004e 0x9c0cd8015000e) (w 0xec2968561001e 0x40b0852b000e 0x54253806e802b 0x6600380010f4a))) (q (q (w 0x5400881d308a9 0x1c00280010032 0x2b5c20783e48023 0xf3c1e08343036a) (w 0x6841f4832900fe 0x40e3840d0022 0x2212008c003000e 0x10cc3bf808b0102)) (q (w 0x64400584350012 0x1d8c0018001038e 0x1c00884490966 0x106450c4003800a) (w 0x1c14027400984e2 0xfac0048205002e 0x1d8c22480030342 0x4003803b0022)))) (q (q (q (w 0x2f22001c0050966 0x4ac1dd804d011e 0x3c392874f0e9a 0x400180c1000a) (w 0x12003c0290026 0x1e00980070056 0x1c0e3800d0ea9 0x181c14285d7001e)) (q (w 0x30400280b7053e 0x260b080010006 0x79c5e6834f0061 0x2c9c0798b1d03a2) (w 0xfc0e381910336 0x9fc4d481ce8017 0xd3c5b5815f03ce 0x2d2c1c085b901aa))) (q (q (w 0x254050820d12ce 0xfbc12e88cf0386 0x1d8c0e380130016 0x1c00484490966) (w 0xa7c30382850bae 0x140078725007e 0x2e00080030182 0x11f44c881b10e8d)) (q (w 0x4a42008191103e 0xfc14e88ff0016 0x71c00787250e9e 0x400180c1000a) (w 0x4a001c009000e 0x1ad43fd80050086 0x160008003001e 0x3c00284ab0e9d)))))) (q (w 0x3c38580030002 0x4125801e8003 0x2001c2470003 0x186b50476) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h8 h12 h16 h95
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u14 := (R u16 (R u12 (R u8 Z788 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u48 := (R u16 (R u12 (R u8 Z795 8) 12) 16)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2514833 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1455,Z2488,Z3718⟩,⟨(R u12 Z516 12),Z1763,Z2767,(R (R Z3940 u14 14) u15 15)⟩,⟨Z961,(R (R Z2010 u111 111) u119 119),Z2994,Z4027⟩,⟨Z1189,Z2223,(R u63 Z3233 63),Z4110⟩⟩,⟨⟨(R u65 Z127 65),Z1529,(R u98 (R u82 Z2586 82) 98),Z3786⟩,⟨Z637,(R u98 Z1826 98),(R u63 Z2811 63),(R Z3956 u14 14)⟩,⟨(R u82 Z1012 82),Z2076,(R u63 Z3029 63),Z4048⟩,⟨Z1271,(R Z2275 u76 76),Z3325,(R Z4134 u48 48)⟩⟩,⟨⟨(R u65 Z233 65),(R u127 (R u95 Z1589 95) 127),Z2656,Z3826⟩,⟨(R Z718 u80 80),Z1882,Z2897,(R (R Z3972 u15 15) u48 48)⟩,⟨Z1072,(R u34 Z2131 34),(R (R Z3118 u123 123) u128 128),(R Z4067 u32 32)⟩,⟨(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3536,Z4155⟩⟩,⟨⟨Z346,(R u98 (R u65 Z1689 65) 98),Z2699,Z3860⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),Z2948,Z3994⟩,⟨Z1129,Z2181,Z3177,(R Z4086 u48 48)⟩,⟨Z1381,Z2374,Z3604,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1473 u31 31),Z2513,Z3724⟩,⟨Z532,Z1780,Z2782,(R Z3944 u14 14)⟩,⟨Z969,(R u8 Z2021 8),Z3001,Z4034⟩,⟨Z1215,(R u12 Z2239 12),(R u63 Z3238 63),Z4117⟩⟩,⟨⟨Z139,Z1535,Z2615,Z3792⟩,⟨Z651,(R u98 Z1837 98),(R u63 Z2820 63),(R Z3960 u14 14)⟩,⟨Z1037,Z2096,(R u63 Z3036 63),Z4053⟩,⟨Z1282,Z2297,Z3333,(R Z4138 u48 48)⟩⟩,⟨⟨Z293,(R u127 (R u95 Z1597 95) 127),Z2678,Z3832⟩,⟨Z722,Z1892,(R (R Z2906 u119 119) u128 128),(R Z3976 u15 15)⟩,⟨(R u18 Z1089 18),(R u98 Z2152 98),(R (R Z3122 u123 123) u128 128),(R Z4071 u32 32)⟩,⟨Z1343,Z2358,Z3542,Z4159⟩⟩,⟨⟨(R u1 Z420 1),(R u34 (R Z1729 u2 2) 34),Z2724,Z3866⟩,⟨(R u82 Z909 82),Z1958,(R (R Z2961 u123 123) u125 125),(R Z4000 u48 48)⟩,⟨(R Z1155 u31 31),Z2195,Z3198,Z4092⟩,⟨(R u12 Z1397 12),Z2380,Z3635,(R u12 Z1397 12)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u95 Z1484 95),Z2539,Z3739⟩,⟨Z556,Z1790,Z2789,(R Z3948 u14 14)⟩,⟨(R u18 Z985 18),Z2043,Z3013,Z4039⟩,⟨(R Z1231 u72 72),Z2254,(R u63 Z3244 63),Z4125⟩⟩,⟨⟨(R u1 Z212 1),Z1540,Z2623,Z3805⟩,⟨Z657,Z1854,(R u63 Z2826 63),(R Z3964 u15 15)⟩,⟨Z1048,Z2103,Z3092,Z4059⟩,⟨(R u18 Z1299 18),Z2307,Z3341,Z4144⟩⟩,⟨⟨(R u8 Z307 8),(R u95 Z1633 95),Z2682,Z3840⟩,⟨(R u95 Z764 95),Z1900,(R Z2911 u128 128),(R Z3980 u15 15)⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),(R u63 Z3127 63),(R Z4075 u32 32)⟩,⟨(R Z1367 u31 31),Z2363,Z3575,Z4163⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1735 98),(R (R Z2747 u119 119) u125 125),Z3876⟩,⟨(R u82 (R Z916 u66 66) 82),Z1984,Z2965,Z4008⟩,⟨(R u95 Z1160 95),Z2205,Z3220,Z4098⟩,⟨Z1424,(R u63 Z2399 63),Z3668,Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1500,(R u34 (R u18 Z2560 18) 34),Z3765⟩,⟨(R Z562 u76 76),Z1795,Z2802,(R (R Z3952 u14 14) u48 48)⟩,⟨(R u82 Z1000 82),(R Z2059 u72 72),(R u63 Z3019 63),Z4044⟩,⟨Z1247,Z2266,(R u63 Z3269 63),Z4129⟩⟩,⟨⟨(R u65 Z226 65),Z1547,(R (R Z2645 u119 119) u123 123),Z3810⟩,⟨Z665,Z1875,Z2880,(R Z3968 u15 15)⟩,⟨Z1064,Z2114,Z3111,Z4063⟩,⟨(R u82 Z1322 82),(R Z2324 u111 111),Z3495,Z4150⟩⟩,⟨⟨Z342,(R (R Z1658 u80 80) u128 128),Z2693,Z3849⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),Z2934,(R Z3987 u32 32)⟩,⟨(R u82 Z1115 82),Z2170,(R u63 Z3137 63),Z4080⟩,⟨(R u95 Z1372 95),Z2368,Z3591,Z4167⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1740 98),(R Z2751 u125 125),Z3883⟩,⟨Z935,(R (R Z2005 u111 111) u119 119),Z2978,Z4016⟩,⟨(R u95 Z1172 95),(R (R Z2219 u111 111) u123 123),(R (R Z3225 u125 125) u128 128),(R Z4105 u48 48)⟩,⟨Z1438,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3683,Z1438⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1469 u31 31),Z2499,Z3719⟩,⟨(R u12 Z521 12),Z1765,Z2768,(R Z3941 u14 14)⟩,⟨Z962,Z2011,Z2995,Z4028⟩,⟨(R u8 Z1192 8),Z2226,(R u63 Z3234 63),Z4112⟩⟩,⟨⟨(R u65 Z128 65),Z1530,(R u98 (R u82 Z2587 82) 98),Z3787⟩,⟨Z638,(R u98 Z1827 98),(R u63 Z2814 63),(R Z3957 u14 14)⟩,⟨Z1023,Z2091,(R u63 Z3030 63),Z4049⟩,⟨Z1274,Z2276,Z3327,(R Z4135 u48 48)⟩⟩,⟨⟨(R u65 Z237 65),(R u127 (R u95 Z1592 95) 127),Z2664,Z3828⟩,⟨(R Z719 u80 80),Z1886,Z2898,(R Z3973 u15 15)⟩,⟨Z1075,(R u98 Z2145 98),(R (R Z3119 u123 123) u128 128),(R Z4068 u32 32)⟩,⟨(R u82 Z1334 82),Z2329,Z3538,Z4156⟩⟩,⟨⟨(R Z347 u72 72),(R u98 (R u65 Z1692 65) 98),Z2700,Z3861⟩,⟨(R u82 Z902 82),(R u98 Z1943 98),Z2958,Z3996⟩,⟨(R Z1151 u31 31),Z2185,Z3188,Z4088⟩,⟨(R u95 Z1384 95),Z2375,Z3613,(R u95 Z1384 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u95 Z1474 95),Z2525,Z3733⟩,⟨Z550,Z1781,Z2783,(R Z3945 u14 14)⟩,⟨Z970,Z2039,Z3003,(R Z4035 u32 32)⟩,⟨Z1217,(R u12 Z2243 12),(R u63 Z3239 63),Z4121⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1536,Z2616,Z3799⟩,⟨Z652,(R u98 Z1839 98),(R u63 Z2821 63),(R Z3961 u15 15)⟩,⟨Z1038,Z2097,(R u63 Z3037 63),Z4055⟩,⟨Z1283,Z2299,Z3335,(R Z4139 u48 48)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u127 (R u95 Z1598 95) 127),Z2679,Z3833⟩,⟨(R Z723 u80 80),Z1893,(R (R Z2907 u119 119) u128 128),(R Z3977 u15 15)⟩,⟨(R u18 Z1094 18),(R u98 Z2154 98),(R Z3123 u128 128),(R Z4072 u32 32)⟩,⟨(R Z1363 u31 31),Z2359,Z3543,Z4160⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1730 98),Z2726,Z3873⟩,⟨(R u82 Z910 82),Z1979,(R Z2962 u123 123),Z4003⟩,⟨Z1156,Z2196,Z3199,Z4094⟩,⟨Z1398,Z2381,Z3639,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u95 Z1485 95),Z2541,Z3741⟩,⟨Z557,Z1791,Z2793,(R Z3949 u14 14)⟩,⟨(R u82 Z997 82),Z2045,Z3015,Z4040⟩,⟨Z1235,Z2255,(R u63 (R Z3247 u31 31) 63),Z4126⟩⟩,⟨⟨(R u1 Z213 1),Z1541,(R (R Z2641 u119 119) u123 123),Z3806⟩,⟨Z659,Z1855,Z2859,(R Z3965 u15 15)⟩,⟨Z1053,Z2106,Z3093,Z4060⟩,⟨(R u18 Z1303 18),Z2309,Z3445,Z4145⟩⟩,⟨⟨(R u8 Z310 8),(R u95 Z1634 95),Z2690,Z3841⟩,⟨(R (R Z772 u80 80) u111 111),Z1901,Z2912,Z3982⟩,⟨(R u82 Z1108 82),(R u98 Z2161 98),(R u63 Z3128 63),(R Z4076 u32 32)⟩,⟨(R u95 Z1368 95),Z2364,Z3577,Z4164⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1736 98),(R (R Z2748 u119 119) u125 125),Z3880⟩,⟨Z917,Z1985,Z2966,Z4009⟩,⟨Z1161,Z2211,Z3221,Z4100⟩,⟨Z1427,Z2472,Z3670,Z1427⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1507,(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨(R Z563 u76 76),Z1796,Z2804,(R Z3953 u14 14)⟩,⟨(R u82 Z1007 82),(R Z2060 u72 72),(R u63 Z3023 63),Z4045⟩,⟨Z1248,Z2270,Z3317,Z4130⟩⟩,⟨⟨(R u65 Z227 65),(R u127 (R u95 Z1583 95) 127),(R (R Z2646 u119 119) u123 123),Z3813⟩,⟨Z666,Z1877,Z2881,(R Z3969 u15 15)⟩,⟨Z1065,Z2115,Z3112,Z4064⟩,⟨(R u82 Z1323 82),(R (R Z2325 u111 111) u125 125),Z3496,Z4152⟩⟩,⟨⟨Z343,Z1659,Z2695,Z3854⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1932 98),Z2935,(R Z3988 u32 32)⟩,⟨(R u82 Z1119 82),Z2171,(R u63 Z3138 63),Z4082⟩,⟨Z1375,Z2369,Z3593,Z1375⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R u98 Z1742 98),(R (R Z2752 u119 119) u125 125),Z3884⟩,⟨Z950,(R Z2006 u111 111),Z2990,(R Z4019 u32 32)⟩,⟨Z1182,(R Z2220 u123 123),(R (R Z3226 u125 125) u128 128),Z4107⟩,⟨(R Z1441 u76 76),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3684,(R Z1441 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1470 u31 31),Z2511,Z3721⟩,⟨(R u12 Z522 12),Z1777,Z2779,(R Z3942 u14 14)⟩,⟨Z963,Z2014,Z2997,Z4029⟩,⟨(R u8 Z1201 8),Z2231,(R u63 Z3235 63),Z4113⟩⟩,⟨⟨(R u65 Z129 65),Z1533,Z2594,Z3789⟩,⟨(R (R Z639 u14 14) u15 15),(R u98 Z1828 98),(R u63 Z2815 63),(R Z3958 u14 14)⟩,⟨Z1025,Z2093,(R u63 Z3031 63),(R Z4050 u32 32)⟩,⟨Z1277,Z2283,Z3328,(R Z4136 u48 48)⟩⟩,⟨⟨(R u65 Z238 65),(R u127 (R u95 Z1594 95) 127),Z2665,Z3829⟩,⟨(R Z720 u80 80),Z1887,Z2901,(R Z3974 u15 15)⟩,⟨Z1076,(R u98 Z2148 98),(R (R Z3120 u123 123) u128 128),(R Z4069 u32 32)⟩,⟨Z1337,Z2356,Z3539,Z4157⟩⟩,⟨⟨(R Z349 u72 72),(R u98 (R u65 Z1694 65) 98),Z2721,Z3862⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125),Z3997⟩,⟨(R Z1153 u31 31),Z2191,Z3195,Z4089⟩,⟨(R Z1391 u123 123),Z2376,Z3620,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1478,Z2537,Z3735⟩,⟨Z551,Z1782,Z2787,(R (R Z3946 u14 14) u32 32)⟩,⟨(R u18 Z972 18),Z2040,Z3004,Z4037⟩,⟨Z1223,Z2250,(R u63 Z3241 63),Z4122⟩⟩,⟨⟨(R u1 Z206 1),Z1538,Z2619,Z3801⟩,⟨Z653,Z1850,(R u63 Z2823 63),(R Z3962 u15 15)⟩,⟨Z1039,Z2100,Z3071,(R Z4056 u48 48)⟩,⟨Z1288,Z2300,Z3337,(R Z4140 u48 48)⟩⟩,⟨⟨Z300,(R u127 (R u95 Z1599 95) 127),Z2680,Z3835⟩,⟨Z761,Z1894,(R (R Z2909 u119 119) u128 128),(R Z3978 u15 15)⟩,⟨Z1100,(R u98 Z2157 98),(R u63 Z3125 63),(R Z4073 u32 32)⟩,⟨(R Z1364 u31 31),Z2361,Z3572,Z4161⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1731 98),Z2732,Z3874⟩,⟨(R u82 Z912 82),Z1982,(R Z2963 u125 125),Z4004⟩,⟨(R u95 Z1157 95),Z2198,Z3200,Z4095⟩,⟨Z1403,(R u63 Z2394 63),Z3641,Z1403⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1490,(R u34 (R u18 Z2551 18) 34),Z3756⟩,⟨(R Z559 u76 76),Z1792,Z2794,(R Z3950 u14 14)⟩,⟨(R u82 Z998 82),Z2051,Z3016,(R Z4041 u48 48)⟩,⟨Z1239,Z2257,(R u63 Z3265 63),Z4127⟩⟩,⟨⟨(R u65 Z221 65),Z1542,(R (R Z2642 u119 119) u123 123),Z3808⟩,⟨Z660,Z1866,Z2870,(R (R Z3966 u15 15) u32 32)⟩,⟨Z1058,Z2109,Z3094,Z4061⟩,⟨(R u82 Z1316 82),Z2320,Z3488,Z4146⟩⟩,⟨⟨Z316,(R u95 Z1637 95),Z2691,Z3847⟩,⟨(R u18 (R u1 Z836 1) 18),Z1903,Z2932,Z3984⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),(R u63 Z3135 63),(R Z4077 u32 32)⟩,⟨Z1369,Z2365,Z3578,Z4165⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1737 98),(R Z2749 u119 119),Z3881⟩,⟨Z922,Z1988,Z2969,Z4012⟩,⟨(R u95 Z1166 95),(R (R Z2217 u111 111) u123 123),Z3223,Z4102⟩,⟨Z1429,(R (R Z2482 u111 111) u128 128),Z3680,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1509,(R u98 (R u82 Z2577 82) 98),Z3774⟩,⟨(R u16 (R u12 Z571 12) 16),Z1799,Z2805,(R Z3954 u14 14)⟩,⟨(R u82 Z1009 82),Z2064,(R u63 Z3024 63),Z4046⟩,⟨Z1265,(R Z2271 u76 76),Z3318,Z4131⟩⟩,⟨⟨(R u65 Z231 65),(R u127 (R u95 Z1586 95) 127),Z2647,Z3817⟩,⟨Z670,Z1880,Z2883,(R Z3970 u15 15)⟩,⟨Z1069,Z2117,Z3113,(R Z4065 u32 32)⟩,⟨(R u82 Z1325 82),(R (R Z2326 u111 111) u125 125),Z3517,Z4153⟩⟩,⟨⟨Z344,(R u34 (R u1 Z1666 1) 34),Z2696,Z3858⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1936 98),Z2938,Z3991⟩,⟨(R u82 Z1120 82),Z2175,(R u63 Z3139 63),Z4083⟩,⟨(R u95 Z1378 95),Z2370,Z3594,(R u95 Z1378 95)⟩⟩,⟨⟨Z512,(R u98 (R Z1745 u66 66) 98),Z2753,Z3885⟩,⟨Z952,(R (R Z2008 u111 111) u119 119),Z2991,Z4021⟩,⟨(R u8 Z1185 8),(R (R Z2221 u111 111) u123 123),(R (R Z3227 u125 125) u128 128),Z4108⟩,⟨Z1447,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3686,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1471 u31 31),Z2512,Z3722⟩,⟨Z528,Z1778,Z2781,(R Z3943 u14 14)⟩,⟨Z964,Z2017,Z2998,Z4030⟩,⟨Z1212,(R u12 Z2233 12),(R u63 Z3237 63),(R Z4115 u48 48)⟩⟩,⟨⟨(R u65 Z130 65),Z1534,Z2604,Z3791⟩,⟨Z648,(R u98 Z1836 98),(R u63 Z2817 63),(R Z3959 u14 14)⟩,⟨Z1032,Z2094,(R u63 Z3035 63),Z4052⟩,⟨Z1280,Z2285,Z3331,(R Z4137 u48 48)⟩⟩,⟨⟨(R u65 Z239 65),(R u127 (R u95 Z1595 95) 127),Z2673,Z3830⟩,⟨(R Z721 u80 80),Z1888,Z2904,(R Z3975 u15 15)⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),(R Z3121 u123 123),(R (R Z4070 u32 32) u48 48)⟩,⟨Z1341,Z2357,Z3540,Z4158⟩⟩,⟨⟨(R u8 Z357 8),(R u98 (R u65 Z1695 65) 98),Z2722,Z3864⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125),Z3998⟩,⟨(R Z1154 u31 31),Z2193,Z3196,Z4090⟩,⟨Z1394,Z2377,Z3632,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1479,Z2538,Z3738⟩,⟨Z555,Z1789,Z2788,(R Z3947 u14 14)⟩,⟨(R u18 Z983 18),Z2042,Z3010,Z4038⟩,⟨Z1226,Z2252,(R u63 Z3242 63),(R Z4124 u48 48)⟩⟩,⟨⟨(R u1 Z207 1),Z1539,Z2620,Z3803⟩,⟨Z654,Z1852,(R u63 Z2824 63),(R Z3963 u15 15)⟩,⟨Z1044,Z2102,Z3086,Z4058⟩,⟨(R u18 Z1293 18),Z2302,Z3339,Z4142⟩⟩,⟨⟨(R u8 Z303 8),(R u95 Z1600 95),Z2681,Z3837⟩,⟨(R u95 Z762 95),Z1898,(R (R Z2910 u119 119) u128 128),(R Z3979 u15 15)⟩,⟨(R u82 Z1103 82),(R u98 Z2158 98),(R u63 Z3126 63),(R Z4074 u32 32)⟩,⟨(R Z1366 u31 31),Z2362,Z3574,Z4162⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1732 98),Z2736,Z3875⟩,⟨(R u82 Z914 82),Z1983,(R (R Z2964 u123 123) u125 125),Z4006⟩,⟨Z1158,Z2200,Z3201,Z4096⟩,⟨(R u12 Z1404 12),(R u63 Z2396 63),Z3665,(R u12 Z1404 12)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1498 u125 125),(R u34 (R u18 Z2557 18) 34),Z3763⟩,⟨(R Z561 u76 76),Z1794,Z2795,(R Z3951 u14 14)⟩,⟨(R u82 Z999 82),Z2054,Z3017,Z4043⟩,⟨Z1245,Z2261,(R u63 Z3266 63),Z4128⟩⟩,⟨⟨(R u65 Z225 65),Z1546,(R Z2644 u123 123),Z3809⟩,⟨Z664,Z1867,Z2872,(R Z3967 u15 15)⟩,⟨Z1059,Z2112,Z3096,Z4062⟩,⟨(R u82 Z1319 82),(R (R Z2323 u111 111) u125 125),Z3493,Z4148⟩⟩,⟨⟨Z341,Z1643,Z2692,Z3848⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z2933,Z3986⟩,⟨(R u82 Z1113 82),Z2166,(R u63 Z3136 63),(R Z4078 u32 32)⟩,⟨Z1370,Z2367,Z3579,Z4166⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3882⟩,⟨Z926,Z1997,Z2977,Z4014⟩,⟨Z1167,(R Z2218 u111 111),(R (R Z3224 u125 125) u128 128),Z4104⟩,⟨Z1433,(R (R Z2483 u80 80) u111 111),Z3682,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1521 u14 14) u32 32),(R u98 (R u82 Z2583 82) 98),Z3784⟩,⟨Z618,(R u34 Z1802 34),(R u63 Z2808 63),(R Z3955 u14 14)⟩,⟨(R u82 Z1011 82),Z2074,(R u63 Z3025 63),Z4047⟩,⟨Z1268,(R Z2273 u76 76),Z3321,Z4132⟩⟩,⟨⟨(R u65 Z232 65),(R u127 (R u95 Z1588 95) 127),Z2652,Z3823⟩,⟨Z703,Z1881,Z2884,(R Z3971 u15 15)⟩,⟨Z1070,(R u34 Z2125 34),Z3117,(R Z4066 u32 32)⟩,⟨(R u82 Z1329 82),(R Z2327 u125 125),Z3531,Z4154⟩⟩,⟨⟨Z345,(R u34 (R u1 Z1669 1) 34),Z2697,Z3859⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),Z2946,Z3992⟩,⟨(R u82 Z1121 82),Z2179,(R u63 Z3140 63),Z4084⟩,⟨(R u95 Z1379 95),Z2371,Z3596,(R u95 Z1379 95)⟩⟩,⟨⟨(R u12 Z515 12),Z1746,Z2755,Z3886⟩,⟨Z953,(R (R Z2009 u111 111) u119 119),Z2992,(R Z4025 u48 48)⟩,⟨Z1186,(R (R Z2222 u111 111) u123 123),(R u63 Z3232 63),Z4109⟩,⟨Z1453,(R (R Z2487 u80 80) u128 128),Z3716,Z1453⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
